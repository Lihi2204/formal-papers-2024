/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, "A complete Bernstein
   function related to the fractal dimension of Pascal's pyramid modulo a prime",
   arXiv:2402.08378v2, https://arxiv.org/abs/2402.08378v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08378.PickRepresentation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Complete Bernstein and Stieltjes Representations of $f_r$ for $0 < r < 1$

Boundary limits and integrability of $\sigma_r$, slit-plane representations (`eq:fr2`, `eq:fr3`,
`eq:fr31`), total mass (`eq:sig`), canonical `TauCeti` complete Bernstein and Stieltjes theorems
(`thm:main0`, `thm:main1`), monotonicity, strict concavity, $\lim_{x \to -1^+} f_r(x) = 0$, and
`eq:cor2`.

## Main declarations

* `bergSigmaMeasure`, `bergMulSigmaMeasure`, `bergMu`, `tendsto_bergSigma_nhdsGT_one`,
  `tendsto_bergSigma_atTop`, `integrableOn_bergSigma`: spectral measures and boundary integrability.
* `bergFn_eq_fr2`, `integral_bergSigma`, `one_sub_bergFn_eq_fr3`, `bergFn_div_eq_fr31`:
  slit-plane representations (`eq:fr2`, `eq:fr3`, `eq:fr31`) and total mass (`eq:sig`).
* `representsCompleteBernstein_bergFnReal`, `isCompleteBernsteinFunction_bergFnReal`,
  `representsStieltjes_one_sub_bergFnReal`, `isStieltjesFunction_one_sub_bergFnReal`,
  `representsStieltjes_bergFnReal_div`, `isStieltjesFunction_bergFnReal_div`: `TauCeti` theorems.
* `strictMonoOn_bergFnReal`, `strictConcaveOn_bergFnReal`, `tendsto_bergFnReal_nhdsGT_neg_one`,
  `bergFn_cor2`: monotonicity, strict concavity on $(-1, \infty)$, endpoint limit, and `eq:cor2`.

## Source correspondence

Corresponds to `berg133arxiv2.tex` (`arXiv:2402.08378v2`):
Abstract, Section 1 (`\label{thm:main0}`, first formula in `\label{eq:sig}`), and Section 3.
Source discrepancies: none in the declarations of this module.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2402_08378

/-! ### Boundary behavior and integrability of $\sigma_r$ for $0 < r < 1$ -/

private lemma measurable_bergSigma (r : ℝ) : Measurable (bergSigma r) := by
  rw [bergSigma_def]
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const))
    (Measurable.div (Measurable.neg (Measurable.log (by fun_prop))) (by fun_prop))
    (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const measurable_id))
      (Measurable.div (Measurable.log (Measurable.div (by fun_prop) (by fun_prop))) (by fun_prop))
      measurable_const)

private lemma bergSigma_pos_of_Ioo {r t : ℝ} (hr0 : 0 < r) (ht1 : 1 < t) (ht2 : t < r⁻¹) :
    0 < bergSigma r t := by
  rw [bergSigma_of_Ioo ht1 ht2]
  have hmul : r * t < 1 := by
    have h := mul_lt_mul_of_pos_left ht2 hr0; rwa [mul_inv_cancel₀ hr0.ne'] at h
  exact div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by nlinarith))) (by positivity)

private lemma pi_sq_le_mul_log_sq_add_pi_sq {t : ℝ} (ht : 1 ≤ t) :
    Real.pi ^ 2 ≤ t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2) := by
  nlinarith [sq_nonneg (Real.log (t - 1)), sq_nonneg Real.pi]

private lemma integrableOn_log_sub_right {a b c : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ Real.log (t - c)) (Ioc a b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (by
    simpa using
      (intervalIntegral.intervalIntegrable_log' (a := a - c) (b := b - c)).comp_sub_right c)

/-- For $0 < r < 1$, $\sigma_r(t) \to 0$ as $t \to 1^+$. -/
theorem tendsto_bergSigma_nhdsGT_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (bergSigma r) (𝓝[>] 1) (𝓝 0) := by
  have hinv1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hnum : Tendsto (fun t : ℝ ↦ -Real.log (1 - r * t)) (𝓝[>] 1) (𝓝 (-Real.log (1 - r))) := by
    have hc : ContinuousAt (fun t : ℝ ↦ -Real.log (1 - r * t)) 1 :=
      ContinuousAt.neg ((Real.continuousAt_log (by linarith)).comp (by fun_prop))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℝ ↦ t - 1) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t); exact mem_Ioi.mpr (by linarith)
  have hlog_sq : Tendsto (fun t : ℝ ↦ Real.log (t - 1) ^ 2 + Real.pi ^ 2) (𝓝[>] 1) atTop := by
    have hpow : Tendsto (fun t : ℝ ↦ Real.log (t - 1) ^ 2) (𝓝[>] 1) atTop :=
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_abs_atBot_atTop).comp
        (Real.tendsto_log_nhdsGT_zero.comp hsub)).congr (fun t ↦ by simp [sq_abs])
    exact tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (sq_nonneg Real.pi)) hpow
  have ht1 : Tendsto (id : ℝ → ℝ) (𝓝[>] 1) (𝓝 1) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hnum.div_atTop (ht1.pos_mul_atTop one_pos hlog_sq)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hinv1] with t ht
  exact (bergSigma_of_Ioo ht.1 ht.2).symm

/-- For $0 < r < 1$, $\sigma_r(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_bergSigma_atTop {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (bergSigma r) atTop (𝓝 0) := by
  have hinv1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hratio : Tendsto (fun t : ℝ ↦ (t - 1) / (r * t - 1)) atTop (𝓝 r⁻¹) := by
    have hq := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_inv_atTop_zero).div
      (tendsto_const_nhds (x := r) |>.sub tendsto_inv_atTop_zero) (by linarith)
    rw [sub_zero, sub_zero, one_div] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply]; field_simp [ht.ne']
  have hnum : Tendsto (fun t : ℝ ↦ Real.log ((t - 1) / (r * t - 1))) atTop (𝓝 (Real.log r⁻¹)) :=
    (Real.continuousAt_log (inv_pos.mpr hr0).ne').tendsto.comp hratio
  have hden : Tendsto (fun t : ℝ ↦ t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_mul_const (by positivity : 0 < Real.pi ^ 2))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Real.log (t - 1))]) ht.le
  refine (hnum.div_atTop hden).congr' ?_
  filter_upwards [eventually_gt_atTop r⁻¹] with t ht
  exact (bergSigma_of_gt_inv (lt_trans hinv1 ht) ht).symm

/-- For $0 < r < 1$, $\sigma_r$ is Lebesgue integrable on $(1, \infty)$. -/
theorem integrableOn_bergSigma {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (bergSigma r) (Ioi 1) := by
  have hinv1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hlogr_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1.le)
  let m : ℝ := (1 + r⁻¹) / 2; let M : ℝ := max (2 * r⁻¹) 3
  have hm1 : 1 < m := by dsimp only [m]; linarith
  have hm_inv : m < r⁻¹ := by dsimp only [m]; linarith
  have hM_inv : r⁻¹ < M := by linarith [le_max_left (2 * r⁻¹) 3, inv_pos.mpr hr0]
  have h1 : IntegrableOn (bergSigma r) (Ioc 1 m) := by
    refine (integrableOn_const (C := -Real.log (1 - r * m) / Real.pi ^ 2)
      (hs := measure_Ioc_lt_top.ne)).mono' (measurable_bergSigma r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (bergSigma_nonneg hr0 hr1),
      bergSigma_of_Ioo ht.1 (lt_of_le_of_lt ht.2 hm_inv)]
    have hrm_pos : 0 < 1 - r * m := by
      have h := mul_lt_mul_of_pos_left hm_inv hr0; rw [mul_inv_cancel₀ hr0.ne'] at h; linarith
    exact div_le_div₀ (neg_nonneg.mpr (Real.log_nonpos hrm_pos.le (by nlinarith)))
      (neg_le_neg (Real.log_le_log hrm_pos (by nlinarith [ht.2]))) (by positivity)
      (pi_sq_le_mul_log_sq_add_pi_sq ht.1.le)
  have h2 : IntegrableOn (bergSigma r) (Ioc m r⁻¹) := by
    have hlog_int : IntegrableOn (fun t : ℝ ↦ Real.log (r⁻¹ - t)) (Ioc m r⁻¹) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hm_inv.le).mp (by
        simpa using
          (intervalIntegral.intervalIntegrable_log' (a := r⁻¹ - m) (b := 0)).comp_sub_left r⁻¹)
    refine ((hlog_int.norm.add (integrableOn_const (C := -Real.log r)
      (hs := measure_Ioc_lt_top.ne))).div_const (Real.pi ^ 2)).mono'
      (measurable_bergSigma r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (bergSigma_nonneg hr0 hr1)]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp only [bergSigma_def]
      rw [ite_eq_right (fun h ↦ lt_irrefl _ h.2), ite_eq_right (fun h ↦ lt_irrefl _ h.1)]
      exact div_nonneg (add_nonneg (norm_nonneg _) hlogr_nn) (by positivity)
    · have ht1 : 1 < t := lt_trans hm1 ht.1
      rw [bergSigma_of_Ioo ht1 hlt]
      have hnum_le : -Real.log (1 - r * t) ≤ ‖Real.log (r⁻¹ - t)‖ + (-Real.log r) := by
        rw [show 1 - r * t = r * (r⁻¹ - t) by field_simp [hr0.ne'],
          Real.log_mul hr0.ne' (sub_pos.mpr hlt).ne', Real.norm_eq_abs]
        linarith [neg_le_abs (Real.log (r⁻¹ - t))]
      exact div_le_div₀ (add_nonneg (norm_nonneg _) hlogr_nn) hnum_le (by positivity)
        (pi_sq_le_mul_log_sq_add_pi_sq ht1.le)
  have h3 : IntegrableOn (bergSigma r) (Ioc r⁻¹ M) := by
    refine ((((integrableOn_log_sub_right hM_inv.le (c := 1)).norm.add
      (integrableOn_const (C := |Real.log r|) (hs := measure_Ioc_lt_top.ne))).add
      (integrableOn_log_sub_right hM_inv.le (c := r⁻¹)).norm).div_const (Real.pi ^ 2)).mono'
      (measurable_bergSigma r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : 1 < t := lt_trans hinv1 ht.1
    rw [Real.norm_of_nonneg (bergSigma_nonneg hr0 hr1), bergSigma_of_gt_inv ht1 ht.1]
    have hnum_le : Real.log ((t - 1) / (r * t - 1)) ≤
        ‖Real.log (t - 1)‖ + |Real.log r| + ‖Real.log (t - r⁻¹)‖ := by
      rw [show r * t - 1 = r * (t - r⁻¹) by field_simp [hr0.ne'],
        Real.log_div (by linarith) (mul_pos hr0 (sub_pos.mpr ht.1)).ne',
        Real.log_mul hr0.ne' (sub_pos.mpr ht.1).ne', Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [le_abs_self (Real.log (t - 1)), neg_le_abs (Real.log r),
        neg_le_abs (Real.log (t - r⁻¹))]
    exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pi_sq_le_mul_log_sq_add_pi_sq ht1.le))
  have h4 : IntegrableOn (bergSigma r) (Ioi M) := by
    have hinv_int : IntegrableOn (fun t : ℝ ↦ (t - 1)⁻¹ / Real.log (t - 1) ^ 2) (Ioi M) := by
      have hbase := integrableOn_inv_div_log_sq_Ioi
        (by linarith [le_max_right (2 * r⁻¹) 3] : 1 < M - 1)
      rw [← integrable_indicator_iff measurableSet_Ioi] at hbase ⊢
      refine (hbase.comp_sub_right (1 : ℝ)).congr (ae_of_all _ fun t ↦ ?_)
      simp only [indicator_apply, mem_Ioi]
      split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
    have hlog2r : 0 ≤ Real.log (2 / r) := Real.log_nonneg (by rw [one_le_div hr0]; linarith)
    refine (hinv_int.const_mul (Real.log (2 / r))).mono'
      (measurable_bergSigma r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (htM : M < t)
    have h2r : 2 * r⁻¹ < t := lt_of_le_of_lt (le_max_left _ _) htM
    have htin : r⁻¹ < t := lt_trans (by linarith [inv_pos.mpr hr0]) h2r
    have ht1 : 1 < t := lt_trans hinv1 htin
    rw [Real.norm_of_nonneg (bergSigma_nonneg hr0 hr1), bergSigma_of_gt_inv ht1 htin]
    have hmul : 2 < r * t := by
      have h := mul_lt_mul_of_pos_left h2r hr0
      rwa [mul_left_comm, mul_inv_cancel₀ hr0.ne', mul_one] at h
    have hrt_pos : 0 < r * t - 1 := by linarith
    have hlog_le : Real.log ((t - 1) / (r * t - 1)) ≤ Real.log (2 / r) := by
      refine Real.log_le_log (div_pos (by linarith) hrt_pos) ?_
      rw [div_le_div_iff₀ hrt_pos hr0]; nlinarith
    have hlogt_pos : 0 < Real.log (t - 1) :=
      Real.log_pos (by linarith [le_max_right (2 * r⁻¹) 3])
    calc Real.log ((t - 1) / (r * t - 1)) / (t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2))
        ≤ Real.log (2 / r) / ((t - 1) * Real.log (t - 1) ^ 2) :=
          div_le_div₀ hlog2r hlog_le (by positivity)
            (by nlinarith [sq_nonneg Real.pi, sq_nonneg (Real.log (t - 1))])
      _ = Real.log (2 / r) * ((t - 1)⁻¹ / Real.log (t - 1) ^ 2) := by
          field_simp [show t - 1 ≠ 0 by linarith, hlogt_pos.ne']
  refine ((h1.union h2).union (h3.union h4)).mono_set fun t (ht : 1 < t) ↦ ?_
  rcases le_or_gt t m with htm | htm; · exact Or.inl (Or.inl ⟨ht, htm⟩)
  rcases le_or_gt t r⁻¹ with hti | hti; · exact Or.inl (Or.inr ⟨htm, hti⟩)
  rcases le_or_gt t M with htM | htM
  · exact Or.inr (Or.inl ⟨hti, htM⟩)
  · exact Or.inr (Or.inr htM)

/-! ### Slit-plane representations (`eq:fr2`, `eq:fr3`) and total mass (`eq:sig`) -/

private lemma ofReal_one_add_mem_slitPlane {x : ℝ} (hx : -1 < x) :
    1 + (x : ℂ) ∈ Complex.slitPlane := by
  exact_mod_cast Complex.ofReal_mem_slitPlane.mpr (by linarith)

private lemma bergFn_ofReal_of_gt_neg_one {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : -1 < x) :
    bergFn r (x : ℂ) = (bergFnReal r x : ℂ) :=
  bergFn_ofReal hr0 (lt_of_le_of_lt (max_le le_rfl (by linarith [(one_lt_inv₀ hr0).mpr hr1])) hx)

private lemma integral_ofReal_Ioi_one {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1)) :
    ∫ t in Ioi (1 : ℝ), (f t : ℂ) = ((∫ t in Ioi (1 : ℝ), f t : ℝ) : ℂ) := by
  simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hf

private lemma slitPlane_add_real_lower_bound {z : ℂ} (hz : 1 + z ∈ Complex.slitPlane) :
    ∃ δ > 0, ∀ t ∈ Ioi (1 : ℝ), δ ≤ ‖z + (t : ℂ)‖ := by
  rcases Complex.mem_slitPlane_iff.mp hz with hre | him
  · refine ⟨(1 + z).re, hre, fun t (ht : 1 < t) ↦ ?_⟩
    have hre_le : (1 + z).re ≤ (z + (t : ℂ)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith
    exact hre_le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  · refine ⟨|z.im|, abs_pos.mpr (by simpa using him), fun t _ ↦ ?_⟩
    exact (show |z.im| = |(z + (t : ℂ)).im| by simp).trans_le (Complex.abs_im_le_norm _)

private lemma integrableOn_slitPlane_kernel_bergSigma {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : 1 + z ∈ Complex.slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (z / (z + (t : ℂ))) * (bergSigma r t : ℂ)) (Ioi 1) := by
  obtain ⟨δ, hδ, hδ_lo⟩ := slitPlane_add_real_lower_bound hz
  refine ((integrableOn_bergSigma hr0 hr1).const_mul (‖z‖ / δ)).mono' ?_ ?_
  · exact ((measurable_const.div (measurable_const.add Complex.continuous_ofReal.measurable)).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_bergSigma r))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (bergSigma_nonneg hr0 hr1)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (norm_nonneg z) hδ (hδ_lo t ht)) (bergSigma_nonneg hr0 hr1)

/-- **Slit-plane representation (`eq:fr2`) for $0 < r < 1$:** for $1 + z \in \mathbb{C} \setminus
(-\infty, 0]$, $f_r(z) = r + \int_1^\infty \frac{z}{z + t} \sigma_r(t)\, dt$. -/
theorem bergFn_eq_fr2 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : 1 + z ∈ Complex.slitPlane) :
    bergFn r z = (r : ℂ) +
      ∫ t in Ioi (1 : ℝ), (z / (z + (t : ℂ))) * (bergSigma r t : ℂ) := by
  have hfr5_z := bergFn_eq_fr5 hr0 hr1 hz
  have hfr5_0 := bergFn_eq_fr5 hr0 hr1 (by simp [Complex.one_mem_slitPlane] : 1 + (0 : ℂ) ∈ _)
  rw [bergFn_zero] at hfr5_0
  have hint0 : IntegrableOn
      (fun t : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ) ^ 2) - ((t : ℂ) + 0)⁻¹) *
        ((t * bergSigma r t : ℝ) : ℂ)) (Ioi 1) := by
    have h : IntegrableOn (fun t : ℝ ↦ ((-(bergSigma r t / (1 + t ^ 2)) : ℝ) : ℂ)) (Ioi 1) :=
      (integrableOn_bergSigma_div_one_add_sq hr0 hr1).neg.ofReal
    refine h.congr_fun (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    dsimp only; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (by linarith : t ≠ 0),
      (by exact_mod_cast (by positivity : 1 + t ^ 2 ≠ 0) : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0)]; ring
  have hsum : ∫ t in Ioi (1 : ℝ),
        ((t : ℂ) / (1 + (t : ℂ) ^ 2) - ((t : ℂ) + z)⁻¹) * ((t * bergSigma r t : ℝ) : ℂ) =
      (∫ t in Ioi (1 : ℝ),
        ((t : ℂ) / (1 + (t : ℂ) ^ 2) - ((t : ℂ) + 0)⁻¹) * ((t * bergSigma r t : ℝ) : ℂ)) +
      ∫ t in Ioi (1 : ℝ), (z / (z + (t : ℂ))) * (bergSigma r t : ℂ) := by
    rw [← integral_add hint0 (integrableOn_slitPlane_kernel_bergSigma hr0 hr1 hz)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    obtain ⟨δ, hδ, hδ_lo⟩ := slitPlane_add_real_lower_bound hz
    have hzt : z + (t : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ (hδ_lo t ht))
    push_cast; field_simp [show (t : ℂ) + z ≠ 0 by rwa [add_comm], hzt,
      Complex.ofReal_ne_zero.mpr (by linarith : t ≠ 0)]; ring
  rw [hsum] at hfr5_z; linear_combination hfr5_z - hfr5_0

/-- Real restriction of `eq:fr2`: for $0 < r < 1$ and $x > -1$,
$f_r(x) = r + \int_1^\infty \frac{x}{x + t} \sigma_r(t)\, dt$. -/
theorem bergFnReal_eq_fr2 {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : -1 < x) :
    bergFnReal r x = r + ∫ t in Ioi (1 : ℝ), (x / (x + t)) * bergSigma r t := by
  have heq := bergFn_eq_fr2 hr0 hr1 (ofReal_one_add_mem_slitPlane hx)
  rw [bergFn_ofReal_of_gt_neg_one hr0 hr1 hx] at heq
  have hint_r : IntegrableOn (fun t : ℝ ↦ (x / (x + t)) * bergSigma r t) (Ioi 1) := by
    refine ((integrableOn_bergSigma hr0 hr1).const_mul (|x| / (1 + x))).mono'
      ((measurable_const.div (measurable_const.add measurable_id)).mul
        (measurable_bergSigma r)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < x + t),
      Real.norm_of_nonneg (bergSigma_nonneg hr0 hr1)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (abs_nonneg x) (by linarith) (by linarith))
      (bergSigma_nonneg hr0 hr1)
  have hcast : ∫ t in Ioi (1 : ℝ), ((x : ℂ) / ((x : ℂ) + (t : ℂ))) * (bergSigma r t : ℂ) =
      ((∫ t in Ioi (1 : ℝ), (x / (x + t)) * bergSigma r t : ℝ) : ℂ) := by
    rw [← integral_ofReal_Ioi_one hint_r]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; push_cast; rfl
  rwa [hcast, ← Complex.ofReal_add, Complex.ofReal_inj] at heq

/-- First identity in Equation `\label{eq:sig}`:
$\int_1^\infty \sigma_r(t)\, dt = 1 - r$ for $0 < r < 1$. -/
theorem integral_bergSigma {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t in Ioi (1 : ℝ), bergSigma r t = 1 - r := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun t : ℝ ↦ ((n : ℝ) / ((n : ℝ) + t)) * bergSigma r t)
      (volume.restrict (Ioi (1 : ℝ))) := fun n ↦
    ((measurable_const.div (measurable_const.add measurable_id)).mul
      (measurable_bergSigma r)).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖((n : ℝ) / ((n : ℝ) + t)) * bergSigma r t‖ ≤ bergSigma r t := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hden : 0 < (n : ℝ) + t := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg n) hden.le)
      (bergSigma_nonneg hr0 hr1))]
    exact mul_le_of_le_one_left (bergSigma_nonneg hr0 hr1) ((div_le_one hden).mpr (by linarith))
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + t)) * bergSigma r t) atTop
        (𝓝 (bergSigma r t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hinv : Tendsto (fun n : ℕ ↦ (1 + t / (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).inv₀
        (by norm_num : (1 + 0 : ℝ) ≠ 0)
    have hfrac : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + t)) atTop (𝓝 1) := by
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
    simpa using hfrac.mul_const (bergSigma r t)
  have h_int_lim := tendsto_integral_of_dominated_convergence (bergSigma r) hmeas
    (integrableOn_bergSigma hr0 hr1) hbound hlim
  rw [show (fun n : ℕ ↦ ∫ t in Ioi (1 : ℝ), ((n : ℝ) / ((n : ℝ) + t)) * bergSigma r t) =
      fun n : ℕ ↦ bergFnReal r (n : ℝ) - r by
    ext n; linarith [bergFnReal_eq_fr2 hr0 hr1
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n : ℝ))]] at h_int_lim
  exact tendsto_nhds_unique h_int_lim
    (((tendsto_bergFnReal_atTop hr0).comp tendsto_natCast_atTop_atTop).sub_const r)

/-- **Stieltjes representation of $1 - f_r$ (`eq:fr3`):** for $0 < r < 1$ and
$1 + z \in \mathbb{C} \setminus (-\infty, 0]$,
$1 - f_r(z) = \int_1^\infty \frac{t \sigma_r(t)}{z + t}\, dt$. -/
theorem one_sub_bergFn_eq_fr3 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : 1 + z ∈ Complex.slitPlane) :
    1 - bergFn r z =
      ∫ t in Ioi (1 : ℝ), ((t * bergSigma r t : ℝ) : ℂ) / (z + (t : ℂ)) := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ (bergSigma r t : ℂ)) (Ioi 1) :=
    (integrableOn_bergSigma hr0 hr1).ofReal
  have hint2 := integrableOn_slitPlane_kernel_bergSigma hr0 hr1 hz
  rw [bergFn_eq_fr2 hr0 hr1 hz, show (1 : ℂ) - ((r : ℂ) +
      ∫ t in Ioi (1 : ℝ), (z / (z + (t : ℂ))) * (bergSigma r t : ℂ)) =
      ((1 - r : ℝ) : ℂ) - ∫ t in Ioi (1 : ℝ), (z / (z + (t : ℂ))) * (bergSigma r t : ℂ) by
      push_cast; ring,
    show ((1 - r : ℝ) : ℂ) = ∫ t in Ioi (1 : ℝ), (bergSigma r t : ℂ) by
      rw [← integral_bergSigma hr0 hr1,
        ← integral_ofReal_Ioi_one (integrableOn_bergSigma hr0 hr1)],
    ← integral_sub hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  obtain ⟨δ, hδ, hδ_lo⟩ := slitPlane_add_real_lower_bound hz
  push_cast; field_simp [norm_pos_iff.mp (lt_of_lt_of_le hδ (hδ_lo t ht))]; ring

private lemma integrableOn_mul_bergSigma_div_add {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : -1 < x) :
    IntegrableOn (fun t : ℝ ↦ (t * bergSigma r t) / (x + t)) (Ioi 1) := by
  let M : ℝ := max 1 (1 + x)⁻¹
  refine ((integrableOn_bergSigma hr0 hr1).const_mul M).mono'
    ((measurable_id.mul (measurable_bergSigma r)).div (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have hsig_nn : 0 ≤ bergSigma r t := bergSigma_nonneg hr0 hr1
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by linarith) hsig_nn) (by linarith))]
  have hfrac : t / (x + t) ≤ M := by
    rcases le_or_gt 0 x with hx0 | hx0
    · exact ((div_le_one (by linarith : 0 < x + t)).mpr (by linarith)).trans (le_max_left _ _)
    · have h1x : 0 < 1 + x := by linarith
      calc t / (x + t) ≤ t / ((1 + x) * t) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
        _ = (1 + x)⁻¹ := by field_simp [show t ≠ 0 by linarith]
        _ ≤ M := le_max_right _ _
  calc (t * bergSigma r t) / (x + t) = (t / (x + t)) * bergSigma r t := by ring
    _ ≤ M * bergSigma r t := mul_le_mul_of_nonneg_right hfrac hsig_nn

/-- Real restriction of `eq:fr3`: for $0 < r < 1$ and $x > -1$,
$1 - f_r(x) = \int_1^\infty \frac{t \sigma_r(t)}{x + t}\, dt$. -/
theorem one_sub_bergFnReal_eq_fr3 {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : -1 < x) :
    1 - bergFnReal r x = ∫ t in Ioi (1 : ℝ), (t * bergSigma r t) / (x + t) := by
  have heq := one_sub_bergFn_eq_fr3 hr0 hr1 (ofReal_one_add_mem_slitPlane hx)
  rw [bergFn_ofReal_of_gt_neg_one hr0 hr1 hx] at heq
  have hcast : ∫ t in Ioi (1 : ℝ), ((t * bergSigma r t : ℝ) : ℂ) / ((x : ℂ) + (t : ℂ)) =
      ((∫ t in Ioi (1 : ℝ), (t * bergSigma r t) / (x + t) : ℝ) : ℂ) := by
    rw [← integral_ofReal_Ioi_one (integrableOn_mul_bergSigma_div_add hr0 hr1 hx)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; push_cast; rfl
  rwa [hcast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_inj] at heq

/-! ### Spectral measures on $\mathbb{R}_{\ge 0}$ and complete Bernstein / Stieltjes theorems -/

private lemma real_toNNReal_preimage_singleton_zero_inter_Ioi :
    Real.toNNReal ⁻¹' {0} ∩ Ioi (1 : ℝ) = ∅ := by
  ext t; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Real.toNNReal_eq_zero, mem_Ioi,
    mem_empty_iff_false, iff_false, not_and]; intro _ _; linarith

/-- Spectral measure $\sigma_r(t)\, dt$ supported on $(1, \infty) \subset \mathbb{R}_{\ge 0}$
in the complete Bernstein representation of $f_r$ and $f_r(z)/z$ (`eq:fr31`). -/
def bergSigmaMeasure (r : ℝ) : Measure ℝ≥0 := Measure.map Real.toNNReal
  ((volume.restrict (Ioi (1 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (bergSigma r t)))

/-- Definitional unfolding of `bergSigmaMeasure`. -/
theorem bergSigmaMeasure_def (r : ℝ) :
    bergSigmaMeasure r = Measure.map Real.toNNReal ((volume.restrict (Ioi (1 : ℝ))).withDensity
      (fun t ↦ ENNReal.ofReal (bergSigma r t))) := by rfl

/-- Mass assigned by `bergSigmaMeasure r` to a measurable subset of $\mathbb{R}_{\ge 0}$. -/
@[simp]
theorem bergSigmaMeasure_apply (r : ℝ) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    bergSigmaMeasure r s =
      ∫⁻ t in Real.toNNReal ⁻¹' s ∩ Ioi (1 : ℝ), ENNReal.ofReal (bergSigma r t) := by
  rw [bergSigmaMeasure_def, Measure.map_apply measurable_real_toNNReal hs, withDensity_apply _
    (hs.preimage measurable_real_toNNReal), Measure.restrict_restrict
    (hs.preimage measurable_real_toNNReal)]

theorem bergSigmaMeasure_singleton_zero (r : ℝ) : bergSigmaMeasure r {0} = 0 := by
  rw [bergSigmaMeasure_apply r (measurableSet_singleton 0),
    real_toNNReal_preimage_singleton_zero_inter_Ioi, Measure.restrict_empty, lintegral_zero_measure]

theorem isFiniteMeasure_bergSigmaMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsFiniteMeasure (bergSigmaMeasure r) := ⟨by
  rw [bergSigmaMeasure_apply r MeasurableSet.univ, preimage_univ, univ_inter,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_bergSigma hr0 hr1)
      (ae_of_all _ fun _ ↦ bergSigma_nonneg hr0 hr1), integral_bergSigma hr0 hr1]
  exact ENNReal.ofReal_lt_top⟩

theorem integrable_stieltjesWeight_bergSigmaMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable TauCeti.stieltjesWeight (bergSigmaMeasure r) :=
  have := isFiniteMeasure_bergSigmaMeasure hr0 hr1
  TauCeti.integrable_stieltjesWeight (bergSigmaMeasure r)

/-- Spectral measure $t \sigma_r(t)\, dt$ supported on $(1, \infty) \subset \mathbb{R}_{\ge 0}$
in the Stieltjes representation of $1 - f_r$ (`eq:fr3`). -/
def bergMulSigmaMeasure (r : ℝ) : Measure ℝ≥0 := Measure.map Real.toNNReal
  ((volume.restrict (Ioi (1 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (t * bergSigma r t)))

/-- Definitional unfolding of `bergMulSigmaMeasure`. -/
theorem bergMulSigmaMeasure_def (r : ℝ) :
    bergMulSigmaMeasure r = Measure.map Real.toNNReal ((volume.restrict (Ioi (1 : ℝ))).withDensity
      (fun t ↦ ENNReal.ofReal (t * bergSigma r t))) := by rfl

/-- Mass assigned by `bergMulSigmaMeasure r` to a measurable subset of $\mathbb{R}_{\ge 0}$. -/
@[simp]
theorem bergMulSigmaMeasure_apply (r : ℝ) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    bergMulSigmaMeasure r s =
      ∫⁻ t in Real.toNNReal ⁻¹' s ∩ Ioi (1 : ℝ), ENNReal.ofReal (t * bergSigma r t) := by
  rw [bergMulSigmaMeasure_def, Measure.map_apply measurable_real_toNNReal hs, withDensity_apply _
    (hs.preimage measurable_real_toNNReal), Measure.restrict_restrict
    (hs.preimage measurable_real_toNNReal)]

theorem bergMulSigmaMeasure_singleton_zero (r : ℝ) : bergMulSigmaMeasure r {0} = 0 := by
  rw [bergMulSigmaMeasure_apply r (measurableSet_singleton 0),
    real_toNNReal_preimage_singleton_zero_inter_Ioi, Measure.restrict_empty, lintegral_zero_measure]

theorem integrable_stieltjesWeight_bergMulSigmaMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable TauCeti.stieltjesWeight (bergMulSigmaMeasure r) := by
  have hd : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t * bergSigma r t)) :=
    (measurable_id.mul (measurable_bergSigma r)).ennreal_ofReal
  rw [bergMulSigmaMeasure_def, integrable_map_measure
      TauCeti.measurable_stieltjesWeight.aestronglyMeasurable measurable_real_toNNReal.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' hd.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrableOn_mul_bergSigma_div_add hr0 hr1 (by norm_num : (-1 : ℝ) < 1)).congr_fun
    (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
  have hnn : 0 ≤ t * bergSigma r t := mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1)
  simp only [Function.comp_apply, TauCeti.stieltjesWeight_apply, smul_eq_mul,
    ENNReal.toReal_ofReal hnn, Real.coe_toNNReal t (by linarith)]; ring

/-- The full representing measure $\mu_r = r \delta_0 + 1_{(1, \infty)}(t)\sigma_r(t)\, dt$ on
$\mathbb{R}_{\ge 0}$ in Equation `\label{eq:fr31}`. -/
def bergMu (r : ℝ) : Measure ℝ≥0 := ENNReal.ofReal r • Measure.dirac 0 + bergSigmaMeasure r

/-- Definitional unfolding of `bergMu`. -/
theorem bergMu_def (r : ℝ) :
    bergMu r = ENNReal.ofReal r • Measure.dirac 0 + bergSigmaMeasure r := by rfl

@[simp]
theorem bergMu_apply (r : ℝ) (s : Set ℝ≥0) :
    bergMu r s = ENNReal.ofReal r * Measure.dirac 0 s + bergSigmaMeasure r s := by simp [bergMu_def]

private lemma integral_map_real_toNNReal_withDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → ℝ} (hg : Measurable g) (hg_nn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ g t)
    {f : ℝ≥0 → E} (hf : AEStronglyMeasurable f
      (Measure.map Real.toNNReal ((volume.restrict (Ioi (1 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal (g t))))) :
    ∫ t : ℝ≥0, f t ∂(Measure.map Real.toNNReal
        ((volume.restrict (Ioi (1 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (g t)))) =
      ∫ t in Ioi (1 : ℝ), g t • f t.toNNReal := by
  rw [integral_map measurable_real_toNNReal.aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [ENNReal.toReal_ofReal (hg_nn t ht)]

/-- **Stieltjes representation of $f_r(z) / z$ (`eq:fr31`):** for $0 < r < 1$,
$1 + z \in \mathbb{C} \setminus (-\infty, 0]$, and $z \neq 0$,
$f_r(z) / z = \int_{[0, \infty)} (z + t)^{-1}\, d\mu_r(t)$. -/
theorem bergFn_div_eq_fr31 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : 1 + z ∈ Complex.slitPlane) (hz0 : z ≠ 0) :
    bergFn r z / z = ∫ t : ℝ≥0, (z + (t : ℂ))⁻¹ ∂(bergMu r) := by
  have := isFiniteMeasure_bergSigmaMeasure hr0 hr1
  have hmeas_inv : Measurable (fun t : ℝ≥0 ↦ (z + (t : ℂ))⁻¹) := (measurable_const.add
    (Complex.continuous_ofReal.measurable.comp NNReal.continuous_coe.measurable)).inv
  have hdirac_int : Integrable (fun t : ℝ≥0 ↦ (z + (t : ℂ))⁻¹)
      (ENNReal.ofReal r • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hsig_ae : ∀ᵐ t ∂(bergSigmaMeasure r), (1 : ℝ≥0) < t := by
    rw [ae_iff, show {t : ℝ≥0 | ¬ ((1 : ℝ≥0) < t)} = (Ioi (1 : ℝ≥0))ᶜ from rfl,
      bergSigmaMeasure_apply r measurableSet_Ioi.compl,
      show Real.toNNReal ⁻¹' (Ioi (1 : ℝ≥0))ᶜ ∩ Ioi (1 : ℝ) = ∅ by
        ext t; simp [Real.toNNReal_le_one], Measure.restrict_empty, lintegral_zero_measure]
  have hsig_int : Integrable (fun t : ℝ≥0 ↦ (z + (t : ℂ))⁻¹) (bergSigmaMeasure r) := by
    obtain ⟨δ, hδ, hδ_lo⟩ := slitPlane_add_real_lower_bound hz
    refine (integrable_const δ⁻¹).mono' hmeas_inv.aestronglyMeasurable ?_
    filter_upwards [hsig_ae] with t (ht : (1 : ℝ≥0) < t)
    rw [norm_inv]
    exact inv_anti₀ hδ (hδ_lo (t : ℝ) (by simpa using NNReal.coe_lt_coe.mpr ht))
  rw [bergMu_def, integral_add_measure hdirac_int hsig_int, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal hr0.le, NNReal.coe_zero, Complex.ofReal_zero, add_zero,
    Complex.real_smul, bergSigmaMeasure_def, integral_map_real_toNNReal_withDensity
      (measurable_bergSigma r) (fun _ _ ↦ bergSigma_nonneg hr0 hr1)
      (by simpa [bergSigmaMeasure_def] using hmeas_inv.aestronglyMeasurable)]
  have hreal_int : ∫ t in Ioi (1 : ℝ), bergSigma r t • (z + (t.toNNReal : ℂ))⁻¹ =
      ∫ t in Ioi (1 : ℝ), ((z / (z + (t : ℂ))) * (bergSigma r t : ℂ)) / z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    obtain ⟨δ, hδ, hδ_lo⟩ := slitPlane_add_real_lower_bound hz
    rw [Real.coe_toNNReal t (by linarith), Complex.real_smul]
    field_simp [hz0, norm_pos_iff.mp (lt_of_lt_of_le hδ (hδ_lo t ht))]
  rw [hreal_int, integral_div, bergFn_eq_fr2 hr0 hr1 hz, add_div]; ring

/-- For $0 < r < 1$, `bergFnReal r` has the exact complete Bernstein representation
with representing measure `bergSigmaMeasure r` and parameters $(a, b) = (r, 0)$. -/
theorem representsCompleteBernstein_bergFnReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.RepresentsCompleteBernstein (bergSigmaMeasure r) r.toNNReal 0 (bergFnReal r) := by
  refine TauCeti.representsCompleteBernstein_iff.mpr
    ⟨bergSigmaMeasure_singleton_zero r, integrable_stieltjesWeight_bergSigmaMeasure hr0 hr1, ?_⟩
  intro x hx
  rw [TauCeti.stieltjesBernsteinTransform_apply, NNReal.coe_zero, zero_mul, add_zero,
    Real.coe_toNNReal r hr0.le, bergFnReal_eq_fr2 hr0 hr1 (by linarith [mem_Ici.mp hx])]
  congr 1
  have hmeas : Measurable (fun t : ℝ≥0 ↦ x / (x + (t : ℝ))) :=
    measurable_const.div (measurable_const.add NNReal.continuous_coe.measurable)
  rw [bergSigmaMeasure_def, integral_map_real_toNNReal_withDensity (measurable_bergSigma r)
    (fun _ _ ↦ bergSigma_nonneg hr0 hr1)
    (by simpa [bergSigmaMeasure_def] using hmeas.aestronglyMeasurable)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  rw [Real.coe_toNNReal t (by linarith), smul_eq_mul]; ring

/-- **Theorem (`thm:main0` / `thm:main1` / Abstract):** for every $0 \le r \le 1$, `bergFnReal r`
is a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_bergFnReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    TauCeti.IsCompleteBernsteinFunction (bergFnReal r) := by
  rcases hr0.eq_or_lt with rfl | hr0'
  · refine (TauCeti.isCompleteBernsteinFunction_const le_rfl).congr fun x _ ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx0 <;> simp [bergFnReal_of_ne_zero, *]
  · rcases hr1.eq_or_lt with rfl | hr1'
    · exact (TauCeti.isCompleteBernsteinFunction_const zero_le_one).congr fun x hx ↦
        bergFnReal_one (by linarith [mem_Ici.mp hx])
    · exact TauCeti.isCompleteBernsteinFunction_iff.mpr
        ⟨r.toNNReal, 0, bergSigmaMeasure r, representsCompleteBernstein_bergFnReal hr0' hr1'⟩

/-- For $0 < r < 1$, $1 - f_r$ has the exact Stieltjes representation (`eq:fr3`) with measure
`bergMulSigmaMeasure r` and $(a, b) = (0, 0)$. -/
theorem representsStieltjes_one_sub_bergFnReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.RepresentsStieltjes (bergMulSigmaMeasure r) 0 0 (fun x ↦ 1 - bergFnReal r x) := by
  refine TauCeti.representsStieltjes_iff.mpr
    ⟨bergMulSigmaMeasure_singleton_zero r, integrable_stieltjesWeight_bergMulSigmaMeasure hr0 hr1,
      fun x hx ↦ ?_⟩
  rw [NNReal.coe_zero, zero_div, zero_add, zero_add,
    one_sub_bergFnReal_eq_fr3 hr0 hr1 (by linarith)]
  have hmeas : Measurable (fun t : ℝ≥0 ↦ (x + (t : ℝ))⁻¹) :=
    (measurable_const.add NNReal.continuous_coe.measurable).inv
  have hmul_m : Measurable fun t : ℝ ↦ t * bergSigma r t :=
    measurable_id.mul (measurable_bergSigma r)
  rw [bergMulSigmaMeasure_def, integral_map_real_toNNReal_withDensity hmul_m
    (fun t (ht : 1 < t) ↦ mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1))
    (by simpa [bergMulSigmaMeasure_def] using hmeas.aestronglyMeasurable)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  rw [Real.coe_toNNReal t (by linarith), smul_eq_mul]; ring

/-- For $0 \le r \le 1$, $1 - f_r$ is a Stieltjes function. -/
theorem isStieltjesFunction_one_sub_bergFnReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    TauCeti.IsStieltjesFunction (fun x ↦ 1 - bergFnReal r x) := by
  rcases hr0.eq_or_lt with rfl | hr0'
  · refine (TauCeti.isStieltjesFunction_const zero_le_one).congr fun x hx ↦ ?_
    simp [bergFnReal_of_ne_zero 0 (mem_Ioi.mp hx).ne']
  · rcases hr1.eq_or_lt with rfl | hr1'
    · refine TauCeti.isStieltjesFunction_zero.congr fun x hx ↦ ?_
      simp [bergFnReal_one (by linarith [mem_Ioi.mp hx])]
    · exact TauCeti.isStieltjesFunction_iff.mpr
        ⟨0, 0, bergMulSigmaMeasure r, representsStieltjes_one_sub_bergFnReal hr0' hr1'⟩

/-- For $0 < r < 1$, $f_r(x) / x$ has the exact Stieltjes representation (`eq:fr31`) with
measure `bergSigmaMeasure r` and $(a, b) = (r, 0)$. -/
theorem representsStieltjes_bergFnReal_div {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.RepresentsStieltjes (bergSigmaMeasure r) r.toNNReal 0 (fun x ↦ bergFnReal r x / x) :=
  (representsCompleteBernstein_bergFnReal hr0 hr1).representsStieltjes_div

/-- For $0 \le r \le 1$, $f_r(x) / x$ is a Stieltjes function. -/
theorem isStieltjesFunction_bergFnReal_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    TauCeti.IsStieltjesFunction (fun x ↦ bergFnReal r x / x) :=
  (isCompleteBernsteinFunction_bergFnReal hr0 hr1).isStieltjesFunction_div

/-! ### Monotonicity, strict concavity, endpoint limit, and `eq:cor2` -/

private lemma setIntegral_Ioi_one_pos_of_nonneg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioi 1)) (hf_nn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ f t)
    (hf_pos : ∀ t ∈ Ioo (1 : ℝ) r⁻¹, 0 < f t) :
    0 < ∫ t in Ioi (1 : ℝ), f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn) hf_int]
  refine lt_of_lt_of_le (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ((one_lt_inv₀ hr0).mpr hr1)))
    (measure_mono fun t ht ↦ ⟨(hf_pos t ht).ne', ht.1⟩)

private lemma convex_inv_add_ident {x y a b t s : ℝ} (hab : a + b = 1)
    (hxt : 0 < x + t) (hyt : 0 < y + t) (hc : 0 < a * x + b * y + t) :
    a * (s / (x + t)) + b * (s / (y + t)) - s / (a * x + b * y + t) =
      s * (a * b * (x - y) ^ 2) / ((x + t) * (y + t) * (a * x + b * y + t)) := by
  have hb : b = 1 - a := by linarith
  subst hb; field_simp [hxt.ne', hyt.ne', hc.ne']; ring

/-- For $0 < r < 1$, `bergFnReal r` is strictly increasing on $(-1, \infty)$. -/
theorem strictMonoOn_bergFnReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictMonoOn (bergFnReal r) (Ioi (-1 : ℝ)) := by
  intro x hx y hy hxy
  rw [← sub_pos]
  have hint_x := integrableOn_mul_bergSigma_div_add hr0 hr1 (mem_Ioi.mp hx)
  have hint_y := integrableOn_mul_bergSigma_div_add hr0 hr1 (mem_Ioi.mp hy)
  rw [show bergFnReal r y - bergFnReal r x =
      ∫ t in Ioi (1 : ℝ), (t * bergSigma r t) / (x + t) - (t * bergSigma r t) / (y + t) by
    rw [integral_sub hint_x hint_y, ← one_sub_bergFnReal_eq_fr3 hr0 hr1 (mem_Ioi.mp hx),
      ← one_sub_bergFnReal_eq_fr3 hr0 hr1 (mem_Ioi.mp hy)]; ring]
  refine setIntegral_Ioi_one_pos_of_nonneg hr0 hr1 (hint_x.sub hint_y) ?_ ?_
  · intro t (ht : 1 < t)
    have hsig : 0 ≤ t * bergSigma r t := mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1)
    exact sub_nonneg.mpr
      (div_le_div_of_nonneg_left hsig (by linarith [mem_Ioi.mp hx]) (by linarith))
  · intro t ht
    have hsig : 0 < t * bergSigma r t :=
      mul_pos (by linarith [ht.1]) (bergSigma_pos_of_Ioo hr0 ht.1 ht.2)
    exact sub_pos.mpr
      (div_lt_div_of_pos_left hsig (by linarith [mem_Ioi.mp hx, ht.1]) (by linarith))

/-- For $0 < r < 1$, `bergFnReal r` is strictly concave on $(-1, \infty)$. -/
theorem strictConcaveOn_bergFnReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictConcaveOn ℝ (Ioi (-1 : ℝ)) (bergFnReal r) := by
  refine ⟨convex_Ioi (-1 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hconv : a * x + b * y ∈ Ioi (-1 : ℝ) := (convex_Ioi (-1 : ℝ)) hx hy ha.le hb.le hab
  have hint_x := integrableOn_mul_bergSigma_div_add hr0 hr1 (mem_Ioi.mp hx)
  have hint_y := integrableOn_mul_bergSigma_div_add hr0 hr1 (mem_Ioi.mp hy)
  have hint_c := integrableOn_mul_bergSigma_div_add hr0 hr1 (mem_Ioi.mp hconv)
  have hint_xy : IntegrableOn (fun t : ℝ ↦
      a * ((t * bergSigma r t) / (x + t)) + b * ((t * bergSigma r t) / (y + t))) (Ioi 1) :=
    (hint_x.const_mul a).add (hint_y.const_mul b)
  have hsplit : ∫ t in Ioi (1 : ℝ),
        a * ((t * bergSigma r t) / (x + t)) + b * ((t * bergSigma r t) / (y + t)) -
          (t * bergSigma r t) / (a * x + b * y + t) =
      a * (∫ t in Ioi (1 : ℝ), (t * bergSigma r t) / (x + t)) +
        b * (∫ t in Ioi (1 : ℝ), (t * bergSigma r t) / (y + t)) -
        ∫ t in Ioi (1 : ℝ), (t * bergSigma r t) / (a * x + b * y + t) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_x.const_mul a) (hint_y.const_mul b), ← integral_sub hint_xy hint_c]
  have hcomb : bergFnReal r (a • x + b • y) - (a • bergFnReal r x + b • bergFnReal r y) =
      ∫ t in Ioi (1 : ℝ),
        a * ((t * bergSigma r t) / (x + t)) + b * ((t * bergSigma r t) / (y + t)) -
          (t * bergSigma r t) / (a * x + b * y + t) := by
    rw [hsplit, ← one_sub_bergFnReal_eq_fr3 hr0 hr1 (mem_Ioi.mp hx),
      ← one_sub_bergFnReal_eq_fr3 hr0 hr1 (mem_Ioi.mp hy),
      ← one_sub_bergFnReal_eq_fr3 hr0 hr1 (mem_Ioi.mp hconv)]
    simp only [smul_eq_mul]
    have hb : b = 1 - a := by linarith
    subst hb; ring
  rw [← sub_pos, hcomb]
  refine setIntegral_Ioi_one_pos_of_nonneg hr0 hr1 (hint_xy.sub hint_c) ?_ ?_
  · intro t (ht : 1 < t)
    have hxt : 0 < x + t := by linarith [mem_Ioi.mp hx]
    have hyt : 0 < y + t := by linarith [mem_Ioi.mp hy]
    have hc : 0 < a * x + b * y + t := by linarith [mem_Ioi.mp hconv]
    have hsig : 0 ≤ t * bergSigma r t := mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1)
    rw [convex_inv_add_ident hab hxt hyt hc]; positivity
  · intro t ht
    have hxt : 0 < x + t := by linarith [mem_Ioi.mp hx, ht.1]
    have hyt : 0 < y + t := by linarith [mem_Ioi.mp hy, ht.1]
    have hc : 0 < a * x + b * y + t := by linarith [mem_Ioi.mp hconv, ht.1]
    have hsig : 0 < t * bergSigma r t :=
      mul_pos (by linarith [ht.1]) (bergSigma_pos_of_Ioo hr0 ht.1 ht.2)
    have hxy_sq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    rw [convex_inv_add_ident hab hxt hyt hc]; positivity

/-- For $0 < r < 1$, $\lim_{x \to -1^+} f_r(x) = 0$. -/
theorem tendsto_bergFnReal_nhdsGT_neg_one {r : ℝ} :
    0 < r → r < 1 → Tendsto (bergFnReal r) (𝓝[>] (-1)) (𝓝 0) := by
  intro _ hr1
  have hnum : Tendsto (fun x : ℝ ↦ Real.log (1 + r * x)) (𝓝[>] (-1)) (𝓝 (Real.log (1 - r))) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Real.log (1 + r * x)) (-1) :=
      (Real.continuousAt_log (by linarith)).comp (by fun_prop)
    simpa [mul_neg, mul_one, ← sub_eq_add_neg] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝[>] (-1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ ↦ 1 + x) (-1) := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : -1 < x); exact mem_Ioi.mpr (by linarith)
  refine (hnum.div_atBot (Real.tendsto_log_nhdsGT_zero.comp hsub)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with x hx
  exact (bergFnReal_of_ne_zero r hx.2.ne).symm

/-- **Upper-half-plane argument inequality (`eq:cor2`):** for $0 < r < 1$ and $z \in \mathbb{H}$,
$\log|1 + r z|\, \mathrm{Arg}(1 + z) < \log|1 + z|\, \mathrm{Arg}(1 + r z)$. -/
theorem bergFn_cor2 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Real.log ‖1 + (r : ℂ) * z‖ * Complex.arg (1 + z) <
      Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z) := by
  have him_pos := im_bergFn_pos hr0 hr1 hz
  rw [im_bergFn_eq hz] at him_pos
  by_contra! hle
  have hdiv := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
    (by positivity : 0 ≤ Real.log ‖1 + z‖ ^ 2 + Complex.arg (1 + z) ^ 2)
  linarith

end Papers.arxiv_2402_08378

end

end
