module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, "Bounds and
   Approximations for the Distribution of a Sum of Lognormal Random Variables", arXiv:2405.09283
   (v1), https://arxiv.org/abs/2405.09283. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09283.ShiftedLogNormalProduct
public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.MellinTransform.Inversion

import PaperLib.Analysis.MellinTransform.Differential
import Mathlib.Analysis.Convolution
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Mellin Convolution and Mellin Inversion for Shifted Lognormal Products (`arXiv:2405.09283`)

This module formalizes Section II.D ("Computation of the Bound", lines 219–256, Eqs. (29)–(34))
of Fredrik Berggren, *Bounds and Approximations for the Distribution of a Sum of Lognormal Random
Variables* (`arXiv:2405.09283v1`), under standard Lean axioms.

## Main declarations and source correspondence

`Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`
(`arXiv:2405.09283v1`, Section II.D, lines 219–256):

* **Lines 220–224 & 244, Eq. (29) (`\label{eq:conv}`)**: `prodShiftedLogNormalPDFReal`,
  `iidProdShiftedLogNormalPDFReal`, support vanishing `prodShiftedLogNormalPDFReal_of_le` and
  `iidProdShiftedLogNormalPDFReal_of_le`, finite-range reductions
  `prodShiftedLogNormalPDFReal_succ_succ_eq_integral_Ioc`,
  `prodShiftedLogNormalPDFReal_succ_succ_eq_intervalIntegral`,
  `iidProdShiftedLogNormalPDFReal_succ_succ_eq_integral_Ioc`, and
  `iidProdShiftedLogNormalPDFReal_succ_succ_eq_intervalIntegral`, continuity
  `continuousOn_prodShiftedLogNormalPDFReal_Ioi`, Lebesgue density bridge
  `prodShiftedLogNormalMeasure_eq_withDensity`, and unconditional CDF integral formulas
  `cdf_prodShiftedLogNormalMeasure_eq_integral_pdf` and
  `cdf_map_prodShiftedLogNormal_eq_integral_pdf`.
* **Lines 224–227, Eq. (30) (`\label{eq:mellin1}`)**: `shiftedLogNormalMellin`,
  `shiftedLogNormalMellin_def`, `shiftedLogNormalMellin_eq_integral_Ioi_delta`.
* **Lines 228–240, Eqs. (31)–(33) and fundamental strip $(-\infty, \infty)$**:
  `continuous_shiftedLogNormalPDFReal`, `differentiable_shiftedLogNormalPDFReal`,
  `shiftedLogNormalPDFReal_eq_rpow_quadratic_log`, super-polynomial decay
  `shiftedLogNormalPDFReal_isBigO_sub_rpow_nhdsGT`, `shiftedLogNormalPDFReal_isBigO_rpow_atTop`,
  and `shiftedLogNormalPDFReal_isBigO_rpow_nhdsGT`, repaired quadratic-logarithmic bounds
  `shiftedLogNormalPDFReal_isBigO_sub_rpow_neg_mul_log_nhdsGT` and
  `shiftedLogNormalPDFReal_isBigO_rpow_neg_mul_log_atTop`, counterexamples
  `not_shiftedLogNormalPDFReal_isBigO_sub_rpow_neg_log_nhdsGT` and
  `not_shiftedLogNormalPDFReal_isBigO_rpow_neg_log_atTop`, and full-plane fundamental strip
  `mellinConvergent_shiftedLogNormalPDFReal` and `mellinDomain_shiftedLogNormalPDFReal_eq_univ`.
* **Lines 240–246, Eq. (34) (`\label{eq:mellin2}`)**:
  `mellinConvergent_prodShiftedLogNormalPDFReal`,
  `mellinDomain_prodShiftedLogNormalPDFReal_eq_univ`, `mellin_prodShiftedLogNormalPDFReal`,
  `mellin_iidProdShiftedLogNormalPDFReal`, `verticalIntegrable_shiftedLogNormalMellin`,
  `verticalIntegrable_prod_shiftedLogNormalMellin`,
  `verticalIntegrable_shiftedLogNormalMellin_pow`,
  `eqOn_Ioi_prodShiftedLogNormalPDFReal_of_mellin_eq`, `mellinInv_prod_shiftedLogNormalMellin_eq`,
  `mellinInv_iidProd_shiftedLogNormalMellin_eq`,
  `tendsto_verticalIntegral_prod_shiftedLogNormalMellin_eq`, and
  `tendsto_verticalIntegral_shiftedLogNormalMellin_pow_eq`.

## Formalization notes

* **Lines 229–239, Eqs. (31)–(33) (`arXiv:2405.09283v1`, Section II.D)**: Writing the Gaussian
  factor $\exp(-(\ln(y - \delta) - \mu)^2 / (2\sigma^2))$ of Eq. (10) in base $y - \delta$ gives
  exponent $-\ln(y - \delta) / (2\sigma^2) + \mu / \sigma^2 - 1$ (up to
  $\exp(-\mu^2/(2\sigma^2))$, see `shiftedLogNormalPDFReal_eq_rpow_quadratic_log`), whereas Eqs.
  (31)–(33) omit $(2\sigma^2)^{-1}$ and assert
  $f_Y(y, \delta) = \mathcal{O}((y - \delta)^{-\ln(y - \delta)})$ as $y \to \delta^+$ and
  $f_Y(y, \delta) = \mathcal{O}(y^{-\ln y})$ as $y \to \infty$. Whenever $2\sigma^2 > 1$ (e.g.
  $\mu = 0, \sigma = 1$, used in Fig. 1 on line 251), both literal Eq. (33)
  Big-O bounds fail (`not_shiftedLogNormalPDFReal_isBigO_sub_rpow_neg_log_nhdsGT`,
  `not_shiftedLogNormalPDFReal_isBigO_rpow_neg_log_atTop`), while the scaled bounds with any
  $c < (2\sigma^2)^{-1}$ hold and preserve the $(-\infty, \infty)$ fundamental strip
  (`mellinDomain_shiftedLogNormalPDFReal_eq_univ`).
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Convolution ENNReal FourierTransform NNReal Topology

namespace Papers.arxiv_2405_09283

/-! ### Endpoint decay, smoothness, and Erratum #3 for `shiftedLogNormalPDFReal` -/

private lemma tendsto_pow_mul_exp_linear_sub_sq_atTop {w : ℝ} (hw : 0 < w) (A : ℝ) (p : ℕ) :
    Tendsto (fun u : ℝ ↦ u ^ p * Real.exp (A * u - u ^ 2 / (2 * w))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p)
    ((eventually_ge_atTop (0 : ℝ)).mono fun u _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (max 0 (2 * w * (|A| + 1)))] with u hu
  have hu0 : 0 ≤ u := le_trans (le_max_left _ _) hu
  have huA : 2 * w * (|A| + 1) ≤ u := le_trans (le_max_right _ _) hu
  have hA : A ≤ |A| := le_abs_self A
  have hlin : (A + 1) * u ≤ u ^ 2 / (2 * w) := by
    rw [le_div_iff₀ (by positivity)]
    calc (A + 1) * u * (2 * w) ≤ (|A| + 1) * u * (2 * w) := by gcongr
      _ = u * (2 * w * (|A| + 1)) := by ring
      _ ≤ u ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left huA hu0
  have hexp : A * u - u ^ 2 / (2 * w) ≤ -u := by linarith
  gcongr

private lemma tendsto_rpow_mul_abs_log_pow_exp_atTop (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (a : ℝ) (p : ℕ) :
    Tendsto (fun t : ℝ ↦
      t ^ a * |Real.log t - m| ^ p * Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ))))
      atTop (𝓝 0) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsub : Tendsto (fun t : ℝ ↦ Real.log t - m) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := -m))
  have hmain := ((tendsto_pow_mul_exp_linear_sub_sq_atTop hv_pos a p).comp hsub).const_mul
    (Real.exp (a * m))
  rw [mul_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (Real.exp m))] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hlog : 0 ≤ Real.log t - m := by
    have := Real.log_lt_log (Real.exp_pos m) (lt_of_le_of_lt (le_max_right _ _) ht)
    rw [Real.log_exp] at this; linarith
  dsimp only [Function.comp_apply]
  rw [abs_of_nonneg hlog, Real.rpow_def_of_pos ht0,
    show Real.exp (a * m) * ((Real.log t - m) ^ p *
        Real.exp (a * (Real.log t - m) - (Real.log t - m) ^ 2 / (2 * (v : ℝ)))) =
      (Real.log t - m) ^ p * (Real.exp (a * m) *
        Real.exp (a * (Real.log t - m) - (Real.log t - m) ^ 2 / (2 * (v : ℝ)))) by ring,
    show Real.exp (Real.log t * a) * (Real.log t - m) ^ p *
        Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ))) =
      (Real.log t - m) ^ p * (Real.exp (Real.log t * a) *
        Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ)))) by ring,
    ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

private lemma tendsto_rpow_mul_abs_log_pow_exp_nhdsGT_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (b : ℝ) (p : ℕ) :
    Tendsto (fun t : ℝ ↦
      t ^ (-b) * |Real.log t - m| ^ p * Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ))))
      (𝓝[>] 0) (𝓝 0) := by
  refine ((tendsto_rpow_mul_abs_log_pow_exp_atTop (-m) hv b p).comp
    tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [Function.comp_apply]
  have hlog : Real.log t⁻¹ - -m = -(Real.log t - m) := by rw [Real.log_inv]; ring
  rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, hlog, abs_neg, neg_sq]

private def logNormalPolyAux (m : ℝ) (v : ℝ≥0) (k : ℕ) (c₀ c₁ c₂ : ℝ) (t : ℝ) : ℝ :=
  if 0 < t then
    (t⁻¹) ^ k * (c₀ + c₁ * (Real.log t - m) + c₂ * (Real.log t - m) ^ 2) *
      Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ)))
  else 0

private lemma norm_rpow_mul_logNormalPolyAux_le {m : ℝ} {v : ℝ≥0} {k : ℕ} {c₀ c₁ c₂ r t : ℝ}
    (ht : 0 < t) :
    ‖t ^ r * logNormalPolyAux m v k c₀ c₁ c₂ t‖ ≤
      |c₀| * (t ^ (r - k) * |Real.log t - m| ^ 0 *
          Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ)))) +
      |c₁| * (t ^ (r - k) * |Real.log t - m| ^ 1 *
          Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ)))) +
      |c₂| * (t ^ (r - k) * |Real.log t - m| ^ 2 *
          Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ)))) := by
  have hite : logNormalPolyAux m v k c₀ c₁ c₂ t =
      (t⁻¹) ^ k * (c₀ + c₁ * (Real.log t - m) + c₂ * (Real.log t - m) ^ 2) *
        Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ))) := by simp [logNormalPolyAux, ht]
  have hrpow : t ^ r * (t⁻¹) ^ k = t ^ (r - k) := by
    rw [inv_pow, ← Real.rpow_natCast t k, ← Real.rpow_neg ht.le, ← Real.rpow_add ht,
      sub_eq_add_neg]
  rw [hite, Real.norm_eq_abs, pow_zero, mul_one, pow_one, sq_abs, ← mul_assoc (t ^ r),
    ← mul_assoc (t ^ r), hrpow, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
    abs_of_pos (Real.exp_pos _)]
  have htri : |c₀ + c₁ * (Real.log t - m) + c₂ * (Real.log t - m) ^ 2| ≤
      |c₀| + |c₁| * |Real.log t - m| + |c₂| * (Real.log t - m) ^ 2 := by
    calc |c₀ + c₁ * (Real.log t - m) + c₂ * (Real.log t - m) ^ 2|
      _ ≤ |c₀| + |c₁ * (Real.log t - m)| + |c₂ * (Real.log t - m) ^ 2| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = |c₀| + |c₁| * |Real.log t - m| + |c₂| * (Real.log t - m) ^ 2 := by
        rw [abs_mul, abs_mul, abs_sq]
  calc t ^ (r - k) * |c₀ + c₁ * (Real.log t - m) + c₂ * (Real.log t - m) ^ 2| *
        Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ)))
    _ ≤ t ^ (r - k) * (|c₀| + |c₁| * |Real.log t - m| + |c₂| * (Real.log t - m) ^ 2) *
        Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ))) := by gcongr
    _ = _ := by ring

private lemma tendsto_rpow_mul_logNormalPolyAux_nhdsGT_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (k : ℕ) (c₀ c₁ c₂ r : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ r * logNormalPolyAux m v k c₀ c₁ c₂ t) (𝓝[>] 0) (𝓝 0) := by
  have hsum := (((tendsto_rpow_mul_abs_log_pow_exp_nhdsGT_zero m hv (k - r) 0).const_mul |c₀|).add
    ((tendsto_rpow_mul_abs_log_pow_exp_nhdsGT_zero m hv (k - r) 1).const_mul |c₁|)).add
    ((tendsto_rpow_mul_abs_log_pow_exp_nhdsGT_zero m hv (k - r) 2).const_mul |c₂|)
  simp only [mul_zero, add_zero, neg_sub] at hsum
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin] with _ ht
  exact norm_rpow_mul_logNormalPolyAux_le ht

private lemma tendsto_rpow_mul_logNormalPolyAux_atTop (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (k : ℕ) (c₀ c₁ c₂ r : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ r * logNormalPolyAux m v k c₀ c₁ c₂ t) atTop (𝓝 0) := by
  have hsum := (((tendsto_rpow_mul_abs_log_pow_exp_atTop m hv (r - k) 0).const_mul |c₀|).add
    ((tendsto_rpow_mul_abs_log_pow_exp_atTop m hv (r - k) 1).const_mul |c₁|)).add
    ((tendsto_rpow_mul_abs_log_pow_exp_atTop m hv (r - k) 2).const_mul |c₂|)
  simp only [mul_zero, add_zero] at hsum
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  exact (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ norm_rpow_mul_logNormalPolyAux_le ht

private lemma tendsto_nhds_zero_of_le_zero_of_nhdsGT {g : ℝ → ℝ}
    (hle : ∀ t ≤ 0, g t = 0) (hgt : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Tendsto g (𝓝 0) (𝓝 0) := by
  have huniv : (𝓝 (0 : ℝ)) = 𝓝[≤] 0 ⊔ 𝓝[>] 0 := by
    rw [← nhdsWithin_univ (0 : ℝ), ← Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union]
  nth_rw 1 [huniv]
  exact tendsto_sup.mpr ⟨(tendsto_const_nhds (x := (0 : ℝ))).congr'
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ (hle t ht).symm)), hgt⟩

private lemma continuous_logNormalPolyAux (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (k : ℕ) (c₀ c₁ c₂ : ℝ) :
    Continuous (logNormalPolyAux m v k c₀ c₁ c₂) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      ((eventually_lt_nhds ht).mono fun u hu ↦ by simp [logNormalPolyAux, not_lt.mpr hu.le])
  · rw [ContinuousAt, show logNormalPolyAux m v k c₀ c₁ c₂ 0 = 0 by simp [logNormalPolyAux]]
    refine tendsto_nhds_zero_of_le_zero_of_nhdsGT
      (fun u hu ↦ by simp [logNormalPolyAux, not_lt.mpr hu]) ?_
    simpa using tendsto_rpow_mul_logNormalPolyAux_nhdsGT_zero m hv k c₀ c₁ c₂ 0
  · have hcont : ContinuousAt (fun u : ℝ ↦
        (u⁻¹) ^ k * (c₀ + c₁ * (Real.log u - m) + c₂ * (Real.log u - m) ^ 2) *
          Real.exp (-(Real.log u - m) ^ 2 / (2 * (v : ℝ)))) t := by fun_prop (disch := positivity)
    exact hcont.congr ((eventually_gt_nhds ht).mono fun u hu ↦ by simp [logNormalPolyAux, hu])

private lemma hasDerivAt_logNormalPolyAux (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (k : ℕ) (c₀ c₁ : ℝ) (t : ℝ) :
    HasDerivAt (logNormalPolyAux m v k c₀ c₁ 0)
      (logNormalPolyAux m v (k + 1) (-(k : ℝ) * c₀ + c₁)
        (-(k : ℝ) * c₁ - c₀ / (v : ℝ)) (-c₁ / (v : ℝ)) t) t := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [logNormalPolyAux, not_lt.mpr ht.le, ite_false]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun u hu ↦ by simp [logNormalPolyAux, not_lt.mpr hu.le])
  · have h0 : logNormalPolyAux m v k c₀ c₁ 0 0 = 0 := by simp [logNormalPolyAux]
    have h0' : logNormalPolyAux m v (k + 1) (-(k : ℝ) * c₀ + c₁)
        (-(k : ℝ) * c₁ - c₀ / (v : ℝ)) (-c₁ / (v : ℝ)) 0 = 0 := by simp [logNormalPolyAux]
    rw [h0', hasDerivAt_iff_tendsto_slope_zero]
    refine (tendsto_nhds_zero_of_le_zero_of_nhdsGT
      (fun u hu ↦ by simp [logNormalPolyAux, not_lt.mpr hu]) ?_).mono_left nhdsWithin_le_nhds
    refine (tendsto_rpow_mul_logNormalPolyAux_nhdsGT_zero m hv k c₀ c₁ 0 (-1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (_ : 0 < u)
    simp [h0, Real.rpow_neg_one]
  · have ht_ne : t ≠ 0 := ht.ne'
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log u - m) t⁻¹ t :=
      (Real.hasDerivAt_log ht_ne).sub_const m
    have hprod := (((hasDerivAt_inv ht_ne).fun_pow k).fun_mul
      (((hlog.const_mul c₁).const_add c₀).fun_add ((hlog.fun_pow 2).const_mul 0))).fun_mul
      ((((hlog.fun_pow 2).fun_neg).div_const (2 * (v : ℝ))).exp)
    refine (hprod.congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun u hu ↦ by simp [logNormalPolyAux, hu])).congr_deriv ?_
    simp only [logNormalPolyAux, ht, ite_true]
    rcases k with _ | k
    · simp only [Nat.cast_zero, zero_mul, pow_zero, zero_add, pow_one]
      field_simp [ht_ne, hv_ne]; ring
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [ht_ne, hv_ne]; ring

private lemma logNormalPDFReal_eq_polyAux (m : ℝ) (v : ℝ≥0) :
    logNormalPDFReal m v = logNormalPolyAux m v 1 (√(2 * π * (v : ℝ)))⁻¹ 0 0 := by
  ext t
  by_cases ht : 0 < t
  · rw [logNormalPDFReal_of_pos ht]
    simp [logNormalPolyAux, ht, mul_inv_rev, mul_comm, mul_left_comm]
  · rw [logNormalPDFReal_of_nonpos (not_lt.mp ht)]
    simp [logNormalPolyAux, ht]

/-- For nonzero log-variance `v ≠ 0`, `shiftedLogNormalPDFReal m v δ` is continuous on all of `ℝ`
(vanishing smoothly at the threshold `y = δ`). -/
theorem continuous_shiftedLogNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    Continuous (shiftedLogNormalPDFReal m v δ) := by
  have heq : shiftedLogNormalPDFReal m v δ =
      fun y ↦ logNormalPolyAux m v 1 (√(2 * π * (v : ℝ)))⁻¹ 0 0 (y - δ) := by
    ext y; rw [shiftedLogNormalPDFReal_def, logNormalPDFReal_eq_polyAux]
  rw [heq]
  exact (continuous_logNormalPolyAux m hv 1 _ 0 0).comp (continuous_id.sub continuous_const)

/-- For nonzero log-variance `v ≠ 0`, `shiftedLogNormalPDFReal m v δ` is everywhere real
differentiable on `ℝ`. -/
theorem differentiable_shiftedLogNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    Differentiable ℝ (shiftedLogNormalPDFReal m v δ) := by
  intro y
  have heq : shiftedLogNormalPDFReal m v δ =
      fun u ↦ logNormalPolyAux m v 1 (√(2 * π * (v : ℝ)))⁻¹ 0 0 (u - δ) := by
    ext u; rw [shiftedLogNormalPDFReal_def, logNormalPDFReal_eq_polyAux]
  rw [heq]
  exact ((hasDerivAt_logNormalPolyAux m hv 1 _ 0 (y - δ)).comp y
    ((hasDerivAt_id y).sub_const δ)).differentiableAt

/-- Expressing `shiftedLogNormalPDFReal m v δ y` on `(δ, ∞)` (`v ≠ 0`) as a power of `y - δ` with
linear-plus-logarithmic exponent `-1 + m / v - Real.log (y - δ) / (2 * v)`. -/
theorem shiftedLogNormalPDFReal_eq_rpow_quadratic_log {m δ y : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hy : δ < y) :
    shiftedLogNormalPDFReal m v δ y =
      (√(2 * π) * √(v : ℝ))⁻¹ * Real.exp (-m ^ 2 / (2 * (v : ℝ))) *
        (y - δ) ^ (-1 + m / (v : ℝ) - Real.log (y - δ) / (2 * (v : ℝ))) := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hsub : 0 < y - δ := sub_pos.mpr hy
  rw [shiftedLogNormalPDFReal_of_gt hy, Real.rpow_def_of_pos hsub,
    show (√(2 * π) * √(v : ℝ) * (y - δ))⁻¹ *
        Real.exp (-(Real.log (y - δ) - m) ^ 2 / (2 * (v : ℝ))) =
      (√(2 * π) * √(v : ℝ))⁻¹ *
        ((y - δ)⁻¹ * Real.exp (-(Real.log (y - δ) - m) ^ 2 / (2 * (v : ℝ)))) by
      rw [mul_inv_rev]; ring,
    show (y - δ)⁻¹ = Real.exp (-Real.log (y - δ)) by rw [Real.exp_neg, Real.exp_log hsub],
    ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2; field_simp [hv_ne]; ring

private lemma tendsto_sub_nhdsGT_zero (δ : ℝ) :
    Tendsto (fun y : ℝ ↦ y - δ) (𝓝[>] δ) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun y : ℝ ↦ y - δ) := continuous_id.sub continuous_const
    simpa only [sub_self] using (hcont.continuousAt (x := δ)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with _ hy
    exact sub_pos.mpr hy

/-- Super-polynomial right-threshold decay: for `v ≠ 0` and every `k : ℝ`,
`shiftedLogNormalPDFReal m v δ y = O((y - δ) ^ k)` as `y → δ⁺`. -/
theorem shiftedLogNormalPDFReal_isBigO_sub_rpow_nhdsGT (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (δ k : ℝ) :
    (fun y ↦ shiftedLogNormalPDFReal m v δ y) =O[𝓝[>] δ] (fun y ↦ (y - δ) ^ k) := by
  refine (Asymptotics.isLittleO_of_tendsto' ?_ ?_).isBigO
  · filter_upwards [self_mem_nhdsWithin] with y (hy : δ < y) h0
    exact absurd h0 (Real.rpow_pos_of_pos (sub_pos.mpr hy) k).ne'
  · refine ((tendsto_rpow_mul_logNormalPolyAux_nhdsGT_zero m hv 1
      (√(2 * π * (v : ℝ)))⁻¹ 0 0 (-k)).comp (tendsto_sub_nhdsGT_zero δ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : δ < y)
    dsimp only [Function.comp_apply]
    rw [shiftedLogNormalPDFReal_def, logNormalPDFReal_eq_polyAux,
      Real.rpow_neg (sub_pos.mpr hy).le, inv_mul_eq_div]

private lemma sub_rpow_isBigO_rpow_atTop (δ a : ℝ) :
    (fun y : ℝ ↦ (y - δ) ^ (-a)) =O[atTop] (fun y : ℝ ↦ y ^ (-a)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 ^ |a|, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2 * |δ| + 1))] with y hy
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hy)
  have hyδ : 2 * |δ| + 1 ≤ y := le_trans (le_max_right _ _) hy
  have hδ_abs : -|δ| ≤ δ ∧ δ ≤ |δ| := abs_le.mp le_rfl
  have hsub_pos : 0 < y - δ := by linarith [abs_nonneg δ]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hsub_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
  rcases le_or_gt 0 (-a) with ha | ha
  · calc (y - δ) ^ (-a) ≤ (2 * y) ^ (-a) :=
          Real.rpow_le_rpow hsub_pos.le (by linarith [abs_nonneg δ]) ha
      _ = 2 ^ (-a) * y ^ (-a) := Real.mul_rpow zero_le_two hy_pos.le
      _ ≤ 2 ^ |a| * y ^ (-a) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_abs a))
            (Real.rpow_nonneg hy_pos.le _)
  · calc (y - δ) ^ (-a) ≤ (y / 2) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [abs_nonneg δ]) ha.le
      _ = 2 ^ a * y ^ (-a) := by
          rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by positivity), Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
      _ ≤ 2 ^ |a| * y ^ (-a) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two (le_abs_self a))
            (Real.rpow_nonneg hy_pos.le _)

private lemma pow_mul_logNormalPolyAux_isBigO_rpow_atTop (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (δ : ℝ) (p k : ℕ) (c₀ c₁ c₂ a : ℝ) :
    (fun y : ℝ ↦ y ^ p * logNormalPolyAux m v k c₀ c₁ c₂ (y - δ)) =O[atTop]
      (fun y : ℝ ↦ y ^ (-a)) := by
  have hshift : Tendsto (fun y : ℝ ↦ y + -δ) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := -δ))
  have h1 : (fun y : ℝ ↦ logNormalPolyAux m v k c₀ c₁ c₂ (y - δ)) =O[atTop]
      (fun y : ℝ ↦ y ^ (-(a + (p : ℝ)))) := by
    refine (Asymptotics.isLittleO_of_tendsto' ?_ ?_).isBigO.trans
      (sub_rpow_isBigO_rpow_atTop δ (a + (p : ℝ)))
    · exact (eventually_gt_atTop δ).mono fun y hy h0 ↦
        absurd h0 (Real.rpow_pos_of_pos (sub_pos.mpr hy) _).ne'
    · refine ((tendsto_rpow_mul_logNormalPolyAux_atTop m hv k c₀ c₁ c₂ (a + (p : ℝ))).comp
        hshift).congr' ?_
      filter_upwards [eventually_gt_atTop δ] with y hy
      dsimp only [Function.comp_apply]
      rw [← sub_eq_add_neg, div_eq_inv_mul, ← Real.rpow_neg (sub_pos.mpr hy).le, neg_neg]
  rcases Asymptotics.isBigO_iff.mp h1 with ⟨C, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hy0.le p)]
  calc y ^ p * ‖logNormalPolyAux m v k c₀ c₁ c₂ (y - δ)‖
    _ ≤ y ^ p * (C * ‖y ^ (-(a + (p : ℝ)))‖) :=
      mul_le_mul_of_nonneg_left hy (pow_nonneg hy0.le p)
    _ = C * ‖y ^ (-a)‖ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _), ← Real.rpow_natCast y p,
        ← mul_left_comm C, ← Real.rpow_add hy0]
      congr 2; ring

private lemma pow_mul_logNormalPolyAux_isBigO_rpow_nhdsGT (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (p k : ℕ) (c₀ c₁ c₂ b : ℝ) :
    (fun y : ℝ ↦ y ^ p * logNormalPolyAux m v k c₀ c₁ c₂ (y - δ)) =O[𝓝[>] 0]
      (fun y : ℝ ↦ y ^ (-b)) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · refine (Asymptotics.isLittleO_of_tendsto' ?_ ?_).isBigO
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y) h0
        using absurd h0 (Real.rpow_pos_of_pos hy _).ne'
    · refine (tendsto_rpow_mul_logNormalPolyAux_nhdsGT_zero m hv k c₀ c₁ c₂
        (b + (p : ℝ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [sub_zero, div_eq_inv_mul, ← Real.rpow_neg hy.le, neg_neg,
        Real.rpow_add hy, Real.rpow_natCast, mul_assoc]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨0, ?_⟩
    filter_upwards [(eventually_lt_nhds hδ_pos).filter_mono nhdsWithin_le_nhds] with y hy
    have hzero : logNormalPolyAux m v k c₀ c₁ c₂ (y - δ) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_nonpos.mpr hy.le))
    simp [hzero]

/-- Super-polynomial upper-tail decay: for `v ≠ 0` and every `a : ℝ`,
`shiftedLogNormalPDFReal m v δ y = O(y ^ (-a))` as `y → +∞`. -/
theorem shiftedLogNormalPDFReal_isBigO_rpow_atTop (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (δ a : ℝ) :
    (fun y ↦ shiftedLogNormalPDFReal m v δ y) =O[atTop] (fun y ↦ y ^ (-a)) := by
  have heq : (fun y ↦ shiftedLogNormalPDFReal m v δ y) =
      fun y ↦ y ^ 0 * logNormalPolyAux m v 1 (√(2 * π * (v : ℝ)))⁻¹ 0 0 (y - δ) := by
    ext y; rw [pow_zero, one_mul, shiftedLogNormalPDFReal_def, logNormalPDFReal_eq_polyAux]
  rw [heq]
  exact pow_mul_logNormalPolyAux_isBigO_rpow_atTop m hv δ 0 1 _ 0 0 a

/-- Super-polynomial right-origin decay: for `0 ≤ δ`, `v ≠ 0`, and every `b : ℝ`,
`shiftedLogNormalPDFReal m v δ y = O(y ^ (-b))` as `y → 0⁺`. -/
theorem shiftedLogNormalPDFReal_isBigO_rpow_nhdsGT (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (b : ℝ) :
    (fun y ↦ shiftedLogNormalPDFReal m v δ y) =O[𝓝[>] 0] (fun y ↦ y ^ (-b)) := by
  have heq : (fun y ↦ shiftedLogNormalPDFReal m v δ y) =
      fun y ↦ y ^ 0 * logNormalPolyAux m v 1 (√(2 * π * (v : ℝ)))⁻¹ 0 0 (y - δ) := by
    ext y; rw [pow_zero, one_mul, shiftedLogNormalPDFReal_def, logNormalPDFReal_eq_polyAux]
  rw [heq]
  exact pow_mul_logNormalPolyAux_isBigO_rpow_nhdsGT m hv hδ 0 1 _ 0 0 b

/-- Repaired quadratic-logarithmic right-threshold bound: for `v ≠ 0` and every
`c < 1 / (2 * v)`, `shiftedLogNormalPDFReal m v δ y = O((y - δ) ^ (-c * Real.log (y - δ)))`
as `y → δ⁺`. -/
theorem shiftedLogNormalPDFReal_isBigO_sub_rpow_neg_mul_log_nhdsGT (m : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (δ : ℝ) {c : ℝ} (hc : c < 1 / (2 * (v : ℝ))) :
    (fun y ↦ shiftedLogNormalPDFReal m v δ y) =O[𝓝[>] δ]
      (fun y ↦ (y - δ) ^ (-c * Real.log (y - δ))) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hdiff : 0 < 1 / (2 * (v : ℝ)) - c := sub_pos.mpr hc
  set w' : ℝ := 1 / (2 * (1 / (2 * (v : ℝ)) - c))
  refine (Asymptotics.isLittleO_of_tendsto' ?_ ?_).isBigO
  · filter_upwards [self_mem_nhdsWithin] with y (hy : δ < y) h0
    exact absurd h0 (Real.rpow_pos_of_pos (sub_pos.mpr hy) _).ne'
  · have hu : Tendsto (fun y : ℝ ↦ -Real.log (y - δ)) (𝓝[>] δ) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp
        (Real.tendsto_log_nhdsGT_zero.comp (tendsto_sub_nhdsGT_zero δ))
    have hlim := ((tendsto_pow_mul_exp_linear_sub_sq_atTop (by positivity : 0 < w')
      (1 - m / (v : ℝ)) 0).comp hu).const_mul
      ((√(2 * π) * √(v : ℝ))⁻¹ * Real.exp (-m ^ 2 / (2 * (v : ℝ))))
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : δ < y)
    have hsub : 0 < y - δ := sub_pos.mpr hy
    dsimp only [Function.comp_apply]
    rw [pow_zero, one_mul, shiftedLogNormalPDFReal_eq_rpow_quadratic_log hv hy,
      Real.rpow_def_of_pos hsub, Real.rpow_def_of_pos hsub, mul_div_assoc, ← Real.exp_sub]
    congr 2
    have hw'_inv : 1 / (2 * w') = 1 / (2 * (v : ℝ)) - c := by
      simp only [w']; field_simp [hdiff.ne']
    have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
    calc (1 - m / (v : ℝ)) * -Real.log (y - δ) - (-Real.log (y - δ)) ^ 2 / (2 * w')
      _ = (1 - m / (v : ℝ)) * -Real.log (y - δ) -
            (-Real.log (y - δ)) ^ 2 * (1 / (2 * (v : ℝ)) - c) := by rw [← hw'_inv]; ring
      _ = Real.log (y - δ) * (-1 + m / (v : ℝ) - Real.log (y - δ) / (2 * (v : ℝ))) -
            Real.log (y - δ) * (-c * Real.log (y - δ)) := by field_simp [hv_ne]; ring

/-- Repaired quadratic-logarithmic upper-tail bound: for `v ≠ 0` and every `c < 1 / (2 * v)`,
`shiftedLogNormalPDFReal m v δ y = O(y ^ (-c * Real.log y))` as `y → +∞`. -/
theorem shiftedLogNormalPDFReal_isBigO_rpow_neg_mul_log_atTop (m : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (δ : ℝ) {c : ℝ} (hc : c < 1 / (2 * (v : ℝ))) :
    (fun y ↦ shiftedLogNormalPDFReal m v δ y) =O[atTop]
      (fun y ↦ y ^ (-c * Real.log y)) := by
  rcases le_or_gt c 0 with hc0 | hc0
  · refine (shiftedLogNormalPDFReal_isBigO_rpow_atTop m hv δ 0).trans ?_
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ?_⟩
    have hy0 : 0 < y := zero_lt_one.trans_le hy
    rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one,
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _), one_mul]
    exact Real.one_le_rpow hy (mul_nonneg (neg_nonneg.mpr hc0) (Real.log_nonneg hy))
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hdiff : 0 < 1 / (2 * (v : ℝ)) - c := sub_pos.mpr hc
    set w' : ℝ := 1 / (2 * (1 / (2 * (v : ℝ)) - c))
    refine (Asymptotics.isLittleO_of_tendsto' ?_ ?_).isBigO
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun y hy h0 ↦
        absurd h0 (Real.rpow_pos_of_pos hy _).ne'
    · have hu : Tendsto (fun y : ℝ ↦ Real.log (y - δ)) atTop atTop :=
        (Real.tendsto_log_atTop.comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := -δ)))).congr
          fun y ↦ by simp [sub_eq_add_neg]
      set K : ℝ := (√(2 * π) * √(v : ℝ))⁻¹ *
        Real.exp (-m ^ 2 / (2 * (v : ℝ)) + c * (Real.log 2) ^ 2)
      have hlim := ((tendsto_pow_mul_exp_linear_sub_sq_atTop (by positivity : 0 < w')
        (-1 + m / (v : ℝ) + 2 * c * Real.log 2) 0).comp hu).const_mul K
      rw [mul_zero] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦
          div_nonneg (shiftedLogNormalPDFReal_nonneg m v δ y) (Real.rpow_nonneg hy.le _)) ?_
      filter_upwards [eventually_ge_atTop (max 2 (2 * |δ| + 2))] with y hy
      have hy2 : 2 ≤ y := le_trans (le_max_left _ _) hy
      have hyδ : 2 * |δ| + 2 ≤ y := le_trans (le_max_right _ _) hy
      have hδ_abs : -|δ| ≤ δ ∧ δ ≤ |δ| := abs_le.mp le_rfl
      have hy_pos : 0 < y := by linarith
      have hsub_pos : 0 < y - δ := by linarith [abs_nonneg δ]
      have hlog_le : Real.log y ≤ Real.log (y - δ) + Real.log 2 := by
        have := Real.log_le_log hy_pos (by linarith [abs_nonneg δ] : y ≤ 2 * (y - δ))
        rwa [Real.log_mul two_ne_zero hsub_pos.ne', add_comm] at this
      have hsq_le : (Real.log y) ^ 2 ≤ (Real.log (y - δ) + Real.log 2) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
      have hden_ge : Real.exp (-c * (Real.log (y - δ) + Real.log 2) ^ 2) ≤
          y ^ (-c * Real.log y) := by
        rw [Real.rpow_def_of_pos hy_pos,
          show Real.log y * (-c * Real.log y) = -c * (Real.log y) ^ 2 by ring]
        exact Real.exp_le_exp.mpr (by nlinarith)
      refine (div_le_div_of_nonneg_left (shiftedLogNormalPDFReal_nonneg m v δ y)
        (Real.exp_pos _) hden_ge).trans (le_of_eq ?_)
      dsimp only [Function.comp_apply, K]
      rw [pow_zero, one_mul, shiftedLogNormalPDFReal_eq_rpow_quadratic_log hv
        (sub_pos.mp hsub_pos), Real.rpow_def_of_pos hsub_pos, mul_div_assoc,
        ← Real.exp_sub, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      have hw'_inv : 1 / (2 * w') = 1 / (2 * (v : ℝ)) - c := by
        simp only [w']; field_simp [hdiff.ne']
      have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
      calc -m ^ 2 / (2 * (v : ℝ)) +
            (Real.log (y - δ) * (-1 + m / (v : ℝ) - Real.log (y - δ) / (2 * (v : ℝ))) -
              -c * (Real.log (y - δ) + Real.log 2) ^ 2)
        _ = -m ^ 2 / (2 * (v : ℝ)) + c * (Real.log 2) ^ 2 +
              ((-1 + m / (v : ℝ) + 2 * c * Real.log 2) * Real.log (y - δ) -
                Real.log (y - δ) ^ 2 * (1 / (2 * (v : ℝ)) - c)) := by field_simp [hv_ne]; ring
        _ = _ := by rw [← hw'_inv]; ring

/-- Counterexample to the unscaled right-threshold Big-O claim: at `m = 0` and unit variance
`v = 1` (`σ = 1`, so `2 * σ ^ 2 = 2 > 1`), `shiftedLogNormalPDFReal 0 1 δ y` is not
`O((y - δ) ^ (-Real.log (y - δ)))` as `y → δ⁺`. -/
theorem not_shiftedLogNormalPDFReal_isBigO_sub_rpow_neg_log_nhdsGT (δ : ℝ) :
    ¬ (fun y ↦ shiftedLogNormalPDFReal 0 1 δ y) =O[𝓝[>] δ]
      (fun y ↦ (y - δ) ^ (-Real.log (y - δ))) := by
  intro hO
  have hφ : Tendsto (fun u : ℝ ↦ δ + Real.exp (-u)) atTop (𝓝[>] δ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun u ↦ ?_⟩
    · have hexp0 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa only [add_zero] using hexp0.const_add δ
    · exact lt_add_of_pos_right δ (Real.exp_pos (-u))
  rcases Asymptotics.isBigO_iff.mp (hO.comp_tendsto hφ) with ⟨C, hC⟩
  have hdiv : ∀ᶠ u : ℝ in atTop, (√(2 * π))⁻¹ * Real.exp u ≤ C := by
    filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with u hu hu0
    dsimp only [Function.comp_apply] at hu
    rw [shiftedLogNormalPDFReal_of_gt (lt_add_of_pos_right δ (Real.exp_pos (-u))),
      add_sub_cancel_left, Real.log_exp, sub_zero, NNReal.coe_one, Real.sqrt_one, mul_one] at hu
    have hnorm1 : ‖(√(2 * π) * Real.exp (-u))⁻¹ * Real.exp (-((-u) ^ 2) / (2 * 1))‖ =
        (√(2 * π))⁻¹ * Real.exp (u - u ^ 2 / 2) := by
      rw [Real.norm_of_nonneg (by positivity), mul_inv, Real.exp_neg, inv_inv, mul_assoc,
        ← Real.exp_add]
      congr 2; ring
    have hnorm2 : ‖(Real.exp (-u)) ^ (- -u)‖ = Real.exp (-u ^ 2) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _),
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; ring
    rw [hnorm1, hnorm2] at hu
    have hmul := mul_le_mul_of_nonneg_right hu (Real.exp_pos (u ^ 2)).le
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at hmul
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (by positivity)).trans hmul
  have hatTop : Tendsto (fun u : ℝ ↦ (√(2 * π))⁻¹ * Real.exp u) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (by positivity)
  rcases (hatTop.eventually_gt_atTop C).and hdiv |>.exists with ⟨_, hgt, hle⟩
  linarith

/-- Counterexample to the unscaled upper-tail Big-O claim: for `0 ≤ δ`, `m = 0`, and unit
variance `v = 1` (`σ = 1`, so `2 * σ ^ 2 = 2 > 1`), `shiftedLogNormalPDFReal 0 1 δ y` is not
`O(y ^ (-Real.log y))` as `y → +∞`. -/
theorem not_shiftedLogNormalPDFReal_isBigO_rpow_neg_log_atTop {δ : ℝ} (hδ : 0 ≤ δ) :
    ¬ (fun y ↦ shiftedLogNormalPDFReal 0 1 δ y) =O[atTop]
      (fun y ↦ y ^ (-Real.log y)) := by
  intro hO
  have hψ : Tendsto (fun u : ℝ ↦ δ + Real.exp u) atTop atTop :=
    tendsto_const_nhds.add_atTop Real.tendsto_exp_atTop
  rcases Asymptotics.isBigO_iff.mp (hO.comp_tendsto hψ) with ⟨C, hC⟩
  have hC0 : ∀ᶠ _ : ℝ in atTop, 0 ≤ C := hC.mono fun u hu ↦ by
    refine nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hu) ?_
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hdiv : ∀ᶠ u : ℝ in atTop, (√(2 * π))⁻¹ * Real.exp u ≤ C := by
    filter_upwards [hC, hC0, eventually_ge_atTop (4 : ℝ)] with u hu hC_nn hu4
    dsimp only [Function.comp_apply] at hu
    have hpsi_pos : 0 < δ + Real.exp u := by positivity
    rw [shiftedLogNormalPDFReal_of_gt (lt_add_of_pos_right δ (Real.exp_pos u)),
      add_sub_cancel_left, Real.log_exp, sub_zero, NNReal.coe_one, Real.sqrt_one, mul_one] at hu
    have hnorm1 : ‖(√(2 * π) * Real.exp u)⁻¹ * Real.exp (-(u ^ 2) / (2 * 1))‖ =
        (√(2 * π))⁻¹ * Real.exp (-u - u ^ 2 / 2) := by
      rw [Real.norm_of_nonneg (by positivity), mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hlog_ge : u ≤ Real.log (δ + Real.exp u) := by
      have := Real.log_le_log (Real.exp_pos u) (le_add_of_nonneg_left hδ)
      rwa [Real.log_exp] at this
    have hnorm2 : ‖(δ + Real.exp u) ^ (-Real.log (δ + Real.exp u))‖ ≤ Real.exp (-u ^ 2) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpsi_pos.le _), Real.rpow_def_of_pos hpsi_pos]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [hnorm1] at hu
    have hmul := mul_le_mul_of_nonneg_right
      (hu.trans (mul_le_mul_of_nonneg_left hnorm2 hC_nn)) (Real.exp_pos (u ^ 2)).le
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at hmul
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (by positivity)).trans hmul
  have hatTop : Tendsto (fun u : ℝ ↦ (√(2 * π))⁻¹ * Real.exp u) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (by positivity)
  rcases (hatTop.eventually_gt_atTop C).and hdiv |>.exists with ⟨_, hgt, hle⟩
  linarith

/-! ### Recursive Mellin convolution density and measure-density bridge -/

/-- Recursive probability density function of the product `Z_n = ∏ i, Y_i` of `n` independent
shifted lognormal random variables with parameters `(m i, v i, δ)`, defined for `n ≥ 2` by
iterated multiplicative Mellin convolution (`MeasureTheory.mellinConv`). -/
def prodShiftedLogNormalPDFReal : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ≥0) → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | 1, m, v, δ, x => shiftedLogNormalPDFReal (m 0) (v 0) δ x
  | n + 2, m, v, δ, x =>
      mellinConv (ContinuousLinearMap.mul ℝ ℝ)
        (shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ)
        (prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ) x

@[simp]
theorem prodShiftedLogNormalPDFReal_zero (m : Fin 0 → ℝ) (v : Fin 0 → ℝ≥0) (δ x : ℝ) :
    prodShiftedLogNormalPDFReal 0 m v δ x = 0 := by
  rw [prodShiftedLogNormalPDFReal]

@[simp]
theorem prodShiftedLogNormalPDFReal_one (m : Fin 1 → ℝ) (v : Fin 1 → ℝ≥0) (δ x : ℝ) :
    prodShiftedLogNormalPDFReal 1 m v δ x = shiftedLogNormalPDFReal (m 0) (v 0) δ x := by
  rw [prodShiftedLogNormalPDFReal]

@[simp]
theorem prodShiftedLogNormalPDFReal_succ_succ (n : ℕ) (m : Fin (n + 2) → ℝ)
    (v : Fin (n + 2) → ℝ≥0) (δ x : ℝ) :
    prodShiftedLogNormalPDFReal (n + 2) m v δ x =
      mellinConv (ContinuousLinearMap.mul ℝ ℝ)
        (shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ)
        (prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ) x := by
  rw [prodShiftedLogNormalPDFReal]

/-- Probability density function of the product `Z_n = ∏ i, Y_i` of `n` i.i.d. shifted lognormal
random variables with common parameters `(m, v, δ)`. -/
def iidProdShiftedLogNormalPDFReal (n : ℕ) (m : ℝ) (v : ℝ≥0) (δ x : ℝ) : ℝ :=
  prodShiftedLogNormalPDFReal n (fun _ ↦ m) (fun _ ↦ v) δ x

/-- Defining specialization of `prodShiftedLogNormalPDFReal` for `iidProdShiftedLogNormalPDFReal`.
-/
theorem iidProdShiftedLogNormalPDFReal_def (n : ℕ) (m : ℝ) (v : ℝ≥0) (δ x : ℝ) :
    iidProdShiftedLogNormalPDFReal n m v δ x =
      prodShiftedLogNormalPDFReal n (fun _ ↦ m) (fun _ ↦ v) δ x := by
  rw [iidProdShiftedLogNormalPDFReal]

@[simp]
theorem iidProdShiftedLogNormalPDFReal_one (m : ℝ) (v : ℝ≥0) (δ x : ℝ) :
    iidProdShiftedLogNormalPDFReal 1 m v δ x = shiftedLogNormalPDFReal m v δ x := by
  rw [iidProdShiftedLogNormalPDFReal_def, prodShiftedLogNormalPDFReal_one]

@[simp]
theorem iidProdShiftedLogNormalPDFReal_succ_succ (n : ℕ) (m : ℝ) (v : ℝ≥0) (δ x : ℝ) :
    iidProdShiftedLogNormalPDFReal (n + 2) m v δ x =
      mellinConv (ContinuousLinearMap.mul ℝ ℝ) (shiftedLogNormalPDFReal m v δ)
        (iidProdShiftedLogNormalPDFReal (n + 1) m v δ) x := by
  rw [iidProdShiftedLogNormalPDFReal_def, prodShiftedLogNormalPDFReal_succ_succ]
  rfl

/-- Complex-cast compatibility identifying `prodShiftedLogNormalPDFReal (n + 2)` with the complex
algebra Mellin convolution `MeasureTheory.mellinMulConv`. -/
theorem prodShiftedLogNormalPDFReal_succ_succ_ofReal (n : ℕ) (m : Fin (n + 2) → ℝ)
    (v : Fin (n + 2) → ℝ≥0) (δ x : ℝ) :
    (prodShiftedLogNormalPDFReal (n + 2) m v δ x : ℂ) =
      mellinMulConv
        (fun y ↦ (shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ y : ℂ))
        (fun y ↦ (prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y : ℂ)) x := by
  rw [prodShiftedLogNormalPDFReal_succ_succ, mellinConv_def, mellinMulConv_eq_integral]
  refine integral_ofReal.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_)
  change ((y⁻¹ * (shiftedLogNormalPDFReal _ _ δ (x / y) *
    prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y) : ℝ) : ℂ) = _
  simp [Complex.real_smul]

/-- `prodShiftedLogNormalPDFReal` is everywhere nonnegative. -/
theorem prodShiftedLogNormalPDFReal_nonneg (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    (δ x : ℝ) : 0 ≤ prodShiftedLogNormalPDFReal n m v δ x := by
  induction n generalizing x with
  | zero => rw [prodShiftedLogNormalPDFReal_zero]
  | succ k ih =>
    rcases k with _ | n
    · rw [prodShiftedLogNormalPDFReal_one]
      exact shiftedLogNormalPDFReal_nonneg (m 0) (v 0) δ x
    · rw [prodShiftedLogNormalPDFReal_succ_succ, mellinConv_def]
      refine setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      change 0 ≤ y⁻¹ * (shiftedLogNormalPDFReal _ _ δ (x / y) *
        prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y)
      exact mul_nonneg (inv_nonneg.mpr hy.le)
        (mul_nonneg (shiftedLogNormalPDFReal_nonneg _ _ δ _)
          (ih (Fin.init m) (Fin.init v) y))

private lemma measurable_mellinConv_mul {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (mellinConv (ContinuousLinearMap.mul ℝ ℝ) f g) := by
  have heq : mellinConv (ContinuousLinearMap.mul ℝ ℝ) f g =
      fun x ↦ ∫ y : ℝ in Ioi 0, y⁻¹ * (f (x / y) * g y) :=
    funext (mellinConv_def (ContinuousLinearMap.mul ℝ ℝ) f g)
  rw [heq]
  have hjoint : Measurable (fun p : ℝ × ℝ ↦ p.2⁻¹ * (f (p.1 / p.2) * g p.2)) := by fun_prop
  exact (hjoint.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- `prodShiftedLogNormalPDFReal n m v δ` is Borel measurable for all `n`. -/
@[fun_prop]
theorem measurable_prodShiftedLogNormalPDFReal (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    (δ : ℝ) : Measurable (prodShiftedLogNormalPDFReal n m v δ) := by
  induction n with
  | zero =>
    rw [funext (prodShiftedLogNormalPDFReal_zero m v δ)]
    exact measurable_const
  | succ k ih =>
    rcases k with _ | n
    · rw [funext (prodShiftedLogNormalPDFReal_one m v δ)]
      exact measurable_shiftedLogNormalPDFReal (m 0) (v 0) δ
    · rw [funext (prodShiftedLogNormalPDFReal_succ_succ n m v δ)]
      exact measurable_mellinConv_mul (measurable_shiftedLogNormalPDFReal _ _ δ)
        (ih (Fin.init m) (Fin.init v))

/-- For `0 < n`, `0 ≤ δ`, and `x ≤ δ ^ n`, `prodShiftedLogNormalPDFReal n m v δ x = 0`. -/
theorem prodShiftedLogNormalPDFReal_of_le {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    (v : Fin n → ℝ≥0) {δ x : ℝ} (hδ : 0 ≤ δ) (hx : x ≤ δ ^ n) :
    prodShiftedLogNormalPDFReal n m v δ x = 0 := by
  induction n generalizing x with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ k ih =>
    rcases k with _ | n
    · rw [pow_one] at hx
      rw [prodShiftedLogNormalPDFReal_one, shiftedLogNormalPDFReal_of_le hx]
    · rw [prodShiftedLogNormalPDFReal_succ_succ, mellinConv_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y (hy : 0 < y) ↦ ?_
      change y⁻¹ * (shiftedLogNormalPDFReal _ _ δ (x / y) *
        prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y) = 0
      rcases le_or_gt y (δ ^ (n + 1)) with hy_le | hy_gt
      · rw [ih (Nat.succ_pos n) (Fin.init m) (Fin.init v) hy_le]
        ring
      · have hdiv_le : x / y ≤ δ := by
          rw [div_le_iff₀ hy]
          rcases eq_or_lt_of_le hδ with rfl | _
          · rw [zero_pow (by positivity)] at hx; linarith
          · calc x ≤ δ ^ (n + 2) := hx
              _ = δ * δ ^ (n + 1) := by rw [pow_succ']
              _ ≤ δ * y := mul_le_mul_of_nonneg_left hy_gt.le hδ
        rw [shiftedLogNormalPDFReal_of_le hdiv_le]; ring

/-- For `0 < n`, `0 ≤ δ`, and `x ≤ δ ^ n`, `iidProdShiftedLogNormalPDFReal n m v δ x = 0`. -/
theorem iidProdShiftedLogNormalPDFReal_of_le {n : ℕ} (hn : 0 < n) (m : ℝ) (v : ℝ≥0)
    {δ x : ℝ} (hδ : 0 ≤ δ) (hx : x ≤ δ ^ n) :
    iidProdShiftedLogNormalPDFReal n m v δ x = 0 :=
  prodShiftedLogNormalPDFReal_of_le hn (fun _ ↦ m) (fun _ ↦ v) hδ hx

/-- Finite-range integral reduction of the recursive Mellin convolution on
`(δ ^ (n + 1), x / δ]` for `0 < δ` (holding for all `x : ℝ`, since both sides vanish when
`x ≤ δ ^ (n + 2)`). -/
theorem prodShiftedLogNormalPDFReal_succ_succ_eq_integral_Ioc (n : ℕ) (m : Fin (n + 2) → ℝ)
    (v : Fin (n + 2) → ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    prodShiftedLogNormalPDFReal (n + 2) m v δ x =
      ∫ y in Ioc (δ ^ (n + 1)) (x / δ),
        shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ (x / y) *
          (prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y / y) := by
  rw [prodShiftedLogNormalPDFReal_succ_succ, mellinConv_def,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1 with y
  by_cases hyIoc : y ∈ Ioc (δ ^ (n + 1)) (x / δ)
  · have hy0 : y ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (pow_pos hδ _) hyIoc.1.le
    rw [indicator_of_mem hy0, indicator_of_mem hyIoc]
    change y⁻¹ * (shiftedLogNormalPDFReal _ _ δ (x / y) * _) = _
    ring
  · rw [indicator_of_notMem hyIoc]
    by_cases hy0 : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hy0]
      change y⁻¹ * (shiftedLogNormalPDFReal _ _ δ (x / y) *
        prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y) = 0
      rcases le_or_gt y (δ ^ (n + 1)) with hle | hgt
      · rw [prodShiftedLogNormalPDFReal_of_le (Nat.succ_pos n) _ _ hδ.le hle]; ring
      · have hgt_div : x / δ < y := not_le.mp fun hle_div ↦ hyIoc ⟨hgt, hle_div⟩
        have hdiv_le : x / y ≤ δ := by
          rw [div_le_iff₀ hy0]; linarith [(div_lt_iff₀ hδ).mp hgt_div]
        rw [shiftedLogNormalPDFReal_of_le hdiv_le]; ring
    · exact indicator_of_notMem hy0 _

/-- Interval-integral form of `prodShiftedLogNormalPDFReal_succ_succ_eq_integral_Ioc` for `0 < δ`
and `δ ^ (n + 2) ≤ x`. -/
theorem prodShiftedLogNormalPDFReal_succ_succ_eq_intervalIntegral (n : ℕ) (m : Fin (n + 2) → ℝ)
    (v : Fin (n + 2) → ℝ≥0) {δ x : ℝ} (hδ : 0 < δ) (hx : δ ^ (n + 2) ≤ x) :
    prodShiftedLogNormalPDFReal (n + 2) m v δ x =
      ∫ y in (δ ^ (n + 1))..(x / δ),
        shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ (x / y) *
          (prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y / y) := by
  have hle : δ ^ (n + 1) ≤ x / δ := by rwa [le_div_iff₀ hδ, ← pow_succ]
  rw [intervalIntegral.integral_of_le hle,
    prodShiftedLogNormalPDFReal_succ_succ_eq_integral_Ioc n m v hδ x]

/-- Finite-range `Ioc` Mellin convolution formula in the i.i.d. case (`0 < δ`). -/
theorem iidProdShiftedLogNormalPDFReal_succ_succ_eq_integral_Ioc (n : ℕ) (m : ℝ) (v : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    iidProdShiftedLogNormalPDFReal (n + 2) m v δ x =
      ∫ y in Ioc (δ ^ (n + 1)) (x / δ),
        shiftedLogNormalPDFReal m v δ (x / y) *
          (iidProdShiftedLogNormalPDFReal (n + 1) m v δ y / y) :=
  prodShiftedLogNormalPDFReal_succ_succ_eq_integral_Ioc n (fun _ ↦ m) (fun _ ↦ v) hδ x

/-- Interval-integral Mellin convolution formula in the i.i.d. case (`0 < δ`, `δ ^ (n + 2) ≤ x`).
-/
theorem iidProdShiftedLogNormalPDFReal_succ_succ_eq_intervalIntegral (n : ℕ) (m : ℝ) (v : ℝ≥0)
    {δ x : ℝ} (hδ : 0 < δ) (hx : δ ^ (n + 2) ≤ x) :
    iidProdShiftedLogNormalPDFReal (n + 2) m v δ x =
      ∫ y in (δ ^ (n + 1))..(x / δ),
        shiftedLogNormalPDFReal m v δ (x / y) *
          (iidProdShiftedLogNormalPDFReal (n + 1) m v δ y / y) :=
  prodShiftedLogNormalPDFReal_succ_succ_eq_intervalIntegral n (fun _ ↦ m) (fun _ ↦ v) hδ hx

private lemma map_mul_prod_withDensity {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ y, 0 ≤ g y) (hg_le : ∀ y ≤ 0, g y = 0)
    (hμ₁ : μ₁ = volume.withDensity (fun u ↦ ENNReal.ofReal (f u)))
    (hμ₂ : μ₂ = volume.withDensity (fun y ↦ ENNReal.ofReal (g y))) :
    (μ₁.prod μ₂).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (mellinConv (ContinuousLinearMap.mul ℝ ℝ) f g x)) := by
  let K : ℝ → ℝ → ℝ := fun x y ↦ y⁻¹ * (f (x / y) * g y)
  have hK_meas : Measurable (Function.uncurry K) := by
    dsimp only [Function.uncurry_def, K]; fun_prop
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (K x y)
  have hρ_meas : Measurable ρ :=
    hK_meas.ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have hmap_ρ : (μ₁.prod μ₂).map (fun p : ℝ × ℝ ↦ p.1 * p.2) = volume.withDensity ρ := by
    ext s hs
    let φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ s.indicator 1 (p.1 * p.2)
    have hφ_meas : Measurable φ := (measurable_const.indicator hs).comp measurable_mul
    have hpre : (μ₁.prod μ₂) ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) =
        ∫⁻ p, φ p ∂(μ₁.prod μ₂) := by
      rw [← lintegral_indicator_one (hs.preimage measurable_mul)]; rfl
    rw [Measure.map_apply measurable_mul hs, hpre,
      lintegral_prod_symm φ hφ_meas.aemeasurable, hμ₂,
      lintegral_withDensity_eq_lintegral_mul volume hg_meas.ennreal_ofReal
        hφ_meas.lintegral_prod_left']
    simp only [Pi.mul_apply]
    have hind : (∫⁻ y, ENNReal.ofReal (g y) * ∫⁻ u, φ (u, y) ∂μ₁) =
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (g y) * ∫⁻ u, φ (u, y) ∂μ₁ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      congr 1 with y
      by_cases hy : 0 < y
      · simp [hy]
      · simp [hy, hg_le y (not_lt.mp hy)]
    rw [hind]
    have hinner : ∀ y ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (g y) * (∫⁻ u, φ (u, y) ∂μ₁) =
          ∫⁻ x in s, ENNReal.ofReal (K x y) := by
      intro y (hy : 0 < y)
      have hu_eq : (∫⁻ u, φ (u, y) ∂μ₁) = (μ₁.map (fun u ↦ 0 + y * u)) s := by
        rw [Measure.map_apply (by fun_prop) hs,
          ← lintegral_indicator_one (hs.preimage (by fun_prop))]
        congr 1 with u
        classical
        simp [φ, Set.indicator, mul_comm]
      rw [hu_eq, hμ₁, map_affine_withDensity_volume _ hy.ne', withDensity_apply _ hs,
        ← lintegral_const_mul _ (measurable_affineDensity hf_meas.ennreal_ofReal 0 y)]
      refine setLIntegral_congr_fun hs fun x _ ↦ ?_
      rw [affineDensity_apply, abs_of_pos hy, sub_zero,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hy.le), ← ENNReal.ofReal_mul (hg0 y)]
      congr 1; dsimp only [K]; ring
    have hK_swap : Measurable (Function.uncurry fun y x : ℝ ↦ ENNReal.ofReal (K x y)) := by
      dsimp only [Function.uncurry_def, K]; fun_prop
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_lintegral_swap hK_swap.aemeasurable, withDensity_apply _ hs]
  have hρ_lt_top : ∀ᵐ x : ℝ ∂volume, ρ x < ⊤ := by
    refine ae_lt_top hρ_meas ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmap_ρ,
      Measure.map_apply measurable_mul MeasurableSet.univ, preimage_univ, measure_univ]
    exact ENNReal.one_ne_top
  rw [hmap_ρ]
  refine withDensity_congr_ae (hρ_lt_top.mono fun x hx ↦ ?_)
  dsimp only
  have hKx_meas : Measurable (K x) := hK_meas.comp (measurable_const.prodMk measurable_id)
  have hKx_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] K x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦
      mul_nonneg (inv_nonneg.mpr hy.le) (mul_nonneg (hf0 _) (hg0 _))
  have hint : Integrable (K x) (volume.restrict (Ioi (0 : ℝ))) :=
    ⟨hKx_meas.aestronglyMeasurable,
      (lintegral_congr_ae (hKx_nn.mono fun _ hy ↦ Real.eNorm_eq_ofReal hy)).trans_lt hx⟩
  rw [mellinConv_def]
  exact (ofReal_integral_eq_lintegral_ofReal hint hKx_nn) ▸ rfl

/-- When `0 < n`, `0 ≤ δ`, and `∀ i, v i ≠ 0`, `prodShiftedLogNormalMeasure n m v δ` has
Lebesgue density `prodShiftedLogNormalPDFReal n m v δ`. -/
theorem prodShiftedLogNormalMeasure_eq_withDensity {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    prodShiftedLogNormalMeasure n m v δ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodShiftedLogNormalPDFReal n m v δ x)) := by
  induction n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ k ih =>
    rcases k with _ | n
    · rw [prodShiftedLogNormalMeasure_one, shiftedLogNormalMeasure_eq_withDensity (m 0) (hv 0) δ]
      congr 1 with x
      rw [shiftedLogNormalPDF_def, prodShiftedLogNormalPDFReal_one]
    · let μ : Fin (n + 2) → Measure ℝ := fun i ↦ shiftedLogNormalMeasure (m i) (v i) δ
      have hmp := measurePreserving_piFinSuccAbove μ (Fin.last (n + 1))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) (Fin.last (n + 1))
      have hprod_eq : (fun y : Fin (n + 2) → ℝ ↦ ∏ i : Fin (n + 2), y i) =
          (((fun p : ℝ × ℝ ↦ p.1 * p.2) ∘
            Prod.map id (fun z : Fin (n + 1) → ℝ ↦ ∏ j : Fin (n + 1), z j)) ∘ e) := by
        ext y
        simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply,
          Fin.insertNthEquiv_symm_apply, Prod.map_apply, id_eq]
        rw [Fin.prod_univ_castSucc, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.removeNth_apply, Fin.succAbove_last]
      have hprod_meas : Measurable (fun z : Fin (n + 1) → ℝ ↦ ∏ j : Fin (n + 1), z j) := by
        fun_prop
      have hmap_decomp : prodShiftedLogNormalMeasure (n + 2) m v δ =
          ((shiftedLogNormalMeasure (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ).prod
            (prodShiftedLogNormalMeasure (n + 1) (Fin.init m) (Fin.init v) δ)).map
            (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
        rw [prodShiftedLogNormalMeasure_def, hprod_eq,
          ← Measure.map_map (measurable_mul.comp (measurable_id.prodMap hprod_meas)) e.measurable,
          hmp.map_eq, ← Measure.map_map measurable_mul (measurable_id.prodMap hprod_meas),
          ← Measure.map_prod_map _ _ measurable_id hprod_meas, Measure.map_id,
          prodShiftedLogNormalMeasure_def]
        simp only [μ, Fin.succAbove_last]; rfl
      have h1 : shiftedLogNormalMeasure (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ =
          volume.withDensity (fun u ↦ ENNReal.ofReal
            (shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ u)) := by
        rw [shiftedLogNormalMeasure_eq_withDensity _ (hv (Fin.last (n + 1))) δ]
        congr 1 with u; rw [shiftedLogNormalPDF_def]
      have h2 := ih (Nat.succ_pos n) (Fin.init m) (v := Fin.init v) (fun j ↦ hv j.castSucc)
      have hg_le : ∀ y ≤ 0, prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y =
          0 := fun y hy ↦
        prodShiftedLogNormalPDFReal_of_le (Nat.succ_pos n) (Fin.init m) (Fin.init v) hδ
          (hy.trans (pow_nonneg hδ _))
      rw [hmap_decomp, map_mul_prod_withDensity (measurable_shiftedLogNormalPDFReal _ _ δ)
        (measurable_prodShiftedLogNormalPDFReal (n + 1) _ _ δ)
        (shiftedLogNormalPDFReal_nonneg _ _ δ)
        (prodShiftedLogNormalPDFReal_nonneg (n + 1) _ _ δ) hg_le h1 h2]
      congr 1

/-- In the i.i.d. case (`0 < n`, `0 ≤ δ`, `v ≠ 0`), `prodShiftedLogNormalMeasure` with constant
parameters `(m, v)` has Lebesgue density `iidProdShiftedLogNormalPDFReal n m v δ`. -/
theorem prodShiftedLogNormalMeasure_const_eq_withDensity {n : ℕ} (hn : 0 < n) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    prodShiftedLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v) δ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (iidProdShiftedLogNormalPDFReal n m v δ x)) := by
  simpa only [iidProdShiftedLogNormalPDFReal_def] using
    prodShiftedLogNormalMeasure_eq_withDensity hn (fun _ ↦ m) (fun _ ↦ hv) hδ

/-- Unconditional CDF integral formula for `prodShiftedLogNormalMeasure`: when `0 < n`, `0 ≤ δ`,
`δ ^ n ≤ γ`, and `∀ i, v i ≠ 0`, `cdf (prodShiftedLogNormalMeasure n m v δ) γ` equals
`∫ x in Ioc (δ ^ n) γ, prodShiftedLogNormalPDFReal n m v δ x`. -/
theorem cdf_prodShiftedLogNormalMeasure_eq_integral_pdf {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ γ : ℝ}
    (hδ : 0 ≤ δ) (hγ : δ ^ n ≤ γ) :
    cdf (prodShiftedLogNormalMeasure n m v δ) γ =
      ∫ x in Ioc (δ ^ n) γ, prodShiftedLogNormalPDFReal n m v δ x :=
  cdf_prodShiftedLogNormalMeasure_eq_integral hn m v hδ hγ
    (measurable_prodShiftedLogNormalPDFReal n m v δ)
    (prodShiftedLogNormalPDFReal_nonneg n m v δ)
    (prodShiftedLogNormalMeasure_eq_withDensity hn m hv hδ)

/-- Unconditional CDF integral formula for `prodShiftedLogNormal n δ X` of independent Gaussian
random variables `X i ∼ N(m i, v i)` (`v i ≠ 0`, `0 < n`, `0 ≤ δ`, `δ ^ n ≤ γ`). -/
theorem cdf_map_prodShiftedLogNormal_eq_integral_pdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {m : Fin n → ℝ} {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ γ : ℝ}
    (hδ : 0 ≤ δ) (hγ : δ ^ n ≤ γ) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    cdf (P.map (prodShiftedLogNormal n δ X)) γ =
      ∫ x in Ioc (δ ^ n) γ, prodShiftedLogNormalPDFReal n m v δ x := by
  rw [(hasLaw_prodShiftedLogNormal hindep hX).map_eq,
    cdf_prodShiftedLogNormalMeasure_eq_integral_pdf hn m hv hδ hγ]

/-! ### Mellin transform, fundamental strip, product rule, and Mellin inversion -/

/-- The Mellin transform `mellin (fun y ↦ (shiftedLogNormalPDFReal m v δ y : ℂ)) s` of the shifted
lognormal probability density function `shiftedLogNormalPDFReal m v δ`. -/
def shiftedLogNormalMellin (m : ℝ) (v : ℝ≥0) (δ : ℝ) (s : ℂ) : ℂ :=
  mellin (fun y : ℝ ↦ (shiftedLogNormalPDFReal m v δ y : ℂ)) s

/-- Defining `mellin` formula for `shiftedLogNormalMellin`. -/
theorem shiftedLogNormalMellin_def (m : ℝ) (v : ℝ≥0) (δ : ℝ) (s : ℂ) :
    shiftedLogNormalMellin m v δ s =
      mellin (fun y : ℝ ↦ (shiftedLogNormalPDFReal m v δ y : ℂ)) s := by
  rw [shiftedLogNormalMellin]

/-- For `0 ≤ δ`, `shiftedLogNormalMellin m v δ s` restricts to the lower-threshold integral
`∫ y in Ioi δ, (y : ℂ) ^ (s - 1) * (shiftedLogNormalPDFReal m v δ y : ℂ)`. -/
theorem shiftedLogNormalMellin_eq_integral_Ioi_delta (m : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℂ) :
    shiftedLogNormalMellin m v δ s =
      ∫ y in Ioi δ, (y : ℂ) ^ (s - 1) * (shiftedLogNormalPDFReal m v δ y : ℂ) := by
  rw [shiftedLogNormalMellin_def]
  change (∫ y : ℝ in Ioi 0, (y : ℂ) ^ (s - 1) • (shiftedLogNormalPDFReal m v δ y : ℂ)) = _
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1 with y
  by_cases hyδ : y ∈ Ioi δ
  · simp [lt_of_le_of_lt hδ hyδ, hyδ]
  · rw [indicator_of_notMem hyδ]
    by_cases hy0 : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hy0, shiftedLogNormalPDFReal_of_le (not_lt.mp hyδ)]; simp
    · exact indicator_of_notMem hy0 _

private lemma mellinConvergent_pow_mul_logNormalPolyAux (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (p k : ℕ) (c₀ c₁ c₂ : ℝ) (s : ℂ) :
    MellinConvergent
      (fun y : ℝ ↦ ((y ^ p * logNormalPolyAux m v k c₀ c₁ c₂ (y - δ) : ℝ) : ℂ)) s := by
  have hcont : Continuous
      (fun y : ℝ ↦ ((y ^ p * logNormalPolyAux m v k c₀ c₁ c₂ (y - δ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_pow p).mul
      ((continuous_logNormalPolyAux m hv k c₀ c₁ c₂).comp (continuous_id.sub continuous_const)))
  rcases Asymptotics.isBigO_iff.mp
    (pow_mul_logNormalPolyAux_isBigO_rpow_atTop m hv δ p k c₀ c₁ c₂ (s.re + 1)) with ⟨C₁, hC₁⟩
  rcases Asymptotics.isBigO_iff.mp
    (pow_mul_logNormalPolyAux_isBigO_rpow_nhdsGT m hv hδ p k c₀ c₁ c₂ (s.re - 1)) with ⟨C₂, hC₂⟩
  exact mellinConvergent_of_isBigO_rpow
    (hcont.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (Asymptotics.isBigO_iff.mpr
      ⟨C₁, hC₁.mono fun _ hy ↦ by simpa only [Complex.norm_real] using hy⟩)
    (by linarith)
    (Asymptotics.isBigO_iff.mpr
      ⟨C₂, hC₂.mono fun _ hy ↦ by simpa only [Complex.norm_real] using hy⟩)
    (by linarith)

/-- For `0 ≤ δ` and `v ≠ 0`, `shiftedLogNormalPDFReal m v δ` is Mellin-convergent at every
`s : ℂ`. -/
theorem mellinConvergent_shiftedLogNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (s : ℂ) :
    MellinConvergent (fun y : ℝ ↦ (shiftedLogNormalPDFReal m v δ y : ℂ)) s := by
  have heq : (fun y : ℝ ↦ (shiftedLogNormalPDFReal m v δ y : ℂ)) =
      fun y : ℝ ↦
        ((y ^ 0 * logNormalPolyAux m v 1 (√(2 * π * (v : ℝ)))⁻¹ 0 0 (y - δ) : ℝ) : ℂ) := by
    ext y; rw [pow_zero, one_mul, shiftedLogNormalPDFReal_def, logNormalPDFReal_eq_polyAux]
  rw [heq]
  exact mellinConvergent_pow_mul_logNormalPolyAux m hv hδ 0 1 _ 0 0 s

/-- Full-plane fundamental strip `(-∞, ∞)`: for `0 ≤ δ` and `v ≠ 0`, the Mellin convergence
domain `MeasureTheory.mellinDomain` of `shiftedLogNormalPDFReal m v δ` is `Set.univ`. -/
theorem mellinDomain_shiftedLogNormalPDFReal_eq_univ (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    mellinDomain (fun y : ℝ ↦ (shiftedLogNormalPDFReal m v δ y : ℂ)) = Set.univ :=
  eq_univ_of_forall fun s ↦
    mem_mellinDomain_iff.mpr (mellinConvergent_shiftedLogNormalPDFReal m hv hδ s)

/-- For `0 < n`, `0 ≤ δ`, `∀ i, v i ≠ 0`, and every `s : ℂ`, `prodShiftedLogNormalPDFReal n m v δ`
is Mellin-convergent at `s`. -/
theorem mellinConvergent_prodShiftedLogNormalPDFReal {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℂ) :
    MellinConvergent (fun x : ℝ ↦ (prodShiftedLogNormalPDFReal n m v δ x : ℂ)) s := by
  induction n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ k ih =>
    rcases k with _ | n
    · have heq : (fun x : ℝ ↦ (prodShiftedLogNormalPDFReal 1 m v δ x : ℂ)) =
          fun x : ℝ ↦ (shiftedLogNormalPDFReal (m 0) (v 0) δ x : ℂ) := by
        ext x; rw [prodShiftedLogNormalPDFReal_one]
      rw [heq]
      exact mellinConvergent_shiftedLogNormalPDFReal (m 0) (hv 0) hδ s
    · have heq : (fun x : ℝ ↦ (prodShiftedLogNormalPDFReal (n + 2) m v δ x : ℂ)) =
          mellinMulConv
            (fun y ↦
              (shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ y : ℂ))
            (fun y ↦
              (prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y : ℂ)) :=
        funext (prodShiftedLogNormalPDFReal_succ_succ_ofReal n m v δ)
      rw [heq]
      exact (mellinConvergent_shiftedLogNormalPDFReal (m (Fin.last (n + 1)))
        (hv (Fin.last (n + 1))) hδ s).mellinMulConv
        (ih (Nat.succ_pos n) (Fin.init m) (v := Fin.init v) (fun j ↦ hv j.castSucc))

/-- Full-plane fundamental strip `(-∞, ∞)` for `prodShiftedLogNormalPDFReal` (`0 < n`, `0 ≤ δ`,
`∀ i, v i ≠ 0`). -/
theorem mellinDomain_prodShiftedLogNormalPDFReal_eq_univ {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    mellinDomain (fun x : ℝ ↦ (prodShiftedLogNormalPDFReal n m v δ x : ℂ)) = Set.univ :=
  eq_univ_of_forall fun s ↦
    mem_mellinDomain_iff.mpr (mellinConvergent_prodShiftedLogNormalPDFReal hn m hv hδ s)

/-- Mellin product rule: for `0 < n`, `0 ≤ δ`, `∀ i, v i ≠ 0`, and every `s : ℂ`, the Mellin
transform of `prodShiftedLogNormalPDFReal n m v δ` equals the product of the `n` individual
Mellin transforms `∏ i, shiftedLogNormalMellin (m i) (v i) δ s`. -/
theorem mellin_prodShiftedLogNormalPDFReal {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℂ) :
    mellin (fun x : ℝ ↦ (prodShiftedLogNormalPDFReal n m v δ x : ℂ)) s =
      ∏ i : Fin n, shiftedLogNormalMellin (m i) (v i) δ s := by
  induction n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ k ih =>
    rcases k with _ | n
    · have heq : (fun x : ℝ ↦ (prodShiftedLogNormalPDFReal 1 m v δ x : ℂ)) =
          fun x : ℝ ↦ (shiftedLogNormalPDFReal (m 0) (v 0) δ x : ℂ) := by
        ext x; rw [prodShiftedLogNormalPDFReal_one]
      rw [heq, Fin.prod_univ_one, shiftedLogNormalMellin_def]
    · have heq : (fun x : ℝ ↦ (prodShiftedLogNormalPDFReal (n + 2) m v δ x : ℂ)) =
          mellinMulConv
            (fun y ↦
              (shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ y : ℂ))
            (fun y ↦
              (prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ y : ℂ)) :=
        funext (prodShiftedLogNormalPDFReal_succ_succ_ofReal n m v δ)
      have hconv1 := mellinConvergent_shiftedLogNormalPDFReal (m (Fin.last (n + 1)))
        (hv (Fin.last (n + 1))) hδ s
      have hconv2 := mellinConvergent_prodShiftedLogNormalPDFReal (Nat.succ_pos n) (Fin.init m)
        (v := Fin.init v) (fun j ↦ hv j.castSucc) hδ s
      rw [heq, mellin_mellinMulConv hconv1 hconv2,
        ih (Nat.succ_pos n) (Fin.init m) (v := Fin.init v) (fun j ↦ hv j.castSucc),
        ← shiftedLogNormalMellin_def, mul_comm]
      symm
      rw [Fin.prod_univ_castSucc]
      rfl

/-- Mellin power rule in the i.i.d. case: for `0 < n`, `0 ≤ δ`, `v ≠ 0`, and every `s : ℂ`,
the Mellin transform of `iidProdShiftedLogNormalPDFReal n m v δ` equals
`shiftedLogNormalMellin m v δ s ^ n`. -/
theorem mellin_iidProdShiftedLogNormalPDFReal {n : ℕ} (hn : 0 < n) (m : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℂ) :
    mellin (fun x : ℝ ↦ (iidProdShiftedLogNormalPDFReal n m v δ x : ℂ)) s =
      shiftedLogNormalMellin m v δ s ^ n := by
  have heq : (fun x : ℝ ↦ (iidProdShiftedLogNormalPDFReal n m v δ x : ℂ)) =
      fun x : ℝ ↦ (prodShiftedLogNormalPDFReal n (fun _ ↦ m) (fun _ ↦ v) δ x : ℂ) := by
    ext x; rw [iidProdShiftedLogNormalPDFReal_def]
  rw [heq, mellin_prodShiftedLogNormalPDFReal hn _ (fun _ ↦ hv) hδ s]
  simp

private lemma exists_norm_shiftedLogNormalPDFReal_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    ∃ M : ℝ, ∀ y : ℝ, ‖shiftedLogNormalPDFReal m v δ y‖ ≤ M := by
  have hcont := continuous_shiftedLogNormalPDFReal m hv δ
  have hlim : Tendsto (shiftedLogNormalPDFReal m v δ) atTop (𝓝 0) := by
    refine (shiftedLogNormalPDFReal_isBigO_rpow_atTop m hv δ 1).trans_tendsto ?_
    simpa only [Real.rpow_neg_one] using tendsto_inv_atTop_zero
  rcases Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim 1 zero_lt_one).mono fun _ hy ↦ by simpa using hy) with ⟨R, hR⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := δ) (b := max δ R)).bddAbove_image
    (continuous_norm.comp hcont).continuousOn
  refine ⟨max M₀ 1, fun y ↦ ?_⟩
  rcases le_or_gt y δ with hyδ | hyδ
  · rw [shiftedLogNormalPDFReal_of_le hyδ, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · rcases le_or_gt y (max δ R) with hyR | hyR
    · exact (hM₀ ⟨y, ⟨hyδ.le, hyR⟩, rfl⟩).trans (le_max_left _ _)
    · exact (hR y ((le_max_right δ R).trans hyR.le)).le.trans (le_max_right _ _)

/-- For `0 < n`, `0 ≤ δ`, and `∀ i, v i ≠ 0`, `prodShiftedLogNormalPDFReal n m v δ` is continuous
on `(0, ∞)`. -/
theorem continuousOn_prodShiftedLogNormalPDFReal_Ioi {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ContinuousOn (prodShiftedLogNormalPDFReal n m v δ) (Ioi 0) := by
  rcases n with _ | _ | n
  · exact absurd hn (lt_irrefl 0)
  · have heq : prodShiftedLogNormalPDFReal 1 m v δ = shiftedLogNormalPDFReal (m 0) (v 0) δ :=
      funext (prodShiftedLogNormalPDFReal_one m v δ)
    rw [heq]
    exact (continuous_shiftedLogNormalPDFReal (m 0) (hv 0) δ).continuousOn
  · set f := shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ
    set g := prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ
    obtain ⟨M, hM⟩ := exists_norm_shiftedLogNormalPDFReal_le
      (m (Fin.last (n + 1))) (hv (Fin.last (n + 1))) δ
    have hbdd : BddAbove (range fun u : ℝ ↦ ‖f (Real.exp (-u))‖) :=
      ⟨M, by rintro _ ⟨u, rfl⟩; exact hM _⟩
    have hf_cont : Continuous (fun u : ℝ ↦ f (Real.exp (-u))) :=
      (continuous_shiftedLogNormalPDFReal _ (hv (Fin.last (n + 1))) δ).comp
        (Real.continuous_exp.comp continuous_neg)
    have hg_intC : Integrable (mellinLogPullback 0 (fun y : ℝ ↦ (g y : ℂ))) volume :=
      mellinConvergent_ofReal_iff_integrable_mellinLogPullback.mp
        (mellinConvergent_prodShiftedLogNormalPDFReal (Nat.succ_pos n) (Fin.init m)
          (fun j ↦ hv j.castSucc) hδ (0 : ℝ))
    have hg_int : Integrable (fun u : ℝ ↦ g (Real.exp (-u))) volume :=
      (Complex.reCLM.integrable_comp hg_intC).congr
        (Eventually.of_forall fun u ↦ by simp [mellinLogPullback_apply])
    have hconv_cont : Continuous
        (((fun u : ℝ ↦ f (Real.exp (-u))) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (fun u : ℝ ↦ g (Real.exp (-u))))) :=
      hbdd.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hf_cont hg_int
    have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ hx ↦ mem_compl_singleton_iff.mpr (LT.lt.ne' hx)
    have hlog_cont : ContinuousOn (fun x : ℝ ↦ -Real.log x) (Ioi 0) :=
      (Real.continuousOn_log.mono hsub).neg
    refine (hconv_cont.comp_continuousOn hlog_cont).congr fun x (hx : 0 < x) ↦ ?_
    dsimp only [Function.comp_apply]
    rw [prodShiftedLogNormalPDFReal_succ_succ,
      ← mellinConv_exp_neg (ContinuousLinearMap.mul ℝ ℝ) f g (-Real.log x), neg_neg,
      Real.exp_log hx]

/-- Unconditional vertical integrability: for `0 ≤ δ`, `v ≠ 0`, and every real abscissa `α : ℝ`,
`shiftedLogNormalMellin m v δ` is vertically integrable along `Re s = α`. -/
theorem verticalIntegrable_shiftedLogNormalMellin (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (α : ℝ) :
    Complex.VerticalIntegrable (shiftedLogNormalMellin m v δ) α := by
  let c₀ : ℝ := (√(2 * π * (v : ℝ)))⁻¹
  let d₀ : ℝ := -(1 : ℝ) * c₀ + 0
  let d₁ : ℝ := -(1 : ℝ) * 0 - c₀ / (v : ℝ)
  let e₀ : ℝ := -(2 : ℝ) * d₀ + d₁
  let e₁ : ℝ := -(2 : ℝ) * d₁ - d₀ / (v : ℝ)
  let e₂ : ℝ := -d₁ / (v : ℝ)
  let f : ℝ → ℂ := fun y ↦ (shiftedLogNormalPDFReal m v δ y : ℂ)
  let g₁ : ℝ → ℝ := fun y ↦ logNormalPolyAux m v 2 d₀ d₁ 0 (y - δ)
  let g₂ : ℝ → ℝ := fun y ↦ logNormalPolyAux m v 3 e₀ e₁ e₂ (y - δ)
  have hf_eq : ∀ y : ℝ, f y = (logNormalPolyAux m v 1 c₀ 0 0 (y - δ) : ℂ) := fun y ↦ by
    dsimp only [f, c₀]; rw [shiftedLogNormalPDFReal_def, logNormalPDFReal_eq_polyAux]
  have hf_deriv : ∀ y : ℝ, HasDerivAt f (g₁ y : ℂ) y := fun y ↦ by
    have hcomp := (hasDerivAt_logNormalPolyAux m hv 1 c₀ 0 (y - δ)).comp y
      ((hasDerivAt_id y).sub_const δ)
    have hreal : HasDerivAt (fun u : ℝ ↦ logNormalPolyAux m v 1 c₀ 0 0 (u - δ)) (g₁ y) y :=
      hcomp.congr_deriv (by simp [g₁, d₀, d₁])
    exact hreal.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall hf_eq)
  have heuler1 : eulerHomogOp f = fun y : ℝ ↦ ((y * g₁ y : ℝ) : ℂ) := by
    ext y; rw [eulerHomogOp_apply, (hf_deriv y).deriv]; simp [Complex.real_smul]
  have hg₁_deriv : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ ((u * g₁ u : ℝ) : ℂ))
      ((g₁ y + y * g₂ y : ℝ) : ℂ) y := fun y ↦ by
    have hcomp := (hasDerivAt_logNormalPolyAux m hv 2 d₀ d₁ (y - δ)).comp y
      ((hasDerivAt_id y).sub_const δ)
    have hstep : HasDerivAt g₁ (g₂ y) y := hcomp.congr_deriv (by simp [g₂, e₀, e₁, e₂])
    have hmul : HasDerivAt (fun u : ℝ ↦ u * g₁ u) (1 * g₁ y + y * g₂ y) y :=
      (hasDerivAt_id y).fun_mul hstep
    rw [one_mul] at hmul
    exact hmul.ofReal_comp
  have heuler2 : eulerHomogOp^[2] f =
      fun y : ℝ ↦ ((y * g₁ y : ℝ) : ℂ) + ((y ^ 2 * g₂ y : ℝ) : ℂ) := by
    ext y
    change eulerHomogOp (eulerHomogOp f) y = _
    rw [heuler1, eulerHomogOp_apply, (hg₁_deriv y).deriv]
    push_cast; simp only [Complex.real_smul]; ring
  have h1_diff : DifferentiableOn ℝ (eulerHomogOp f) (Ioi 0) := by
    rw [heuler1]; exact Differentiable.differentiableOn fun y ↦ (hg₁_deriv y).differentiableAt
  have hconv1 : MellinConvergent (eulerHomogOp f) α := by
    rw [heuler1]
    simpa only [pow_one] using
      mellinConvergent_pow_mul_logNormalPolyAux m hv hδ 1 2 d₀ d₁ 0 (α : ℂ)
  have hconv2 : MellinConvergent (eulerHomogOp^[2] f) α := by
    rw [heuler2]
    exact (hasMellin_add
      (by simpa only [pow_one] using
        mellinConvergent_pow_mul_logNormalPolyAux m hv hδ 1 2 d₀ d₁ 0 (α : ℂ))
      (mellinConvergent_pow_mul_logNormalPolyAux m hv hδ 2 3 e₀ e₁ e₂ (α : ℂ))).1
  rw [funext (shiftedLogNormalMellin_def m v δ)]
  exact verticalIntegrable_mellin_of_eulerHomogOp_two
    (Differentiable.differentiableOn fun y ↦ (hf_deriv y).differentiableAt)
    h1_diff (mellinConvergent_shiftedLogNormalPDFReal m hv hδ α) hconv1 hconv2

/-- Vertical integrability of the `n`-fold product of shifted lognormal Mellin transforms along
every real abscissa `α : ℝ` (`0 < n`, `0 ≤ δ`, `∀ i, v i ≠ 0`). -/
theorem verticalIntegrable_prod_shiftedLogNormalMellin {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (α : ℝ) :
    Complex.VerticalIntegrable
      (fun s : ℂ ↦ ∏ i : Fin n, shiftedLogNormalMellin (m i) (v i) δ s) α := by
  let i₀ : Fin n := ⟨0, hn⟩
  let C : ℝ := ∏ j ∈ Finset.univ.erase i₀,
    mellinL1Norm (fun y : ℝ ↦ (shiftedLogNormalPDFReal (m j) (v j) δ y : ℂ)) α
  have h0 : Integrable
      (fun t : ℝ ↦ shiftedLogNormalMellin (m i₀) (v i₀) δ ((α : ℂ) + (t : ℂ) * I)) volume :=
    verticalIntegrable_shiftedLogNormalMellin (m i₀) (hv i₀) hδ α
  have hfactor_cont : ∀ i : Fin n,
      Continuous (fun t : ℝ ↦ shiftedLogNormalMellin (m i) (v i) δ ((α : ℂ) + (t : ℂ) * I)) :=
    fun i ↦ by
      have heq : (fun t : ℝ ↦ shiftedLogNormalMellin (m i) (v i) δ ((α : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ mellin (fun y : ℝ ↦ (shiftedLogNormalPDFReal (m i) (v i) δ y : ℂ))
            ((α : ℂ) + (t : ℂ) * I) := funext fun _ ↦ shiftedLogNormalMellin_def _ _ _ _
      rw [heq]
      exact continuous_mellin_vertical
        (mellinConvergent_shiftedLogNormalPDFReal (m i) (hv i) hδ α)
  have hcont : Continuous
      (fun t : ℝ ↦ ∏ i : Fin n,
        shiftedLogNormalMellin (m i) (v i) δ ((α : ℂ) + (t : ℂ) * I)) := by fun_prop
  refine (h0.norm.const_mul C).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  dsimp only [C]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), norm_mul, mul_comm, norm_prod]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  gcongr with j _
  rw [shiftedLogNormalMellin_def]
  simpa only [show ((α : ℂ) + (t : ℂ) * I).re = α by simp] using
    norm_mellin_le_mellinL1Norm (fun y : ℝ ↦ (shiftedLogNormalPDFReal (m j) (v j) δ y : ℂ))
      ((α : ℂ) + (t : ℂ) * I)

/-- Vertical integrability of `s ↦ shiftedLogNormalMellin m v δ s ^ n` along every real abscissa
`α : ℝ` (`0 < n`, `0 ≤ δ`, `v ≠ 0`). -/
theorem verticalIntegrable_shiftedLogNormalMellin_pow {n : ℕ} (hn : 0 < n)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (α : ℝ) :
    Complex.VerticalIntegrable (fun s : ℂ ↦ shiftedLogNormalMellin m v δ s ^ n) α := by
  simpa using verticalIntegrable_prod_shiftedLogNormalMellin hn (fun _ ↦ m) (fun _ ↦ hv) hδ α

/-- Uniqueness of Mellin inversion on `(0, ∞)`: any continuous real function `g` on `(0, ∞)` that
is Mellin-convergent at `α : ℝ` and shares the vertical-line Mellin transform
`∏ i, shiftedLogNormalMellin (m i) (v i) δ (α + β * I)` agrees with
`prodShiftedLogNormalPDFReal n m v δ` everywhere on `(0, ∞)`. -/
theorem eqOn_Ioi_prodShiftedLogNormalPDFReal_of_mellin_eq {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    {g : ℝ → ℝ} {α : ℝ} (hg_cont : ContinuousOn g (Ioi 0))
    (hg_conv : MellinConvergent (fun x : ℝ ↦ (g x : ℂ)) α)
    (hmellin : ∀ β : ℝ, mellin (fun x : ℝ ↦ (g x : ℂ)) ((α : ℂ) + (β : ℂ) * I) =
      ∏ i : Fin n, shiftedLogNormalMellin (m i) (v i) δ ((α : ℂ) + (β : ℂ) * I)) :
    EqOn g (prodShiftedLogNormalPDFReal n m v δ) (Ioi 0) := fun _ hx ↦
  Complex.ofReal_injective <| eqOn_Ioi_of_mellin_vertical_eq hg_conv
    (mellinConvergent_prodShiftedLogNormalPDFReal hn m hv hδ α)
    (Complex.continuous_ofReal.comp_continuousOn hg_cont)
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_prodShiftedLogNormalPDFReal_Ioi hn m hv hδ))
    (fun β ↦ by rw [hmellin β, mellin_prodShiftedLogNormalPDFReal hn m hv hδ]) hx

/-- Pointwise Mellin inversion formula for general parameters: for every real abscissa `α : ℝ`,
`0 < n`, `0 ≤ δ`, `∀ i, v i ≠ 0`, and `0 < x`, `mellinInv α` of the product of Mellin transforms
recovers `prodShiftedLogNormalPDFReal n m v δ x`. -/
theorem mellinInv_prod_shiftedLogNormalMellin_eq {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (α : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinInv α (fun s : ℂ ↦ ∏ i : Fin n, shiftedLogNormalMellin (m i) (v i) δ s) x =
      (prodShiftedLogNormalPDFReal n m v δ x : ℂ) := by
  let F : ℝ → ℂ := fun u ↦ (prodShiftedLogNormalPDFReal n m v δ u : ℂ)
  have hmellin_eq : (fun s : ℂ ↦ ∏ i : Fin n, shiftedLogNormalMellin (m i) (v i) δ s) =
      mellin F := funext fun s ↦ (mellin_prodShiftedLogNormalPDFReal hn m hv hδ s).symm
  have hvert : Complex.VerticalIntegrable (mellin F) α := by
    rw [← hmellin_eq]; exact verticalIntegrable_prod_shiftedLogNormalMellin hn m hv hδ α
  rw [hmellin_eq]
  exact mellinInv_mellin_eq α F hx
    (mellinConvergent_prodShiftedLogNormalPDFReal hn m hv hδ α) hvert
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_prodShiftedLogNormalPDFReal_Ioi hn m hv hδ)).continuousAt
      (isOpen_Ioi.mem_nhds hx))

/-- Pointwise Mellin inversion formula in the i.i.d. case: for every real abscissa `α : ℝ`,
`0 < n`, `0 ≤ δ`, `v ≠ 0`, and `0 < x`, `mellinInv α` applied to
`s ↦ shiftedLogNormalMellin m v δ s ^ n` equals `(iidProdShiftedLogNormalPDFReal n m v δ x : ℂ)`.
-/
theorem mellinInv_iidProd_shiftedLogNormalMellin_eq {n : ℕ} (hn : 0 < n)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinInv α (fun s : ℂ ↦ shiftedLogNormalMellin m v δ s ^ n) x =
      (iidProdShiftedLogNormalPDFReal n m v δ x : ℂ) := by
  simpa [iidProdShiftedLogNormalPDFReal_def] using
    mellinInv_prod_shiftedLogNormalMellin_eq hn (fun _ ↦ m) (fun _ ↦ hv) hδ α hx

/-- Improper vertical contour-integral Mellin inversion formula for general parameters: for every
real abscissa `α : ℝ`, `0 < n`, `0 ≤ δ`, `∀ i, v i ≠ 0`, and `0 < x`, the symmetric vertical
contour integral converges as `R → +∞` to `(prodShiftedLogNormalPDFReal n m v δ x : ℂ)`. -/
theorem tendsto_verticalIntegral_prod_shiftedLogNormalMellin_eq {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi * I)⁻¹ *
        ∫ β in (-R)..R, (x : ℂ) ^ (-((α : ℂ) + (β : ℂ) * I)) *
          (∏ i : Fin n, shiftedLogNormalMellin (m i) (v i) δ ((α : ℂ) + (β : ℂ) * I)) * I)
      atTop (𝓝 (prodShiftedLogNormalPDFReal n m v δ x : ℂ)) := by
  have htend := tendsto_verticalSegmentIntegral_mellinInv hx
    (verticalIntegrable_prod_shiftedLogNormalMellin hn m hv hδ α)
  rw [mellinInv_prod_shiftedLogNormalMellin_eq hn m hv hδ α hx] at htend
  refine htend.congr fun R ↦ ?_
  congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Improper vertical contour-integral Mellin inversion formula in the i.i.d. case: for every real
abscissa `α : ℝ`, `0 < n`, `0 ≤ δ`, `v ≠ 0`, and `0 < x`, the symmetric line integral of
`x ^ (-(α + β * I)) * shiftedLogNormalMellin m v δ (α + β * I) ^ n * I` converges as `R → +∞` to
`(iidProdShiftedLogNormalPDFReal n m v δ x : ℂ)`. -/
theorem tendsto_verticalIntegral_shiftedLogNormalMellin_pow_eq {n : ℕ} (hn : 0 < n)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi * I)⁻¹ *
        ∫ β in (-R)..R, (x : ℂ) ^ (-((α : ℂ) + (β : ℂ) * I)) *
          shiftedLogNormalMellin m v δ ((α : ℂ) + (β : ℂ) * I) ^ n * I)
      atTop (𝓝 (iidProdShiftedLogNormalPDFReal n m v δ x : ℂ)) := by
  simpa [iidProdShiftedLogNormalPDFReal_def] using
    tendsto_verticalIntegral_prod_shiftedLogNormalMellin_eq hn (fun _ ↦ m) (fun _ ↦ hv) hδ α hx

end Papers.arxiv_2405_09283
