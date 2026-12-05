module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Reuter, Rainer Schwabe, "Poisson
   Regression in one Covariate on Massive Data", arXiv:2403.18432,
   https://arxiv.org/abs/2403.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18432.Examples

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential $D$-Efficiency Asymptotics and Joint-Hypothesis Benchmarks

This module formalizes Section 4 Example 4.1 ($D$-efficiency scale invariance, asymptotic
efficiency as $\beta_1 \to -\infty$, and parameter misspecification) and non-vacuous
joint-hypothesis benchmarks for univariate Poisson regression subsampling.

## Source correspondence

From `ManuskriptPoisson.tex`:

- Section 4, Example 4.1 (`\label{example:Exp-Eff}`, lines 723–801):
  `dEfficiency_exp_uniformSubsampling_scale_ratio`, `dEfficiency_exp_oneSidedDesign_scale_ratio`,
  `dEfficiency_exp_twoSidedDesign_scale_ratio`, `dEfficiency_exp_misspecified_scale_ratio`,
  `tendsto_dEfficiency_exp_uniformSubsampling_atBot`,
  `tendsto_dEfficiency_exp_oneSidedDesign_atBot`,
  `tendsto_dEfficiency_exp_twoSidedDesign_atBot`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2403_18432

/-! ### 3. Example 4.1: Exponential $D$-Efficiency and Asymptotic Behavior -/

private lemma isSubsamplingDesign_of_opt {f_X : ℝ → ℝ} {α : ℝ} {β : Fin 2 → ℝ} {f_ξ : ℝ → ℝ}
    (hopt : IsLocallyDOptimalSubsampling f_X α β f_ξ) : IsSubsamplingDesign f_X α f_ξ :=
  ((isLocallyDOptimalSubsampling_def f_X α β f_ξ).mp hopt).1

private lemma dEfficiency_exp_scale_aux {lam α β₀ β₁ : ℝ}
    {f_ξ_lam f_ξ_std f_star_lam f_star_std : ℝ → ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (hα : 0 < α)
    (hξ_std : IsSubsamplingDesign (expDensity 1) α f_ξ_std)
    (hξ_eq : f_ξ_lam = affineDensity (1 / lam) 0 f_ξ_std)
    (hopt_std : IsLocallyDOptimalSubsampling (expDensity 1) α ![0, β₁ / lam] f_star_std)
    (hopt_lam : IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁] f_star_lam) :
    dEfficiency f_ξ_lam f_star_lam ![β₀, β₁] =
      dEfficiency f_ξ_std f_star_std ![0, β₁ / lam] := by
  have ha : 1 / lam ≠ 0 := (one_div_pos.mpr hlam).ne'
  have hratio : β₁ / lam < 1 := (div_lt_one hlam).mpr hβ₁
  have hparam : affineParam (1 / lam) 0 ![β₀, β₁ / lam] = ![β₀, β₁] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, affineParam_zero, Matrix.cons_val_zero, mul_zero,
        zero_div, sub_zero]
    · simp only [Fin.mk_one, Fin.isValue, affineParam_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]; field_simp [hlam.ne']
  have hopt_std' := (isLocallyDOptimalSubsampling_iff_of_eq_snd
    (by simp : (![0, β₁ / lam] : Fin 2 → ℝ) 1 = (![β₀, β₁ / lam] : Fin 2 → ℝ) 1)
    (isCovariateDensity_expDensity zero_lt_one)
    (by simpa using hasFiniteTiltMoment_expDensity zero_lt_one hratio) hα f_star_std).mp
    hopt_std
  have hopt_push := (isLocallyDOptimalSubsampling_exp_scale hlam hβ₁ hα f_star_std).mp hopt_std'
  have hM_eq : designInfoMatrix f_star_lam ![β₀, β₁] =
      designInfoMatrix (affineDensity (1 / lam) 0 f_star_std) ![β₀, β₁] :=
    designInfoMatrix_eq_of_isLocallyDOptimalSubsampling ![β₀, β₁]
      (isCovariateDensity_expDensity hlam) (hasFiniteTiltMoment_expDensity hlam hβ₁) hα
      hopt_lam hopt_push
  have hintercept :
      dEfficiency f_ξ_std f_star_std ![β₀, β₁ / lam] =
        dEfficiency f_ξ_std f_star_std ![0, β₁ / lam] := by
    rw [dEfficiency_eq_stdDet ![β₀, β₁ / lam] (isCovariateDensity_expDensity zero_lt_one)
        (hasFiniteTiltMoment_expDensity zero_lt_one hratio) hξ_std
        (isSubsamplingDesign_of_opt hopt_std'),
      dEfficiency_eq_stdDet ![0, β₁ / lam] (isCovariateDensity_expDensity zero_lt_one)
        (hasFiniteTiltMoment_expDensity zero_lt_one hratio) hξ_std
        (isSubsamplingDesign_of_opt hopt_std')]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [dEfficiency_def, hM_eq, hξ_eq, ← dEfficiency_def, ← hparam,
    dEfficiency_affine 0 ha ![β₀, β₁ / lam]
      (isCovariateDensity_expDensity zero_lt_one)
      (hasFiniteTiltMoment_expDensity zero_lt_one hratio) hξ_std
      (isSubsamplingDesign_of_opt hopt_std'),
    hintercept]

/-- Scale invariance of $D$-efficiency for uniform random subsampling $\xi_\alpha$ on an
exponential covariate (Example 4.1, line 727). -/
theorem dEfficiency_exp_uniformSubsampling_scale_ratio {lam α β₀ β₁ : ℝ}
    {f_star_lam f_star_std : ℝ → ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hopt_std : IsLocallyDOptimalSubsampling (expDensity 1) α ![0, β₁ / lam] f_star_std)
    (hopt_lam : IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁] f_star_lam) :
    dEfficiency (uniformSubsampling α (expDensity lam)) f_star_lam ![β₀, β₁] =
      dEfficiency (uniformSubsampling α (expDensity 1)) f_star_std ![0, β₁ / lam] := by
  refine dEfficiency_exp_scale_aux hlam hβ₁ hα0
    (isSubsamplingDesign_uniformSubsampling (isCovariateDensity_expDensity zero_lt_one)
      hα0.le hα1) ?_ hopt_std hopt_lam
  rw [affineDensity_uniformSubsampling, affineDensity_expDensity_one hlam]

/-- Scale invariance of $D$-efficiency for the one-sided design $\xi_{os}$ on an exponential
covariate (Example 4.1, line 727). -/
theorem dEfficiency_exp_oneSidedDesign_scale_ratio {lam α β₀ β₁ : ℝ}
    {f_star_lam f_star_std : ℝ → ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hopt_std : IsLocallyDOptimalSubsampling (expDensity 1) α ![0, β₁ / lam] f_star_std)
    (hopt_lam : IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁] f_star_lam) :
    dEfficiency (oneSidedDesign (expDensity lam) α) f_star_lam ![β₀, β₁] =
      dEfficiency (oneSidedDesign (expDensity 1) α) f_star_std ![0, β₁ / lam] := by
  refine dEfficiency_exp_scale_aux hlam hβ₁ hα.1
    (isSubsamplingDesign_oneSidedDesign (isCovariateDensity_expDensity zero_lt_one) hα)
    ?_ hopt_std hopt_lam
  rw [affineDensity_oneSidedDesign_of_pos 0 (one_div_pos.mpr hlam)
    (isCovariateDensity_expDensity zero_lt_one) hα, affineDensity_expDensity_one hlam]

/-- Scale invariance of $D$-efficiency for the two-sided design $\xi_{ts}$ on an exponential
covariate (Example 4.1, line 727). -/
theorem dEfficiency_exp_twoSidedDesign_scale_ratio {lam α β₀ β₁ : ℝ}
    {f_star_lam f_star_std : ℝ → ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hopt_std : IsLocallyDOptimalSubsampling (expDensity 1) α ![0, β₁ / lam] f_star_std)
    (hopt_lam : IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁] f_star_lam) :
    dEfficiency (twoSidedDesign (expDensity lam) α) f_star_lam ![β₀, β₁] =
      dEfficiency (twoSidedDesign (expDensity 1) α) f_star_std ![0, β₁ / lam] := by
  refine dEfficiency_exp_scale_aux hlam hβ₁ hα.1
    (isSubsamplingDesign_twoSidedDesign (isCovariateDensity_expDensity zero_lt_one) hα)
    ?_ hopt_std hopt_lam
  rw [affineDensity_twoSidedDesign_of_pos 0 (one_div_pos.mpr hlam)
    (isCovariateDensity_expDensity zero_lt_one) hα, affineDensity_expDensity_one hlam]

/-- Scale invariance of $D$-efficiency under parameter misspecification on an exponential
covariate (Example 4.1, lines 773–783). -/
theorem dEfficiency_exp_misspecified_scale_ratio {lam α β₀ β₁ β₀' β₁' : ℝ}
    {f_miss_lam f_miss_std f_star_lam f_star_std : ℝ → ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (hβ₁' : β₁' < lam) (hα0 : 0 < α) (hα1 : α < 1)
    (hmiss_std : IsLocallyDOptimalSubsampling (expDensity 1) α ![0, β₁' / lam] f_miss_std)
    (hmiss_lam : IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀', β₁'] f_miss_lam)
    (hopt_std : IsLocallyDOptimalSubsampling (expDensity 1) α ![0, β₁ / lam] f_star_std)
    (hopt_lam : IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁] f_star_lam) :
    dEfficiency f_miss_lam f_star_lam ![β₀, β₁] =
      dEfficiency f_miss_std f_star_std ![0, β₁ / lam] := by
  have hratio' : β₁' / lam < 1 := (div_lt_one hlam).mpr hβ₁'
  have hmiss_std' := (isLocallyDOptimalSubsampling_iff_of_eq_snd
    (by simp : (![0, β₁' / lam] : Fin 2 → ℝ) 1 = (![β₀', β₁' / lam] : Fin 2 → ℝ) 1)
    (isCovariateDensity_expDensity zero_lt_one)
    (by simpa using hasFiniteTiltMoment_expDensity zero_lt_one hratio') hα0 f_miss_std).mp
    hmiss_std
  have hmiss_push := (isLocallyDOptimalSubsampling_exp_scale hlam hβ₁' hα0 f_miss_std).mp hmiss_std'
  have hae_miss : f_miss_lam =ᵐ[volume] affineDensity (1 / lam) 0 f_miss_std :=
    ae_eq_of_isLocallyDOptimalSubsampling ![β₀', β₁']
      (isCovariateDensity_expDensity hlam) (hasFiniteTiltMoment_expDensity hlam hβ₁') hα0 hα1
      hmiss_lam hmiss_push
  have hmom (k : ℕ) :
      designMoment f_miss_lam β₁ k = designMoment (affineDensity (1 / lam) 0 f_miss_std) β₁ k := by
    rw [designMoment_def, designMoment_def]
    refine integral_congr_ae (hae_miss.mono fun x hx ↦ ?_); dsimp only; rw [hx]
  have hM_miss : designInfoMatrix f_miss_lam ![β₀, β₁] =
      designInfoMatrix (affineDensity (1 / lam) 0 f_miss_std) ![β₀, β₁] := by
    have hf := isCovariateDensity_expDensity hlam
    have hm := hasFiniteTiltMoment_expDensity hlam hβ₁
    have hs1 := isSubsamplingDesign_of_opt hmiss_lam
    have hs2 := isSubsamplingDesign_of_opt hmiss_push
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, designInfoMatrix_apply_00 ![β₀, β₁] hf hm hs1,
        designInfoMatrix_apply_00 ![β₀, β₁] hf hm hs2,
        designInfoMatrix_apply_01 ![β₀, β₁] hf hm hs1,
        designInfoMatrix_apply_01 ![β₀, β₁] hf hm hs2,
        designInfoMatrix_apply_10 ![β₀, β₁] hf hm hs1,
        designInfoMatrix_apply_10 ![β₀, β₁] hf hm hs2,
        designInfoMatrix_apply_11 ![β₀, β₁] hf hm hs1,
        designInfoMatrix_apply_11 ![β₀, β₁] hf hm hs2] <;>
      rw [hmom]
  rw [dEfficiency_def, hM_miss, ← dEfficiency_def]
  exact dEfficiency_exp_scale_aux hlam hβ₁ hα0 (isSubsamplingDesign_of_opt hmiss_std) rfl
    hopt_std hopt_lam

private lemma stdDet_expDensity {lam β₁ : ℝ} (hlam : 0 < lam) (hβ₁ : β₁ < lam) :
    stdDet (expDensity lam) β₁ = lam ^ 2 / (lam - β₁) ^ 4 := by
  have hr : lam - β₁ ≠ 0 := (sub_pos.mpr hβ₁).ne'
  rw [stdDet_def, designMoment_expDensity hlam hβ₁ (by decide),
    designMoment_expDensity hlam hβ₁ (by decide), designMoment_expDensity hlam hβ₁ (by decide),
    expTailMoment_two, expTailMoment_one, expTailMoment_zero]
  simp only [mul_zero, Real.exp_zero, mul_one, zero_add, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  field_simp [hr]; ring

private lemma stdDet_oneSidedDesign_expDensity {lam α β₁ : ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    stdDet (oneSidedDesign (expDensity lam) α) β₁ =
      (lam ^ 2 / (lam - β₁) ^ 4) *
        (1 - (((lam - β₁) * covariateQuantile (expDensity lam) α) ^ 2 + 2) *
          Real.exp (-((lam - β₁) * covariateQuantile (expDensity lam) α)) +
          (Real.exp (-((lam - β₁) * covariateQuantile (expDensity lam) α))) ^ 2) := by
  have hr : lam - β₁ ≠ 0 := (sub_pos.mpr hβ₁).ne'
  have hae : oneSidedDesign (expDensity lam) α =ᵐ[volume]
      indicatorDesign (expDensity lam) (Set.Iic (covariateQuantile (expDensity lam) α)) :=
    Eventually.of_forall (oneSidedDesign_def (expDensity lam) α ▸ fun _ ↦ rfl)
  rw [stdDet_def, designMoment_exp_oneInterval hlam hβ₁ hα (by decide) hae,
    designMoment_exp_oneInterval hlam hβ₁ hα (by decide) hae,
    designMoment_exp_oneInterval hlam hβ₁ hα (by decide) hae,
    expTailMoment_two, expTailMoment_one, expTailMoment_zero,
    expTailMoment_two, expTailMoment_one, expTailMoment_zero]
  simp only [mul_zero, Real.exp_zero, mul_one, zero_add, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  field_simp [hr]; ring

private lemma tendsto_stdDet_os_div_full_exp_atBot {lam α : ℝ}
    (hlam : 0 < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun β₁ : ℝ ↦
        stdDet (oneSidedDesign (expDensity lam) α) β₁ / stdDet (expDensity lam) β₁)
      atBot (𝓝 1) := by
  have hf := isCovariateDensity_expDensity hlam
  set q := covariateQuantile (expDensity lam) α
  have hq : 0 < q := by
    dsimp [q]; rw [covariateQuantile_expDensity hlam hα]
    exact div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hα.2) (by linarith [hα.1]))) hlam
  have hu_top : Tendsto (fun β₁ : ℝ ↦ (lam - β₁) * q) atBot atTop := by
    have hsub : Tendsto (fun β₁ : ℝ ↦ lam - β₁) atBot atTop := by
      rw [show (fun β₁ : ℝ ↦ lam - β₁) = fun β₁ ↦ -β₁ + lam from funext fun β₁ ↦ sub_eq_neg_add _ _]
      exact tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds
    exact hsub.atTop_mul_const hq
  have hexp_lim : Tendsto (fun β₁ : ℝ ↦ Real.exp (-((lam - β₁) * q))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu_top)
  have hu2exp_lim :
      Tendsto (fun β₁ : ℝ ↦ ((lam - β₁) * q) ^ 2 * Real.exp (-((lam - β₁) * q))) atBot (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu_top
  have heq : ∀ᶠ β₁ : ℝ in atBot,
      stdDet (oneSidedDesign (expDensity lam) α) β₁ / stdDet (expDensity lam) β₁ =
        1 - (((lam - β₁) * q) ^ 2 + 2) * Real.exp (-((lam - β₁) * q)) +
          (Real.exp (-((lam - β₁) * q))) ^ 2 := by
    refine (eventually_lt_atBot (0 : ℝ)).mono fun β₁ hβ₁ ↦ ?_
    have hβ₁' : β₁ < lam := hβ₁.trans hlam
    have hfull_pos : 0 < stdDet (expDensity lam) β₁ :=
      stdDet_pos hf (hasFiniteTiltMoment_expDensity hlam hβ₁')
        (isSubsamplingDesign_self hf) zero_lt_one
    rw [stdDet_expDensity hlam hβ₁'] at hfull_pos
    rw [stdDet_oneSidedDesign_expDensity hlam hβ₁' hα, stdDet_expDensity hlam hβ₁']
    dsimp [q]; exact mul_div_cancel_left₀ _ hfull_pos.ne'
  rw [tendsto_congr' heq]
  have hlim : Tendsto (fun β₁ : ℝ ↦
      1 - (((lam - β₁) * q) ^ 2 * Real.exp (-((lam - β₁) * q)) +
        2 * Real.exp (-((lam - β₁) * q))) +
        (Real.exp (-((lam - β₁) * q))) ^ 2) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (hu2exp_lim.add (hexp_lim.const_mul 2))).add
      (hexp_lim.pow 2)
  refine hlim.congr fun β₁ ↦ ?_; ring

private lemma tendsto_stdDet_opt_div_full_exp_atBot {lam α β₀ : ℝ}
    (hlam : 0 < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {f_ξ_star : ℝ → ℝ → ℝ}
    (hopt : ∀ β₁ < 0, IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁] (f_ξ_star β₁)) :
    Tendsto (fun β₁ : ℝ ↦ stdDet (f_ξ_star β₁) β₁ / stdDet (expDensity lam) β₁)
      atBot (𝓝 1) := by
  have hf := isCovariateDensity_expDensity hlam
  have hos := isSubsamplingDesign_oneSidedDesign hf hα
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_stdDet_os_div_full_exp_atBot hlam hα) tendsto_const_nhds ?_ ?_
  · refine (eventually_lt_atBot (0 : ℝ)).mono fun β₁ hβ₁ ↦ ?_
    have hβ₁' : β₁ < lam := hβ₁.trans hlam
    have hm := hasFiniteTiltMoment_expDensity hlam hβ₁'
    have hfull_pos : 0 < stdDet (expDensity lam) β₁ :=
      stdDet_pos hf hm (isSubsamplingDesign_self hf) zero_lt_one
    have hopt_slope := (isLocallyDOptimalSubsampling_iff_atSlope ![β₀, β₁] hf hm hα.1
      (f_ξ_star β₁)).mp (hopt β₁ hβ₁)
    have hle := ((isLocallyDOptimalAtSlope_def (expDensity lam) α (![β₀, β₁] 1)
      (f_ξ_star β₁)).mp hopt_slope).2 _ hos
    exact div_le_div_of_nonneg_right hle hfull_pos.le
  · refine (eventually_lt_atBot (0 : ℝ)).mono fun β₁ hβ₁ ↦ ?_
    have hβ₁' : β₁ < lam := hβ₁.trans hlam
    have hm := hasFiniteTiltMoment_expDensity hlam hβ₁'
    have hfull_pos : 0 < stdDet (expDensity lam) β₁ :=
      stdDet_pos hf hm (isSubsamplingDesign_self hf) zero_lt_one
    exact (div_le_one hfull_pos).mpr
      (stdDet_le_of_isSubsamplingDesign hf hm (isSubsamplingDesign_of_opt (hopt β₁ hβ₁)) hα.1)

/-- Asymptotic $D$-efficiency of uniform random subsampling $\xi_\alpha$ on an exponential
covariate as $\beta_1 \to -\infty$ (Example 4.1, line 768). -/
theorem tendsto_dEfficiency_exp_uniformSubsampling_atBot {lam α β₀ : ℝ}
    (hlam : 0 < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {f_ξ_star : ℝ → ℝ → ℝ}
    (hopt : ∀ β₁ < 0, IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁] (f_ξ_star β₁)) :
    Tendsto (fun β₁ : ℝ ↦
        dEfficiency (uniformSubsampling α (expDensity lam)) (f_ξ_star β₁) ![β₀, β₁])
      atBot (𝓝 α) := by
  have hf := isCovariateDensity_expDensity hlam
  have hlim_ratio := tendsto_stdDet_opt_div_full_exp_atBot hlam hα hopt
  have heq : ∀ᶠ β₁ : ℝ in atBot,
      dEfficiency (uniformSubsampling α (expDensity lam)) (f_ξ_star β₁) ![β₀, β₁] =
        Real.sqrt (α ^ 2 / (stdDet (f_ξ_star β₁) β₁ / stdDet (expDensity lam) β₁)) := by
    refine (eventually_lt_atBot (0 : ℝ)).mono fun β₁ hβ₁ ↦ ?_
    have hβ₁' : β₁ < lam := hβ₁.trans hlam
    have hm := hasFiniteTiltMoment_expDensity hlam hβ₁'
    have hfull_pos : 0 < stdDet (expDensity lam) β₁ :=
      stdDet_pos hf hm (isSubsamplingDesign_self hf) zero_lt_one
    have hopt_pos : 0 < stdDet (f_ξ_star β₁) β₁ :=
      stdDet_pos hf hm (isSubsamplingDesign_of_opt (hopt β₁ hβ₁)) hα.1
    rw [dEfficiency_def, det_designInfoMatrix_uniformSubsampling ![β₀, β₁] hf hα.1.le,
      det_designInfoMatrix ![β₀, β₁] hf hm (isSubsamplingDesign_self hf),
      det_designInfoMatrix ![β₀, β₁] hf hm (isSubsamplingDesign_of_opt (hopt β₁ hβ₁))]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1
    have hexp : Real.exp (2 * β₀) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp, hfull_pos.ne', hopt_pos.ne']
  rw [tendsto_congr' heq]
  have hsqrt : Tendsto (fun β₁ : ℝ ↦
      Real.sqrt (α ^ 2 / (stdDet (f_ξ_star β₁) β₁ / stdDet (expDensity lam) β₁)))
      atBot (𝓝 (Real.sqrt (α ^ 2 / 1))) :=
    (tendsto_const_nhds.div hlim_ratio one_ne_zero).sqrt
  rwa [div_one, Real.sqrt_sq hα.1.le] at hsqrt

/-- Asymptotic $D$-efficiency of the one-sided left-tail design $\xi_{os}$ on an exponential
covariate as $\beta_1 \to -\infty$ (Example 4.1, line 768). -/
theorem tendsto_dEfficiency_exp_oneSidedDesign_atBot {lam α β₀ : ℝ}
    (hlam : 0 < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {f_ξ_star : ℝ → ℝ → ℝ}
    (hopt : ∀ β₁ < 0, IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁] (f_ξ_star β₁)) :
    Tendsto (fun β₁ : ℝ ↦
        dEfficiency (oneSidedDesign (expDensity lam) α) (f_ξ_star β₁) ![β₀, β₁])
      atBot (𝓝 1) := by
  have hf := isCovariateDensity_expDensity hlam
  have hos := isSubsamplingDesign_oneSidedDesign hf hα
  have hlim_os := tendsto_stdDet_os_div_full_exp_atBot hlam hα
  have hlim_opt := tendsto_stdDet_opt_div_full_exp_atBot hlam hα hopt
  have heq : ∀ᶠ β₁ : ℝ in atBot,
      dEfficiency (oneSidedDesign (expDensity lam) α) (f_ξ_star β₁) ![β₀, β₁] =
        Real.sqrt
          ((stdDet (oneSidedDesign (expDensity lam) α) β₁ / stdDet (expDensity lam) β₁) /
            (stdDet (f_ξ_star β₁) β₁ / stdDet (expDensity lam) β₁)) := by
    refine (eventually_lt_atBot (0 : ℝ)).mono fun β₁ hβ₁ ↦ ?_
    have hβ₁' : β₁ < lam := hβ₁.trans hlam
    have hm := hasFiniteTiltMoment_expDensity hlam hβ₁'
    have hfull_pos : 0 < stdDet (expDensity lam) β₁ :=
      stdDet_pos hf hm (isSubsamplingDesign_self hf) zero_lt_one
    rw [dEfficiency_eq_stdDet ![β₀, β₁] hf hm hos (isSubsamplingDesign_of_opt (hopt β₁ hβ₁))]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; congr 1; field_simp [hfull_pos.ne']
  rw [tendsto_congr' heq]
  have hsqrt : Tendsto (fun β₁ : ℝ ↦
      Real.sqrt
        ((stdDet (oneSidedDesign (expDensity lam) α) β₁ / stdDet (expDensity lam) β₁) /
          (stdDet (f_ξ_star β₁) β₁ / stdDet (expDensity lam) β₁)))
      atBot (𝓝 (Real.sqrt (1 / 1))) :=
    (hlim_os.div hlim_opt one_ne_zero).sqrt
  rwa [div_one, Real.sqrt_one] at hsqrt

private lemma stdDet_mono_of_le {f_X : ℝ → ℝ} {α₁ α₂ β₁ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (h₁ : IsSubsamplingDesign f_X α₁ f₁) (h₂ : IsSubsamplingDesign f_X α₂ f₂)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hle : ∀ x : ℝ, f₁ x ≤ f₂ x) :
    stdDet f₁ β₁ ≤ stdDet f₂ β₁ := by
  let M₀ := designMoment f₂ β₁ 0
  let M₁ := designMoment f₂ β₁ 1
  let M₂ := designMoment f₂ β₁ 2
  let m₀ := designMoment f₁ β₁ 0
  let m₁ := designMoment f₁ β₁ 1
  let m₂ := designMoment f₁ β₁ 2
  have hM₀ : 0 < M₀ := designMoment_zero_pos hf hm h₂ hα₂
  have hm₀ : 0 < m₀ := designMoment_zero_pos hf hm h₁ hα₁
  have hm₀_le_M₀ : m₀ ≤ M₀ := by
    dsimp [m₀, M₀]; rw [designMoment_def, designMoment_def]
    refine integral_mono (h₁.integrable_pow_mul hf hm (by decide : 0 ≤ 2))
      (h₂.integrable_pow_mul hf hm (by decide : 0 ≤ 2)) fun x ↦ ?_
    exact mul_le_mul_of_nonneg_left (hle x) (by positivity)
  let t := M₁ / M₀
  have hi₀₁ := h₁.integrable_pow_mul hf hm (by decide : 0 ≤ 2)
  have hi₁₁ := h₁.integrable_pow_mul hf hm (by decide : 1 ≤ 2)
  have hi₂₁ := h₁.integrable_pow_mul hf hm (by decide : 2 ≤ 2)
  have hi₀₂ := h₂.integrable_pow_mul hf hm (by decide : 0 ≤ 2)
  have hi₁₂ := h₂.integrable_pow_mul hf hm (by decide : 1 ≤ 2)
  have hi₂₂ := h₂.integrable_pow_mul hf hm (by decide : 2 ≤ 2)
  have hsub₁ : Integrable (fun x : ℝ ↦
      x ^ 2 * Real.exp (β₁ * x) * f₁ x - (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f₁ x)) :=
    hi₂₁.sub (hi₁₁.const_mul (2 * t))
  have hsub₂ : Integrable (fun x : ℝ ↦
      x ^ 2 * Real.exp (β₁ * x) * f₂ x - (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f₂ x)) :=
    hi₂₂.sub (hi₁₂.const_mul (2 * t))
  have hmono :
      ∫ x : ℝ, ((x ^ 2 * Real.exp (β₁ * x) * f₁ x -
        (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f₁ x)) +
        t ^ 2 * (x ^ 0 * Real.exp (β₁ * x) * f₁ x)) ≤
      ∫ x : ℝ, ((x ^ 2 * Real.exp (β₁ * x) * f₂ x -
        (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f₂ x)) +
        t ^ 2 * (x ^ 0 * Real.exp (β₁ * x) * f₂ x)) := by
    refine integral_mono (hsub₁.add (hi₀₁.const_mul (t ^ 2)))
      (hsub₂.add (hi₀₂.const_mul (t ^ 2))) fun x ↦ ?_
    have heq1 : (x ^ 2 * Real.exp (β₁ * x) * f₁ x -
        (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f₁ x)) +
        t ^ 2 * (x ^ 0 * Real.exp (β₁ * x) * f₁ x) =
        (x - t) ^ 2 * Real.exp (β₁ * x) * f₁ x := by ring
    have heq2 : (x ^ 2 * Real.exp (β₁ * x) * f₂ x -
        (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f₂ x)) +
        t ^ 2 * (x ^ 0 * Real.exp (β₁ * x) * f₂ x) =
        (x - t) ^ 2 * Real.exp (β₁ * x) * f₂ x := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left (hle x) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  rw [integral_add hsub₁ (hi₀₁.const_mul (t ^ 2)), integral_sub hi₂₁ (hi₁₁.const_mul (2 * t)),
    integral_const_mul, integral_const_mul, ← designMoment_def, ← designMoment_def,
    ← designMoment_def, integral_add hsub₂ (hi₀₂.const_mul (t ^ 2)),
    integral_sub hi₂₂ (hi₁₂.const_mul (2 * t)), integral_const_mul, integral_const_mul,
    ← designMoment_def, ← designMoment_def, ← designMoment_def] at hmono
  have hM_id : m₂ - 2 * t * m₁ + t ^ 2 * m₀ ≤ stdDet f₂ β₁ / M₀ := by
    have hrhs : M₂ - 2 * t * M₁ + t ^ 2 * M₀ = stdDet f₂ β₁ / M₀ := by
      rw [stdDet_def]; dsimp [t, M₀, M₁, M₂]
      have hM₀_ne : designMoment f₂ β₁ 0 ≠ 0 := hM₀.ne'
      field_simp [hM₀_ne]; ring
    linarith
  have hid₁ : stdDet f₁ β₁ ≤ m₀ * (m₂ - 2 * t * m₁ + t ^ 2 * m₀) := by
    have heq : m₀ * (m₂ - 2 * t * m₁ + t ^ 2 * m₀) = stdDet f₁ β₁ + (m₁ - t * m₀) ^ 2 := by
      rw [stdDet_def]; dsimp [m₀, m₁, m₂]; ring
    linarith [sq_nonneg (m₁ - t * m₀)]
  have hb1 : m₀ * (m₂ - 2 * t * m₁ + t ^ 2 * m₀) ≤ m₀ * (stdDet f₂ β₁ / M₀) :=
    mul_le_mul_of_nonneg_left hM_id hm₀.le
  have hb2 : m₀ * (stdDet f₂ β₁ / M₀) ≤ M₀ * (stdDet f₂ β₁ / M₀) :=
    mul_le_mul_of_nonneg_right hm₀_le_M₀
      (div_nonneg (stdDet_pos hf hm h₂ hα₂).le hM₀.le)
  have hb3 : M₀ * (stdDet f₂ β₁ / M₀) = stdDet f₂ β₁ := mul_div_cancel₀ _ hM₀.ne'
  linarith

/-- Asymptotic $D$-efficiency of the two-sided tail design $\xi_{ts}$ on an exponential
covariate as $\beta_1 \to -\infty$ (Example 4.1, line 768). -/
theorem tendsto_dEfficiency_exp_twoSidedDesign_atBot {lam α β₀ : ℝ}
    (hlam : 0 < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {f_ξ_star : ℝ → ℝ → ℝ}
    (hopt : ∀ β₁ < 0, IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁] (f_ξ_star β₁)) :
    Tendsto (fun β₁ : ℝ ↦
        dEfficiency (twoSidedDesign (expDensity lam) α) (f_ξ_star β₁) ![β₀, β₁])
      atBot (𝓝 1) := by
  have hf := isCovariateDensity_expDensity hlam
  have hhalf : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hos_half := isSubsamplingDesign_oneSidedDesign hf hhalf
  have hts := isSubsamplingDesign_twoSidedDesign hf hα
  have hlim_ts :
      Tendsto (fun β₁ : ℝ ↦
        stdDet (twoSidedDesign (expDensity lam) α) β₁ / stdDet (expDensity lam) β₁)
      atBot (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_stdDet_os_div_full_exp_atBot hlam hhalf) tendsto_const_nhds ?_ ?_
    · refine (eventually_lt_atBot (0 : ℝ)).mono fun β₁ hβ₁ ↦ ?_
      have hm := hasFiniteTiltMoment_expDensity hlam (hβ₁.trans hlam)
      have hfull_pos : 0 < stdDet (expDensity lam) β₁ :=
        stdDet_pos hf hm (isSubsamplingDesign_self hf) zero_lt_one
      have hle_pt : ∀ x : ℝ,
          oneSidedDesign (expDensity lam) (α / 2) x ≤ twoSidedDesign (expDensity lam) α x := by
        intro x; simp only [oneSidedDesign_apply, twoSidedDesign_apply, Set.indicator_apply,
          Set.mem_union, Set.mem_Iic, Set.mem_Ici]
        by_cases hx : x ≤ covariateQuantile (expDensity lam) (α / 2)
        · simp [hx]
        · by_cases hx2 : covariateQuantile (expDensity lam) (1 - α / 2) ≤ x
          · simp only [hx, hx2, or_true, ↓reduceIte]; exact hf.nonneg x
          · simp [hx, hx2]
      exact div_le_div_of_nonneg_right
        (stdDet_mono_of_le hf hm hos_half hts hhalf.1 hα.1 hle_pt) hfull_pos.le
    · refine (eventually_lt_atBot (0 : ℝ)).mono fun β₁ hβ₁ ↦ ?_
      have hm := hasFiniteTiltMoment_expDensity hlam (hβ₁.trans hlam)
      have hfull_pos : 0 < stdDet (expDensity lam) β₁ :=
        stdDet_pos hf hm (isSubsamplingDesign_self hf) zero_lt_one
      exact (div_le_one hfull_pos).mpr (stdDet_le_of_isSubsamplingDesign hf hm hts hα.1)
  have hlim_opt := tendsto_stdDet_opt_div_full_exp_atBot hlam hα hopt
  have heq : ∀ᶠ β₁ : ℝ in atBot,
      dEfficiency (twoSidedDesign (expDensity lam) α) (f_ξ_star β₁) ![β₀, β₁] =
        Real.sqrt
          ((stdDet (twoSidedDesign (expDensity lam) α) β₁ / stdDet (expDensity lam) β₁) /
            (stdDet (f_ξ_star β₁) β₁ / stdDet (expDensity lam) β₁)) := by
    refine (eventually_lt_atBot (0 : ℝ)).mono fun β₁ hβ₁ ↦ ?_
    have hm := hasFiniteTiltMoment_expDensity hlam (hβ₁.trans hlam)
    have hfull_pos : 0 < stdDet (expDensity lam) β₁ :=
      stdDet_pos hf hm (isSubsamplingDesign_self hf) zero_lt_one
    rw [dEfficiency_eq_stdDet ![β₀, β₁] hf hm hts (isSubsamplingDesign_of_opt (hopt β₁ hβ₁))]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; congr 1; field_simp [hfull_pos.ne']
  rw [tendsto_congr' heq]
  have hsqrt : Tendsto (fun β₁ : ℝ ↦
      Real.sqrt
        ((stdDet (twoSidedDesign (expDensity lam) α) β₁ / stdDet (expDensity lam) β₁) /
          (stdDet (f_ξ_star β₁) β₁ / stdDet (expDensity lam) β₁)))
      atBot (𝓝 (Real.sqrt (1 / 1))) :=
    (hlim_ts.div hlim_opt one_ne_zero).sqrt
  rwa [div_one, Real.sqrt_one] at hsqrt

/-! ### 4. Non-Vacuous Joint-Hypothesis Benchmarks -/

private lemma sensitivity_le_of_quad_le_exp_mul {f_X : ℝ → ℝ} {α β₁ x y : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α)
    (hquad : sensitivityQuad f_ξ β₁ x ≤ Real.exp (β₁ * (y - x)) * sensitivityQuad f_ξ β₁ y) :
    sensitivity f_ξ β₁ x ≤ sensitivity f_ξ β₁ y := by
  have hd : 0 < stdDet f_ξ β₁ := stdDet_pos hf hm hξ hα
  rw [sensitivity_def, sensitivity_def]
  have hexp : Real.exp (β₁ * x) * Real.exp (β₁ * (y - x)) = Real.exp (β₁ * y) := by
    rw [← Real.exp_add]; ring_nf
  calc (stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * x) * sensitivityQuad f_ξ β₁ x
      ≤ (stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * x) *
          (Real.exp (β₁ * (y - x)) * sensitivityQuad f_ξ β₁ y) :=
        mul_le_mul_of_nonneg_left hquad (mul_nonneg (inv_nonneg.mpr hd.le) (Real.exp_nonneg _))
    _ = (stdDet f_ξ β₁)⁻¹ * (Real.exp (β₁ * x) * Real.exp (β₁ * (y - x))) *
          sensitivityQuad f_ξ β₁ y := by ring
    _ = (stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * y) * sensitivityQuad f_ξ β₁ y := by rw [hexp]

private lemma exp_oneSidedDesign_isLocallyDOptimal_witness :
    IsLocallyDOptimalSubsampling (expDensity 1) (1 - Real.exp (-1)) ![0, -4]
      (oneSidedDesign (expDensity 1) (1 - Real.exp (-1))) := by
  let α : ℝ := 1 - Real.exp (-1)
  let β : Fin 2 → ℝ := ![0, -4]
  have hα0 : 0 < α := by
    dsimp [α]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hα1 : α < 1 := by dsimp [α]; linarith [Real.exp_pos (-1)]
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
  have hf := isCovariateDensity_expDensity zero_lt_one
  have hm := hasFiniteTiltMoment_expDensity zero_lt_one (by norm_num : (-4 : ℝ) < 1)
  have hstar := isSubsamplingDesign_oneSidedDesign hf hα
  have hq_val : covariateQuantile (expDensity 1) α = 1 := by
    rw [covariateQuantile_expDensity zero_lt_one hα]
    dsimp [α]; rw [show 1 - (1 - Real.exp (-1)) = Real.exp (-1) by ring, Real.log_exp]; ring
  have hq_uniq : ∀ x > covariateQuantile (expDensity 1) α, α < covariateCdf (expDensity 1) x := by
    intro x hx; rw [hq_val] at hx
    rw [covariateCdf_expDensity zero_lt_one x, ite_eq_right_iff.mpr (fun h ↦ by linarith),
      neg_one_mul]
    dsimp [α]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < -1)]
  have hae : oneSidedDesign (expDensity 1) α =ᵐ[volume]
      indicatorDesign (expDensity 1) (Set.Iic (covariateQuantile (expDensity 1) α)) :=
    Eventually.of_forall (oneSidedDesign_def (expDensity 1) α ▸ fun _ ↦ rfl)
  have hm0 : designMoment (oneSidedDesign (expDensity 1) α) (-4) 0 = (1 - Real.exp (-5)) / 5 := by
    rw [designMoment_exp_oneInterval zero_lt_one (by norm_num) hα (by decide) hae, hq_val,
      expTailMoment_zero, expTailMoment_zero]; norm_num; ring_nf
  have hm1 : designMoment (oneSidedDesign (expDensity 1) α) (-4) 1 =
      (1 - 6 * Real.exp (-5)) / 25 := by
    rw [designMoment_exp_oneInterval zero_lt_one (by norm_num) hα (by decide) hae, hq_val,
      expTailMoment_one, expTailMoment_one, expTailMoment_zero, expTailMoment_zero]
    norm_num; ring_nf
  have hm2 : designMoment (oneSidedDesign (expDensity 1) α) (-4) 2 =
      (2 - 37 * Real.exp (-5)) / 125 := by
    rw [designMoment_exp_oneInterval zero_lt_one (by norm_num) hα (by decide) hae, hq_val,
      expTailMoment_two, expTailMoment_two, expTailMoment_one, expTailMoment_one,
      expTailMoment_zero, expTailMoment_zero]; norm_num; ring_nf
  obtain ⟨e, he_eq⟩ : ∃ e, e = Real.exp (-5) := ⟨_, rfl⟩
  rw [← he_eq] at hm0 hm1 hm2
  have he_pos : 0 < e := he_eq ▸ Real.exp_pos (-5)
  have he_le : e ≤ 1 / 120 := by
    have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat] at h
      norm_num [Nat.factorial] at h; linarith
    have hexp2 : (7 : ℝ) ≤ Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat] at h
      norm_num [Nat.factorial] at h; linarith
    have hexp5 : (120 : ℝ) ≤ Real.exp 5 := by
      rw [show Real.exp 5 = Real.exp 2 * Real.exp 2 * Real.exp 1 by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num]; nlinarith
    rw [he_eq, Real.exp_neg, one_div]; exact (inv_le_inv₀ (Real.exp_pos 5) (by norm_num)).mpr hexp5
  refine (isLocallyDOptimalSubsampling_iff_negSlope β hf hm hα0 hα1
    (by dsimp [β]; norm_num) hq_uniq hstar).mpr
    ⟨Set.Iic (covariateQuantile (expDensity 1) α), hae, Or.inr ⟨rfl, ?_, ?_⟩⟩
  · intro x hx
    rw [hq_val] at hx ⊢
    obtain ⟨u, hu_eq⟩ : ∃ u, u = 1 - x := ⟨_, rfl⟩
    have hu : 0 < u := by linarith
    have hx_eq : x = 1 - u := by linarith
    dsimp [β]; refine sensitivity_le_of_quad_le_exp_mul hf hm hstar hα0 ?_
    rw [show (-4 : ℝ) * (x - 1) = 4 * u by linarith]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Real.sum_le_exp_of_nonneg (by positivity) 9) (sensitivityQuad_pos hf hm hstar hα0 x).le)
    rw [hx_eq, sensitivityQuad_def, sensitivityQuad_def, hm0, hm1, hm2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
    norm_num [Nat.factorial]
    have hdiff :
        (1 + 4 * u + (4 * u) ^ 2 / 2 + (4 * u) ^ 3 / 6 + (4 * u) ^ 4 / 24 +
          (4 * u) ^ 5 / 120 + (4 * u) ^ 6 / 720 + (4 * u) ^ 7 / 5040 +
          (4 * u) ^ 8 / 40320) *
          ((1 - e) / 5 * (1 - u) ^ 2 - 2 * ((1 - 6 * e) / 25) * (1 - u) +
            (2 - 37 * e) / 125) -
          ((1 - e) / 5 * 1 ^ 2 - 2 * ((1 - 6 * e) / 25) * 1 + (2 - 37 * e) / 125) =
        (u / 125) * ((28 - 18 * e) + (1 - 81 * e) * u -
          (116 + 604 * e) / 3 * u ^ 2 - (136 + 984 * e) / 3 * u ^ 3 -
          (224 + 5856 * e) / 15 * u ^ 4 + (992 - 16352 * e) / 45 * u ^ 5 +
          (12928 - 87168 * e) / 315 * u ^ 6 + (12544 - 56064 * e) / 315 * u ^ 7 +
          (5120 - 30720 * e) / 315 * u ^ 8 + (12800 / 315 * (1 - e)) * u ^ 9) := by ring
    have hpoly_lb :
        557 / 20 + 13 / 40 * u - 1211 / 30 * u ^ 2 - 721 / 15 * u ^ 3 - 1364 / 75 * u ^ 4 +
          12836 / 675 * u ^ 5 + 20336 / 525 * u ^ 6 + 20128 / 525 * u ^ 7 +
          4864 / 315 * u ^ 8 + 7616 / 189 * u ^ 9 ≤
        (28 - 18 * e) + (1 - 81 * e) * u -
          (116 + 604 * e) / 3 * u ^ 2 - (136 + 984 * e) / 3 * u ^ 3 -
          (224 + 5856 * e) / 15 * u ^ 4 + (992 - 16352 * e) / 45 * u ^ 5 +
          (12928 - 87168 * e) / 315 * u ^ 6 + (12544 - 56064 * e) / 315 * u ^ 7 +
          (5120 - 30720 * e) / 315 * u ^ 8 + (12800 / 315 * (1 - e)) * u ^ 9 := by
      nlinarith [hu.le, (by positivity : 0 ≤ u ^ 2), (by positivity : 0 ≤ u ^ 3),
        (by positivity : 0 ≤ u ^ 4), (by positivity : 0 ≤ u ^ 5), (by positivity : 0 ≤ u ^ 6),
        (by positivity : 0 ≤ u ^ 7), (by positivity : 0 ≤ u ^ 8), (by positivity : 0 ≤ u ^ 9)]
    have hp_nn :
        0 ≤ 557 / 20 + 13 / 40 * u - 1211 / 30 * u ^ 2 - 721 / 15 * u ^ 3 - 1364 / 75 * u ^ 4 +
          12836 / 675 * u ^ 5 + 20336 / 525 * u ^ 6 + 20128 / 525 * u ^ 7 +
          4864 / 315 * u ^ 8 + 7616 / 189 * u ^ 9 := by
      rcases le_or_gt u (18 / 25) with hu_le | hu_gt
      · have hsos :
            (557 / 20 - 4 / 118125) + 13 / 40 * u - 1211 / 30 * u ^ 2 - 721 / 15 * u ^ 3 -
              1364 / 75 * u ^ 4 + 2246312 / 118125 * u ^ 5 + 20336 / 525 * u ^ 6 +
              20128 / 525 * u ^ 7 + 4864 / 315 * u ^ 8 + 7616 / 189 * u ^ 9 =
            (7616 / 189 * u ^ 7 + 67904 / 945 * u ^ 6 + 62576 / 525 * u ^ 5 +
              4025584 / 23625 * u ^ 4 + 871348 / 4375 * u ^ 3 + 104629868 / 590625 * u ^ 2 +
              12090554 / 118125 * u + 158728003 / 9843750) * (u - 7 / 10) ^ 2 -
              16096751923 / 590625000 * u + (19637171603 / 984375000 - 4 / 118125) := by ring
        have hsq : 0 ≤ (7616 / 189 * u ^ 7 + 67904 / 945 * u ^ 6 + 62576 / 525 * u ^ 5 +
            4025584 / 23625 * u ^ 4 + 871348 / 4375 * u ^ 3 + 104629868 / 590625 * u ^ 2 +
            12090554 / 118125 * u + 158728003 / 9843750) * (u - 7 / 10) ^ 2 :=
          mul_nonneg (by positivity) (sq_nonneg _)
        linarith [(pow_le_one₀ hu.le (by linarith : u ≤ 1) : u ^ 5 ≤ 1)]
      · have hsos :
            557 / 20 + 13 / 40 * u - 1211 / 30 * u ^ 2 - 721 / 15 * u ^ 3 - 1364 / 75 * u ^ 4 +
              12836 / 675 * u ^ 5 + 20336 / 525 * u ^ 6 + 20128 / 525 * u ^ 7 +
              4864 / 315 * u ^ 8 + 7616 / 189 * u ^ 9 =
            (7616 / 189 * u ^ 7 + 2656 / 35 * u ^ 6 + 67988 / 525 * u ^ 5 +
              99908 / 525 * u ^ 4 + 4377683 / 18900 * u ^ 3 + 2799773 / 12600 * u ^ 2 +
              5206369 / 33600 * u + 1126787 / 16800) * (u - 3 / 4) ^ 2 +
              98709 / 7168 * u - 885001 / 89600 := by ring
        have hsq : 0 ≤ (7616 / 189 * u ^ 7 + 2656 / 35 * u ^ 6 + 67988 / 525 * u ^ 5 +
            99908 / 525 * u ^ 4 + 4377683 / 18900 * u ^ 3 + 2799773 / 12600 * u ^ 2 +
            5206369 / 33600 * u + 1126787 / 16800) * (u - 3 / 4) ^ 2 :=
          mul_nonneg (by positivity) (sq_nonneg _)
        linarith
    have hprod_nn : 0 ≤ (u / 125) * ((28 - 18 * e) + (1 - 81 * e) * u -
        (116 + 604 * e) / 3 * u ^ 2 - (136 + 984 * e) / 3 * u ^ 3 -
        (224 + 5856 * e) / 15 * u ^ 4 + (992 - 16352 * e) / 45 * u ^ 5 +
        (12928 - 87168 * e) / 315 * u ^ 6 + (12544 - 56064 * e) / 315 * u ^ 7 +
        (5120 - 30720 * e) / 315 * u ^ 8 + (12800 / 315 * (1 - e)) * u ^ 9) :=
      mul_nonneg (div_nonneg hu.le (by norm_num)) (by linarith)
    linarith
  · intro x hx
    rw [hq_val] at hx ⊢
    obtain ⟨u, hu_eq⟩ : ∃ u, u = x - 1 := ⟨_, rfl⟩
    have hu : 0 < u := by linarith
    have hx_eq : x = 1 + u := by linarith
    dsimp [β]; refine sensitivity_le_of_quad_le_exp_mul hf hm hstar hα0 ?_
    rw [show (-4 : ℝ) * (1 - x) = 4 * u by linarith]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Real.sum_le_exp_of_nonneg (by positivity) 3) (sensitivityQuad_pos hf hm hstar hα0 1).le)
    rw [hx_eq, sensitivityQuad_def, sensitivityQuad_def, hm0, hm1, hm2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
    norm_num [Nat.factorial]
    have hdiff :
        (1 + 4 * u + (4 * u) ^ 2 / 2) *
          ((1 - e) / 5 * 1 ^ 2 - 2 * ((1 - 6 * e) / 25) * 1 + (2 - 37 * e) / 125) -
          ((1 - e) / 5 * (1 + u) ^ 2 - 2 * ((1 - 6 * e) / 25) * (1 + u) +
            (2 - 37 * e) / 125) =
        (u / 125) * ((28 - 18 * e) + (111 + 9 * e) * u) := by ring
    have hprod_nn : 0 ≤ (u / 125) * ((28 - 18 * e) + (111 + 9 * e) * u) :=
      mul_nonneg (div_nonneg hu.le (by norm_num)) (by nlinarith)
    linarith

private lemma joint_hypotheses_of_witness (f_X : ℝ → ℝ) (α : ℝ) (β : Fin 2 → ℝ) (f_ξ_star : ℝ → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 < α) (hα1 : α < 1) (hβ₁ : β 1 < 0)
    (hopt : IsLocallyDOptimalSubsampling f_X α β f_ξ_star) :
    ∃ (α' : ℝ) (β' : Fin 2 → ℝ) (f_ξ f_ξ_star' : ℝ → ℝ),
      IsCovariateDensity f_X ∧ HasFiniteTiltMoment f_X (β' 1) ∧
      IsSubsamplingDesign f_X α' f_ξ ∧ IsSubsamplingDesign f_X α' f_ξ_star' ∧
      0 < α' ∧ α' < 1 ∧ β' 1 < 0 ∧
      IsLocallyDOptimalSubsampling f_X α' β' f_ξ_star' ∧
      (designInfoMatrix f_ξ β').PosDef ∧
      (∀ x : ℝ, 0 < sensitivity f_ξ (β' 1) x) ∧
      α' ≤ dEfficiency (uniformSubsampling α' f_X) f_ξ_star' β' ∧
      (∀ x : ℝ, traceSensitivity α' f_ξ β' x ≠ sensitivity f_ξ (β' 1) x) := by
  have hξ := isSubsamplingDesign_uniformSubsampling hf hα0.le hα1.le
  exact ⟨α, β, uniformSubsampling α f_X, f_ξ_star, hf, hm, hξ, isSubsamplingDesign_of_opt hopt,
    hα0, hα1, hβ₁, hopt, designInfoMatrix_posDef β hf hm hξ hα0,
    fun x ↦ sensitivity_pos hf hm hξ hα0 x, dEfficiency_uniformSubsampling_ge β hα0 hf hm hopt,
    fun x ↦ traceSensitivity_ne_sensitivity_of_lt_one β hf hm hξ hα0 hα1 x⟩

/-- Non-vacuous joint-hypothesis benchmark on the standard exponential covariate `expDensity 1`. -/
theorem exp_joint_hypotheses_witness :
    ∃ (α : ℝ) (β : Fin 2 → ℝ) (f_ξ f_ξ_star : ℝ → ℝ),
      IsCovariateDensity (expDensity 1) ∧
      HasFiniteTiltMoment (expDensity 1) (β 1) ∧
      IsSubsamplingDesign (expDensity 1) α f_ξ ∧
      IsSubsamplingDesign (expDensity 1) α f_ξ_star ∧
      0 < α ∧ α < 1 ∧ β 1 < 0 ∧
      IsLocallyDOptimalSubsampling (expDensity 1) α β f_ξ_star ∧
      (designInfoMatrix f_ξ β).PosDef ∧
      (∀ x : ℝ, 0 < sensitivity f_ξ (β 1) x) ∧
      α ≤ dEfficiency (uniformSubsampling α (expDensity 1)) f_ξ_star β ∧
      (∀ x : ℝ, traceSensitivity α f_ξ β x ≠ sensitivity f_ξ (β 1) x) :=
  joint_hypotheses_of_witness (expDensity 1) (1 - Real.exp (-1)) ![0, -4]
    (oneSidedDesign (expDensity 1) (1 - Real.exp (-1)))
    (isCovariateDensity_expDensity zero_lt_one)
    (by simpa using hasFiniteTiltMoment_expDensity zero_lt_one (by norm_num : (-4 : ℝ) < 1))
    (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
    (by linarith [Real.exp_pos (-1)]) (by simp)
    exp_oneSidedDesign_isLocallyDOptimal_witness

private lemma unif_oneSidedDesign_isLocallyDOptimal_witness :
    IsLocallyDOptimalSubsampling (unifDensity 0 1) (1 / 2) ![0, -8]
      (oneSidedDesign (unifDensity 0 1) (1 / 2)) := by
  let α : ℝ := 1 / 2; let β : Fin 2 → ℝ := ![0, -8]
  have hα0 : 0 < α := by norm_num
  have hα1 : α < 1 := by norm_num
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
  have hf := isCovariateDensity_unifDensity zero_lt_one
  have hm := hasFiniteTiltMoment_unifDensity 0 1 (-8)
  have hstar := isSubsamplingDesign_oneSidedDesign hf hα
  have hq_val : covariateQuantile (unifDensity 0 1) α = 1 / 2 := by
    rw [covariateQuantile_unifDensity zero_lt_one hα]; dsimp [α]; norm_num
  have hq_uniq :
      ∀ x > covariateQuantile (unifDensity 0 1) α, α < covariateCdf (unifDensity 0 1) x := by
    intro x hx; rw [hq_val] at hx
    rw [covariateCdf_unifDensity zero_lt_one x]
    split_ifs with hx1 hx2
    · linarith
    · dsimp [α]; norm_num
    · dsimp [α]; linarith
  have hae : oneSidedDesign (unifDensity 0 1) α =ᵐ[volume]
      indicatorDesign (unifDensity 0 1) (Set.Iic (covariateQuantile (unifDensity 0 1) α)) :=
    Eventually.of_forall (oneSidedDesign_def (unifDensity 0 1) α ▸ fun _ ↦ rfl)
  have habs : |(-8 : ℝ)| = 8 := by norm_num
  have hm0 : designMoment (oneSidedDesign (unifDensity 0 1) α) (-8) 0 =
      (1 - Real.exp (-4)) / 8 := by
    rw [designMoment_unif_oneInterval zero_lt_one hα (by norm_num) (by decide) hae, hq_val,
      unifAntiderivMoment_zero, unifAntiderivMoment_zero, habs]; norm_num; ring
  have hm1 : designMoment (oneSidedDesign (unifDensity 0 1) α) (-8) 1 =
      (1 - 5 * Real.exp (-4)) / 64 := by
    rw [designMoment_unif_oneInterval zero_lt_one hα (by norm_num) (by decide) hae, hq_val,
      unifAntiderivMoment_one, unifAntiderivMoment_one,
      unifAntiderivMoment_zero, unifAntiderivMoment_zero, habs]; norm_num; ring
  have hm2 : designMoment (oneSidedDesign (unifDensity 0 1) α) (-8) 2 =
      (1 - 13 * Real.exp (-4)) / 256 := by
    rw [designMoment_unif_oneInterval zero_lt_one hα (by norm_num) (by decide) hae, hq_val,
      unifAntiderivMoment_two, unifAntiderivMoment_two, unifAntiderivMoment_one,
      unifAntiderivMoment_one, unifAntiderivMoment_zero, unifAntiderivMoment_zero, habs]
    norm_num; ring
  obtain ⟨e, he_eq⟩ : ∃ e, e = Real.exp (-4) := ⟨_, rfl⟩
  rw [← he_eq] at hm0 hm1 hm2
  have he_pos : 0 < e := he_eq ▸ Real.exp_pos (-4)
  have he_le : e ≤ 1 / 50 := by
    have hexp2 : (109 / 15 : ℝ) ≤ Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat] at h
      norm_num [Nat.factorial] at h; linarith
    have hexp4 : (50 : ℝ) ≤ Real.exp 4 := by
      rw [show Real.exp 4 = Real.exp 2 * Real.exp 2 by rw [← Real.exp_add]; norm_num]; nlinarith
    rw [he_eq, Real.exp_neg, one_div]; exact (inv_le_inv₀ (Real.exp_pos 4) (by norm_num)).mpr hexp4
  refine (isLocallyDOptimalSubsampling_iff_negSlope β hf hm hα0 hα1
    (by dsimp [β]; norm_num) hq_uniq hstar).mpr
    ⟨Set.Iic (covariateQuantile (unifDensity 0 1) α), hae, Or.inr ⟨rfl, ?_, ?_⟩⟩
  · intro x hx
    rw [hq_val] at hx ⊢
    obtain ⟨u, hu_eq⟩ : ∃ u, u = 1 / 2 - x := ⟨_, rfl⟩
    have hu : 0 < u := by linarith
    have hx_eq : x = 1 / 2 - u := by linarith
    have hexp_lb :
        (∑ i ∈ Finset.range 8, (8 * u) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (8 * u) :=
      Real.sum_le_exp_of_nonneg (by positivity) 8
    have hq_nonneg : 0 ≤ sensitivityQuad (oneSidedDesign (unifDensity 0 1) α) (-8) x :=
      (sensitivityQuad_pos hf hm hstar hα0 x).le
    dsimp [β]; refine sensitivity_le_of_quad_le_exp_mul hf hm hstar hα0 ?_
    rw [show (-8 : ℝ) * (x - 1 / 2) = 8 * u by linarith]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hexp_lb hq_nonneg)
    rw [hx_eq, sensitivityQuad_def, sensitivityQuad_def, hm0, hm1, hm2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
    norm_num [Nat.factorial]
    have hdiff :
        (1 + 8 * u + (8 * u) ^ 2 / 2 + (8 * u) ^ 3 / 6 + (8 * u) ^ 4 / 24 +
          (8 * u) ^ 5 / 120 + (8 * u) ^ 6 / 720 + (8 * u) ^ 7 / 5040) *
          ((1 - e) / 8 * (1 / 2 - u) ^ 2 - 2 * ((1 - 5 * e) / 64) * (1 / 2 - u) +
            (1 - 13 * e) / 256) -
          ((1 - e) / 8 * (1 / 2) ^ 2 - 2 * ((1 - 5 * e) / 64) * (1 / 2) +
            (1 - 13 * e) / 256) =
        (u / 256) * (16 * (1 - e) - 128 * e * u - (256 / 3 + 1792 / 3 * e) * u ^ 2 -
          (512 / 3 + 5632 / 3 * e) * u ^ 3 - (65536 / 15 * e) * u ^ 4 +
          (32768 - 360448 * e) / 45 * u ^ 5 + (655360 - 3801088 * e) / 315 * u ^ 6 +
          (524288 - 4718592 * e) / 315 * u ^ 7 + (4194304 / 315 * (1 - e)) * u ^ 8) := by ring
    have hpoly_lb :
        (392 - 64 * u - 2432 * u ^ 2 - 5206 * u ^ 3 - 2185 * u ^ 4 + 8920 * u ^ 5 +
          45979 * u ^ 6 + 34120 * u ^ 7 + 326223 * u ^ 8) / 25 ≤
        16 * (1 - e) - 128 * e * u - (256 / 3 + 1792 / 3 * e) * u ^ 2 -
          (512 / 3 + 5632 / 3 * e) * u ^ 3 - (65536 / 15 * e) * u ^ 4 +
          (32768 - 360448 * e) / 45 * u ^ 5 + (655360 - 3801088 * e) / 315 * u ^ 6 +
          (524288 - 4718592 * e) / 315 * u ^ 7 + (4194304 / 315 * (1 - e)) * u ^ 8 := by
      nlinarith [hu.le, (by positivity : 0 ≤ u ^ 2), (by positivity : 0 ≤ u ^ 3),
        (by positivity : 0 ≤ u ^ 4), (by positivity : 0 ≤ u ^ 5), (by positivity : 0 ≤ u ^ 6),
        (by positivity : 0 ≤ u ^ 7), (by positivity : 0 ≤ u ^ 8)]
    have hint_nn :
        0 ≤ 392 - 64 * u - 2432 * u ^ 2 - 5206 * u ^ 3 - 2185 * u ^ 4 + 8920 * u ^ 5 +
          45979 * u ^ 6 + 34120 * u ^ 7 + 326223 * u ^ 8 := by
      rcases le_or_gt u (2 / 5) with hu_le | hu_gt
      · have hsos :
            392 - 64 * u - 2432 * u ^ 2 - 5206 * u ^ 3 - 2185 * u ^ 4 + 8920 * u ^ 5 +
              45979 * u ^ 6 + 34120 * u ^ 7 + 326223 * u ^ 8 =
            (326223 * u ^ 6 + 251602 * u ^ 5 + 532400 / 3 * u ^ 4 + 297826 / 3 * u ^ 3 +
              1195561 / 27 * u ^ 2 + 1075958 / 81 * u + 121793 / 81) * (u - 1 / 3) ^ 2 -
              391856 / 729 * u + 163975 / 729 := by ring
        have hsq : 0 ≤ (326223 * u ^ 6 + 251602 * u ^ 5 + 532400 / 3 * u ^ 4 +
            297826 / 3 * u ^ 3 + 1195561 / 27 * u ^ 2 + 1075958 / 81 * u + 121793 / 81) *
            (u - 1 / 3) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
        linarith
      · have hsos :
            392 - 64 * u - 2432 * u ^ 2 - 5206 * u ^ 3 - 2185 * u ^ 4 + 8920 * u ^ 5 +
              45979 * u ^ 6 + 34120 * u ^ 7 + 326223 * u ^ 8 =
            (326223 * u ^ 6 + 2556521 / 8 * u ^ 5 + 67368285 / 256 * u ^ 4 +
              182288313 / 1024 * u ^ 3 + 6763903403 / 65536 * u ^ 2 +
              26753625819 / 524288 * u + 376868066873 / 16777216) * (u - 7 / 16) ^ 2 +
              329639717097 / 33554432 * u - 16782908096745 / 4294967296 := by ring
        have hsq : 0 ≤ (326223 * u ^ 6 + 2556521 / 8 * u ^ 5 + 67368285 / 256 * u ^ 4 +
            182288313 / 1024 * u ^ 3 + 6763903403 / 65536 * u ^ 2 +
            26753625819 / 524288 * u + 376868066873 / 16777216) * (u - 7 / 16) ^ 2 :=
          mul_nonneg (by positivity) (sq_nonneg _)
        linarith
    have hprod_nn : 0 ≤ (u / 256) * (16 * (1 - e) - 128 * e * u -
        (256 / 3 + 1792 / 3 * e) * u ^ 2 - (512 / 3 + 5632 / 3 * e) * u ^ 3 -
        (65536 / 15 * e) * u ^ 4 + (32768 - 360448 * e) / 45 * u ^ 5 +
        (655360 - 3801088 * e) / 315 * u ^ 6 + (524288 - 4718592 * e) / 315 * u ^ 7 +
        (4194304 / 315 * (1 - e)) * u ^ 8) :=
      mul_nonneg (div_nonneg hu.le (by norm_num)) (by linarith)
    linarith
  · intro x hx
    rw [hq_val] at hx ⊢
    obtain ⟨u, hu_eq⟩ : ∃ u, u = x - 1 / 2 := ⟨_, rfl⟩
    have hu : 0 < u := by linarith
    have hx_eq : x = 1 / 2 + u := by linarith
    have hexp_lb :
        (∑ i ∈ Finset.range 3, (8 * u) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (8 * u) :=
      Real.sum_le_exp_of_nonneg (by positivity) 3
    have hq2_nonneg : 0 ≤ sensitivityQuad (oneSidedDesign (unifDensity 0 1) α) (-8) (1 / 2) :=
      (sensitivityQuad_pos hf hm hstar hα0 (1 / 2)).le
    dsimp [β]; refine sensitivity_le_of_quad_le_exp_mul hf hm hstar hα0 ?_
    rw [show (-8 : ℝ) * (1 / 2 - x) = 8 * u by linarith]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hexp_lb hq2_nonneg)
    rw [hx_eq, sensitivityQuad_def, sensitivityQuad_def, hm0, hm1, hm2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
    norm_num [Nat.factorial]
    have hdiff :
        (1 + 8 * u + (8 * u) ^ 2 / 2) *
          ((1 - e) / 8 * (1 / 2) ^ 2 - 2 * ((1 - 5 * e) / 64) * (1 / 2) +
            (1 - 13 * e) / 256) -
          ((1 - e) / 8 * (1 / 2 + u) ^ 2 - 2 * ((1 - 5 * e) / 64) * (1 / 2 + u) +
            (1 - 13 * e) / 256) =
        (u / 256) * (16 * (1 - e) + 128 * u) := by ring
    have hprod_nn : 0 ≤ (u / 256) * (16 * (1 - e) + 128 * u) :=
      mul_nonneg (div_nonneg hu.le (by norm_num)) (by linarith)
    linarith

/-- Non-vacuous joint-hypothesis benchmark on the standard uniform covariate `unifDensity 0 1`. -/
theorem unif_joint_hypotheses_witness :
    ∃ (α : ℝ) (β : Fin 2 → ℝ) (f_ξ f_ξ_star : ℝ → ℝ),
      IsCovariateDensity (unifDensity 0 1) ∧
      HasFiniteTiltMoment (unifDensity 0 1) (β 1) ∧
      IsSubsamplingDesign (unifDensity 0 1) α f_ξ ∧
      IsSubsamplingDesign (unifDensity 0 1) α f_ξ_star ∧
      0 < α ∧ α < 1 ∧ β 1 < 0 ∧
      IsLocallyDOptimalSubsampling (unifDensity 0 1) α β f_ξ_star ∧
      (designInfoMatrix f_ξ β).PosDef ∧
      (∀ x : ℝ, 0 < sensitivity f_ξ (β 1) x) ∧
      α ≤ dEfficiency (uniformSubsampling α (unifDensity 0 1)) f_ξ_star β ∧
      (∀ x : ℝ, traceSensitivity α f_ξ β x ≠ sensitivity f_ξ (β 1) x) :=
  joint_hypotheses_of_witness (unifDensity 0 1) (1 / 2) ![0, -8]
    (oneSidedDesign (unifDensity 0 1) (1 / 2))
    (isCovariateDensity_unifDensity zero_lt_one)
    (hasFiniteTiltMoment_unifDensity 0 1 (-8)) (by norm_num) (by norm_num) (by simp)
    unif_oneSidedDesign_isLocallyDOptimal_witness

end Papers.arxiv_2403_18432
