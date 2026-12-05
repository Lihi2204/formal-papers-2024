module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, S. M. Sunoj, Sabana
   Anwar, "On weighted failure rate, its means and associated quantile version",
   arXiv:2404.06909v1, https://arxiv.org/abs/2404.06909v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.HazardAging
public import PaperLib.Statistics.Survival.MonotoneHazard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Weibull.Hazard

/-!
# Weighted Failure Rates, Weighted Means, and Form-Invariance Examples

Core definitions, weighted mean inequalities, probability-measure realization, series/mixture
decomposition, and form-invariance examples for `arXiv:2404.06909v1` (Sections 1–2).

## Main declarations

- **Unweighted and weighted means of failure rates**: `unweightedAFR`, `unweightedGFR`,
  `unweightedHFR`, `weightedAFR`, `weightedGFR`, `weightedHFR`, unit-weight reductions
  (`weightedAFR_one`, `weightedGFR_one`, `weightedHFR_one`,
  `unweightedAFR_hazardRate_eq_arithMeanHazard`), and positivity/nonnegativity lemmas.
- **Weighted AM–GM–HM inequalities and equality characterizations**: `weightedHFR_le_weightedGFR`,
  `weightedGFR_le_weightedAFR`, `weightedHFR_le_weightedAFR`, and equality characterizations
  `eq_weightedAFR_of_weightedAFR_eq_weightedGFR`, `eq_weightedHFR_of_weightedGFR_eq_weightedHFR`,
  `eq_weightedAFR_of_weightedAFR_eq_weightedHFR`.
- **Weighted survival law**: `weightedSurvivalFun`, `weightedDensityFun`, `weightedFailureRate`,
  `weightedSurvivalMeasure`, and Marshall–Olkin postulate characterization
  (`isProbabilityMeasure_weightedSurvivalMeasure`,
  `isProbabilityMeasure_weightedSurvivalMeasure_iff`, `survivalFun_weightedSurvivalMeasure`,
  `hazardRate_weightedSurvivalMeasure`).
- **Marshall–Olkin tilt, MPHR, finite mixtures, and series systems**: `marshallOlkinWeight`,
  `marshallOlkinSurvival`, `hazardRate_marshallOlkin_eq_weightedFailureRate`, `mphrCDF`,
  `mphrSurvival`, `mphrSurvival_one`, `cdf_mixtureMeasure`, `survivalFun_mixtureMeasure`,
  `mixtureWeight`, `sum_mixtureWeight_eq_one`, `hazardRate_mixtureMeasure`,
  `hazardRate_min_indep_weightedSurvivalMeasure`,
  `hazardRate_min_indep_eq_hazardRate_mixtureMeasure`,
  `hazardRate_min_indep_weightedSurvivalMeasure_eq_mixtureMeasure` (on canonical
  `ProbabilityTheory.mixtureMeasure`).
- **Form-invariance examples**: size-biased Weibull (`isDFR_weibullMeasure_of_le_one`,
  `isIFR_weibullMeasure_of_one_le`, `weightedSurvivalFun_sizeBiased_weibull`,
  `weightedSurvivalMeasure_sizeBiased_weibull`,
  `isProbabilityMeasure_weightedSurvivalMeasure_sizeBiased_weibull`,
  `isIFR_weightedSurvivalMeasure_sizeBiased_weibull`, `weibull_sizeBiased_dfr_to_ifr`), additive
  Weibull (`additiveWeibullHazard`, `antitoneOn_additiveWeibullHazard`,
  `strictMonoOn_weightedFailureRate_sizeBiased_additiveWeibull`), and four-parameter Kies Weibull
  (`kiesSurvival`, `kiesHazard`, `kiesWeight`, `strictMonoOn_kiesHazard_of_one_le`,
  `strictAntiOn_kiesHazard_of_lt_one`, `strictMonoOn_kiesHazard_of_lt_one`,
  `strictMonoOn_kies_weightedFailureRate`).

## Source correspondence

- `main.tex` (lines 61–127, 136–175, 218): Definitions 1.1 and
  2.1–2.2, Marshall–Olkin hazard postulates, Marshall–Olkin tilt, $n$-component mixture vs. series
  system, and Weibull/additive-Weibull/Kies form-invariance examples.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2404_06909

/-! ### 1. Unweighted and weighted means of failure rates -/

section WeightedMeans

/-- Unweighted arithmetic mean failure rate (AFR): $\frac{1}{x}\int_0^x h(u)\,\mathrm{d}u$. -/
noncomputable def unweightedAFR (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..x, h u) / x

/-- Definitional expansion of `unweightedAFR`. -/
theorem unweightedAFR_def (h : ℝ → ℝ) (x : ℝ) :
    unweightedAFR h x = (∫ u in (0 : ℝ)..x, h u) / x := by rfl

/-- Unweighted geometric mean failure rate (GFR): $\exp(\frac{1}{x}\int_0^x \ln h(u)\,\mathrm{d}u)$.
-/
noncomputable def unweightedGFR (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp ((∫ u in (0 : ℝ)..x, Real.log (h u)) / x)

/-- Definitional expansion of `unweightedGFR`. -/
theorem unweightedGFR_def (h : ℝ → ℝ) (x : ℝ) :
    unweightedGFR h x = Real.exp ((∫ u in (0 : ℝ)..x, Real.log (h u)) / x) := by rfl

/-- Unweighted harmonic mean failure rate (HFR): $x / \int_0^x h(u)^{-1}\,\mathrm{d}u$. -/
noncomputable def unweightedHFR (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  x / (∫ u in (0 : ℝ)..x, (h u)⁻¹)

/-- Definitional expansion of `unweightedHFR`. -/
theorem unweightedHFR_def (h : ℝ → ℝ) (x : ℝ) :
    unweightedHFR h x = x / (∫ u in (0 : ℝ)..x, (h u)⁻¹) := by rfl

/-- Weighted arithmetic mean failure rate (w-AFR):
$(\int_0^x w(u) h(u)\,\mathrm{d}u) / (\int_0^x w(u)\,\mathrm{d}u)$. -/
noncomputable def weightedAFR (w h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..x, w u * h u) / (∫ u in (0 : ℝ)..x, w u)

/-- Definitional expansion of `weightedAFR`. -/
theorem weightedAFR_def (w h : ℝ → ℝ) (x : ℝ) :
    weightedAFR w h x = (∫ u in (0 : ℝ)..x, w u * h u) / (∫ u in (0 : ℝ)..x, w u) := by rfl

/-- Weighted geometric mean failure rate (w-GFR):
$\exp((\int_0^x w(u) \ln h(u)\,\mathrm{d}u) / (\int_0^x w(u)\,\mathrm{d}u))$. -/
noncomputable def weightedGFR (w h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp ((∫ u in (0 : ℝ)..x, w u * Real.log (h u)) / (∫ u in (0 : ℝ)..x, w u))

/-- Definitional expansion of `weightedGFR`. -/
theorem weightedGFR_def (w h : ℝ → ℝ) (x : ℝ) :
    weightedGFR w h x =
      Real.exp ((∫ u in (0 : ℝ)..x, w u * Real.log (h u)) / (∫ u in (0 : ℝ)..x, w u)) := by
  rfl

/-- Weighted harmonic mean failure rate (w-HFR):
$(\int_0^x w(u)\,\mathrm{d}u) / (\int_0^x \frac{w(u)}{h(u)}\,\mathrm{d}u)$. -/
noncomputable def weightedHFR (w h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..x, w u) / (∫ u in (0 : ℝ)..x, w u / h u)

/-- Definitional expansion of `weightedHFR`. -/
theorem weightedHFR_def (w h : ℝ → ℝ) (x : ℝ) :
    weightedHFR w h x = (∫ u in (0 : ℝ)..x, w u) / (∫ u in (0 : ℝ)..x, w u / h u) := by rfl

/-- Reduction of `weightedAFR` to `unweightedAFR` for unit weight `w = 1`. -/
theorem weightedAFR_one (h : ℝ → ℝ) (x : ℝ) :
    weightedAFR (fun _ ↦ 1) h x = unweightedAFR h x := by
  simp [weightedAFR_def, unweightedAFR_def]

/-- Reduction of `weightedGFR` to `unweightedGFR` for unit weight `w = 1`. -/
theorem weightedGFR_one (h : ℝ → ℝ) (x : ℝ) :
    weightedGFR (fun _ ↦ 1) h x = unweightedGFR h x := by
  simp [weightedGFR_def, unweightedGFR_def]

/-- Reduction of `weightedHFR` to `unweightedHFR` for unit weight `w = 1`. -/
theorem weightedHFR_one (h : ℝ → ℝ) (x : ℝ) :
    weightedHFR (fun _ ↦ 1) h x = unweightedHFR h x := by
  simp [weightedHFR_def, unweightedHFR_def, one_div]

/-- For any measure `μ` and `x ≠ 0`, `unweightedAFR (hazardRate μ) x = arithMeanHazard μ x`. -/
theorem unweightedAFR_hazardRate_eq_arithMeanHazard (μ : Measure ℝ) {x : ℝ} (hx : x ≠ 0) :
    unweightedAFR (hazardRate μ) x = arithMeanHazard μ x := by
  rw [unweightedAFR_def, arithMeanHazard_of_ne_zero μ hx]

/-- Unweighted GFR is strictly positive everywhere. -/
theorem unweightedGFR_pos (h : ℝ → ℝ) (x : ℝ) : 0 < unweightedGFR h x :=
  Real.exp_pos _

/-- Weighted GFR is strictly positive everywhere. -/
theorem weightedGFR_pos (w h : ℝ → ℝ) (x : ℝ) : 0 < weightedGFR w h x :=
  Real.exp_pos _

/-- Nonnegativity of `weightedAFR` for nonnegative `w` and `h` on `Ioc 0 x`. -/
theorem weightedAFR_nonneg {w h : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 ≤ h u) :
    0 ≤ weightedAFR w h x := by
  rw [weightedAFR_def, intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioc fun u hu ↦ mul_nonneg (hw u hu) (hh u hu))
    (setIntegral_nonneg measurableSet_Ioc hw)

/-- Nonnegativity of `unweightedAFR` for nonnegative `h` on `Ioc 0 x`. -/
theorem unweightedAFR_nonneg {h : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hh : ∀ u ∈ Set.Ioc 0 x, 0 ≤ h u) : 0 ≤ unweightedAFR h x := by
  rw [← weightedAFR_one]
  exact weightedAFR_nonneg hx (fun _ _ ↦ zero_le_one) hh

/-- Nonnegativity of `weightedHFR` for nonnegative `w` and `h` on `Ioc 0 x`. -/
theorem weightedHFR_nonneg {w h : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 ≤ h u) :
    0 ≤ weightedHFR w h x := by
  rw [weightedHFR_def, intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  exact div_nonneg (setIntegral_nonneg measurableSet_Ioc hw)
    (setIntegral_nonneg measurableSet_Ioc fun u hu ↦ div_nonneg (hw u hu) (hh u hu))

/-- Nonnegativity of `unweightedHFR` for nonnegative `h` on `Ioc 0 x`. -/
theorem unweightedHFR_nonneg {h : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hh : ∀ u ∈ Set.Ioc 0 x, 0 ≤ h u) : 0 ≤ unweightedHFR h x := by
  rw [← weightedHFR_one]
  exact weightedHFR_nonneg hx (fun _ _ ↦ zero_le_one) hh

private theorem intervalIntegral_pos_of_pos_mul {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_pos : 0 < ∫ u in (0 : ℝ)..x, f u)
    (hg_pos : ∀ u ∈ Set.Ioc 0 x, 0 < g u)
    (hfg_nn : ∀ u ∈ Set.Ioc 0 x, 0 ≤ f u * g u)
    (hfg_int : IntervalIntegrable (fun u ↦ f u * g u) volume 0 x) :
    0 < ∫ u in (0 : ℝ)..x, f u * g u := by
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..x, f u * g u := by
    rw [intervalIntegral.integral_of_le hx.le]; exact setIntegral_nonneg measurableSet_Ioc hfg_nn
  refine lt_of_le_of_ne hint_nn fun hzero ↦ ?_
  have hae : (fun u ↦ f u * g u) =ᵐ[volume.restrict (Set.Ioc 0 x)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hfg_nn)) hfg_int.1).mp
      (by rwa [← intervalIntegral.integral_of_le hx.le, eq_comm])
  have hae_f : f =ᵐ[volume.restrict (Set.Ioc 0 x)] 0 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with u hu hmem
    exact (mul_eq_zero.mp hu).resolve_right (hg_pos u hmem).ne'
  have hf0 : ∫ u in (0 : ℝ)..x, f u = 0 := by
    rw [intervalIntegral.integral_of_le hx.le, integral_congr_ae hae_f]; simp
  exact hf_pos.ne' hf0

/-- Strict positivity of `∫ u in 0..x, w u / h u` when `0 < ∫ u in 0..x, w u` and `h > 0`. -/
theorem intervalIntegral_div_pos {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u)
    (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    0 < ∫ u in (0 : ℝ)..x, w u / h u := by
  simpa only [div_eq_mul_inv] using intervalIntegral_pos_of_pos_mul hx hw_pos
    (fun u hu ↦ inv_pos.mpr (hh u hu))
    (fun u hu ↦ mul_nonneg (hw u hu) (inv_nonneg.mpr (hh u hu).le))
    (by simpa only [div_eq_mul_inv] using hdiv_int)

/-- Strict positivity of `weightedAFR` when `0 < ∫ u in 0..x, w u` and `h > 0` on `Ioc 0 x`. -/
theorem weightedAFR_pos {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u)
    (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x) : 0 < weightedAFR w h x :=
  weightedAFR_def w h x ▸ div_pos (intervalIntegral_pos_of_pos_mul hx hw_pos hh
    (fun u hu ↦ mul_nonneg (hw u hu) (hh u hu).le) hmul_int) hw_pos

/-- Strict positivity of `weightedHFR` when `0 < ∫ u in 0..x, w u` and `h > 0` on `Ioc 0 x`. -/
theorem weightedHFR_pos {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) : 0 < weightedHFR w h x :=
  weightedHFR_def w h x ▸ div_pos hw_pos (intervalIntegral_div_pos hx hw hw_pos hh hdiv_int)

end WeightedMeans

/-! ### 2. Weighted AM–GM–HM inequalities and equality characterizations -/

section WeightedAMGMHM

private theorem integral_am_gm_diff {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u)
    (hw_int : IntervalIntegrable w volume 0 x)
    (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    ∫ u in (0 : ℝ)..x, w u * (h u / weightedGFR w h x - 1 - Real.log (h u / weightedGFR w h x)) =
      (∫ u in (0 : ℝ)..x, w u) * (weightedAFR w h x / weightedGFR w h x - 1) := by
  set W : ℝ := ∫ u in (0 : ℝ)..x, w u; set G : ℝ := weightedGFR w h x
  have hG_pos : 0 < G := weightedGFR_pos w h x
  have h1 := hmul_int.const_mul G⁻¹; have h2 := hw_int.const_mul (Real.log G - 1)
  have hdiff_int_eq : ∫ u in (0 : ℝ)..x, w u * (h u / G - 1 - Real.log (h u / G)) =
      ∫ u in (0 : ℝ)..x, (G⁻¹ * (w u * h u) - w u * Real.log (h u) + (Real.log G - 1) * w u) := by
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [Real.log_div (hh u hu).ne' hG_pos.ne']; ring
  rw [hdiff_int_eq, intervalIntegral.integral_add (h1.sub hlog_int) h2,
    intervalIntegral.integral_sub h1 hlog_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    show ∫ u in (0 : ℝ)..x, w u * h u = W * weightedAFR w h x by
      simp [weightedAFR_def, W, mul_div_cancel₀ _ hw_pos.ne'],
    show ∫ u in (0 : ℝ)..x, w u * Real.log (h u) = W * Real.log G by
      simp [G, weightedGFR_def, W, mul_div_cancel₀ _ hw_pos.ne']]
  field_simp [hG_pos.ne']; ring

private theorem integral_gm_hm_diff {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u)
    (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int : IntervalIntegrable w volume 0 x)
    (hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    ∫ u in (0 : ℝ)..x, w u * (weightedGFR w h x / h u - 1 - Real.log (weightedGFR w h x / h u)) =
      (∫ u in (0 : ℝ)..x, w u) * (weightedGFR w h x / weightedHFR w h x - 1) := by
  set W : ℝ := ∫ u in (0 : ℝ)..x, w u; set G : ℝ := weightedGFR w h x; set H := weightedHFR w h x
  have hG_pos : 0 < G := weightedGFR_pos w h x
  have hH_pos : 0 < H := div_pos hw_pos (intervalIntegral_div_pos hx hw hw_pos hh hdiv_int)
  have h1 := hdiv_int.const_mul G; have h2 := hw_int.const_mul (Real.log G + 1)
  have hdiff_int_eq : ∫ u in (0 : ℝ)..x, w u * (G / h u - 1 - Real.log (G / h u)) =
      ∫ u in (0 : ℝ)..x, (G * (w u / h u) + w u * Real.log (h u) - (Real.log G + 1) * w u) := by
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [Real.log_div hG_pos.ne' (hh u hu).ne']; ring
  rw [hdiff_int_eq, intervalIntegral.integral_sub (h1.add hlog_int) h2,
    intervalIntegral.integral_add h1 hlog_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    show ∫ u in (0 : ℝ)..x, w u / h u = W / H by
      simp only [H, weightedHFR_def, W]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hw_pos.ne'],
    show ∫ u in (0 : ℝ)..x, w u * Real.log (h u) = W * Real.log G by
      simp [G, weightedGFR_def, W, mul_div_cancel₀ _ hw_pos.ne']]
  field_simp [hH_pos.ne']; ring

/-- Weighted geometric mean failure rate is at most weighted arithmetic mean failure rate:
$G^w(x) \le A^w(x)$. -/
theorem weightedGFR_le_weightedAFR {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u)
    (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int : IntervalIntegrable w volume 0 x)
    (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    weightedGFR w h x ≤ weightedAFR w h x := by
  have hG_pos : 0 < weightedGFR w h x := weightedGFR_pos w h x
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..x,
      w u * (h u / weightedGFR w h x - 1 - Real.log (h u / weightedGFR w h x)) := by
    rw [intervalIntegral.integral_of_le hx.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ mul_nonneg (hw u hu)
      (by linarith [Real.log_le_sub_one_of_pos (div_pos (hh u hu) hG_pos)])
  rw [integral_am_gm_diff hx hw_pos hh hw_int hmul_int hlog_int] at hint_nn
  exact (one_le_div hG_pos).mp (by linarith [nonneg_of_mul_nonneg_right hint_nn hw_pos])

/-- Weighted harmonic mean failure rate is at most weighted geometric mean failure rate:
$H^w(x) \le G^w(x)$. -/
theorem weightedHFR_le_weightedGFR {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u)
    (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int : IntervalIntegrable w volume 0 x)
    (hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    weightedHFR w h x ≤ weightedGFR w h x := by
  have hG_pos : 0 < weightedGFR w h x := weightedGFR_pos w h x
  have hH_pos : 0 < weightedHFR w h x := weightedHFR_pos hx hw hw_pos hh hdiv_int
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..x,
      w u * (weightedGFR w h x / h u - 1 - Real.log (weightedGFR w h x / h u)) := by
    rw [intervalIntegral.integral_of_le hx.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ mul_nonneg (hw u hu)
      (by linarith [Real.log_le_sub_one_of_pos (div_pos hG_pos (hh u hu))])
  rw [integral_gm_hm_diff hx hw hw_pos hh hw_int hlog_int hdiv_int] at hint_nn
  exact (one_le_div hH_pos).mp (by linarith [nonneg_of_mul_nonneg_right hint_nn hw_pos])

/-- Weighted harmonic mean failure rate is at most weighted arithmetic mean failure rate:
$H^w(x) \le A^w(x)$. -/
theorem weightedHFR_le_weightedAFR {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u)
    (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int : IntervalIntegrable w volume 0 x)
    (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    weightedHFR w h x ≤ weightedAFR w h x := by
  set W := ∫ u in (0 : ℝ)..x, w u; set A := weightedAFR w h x; set H := weightedHFR w h x
  have hA_pos : 0 < A := weightedAFR_pos hx hw hw_pos hh hmul_int
  have hH_pos : 0 < H := weightedHFR_pos hx hw hw_pos hh hdiv_int
  have h1 := hmul_int.const_mul A⁻¹; have h2 := hdiv_int.const_mul A; have h3 := hw_int.const_mul 2
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..x, (A⁻¹ * (w u * h u) + A * (w u / h u) - 2 * w u) := by
    rw [intervalIntegral.integral_of_le hx.le]
    refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
    rw [show A⁻¹ * (w u * h u) + A * (w u / h u) - 2 * w u =
        w u * (h u - A) ^ 2 / (A * h u) by field_simp [hA_pos.ne', (hh u hu).ne']; ring]
    exact div_nonneg (mul_nonneg (hw u hu) (sq_nonneg _)) (mul_pos hA_pos (hh u hu)).le
  rw [intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    show ∫ u in (0 : ℝ)..x, w u * h u = W * A by
      simp [A, weightedAFR_def, W, mul_div_cancel₀ _ hw_pos.ne'],
    show ∫ u in (0 : ℝ)..x, w u / h u = W / H by
      simp only [H, weightedHFR_def, W]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hw_pos.ne'],
    show A⁻¹ * (W * A) + A * (W / H) - 2 * W = W * (A / H - 1) by
      field_simp [hA_pos.ne', hH_pos.ne']; ring] at hint_nn
  exact (one_le_div hH_pos).mp (by linarith [nonneg_of_mul_nonneg_right hint_nn hw_pos])

private theorem eq_zero_on_Icc_of_integral_eq_zero {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hcont : ContinuousOn f (Set.Icc 0 x)) (hnn : ∀ u ∈ Set.Icc 0 x, 0 ≤ f u)
    (hzero : ∫ u in (0 : ℝ)..x, f u = 0) : ∀ u ∈ Set.Icc 0 x, f u = 0 := fun u hu ↦ by
  by_contra hne
  exact (intervalIntegral.integral_pos hx hcont (fun t ht ↦ hnn t (Set.Ioc_subset_Icc_self ht))
    ⟨u, hu, lt_of_le_of_ne (hnn u hu) (Ne.symm hne)⟩).ne' hzero

private theorem nonneg_on_Icc_of_pos_Ioo {w : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_cont : ContinuousOn w (Set.Icc 0 x)) (hw_pos : ∀ u ∈ Set.Ioo 0 x, 0 < w u) :
    ∀ u ∈ Set.Icc 0 x, 0 ≤ w u := fun u hu ↦ by
  have : (𝓝[Set.Ioo 0 x] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hx.ne]; exact hu)
  exact ge_of_tendsto ((hw_cont u hu).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
    (eventually_mem_nhdsWithin.mono fun _ hy ↦ (hw_pos _ hy).le)

/-- Equality characterization for `weightedAFR w h x = weightedGFR w h x`: on `(0, x]`, `h` is
constant and equal to `weightedAFR w h x`. -/
theorem eq_weightedAFR_of_weightedAFR_eq_weightedGFR {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_cont : ContinuousOn w (Set.Icc 0 x)) (hh_cont : ContinuousOn h (Set.Icc 0 x))
    (hw_pos : ∀ u ∈ Set.Ioo 0 x, 0 < w u) (hh_pos : ∀ u ∈ Set.Icc 0 x, 0 < h u)
    (heq : weightedAFR w h x = weightedGFR w h x) :
    ∀ u ∈ Set.Ioc 0 x, h u = weightedAFR w h x := by
  set G : ℝ := weightedGFR w h x
  have hG_pos : 0 < G := weightedGFR_pos w h x
  have hw_nn := nonneg_on_Icc_of_pos_Ioo hx hw_cont hw_pos
  have hw_int : IntervalIntegrable w volume 0 x := hw_cont.intervalIntegrable_of_Icc hx.le
  have hw_int_pos : 0 < ∫ u in (0 : ℝ)..x, w u :=
    intervalIntegral.integral_pos hx hw_cont (fun u hu ↦ hw_nn u (Set.Ioc_subset_Icc_self hu))
      ⟨x / 2, ⟨by linarith, by linarith⟩, hw_pos (x / 2) ⟨by linarith, by linarith⟩⟩
  have hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x :=
    (hw_cont.mul hh_cont).intervalIntegrable_of_Icc hx.le
  have hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x :=
    (hw_cont.mul (hh_cont.log fun u hu ↦ (hh_pos u hu).ne')).intervalIntegrable_of_Icc hx.le
  set diff : ℝ → ℝ := fun u ↦ w u * (h u / G - 1 - Real.log (h u / G))
  have hdiff_cont : ContinuousOn diff (Set.Icc 0 x) := by
    refine hw_cont.mul (((hh_cont.div_const G).sub continuousOn_const).sub ?_)
    exact (hh_cont.div_const G).log fun u hu ↦ (div_pos (hh_pos u hu) hG_pos).ne'
  have hdiff_nn : ∀ u ∈ Set.Icc 0 x, 0 ≤ diff u := fun u hu ↦
    mul_nonneg (hw_nn u hu)
      (by linarith [Real.log_le_sub_one_of_pos (div_pos (hh_pos u hu) hG_pos)])
  have hzero : ∫ u in (0 : ℝ)..x, diff u = 0 := by
    rw [integral_am_gm_diff hx hw_int_pos (fun u hu ↦ hh_pos u (Set.Ioc_subset_Icc_self hu))
      hw_int hmul_int hlog_int, heq, div_self hG_pos.ne', sub_self, mul_zero]
  have hdiff_zero := eq_zero_on_Icc_of_integral_eq_zero hx hdiff_cont hdiff_nn hzero
  have hIoo : Set.EqOn h (fun _ ↦ G) (Set.Ioo 0 x) := fun u hu ↦ by
    have h0 : h u / G - 1 - Real.log (h u / G) = 0 :=
      (mul_eq_zero.mp (hdiff_zero u (Set.Ioo_subset_Icc_self hu))).resolve_left (hw_pos u hu).ne'
    have hy : 0 < h u / G := div_pos (hh_pos u (Set.Ioo_subset_Icc_self hu)) hG_pos
    have hy1 : h u / G = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos hy hne]
    exact (div_eq_one_iff_eq hG_pos.ne').mp hy1
  have hIcc : Set.EqOn h (fun _ ↦ G) (Set.Icc 0 x) :=
    Set.EqOn.of_subset_closure hIoo hh_cont continuousOn_const Set.Ioo_subset_Icc_self
      (by rw [closure_Ioo hx.ne])
  intro u hu
  rw [heq]
  exact hIcc (Set.Ioc_subset_Icc_self hu)

/-- Equality characterization for `weightedGFR w h x = weightedHFR w h x`: on `(0, x]`, `h` is
constant and equal to `weightedHFR w h x`. -/
theorem eq_weightedHFR_of_weightedGFR_eq_weightedHFR {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_cont : ContinuousOn w (Set.Icc 0 x)) (hh_cont : ContinuousOn h (Set.Icc 0 x))
    (hw_pos : ∀ u ∈ Set.Ioo 0 x, 0 < w u) (hh_pos : ∀ u ∈ Set.Icc 0 x, 0 < h u)
    (heq : weightedGFR w h x = weightedHFR w h x) :
    ∀ u ∈ Set.Ioc 0 x, h u = weightedHFR w h x := by
  set G : ℝ := weightedGFR w h x
  have hG_pos : 0 < G := weightedGFR_pos w h x
  have hw_nn := nonneg_on_Icc_of_pos_Ioo hx hw_cont hw_pos
  have hw_int : IntervalIntegrable w volume 0 x := hw_cont.intervalIntegrable_of_Icc hx.le
  have hw_int_pos : 0 < ∫ u in (0 : ℝ)..x, w u :=
    intervalIntegral.integral_pos hx hw_cont (fun u hu ↦ hw_nn u (Set.Ioc_subset_Icc_self hu))
      ⟨x / 2, ⟨by linarith, by linarith⟩, hw_pos (x / 2) ⟨by linarith, by linarith⟩⟩
  have hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x :=
    (hw_cont.div hh_cont fun u hu ↦ (hh_pos u hu).ne').intervalIntegrable_of_Icc hx.le
  have hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x :=
    (hw_cont.mul (hh_cont.log fun u hu ↦ (hh_pos u hu).ne')).intervalIntegrable_of_Icc hx.le
  set diff : ℝ → ℝ := fun u ↦ w u * (G / h u - 1 - Real.log (G / h u))
  have hdiff_cont : ContinuousOn diff (Set.Icc 0 x) := by
    refine hw_cont.mul (((continuousOn_const.div hh_cont fun u hu ↦ (hh_pos u hu).ne').sub
      continuousOn_const).sub ?_)
    exact (continuousOn_const.div hh_cont fun u hu ↦ (hh_pos u hu).ne').log
      fun u hu ↦ (div_pos hG_pos (hh_pos u hu)).ne'
  have hdiff_nn : ∀ u ∈ Set.Icc 0 x, 0 ≤ diff u := fun u hu ↦
    mul_nonneg (hw_nn u hu)
      (by linarith [Real.log_le_sub_one_of_pos (div_pos hG_pos (hh_pos u hu))])
  have hzero : ∫ u in (0 : ℝ)..x, diff u = 0 := by
    rw [integral_gm_hm_diff hx (fun u hu ↦ hw_nn u (Set.Ioc_subset_Icc_self hu)) hw_int_pos
      (fun u hu ↦ hh_pos u (Set.Ioc_subset_Icc_self hu)) hw_int hlog_int hdiv_int,
      ← heq, div_self hG_pos.ne', sub_self, mul_zero]
  have hdiff_zero := eq_zero_on_Icc_of_integral_eq_zero hx hdiff_cont hdiff_nn hzero
  have hIoo : Set.EqOn h (fun _ ↦ G) (Set.Ioo 0 x) := fun u hu ↦ by
    have h0 : G / h u - 1 - Real.log (G / h u) = 0 :=
      (mul_eq_zero.mp (hdiff_zero u (Set.Ioo_subset_Icc_self hu))).resolve_left (hw_pos u hu).ne'
    have hy : 0 < G / h u := div_pos hG_pos (hh_pos u (Set.Ioo_subset_Icc_self hu))
    have hy1 : G / h u = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos hy hne]
    exact ((div_eq_one_iff_eq (hh_pos u (Set.Ioo_subset_Icc_self hu)).ne').mp hy1).symm
  have hIcc : Set.EqOn h (fun _ ↦ G) (Set.Icc 0 x) :=
    Set.EqOn.of_subset_closure hIoo hh_cont continuousOn_const Set.Ioo_subset_Icc_self
      (by rw [closure_Ioo hx.ne])
  intro u hu
  rw [← heq]
  exact hIcc (Set.Ioc_subset_Icc_self hu)

/-- Equality characterization for `weightedAFR w h x = weightedHFR w h x`: on `(0, x]`, `h` is
constant and equal to `weightedAFR w h x`. -/
theorem eq_weightedAFR_of_weightedAFR_eq_weightedHFR {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_cont : ContinuousOn w (Set.Icc 0 x)) (hh_cont : ContinuousOn h (Set.Icc 0 x))
    (hw_pos : ∀ u ∈ Set.Ioo 0 x, 0 < w u) (hh_pos : ∀ u ∈ Set.Icc 0 x, 0 < h u)
    (heq : weightedAFR w h x = weightedHFR w h x) :
    ∀ u ∈ Set.Ioc 0 x, h u = weightedAFR w h x := by
  have hw_nn : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u :=
    fun u hu ↦ nonneg_on_Icc_of_pos_Ioo hx hw_cont hw_pos u (Set.Ioc_subset_Icc_self hu)
  have hw_int : IntervalIntegrable w volume 0 x := hw_cont.intervalIntegrable_of_Icc hx.le
  have hw_int_pos : 0 < ∫ u in (0 : ℝ)..x, w u :=
    intervalIntegral.integral_pos hx hw_cont hw_nn
      ⟨x / 2, ⟨by linarith, by linarith⟩, hw_pos (x / 2) ⟨by linarith, by linarith⟩⟩
  have hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x :=
    (hw_cont.mul hh_cont).intervalIntegrable_of_Icc hx.le
  have hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x :=
    (hw_cont.mul (hh_cont.log fun u hu ↦ (hh_pos u hu).ne')).intervalIntegrable_of_Icc hx.le
  have hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x :=
    (hw_cont.div hh_cont fun u hu ↦ (hh_pos u hu).ne').intervalIntegrable_of_Icc hx.le
  have hHG := weightedHFR_le_weightedGFR hx hw_nn hw_int_pos
    (fun u hu ↦ hh_pos u (Set.Ioc_subset_Icc_self hu)) hw_int hlog_int hdiv_int
  have hGA := weightedGFR_le_weightedAFR hx hw_nn hw_int_pos
    (fun u hu ↦ hh_pos u (Set.Ioc_subset_Icc_self hu)) hw_int hmul_int hlog_int
  have hAG : weightedAFR w h x = weightedGFR w h x := le_antisymm (by linarith) hGA
  exact eq_weightedAFR_of_weightedAFR_eq_weightedGFR hx hw_cont hh_cont hw_pos hh_pos hAG

end WeightedAMGMHM

/-! ### 3. Weighted survival function, density, failure rate, and probability measure -/

section WeightedSurvivalMeasure

/-- Weighted survival function $\overline{F}^w(x) = \exp(-\int_0^x w(u) h(u)\,\mathrm{d}u)$. -/
noncomputable def weightedSurvivalFun (w h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-∫ u in (0 : ℝ)..x, w u * h u)

/-- Definitional expansion of `weightedSurvivalFun`. -/
theorem weightedSurvivalFun_def (w h : ℝ → ℝ) (x : ℝ) :
    weightedSurvivalFun w h x = Real.exp (-∫ u in (0 : ℝ)..x, w u * h u) := by rfl

/-- Weighted probability density function $f^w(x) = w(x) h(x) \overline{F}^w(x)$. -/
noncomputable def weightedDensityFun (w h : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x * h x * weightedSurvivalFun w h x

/-- Definitional expansion of `weightedDensityFun`. -/
theorem weightedDensityFun_def (w h : ℝ → ℝ) (x : ℝ) :
    weightedDensityFun w h x = w x * h x * weightedSurvivalFun w h x := by rfl

/-- Weighted failure rate function $h^w(x) = w(x) h(x)$. -/
noncomputable def weightedFailureRate (w h : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x * h x

/-- Definitional expansion of `weightedFailureRate`. -/
theorem weightedFailureRate_def (w h : ℝ → ℝ) (x : ℝ) :
    weightedFailureRate w h x = w x * h x := by rfl

/-- Probability measure on `ℝ` induced by the weighted density `weightedDensityFun w h` on
`(0, ∞)`. -/
noncomputable def weightedSurvivalMeasure (w h : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then weightedDensityFun w h x else 0))

/-- Definitional expansion of `weightedSurvivalMeasure`. -/
theorem weightedSurvivalMeasure_def (w h : ℝ → ℝ) :
    weightedSurvivalMeasure w h =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then weightedDensityFun w h x else 0)) :=
  by rfl

private theorem continuousOn_integral_weightedFailureRate {w h : ℝ → ℝ}
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0)) :
    ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, w u * h u) (Set.Ici 0) := by
  intro x hx
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith [Set.mem_Ici.mp hx]
  have hint : IntervalIntegrable (fun u ↦ w u * h u) volume 0 (x + 1) :=
    (hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hx1
  have hcont_Icc : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, w u * h u) (Set.Icc 0 (x + 1)) :=
    Set.uIcc_of_le hx1 ▸ intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hmem : Set.Icc 0 (x + 1) ∈ 𝓝[Set.Ici 0] x := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio (x + 1), isOpen_Iio, by simp, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    exact ⟨hy2, (Set.mem_Iio.mp hy1).le⟩
  exact (hcont_Icc x ⟨Set.mem_Ici.mp hx, by linarith⟩).mono_of_mem_nhdsWithin hmem

private theorem continuousOn_weightedSurvivalFun {w h : ℝ → ℝ}
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0)) :
    ContinuousOn (weightedSurvivalFun w h) (Set.Ici 0) :=
  Real.continuous_exp.comp_continuousOn (continuousOn_integral_weightedFailureRate hcont).neg

private theorem hasDerivAt_integral_weightedFailureRate {w h : ℝ → ℝ}
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, w u * h u) (w t * h t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
    ((hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    ((hcont t ht.le).continuousAt (Ici_mem_nhds ht))

private theorem integral_weightedDensityFun_eq {w h : ℝ → ℝ}
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, weightedDensityFun w h t = 1 - weightedSurvivalFun w h x := by
  have hS_cont : ContinuousOn (fun t ↦ -weightedSurvivalFun w h t) (Set.Icc 0 x) :=
    (continuousOn_weightedSurvivalFun hcont).neg.mono Set.Icc_subset_Ici_self
  have hf_cont : ContinuousOn (weightedDensityFun w h) (Set.Icc 0 x) :=
    (hcont.mono Set.Icc_subset_Ici_self).mul
      ((continuousOn_weightedSurvivalFun hcont).mono Set.Icc_subset_Ici_self)
  have hderiv : ∀ t ∈ Set.Ioo 0 x,
      HasDerivAt (fun s ↦ -weightedSurvivalFun w h s) (weightedDensityFun w h t) t := by
    intro t ht
    have hd := (hasDerivAt_integral_weightedFailureRate hcont ht.1).neg.exp.neg
    refine hd.congr_deriv ?_
    simp [weightedDensityFun_def, weightedSurvivalFun_def]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hS_cont hderiv
    (hf_cont.intervalIntegrable_of_Icc hx)
  have hS0 : weightedSurvivalFun w h 0 = 1 := by simp [weightedSurvivalFun_def]
  rw [hftc, hS0]
  ring

private theorem measurable_weightedDensityPiece {w h : ℝ → ℝ}
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0)) :
    Measurable (fun x ↦ if 0 < x then weightedDensityFun w h x else 0) := by
  have hf_cont : ContinuousOn (weightedDensityFun w h) (Set.Ioi 0) :=
    (hcont.mul (continuousOn_weightedSurvivalFun hcont)).mono Set.Ioi_subset_Ici_self
  have hf_meas : Measurable ((Set.Ioi (0 : ℝ)).piecewise (weightedDensityFun w h) 0) :=
    hf_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  convert hf_meas using 1
  ext x
  simp [Set.piecewise]

/-- Marshall–Olkin postulates theorem: under nonnegativity and continuity of `w * h` on `[0, ∞)`
and divergence of the cumulative hazard $\int_0^x w(u) h(u)\,\mathrm{d}u \to +\infty$,
`weightedSurvivalMeasure w h` is a genuine probability measure on `ℝ`. -/
theorem isProbabilityMeasure_weightedSurvivalMeasure {w h : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Ici 0, 0 ≤ w u) (hh : ∀ u ∈ Set.Ici 0, 0 ≤ h u)
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0))
    (htop : Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, w u * h u) atTop atTop) :
    IsProbabilityMeasure (weightedSurvivalMeasure w h) := by
  constructor
  have hIic : weightedSurvivalMeasure w h (Set.Iic 0) = 0 := by
    rw [weightedSurvivalMeasure_def, withDensity_apply _ measurableSet_Iic]
    refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
    simp [not_lt.mpr (Set.mem_Iic.mp hx)]
  have huniv_eq :
      weightedSurvivalMeasure w h Set.univ = weightedSurvivalMeasure w h (Set.Ioi 0) := by
    rw [← Set.Iic_union_Ioi (a := (0 : ℝ)), measure_union (Set.Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi, hIic, zero_add]
  have hIoi_union : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hmono : Monotone (fun n : ℕ ↦ Set.Ioc (0 : ℝ) (n : ℝ)) := fun m n hmn ↦
    Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)
  have hlim_meas : Tendsto (fun n : ℕ ↦ weightedSurvivalMeasure w h (Set.Ioc (0 : ℝ) (n : ℝ)))
      atTop (𝓝 (weightedSurvivalMeasure w h (Set.Ioi 0))) := by
    rw [hIoi_union]
    exact tendsto_measure_iUnion_atTop hmono
  have hmeas_eval : ∀ n : ℕ,
      weightedSurvivalMeasure w h (Set.Ioc (0 : ℝ) (n : ℝ)) =
        ENNReal.ofReal (1 - weightedSurvivalFun w h (n : ℝ)) := fun n ↦ by
    rw [weightedSurvivalMeasure_def, withDensity_apply _ measurableSet_Ioc]
    have hcongr :
        ∫⁻ x in Set.Ioc (0 : ℝ) (n : ℝ),
            ENNReal.ofReal (if 0 < x then weightedDensityFun w h x else 0) =
          ∫⁻ x in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (weightedDensityFun w h x) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      simp [hx.1]
    have hint_on : IntegrableOn (weightedDensityFun w h) (Set.Ioc (0 : ℝ) (n : ℝ)) := by
      have hf_cont : ContinuousOn (weightedDensityFun w h) (Set.Icc 0 (n : ℝ)) :=
        (hcont.mul (continuousOn_weightedSurvivalFun hcont)).mono Set.Icc_subset_Ici_self
      exact (hf_cont.intervalIntegrable_of_Icc (Nat.cast_nonneg n)).1
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (n : ℝ))] weightedDensityFun w h := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ ?_)
      simp only [weightedDensityFun_def, weightedSurvivalFun_def]
      exact mul_nonneg (mul_nonneg (hw x hx.1.le) (hh x hx.1.le)) (Real.exp_pos _).le
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae,
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      integral_weightedDensityFun_eq hcont (Nat.cast_nonneg n)]
  have hlim_S : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - weightedSurvivalFun w h (n : ℝ)))
      atTop (𝓝 1) := by
    have hexp : Tendsto (fun n : ℕ ↦ weightedSurvivalFun w h (n : ℝ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (htop.comp tendsto_natCast_atTop_atTop))
    have h1sub : Tendsto (fun n : ℕ ↦ 1 - weightedSurvivalFun w h (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    rw [sub_zero] at h1sub
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1sub
  have heval_eq : (fun n : ℕ ↦ weightedSurvivalMeasure w h (Set.Ioc (0 : ℝ) (n : ℝ))) =
      fun n : ℕ ↦ ENNReal.ofReal (1 - weightedSurvivalFun w h (n : ℝ)) := funext hmeas_eval
  rw [heval_eq] at hlim_meas
  rw [huniv_eq]
  exact tendsto_nhds_unique hlim_meas hlim_S

/-- Necessary and sufficient Marshall–Olkin condition: for continuous nonnegative `w * h` on
`[0, ∞)`, `weightedSurvivalMeasure w h` is a probability measure if and only if
$\int_0^x w(u) h(u)\,\mathrm{d}u \to +\infty$ as $x \to +\infty$. -/
theorem isProbabilityMeasure_weightedSurvivalMeasure_iff {w h : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Ici 0, 0 ≤ w u) (hh : ∀ u ∈ Set.Ici 0, 0 ≤ h u)
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0)) :
    IsProbabilityMeasure (weightedSurvivalMeasure w h) ↔
      Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, w u * h u) atTop atTop := by
  refine ⟨fun hprob ↦ ?_, isProbabilityMeasure_weightedSurvivalMeasure hw hh hcont⟩
  have hF_mono : MonotoneOn (fun x ↦ ∫ u in (0 : ℝ)..x, w u * h u) (Set.Ici 0) := by
    intro x hx y _ hxy
    have hxy_int : IntervalIntegrable (fun u ↦ w u * h u) volume x y :=
      (hcont.mono fun u (hu : u ∈ Set.Icc x y) ↦ hx.trans hu.1).intervalIntegrable_of_Icc hxy
    have h0x_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x :=
      (hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
    have hxy_nn : 0 ≤ ∫ u in x..y, w u * h u := by
      rw [intervalIntegral.integral_of_le hxy]
      exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        mul_nonneg (hw u (hx.trans hu.1.le)) (hh u (hx.trans hu.1.le))
    linarith [intervalIntegral.integral_add_adjacent_intervals h0x_int hxy_int]
  by_contra hnot; rw [Filter.tendsto_atTop_atTop] at hnot; push Not at hnot
  obtain ⟨b, hb⟩ := hnot; set M : ℝ := max b 0 + 1
  have hFn_le : ∀ n : ℕ, ∫ u in (0 : ℝ)..(n : ℝ), w u * h u ≤ M := fun n ↦ by
    obtain ⟨x, hx, hlt⟩ := hb (n : ℝ)
    exact (hF_mono (Nat.cast_nonneg n) ((Nat.cast_nonneg n).trans hx) hx).trans
      (hlt.le.trans (by linarith [le_max_left b 0]))
  have hIic : weightedSurvivalMeasure w h (Set.Iic 0) = 0 := by
    rw [weightedSurvivalMeasure_def, withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [not_lt.mpr (Set.mem_Iic.mp hx)]
  have huniv_eq :
      weightedSurvivalMeasure w h Set.univ = weightedSurvivalMeasure w h (Set.Ioi 0) := by
    rw [← Set.Iic_union_Ioi (a := (0 : ℝ)), measure_union (Set.Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi, hIic, zero_add]
  have hIoi_union : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hlim_meas : Tendsto (fun n : ℕ ↦ weightedSurvivalMeasure w h (Set.Ioc (0 : ℝ) (n : ℝ)))
      atTop (𝓝 (weightedSurvivalMeasure w h (Set.Ioi 0))) :=
    hIoi_union ▸ tendsto_measure_iUnion_atTop fun _ _ hmn ↦
      Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)
  have hmeas_le : ∀ n : ℕ, weightedSurvivalMeasure w h (Set.Ioc (0 : ℝ) (n : ℝ)) ≤
      ENNReal.ofReal (1 - Real.exp (-M)) := fun n ↦ by
    have hcongr :
        ∫⁻ x in Set.Ioc (0 : ℝ) (n : ℝ),
            ENNReal.ofReal (if 0 < x then weightedDensityFun w h x else 0) =
          ∫⁻ x in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (weightedDensityFun w h x) :=
      setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [hx.1]
    have hf_cont : ContinuousOn (weightedDensityFun w h) (Set.Icc 0 (n : ℝ)) :=
      ((hcont.mul (continuousOn_weightedSurvivalFun hcont)).congr fun x _ ↦
        (weightedDensityFun_def w h x).symm).mono Set.Icc_subset_Ici_self
    have hint_on : IntegrableOn (weightedDensityFun w h) (Set.Ioc (0 : ℝ) (n : ℝ)) :=
      (hf_cont.intervalIntegrable_of_Icc (Nat.cast_nonneg n)).1
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (n : ℝ))] weightedDensityFun w h :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ by
        simp only [weightedDensityFun_def, weightedSurvivalFun_def]
        exact mul_nonneg (mul_nonneg (hw x hx.1.le) (hh x hx.1.le)) (Real.exp_pos _).le)
    rw [weightedSurvivalMeasure_def, withDensity_apply _ measurableSet_Ioc, hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae,
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      integral_weightedDensityFun_eq hcont (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [weightedSurvivalFun_def]; linarith [Real.exp_le_exp.mpr (neg_le_neg (hFn_le n))])
  have hle : weightedSurvivalMeasure w h Set.univ ≤ ENNReal.ofReal (1 - Real.exp (-M)) :=
    huniv_eq ▸ le_of_tendsto' hlim_meas hmeas_le
  rw [measure_univ] at hle
  exact ((ENNReal.ofReal_lt_one.mpr (by linarith [Real.exp_pos (-M)])).trans_le' hle).false

/-- For `0 ≤ x`, the survival function of `weightedSurvivalMeasure w h` equals
`weightedSurvivalFun w h x`. -/
theorem survivalFun_weightedSurvivalMeasure {w h : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Ici 0, 0 ≤ w u) (hh : ∀ u ∈ Set.Ici 0, 0 ≤ h u)
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0))
    (htop : Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, w u * h u) atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) :
    survivalFun (weightedSurvivalMeasure w h) x = weightedSurvivalFun w h x := by
  let _ := isProbabilityMeasure_weightedSurvivalMeasure hw hh hcont htop
  set g : ℝ → ℝ := fun t ↦ if 0 < t then weightedDensityFun w h t else 0
  have hg_meas : AEMeasurable g volume := (measurable_weightedDensityPiece hcont).aemeasurable
  have hg_nn : 0 ≤ᵐ[volume] g := ae_of_all _ fun t ↦ by
    by_cases ht : 0 < t
    · simp only [g, ht, ↓reduceIte, weightedDensityFun_def, weightedSurvivalFun_def]
      exact mul_nonneg (mul_nonneg (hw t ht.le) (hh t ht.le)) (Real.exp_pos _).le
    · simp [g, ht]
  have hIic : weightedSurvivalMeasure w h (Set.Iic 0) = 0 := by
    rw [weightedSurvivalMeasure_def, withDensity_apply _ measurableSet_Iic]
    refine setLIntegral_eq_zero measurableSet_Iic fun t ht ↦ ?_
    simp [not_lt.mpr (Set.mem_Iic.mp ht)]
  have hcdf0 : cdf (weightedSurvivalMeasure w h) 0 = 0 := by
    simp [cdf_eq_real, measureReal_def, hIic]
  have hcdfx : cdf (weightedSurvivalMeasure w h) x - cdf (weightedSurvivalMeasure w h) 0 =
      ∫ t in (0 : ℝ)..x, g t :=
    TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
      (weightedSurvivalMeasure_def w h) hg_meas hg_nn 0 x
  have hint_eq : ∫ t in (0 : ℝ)..x, g t = ∫ t in (0 : ℝ)..x, weightedDensityFun w h t := by
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    simp [g, ht.1]
  rw [hcdf0, sub_zero, hint_eq, integral_weightedDensityFun_eq hcont hx] at hcdfx
  rw [survivalFun_def, hcdfx]
  ring

private theorem hasDerivWithinAt_cumHazardFun_weightedSurvivalMeasure {w h : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Ici 0, 0 ≤ w u) (hh : ∀ u ∈ Set.Ici 0, 0 ≤ h u)
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0))
    (htop : Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, w u * h u) atTop atTop)
    {x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt (cumHazardFun (weightedSurvivalMeasure w h)) (w x * h x) (Set.Ici x) x := by
  have hfun : ∀ t ∈ Set.Ici x,
      cumHazardFun (weightedSurvivalMeasure w h) t = ∫ u in (0 : ℝ)..t, w u * h u := fun t ht ↦ by
    rw [cumHazardFun_def,
      survivalFun_weightedSurvivalMeasure hw hh hcont htop (hx.le.trans ht),
      weightedSurvivalFun_def, Real.log_exp, neg_neg]
  exact (hasDerivAt_integral_weightedFailureRate hcont hx).hasDerivWithinAt.congr hfun
    (hfun x (le_rfl : x ∈ Set.Ici x))

/-- For `0 < x`, the right-hand hazard rate of `weightedSurvivalMeasure w h` equals
`w x * h x`. -/
theorem hazardRate_weightedSurvivalMeasure {w h : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Ici 0, 0 ≤ w u) (hh : ∀ u ∈ Set.Ici 0, 0 ≤ h u)
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0))
    (htop : Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, w u * h u) atTop atTop)
    {x : ℝ} (hx : 0 < x) :
    hazardRate (weightedSurvivalMeasure w h) x = w x * h x := by
  rw [hazardRate_def]
  exact (hasDerivWithinAt_cumHazardFun_weightedSurvivalMeasure
    hw hh hcont htop hx).derivWithin (uniqueDiffWithinAt_Ici x)

end WeightedSurvivalMeasure

/-! ### 4. Marshall–Olkin tilt, finite mixtures, and form-invariance examples -/

section MarshallOlkinAndMixture

/-- Marshall–Olkin tilt weight $w(x) = (1 - (1 - \alpha) S_\mu(x))^{-1}$. -/
noncomputable def marshallOlkinWeight (μ : Measure ℝ) (α x : ℝ) : ℝ :=
  (1 - (1 - α) * survivalFun μ x)⁻¹

/-- Definitional expansion of `marshallOlkinWeight`. -/
theorem marshallOlkinWeight_def (μ : Measure ℝ) (α x : ℝ) :
    marshallOlkinWeight μ α x = (1 - (1 - α) * survivalFun μ x)⁻¹ := by rfl

/-- Marshall–Olkin tilted survival function
$\overline{F}(x) = \frac{\alpha S_\mu(x)}{1 - (1 - \alpha) S_\mu(x)}$. -/
noncomputable def marshallOlkinSurvival (μ : Measure ℝ) (α x : ℝ) : ℝ :=
  α * survivalFun μ x / (1 - (1 - α) * survivalFun μ x)

/-- Definitional expansion of `marshallOlkinSurvival`. -/
theorem marshallOlkinSurvival_def (μ : Measure ℝ) (α x : ℝ) :
    marshallOlkinSurvival μ α x = α * survivalFun μ x / (1 - (1 - α) * survivalFun μ x) := by rfl

private theorem one_sub_one_sub_mul_survivalFun_pos {μ : Measure ℝ} {α t : ℝ} (hα : 0 < α) :
    0 < 1 - (1 - α) * survivalFun μ t := by
  have h0 : 0 ≤ survivalFun μ t := survivalFun_nonneg μ t
  have h1 : survivalFun μ t ≤ 1 := survivalFun_le_one μ t
  have : 1 - (1 - α) * survivalFun μ t = (1 - survivalFun μ t) + α * survivalFun μ t := by ring
  rcases h0.eq_or_lt with hs0 | hs_pos
  · rw [← hs0]; norm_num
  · linarith [mul_pos hα hs_pos, show 0 ≤ 1 - survivalFun μ t by linarith]

/-- Right-hand derivative of the Marshall–Olkin cumulative hazard $-\ln \overline{F}(x)$ equals
`marshallOlkinWeight μ α x * hazardRate μ x`. -/
theorem hasDerivWithinAt_neg_log_marshallOlkinSurvival {μ : Measure ℝ} {α x : ℝ}
    (hα : 0 < α) (hS : 0 < survivalFun μ x)
    (hd : DifferentiableWithinAt ℝ (cdf μ) (Set.Ici x) x) :
    HasDerivWithinAt (fun t ↦ -Real.log (marshallOlkinSurvival μ α t))
      (marshallOlkinWeight μ α x * hazardRate μ x) (Set.Ici x) x := by
  set S := survivalFun μ
  set d : ℝ := derivWithin (cdf μ) (Set.Ici x) x
  have hSd : HasDerivWithinAt S (-d) (Set.Ici x) x := by
    have h := (hasDerivWithinAt_const x (Set.Ici x) (1 : ℝ)).sub hd.hasDerivWithinAt
    rw [zero_sub] at h
    exact h.congr (fun t _ ↦ survivalFun_def μ t) (survivalFun_def μ x)
  have hh : hazardRate μ x = d / S x :=
    hazardRate_eq_div_of_hasDerivWithinAt hd.hasDerivWithinAt hS
  have hden_d : HasDerivWithinAt (fun t ↦ 1 - (1 - α) * S t) ((1 - α) * d) (Set.Ici x) x :=
    ((hasDerivWithinAt_const x (Set.Ici x) (1 : ℝ)).sub (hSd.const_mul (1 - α))).congr_deriv
      (by ring)
  have hden_pos : 0 < 1 - (1 - α) * S x := one_sub_one_sub_mul_survivalFun_pos hα
  have hnum_d : HasDerivWithinAt (fun t ↦ α * S t) (-α * d) (Set.Ici x) x :=
    (hSd.const_mul α).congr_deriv (by ring)
  have hMO_d : HasDerivWithinAt (marshallOlkinSurvival μ α)
      ((-α * d * (1 - (1 - α) * S x) - α * S x * ((1 - α) * d)) /
        (1 - (1 - α) * S x) ^ 2) (Set.Ici x) x :=
    (hnum_d.div hden_d hden_pos.ne').congr (fun t _ ↦ marshallOlkinSurvival_def μ α t)
      (marshallOlkinSurvival_def μ α x)
  have hMO_pos : 0 < marshallOlkinSurvival μ α x := div_pos (mul_pos hα hS) hden_pos
  have hlog_d := (hMO_d.log hMO_pos.ne').neg
  refine hlog_d.congr_deriv ?_
  rw [hh, marshallOlkinWeight_def, marshallOlkinSurvival_def]
  change -((-α * d * (1 - (1 - α) * S x) - α * S x * ((1 - α) * d)) /
      (1 - (1 - α) * S x) ^ 2 / (α * S x / (1 - (1 - α) * S x))) =
    (1 - (1 - α) * S x)⁻¹ * (d / S x)
  field_simp [hα.ne', hS.ne', hden_pos.ne']
  ring

/-- For any measure `ν` whose survival function agrees with `marshallOlkinSurvival μ α` on
`[x, ∞)`, its right-hand hazard rate at `x` equals
`weightedFailureRate (marshallOlkinWeight μ α) (hazardRate μ) x`. -/
theorem hazardRate_marshallOlkin_eq_weightedFailureRate {μ ν : Measure ℝ} {α x : ℝ}
    (hα : 0 < α) (hS : 0 < survivalFun μ x)
    (hd : DifferentiableWithinAt ℝ (cdf μ) (Set.Ici x) x)
    (hν : ∀ t ∈ Set.Ici x, survivalFun ν t = marshallOlkinSurvival μ α t) :
    hazardRate ν x = weightedFailureRate (marshallOlkinWeight μ α) (hazardRate μ) x := by
  have hderiv := hasDerivWithinAt_neg_log_marshallOlkinSurvival hα hS hd
  have hcongr : HasDerivWithinAt (cumHazardFun ν)
      (marshallOlkinWeight μ α x * hazardRate μ x) (Set.Ici x) x :=
    hderiv.congr (fun t ht ↦ by rw [cumHazardFun_def, hν t ht])
      (by rw [cumHazardFun_def, hν x (le_rfl : x ∈ Set.Ici x)])
  rw [hazardRate_def, hcongr.derivWithin (uniqueDiffWithinAt_Ici x), weightedFailureRate_def]

/-- Balakrishnan et al. (2018) modified proportional hazard rates (MPHR) CDF:
$F(x, \lambda) = \frac{1 - S_\mu(x)^\lambda}{1 - (1 - \alpha) S_\mu(x)^\lambda}$. -/
noncomputable def mphrCDF (μ : Measure ℝ) (α lam x : ℝ) : ℝ :=
  (1 - survivalFun μ x ^ lam) / (1 - (1 - α) * survivalFun μ x ^ lam)

/-- Definitional expansion of `mphrCDF`. -/
theorem mphrCDF_def (μ : Measure ℝ) (α lam x : ℝ) :
    mphrCDF μ α lam x =
      (1 - survivalFun μ x ^ lam) / (1 - (1 - α) * survivalFun μ x ^ lam) := by rfl

/-- Balakrishnan et al. (2018) modified proportional hazard rates (MPHR) survival function:
$\overline{F}(x, \lambda) = \frac{\alpha S_\mu(x)^\lambda}{1 - (1 - \alpha) S_\mu(x)^\lambda}$. -/
noncomputable def mphrSurvival (μ : Measure ℝ) (α lam x : ℝ) : ℝ :=
  α * survivalFun μ x ^ lam / (1 - (1 - α) * survivalFun μ x ^ lam)

/-- Definitional expansion of `mphrSurvival`. -/
theorem mphrSurvival_def (μ : Measure ℝ) (α lam x : ℝ) :
    mphrSurvival μ α lam x =
      α * survivalFun μ x ^ lam / (1 - (1 - α) * survivalFun μ x ^ lam) := by rfl

/-- At `α = 1`, `mphrSurvival` reduces to the proportional hazards survival power
`survivalFun μ x ^ lam` (`1 - mphrCDF μ 1 lam x = survivalFun μ x ^ lam`). -/
@[simp] theorem mphrSurvival_one (μ : Measure ℝ) (lam x : ℝ) :
    mphrSurvival μ 1 lam x = survivalFun μ x ^ lam ∧
      1 - mphrCDF μ 1 lam x = survivalFun μ x ^ lam := by
  simp [mphrSurvival_def, mphrCDF_def]

/-- Dynamic mixture-weight function
$p_i(x) = \frac{\pi_i S_{\mu_i}(x)}{\sum_j \pi_j S_{\mu_j}(x)}$. -/
noncomputable def mixtureWeight {n : ℕ} (π : Fin n → ℝ) (μ : Fin n → Measure ℝ)
    (i : Fin n) (x : ℝ) : ℝ :=
  π i * survivalFun (μ i) x / ∑ j, π j * survivalFun (μ j) x

/-- Definitional expansion of `mixtureWeight`. -/
theorem mixtureWeight_def {n : ℕ} (π : Fin n → ℝ) (μ : Fin n → Measure ℝ) (i : Fin n) (x : ℝ) :
    mixtureWeight π μ i x =
      π i * survivalFun (μ i) x / ∑ j, π j * survivalFun (μ j) x := by rfl

/-- The CDF of a finite mixture is the weighted sum of component CDFs. -/
theorem cdf_mixtureMeasure {n : ℕ} {π : Fin n → ℝ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) (t : ℝ) :
    cdf (mixtureMeasure π μ) t = ∑ i, π i * cdf (μ i) t := by
  let _ := isProbabilityMeasure_mixtureMeasure hπ_nn hπ_sum μ
  rw [cdf_eq_real, measureReal_def, mixtureMeasure_apply]
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ_nn i), ← measureReal_def, ← cdf_eq_real]

/-- The survival function of a finite mixture is the weighted sum of component survival functions.
-/
theorem survivalFun_mixtureMeasure {n : ℕ} {π : Fin n → ℝ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) (t : ℝ) :
    survivalFun (mixtureMeasure π μ) t = ∑ i, π i * survivalFun (μ i) t := by
  rw [survivalFun_def, cdf_mixtureMeasure hπ_nn hπ_sum]
  calc
    1 - ∑ i, π i * cdf (μ i) t = ∑ i, π i - ∑ i, π i * cdf (μ i) t := by rw [hπ_sum]
    _ = ∑ i, (π i - π i * cdf (μ i) t) := (Finset.sum_sub_distrib _ _).symm
    _ = ∑ i, π i * survivalFun (μ i) t := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [survivalFun_def]; ring

private theorem sum_mul_survivalFun_pos {n : ℕ} {π : Fin n → ℝ} {μ : Fin n → Measure ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) {x : ℝ}
    (hS : ∀ i, 0 < survivalFun (μ i) x) :
    0 < ∑ j, π j * survivalFun (μ j) x := by
  have hex : ∃ i, 0 < π i := by
    by_contra h
    push Not at h
    have h0 : ∑ i, π i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (hπ_nn i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_pos : 0 < π i₀ * survivalFun (μ i₀) x := mul_pos hi₀ (hS i₀)
  exact hi₀_pos.trans_le (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hπ_nn j) (hS j).le)
    (Finset.mem_univ i₀))

/-- The dynamic mixture weights `mixtureWeight π μ i x` sum to `1`. -/
theorem sum_mixtureWeight_eq_one {n : ℕ} {π : Fin n → ℝ} {μ : Fin n → Measure ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) {x : ℝ}
    (hS : ∀ i, 0 < survivalFun (μ i) x) :
    ∑ i, mixtureWeight π μ i x = 1 := by
  simp only [mixtureWeight_def, ← Finset.sum_div]
  exact div_self (sum_mul_survivalFun_pos hπ_nn hπ_sum hS).ne'

/-- The right-hand hazard rate of a finite mixture equals the `mixtureWeight`-weighted average of
component hazard rates: $h(x) = \sum_{i} p_i(x) h_i(x)$. -/
theorem hazardRate_mixtureMeasure {n : ℕ} {π : Fin n → ℝ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) {x : ℝ}
    (hdiff : ∀ i, DifferentiableAt ℝ (cdf (μ i)) x) (hS : ∀ i, 0 < survivalFun (μ i) x) :
    hazardRate (mixtureMeasure π μ) x = ∑ i, mixtureWeight π μ i x * hazardRate (μ i) x := by
  have hD_pos : 0 < ∑ j, π j * survivalFun (μ j) x := sum_mul_survivalFun_pos hπ_nn hπ_sum hS
  have hS_mix : 0 < survivalFun (mixtureMeasure π μ) x := by
    rw [survivalFun_mixtureMeasure hπ_nn hπ_sum]; exact hD_pos
  have hd_mix : HasDerivAt (cdf (mixtureMeasure π μ)) (∑ i, π i * deriv (cdf (μ i)) x) x := by
    have hfun : cdf (mixtureMeasure π μ) = fun t ↦ ∑ i, π i * cdf (μ i) t :=
      funext (cdf_mixtureMeasure hπ_nn hπ_sum)
    rw [hfun]
    exact HasDerivAt.fun_sum fun i _ ↦ (hdiff i).hasDerivAt.const_mul (π i)
  rw [hazardRate_eq_div_of_hasDerivAt hd_mix hS_mix, survivalFun_mixtureMeasure hπ_nn hπ_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : deriv (cdf (μ i)) x = hazardRate (μ i) x * survivalFun (μ i) x := by
    rw [hazardRate_eq_div_of_hasDerivAt (hdiff i).hasDerivAt (hS i),
      div_mul_cancel₀ _ (hS i).ne']
  rw [hi, mixtureWeight_def]
  ring

/-- The right-hand hazard rate at `x > 0` of an independent series system whose `i`-th component
follows `weightedSurvivalMeasure (w i) (h i)` equals the sum of component weighted failure rates
`∑ i, weightedFailureRate (w i) (h i) x`. -/
theorem hazardRate_min_indep_weightedSurvivalMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ} {w h : ι → ℝ → ℝ}
    (hw : ∀ i, ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ w i u)
    (hh : ∀ i, ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ h i u)
    (hcont : ∀ i, ContinuousOn (fun u ↦ w i u * h i u) (Set.Ici 0))
    (htop : ∀ i, Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, w i u * h i u) atTop atTop)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (weightedSurvivalMeasure (w i) (h i)) P)
    {x : ℝ} (hx : 0 < x) :
    hazardRate (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) x =
      ∑ i, weightedFailureRate (w i) (h i) x := by
  let _ : ∀ i, IsProbabilityMeasure (weightedSurvivalMeasure (w i) (h i)) := fun i ↦
    isProbabilityMeasure_weightedSurvivalMeasure (hw i) (hh i) (hcont i) (htop i)
  have hd : ∀ i, DifferentiableWithinAt ℝ
      (cumHazardFun (weightedSurvivalMeasure (w i) (h i))) (Set.Ici x) x := fun i ↦
    (hasDerivWithinAt_cumHazardFun_weightedSurvivalMeasure
      (hw i) (hh i) (hcont i) (htop i) hx).differentiableWithinAt
  have hS : ∀ i, 0 < survivalFun (weightedSurvivalMeasure (w i) (h i)) x := fun i ↦ by
    rw [survivalFun_weightedSurvivalMeasure (hw i) (hh i) (hcont i) (htop i) hx.le,
      weightedSurvivalFun_def]
    exact Real.exp_pos _
  rw [hazardRate_min_indep hindep hlaw hd hS]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hazardRate_weightedSurvivalMeasure (hw i) (hh i) (hcont i) (htop i) hx,
    weightedFailureRate_def]

/-- At any `x` where an independent `n`-component series system with component laws `ν : Fin n →
Measure ℝ` realizes the weighted failure rates `weightedFailureRate (mixtureWeight π μ i)
(hazardRate (μ i)) x`, the series hazard rate equals `hazardRate (mixtureMeasure π μ) x`. -/
theorem hazardRate_min_indep_eq_hazardRate_mixtureMeasure
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n] {P : Measure Ω}
    {π : Fin n → ℝ} {μ ν : Fin n → Measure ℝ} {X : Fin n → Ω → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (ν i) P)
    {x : ℝ} (hdiff : ∀ i, DifferentiableAt ℝ (cdf (μ i)) x)
    (hS : ∀ i, 0 < survivalFun (μ i) x)
    (hd_ν : ∀ i, DifferentiableWithinAt ℝ (cumHazardFun (ν i)) (Set.Ici x) x)
    (hS_ν : ∀ i, 0 < survivalFun (ν i) x)
    (hh_ν : ∀ i, hazardRate (ν i) x =
      weightedFailureRate (mixtureWeight π μ i) (hazardRate (μ i)) x) :
    hazardRate (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) x =
      hazardRate (mixtureMeasure π μ) x := by
  rw [hazardRate_min_indep hindep hlaw hd_ν hS_ν, hazardRate_mixtureMeasure hπ_nn hπ_sum hdiff hS]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hh_ν i, weightedFailureRate_def]

/-- If the dynamic mixture weights `mixtureWeight π μ i` and component hazard rates
`hazardRate (μ i)` satisfy the Marshall–Olkin postulates, then an independent series system whose
`i`-th component follows `weightedSurvivalMeasure (mixtureWeight π μ i) (hazardRate (μ i))` has
the same right-hand hazard rate at `x > 0` as `mixtureMeasure π μ`. -/
theorem hazardRate_min_indep_weightedSurvivalMeasure_eq_mixtureMeasure
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n] {P : Measure Ω}
    {π : Fin n → ℝ} {μ : Fin n → Measure ℝ} {X : Fin n → Ω → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (hcont : ∀ i, ContinuousOn
      (fun u ↦ mixtureWeight π μ i u * hazardRate (μ i) u) (Set.Ici 0))
    (htop : ∀ i, Tendsto
      (fun t ↦ ∫ u in (0 : ℝ)..t, mixtureWeight π μ i u * hazardRate (μ i) u) atTop atTop)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i)
      (weightedSurvivalMeasure (mixtureWeight π μ i) (hazardRate (μ i))) P)
    {x : ℝ} (hx : 0 < x)
    (hdiff : ∀ i, DifferentiableAt ℝ (cdf (μ i)) x)
    (hS : ∀ i, 0 < survivalFun (μ i) x) :
    hazardRate (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) x =
      hazardRate (mixtureMeasure π μ) x := by
  have hw_nn : ∀ i, ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ mixtureWeight π μ i u := fun i u _ ↦ by
    rw [mixtureWeight_def]
    exact div_nonneg (mul_nonneg (hπ_nn i) (survivalFun_nonneg (μ i) u))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπ_nn j) (survivalFun_nonneg (μ j) u))
  have hh_nn : ∀ i, ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ hazardRate (μ i) u := fun i u _ ↦
    hazardRate_nonneg (μ i) u
  rw [hazardRate_min_indep_weightedSurvivalMeasure hw_nn hh_nn hcont htop hindep hlaw hx,
    hazardRate_mixtureMeasure hπ_nn hπ_sum hdiff hS]
  simp only [weightedFailureRate_def]

end MarshallOlkinAndMixture

/-! ### 5. Form-invariance examples -/

section FormInvariance

/-- Size-biased Weibull weighted failure rate equals `β / α ^ β * x ^ (β + c - 1)` on `(0, ∞)`. -/
theorem weightedFailureRate_sizeBiased_weibull {β α c x : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hx : 0 < x) :
    weightedFailureRate (fun t ↦ t ^ c) (hazardRate (TauCeti.Probability.weibullMeasure β α)) x =
      β / α ^ β * x ^ (β + c - 1) := by
  rw [weightedFailureRate_def, hazardRate_weibullMeasure hβ hα hx,
    Real.div_rpow hx.le hα.le, Real.rpow_sub_one hα.ne']
  have hpow : x ^ c * x ^ (β - 1) = x ^ (β + c - 1) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    x ^ c * (β / α * (x ^ (β - 1) / (α ^ β / α))) =
        β / α ^ β * (x ^ c * x ^ (β - 1)) := by field_simp [hα.ne']
    _ = β / α ^ β * x ^ (β + c - 1) := by rw [hpow]

/-- When `1 < β + c`, the size-biased Weibull weighted failure rate is strictly increasing on
`(0, ∞)` (even when `0 < β ≤ 1` so the baseline Weibull law is `IsDFR`). -/
theorem strictMonoOn_weightedFailureRate_sizeBiased_weibull {β α c : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hbc : 1 < β + c) :
    StrictMonoOn
      (weightedFailureRate (fun t ↦ t ^ c) (hazardRate (TauCeti.Probability.weibullMeasure β α)))
      (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [weightedFailureRate_sizeBiased_weibull hβ hα hx,
    weightedFailureRate_sizeBiased_weibull hβ hα hy]
  have hC : 0 < β / α ^ β := div_pos hβ (Real.rpow_pos_of_pos hα β)
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (Set.mem_Ioi.mp hx).le hxy (by linarith)) hC

private theorem continuousOn_survivalFun_weibullMeasure {β α : ℝ} (hβ : 0 < β) (hα : 0 < α) :
    ContinuousOn (survivalFun (TauCeti.Probability.weibullMeasure β α)) (Set.Ici 0) := by
  have hS_eq : Set.EqOn (survivalFun (TauCeti.Probability.weibullMeasure β α))
      (fun t ↦ Real.exp (-(t / α) ^ β)) (Set.Ici 0) := fun t ht ↦ by
    rw [survivalFun_def, TauCeti.Probability.cdf_weibullMeasure_eq hβ hα]
    rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | ht'
    · simp [Real.zero_rpow hβ.ne']
    · simp [ht'.not_ge]
  refine ContinuousOn.congr ?_ hS_eq
  exact Real.continuous_exp.comp_continuousOn
    ((continuousOn_id.div_const α).rpow_const (fun _ _ ↦ Or.inr hβ.le)).neg

private theorem hasDerivAt_cdf_weibullMeasure {β α t : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (ht : 0 < t) :
    HasDerivAt (cdf (TauCeti.Probability.weibullMeasure β α))
      (TauCeti.Probability.weibullPDFReal β α t) t := by
  have hd_pow : HasDerivAt (fun u : ℝ ↦ -((u / α) ^ β))
      (-(β / α * (t / α) ^ (β - 1))) t := by
    have h1 := ((hasDerivAt_id t).div_const α).rpow_const (p := β) (Or.inl (div_pos ht hα).ne')
    refine h1.neg.congr_deriv ?_
    simp only [id_eq]
    ring
  have hd_cdf : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-(u / α) ^ β))
      (TauCeti.Probability.weibullPDFReal β α t) t := by
    refine (hasDerivAt_const t (1 : ℝ)).sub hd_pow.exp |>.congr_deriv ?_
    rw [TauCeti.Probability.weibullPDFReal_of_pos hβ hα ht]
    ring
  refine hd_cdf.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with u hu
  rw [TauCeti.Probability.cdf_weibullMeasure_eq hβ hα, ite_eq_right hu.not_ge]

/-- For `0 < β ≤ 1` and `0 < α`, the baseline Weibull law `weibullMeasure β α` belongs to `IsDFR`.
-/
theorem isDFR_weibullMeasure_of_le_one {β α : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hα : 0 < α) :
    IsDFR (TauCeti.Probability.weibullMeasure β α) := by
  have hpos : ∀ t ≥ 0, 0 < survivalFun (TauCeti.Probability.weibullMeasure β α) t := fun t _ ↦
    survivalFun_pos_iff_cdf_lt_one.mpr (TauCeti.Probability.cdf_weibullMeasure_lt_one hβ0 hα t)
  rw [isDFR_iff_antitoneOn_hazard hpos (continuousOn_survivalFun_weibullMeasure hβ0 hα)
    (fun _ ht ↦ hasDerivAt_cdf_weibullMeasure hβ0 hα ht)]
  intro s hs t ht hst
  dsimp only
  rw [survivalFun_def, survivalFun_def,
    TauCeti.Probability.weibullPDFReal_div_one_sub_cdf hβ0 hα hs,
    TauCeti.Probability.weibullPDFReal_div_one_sub_cdf hβ0 hα ht]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hβ0 hα).le
  exact Real.rpow_le_rpow_of_nonpos (div_pos hs hα) (div_le_div_of_nonneg_right hst hα.le)
    (by linarith)

/-- For `1 ≤ β` and `0 < α`, the Weibull law `weibullMeasure β α` belongs to `IsIFR`. -/
theorem isIFR_weibullMeasure_of_one_le {β α : ℝ} (hβ : 1 ≤ β) (hα : 0 < α) :
    IsIFR (TauCeti.Probability.weibullMeasure β α) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hcont : ContinuousOn (survivalFun (TauCeti.Probability.weibullMeasure β α))
      {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (TauCeti.Probability.weibullMeasure β α) t} :=
    (continuousOn_survivalFun_weibullMeasure hβ0 hα).mono fun _ ht ↦ ht.1
  have hderiv : ∀ t, 0 < t → 0 < survivalFun (TauCeti.Probability.weibullMeasure β α) t →
      HasDerivAt (cdf (TauCeti.Probability.weibullMeasure β α))
        (TauCeti.Probability.weibullPDFReal β α t) t :=
    fun t ht _ ↦ hasDerivAt_cdf_weibullMeasure hβ0 hα ht
  rw [isIFR_iff_monotoneOn_hazard hcont hderiv]
  intro s hs t ht hst
  dsimp only
  rw [survivalFun_def, survivalFun_def,
    TauCeti.Probability.weibullPDFReal_div_one_sub_cdf hβ0 hα hs.1,
    TauCeti.Probability.weibullPDFReal_div_one_sub_cdf hβ0 hα ht.1]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hβ0 hα).le
  exact Real.rpow_le_rpow (div_pos hs.1 hα).le (div_le_div_of_nonneg_right hst hα.le)
    (sub_nonneg.mpr hβ)

/-- For `0 < β`, `0 < α`, `0 < β + c`, and `0 ≤ x`, the size-biased Weibull weighted survival
function equals `Real.exp (-(x / s) ^ (β + c))` where `s = (α ^ β * (β + c) / β) ^ (1 / (β + c))`.
-/
theorem weightedSurvivalFun_sizeBiased_weibull {β α c x : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hbc : 0 < β + c) (hx : 0 ≤ x) :
    weightedSurvivalFun (fun t ↦ t ^ c)
        (hazardRate (TauCeti.Probability.weibullMeasure β α)) x =
      Real.exp (-(x / (α ^ β * (β + c) / β) ^ (1 / (β + c))) ^ (β + c)) := by
  set s : ℝ := (α ^ β * (β + c) / β) ^ (1 / (β + c))
  have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hs_pow : s ^ (β + c) = α ^ β * (β + c) / β := by
    dsimp only [s]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hbc.ne', Real.rpow_one]
  have hint : ∫ u in (0 : ℝ)..x, u ^ c * hazardRate (TauCeti.Probability.weibullMeasure β α) u =
      (x / s) ^ (β + c) := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp [Real.zero_rpow hbc.ne']
    · have hcongr :
          ∫ u in Set.Ioc 0 x, u ^ c * hazardRate (TauCeti.Probability.weibullMeasure β α) u =
            ∫ u in Set.Ioc 0 x, β / α ^ β * u ^ (β + c - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        change weightedFailureRate (fun t ↦ t ^ c)
          (hazardRate (TauCeti.Probability.weibullMeasure β α)) u = _
        exact weightedFailureRate_sizeBiased_weibull hβ hα hu.1
      rw [intervalIntegral.integral_of_le hx, hcongr, ← intervalIntegral.integral_of_le hx,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        show β + c - 1 + 1 = β + c by ring, Real.zero_rpow hbc.ne', sub_zero,
        Real.div_rpow hx hs.le, hs_pow]
      field_simp [hβ.ne', hα.ne', hbc.ne', (Real.rpow_pos_of_pos hα β).ne']
  rw [weightedSurvivalFun_def, hint]

/-- Form-invariance of the size-biased Weibull law: for `0 < β`, `0 < α`, and `0 < β + c`, the
weighted survival measure for `w(t) = t ^ c` and baseline hazard `hazardRate (weibullMeasure β α)`
equals `weibullMeasure (β + c) ((α ^ β * (β + c) / β) ^ (1 / (β + c)))`. -/
theorem weightedSurvivalMeasure_sizeBiased_weibull {β α c : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hbc : 0 < β + c) :
    weightedSurvivalMeasure (fun t ↦ t ^ c)
        (hazardRate (TauCeti.Probability.weibullMeasure β α)) =
      TauCeti.Probability.weibullMeasure (β + c) ((α ^ β * (β + c) / β) ^ (1 / (β + c))) := by
  set s : ℝ := (α ^ β * (β + c) / β) ^ (1 / (β + c))
  have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hs_pow : s ^ (β + c) = α ^ β * (β + c) / β := by
    dsimp only [s]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hbc.ne', Real.rpow_one]
  rw [weightedSurvivalMeasure_def]
  conv_rhs => rw [TauCeti.Probability.weibullMeasure_def]
  congr 1
  funext x
  rw [TauCeti.Probability.weibullPDF_eq_ofReal]
  congr 1
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, TauCeti.Probability.weibullPDFReal_of_pos hbc hs hx,
      weightedDensityFun_def, weightedSurvivalFun_sizeBiased_weibull hβ hα hbc hx.le]
    change weightedFailureRate (fun t ↦ t ^ c)
        (hazardRate (TauCeti.Probability.weibullMeasure β α)) x *
        Real.exp (-(x / s) ^ (β + c)) = _
    rw [weightedFailureRate_sizeBiased_weibull hβ hα hx]
    congr 1
    rw [Real.div_rpow hx.le hs.le, Real.rpow_sub_one hs.ne', hs_pow]
    field_simp [hβ.ne', hα.ne', hbc.ne', hs.ne', (Real.rpow_pos_of_pos hα β).ne']
  · rw [ite_eq_right hx, TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp hx)]

/-- For `0 < β`, `0 < α`, and `0 < β + c`, the size-biased Weibull weighted survival measure is a
genuine probability measure. -/
theorem isProbabilityMeasure_weightedSurvivalMeasure_sizeBiased_weibull {β α c : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hbc : 0 < β + c) :
    IsProbabilityMeasure
      (weightedSurvivalMeasure (fun t ↦ t ^ c)
        (hazardRate (TauCeti.Probability.weibullMeasure β α))) := by
  rw [weightedSurvivalMeasure_sizeBiased_weibull hβ hα hbc]
  exact TauCeti.Probability.isProbabilityMeasure_weibullMeasure hbc (by positivity)

/-- For `0 < β`, `0 < α`, and `1 ≤ β + c`, the size-biased Weibull weighted survival measure
belongs to `IsIFR` (even when `0 < β ≤ 1` so the baseline `weibullMeasure β α` is `IsDFR`). -/
theorem isIFR_weightedSurvivalMeasure_sizeBiased_weibull {β α c : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hbc : 1 ≤ β + c) :
    IsIFR
      (weightedSurvivalMeasure (fun t ↦ t ^ c)
        (hazardRate (TauCeti.Probability.weibullMeasure β α))) := by
  rw [weightedSurvivalMeasure_sizeBiased_weibull hβ hα (zero_lt_one.trans_le hbc)]
  exact isIFR_weibullMeasure_of_one_le hbc (by positivity)

/-- Size-biased DFR-to-IFR shift for Weibull laws: when `0 < β ≤ 1`, `0 < α`, and `1 ≤ β + c`,
the baseline law `weibullMeasure β α` is `IsDFR` while its size-biased weighted survival law is a
probability measure belonging to `IsIFR`. -/
theorem weibull_sizeBiased_dfr_to_ifr {β α c : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hα : 0 < α) (hbc : 1 ≤ β + c) :
    IsDFR (TauCeti.Probability.weibullMeasure β α) ∧
      IsProbabilityMeasure
        (weightedSurvivalMeasure (fun t ↦ t ^ c)
          (hazardRate (TauCeti.Probability.weibullMeasure β α))) ∧
      IsIFR
        (weightedSurvivalMeasure (fun t ↦ t ^ c)
          (hazardRate (TauCeti.Probability.weibullMeasure β α))) :=
  ⟨isDFR_weibullMeasure_of_le_one hβ0 hβ1 hα,
    isProbabilityMeasure_weightedSurvivalMeasure_sizeBiased_weibull
      hβ0 hα (zero_lt_one.trans_le hbc),
    isIFR_weightedSurvivalMeasure_sizeBiased_weibull hβ0 hα hbc⟩

/-- Failure rate of the additive Weibull distribution:
$h(x) = \alpha \theta x^{\theta - 1} + \beta \gamma x^{\gamma - 1}$. -/
noncomputable def additiveWeibullHazard (α θ β γ x : ℝ) : ℝ :=
  α * θ * x ^ (θ - 1) + β * γ * x ^ (γ - 1)

/-- Definitional expansion of `additiveWeibullHazard`. -/
theorem additiveWeibullHazard_def (α θ β γ x : ℝ) :
    additiveWeibullHazard α θ β γ x = α * θ * x ^ (θ - 1) + β * γ * x ^ (γ - 1) := by rfl

/-- Size-biased additive Weibull weighted failure rate simplifies on `(0, ∞)` to
$\alpha \theta x^{c + \theta - 1} + \beta \gamma x^{c + \gamma - 1}$. -/
theorem weightedFailureRate_sizeBiased_additiveWeibull {α θ β γ c x : ℝ} (hx : 0 < x) :
    weightedFailureRate (fun t ↦ t ^ c) (additiveWeibullHazard α θ β γ) x =
      α * θ * x ^ (c + θ - 1) + β * γ * x ^ (c + γ - 1) := by
  rw [weightedFailureRate_def, additiveWeibullHazard_def, mul_add]
  have h1 : x ^ c * (α * θ * x ^ (θ - 1)) = α * θ * x ^ (c + θ - 1) := by
    rw [show x ^ c * (α * θ * x ^ (θ - 1)) = α * θ * (x ^ c * x ^ (θ - 1)) by ring,
      ← Real.rpow_add hx]
    congr 2; ring
  have h2 : x ^ c * (β * γ * x ^ (γ - 1)) = β * γ * x ^ (c + γ - 1) := by
    rw [show x ^ c * (β * γ * x ^ (γ - 1)) = β * γ * (x ^ c * x ^ (γ - 1)) by ring,
      ← Real.rpow_add hx]
    congr 2; ring
  rw [h1, h2]

/-- Baseline additive Weibull failure rate is decreasing on `(0, ∞)` when `0 < θ ≤ 1` and
`0 < γ ≤ 1`. -/
theorem antitoneOn_additiveWeibullHazard {α θ β γ : ℝ}
    (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    AntitoneOn (additiveWeibullHazard α θ β γ) (Set.Ioi 0) := fun _ hx _ _ hxy ↦ by
  rw [additiveWeibullHazard_def, additiveWeibullHazard_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
      (mul_pos hα hθ0).le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
      (mul_pos hβ hγ0).le)

/-- Size-biased additive Weibull weighted failure rate is strictly increasing on `(0, ∞)` whenever
`1 < c + θ` and `1 < c + γ`. -/
theorem strictMonoOn_weightedFailureRate_sizeBiased_additiveWeibull {α θ β γ c : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) (hβ : 0 < β) (hγ : 0 < γ)
    (hcθ : 1 < c + θ) (hcγ : 1 < c + γ) :
    StrictMonoOn (weightedFailureRate (fun t ↦ t ^ c) (additiveWeibullHazard α θ β γ))
      (Set.Ioi 0) := fun x hx y hy hxy ↦ by
  rw [weightedFailureRate_sizeBiased_additiveWeibull hx,
    weightedFailureRate_sizeBiased_additiveWeibull hy]
  exact add_lt_add
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Set.mem_Ioi.mp hx).le hxy (by linarith))
      (mul_pos hα hθ))
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Set.mem_Ioi.mp hx).le hxy (by linarith))
      (mul_pos hβ hγ))

/-- Four-parameter Kies Weibull survival function on $(a, b)$:
$\overline{F}(t) = \exp(-\lambda ((t - a)/(b - t))^\beta)$. -/
noncomputable def kiesSurvival (a b lam β t : ℝ) : ℝ :=
  Real.exp (-lam * ((t - a) / (b - t)) ^ β)

/-- Definitional expansion of `kiesSurvival`. -/
theorem kiesSurvival_def (a b lam β t : ℝ) :
    kiesSurvival a b lam β t = Real.exp (-lam * ((t - a) / (b - t)) ^ β) := by rfl

/-- Four-parameter Kies Weibull failure rate on $(a, b)$:
$h(t) = \lambda \beta ((t - a)/(b - t))^{\beta - 1} \frac{b - a}{(b - t)^2}$. -/
noncomputable def kiesHazard (a b lam β t : ℝ) : ℝ :=
  lam * β * ((t - a) / (b - t)) ^ (β - 1) * (b - a) / (b - t) ^ 2

/-- Definitional expansion of `kiesHazard`. -/
theorem kiesHazard_def (a b lam β t : ℝ) :
    kiesHazard a b lam β t =
      lam * β * ((t - a) / (b - t)) ^ (β - 1) * (b - a) / (b - t) ^ 2 := by rfl

/-- Form-invariant weight function $w(t) = (t - a)/(b - t)$ for the Kies Weibull distribution. -/
noncomputable def kiesWeight (a b t : ℝ) : ℝ := (t - a) / (b - t)

/-- Definitional expansion of `kiesWeight`. -/
theorem kiesWeight_def (a b t : ℝ) : kiesWeight a b t = (t - a) / (b - t) := by rfl

/-- On `(a, b)`, the cumulative hazard `-log (kiesSurvival a b lam β t)` has derivative
`kiesHazard a b lam β t`. -/
theorem hasDerivAt_neg_log_kiesSurvival {a b lam β t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s ↦ -Real.log (kiesSurvival a b lam β s)) (kiesHazard a b lam β t) t := by
  have hbt : 0 < b - t := sub_pos.mpr ht.2; have hta : 0 < t - a := sub_pos.mpr ht.1
  have hq : HasDerivAt (fun s ↦ (s - a) / (b - s)) ((b - a) / (b - t) ^ 2) t :=
    (((hasDerivAt_id t).sub_const a).div ((hasDerivAt_id t).const_sub b) hbt.ne').congr_deriv
      (by simp only [id_eq]; ring)
  have hrpow : HasDerivAt (fun s ↦ lam * ((s - a) / (b - s)) ^ β) (kiesHazard a b lam β t) t :=
    ((hq.rpow_const (p := β) (Or.inl (div_pos hta hbt).ne')).const_mul lam).congr_deriv
      (by rw [kiesHazard_def]; ring)
  exact hrpow.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [kiesSurvival_def, Real.log_exp])

/-- Baseline Kies failure rate is strictly increasing on `(a, b)` whenever `1 ≤ β`. -/
theorem strictMonoOn_kiesHazard_of_one_le {a b lam β : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hβ : 1 ≤ β) :
    StrictMonoOn (kiesHazard a b lam β) (Set.Ioo a b) := fun s hs t ht hst ↦ by
  rw [kiesHazard_def, kiesHazard_def]
  have hbs := sub_pos.mpr hs.2; have hbt := sub_pos.mpr ht.2
  have hsa := sub_pos.mpr hs.1; have hta := sub_pos.mpr ht.1
  have hfrac_le : (s - a) / (b - s) ≤ (t - a) / (b - t) :=
    ((div_lt_div_iff₀ hbs hbt).mpr (by nlinarith [hab])).le
  have hpow_le := Real.rpow_le_rpow (div_pos hsa hbs).le hfrac_le (sub_nonneg.mpr hβ)
  have hpow_pos := Real.rpow_pos_of_pos (div_pos hta hbt) (β - 1)
  have hinv_lt : ((b - s) ^ 2)⁻¹ < ((b - t) ^ 2)⁻¹ :=
    (inv_lt_inv₀ (sq_pos_of_pos hbs) (sq_pos_of_pos hbt)).mpr (by nlinarith)
  have hC : 0 < lam * β * (b - a) :=
    mul_pos (mul_pos hlam (zero_lt_one.trans_le hβ)) (sub_pos.mpr hab)
  calc lam * β * ((s - a) / (b - s)) ^ (β - 1) * (b - a) / (b - s) ^ 2
      = lam * β * (b - a) * (((s - a) / (b - s)) ^ (β - 1) * ((b - s) ^ 2)⁻¹) := by ring
    _ ≤ lam * β * (b - a) * (((t - a) / (b - t)) ^ (β - 1) * ((b - s) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_le (inv_pos.mpr (sq_pos_of_pos hbs)).le) hC.le
    _ < lam * β * (b - a) * (((t - a) / (b - t)) ^ (β - 1) * ((b - t) ^ 2)⁻¹) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hinv_lt hpow_pos) hC
    _ = lam * β * ((t - a) / (b - t)) ^ (β - 1) * (b - a) / (b - t) ^ 2 := by ring

private theorem hasDerivAt_kiesHazard {a b lam β t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (kiesHazard a b lam β)
      (lam * β * (b - a) / (b - t) ^ 4 * ((t - a) / (b - t)) ^ (β - 2) *
        (2 * t - ((1 + β) * a + (1 - β) * b))) t := by
  have hbt := sub_pos.mpr ht.2; have hta := sub_pos.mpr ht.1
  have hq : HasDerivAt (fun s ↦ (s - a) / (b - s)) ((b - a) / (b - t) ^ 2) t :=
    (((hasDerivAt_id t).sub_const a).div ((hasDerivAt_id t).const_sub b) hbt.ne').congr_deriv
      (by simp only [id_eq]; ring)
  have hrp := hq.rpow_const (p := β - 1) (Or.inl (div_pos hta hbt).ne')
  have hsq : HasDerivAt (fun s ↦ (b - s) ^ 2) (2 * (b - t) * -1) t :=
    (((hasDerivAt_id t).const_sub b).pow 2).congr_deriv (by simp only [id_eq]; ring)
  have hd := ((hrp.const_mul (lam * β)).mul_const (b - a)).div hsq (sq_pos_of_pos hbt).ne'
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (kiesHazard_def a b lam β s).symm))
    |>.congr_deriv ?_
  have hpow : ((t - a) / (b - t)) ^ (β - 1) =
      ((t - a) / (b - t)) ^ (β - 2) * ((t - a) / (b - t)) := by
    rw [← Real.rpow_add_one (div_pos hta hbt).ne']; congr 1; ring
  rw [show β - 1 - 1 = β - 2 by ring, hpow]; field_simp [hbt.ne']; ring

/-- For `0 < β < 1`, the baseline Kies failure rate is bathtub-shaped: strictly decreasing on
`(a, ((1 + β) * a + (1 - β) * b) / 2]`. -/
theorem strictAntiOn_kiesHazard_of_lt_one {a b lam β : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAntiOn (kiesHazard a b lam β) (Set.Ioc a (((1 + β) * a + (1 - β) * b) / 2)) := by
  set t₀ := ((1 + β) * a + (1 - β) * b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp [t₀]; nlinarith, by dsimp [t₀]; nlinarith⟩
  refine strictAntiOn_of_deriv_neg (convex_Ioc a t₀) (fun t ht ↦
    (hasDerivAt_kiesHazard ⟨ht.1, ht.2.trans_lt ht₀.2⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioc] at ht; rw [(hasDerivAt_kiesHazard ⟨ht.1, ht.2.trans ht₀.2⟩).deriv]
  have hpos : 0 < lam * β * (b - a) / (b - t) ^ 4 * ((t - a) / (b - t)) ^ (β - 2) :=
    mul_pos (div_pos (mul_pos (mul_pos hlam hβ0) (sub_pos.mpr hab))
      (pow_pos (sub_pos.mpr (ht.2.trans ht₀.2)) 4))
      (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr ht.1) (sub_pos.mpr (ht.2.trans ht₀.2))) _)
  exact mul_neg_of_pos_of_neg hpos (by dsimp [t₀] at ht; linarith [ht.2])

/-- For `0 < β < 1`, the baseline Kies failure rate is strictly increasing on the upper bathtub
branch `[((1 + β) * a + (1 - β) * b) / 2, b)`. -/
theorem strictMonoOn_kiesHazard_of_lt_one {a b lam β : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (kiesHazard a b lam β) (Set.Ico (((1 + β) * a + (1 - β) * b) / 2) b) := by
  set t₀ := ((1 + β) * a + (1 - β) * b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp [t₀]; nlinarith, by dsimp [t₀]; nlinarith⟩
  refine strictMonoOn_of_deriv_pos (convex_Ico t₀ b) (fun t ht ↦
    (hasDerivAt_kiesHazard ⟨ht₀.1.trans_le ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ico] at ht; rw [(hasDerivAt_kiesHazard ⟨ht₀.1.trans ht.1, ht.2⟩).deriv]
  have hpos : 0 < lam * β * (b - a) / (b - t) ^ 4 * ((t - a) / (b - t)) ^ (β - 2) :=
    mul_pos (div_pos (mul_pos (mul_pos hlam hβ0) (sub_pos.mpr hab)) (pow_pos (sub_pos.mpr ht.2) 4))
      (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr (ht₀.1.trans ht.1)) (sub_pos.mpr ht.2)) _)
  exact mul_pos hpos (by dsimp [t₀] at ht; linarith [ht.1])

/-- Explicit closed form of the weighted Kies failure rate on `(a, b)`. -/
theorem weightedFailureRate_kiesWeight_kiesHazard {a b lam β t : ℝ} (ht : t ∈ Set.Ioo a b) :
    weightedFailureRate (kiesWeight a b) (kiesHazard a b lam β) t =
      lam * β * (b - a) * ((t - a) / (b - t)) ^ β / (b - t) ^ 2 := by
  have hpos : 0 < (t - a) / (b - t) := div_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  rw [weightedFailureRate_def, kiesWeight_def, kiesHazard_def]
  have hpow : ((t - a) / (b - t)) * ((t - a) / (b - t)) ^ (β - 1) =
      ((t - a) / (b - t)) ^ β := by
    conv_lhs => arg 1; rw [← Real.rpow_one ((t - a) / (b - t))]
    rw [← Real.rpow_add hpos]
    congr 1; ring
  calc
    (t - a) / (b - t) * (lam * β * ((t - a) / (b - t)) ^ (β - 1) * (b - a) / (b - t) ^ 2) =
        lam * β * (b - a) * (((t - a) / (b - t)) * ((t - a) / (b - t)) ^ (β - 1)) /
          (b - t) ^ 2 := by ring
    _ = lam * β * (b - a) * ((t - a) / (b - t)) ^ β / (b - t) ^ 2 := by rw [hpow]

/-- Under the weight `kiesWeight a b`, the weighted Kies failure rate
`kiesWeight a b t * kiesHazard a b lam β t` is strictly increasing on `(a, b)` for **all**
`0 < lam` and `0 < β`. -/
theorem strictMonoOn_kies_weightedFailureRate {a b lam β : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hβ : 0 < β) :
    StrictMonoOn (fun t ↦ kiesWeight a b t * kiesHazard a b lam β t) (Set.Ioo a b) := by
  intro s hs t ht hst
  change weightedFailureRate (kiesWeight a b) (kiesHazard a b lam β) s <
    weightedFailureRate (kiesWeight a b) (kiesHazard a b lam β) t
  rw [weightedFailureRate_kiesWeight_kiesHazard hs, weightedFailureRate_kiesWeight_kiesHazard ht]
  have hbs : 0 < b - s := sub_pos.mpr hs.2
  have hbt : 0 < b - t := sub_pos.mpr ht.2
  have hsa : 0 < s - a := sub_pos.mpr hs.1
  have hta : 0 < t - a := sub_pos.mpr ht.1
  have hfrac_lt : (s - a) / (b - s) < (t - a) / (b - t) := by
    rw [div_lt_div_iff₀ hbs hbt]
    nlinarith [hab]
  have hpow_lt : ((s - a) / (b - s)) ^ β < ((t - a) / (b - t)) ^ β :=
    Real.rpow_lt_rpow (div_pos hsa hbs).le hfrac_lt hβ
  have hpow_pos : 0 < ((s - a) / (b - s)) ^ β := Real.rpow_pos_of_pos (div_pos hsa hbs) β
  have hinv_lt : ((b - s) ^ 2)⁻¹ < ((b - t) ^ 2)⁻¹ := by
    rw [inv_lt_inv₀ (sq_pos_of_pos hbs) (sq_pos_of_pos hbt)]
    nlinarith
  have hC : 0 < lam * β * (b - a) := mul_pos (mul_pos hlam hβ) (sub_pos.mpr hab)
  rw [div_eq_mul_inv _ ((b - s) ^ 2), div_eq_mul_inv _ ((b - t) ^ 2),
    mul_assoc (lam * β * (b - a)), mul_assoc (lam * β * (b - a))]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul'' hpow_lt hinv_lt hpow_pos.le (inv_pos.mpr (sq_pos_of_pos hbs)).le) hC

end FormInvariance

end Papers.arxiv_2404_06909
