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

public import Papers.arxiv_2404_06909.Defs
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonparametric Weighted Aging Classes, Inclusions, and Series Closure

Section 3 of `arXiv:2404.06909v1` (2024-04-10): weighted aging classes (`IsIwAFR`/`IsDwAFR`/
`IsIwGFR`/`IsDwGFR`/`IsIwHFR`/`IsDwHFR`), monotonicity preservation, derivatives, Example 3.1,
inclusion chains, `List.TFAE` characterizations, coherent-system survival lower bound, and
common-weight independent series closure (see `Papers.arxiv_2404_06909.SeriesCounterexample` for
Counterexample 3.1).

## Main declarations

- `IsIwAFR`, `IsDwAFR`, `IsIwGFR`, `IsDwGFR`, `IsIwHFR`, `IsDwHFR` (`_iff`),
  `monotoneOn_weightedAFR`/`GFR`/`HFR`, `antitoneOn_weightedAFR`/`GFR`/`HFR`,
  `isIwMeans_of_isIFR`, `isDwMeans_of_isDFR`, `hasDerivAt_weightedAFR`/`GFR`/`HFR`.
- `integral_exp_mul_weibullHazard`, `weightedSurvivalFun_exp_weibullHazard`,
  `strictAntiOn_weightedFailureRate_exp_weibull_of_le_one`,
  `strictMonoOn_weightedFailureRate_exp_weibull_Ioc`, `strictAntiOn_..._Ici`,
  `weightedAFR_exp_weibull`, `hasDerivAt_weightedAFR_exp_weibull`,
  `lowerIncompleteGamma_add_exp_sub_one_mul_lt_zero`,
  `zero_lt_lowerIncompleteGamma_add_exp_sub_one_mul`,
  `strictAntiOn_weightedAFR_exp_weibull_of_lt_one`,
  `antitoneOn_weightedAFR_exp_weibull_of_le_one`,
  `strictMonoOn_weightedAFR_exp_weibull_of_one_lt`,
  `erratum_weightedAFR_exp_weibull_one_lt_no_change_point`,
  `weightedHFR_exp_weibull`, `weightedGFR_exp_weibull`,
  `isIwGFR_of_isIwAFR`, `isIwHFR_of_isIwGFR`, `isDwGFR_of_isDwHFR`, `isDwAFR_of_isDwGFR`,
  `IsWeightedStarShaped`, `IsWeightedAntiStarShaped`, `weightedStarShaped_sq_witness`,
  `isIwAFR_tfae`, `isDwAFR_tfae`, `isIwGFR_tfae`, `isDwGFR_tfae`.
- `coherent_weightedSurvivalFun_ge_of_isIwAFR`, `weightedAFR_min_indep`, `isIwAFR_min_indep`,
  `isDwAFR_min_indep`.

## Source correspondence
- `main.tex` (lines 241–363, 388–395): Section 3, Defs 3.1–3.2,
  Example 3.1, coherent-system inequality, and series-closure
  analysis for `IsIwAFR` / `IsDwAFR`.

## Formalization Notes
- `main.tex:327` (`weightedStarShaped_sq_witness`); `main.tex:273–286`
  (`not_tendsto_integral_exp_mul_weibullHazard`); `main.tex:299, 312`
  (`strictMonoOn_weightedAFR_exp_weibull_of_one_lt`,
  `erratum_weightedAFR_exp_weibull_one_lt_no_change_point`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2404_06909

/-! ### 1. Weighted aging classes -/

section AgingClassDefs

/-- Increasing weighted arithmetic mean failure rate (`Iw-AFR`) aging property. -/
def IsIwAFR (w : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  MonotoneOn (weightedAFR w (hazardRate μ)) (Set.Ioi 0)
/-- Decreasing weighted arithmetic mean failure rate (`Dw-AFR`) aging property. -/
def IsDwAFR (w : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  AntitoneOn (weightedAFR w (hazardRate μ)) (Set.Ioi 0)
/-- Increasing weighted geometric mean failure rate (`Iw-GFR`) aging property. -/
def IsIwGFR (w : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  MonotoneOn (weightedGFR w (hazardRate μ)) (Set.Ioi 0)
/-- Decreasing weighted geometric mean failure rate (`Dw-GFR`) aging property. -/
def IsDwGFR (w : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  AntitoneOn (weightedGFR w (hazardRate μ)) (Set.Ioi 0)
/-- Increasing weighted harmonic mean failure rate (`Iw-HFR`) aging property. -/
def IsIwHFR (w : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  MonotoneOn (weightedHFR w (hazardRate μ)) (Set.Ioi 0)
/-- Decreasing weighted harmonic mean failure rate (`Dw-HFR`) aging property. -/
def IsDwHFR (w : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  AntitoneOn (weightedHFR w (hazardRate μ)) (Set.Ioi 0)

@[simp, grind =] theorem isIwAFR_iff {w : ℝ → ℝ} {μ : Measure ℝ} :
    IsIwAFR w μ ↔ MonotoneOn (weightedAFR w (hazardRate μ)) (Set.Ioi 0) := Iff.rfl
@[simp, grind =] theorem isDwAFR_iff {w : ℝ → ℝ} {μ : Measure ℝ} :
    IsDwAFR w μ ↔ AntitoneOn (weightedAFR w (hazardRate μ)) (Set.Ioi 0) := Iff.rfl
@[simp, grind =] theorem isIwGFR_iff {w : ℝ → ℝ} {μ : Measure ℝ} :
    IsIwGFR w μ ↔ MonotoneOn (weightedGFR w (hazardRate μ)) (Set.Ioi 0) := Iff.rfl
@[simp, grind =] theorem isDwGFR_iff {w : ℝ → ℝ} {μ : Measure ℝ} :
    IsDwGFR w μ ↔ AntitoneOn (weightedGFR w (hazardRate μ)) (Set.Ioi 0) := Iff.rfl
@[simp, grind =] theorem isIwHFR_iff {w : ℝ → ℝ} {μ : Measure ℝ} :
    IsIwHFR w μ ↔ MonotoneOn (weightedHFR w (hazardRate μ)) (Set.Ioi 0) := Iff.rfl
@[simp, grind =] theorem isDwHFR_iff {w : ℝ → ℝ} {μ : Measure ℝ} :
    IsDwHFR w μ ↔ AntitoneOn (weightedHFR w (hazardRate μ)) (Set.Ioi 0) := Iff.rfl

end AgingClassDefs

/-! ### 2. Monotonicity preservation and derivative criteria -/

section MonotonicityPreservation

private theorem monotoneOn_div_integral_mul {w g : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u)
    (hg_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * g u) volume 0 x)
    (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    MonotoneOn (fun x ↦ (∫ u in (0 : ℝ)..x, w u * g u) / ∫ u in (0 : ℝ)..x, w u) (Set.Ioi 0) := by
  intro x hx y hy hxy; rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
  dsimp only; have hWx := hw_pos x hx; rw [div_le_div_iff₀ hWx (hw_pos y hy)]
  have hsub : Set.uIcc x y ⊆ Set.uIcc 0 y := by
    rw [uIcc_of_le hy.le, uIcc_of_le hlt.le]; exact Icc_subset_Icc_left hx.le
  have hw_xy := (hw_int y hy).mono_set hsub; have hg_xy := (hg_int y hy).mono_set hsub
  have hWxy : 0 ≤ ∫ u in x..y, w u := by
    rw [intervalIntegral.integral_of_le hlt.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hw_nn u (hx.trans hu.1)
  have hL : ∫ u in (0 : ℝ)..x, w u * g u ≤ (∫ u in (0 : ℝ)..x, w u) * g x := by
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_of_le hx.le]
    exact setIntegral_mono_on (hg_int x hx).1 ((hw_int x hx).mul_const (g x)).1
      measurableSet_Ioc fun u hu ↦ mul_le_mul_of_nonneg_left (hg_mono hu.1 hx hu.2) (hw_nn u hu.1)
  have hR : (∫ u in x..y, w u) * g x ≤ ∫ u in x..y, w u * g u := by
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_of_le hlt.le]
    exact setIntegral_mono_on (hw_xy.mul_const (g x)).1 hg_xy.1 measurableSet_Ioc fun u hu ↦
      mul_le_mul_of_nonneg_left (hg_mono hx (hx.trans hu.1) hu.1.le) (hw_nn u (hx.trans hu.1))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw_int x hx) hw_xy,
    ← intervalIntegral.integral_add_adjacent_intervals (hg_int x hx) hg_xy]
  nlinarith [mul_le_mul_of_nonneg_right hL hWxy, mul_le_mul_of_nonneg_left hR hWx.le]
private theorem antitoneOn_div_integral_mul {w g : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u)
    (hg_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * g u) volume 0 x)
    (hg_anti : AntitoneOn g (Set.Ioi 0)) :
    AntitoneOn (fun x ↦ (∫ u in (0 : ℝ)..x, w u * g u) / ∫ u in (0 : ℝ)..x, w u) (Set.Ioi 0) := by
  have hneg : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * -g u) volume 0 x := fun x hx ↦
    ((hg_int x hx).const_mul (-1)).congr_ae <| ae_of_all _ fun u ↦ by dsimp only; ring
  intro x hx y hy hxy
  have hle := monotoneOn_div_integral_mul hw_nn hw_int hw_pos hneg hg_anti.neg hx hy hxy
  dsimp only at hle
  simpa only [mul_neg, intervalIntegral.integral_neg, neg_div, neg_le_neg_iff] using hle
/-- Monotonicity of `weightedAFR w h` from monotonicity of `h`. -/
theorem monotoneOn_weightedAFR {w h : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hh_mono : MonotoneOn h (Set.Ioi 0)) : MonotoneOn (weightedAFR w h) (Set.Ioi 0) :=
  fun _ hx _ hy hxy ↦ by
    simpa only [weightedAFR_def] using
      monotoneOn_div_integral_mul hw_nn hw_int hw_pos hmul_int hh_mono hx hy hxy
/-- Antitonicity of `weightedAFR w h` from antitonicity of `h`. -/
theorem antitoneOn_weightedAFR {w h : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hh_anti : AntitoneOn h (Set.Ioi 0)) : AntitoneOn (weightedAFR w h) (Set.Ioi 0) :=
  fun _ hx _ hy hxy ↦ by
    simpa only [weightedAFR_def] using
      antitoneOn_div_integral_mul hw_nn hw_int hw_pos hmul_int hh_anti hx hy hxy
/-- Monotonicity of `weightedGFR w h` from monotonicity of `h > 0`. -/
theorem monotoneOn_weightedGFR {w h : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) (hh_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < h u)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hh_mono : MonotoneOn h (Set.Ioi 0)) : MonotoneOn (weightedGFR w h) (Set.Ioi 0) :=
  fun _ hx _ hy hxy ↦ by
    simpa only [weightedGFR_def] using Real.exp_le_exp.mpr <| monotoneOn_div_integral_mul hw_nn
      hw_int hw_pos hlog_int (fun a ha b hb hab ↦ Real.log_le_log (hh_pos a ha)
        (hh_mono ha hb hab)) hx hy hxy
/-- Antitonicity of `weightedGFR w h` from antitonicity of `h > 0`. -/
theorem antitoneOn_weightedGFR {w h : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) (hh_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < h u)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hh_anti : AntitoneOn h (Set.Ioi 0)) : AntitoneOn (weightedGFR w h) (Set.Ioi 0) :=
  fun _ hx _ hy hxy ↦ by
    simpa only [weightedGFR_def] using Real.exp_le_exp.mpr <| antitoneOn_div_integral_mul hw_nn
      hw_int hw_pos hlog_int (fun a ha b hb hab ↦ Real.log_le_log (hh_pos b hb)
        (hh_anti ha hb hab)) hx hy hxy
private theorem weightedHFR_pos_of {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < h u)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) : 0 < weightedHFR w h x :=
  weightedHFR_def w h x ▸ div_pos hw_pos (intervalIntegral_div_pos hx (fun u hu ↦ hw_nn u hu.1)
    hw_pos (fun u hu ↦ hh_pos u hu.1) hdiv_int)
private theorem div_integral_inv_eq {w h : ℝ → ℝ} {x : ℝ} :
    ((∫ u in (0 : ℝ)..x, w u * (h u)⁻¹) / ∫ u in (0 : ℝ)..x, w u) = (weightedHFR w h x)⁻¹ := by
  simp only [← div_eq_mul_inv, weightedHFR_def, inv_div]
/-- Monotonicity of `weightedHFR w h` from monotonicity of `h > 0`. -/
theorem monotoneOn_weightedHFR {w h : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) (hh_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < h u)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x)
    (hh_mono : MonotoneOn h (Set.Ioi 0)) : MonotoneOn (weightedHFR w h) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hle := antitoneOn_div_integral_mul hw_nn hw_int hw_pos
    (fun x hx ↦ by simpa only [← div_eq_mul_inv] using hdiv_int x hx)
    (fun a ha b hb hab ↦ (inv_le_inv₀ (hh_pos b hb) (hh_pos a ha)).mpr (hh_mono ha hb hab))
    hx hy hxy
  simp only [div_integral_inv_eq] at hle
  exact (inv_le_inv₀
    (weightedHFR_pos_of hy hw_nn (hw_pos y hy) hh_pos (hdiv_int y hy))
    (weightedHFR_pos_of hx hw_nn (hw_pos x hx) hh_pos (hdiv_int x hx))).mp hle
/-- Antitonicity of `weightedHFR w h` from antitonicity of `h > 0`. -/
theorem antitoneOn_weightedHFR {w h : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) (hh_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < h u)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x)
    (hh_anti : AntitoneOn h (Set.Ioi 0)) : AntitoneOn (weightedHFR w h) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hle := monotoneOn_div_integral_mul hw_nn hw_int hw_pos
    (fun x hx ↦ by simpa only [← div_eq_mul_inv] using hdiv_int x hx)
    (fun a ha b hb hab ↦ (inv_le_inv₀ (hh_pos a ha) (hh_pos b hb)).mpr (hh_anti ha hb hab))
    hx hy hxy
  simp only [div_integral_inv_eq] at hle
  exact (inv_le_inv₀
    (weightedHFR_pos_of hx hw_nn (hw_pos x hx) hh_pos (hdiv_int x hx))
    (weightedHFR_pos_of hy hw_nn (hw_pos y hy) hh_pos (hdiv_int y hy))).mp hle
/-- Regularity and `IsIFR μ` imply `IsIwAFR w μ ∧ IsIwGFR w μ ∧ IsIwHFR w μ`. -/
theorem isIwMeans_of_isIFR {w : ℝ → ℝ} {μ : Measure ℝ} [IsIFR μ]
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) (hS : ∀ t ≥ 0, 0 < survivalFun μ t)
    (hcont : ContinuousOn (survivalFun μ) (Set.Ici 0))
    (hdiff : DifferentiableOn ℝ (cdf μ) (Set.Ioi 0)) (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * hazardRate μ u) volume 0 x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / hazardRate μ u) volume 0 x) :
    IsIwAFR w μ ∧ IsIwGFR w μ ∧ IsIwHFR w μ := by
  have hderiv : ∀ t, 0 < t → 0 < survivalFun μ t → HasDerivAt (cdf μ) (deriv (cdf μ) t) t :=
    fun t ht _ ↦ ((hdiff t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hmono : MonotoneOn (hazardRate μ) (Set.Ioi 0) :=
    (((show {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} = Set.Ioi 0 from Set.ext fun t ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS t (mem_Ioi.mp h).le⟩⟩) ▸ (isIFR_iff_monotoneOn_hazard
        ((show {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} = Set.Ici 0 from Set.ext fun t ↦
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS t h⟩⟩) ▸ hcont) hderiv).mp ‹IsIFR μ›).congr
      fun t ht ↦ (hazardRate_eq_div_of_hasDerivAt (hderiv t ht (hS t ht.le)) (hS t ht.le)).symm)
  exact ⟨isIwAFR_iff.mpr (monotoneOn_weightedAFR hw_nn hw_int hw_pos hmul_int hmono),
    isIwGFR_iff.mpr (monotoneOn_weightedGFR hw_nn hw_int hw_pos hh_pos hlog_int hmono),
    isIwHFR_iff.mpr (monotoneOn_weightedHFR hw_nn hw_int hw_pos hh_pos hdiv_int hmono)⟩
/-- Regularity and `IsDFR μ` imply `IsDwAFR w μ ∧ IsDwGFR w μ ∧ IsDwHFR w μ`. -/
theorem isDwMeans_of_isDFR {w : ℝ → ℝ} {μ : Measure ℝ} [IsDFR μ]
    (hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) (hS0 : 0 < survivalFun μ 0)
    (hcont : ContinuousOn (survivalFun μ) (Set.Ici 0))
    (hdiff : DifferentiableOn ℝ (cdf μ) (Set.Ioi 0)) (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * hazardRate μ u) volume 0 x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / hazardRate μ u) volume 0 x) :
    IsDwAFR w μ ∧ IsDwGFR w μ ∧ IsDwHFR w μ := by
  have hS : ∀ t ≥ 0, 0 < survivalFun μ t := fun t _ ↦ survivalFun_pos_of_isDFR hS0 t
  have hderiv : ∀ t > 0, HasDerivAt (cdf μ) (deriv (cdf μ) t) t :=
    fun t ht ↦ ((hdiff t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hanti : AntitoneOn (hazardRate μ) (Set.Ioi 0) :=
    ((isDFR_iff_antitoneOn_hazard hS hcont hderiv).mp ‹IsDFR μ›).congr fun t ht ↦
      (hazardRate_eq_div_of_hasDerivAt (hderiv t ht) (hS t ht.le)).symm
  exact ⟨isDwAFR_iff.mpr (antitoneOn_weightedAFR hw_nn hw_int hw_pos hmul_int hanti),
    isDwGFR_iff.mpr (antitoneOn_weightedGFR hw_nn hw_int hw_pos hh_pos hlog_int hanti),
    isDwHFR_iff.mpr (antitoneOn_weightedHFR hw_nn hw_int hw_pos hh_pos hdiv_int hanti)⟩
private theorem intervalIntegral_pos_of_pos_on_Ioi {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < f u) (hf_int : IntervalIntegrable f volume 0 x) :
    0 < ∫ u in (0 : ℝ)..x, f u := by
  rw [intervalIntegral.integral_of_le hx.le]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact (hf_pos u hu.1).le)
    hf_int.1).2 ?_
  rw [show Function.support f ∩ Set.Ioc 0 x = Set.Ioc 0 x from Set.ext fun u ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨(hf_pos u h.1).ne', h⟩⟩, Real.volume_Ioc, ENNReal.ofReal_pos]
  simpa using hx
private theorem hasDerivAt_intervalIntegral_zero_right {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_int : IntervalIntegrable f volume 0 x) :
    HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (f x) x := by
  let a : ℝ := x / 2; have ha : 0 < a := half_pos hx; have hax : a < x := half_lt_self hx
  have hsub : ContinuousOn f (Set.Icc a (x + 1)) := hf_cont.mono fun u hu ↦ ha.trans_le hu.1
  have h0a : IntervalIntegrable f volume 0 a := hf_int.mono_set
    (by rw [uIcc_of_le ha.le, uIcc_of_le hx.le]; exact Icc_subset_Icc_right hax.le)
  refine ((intervalIntegral.integral_hasDerivAt_right
    ((hsub.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hax.le)
    (hf_cont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((hf_cont x hx).continuousAt (Ioi_mem_nhds hx))).const_add
      (∫ u in (0 : ℝ)..a, f u)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hax (lt_add_one x)] with t ht
  exact (intervalIntegral.integral_add_adjacent_intervals h0a
    ((hsub.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)).symm
/-- Derivative formula for `weightedAFR w h` at `0 < x`. -/
theorem hasDerivAt_weightedAFR {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_cont : ContinuousOn w (Set.Ioi 0)) (hh_cont : ContinuousOn h (Set.Ioi 0))
    (hw_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < w u) (hw_int : IntervalIntegrable w volume 0 x)
    (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x) :
    HasDerivAt (weightedAFR w h) (w x * (h x - weightedAFR w h x) / ∫ u in (0 : ℝ)..x, w u) x := by
  have hW := intervalIntegral_pos_of_pos_on_Ioi hx hw_pos hw_int
  refine (((hasDerivAt_intervalIntegral_zero_right hx (hw_cont.mul hh_cont) hmul_int).div
    (hasDerivAt_intervalIntegral_zero_right hx hw_cont hw_int) hW.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ weightedAFR_def w h t)).congr_deriv ?_
  have hN : ∫ u in (0 : ℝ)..x, w u * h u = weightedAFR w h x * ∫ u in (0 : ℝ)..x, w u := by
    rw [weightedAFR_def, div_mul_cancel₀ _ hW.ne']
  change (w x * h x * (∫ u in (0 : ℝ)..x, w u) - (∫ u in (0 : ℝ)..x, w u * h u) * w x) /
      (∫ u in (0 : ℝ)..x, w u) ^ 2 = w x * (h x - weightedAFR w h x) / ∫ u in (0 : ℝ)..x, w u
  rw [hN]; field_simp [hW.ne']
/-- Derivative formula for `weightedGFR w h` at `0 < x`. -/
theorem hasDerivAt_weightedGFR {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_cont : ContinuousOn w (Set.Ioi 0)) (hh_cont : ContinuousOn h (Set.Ioi 0))
    (hw_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < w u) (hh_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < h u)
    (hw_int : IntervalIntegrable w volume 0 x)
    (hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    HasDerivAt (weightedGFR w h) (weightedGFR w h x * w x * Real.log (h x / weightedGFR w h x) /
      ∫ u in (0 : ℝ)..x, w u) x := by
  have hW := intervalIntegral_pos_of_pos_on_Ioi hx hw_pos hw_int; have hG := weightedGFR_pos w h x
  refine ((((hasDerivAt_intervalIntegral_zero_right hx
    (hw_cont.mul (hh_cont.log fun u hu ↦ (hh_pos u hu).ne')) hlog_int).div
    (hasDerivAt_intervalIntegral_zero_right hx hw_cont hw_int) hW.ne').exp).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ weightedGFR_def w h t)).congr_deriv ?_
  have hL : ∫ u in (0 : ℝ)..x, w u * Real.log (h u) =
      Real.log (weightedGFR w h x) * ∫ u in (0 : ℝ)..x, w u := by
    rw [weightedGFR_def, Real.log_exp, div_mul_cancel₀ _ hW.ne']
  change Real.exp ((∫ u in (0 : ℝ)..x, w u * Real.log (h u)) / ∫ u in (0 : ℝ)..x, w u) *
      ((w x * Real.log (h x) * (∫ u in (0 : ℝ)..x, w u) -
        (∫ u in (0 : ℝ)..x, w u * Real.log (h u)) * w x) / (∫ u in (0 : ℝ)..x, w u) ^ 2) =
    weightedGFR w h x * w x * Real.log (h x / weightedGFR w h x) / ∫ u in (0 : ℝ)..x, w u
  rw [← weightedGFR_def, hL, Real.log_div (hh_pos x hx).ne' hG.ne']; field_simp [hW.ne']
/-- Derivative formula for `weightedHFR w h` at `0 < x`. -/
theorem hasDerivAt_weightedHFR {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_cont : ContinuousOn w (Set.Ioi 0)) (hh_cont : ContinuousOn h (Set.Ioi 0))
    (hw_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < w u) (hh_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < h u)
    (hw_int : IntervalIntegrable w volume 0 x)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    HasDerivAt (weightedHFR w h)
      (w x * (1 - weightedHFR w h x / h x) / ∫ u in (0 : ℝ)..x, w u / h u) x := by
  have hW := intervalIntegral_pos_of_pos_on_Ioi hx hw_pos hw_int
  have hD := intervalIntegral_div_pos hx (fun u hu ↦ (hw_pos u hu.1).le) hW
    (fun u hu ↦ hh_pos u hu.1) hdiv_int
  refine (((hasDerivAt_intervalIntegral_zero_right hx hw_cont hw_int).div
    (hasDerivAt_intervalIntegral_zero_right hx (hw_cont.div hh_cont fun u hu ↦ (hh_pos u hu).ne')
      hdiv_int) hD.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ weightedHFR_def w h t)).congr_deriv ?_
  have hW_eq : ∫ u in (0 : ℝ)..x, w u = weightedHFR w h x * ∫ u in (0 : ℝ)..x, w u / h u := by
    rw [weightedHFR_def, div_mul_cancel₀ _ hD.ne']
  change (w x * (∫ u in (0 : ℝ)..x, w u / h u) - (∫ u in (0 : ℝ)..x, w u) * (w x / h x)) /
      (∫ u in (0 : ℝ)..x, w u / h u) ^ 2 =
    w x * (1 - weightedHFR w h x / h x) / ∫ u in (0 : ℝ)..x, w u / h u
  rw [hW_eq]; field_simp [hD.ne', (hh_pos x hx).ne']

end MonotonicityPreservation

/-! ### 3. Exponential-weight Weibull example -/

section ExampleExpWeibull

private theorem integral_exp_mul_rpow {m s x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    ∫ u in (0 : ℝ)..x, Real.exp (-m * u) * u ^ (s - 1) =
      m ^ (-s) * TauCeti.lowerIncompleteGamma s (m * x) := by
  have hsub : ∫ t in (0 : ℝ)..(m * x), t ^ (s - 1) * Real.exp (-t) =
      m * ∫ u in (0 : ℝ)..x, (m * u) ^ (s - 1) * Real.exp (-m * u) := by
    have h := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (a := (0 : ℝ)) (b := x) hm.ne'
    simp only [mul_zero] at h
    rw [show (∫ u in (0 : ℝ)..x, (m * u) ^ (s - 1) * Real.exp (-m * u)) =
      ∫ u in (0 : ℝ)..x, (m * u) ^ (s - 1) * Real.exp (-(m * u)) from by simp only [neg_mul],
      h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  have hpow : m * m ^ (s - 1) = m ^ s := by
    conv_lhs => arg 1; rw [← Real.rpow_one m]
    rw [← Real.rpow_add hm]; congr 1; ring
  have hrhs : ∫ u in (0 : ℝ)..x, (m * u) ^ (s - 1) * Real.exp (-m * u) =
      m ^ (s - 1) * ∫ u in (0 : ℝ)..x, Real.exp (-m * u) * u ^ (s - 1) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_of_le hx]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [Real.mul_rpow hm.le hu.1.le]; ring
  calc ∫ u in (0 : ℝ)..x, Real.exp (-m * u) * u ^ (s - 1)
      = m ^ (-s) * (m ^ s * ∫ u in (0 : ℝ)..x, Real.exp (-m * u) * u ^ (s - 1)) := by
          rw [← mul_assoc, ← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero, one_mul]
    _ = m ^ (-s) * TauCeti.lowerIncompleteGamma s (m * x) := by
          rw [← hpow, mul_assoc, ← hrhs, ← hsub,
            ← TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hm.le hx)]
/-- Cumulative weighted Weibull hazard integral for `w(u) = exp (n * u)` (`n < 0`) and
`h(u) = α * β * u ^ (β - 1)`. -/
theorem integral_exp_mul_weibullHazard {n α β x : ℝ} (hn : n < 0) (hx : 0 ≤ x) :
    ∫ u in (0 : ℝ)..x, Real.exp (n * u) * (α * β * u ^ (β - 1)) =
      α * β * (-n) ^ (-β) * TauCeti.lowerIncompleteGamma β (-n * x) := by
  rw [show ∫ u in (0 : ℝ)..x, Real.exp (n * u) * (α * β * u ^ (β - 1)) =
      α * β * ∫ u in (0 : ℝ)..x, Real.exp (-(-n) * u) * u ^ (β - 1) from by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by rw [neg_neg]; ring,
    integral_exp_mul_rpow (neg_pos.mpr hn) hx]; ring
/-- Upper incomplete Gamma form of `integral_exp_mul_weibullHazard`. -/
theorem integral_exp_mul_weibullHazard_eq_sub_upperIncompleteGamma {n α β x : ℝ}
    (hn : n < 0) (hβ : 0 < β) (hx : 0 ≤ x) :
    ∫ u in (0 : ℝ)..x, Real.exp (n * u) * (α * β * u ^ (β - 1)) =
      α * β * (-n) ^ (-β) * (Real.Gamma β - Real.upperIncompleteGamma β (-n * x)) := by
  rw [integral_exp_mul_weibullHazard hn hx, Real.upperIncompleteGamma_eq_gamma_sub hβ (-n * x)]
  ring_nf
/-- Exponential-weight (`w(t) = Real.exp (n * t)`) Weibull survival function. -/
theorem weightedSurvivalFun_exp_weibullHazard {n α β x : ℝ}
    (hn : n < 0) (hβ : 0 < β) (hx : 0 ≤ x) :
    weightedSurvivalFun (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)) x =
      Real.exp (-(α * β * (-n) ^ (-β) *
        (Real.Gamma β - Real.upperIncompleteGamma β (-n * x)))) := by
  rw [weightedSurvivalFun_def, integral_exp_mul_weibullHazard_eq_sub_upperIncompleteGamma hn hβ hx]
/-- Finite upper bound on the exponential-weight cumulative Weibull hazard. -/
theorem integral_exp_mul_weibullHazard_le {n α β x : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    ∫ u in (0 : ℝ)..x, Real.exp (n * u) * (α * β * u ^ (β - 1)) ≤
      α * β * (-n) ^ (-β) * Real.Gamma β := by
  rw [integral_exp_mul_weibullHazard hn hx]
  exact mul_le_mul_of_nonneg_left (TauCeti.lowerIncompleteGamma_le_Gamma hβ (-n * x))
    (mul_nonneg (mul_nonneg hα.le hβ.le) (Real.rpow_nonneg (neg_pos.mpr hn).le _))
/-- Exponential-weight (`n < 0`) cumulative Weibull hazard fails to diverge to `atTop`. -/
theorem not_tendsto_integral_exp_mul_weibullHazard {n α β : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ : 0 < β) :
    ¬ Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, Real.exp (n * u) * (α * β * u ^ (β - 1)))
      atTop atTop := fun htop ↦ by
  obtain ⟨x, _, hx0⟩ := ((htop.eventually (eventually_gt_atTop
    (α * β * (-n) ^ (-β) * Real.Gamma β))).and (eventually_ge_atTop (0 : ℝ))).exists
  linarith [integral_exp_mul_weibullHazard_le hn hα hβ hx0]
/-- When `0 < β ≤ 1` and `n < 0`, `weightedFailureRate` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_weightedFailureRate_exp_weibull_of_le_one {n α β : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    StrictAntiOn (weightedFailureRate (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)))
      (Set.Ioi 0) := fun x hx _ _ hxy ↦ by
  rw [weightedFailureRate_def, weightedFailureRate_def]
  have h1 := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy.le (sub_nonpos.mpr hβ1))
    (Real.exp_pos _).le).trans_lt (mul_lt_mul_of_pos_right
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy hn)) (Real.rpow_pos_of_pos hx _))
  nlinarith [mul_pos hα hβ0]
/-- Derivative at `0 < x` of the exponential-weight Weibull `weightedFailureRate`. -/
theorem hasDerivAt_weightedFailureRate_exp_weibull {n α β x : ℝ} (hx : 0 < x) :
    HasDerivAt (weightedFailureRate (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)))
      (α * β * Real.exp (n * x) * x ^ (β - 2) * (β - 1 + n * x)) x := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (n * t)) (n * Real.exp (n * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul n).exp
  have h2 : HasDerivAt (fun t ↦ α * β * t ^ (β - 1)) (α * β * ((β - 1) * x ^ (β - 1 - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (α * β)
  refine ((h1.mul h2).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ weightedFailureRate_def _ _ t)).congr_deriv ?_
  have hpow : x ^ (β - 1) = x * x ^ (β - 2) := by
    conv_lhs => rw [show β - 1 = 1 + (β - 2) by ring, Real.rpow_add hx, Real.rpow_one]
  rw [show β - 1 - 1 = β - 2 by ring, hpow]; ring
private theorem continuousOn_weightedFailureRate_exp_weibull (n α β : ℝ) {s : Set ℝ}
    (hs : ∀ t ∈ s, t ≠ 0) :
    ContinuousOn (weightedFailureRate (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)))
      s :=
  ContinuousOn.congr ((Real.continuous_exp.comp (continuous_const.mul
    continuous_id)).continuousOn.mul (continuousOn_const.mul (continuousOn_id.rpow_const
      fun t ht ↦ Or.inl (hs t ht)))) fun t _ ↦ weightedFailureRate_def _ _ t
/-- Upside-down bathtub (`1 < β`, `n < 0`): strictly increasing on `(0, (β - 1) / (-n)]`. -/
theorem strictMonoOn_weightedFailureRate_exp_weibull_Ioc {n α β : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ : 1 < β) :
    StrictMonoOn (weightedFailureRate (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)))
      (Set.Ioc 0 ((β - 1) / (-n))) := by
  have hm := neg_pos.mpr hn
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc _ _)
    (f' := fun x ↦ α * β * Real.exp (n * x) * x ^ (β - 2) * (β - 1 + n * x))
    (continuousOn_weightedFailureRate_exp_weibull n α β fun _ ht ↦ (mem_Ioc.mp ht).1.ne')
    (fun x hx ↦ by
      rw [interior_Ioc] at hx
      exact (hasDerivAt_weightedFailureRate_exp_weibull hx.1).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hlin : 0 < β - 1 + n * x := by have := (lt_div_iff₀ hm).mp hx.2; linarith
  have hpow : 0 < x ^ (β - 2) := Real.rpow_pos_of_pos hx.1 (β - 2)
  have hC : 0 < α * β := mul_pos hα (by linarith); positivity
/-- Upside-down bathtub (`1 < β`, `n < 0`): strictly decreasing on `[(β - 1) / (-n), ∞)`. -/
theorem strictAntiOn_weightedFailureRate_exp_weibull_Ici {n α β : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ : 1 < β) :
    StrictAntiOn (weightedFailureRate (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)))
      (Set.Ici ((β - 1) / (-n))) := by
  have hm := neg_pos.mpr hn; have hc : 0 < (β - 1) / (-n) := div_pos (by linarith) hm
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := fun x ↦ α * β * Real.exp (n * x) * x ^ (β - 2) * (β - 1 + n * x))
    (continuousOn_weightedFailureRate_exp_weibull n α β fun _ ht ↦ (hc.trans_le ht).ne')
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_weightedFailureRate_exp_weibull (hc.trans hx)).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hlin : β - 1 + n * x < 0 := by have := (div_lt_iff₀ hm).mp hx; linarith
  have hpow : 0 < x ^ (β - 2) := Real.rpow_pos_of_pos (hc.trans hx) (β - 2)
  have hC : 0 < α * β := mul_pos hα (by linarith)
  exact mul_neg_of_pos_of_neg (by positivity) hlin
private theorem integral_exp_mul (n x : ℝ) (hn : n ≠ 0) :
    ∫ u in (0 : ℝ)..x, Real.exp (n * u) = (Real.exp (n * x) - 1) / n := by
  have hd : ∀ u ∈ Set.uIcc 0 x, HasDerivAt (fun t ↦ (Real.exp (n * t) - 1) / n)
      (Real.exp (n * u)) u := fun u _ ↦
    (((by simpa [mul_comm] using ((hasDerivAt_id u).const_mul n).exp.sub_const 1 :
      HasDerivAt (fun t ↦ Real.exp (n * t) - 1) (n * Real.exp (n * u)) u).div_const n).congr_deriv
      (by field_simp [hn]))
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u ↦ Real.exp (n * u)).intervalIntegrable 0 x)
/-- Closed form of `weightedAFR` for exponential weight and Weibull hazard on `[0, ∞)`. -/
theorem weightedAFR_exp_weibull {n α β x : ℝ} (hn : n < 0) (hx : 0 ≤ x) :
    weightedAFR (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)) x =
      n * (-n) ^ (-β) * α * β * TauCeti.lowerIncompleteGamma β (-n * x) /
        (Real.exp (n * x) - 1) := by
  rw [weightedAFR_def, integral_exp_mul_weibullHazard hn hx, integral_exp_mul n x hn.ne]
  field_simp [hn.ne]
/-- Derivative at `0 < x` of the exponential-weight Weibull `weightedAFR`. -/
theorem hasDerivAt_weightedAFR_exp_weibull {n α β x : ℝ}
    (hn : n < 0) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (weightedAFR (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)))
      (-(n ^ 2 * (-n) ^ (-β) * α * β * Real.exp (n * x) *
        (TauCeti.lowerIncompleteGamma β (-n * x) +
          (Real.exp (n * x) - 1) * (-n * x) ^ (β - 1))) / (Real.exp (n * x) - 1) ^ 2) x := by
  have he : Real.exp (n * x) - 1 ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hn hx)]
  have hd_gam : HasDerivAt (fun t ↦ TauCeti.lowerIncompleteGamma β (-n * t))
      ((-n * x) ^ (β - 1) * Real.exp (n * x) * (-n)) x :=
    ((TauCeti.hasDerivAt_lowerIncompleteGamma hβ (mul_pos (neg_pos.mpr hn) hx)).comp x
      ((hasDerivAt_id x).const_mul (-n))).congr_deriv (by simp [neg_neg])
  have hd_den : HasDerivAt (fun t ↦ Real.exp (n * t) - 1) (n * Real.exp (n * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul n).exp.sub_const 1
  let C : ℝ := n * (-n) ^ (-β) * α * β
  refine (((hd_gam.const_mul C).div hd_den he).congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [weightedAFR_exp_weibull hn (le_of_lt ht)]; dsimp [C]
private theorem integral_lt_of_split {f g : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hf : IntervalIntegrable f volume 0 y) (hg : IntervalIntegrable g volume 0 y)
    (hfc : ContinuousOn f (Set.Icc (y / 2) y)) (hgc : ContinuousOn g (Set.Icc (y / 2) y))
    (hle0 : ∀ t ∈ Set.Ioo 0 (y / 2), f t ≤ g t)
    (hle1 : ∀ t ∈ Set.Icc (y / 2) y, f t ≤ g t) (hlt : f (y / 2) < g (y / 2)) :
    ∫ t in (0 : ℝ)..y, f t < ∫ t in (0 : ℝ)..y, g t := by
  have ha : 0 < y / 2 := half_pos hy
  have hay : y / 2 < y := half_lt_self hy
  have hsub0 : Set.uIcc 0 (y / 2) ⊆ Set.uIcc 0 y := by
    rw [uIcc_of_le ha.le, uIcc_of_le hy.le]; exact Icc_subset_Icc_right hay.le
  have hsub1 : Set.uIcc (y / 2) y ⊆ Set.uIcc 0 y := by
    rw [uIcc_of_le hay.le, uIcc_of_le hy.le]; exact Icc_subset_Icc_left ha.le
  have h0 : ∫ t in (0 : ℝ)..(y / 2), f t ≤ ∫ t in (0 : ℝ)..(y / 2), g t :=
    intervalIntegral.integral_mono_on_of_le_Ioo ha.le (hf.mono_set hsub0) (hg.mono_set hsub0) hle0
  have h1 : ∫ t in (y / 2)..y, f t < ∫ t in (y / 2)..y, g t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hay hfc hgc
      (fun t ht ↦ hle1 t (Ioc_subset_Icc_self ht)) ⟨y / 2, left_mem_Icc.mpr hay.le, hlt⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.mono_set hsub0) (hf.mono_set hsub1),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set hsub0) (hg.mono_set hsub1)]
  linarith
private theorem continuousOn_rpow_mul_exp_neg_Icc {β a y : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-t)) (Set.Icc a y) :=
  (continuousOn_id.rpow_const (s := Set.Icc a y) fun _ ht ↦
    Or.inl (ha.trans_le (Set.mem_Icc.mp ht).1).ne').mul
    (Real.continuous_exp.comp continuous_neg).continuousOn
private theorem integral_const_mul_exp_neg (c y : ℝ) :
    ∫ t in (0 : ℝ)..y, c * Real.exp (-t) = c * (1 - Real.exp (-y)) := by
  rw [intervalIntegral.integral_const_mul, show (∫ t in (0 : ℝ)..y, Real.exp (-t)) =
      ∫ t in (0 : ℝ)..y, Real.exp ((-1 : ℝ) * t) from
      intervalIntegral.integral_congr fun t _ ↦ by rw [neg_one_mul],
    integral_exp_mul (-1) y (by norm_num)]
  simp only [neg_one_mul]; ring
/-- For `1 < β` and `0 < y`, `γ(β, y) + (exp (-y) - 1) * y ^ (β - 1) < 0`. -/
theorem lowerIncompleteGamma_add_exp_sub_one_mul_lt_zero {β y : ℝ} (hβ : 1 < β) (hy : 0 < y) :
    TauCeti.lowerIncompleteGamma β y + (Real.exp (-y) - 1) * y ^ (β - 1) < 0 := by
  have ha : 0 < y / 2 := half_pos hy
  have hay : y / 2 < y := half_lt_self hy
  have hg : Continuous fun t : ℝ ↦ y ^ (β - 1) * Real.exp (-t) := by fun_prop
  have hlt := integral_lt_of_split hy
    (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < β - 1) 0 y)
    (hg.intervalIntegrable 0 y) (continuousOn_rpow_mul_exp_neg_Icc ha) hg.continuousOn
    (fun t ht ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht.1.le (ht.2.le.trans hay.le) (sub_pos.mpr hβ).le) (Real.exp_pos _).le)
    (fun t ht ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (ha.trans_le ht.1).le ht.2 (sub_pos.mpr hβ).le) (Real.exp_pos _).le)
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow ha.le hay (sub_pos.mpr hβ)) (Real.exp_pos _))
  rw [← TauCeti.lowerIncompleteGamma_eq_integral hy.le, integral_const_mul_exp_neg] at hlt
  linarith
/-- For `0 < β < 1` and `0 < y`, `0 < γ(β, y) + (exp (-y) - 1) * y ^ (β - 1)`. -/
theorem zero_lt_lowerIncompleteGamma_add_exp_sub_one_mul {β y : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 < y) :
    0 < TauCeti.lowerIncompleteGamma β y + (Real.exp (-y) - 1) * y ^ (β - 1) := by
  have ha : 0 < y / 2 := half_pos hy
  have hay : y / 2 < y := half_lt_self hy
  have hg : Continuous fun t : ℝ ↦ y ^ (β - 1) * Real.exp (-t) := by fun_prop
  have hlt := integral_lt_of_split hy
    (hg.intervalIntegrable 0 y)
    (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < β - 1) 0 y)
    hg.continuousOn (continuousOn_rpow_mul_exp_neg_Icc ha)
    (fun t ht ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ht.1 (ht.2.le.trans hay.le) (sub_nonpos.mpr hβ1.le))
      (Real.exp_pos _).le)
    (fun t ht ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (ha.trans_le ht.1) ht.2 (sub_nonpos.mpr hβ1.le))
      (Real.exp_pos _).le)
    (mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow_of_neg ha hay (sub_neg.mpr hβ1)) (Real.exp_pos _))
  rw [← TauCeti.lowerIncompleteGamma_eq_integral hy.le, integral_const_mul_exp_neg] at hlt
  linarith
/-- For `n < 0`, `0 < α`, and `0 < β < 1`, the exponential-weight Weibull `weightedAFR` is
strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_weightedAFR_exp_weibull_of_lt_one {n α β : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAntiOn (weightedAFR (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)))
      (Set.Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (f' := fun x ↦ -(n ^ 2 * (-n) ^ (-β) * α * β * Real.exp (n * x) *
      (TauCeti.lowerIncompleteGamma β (-n * x) +
        (Real.exp (n * x) - 1) * (-n * x) ^ (β - 1))) / (Real.exp (n * x) - 1) ^ 2)
    (fun x hx ↦ (hasDerivAt_weightedAFR_exp_weibull hn hβ0 hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [interior_Ioi] at hx
    exact (hasDerivAt_weightedAFR_exp_weibull hn hβ0 hx).hasDerivWithinAt
  · rw [interior_Ioi] at hx
    have hm := neg_pos.mpr hn
    have hgam := zero_lt_lowerIncompleteGamma_add_exp_sub_one_mul hβ0 hβ1 (mul_pos hm hx)
    rw [show -(-n * x) = n * x by ring] at hgam
    have hpow : 0 < (-n) ^ (-β) := Real.rpow_pos_of_pos hm (-β)
    have hexp : 0 < Real.exp (n * x) := Real.exp_pos _
    have hden : 0 < (Real.exp (n * x) - 1) ^ 2 :=
      sq_pos_of_ne_zero
        (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hn hx)).ne)
    have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn.ne
    have hnum : 0 < n ^ 2 * (-n) ^ (-β) * α * β * Real.exp (n * x) *
        (TauCeti.lowerIncompleteGamma β (-n * x) +
          (Real.exp (n * x) - 1) * (-n * x) ^ (β - 1)) := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
/-- For `0 < α` and `0 < β ≤ 1`, the exponential-weight Weibull `weightedAFR` is antitone on
`(0, ∞)`. -/
theorem antitoneOn_weightedAFR_exp_weibull_of_le_one {n α β : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    AntitoneOn (weightedAFR (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)))
      (Set.Ioi 0) := by
  refine antitoneOn_weightedAFR (fun u _ ↦ (Real.exp_pos _).le)
    (fun x _ ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable
      0 x)
    (fun x hx ↦ intervalIntegral_pos_of_pos_on_Ioi hx (fun u _ ↦ Real.exp_pos _)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x))
    (fun x _ ↦ ?_) (fun u hu v _ huv ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu huv (sub_nonpos.mpr hβ1)) (mul_pos hα hβ0).le)
  have hint := (intervalIntegral.intervalIntegrable_rpow'
    (by linarith : (-1 : ℝ) < β - 1) (a := 0) (b := x)).continuousOn_mul
    (g := fun u ↦ Real.exp (n * u) * (α * β))
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (n * u) * (α * β)).continuousOn
  simpa only [mul_assoc] using hint
private theorem weightedAFR_exp_weibull_deriv_pos_of_one_lt {n α β x : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ : 1 < β) (hx : 0 < x) :
    0 < -(n ^ 2 * (-n) ^ (-β) * α * β * Real.exp (n * x) *
      (TauCeti.lowerIncompleteGamma β (-n * x) +
        (Real.exp (n * x) - 1) * (-n * x) ^ (β - 1))) / (Real.exp (n * x) - 1) ^ 2 := by
  have hm := neg_pos.mpr hn
  have hgam := lowerIncompleteGamma_add_exp_sub_one_mul_lt_zero hβ (mul_pos hm hx)
  rw [show -(-n * x) = n * x by ring] at hgam
  have hpow : 0 < (-n) ^ (-β) := Real.rpow_pos_of_pos hm (-β)
  have hexp : 0 < Real.exp (n * x) := Real.exp_pos _
  have hden : 0 < (Real.exp (n * x) - 1) ^ 2 :=
    sq_pos_of_ne_zero
      (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hn hx)).ne)
  have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn.ne
  have hβ0 : 0 < β := by linarith
  have hneg : n ^ 2 * (-n) ^ (-β) * α * β * Real.exp (n * x) *
      (TauCeti.lowerIncompleteGamma β (-n * x) +
        (Real.exp (n * x) - 1) * (-n * x) ^ (β - 1)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hgam
  exact div_pos (neg_pos.mpr hneg) hden
/-- For `n < 0`, `0 < α`, and `1 < β`, the exponential-weight Weibull `weightedAFR` is strictly
increasing on `(0, ∞)`. -/
theorem strictMonoOn_weightedAFR_exp_weibull_of_one_lt {n α β : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ : 1 < β) :
    StrictMonoOn (weightedAFR (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)))
      (Set.Ioi 0) := by
  have hβ0 : 0 < β := by linarith
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (f' := fun x ↦ -(n ^ 2 * (-n) ^ (-β) * α * β * Real.exp (n * x) *
      (TauCeti.lowerIncompleteGamma β (-n * x) +
        (Real.exp (n * x) - 1) * (-n * x) ^ (β - 1))) / (Real.exp (n * x) - 1) ^ 2)
    (fun x hx ↦ (hasDerivAt_weightedAFR_exp_weibull hn hβ0 hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [interior_Ioi] at hx
    exact (hasDerivAt_weightedAFR_exp_weibull hn hβ0 hx).hasDerivWithinAt
  · rw [interior_Ioi] at hx
    exact weightedAFR_exp_weibull_deriv_pos_of_one_lt hn hα hβ hx
/-- For `n < 0`, `0 < α`, `1 < β`, and `0 < x`, the exponential-weight Weibull `weightedAFR`
derivative numerator is strictly negative and `deriv (weightedAFR ...)` is strictly positive, so no
change point exists on `(0, ∞)`. -/
theorem erratum_weightedAFR_exp_weibull_one_lt_no_change_point {n α β x : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ : 1 < β) (hx : 0 < x) :
    TauCeti.lowerIncompleteGamma β (-n * x) + (Real.exp (n * x) - 1) * (-n * x) ^ (β - 1) < 0 ∧
      0 < deriv (weightedAFR (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1))) x := by
  have hgam := lowerIncompleteGamma_add_exp_sub_one_mul_lt_zero hβ (mul_pos (neg_pos.mpr hn) hx)
  rw [show -(-n * x) = n * x by ring] at hgam
  refine ⟨hgam, ?_⟩
  rw [(hasDerivAt_weightedAFR_exp_weibull hn (by linarith : 0 < β) hx).deriv]
  exact weightedAFR_exp_weibull_deriv_pos_of_one_lt hn hα hβ hx
/-- Closed form of `weightedHFR` for exponential weight and Weibull hazard (`0 < β`). -/
theorem weightedHFR_exp_weibull {n α β x : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ0 : 0 < β) (hx : 0 ≤ x) :
    weightedHFR (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)) x =
      α * β * n * (-n) ^ (-β) * (Real.exp (n * x) - 1) /
        TauCeti.lowerIncompleteGamma (2 - β) (-n * x) := by
  have hm := neg_pos.mpr hn
  have hden : ∫ u in (0 : ℝ)..x, Real.exp (n * u) / (α * β * u ^ (β - 1)) =
      (α * β)⁻¹ * (-n) ^ (-(2 - β)) * TauCeti.lowerIncompleteGamma (2 - β) (-n * x) := by
    rw [show ∫ u in (0 : ℝ)..x, Real.exp (n * u) / (α * β * u ^ (β - 1)) =
        (α * β)⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-(-n) * u) * u ^ (2 - β - 1) from by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hx,
            intervalIntegral.integral_of_le hx]
          exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
            rw [neg_neg, show 2 - β - 1 = -(β - 1) by ring, Real.rpow_neg hu.1.le, div_eq_mul_inv,
              mul_inv, mul_comm (α * β)⁻¹]; ring,
      integral_exp_mul_rpow hm hx, mul_assoc]
  have hpow : (-n) ^ (-(2 - β)) = (-n) ^ β * (n ^ 2)⁻¹ := by
    rw [show -(2 - β) = β + (-2 : ℝ) by ring, Real.rpow_add hm, show (-2 : ℝ) = ((-2 : ℤ) : ℝ)
      by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, show (-n) * (-n) = n ^ 2 by ring]
  have hnum : ((Real.exp (n * x) - 1) / n) / ((α * β)⁻¹ * ((-n) ^ β * (n ^ 2)⁻¹)) =
      α * β * n * (-n) ^ (-β) * (Real.exp (n * x) - 1) := by
    rw [Real.rpow_neg hm.le β]; field_simp [hn.ne, hα.ne', hβ0.ne', pow_ne_zero 2 hn.ne,
      (Real.rpow_pos_of_pos hm β).ne']
  rw [weightedHFR_def, integral_exp_mul n x hn.ne, hden, div_mul_eq_div_div, hpow, hnum]
/-- Upper incomplete Gamma form of `weightedHFR_exp_weibull`. -/
theorem weightedHFR_exp_weibull_eq_upperIncompleteGamma {n α β x : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ0 : 0 < β) (hβ2 : β < 2) (hx : 0 ≤ x) :
    weightedHFR (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)) x =
      α * β * (Real.exp (n * x) - 1) * n * x ^ β * (-n * x) ^ (-β) /
        (Real.Gamma (2 - β) - Real.upperIncompleteGamma (2 - β) (-n * x)) := by
  rw [weightedHFR_exp_weibull hn hα hβ0 hx, Real.upperIncompleteGamma_eq_gamma_sub
    (sub_pos.mpr hβ2) (-n * x), sub_sub_cancel]
  rcases hx.eq_or_lt with rfl | hx_pos; · simp [Real.zero_rpow hβ0.ne']
  have hpow : x ^ β * (-n * x) ^ (-β) = (-n) ^ (-β) := by
    rw [Real.mul_rpow (neg_pos.mpr hn).le hx_pos.le, Real.rpow_neg hx_pos.le]
    field_simp [(Real.rpow_pos_of_pos hx_pos β).ne']
  rw [show α * β * n * (-n) ^ (-β) * (Real.exp (n * x) - 1) =
    α * β * (Real.exp (n * x) - 1) * n * (x ^ β * (-n * x) ^ (-β)) by rw [hpow]; ring]; ring
private theorem integral_exp_neg_mul_log {y : ℝ} (hy : 0 < y) :
    ∫ t in (0 : ℝ)..y, Real.exp (-t) * Real.log t =
      -Real.exp (-y) * Real.log y - Real.expIntegralE1 y - Real.eulerMascheroniConstant := by
  have hint : IntervalIntegrable (fun t ↦ Real.exp (-t) * Real.log t) volume 0 y :=
    IntervalIntegrable.continuousOn_mul intervalIntegral.intervalIntegrable_log'
      (Real.continuous_exp.comp continuous_neg).continuousOn
  let F : ℝ → ℝ := fun t ↦
    -Real.exp (-t) * Real.log t - Real.expIntegralE1 t - Real.eulerMascheroniConstant
  have hlim1 : Tendsto (fun δ : ℝ ↦ ∫ t in δ..y, Real.exp (-t) * Real.log t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..y, Real.exp (-t) * Real.log t)) := by
    have hIcc : IntegrableOn (fun t ↦ Real.exp (-t) * Real.log t) (Set.uIcc 0 y) volume := by
      rw [uIcc_of_le hy.le]; exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
        hint).congr_set_ae Ioc_ae_eq_Icc.symm
    exact (((intervalIntegral.continuousOn_primitive_interval_left hIcc) 0 left_mem_uIcc).mono_left
      (nhdsWithin_mono 0 (by rw [uIcc_of_le hy.le]; exact Ioo_subset_Icc_self))).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hy))
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hrat : Tendsto (fun δ : ℝ ↦ (1 - Real.exp (-δ)) / δ) (𝓝[>] 0) (𝓝 1) :=
      (by simpa using ((hasDerivAt_neg (0 : ℝ)).exp).const_sub (1 : ℝ) :
        HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0).tendsto_slope_zero_right.congr
        fun _ ↦ by simp [div_eq_inv_mul]
    have hmlog : Tendsto (fun δ : ℝ ↦ δ * Real.log δ) (𝓝[>] 0) (𝓝 0) := by simpa using
      (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hser : Tendsto (fun δ : ℝ ↦ Real.expIntegralSeries (-δ)) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun δ : ℝ ↦ Real.expIntegralSeries (-δ)) (𝓝[>] 0)
          (𝓝 (Real.expIntegralSeries (-0))) :=
        ((Real.differentiable_expIntegralSeries.continuous.comp
          continuous_neg).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      rwa [neg_zero, Real.expIntegralSeries_zero] at ht
    have hsum := (hrat.mul hmlog).add hser; rw [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_; filter_upwards [self_mem_nhdsWithin] with δ hδ
    dsimp only [F]; rw [Real.expIntegralE1_eq_series hδ]; field_simp [(Set.mem_Ioi.mp hδ).ne']; ring
  have hlim2 : Tendsto (fun δ ↦ ∫ t in δ..y, Real.exp (-t) * Real.log t) (𝓝[>] 0) (𝓝 (F y)) := by
    have hsub := (tendsto_const_nhds (x := F y)).sub hF_zero; rw [sub_zero] at hsub
    refine hsub.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hy] with δ hδ
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      rw [uIcc_of_le hδ.2.le] at ht; have ht0 := hδ.1.trans_le ht.1
      have ha : HasDerivAt (fun u ↦ -Real.exp (-u)) (Real.exp (-t)) t := by
        simpa using (((hasDerivAt_neg t).exp).const_mul (-1 : ℝ)).congr_deriv (by ring)
      exact (((ha.mul (Real.hasDerivAt_log ht0.ne')).congr_deriv (by ring) : HasDerivAt (fun u ↦
        -Real.exp (-u) * Real.log u) (Real.exp (-t) * Real.log t - Real.exp (-t) / t) t).sub
        (Real.hasDerivAt_expIntegralE1 ht0) |>.sub_const Real.eulerMascheroniConstant).congr_deriv
        (by ring)) (hint.mono_set (by
      rw [uIcc_of_le hδ.2.le, uIcc_of_le hy.le]; exact Icc_subset_Icc_left hδ.1.le))).symm
  exact tendsto_nhds_unique hlim1 hlim2
private theorem integral_exp_mul_log {n x : ℝ} (hn : n < 0) (hx : 0 < x) :
    ∫ u in (0 : ℝ)..x, Real.exp (n * u) * Real.log u =
      (-n)⁻¹ * ((1 - Real.exp (n * x)) * Real.log x - Real.log (-n * x) -
        Real.expIntegralE1 (-n * x) - Real.eulerMascheroniConstant) := by
  have hm := neg_pos.mpr hn; have hmx := mul_pos hm hx
  have hint_t : IntervalIntegrable (fun t ↦ Real.exp (-t) * Real.log t) volume 0 (-n * x) :=
    IntervalIntegrable.continuousOn_mul intervalIntegral.intervalIntegrable_log'
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hint_e : IntervalIntegrable (fun t ↦ Real.exp (-t)) volume 0 (-n * x) :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 (-n * x)
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ Real.exp (-t) * Real.log (t / (-n))) (a := (0 : ℝ)) (b := x) hm.ne'
  rw [mul_zero, show ∫ u in (0 : ℝ)..x, Real.exp (-((-n) * u)) * Real.log ((-n) * u / (-n)) =
      ∫ u in (0 : ℝ)..x, Real.exp (n * u) * Real.log u from
      intervalIntegral.integral_congr fun u _ ↦
        by rw [show -((-n) * u) = n * u by ring, mul_div_cancel_left₀ _ hm.ne'],
    show ∫ t in (0 : ℝ)..(-n * x), Real.exp (-t) * Real.log (t / (-n)) =
      (∫ t in (0 : ℝ)..(-n * x), Real.exp (-t) * Real.log t) -
        Real.log (-n) * ∫ t in (0 : ℝ)..(-n * x), Real.exp (-t) from by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_t
        (hint_e.const_mul (Real.log (-n))), intervalIntegral.integral_of_le hmx.le,
        intervalIntegral.integral_of_le hmx.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [Real.log_div ht.1.ne' hm.ne']; ring,
    integral_exp_neg_mul_log hmx,
    show ∫ t in (0 : ℝ)..(-n * x), Real.exp (-t) = 1 - Real.exp (n * x) from by
      have h := integral_exp_mul (-1) (-n * x) (by norm_num)
      simp only [neg_one_mul, div_neg, div_one] at h; rw [h, show -(-n * x) = n * x by ring]; ring,
    smul_eq_mul] at hcomp
  rw [hcomp, show Real.exp (-(-n * x)) = Real.exp (n * x) by congr 1; ring,
    Real.log_mul hm.ne' hx.ne']; ring
/-- Closed form of `weightedGFR` for exponential weight and Weibull hazard on `(0, ∞)`. -/
theorem weightedGFR_exp_weibull {n α β x : ℝ}
    (hn : n < 0) (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    weightedGFR (fun t ↦ Real.exp (n * t)) (fun t ↦ α * β * t ^ (β - 1)) x =
      α * β * x ^ (β - 1) * (-n * x) ^ ((β - 1) / (Real.exp (n * x) - 1)) *
        Real.exp ((β - 1) * (Real.expIntegralE1 (-n * x) + Real.eulerMascheroniConstant) /
          (Real.exp (n * x) - 1)) := by
  have he : Real.exp (n * x) - 1 ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hn hx)]
  have hint_e : IntervalIntegrable (fun u ↦ Real.exp (n * u)) volume 0 x :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
  have hint_el : IntervalIntegrable (fun u ↦ Real.exp (n * u) * Real.log u) volume 0 x :=
    IntervalIntegrable.continuousOn_mul intervalIntegral.intervalIntegrable_log'
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hlog_int : ∫ u in (0 : ℝ)..x, Real.exp (n * u) * Real.log (α * β * u ^ (β - 1)) =
      Real.log (α * β) * (∫ u in (0 : ℝ)..x, Real.exp (n * u)) +
        (β - 1) * ∫ u in (0 : ℝ)..x, Real.exp (n * u) * Real.log u := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint_e.const_mul (Real.log (α * β)))
        (hint_el.const_mul (β - 1)),
      intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [Real.log_mul (mul_pos hα hβ).ne' (Real.rpow_pos_of_pos hu.1 (β - 1)).ne',
        Real.log_rpow hu.1]; ring
  rw [weightedGFR_def, hlog_int, integral_exp_mul n x hn.ne, integral_exp_mul_log hn hx,
    show (Real.log (α * β) * ((Real.exp (n * x) - 1) / n) + (β - 1) * ((-n)⁻¹ * ((1 -
      Real.exp (n * x)) * Real.log x - Real.log (-n * x) - Real.expIntegralE1 (-n * x) -
      Real.eulerMascheroniConstant))) / ((Real.exp (n * x) - 1) / n) = Real.log (α * β) +
      Real.log x * (β - 1) + Real.log (-n * x) * ((β - 1) / (Real.exp (n * x) - 1)) + (β - 1) *
      (Real.expIntegralE1 (-n * x) + Real.eulerMascheroniConstant) / (Real.exp (n * x) - 1) by
        field_simp [hn.ne, he]; ring,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (mul_pos hα hβ),
    ← Real.rpow_def_of_pos hx, ← Real.rpow_def_of_pos (mul_pos (neg_pos.mpr hn) hx)]

end ExampleExpWeibull

/-! ### 4. Inclusion hierarchy of weighted aging classes -/

section Inclusions

private theorem monotoneOn_Ioi_iff_deriv_nonneg {f f' : ℝ → ℝ} {P : ℝ → Prop}
    (hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x) (hiff : ∀ x > 0, 0 ≤ f' x ↔ P x) :
    MonotoneOn f (Set.Ioi 0) ↔ ∀ x > 0, P x := by
  refine ⟨fun hm x hx ↦ ?_, fun hP ↦ monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (f' := f') (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hd x hx).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hiff x hx).mpr (hP x hx))⟩
  have hnn : 0 ≤ deriv f x := by
    rw [← derivWithin_of_isOpen isOpen_Ioi hx]; exact hm.derivWithin_nonneg
  rw [(hd x hx).deriv] at hnn; exact (hiff x hx).mp hnn
private theorem antitoneOn_Ioi_iff_deriv_nonpos {f f' : ℝ → ℝ} {P : ℝ → Prop}
    (hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x) (hiff : ∀ x > 0, f' x ≤ 0 ↔ P x) :
    AntitoneOn f (Set.Ioi 0) ↔ ∀ x > 0, P x := by
  refine ⟨fun ha x hx ↦ ?_, fun hP ↦ antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (f' := f') (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hd x hx).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hiff x hx).mpr (hP x hx))⟩
  have hnp : deriv f x ≤ 0 := by
    rw [← derivWithin_of_isOpen isOpen_Ioi hx]; exact ha.derivWithin_nonpos
  rw [(hd x hx).deriv] at hnp; exact (hiff x hx).mp hnp
private theorem mul_div_sign_iff {A B D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    (0 ≤ A * B / D ↔ 0 ≤ B) ∧ (A * B / D ≤ 0 ↔ B ≤ 0) :=
  ⟨⟨fun h ↦ nonneg_of_mul_nonneg_right
      ((div_nonneg_iff.mp h).resolve_right (fun hb ↦ hD.not_ge hb.2)).1 hA,
    fun h ↦ div_nonneg (mul_nonneg hA.le h) hD.le⟩,
   ⟨fun h ↦ nonpos_of_mul_nonpos_right
      ((div_nonpos_iff.mp h).resolve_left (fun hb ↦ hD.not_ge hb.2)).1 hA,
    fun h ↦ div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hA.le h) hD.le⟩⟩
private theorem weightedAFR_deriv_sign {w h : ℝ → ℝ} (hw_pos : ∀ x > 0, 0 < w x)
    (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x) {x : ℝ} (hx : 0 < x) :
    (0 ≤ w x * (h x - weightedAFR w h x) / ∫ u in (0 : ℝ)..x, w u ↔ weightedAFR w h x ≤ h x) ∧
    (w x * (h x - weightedAFR w h x) / ∫ u in (0 : ℝ)..x, w u ≤ 0 ↔ h x ≤ weightedAFR w h x) :=
  have hs := mul_div_sign_iff (hw_pos x hx)
    (intervalIntegral_pos_of_pos_on_Ioi hx hw_pos (hw_int x hx))
  ⟨hs.1.trans sub_nonneg, hs.2.trans sub_nonpos⟩
private theorem weightedGFR_deriv_sign {w h : ℝ → ℝ} (hw_pos : ∀ x > 0, 0 < w x)
    (hh_pos : ∀ x > 0, 0 < h x) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    {x : ℝ} (hx : 0 < x) :
    (0 ≤ weightedGFR w h x * w x * Real.log (h x / weightedGFR w h x) / ∫ u in (0 : ℝ)..x, w u ↔
      weightedGFR w h x ≤ h x) ∧
    (weightedGFR w h x * w x * Real.log (h x / weightedGFR w h x) / ∫ u in (0 : ℝ)..x, w u ≤ 0 ↔
      h x ≤ weightedGFR w h x) :=
  have hs := mul_div_sign_iff (mul_pos (weightedGFR_pos w h x) (hw_pos x hx))
    (intervalIntegral_pos_of_pos_on_Ioi hx hw_pos (hw_int x hx))
  ⟨hs.1.trans ((Real.log_nonneg_iff (div_pos (hh_pos x hx) (weightedGFR_pos w h x))).trans
      (one_le_div (weightedGFR_pos w h x))),
   hs.2.trans ((Real.log_nonpos_iff (div_pos (hh_pos x hx) (weightedGFR_pos w h x)).le).trans
      (div_le_one (weightedGFR_pos w h x)))⟩
private theorem weightedHFR_deriv_sign {w h : ℝ → ℝ} (hw_pos : ∀ x > 0, 0 < w x)
    (hh_pos : ∀ x > 0, 0 < h x) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) {x : ℝ} (hx : 0 < x) :
    (0 ≤ w x * (1 - weightedHFR w h x / h x) / ∫ u in (0 : ℝ)..x, w u / h u ↔
      weightedHFR w h x ≤ h x) ∧
    (w x * (1 - weightedHFR w h x / h x) / ∫ u in (0 : ℝ)..x, w u / h u ≤ 0 ↔
      h x ≤ weightedHFR w h x) :=
  have hs := mul_div_sign_iff (hw_pos x hx) (intervalIntegral_div_pos hx
    (fun u hu ↦ (hw_pos u hu.1).le) (intervalIntegral_pos_of_pos_on_Ioi hx hw_pos (hw_int x hx))
    (fun u hu ↦ hh_pos u hu.1) (hdiv_int x hx))
  ⟨hs.1.trans (sub_nonneg.trans (div_le_one (hh_pos x hx))),
   hs.2.trans (sub_nonpos.trans (one_le_div (hh_pos x hx)))⟩

private theorem monotoneOn_of_le_deriv {f₁ f₁' f₂ f₂' : ℝ → ℝ} {P₁ P₂ : ℝ → Prop}
    (hm : MonotoneOn f₁ (Set.Ioi 0))
    (hd₁ : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f₁ (f₁' x) x) (hs₁ : ∀ x > 0, 0 ≤ f₁' x ↔ P₁ x)
    (hd₂ : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f₂ (f₂' x) x) (hs₂ : ∀ x > 0, 0 ≤ f₂' x ↔ P₂ x)
    (hle : ∀ x > 0, P₁ x → P₂ x) : MonotoneOn f₂ (Set.Ioi 0) :=
  (monotoneOn_Ioi_iff_deriv_nonneg hd₂ hs₂).mpr fun x hx ↦
    hle x hx ((monotoneOn_Ioi_iff_deriv_nonneg hd₁ hs₁).mp hm x hx)
private theorem antitoneOn_of_le_deriv {f₁ f₁' f₂ f₂' : ℝ → ℝ} {P₁ P₂ : ℝ → Prop}
    (ha : AntitoneOn f₁ (Set.Ioi 0))
    (hd₁ : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f₁ (f₁' x) x) (hs₁ : ∀ x > 0, f₁' x ≤ 0 ↔ P₁ x)
    (hd₂ : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f₂ (f₂' x) x) (hs₂ : ∀ x > 0, f₂' x ≤ 0 ↔ P₂ x)
    (hle : ∀ x > 0, P₁ x → P₂ x) : AntitoneOn f₂ (Set.Ioi 0) :=
  (antitoneOn_Ioi_iff_deriv_nonpos hd₂ hs₂).mpr fun x hx ↦
    hle x hx ((antitoneOn_Ioi_iff_deriv_nonpos hd₁ hs₁).mp ha x hx)
/-- Regularity and `IsIwAFR w μ` imply `IsIwGFR w μ`. -/
theorem isIwGFR_of_isIwAFR {w : ℝ → ℝ} {μ : Measure ℝ} (hIw : IsIwAFR w μ)
    (hw_cont : ContinuousOn w (Set.Ioi 0)) (hw_pos : ∀ x > 0, 0 < w x)
    (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < hazardRate μ x)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * hazardRate μ u) volume 0 x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x) :
    IsIwGFR w μ := isIwGFR_iff.mpr <| monotoneOn_of_le_deriv (isIwAFR_iff.mp hIw)
  (fun x hx ↦ hasDerivAt_weightedAFR hx hw_cont hh_cont hw_pos (hw_int x hx) (hmul_int x hx))
  (fun _ hx ↦ (weightedAFR_deriv_sign hw_pos hw_int hx).1)
  (fun x hx ↦ hasDerivAt_weightedGFR hx hw_cont hh_cont hw_pos hh_pos (hw_int x hx) (hlog_int x hx))
  (fun _ hx ↦ (weightedGFR_deriv_sign hw_pos hh_pos hw_int hx).1)
  fun x hx hA ↦ (weightedGFR_le_weightedAFR hx (fun u hu ↦ (hw_pos u hu.1).le)
    (intervalIntegral_pos_of_pos_on_Ioi hx hw_pos (hw_int x hx)) (fun u hu ↦ hh_pos u hu.1)
    (hw_int x hx) (hmul_int x hx) (hlog_int x hx)).trans hA
/-- Regularity and `IsIwGFR w μ` imply `IsIwHFR w μ`. -/
theorem isIwHFR_of_isIwGFR {w : ℝ → ℝ} {μ : Measure ℝ} (hIw : IsIwGFR w μ)
    (hw_cont : ContinuousOn w (Set.Ioi 0)) (hw_pos : ∀ x > 0, 0 < w x)
    (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < hazardRate μ x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / hazardRate μ u) volume 0 x) :
    IsIwHFR w μ := isIwHFR_iff.mpr <| monotoneOn_of_le_deriv (isIwGFR_iff.mp hIw)
  (fun x hx ↦ hasDerivAt_weightedGFR hx hw_cont hh_cont hw_pos hh_pos (hw_int x hx) (hlog_int x hx))
  (fun _ hx ↦ (weightedGFR_deriv_sign hw_pos hh_pos hw_int hx).1)
  (fun x hx ↦ hasDerivAt_weightedHFR hx hw_cont hh_cont hw_pos hh_pos (hw_int x hx) (hdiv_int x hx))
  (fun _ hx ↦ (weightedHFR_deriv_sign hw_pos hh_pos hw_int hdiv_int hx).1)
  fun x hx hG ↦ (weightedHFR_le_weightedGFR hx (fun u hu ↦ (hw_pos u hu.1).le)
    (intervalIntegral_pos_of_pos_on_Ioi hx hw_pos (hw_int x hx)) (fun u hu ↦ hh_pos u hu.1)
    (hw_int x hx) (hlog_int x hx) (hdiv_int x hx)).trans hG
/-- Regularity and `IsDwHFR w μ` imply `IsDwGFR w μ`. -/
theorem isDwGFR_of_isDwHFR {w : ℝ → ℝ} {μ : Measure ℝ} (hDw : IsDwHFR w μ)
    (hw_cont : ContinuousOn w (Set.Ioi 0)) (hw_pos : ∀ x > 0, 0 < w x)
    (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < hazardRate μ x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / hazardRate μ u) volume 0 x) :
    IsDwGFR w μ := isDwGFR_iff.mpr <| antitoneOn_of_le_deriv (isDwHFR_iff.mp hDw)
  (fun x hx ↦ hasDerivAt_weightedHFR hx hw_cont hh_cont hw_pos hh_pos (hw_int x hx) (hdiv_int x hx))
  (fun _ hx ↦ (weightedHFR_deriv_sign hw_pos hh_pos hw_int hdiv_int hx).2)
  (fun x hx ↦ hasDerivAt_weightedGFR hx hw_cont hh_cont hw_pos hh_pos (hw_int x hx) (hlog_int x hx))
  (fun _ hx ↦ (weightedGFR_deriv_sign hw_pos hh_pos hw_int hx).2)
  fun x hx hH ↦ hH.trans (weightedHFR_le_weightedGFR hx (fun u hu ↦ (hw_pos u hu.1).le)
    (intervalIntegral_pos_of_pos_on_Ioi hx hw_pos (hw_int x hx)) (fun u hu ↦ hh_pos u hu.1)
    (hw_int x hx) (hlog_int x hx) (hdiv_int x hx))
/-- Regularity and `IsDwGFR w μ` imply `IsDwAFR w μ`. -/
theorem isDwAFR_of_isDwGFR {w : ℝ → ℝ} {μ : Measure ℝ} (hDw : IsDwGFR w μ)
    (hw_cont : ContinuousOn w (Set.Ioi 0)) (hw_pos : ∀ x > 0, 0 < w x)
    (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < hazardRate μ x)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * hazardRate μ u) volume 0 x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x) :
    IsDwAFR w μ := isDwAFR_iff.mpr <| antitoneOn_of_le_deriv (isDwGFR_iff.mp hDw)
  (fun x hx ↦ hasDerivAt_weightedGFR hx hw_cont hh_cont hw_pos hh_pos (hw_int x hx) (hlog_int x hx))
  (fun _ hx ↦ (weightedGFR_deriv_sign hw_pos hh_pos hw_int hx).2)
  (fun x hx ↦ hasDerivAt_weightedAFR hx hw_cont hh_cont hw_pos (hw_int x hx) (hmul_int x hx))
  (fun _ hx ↦ (weightedAFR_deriv_sign hw_pos hw_int hx).2)
  fun x hx hG ↦ hG.trans (weightedGFR_le_weightedAFR hx (fun u hu ↦ (hw_pos u hu.1).le)
    (intervalIntegral_pos_of_pos_on_Ioi hx hw_pos (hw_int x hx)) (fun u hu ↦ hh_pos u hu.1)
    (hw_int x hx) (hmul_int x hx) (hlog_int x hx))

end Inclusions

/-! ### 5. Weighted star-shaped functions and TFAE characterizations -/

section WeightedStarShaped

/-- `g` is weighted star-shaped w.r.t. `w` when `x ↦ g x / ∫_0^x w` is monotone on `(0, ∞)`. -/
def IsWeightedStarShaped (w g : ℝ → ℝ) : Prop :=
  MonotoneOn (fun x ↦ g x / ∫ u in (0 : ℝ)..x, w u) (Set.Ioi 0)
@[simp, grind =] theorem isWeightedStarShaped_iff {w g : ℝ → ℝ} :
    IsWeightedStarShaped w g ↔ MonotoneOn (fun x ↦ g x / ∫ u in (0 : ℝ)..x, w u) (Set.Ioi 0) :=
  Iff.rfl
/-- `g` is weighted anti-star-shaped w.r.t. `w` when `x ↦ g x / ∫_0^x w` is antitone on `(0, ∞)`. -/
def IsWeightedAntiStarShaped (w g : ℝ → ℝ) : Prop :=
  AntitoneOn (fun x ↦ g x / ∫ u in (0 : ℝ)..x, w u) (Set.Ioi 0)
@[simp, grind =] theorem isWeightedAntiStarShaped_iff {w g : ℝ → ℝ} : IsWeightedAntiStarShaped w g ↔
    AntitoneOn (fun x ↦ g x / ∫ u in (0 : ℝ)..x, w u) (Set.Ioi 0) := Iff.rfl
/-- Ray-inequality characterization of `IsWeightedStarShaped`. -/
theorem isWeightedStarShaped_iff_forall_mul_le {w g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) :
    IsWeightedStarShaped w g ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x > 0,
        g (α * x) ≤ ((∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u)) * g x := by
  rw [isWeightedStarShaped_iff]; constructor
  · intro hm α hα x hx; rcases hα.1.eq_or_lt with rfl | hα0; · simp [hg0]
    have hle := hm (mul_pos hα0 hx) hx (mul_le_of_le_one_left hx.le hα.2); dsimp only at hle
    rw [div_le_div_iff₀ (hw_pos _ (mul_pos hα0 hx)) (hw_pos x hx)] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ (hw_pos x hx)]; linarith
  · intro hfor y hy x hx hyx; dsimp only
    have hle := hfor (y / x) ⟨(div_pos hy hx).le, (div_le_one hx).mpr hyx⟩ x hx
    rw [div_mul_cancel₀ _ hx.ne', div_mul_eq_mul_div, le_div_iff₀ (hw_pos x hx)] at hle
    rw [div_le_div_iff₀ (hw_pos y hy) (hw_pos x hx), mul_comm (g x)]; exact hle
/-- Ray-inequality characterization of `IsWeightedAntiStarShaped`. -/
theorem isWeightedAntiStarShaped_iff_forall_le_mul {w g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) :
    IsWeightedAntiStarShaped w g ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x > 0,
        ((∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u)) * g x ≤ g (α * x) := by
  rw [isWeightedAntiStarShaped_iff]; constructor
  · intro ha α hα x hx; rcases hα.1.eq_or_lt with rfl | hα0; · simp [hg0]
    have hle := ha (mul_pos hα0 hx) hx (mul_le_of_le_one_left hx.le hα.2); dsimp only at hle
    rw [div_le_div_iff₀ (hw_pos x hx) (hw_pos _ (mul_pos hα0 hx))] at hle
    rw [div_mul_eq_mul_div, div_le_iff₀ (hw_pos x hx)]; linarith
  · intro hfor y hy x hx hyx; dsimp only
    have hle := hfor (y / x) ⟨(div_pos hy hx).le, (div_le_one hx).mpr hyx⟩ x hx
    rw [div_mul_cancel₀ _ hx.ne', div_mul_eq_mul_div, div_le_iff₀ (hw_pos x hx)] at hle
    rw [div_le_div_iff₀ (hw_pos x hx) (hw_pos y hy), mul_comm (g x)]; exact hle
/-- For `w ≥ 0` on `[0, ∞)` and `α ∈ [0, 1]`, the weight integral ratio lies in `[0, 1]`. -/
theorem div_integral_nonneg_and_le_one {w : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ w u) (hw_int : ∀ x > 0, IntervalIntegrable w volume 0 x)
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u)
    {α x : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : 0 < x) :
    0 ≤ (∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u) ∧
      (∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u) ≤ 1 := by
  have hWx := hw_pos x hx; have hax := mul_nonneg hα.1 hx.le
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..(α * x), w u := by
    rw [intervalIntegral.integral_of_le hax]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hw_nn u hu.1.le
  exact ⟨div_nonneg hnn hWx.le, (div_le_one hWx).mpr (intervalIntegral.integral_mono_interval le_rfl
    hax (mul_le_of_le_one_left hx.le hα.2) (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
      hw_nn u hu.1.le) (hw_int x hx))⟩
/-- Counterexample for `x ↦ x ^ 2` showing weighted star-shapedness omits any `-1` factor. -/
theorem weightedStarShaped_sq_witness :
    IsWeightedStarShaped (fun _ ↦ 1) (fun x ↦ x ^ 2) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x > 0, (α * x) ^ 2 ≤
        ((∫ _ in (0 : ℝ)..(α * x), (1 : ℝ)) / (∫ _ in (0 : ℝ)..x, (1 : ℝ))) * x ^ 2) ∧
      ¬ MonotoneOn (fun x ↦ (-1 / ∫ _ in (0 : ℝ)..x, (1 : ℝ)) * x ^ 2) (Set.Ioi 0) := by
  have hstar : IsWeightedStarShaped (fun _ ↦ 1) (fun x ↦ x ^ 2) := by
    rw [isWeightedStarShaped_iff]; intro x hx y hy hxy
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [show x ^ 2 / x = x by field_simp [(mem_Ioi.mp hx).ne'],
      show y ^ 2 / y = y by field_simp [(mem_Ioi.mp hy).ne']]; exact hxy
  refine ⟨hstar, (isWeightedStarShaped_iff_forall_mul_le (w := fun _ ↦ 1) (g := fun x ↦ x ^ 2)
    (by norm_num) fun x hx ↦ by simp [hx]).mp hstar, fun hmono ↦ ?_⟩
  have hle := hmono one_pos (two_pos : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  norm_num at hle
private theorem weightedAFR_tfae_eqs (w : ℝ → ℝ) (μ : Measure ℝ) :
    ((fun x ↦ (-1 / ∫ u in (0 : ℝ)..x, w u) * Real.log (weightedSurvivalFun w (hazardRate μ) x))
      = weightedAFR w (hazardRate μ)) ∧
    ((fun x ↦ -Real.log (weightedSurvivalFun w (hazardRate μ) x) / ∫ u in (0 : ℝ)..x, w u)
      = weightedAFR w (hazardRate μ)) ∧
    ((fun x ↦ (weightedSurvivalFun w (hazardRate μ) x) ^ (1 / ∫ u in (0 : ℝ)..x, w u)) =
      fun x ↦ Real.exp (-weightedAFR w (hazardRate μ) x)) :=
  ⟨funext fun x ↦ by rw [weightedSurvivalFun_def, Real.log_exp, weightedAFR_def]; ring,
   funext fun x ↦ by rw [weightedSurvivalFun_def, Real.log_exp, weightedAFR_def, neg_neg],
   funext fun x ↦ by rw [weightedSurvivalFun_def, ← Real.exp_mul, weightedAFR_def]; congr 1; ring⟩
private theorem monotoneOn_exp_iff {f : ℝ → ℝ} {s : Set ℝ} :
    MonotoneOn (fun x ↦ Real.exp (f x)) s ↔ MonotoneOn f s :=
  ⟨fun hm _ hx _ hy hxy ↦ Real.exp_le_exp.mp (hm hx hy hxy),
   fun hm _ hx _ hy hxy ↦ Real.exp_le_exp.mpr (hm hx hy hxy)⟩
private theorem antitoneOn_exp_iff {f : ℝ → ℝ} {s : Set ℝ} :
    AntitoneOn (fun x ↦ Real.exp (f x)) s ↔ AntitoneOn f s :=
  ⟨fun ha _ hx _ hy hxy ↦ Real.exp_le_exp.mp (ha hx hy hxy),
   fun ha _ hx _ hy hxy ↦ Real.exp_le_exp.mpr (ha hx hy hxy)⟩
/-- Five-way `List.TFAE` characterization of `IsIwAFR w μ`. -/
theorem isIwAFR_tfae {w : ℝ → ℝ} {μ : Measure ℝ}
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) : List.TFAE
      [ IsIwAFR w μ, MonotoneOn (fun x ↦ (-1 / ∫ u in (0 : ℝ)..x, w u) *
          Real.log (weightedSurvivalFun w (hazardRate μ) x)) (Set.Ioi 0),
        IsWeightedStarShaped w (fun x ↦ -Real.log (weightedSurvivalFun w (hazardRate μ) x)),
        AntitoneOn (fun x ↦ (weightedSurvivalFun w (hazardRate μ) x) ^
          (1 / ∫ u in (0 : ℝ)..x, w u)) (Set.Ioi 0),
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x > 0, (weightedSurvivalFun w (hazardRate μ) x) ^
          ((∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u)) ≤
          weightedSurvivalFun w (hazardRate μ) (α * x) ] := by
  obtain ⟨heq1, heq2, heq3⟩ := weightedAFR_tfae_eqs w μ
  tfae_have 1 ↔ 2 := by rw [isIwAFR_iff, heq1]
  tfae_have 1 ↔ 3 := by rw [isIwAFR_iff, isWeightedStarShaped_iff, heq2]
  tfae_have 1 ↔ 4 := by
    rw [isIwAFR_iff, heq3]; exact ⟨fun ha _ hx _ hy hxy ↦ Real.exp_le_exp.mpr (neg_le_neg
      (ha hx hy hxy)), fun hm _ hx _ hy hxy ↦ neg_le_neg_iff.mp (Real.exp_le_exp.mp (hm hx hy hxy))⟩
  tfae_have 3 ↔ 5 := by
    rw [isWeightedStarShaped_iff_forall_mul_le (by rw [weightedSurvivalFun_def, Real.log_exp]; simp)
      hw_pos]; refine forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
    rw [weightedSurvivalFun_def, weightedSurvivalFun_def, Real.log_exp, Real.log_exp,
      ← Real.exp_mul, Real.exp_le_exp]; constructor <;> intro h <;> linarith
  tfae_finish
/-- Five-way `List.TFAE` characterization of `IsDwAFR w μ`. -/
theorem isDwAFR_tfae {w : ℝ → ℝ} {μ : Measure ℝ}
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) : List.TFAE
      [ IsDwAFR w μ, AntitoneOn (fun x ↦ (-1 / ∫ u in (0 : ℝ)..x, w u) *
          Real.log (weightedSurvivalFun w (hazardRate μ) x)) (Set.Ioi 0),
        IsWeightedAntiStarShaped w (fun x ↦ -Real.log (weightedSurvivalFun w (hazardRate μ) x)),
        MonotoneOn (fun x ↦ (weightedSurvivalFun w (hazardRate μ) x) ^
          (1 / ∫ u in (0 : ℝ)..x, w u)) (Set.Ioi 0),
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x > 0, weightedSurvivalFun w (hazardRate μ) (α * x) ≤
          (weightedSurvivalFun w (hazardRate μ) x) ^
            ((∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u)) ] := by
  obtain ⟨heq1, heq2, heq3⟩ := weightedAFR_tfae_eqs w μ
  tfae_have 1 ↔ 2 := by rw [isDwAFR_iff, heq1]
  tfae_have 1 ↔ 3 := by rw [isDwAFR_iff, isWeightedAntiStarShaped_iff, heq2]
  tfae_have 1 ↔ 4 := by
    rw [isDwAFR_iff, heq3]; exact ⟨fun ha _ hx _ hy hxy ↦ Real.exp_le_exp.mpr (neg_le_neg
      (ha hx hy hxy)), fun hm _ hx _ hy hxy ↦ neg_le_neg_iff.mp (Real.exp_le_exp.mp (hm hx hy hxy))⟩
  tfae_have 3 ↔ 5 := by
    rw [isWeightedAntiStarShaped_iff_forall_le_mul
      (by rw [weightedSurvivalFun_def, Real.log_exp]; simp) hw_pos]
    refine forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
    rw [weightedSurvivalFun_def, weightedSurvivalFun_def, Real.log_exp, Real.log_exp,
      ← Real.exp_mul, Real.exp_le_exp]; constructor <;> intro h <;> linarith
  tfae_finish
private theorem weightedGFR_tfae_eqs (w : ℝ → ℝ) (μ : Measure ℝ) :
    ((fun x ↦ (1 / ∫ u in (0 : ℝ)..x, w u) * ∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u))
      = fun x ↦ (∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u)) / ∫ u in (0 : ℝ)..x, w u) ∧
    (weightedGFR w (hazardRate μ) = fun x ↦
      Real.exp ((∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u)) / ∫ u in (0 : ℝ)..x, w u)) :=
  ⟨funext fun _ ↦ by ring, funext fun x ↦ weightedGFR_def _ _ x⟩
/-- Four-way `List.TFAE` characterization of `IsIwGFR w μ`. -/
theorem isIwGFR_tfae {w : ℝ → ℝ} {μ : Measure ℝ}
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) : List.TFAE
      [ IsIwGFR w μ, MonotoneOn (fun x ↦ (1 / ∫ u in (0 : ℝ)..x, w u) *
          ∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u)) (Set.Ioi 0),
        IsWeightedStarShaped w (fun x ↦ ∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u)),
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x > 0, ∫ u in (0 : ℝ)..(α * x), w u * Real.log (hazardRate μ u)
          ≤ ((∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u)) *
            ∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u) ] := by
  obtain ⟨heq, hG⟩ := weightedGFR_tfae_eqs w μ
  tfae_have 1 ↔ 2 := by rw [isIwGFR_iff, heq, hG]; exact monotoneOn_exp_iff
  tfae_have 2 ↔ 3 := by rw [heq, isWeightedStarShaped_iff]
  tfae_have 3 ↔ 4 := isWeightedStarShaped_iff_forall_mul_le (by simp) hw_pos; tfae_finish
/-- Four-way `List.TFAE` characterization of `IsDwGFR w μ`. -/
theorem isDwGFR_tfae {w : ℝ → ℝ} {μ : Measure ℝ}
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) : List.TFAE
      [ IsDwGFR w μ, AntitoneOn (fun x ↦ (1 / ∫ u in (0 : ℝ)..x, w u) *
          ∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u)) (Set.Ioi 0),
        IsWeightedAntiStarShaped w (fun x ↦ ∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u)),
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x > 0,
          ((∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u)) *
            ∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u) ≤
            ∫ u in (0 : ℝ)..(α * x), w u * Real.log (hazardRate μ u) ] := by
  obtain ⟨heq, hG⟩ := weightedGFR_tfae_eqs w μ
  tfae_have 1 ↔ 2 := by rw [isDwGFR_iff, heq, hG]; exact antitoneOn_exp_iff
  tfae_have 2 ↔ 3 := by rw [heq, isWeightedAntiStarShaped_iff]
  tfae_have 3 ↔ 4 := isWeightedAntiStarShaped_iff_forall_le_mul (by simp) hw_pos; tfae_finish

end WeightedStarShaped

/-! ### 6. Closure under independent series systems -/

section SeriesClosure

/-- For any coordinatewise monotone coherent-system survival function `rel : (ι → ℝ) → ℝ`, if
every component `μ i` satisfies `IsIwAFR w (μ i)`, then for `α ∈ [0, 1]` and `x > 0` the system
weighted survival value at `α * x` dominates `rel` applied to the component fractional powers. -/
theorem coherent_weightedSurvivalFun_ge_of_isIwAFR {ι : Type*} {rel : (ι → ℝ) → ℝ}
    (hrel : Monotone rel) {w : ℝ → ℝ} {μ : ι → Measure ℝ}
    (hw_pos : ∀ x > 0, 0 < ∫ u in (0 : ℝ)..x, w u) (hIw : ∀ i, IsIwAFR w (μ i))
    {α x : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : 0 < x) :
    rel (fun i ↦ (weightedSurvivalFun w (hazardRate (μ i)) x) ^
        ((∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u))) ≤
      rel (fun i ↦ weightedSurvivalFun w (hazardRate (μ i)) (α * x)) := by
  refine hrel fun i ↦ ?_
  have h15 : IsIwAFR w (μ i) ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x > 0, (weightedSurvivalFun w (hazardRate (μ i)) x) ^
        ((∫ u in (0 : ℝ)..(α * x), w u) / (∫ u in (0 : ℝ)..x, w u)) ≤
        weightedSurvivalFun w (hazardRate (μ i)) (α * x) :=
    (isIwAFR_tfae (μ := μ i) hw_pos).out 1 5
  exact h15.mp (hIw i) α hα x hx

/-- For a common weight `w`, the weighted arithmetic mean failure rate of a nonempty finite
independent series minimum equals the sum of component weighted arithmetic mean failure rates. -/
theorem weightedAFR_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ} {w : ℝ → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (μ i) P) {x : ℝ} (hx : 0 < x)
    (hS : ∀ i, 0 < survivalFun (μ i) x)
    (hmul_int : ∀ i, IntervalIntegrable (fun u ↦ w u * hazardRate (μ i) u) volume 0 x) :
    weightedAFR w
        (hazardRate (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω)) x =
      ∑ i, weightedAFR w (hazardRate (μ i)) x := by
  have hS_uIcc : ∀ u ∈ Set.uIcc (0 : ℝ) x, ∀ i, 0 < survivalFun (μ i) u := by
    intro u hu i
    rw [Set.uIcc_of_le hx.le] at hu
    exact (hS i).trans_le (antitone_survivalFun (μ i) hu.2)
  have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) x →
      w u * hazardRate (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) u =
        ∑ i, w u * hazardRate (μ i) u := by
    filter_upwards [ae_hazardRate_min_indep hindep hlaw hS_uIcc] with u hu hmem
    rw [hu (Set.uIoc_subset_uIcc hmem), Finset.mul_sum]
  rw [weightedAFR_def, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_finsetSum fun i _ ↦ hmul_int i, Finset.sum_div]
  simp only [weightedAFR_def]

/-- Common-weight `IsIwAFR w` is closed under nonempty finite independent series minima. -/
theorem isIwAFR_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ} {w : ℝ → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hIw : ∀ i, IsIwAFR w (μ i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P)
    (hS : ∀ i, ∀ x > 0, 0 < survivalFun (μ i) x)
    (hmul_int : ∀ i, ∀ x > 0,
      IntervalIntegrable (fun u ↦ w u * hazardRate (μ i) u) volume 0 x) :
    IsIwAFR w (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) := by
  refine isIwAFR_iff.mpr fun x hx y hy hxy ↦ ?_
  rw [weightedAFR_min_indep hindep hlaw hx (fun i ↦ hS i x hx) (fun i ↦ hmul_int i x hx),
    weightedAFR_min_indep hindep hlaw hy (fun i ↦ hS i y hy) (fun i ↦ hmul_int i y hy)]
  exact Finset.sum_le_sum fun i _ ↦ (isIwAFR_iff.mp (hIw i)) hx hy hxy

/-- Common-weight `IsDwAFR w` is closed under nonempty finite independent series minima. -/
theorem isDwAFR_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ} {w : ℝ → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hDw : ∀ i, IsDwAFR w (μ i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P)
    (hS : ∀ i, ∀ x > 0, 0 < survivalFun (μ i) x)
    (hmul_int : ∀ i, ∀ x > 0,
      IntervalIntegrable (fun u ↦ w u * hazardRate (μ i) u) volume 0 x) :
    IsDwAFR w (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) := by
  refine isDwAFR_iff.mpr fun x hx y hy hxy ↦ ?_
  rw [weightedAFR_min_indep hindep hlaw hx (fun i ↦ hS i x hx) (fun i ↦ hmul_int i x hx),
    weightedAFR_min_indep hindep hlaw hy (fun i ↦ hS i y hy) (fun i ↦ hmul_int i y hy)]
  exact Finset.sum_le_sum fun i _ ↦ (isDwAFR_iff.mp (hDw i)) hx hy hxy

end SeriesClosure

end Papers.arxiv_2404_06909
