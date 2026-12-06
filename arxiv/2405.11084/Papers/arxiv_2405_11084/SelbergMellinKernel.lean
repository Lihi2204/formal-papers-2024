module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Contour.Residue.SimplePole

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Selberg Weight, Mellin Inversion Kernel, and Local Residues

This module defines Selberg's piecewise-logarithmic weight and complex Mellin kernel, establishes
their Mellin inversion identity via `mellinInv_mellin_eq`, and computes the local residues of the
Selberg integrand $-(\zeta'/\zeta)(s + w) K_X(w)$ at $w = 0$, $w = 1 - s$, and $w = \rho - s$ for
`arXiv:2405.11084v2`, Lemma 2.6.

## Main declarations

- `Papers.arxiv_2405_11084.selbergWeight`
- `Papers.arxiv_2405_11084.selbergKernel`
- `Papers.arxiv_2405_11084.vertical_integral_selbergKernel_eq`
- `Papers.arxiv_2405_11084.residue_selbergIntegrand_zero`
- `Papers.arxiv_2405_11084.residue_selbergIntegrand_one_sub`
- `Papers.arxiv_2405_11084.residue_selbergIntegrand_zero_point`

## Source correspondence

- `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Lemma 2.6):
  - Weight, Mellin kernel, and pole residues supporting `\label{lem:MV2}`.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2405_11084

/-! ### Section 1: Selberg weight and Mellin inversion kernel -/

/-- Selberg's piecewise-logarithmic weight
`(max 0 (log (X ^ 2 / n)) - max 0 (log (X / n))) / log X`. -/
@[expose] noncomputable def selbergWeight (X : ℝ) (n : ℕ) : ℝ :=
  (max 0 (Real.log (X ^ 2 / (n : ℝ))) - max 0 (Real.log (X / (n : ℝ)))) / Real.log X

lemma selbergWeight_def (X : ℝ) (n : ℕ) :
    selbergWeight X n =
      (max 0 (Real.log (X ^ 2 / (n : ℝ))) - max 0 (Real.log (X / (n : ℝ)))) / Real.log X :=
  rfl

lemma selbergWeight_nonneg {X : ℝ} (hX : 1 < X) (n : ℕ) :
    0 ≤ selbergWeight X n := by
  unfold selbergWeight
  refine div_nonneg (sub_nonneg.mpr ?_) (Real.log_pos hX).le
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle : X / (n : ℝ) ≤ X ^ 2 / (n : ℝ) := by
      have : X ≤ X ^ 2 := by nlinarith
      gcongr
    exact max_le_max_left 0 (Real.log_le_log (div_pos (by linarith) hn_pos) hle)

lemma selbergWeight_le_one {X : ℝ} (hX : 1 < X) {n : ℕ} (hn : 1 ≤ n) :
    selbergWeight X n ≤ 1 := by
  unfold selbergWeight
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_one hlogX]
  have hdiff : Real.log (X ^ 2 / (n : ℝ)) - Real.log (X / (n : ℝ)) = Real.log X := by
    rw [Real.log_div (by positivity) hn_pos.ne', Real.log_div (by positivity) hn_pos.ne',
      Real.log_pow]
    push_cast; ring
  rcases le_total 0 (Real.log (X / (n : ℝ))) with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith), hdiff]
  · rw [max_eq_left h1, sub_zero]; exact max_le hlogX.le (by linarith)

lemma selbergWeight_eq_zero_of_sq_le {X : ℝ} (hX : 1 < X) {n : ℕ} (hn : X ^ 2 ≤ (n : ℝ)) :
    selbergWeight X n = 0 := by
  unfold selbergWeight
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have h1 : Real.log (X ^ 2 / (n : ℝ)) ≤ 0 :=
    Real.log_nonpos (div_nonneg (by positivity) hn_pos.le) ((div_le_one hn_pos).mpr hn)
  have h2 : Real.log (X / (n : ℝ)) ≤ 0 :=
    Real.log_nonpos (div_nonneg (by positivity) hn_pos.le) ((div_le_one hn_pos).mpr (by nlinarith))
  rw [max_eq_left h1, max_eq_left h2, sub_self, zero_div]

private lemma neg_log_le_rpow {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r) (_hr1 : r ≤ 1) :
    -Real.log r ≤ (2 / α) * r ^ (-(α / 2)) := by
  have hpow_pos : 0 < r ^ (-(α / 2)) := Real.rpow_pos_of_pos hr0 _
  have h1 : (α / 2) * (-Real.log r) = Real.log (r ^ (-(α / 2))) := by
    rw [Real.log_rpow hr0]; ring
  have h2 : Real.log (r ^ (-(α / 2))) ≤ r ^ (-(α / 2)) := by
    linarith [Real.log_le_sub_one_of_pos hpow_pos]
  have h3 := mul_le_mul_of_nonneg_left (h1 ▸ h2) (show 0 ≤ 2 / α by positivity)
  have hcancel : (2 / α) * ((α / 2) * (-Real.log r)) = -Real.log r := by field_simp [hα.ne']
  linarith

private lemma continuousAt_ofReal_neg_log {r : ℝ} (hr : r ≠ 0) :
    ContinuousAt (fun x : ℝ ↦ (-Real.log x : ℂ)) r :=
  (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hr)).neg

/-- Compactly supported logarithmic weight `r ↦ if r ≤ 1 then -log r else 0` whose Mellin
transform is `s ↦ 1 / s ^ 2`. -/
private noncomputable def logTruncWeight (r : ℝ) : ℂ :=
  if r ≤ 1 then (-Real.log r : ℂ) else 0

private lemma mellin_logTruncWeight {s : ℂ} (hs : 0 < s.re) :
    mellin logTruncWeight s = 1 / s ^ 2 := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; simp at hs
  change ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) • logTruncWeight r = 1 / s ^ 2
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hint_ioc : IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) • logTruncWeight r)
      (Set.Ioc 0 1) := by
    have hdom : IntegrableOn (fun r : ℝ ↦ r ^ (s.re / 2 - 1) * (2 / s.re)) (Set.Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1).mul_const _
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) • logTruncWeight r)
          (Set.Ioo 0 1) := by
        refine ContinuousOn.congr
          (f := fun r : ℝ ↦ (r : ℂ) ^ (s - 1) * (-Real.log r : ℂ)) ?_
          (fun r hr ↦ by simp [logTruncWeight, hr.2.le])
        intro r hr
        exact ((Complex.continuousAt_ofReal_cpow_const r (s - 1) (Or.inr hr.1.ne')).mul
          (continuousAt_ofReal_neg_log hr.1.ne')).continuousWithinAt
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [logTruncWeight, hr.2, ↓reduceIte, smul_eq_mul, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hr.1]
      have hre : (s - 1).re = s.re - 1 := by simp
      rw [hre, abs_of_nonpos (Real.log_nonpos hr.1.le hr.2)]
      calc r ^ (s.re - 1) * -Real.log r
          ≤ r ^ (s.re - 1) * ((2 / s.re) * r ^ (-(s.re / 2))) :=
              mul_le_mul_of_nonneg_left (neg_log_le_rpow hs hr.1 hr.2) (Real.rpow_nonneg hr.1.le _)
        _ = (r ^ (s.re - 1) * r ^ (-(s.re / 2))) * (2 / s.re) := by ring
        _ = r ^ (s.re / 2 - 1) * (2 / s.re) := by
            rw [← Real.rpow_add hr.1]; congr 2; ring
  have hint_ioi : IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) • logTruncWeight r)
      (Set.Ioi 1) :=
    integrableOn_zero.congr_fun (fun r hr ↦ by simp [logTruncWeight, not_le.mpr hr])
      measurableSet_Ioi
  have hzero_ioi : ∫ r in Set.Ioi (1 : ℝ), (r : ℂ) ^ (s - 1) • logTruncWeight r = 0 := by
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp [logTruncWeight, not_le.mpr hr]
  rw [hsplit, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint_ioc hint_ioi, hzero_ioi, add_zero, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ r in (0 : ℝ)..1, (r : ℂ) ^ (s - 1) • logTruncWeight r =
      ∫ r in (0 : ℝ)..1, (r : ℂ) ^ (s - 1) * (-Real.log r : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ r : ℝ, r ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with r hr hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem; simp [logTruncWeight, hmem.2]
  rw [hcongr]
  let G : ℝ → ℂ := fun r ↦ (r : ℂ) ^ s * (-(Real.log r : ℂ) / s + 1 / s ^ 2)
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G ((r : ℂ) ^ (s - 1) * (-Real.log r : ℂ)) r := by
    intro r hr
    have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ s) ((r : ℂ) ^ (s - 1) * s) r := by
      have hd_log : HasDerivAt (fun x : ℝ ↦ Complex.log (x : ℂ)) ((1 / (r : ℂ)) * 1) r := by
        have hc := (HasDerivAt.clog (hasDerivAt_id (r : ℂ))
          (Complex.ofReal_mem_slitPlane.mpr hr.1)).comp r Complex.ofRealCLM.hasDerivAt
        simpa [Function.comp_def] using hc
      have hd := (hd_log.mul_const s).cexp
      have heq : (fun x : ℝ ↦ Complex.exp (Complex.log (x : ℂ) * s)) =ᶠ[𝓝 r]
          fun x : ℝ ↦ (x : ℂ) ^ s := by
        filter_upwards [Ioi_mem_nhds hr.1] with x hx
        exact (Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne') s).symm
      refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
      have hpow_sub : (r : ℂ) ^ (s - 1) = (r : ℂ) ^ s * (r : ℂ)⁻¹ := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ hr_ne, Complex.cpow_neg_one]
      rw [hpow_sub, Complex.cpow_def_of_ne_zero hr_ne s]
      field_simp [hr_ne]
    have h2 : HasDerivAt (fun x : ℝ ↦ -(Real.log x : ℂ) / s + 1 / s ^ 2)
        (-(1 / (r : ℂ)) / s) r := by
      have hlog : HasDerivAt (fun x : ℝ ↦ (Real.log x : ℂ)) (1 / (r : ℂ)) r := by
        simpa using (Real.hasDerivAt_log hr.1.ne').ofReal_comp
      simpa using (hlog.neg.div_const s).add_const (1 / s ^ 2)
    convert h1.mul h2 using 1
    have hpow_sub : (r : ℂ) ^ (s - 1) = (r : ℂ) ^ s * (r : ℂ)⁻¹ := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hr_ne, Complex.cpow_neg_one]
    rw [hpow_sub]; field_simp [hs0, hr_ne]; ring
  have htend0 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun r : ℝ ↦ r ^ (s.re / 2) * (2 / s.re / ‖s‖ + 1 / ‖s‖ ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hexp : Tendsto (fun r : ℝ ↦ Real.exp (Real.log r * (s.re / 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Real.tendsto_log_nhdsGT_zero.atBot_mul_const (by linarith : 0 < s.re / 2))
      have h0' : Tendsto (fun r : ℝ ↦ r ^ (s.re / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine hexp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact (Real.rpow_def_of_pos hr _).symm
      convert h0'.mul_const (2 / s.re / ‖s‖ + 1 / ‖s‖ ^ 2) using 2; simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    dsimp only [G]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr.1]
    have hlog : |Real.log r| ≤ (2 / s.re) * r ^ (-(s.re / 2)) := by
      rw [abs_of_nonpos (Real.log_nonpos hr.1.le hr.2.le)]; exact neg_log_le_rpow hs hr.1 hr.2.le
    have hbr : ‖-(Real.log r : ℂ) / s + 1 / s ^ 2‖ ≤
        (2 / s.re / ‖s‖ + 1 / ‖s‖ ^ 2) * r ^ (-(s.re / 2)) := by
      have hr_le1 : 1 ≤ r ^ (-(s.re / 2)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (by linarith)
      have hterm2 : 1 / ‖s‖ ^ 2 ≤ (1 / ‖s‖ ^ 2) * r ^ (-(s.re / 2)) :=
        le_mul_of_one_le_right (by positivity) hr_le1
      calc ‖-(Real.log r : ℂ) / s + 1 / s ^ 2‖
          ≤ ‖-(Real.log r : ℂ) / s‖ + ‖1 / s ^ 2‖ := norm_add_le _ _
        _ = |Real.log r| / ‖s‖ + 1 / ‖s‖ ^ 2 := by simp
        _ ≤ ((2 / s.re) * r ^ (-(s.re / 2))) / ‖s‖ + (1 / ‖s‖ ^ 2) * r ^ (-(s.re / 2)) := by
            gcongr
        _ = (2 / s.re / ‖s‖ + 1 / ‖s‖ ^ 2) * r ^ (-(s.re / 2)) := by ring
    calc r ^ s.re * ‖-(Real.log r : ℂ) / s + 1 / s ^ 2‖
        ≤ r ^ s.re * ((2 / s.re / ‖s‖ + 1 / ‖s‖ ^ 2) * r ^ (-(s.re / 2))) :=
          mul_le_mul_of_nonneg_left hbr (Real.rpow_nonneg hr.1.le _)
      _ = (r ^ s.re * r ^ (-(s.re / 2))) * (2 / s.re / ‖s‖ + 1 / ‖s‖ ^ 2) := by ring
      _ = r ^ (s.re / 2) * (2 / s.re / ‖s‖ + 1 / ‖s‖ ^ 2) := by
          rw [← Real.rpow_add hr.1]; congr 2; ring
  have htend1 : Tendsto G (𝓝[<] (1 : ℝ)) (𝓝 (1 / s ^ 2)) := by
    have hcont : ContinuousAt G 1 := by
      dsimp only [G]
      have h1 := Complex.continuousAt_ofReal_cpow_const 1 s (Or.inr one_ne_zero)
      have hlg : ContinuousAt (fun x : ℝ ↦ (Real.log x : ℂ)) 1 :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log one_ne_zero)
      exact h1.mul ((hlg.neg.div_const s).add continuousAt_const)
    have hG1 : G 1 = 1 / s ^ 2 := by simp [G]
    rw [← hG1]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint_ab := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hint_ioc.congr_fun (fun r hr ↦ by simp [logTruncWeight, hr.2]) measurableSet_Ioc))
    htend0 htend1
  simpa using hint_ab

private lemma mellinConvergent_logTruncWeight :
    MellinConvergent logTruncWeight (2 : ℂ) := by
  rw [MellinConvergent, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, MeasureTheory.integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_const (hs := by simp) (C := (1 : ℝ))).mono' ?_ ?_
    · have hcont : ContinuousOn (fun r : ℝ ↦ (r : ℂ) ^ ((2 : ℂ) - 1) • logTruncWeight r)
          (Set.Ioo 0 1) := by
        refine ContinuousOn.congr
          (f := fun r : ℝ ↦ (r : ℂ) ^ ((2 : ℂ) - 1) * (-Real.log r : ℂ)) ?_
          (fun r hr ↦ by simp [logTruncWeight, hr.2.le])
        intro r hr
        exact ((Complex.continuousAt_ofReal_cpow_const r ((2 : ℂ) - 1) (Or.inr hr.1.ne')).mul
          (continuousAt_ofReal_neg_log hr.1.ne')).continuousWithinAt
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [logTruncWeight, hr.2, ↓reduceIte, smul_eq_mul, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hr.1]
      have hre1 : ((2 : ℂ) - 1).re = 1 := by norm_num
      rw [hre1, Real.rpow_one, abs_of_nonpos (Real.log_nonpos hr.1.le hr.2)]
      have hlog : -Real.log r ≤ r⁻¹ := by
        rw [← Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hr.1)]
      calc r * -Real.log r ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left hlog hr.1.le
        _ = 1 := mul_inv_cancel₀ hr.1.ne'
  · exact integrableOn_zero.congr_fun
      (fun r hr ↦ by simp [logTruncWeight, not_le.mpr (Set.mem_Ioi.mp hr)]) measurableSet_Ioi

private lemma mellinInv_inv_sq_eq_max_log {y : ℝ} (hy : 0 < y) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ v : ℝ, (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) / ((2 : ℂ) + (v : ℂ) * I) ^ 2 =
      ((max 0 (Real.log y) : ℝ) : ℂ) := by
  have heq : mellinInv 2 (fun s ↦ 1 / s ^ 2) y⁻¹ =
      mellinInv 2 (mellin logTruncWeight) y⁻¹ := by
    unfold mellinInv; congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [mellin_logTruncWeight (by simp)]
  have hVI : VerticalIntegrable (mellin logTruncWeight) 2 := by
    have hbase : Integrable (fun v : ℝ ↦ (1 : ℝ) / (1 + v ^ 2)) := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq
    refine hbase.mono' ?_ (Eventually.of_forall fun v ↦ ?_)
    · have hcont : Continuous (fun v : ℝ ↦ 1 / ((2 : ℂ) + (v : ℂ) * I) ^ 2) :=
        continuous_const.div ((by fun_prop : Continuous fun v : ℝ ↦
          (2 : ℂ) + (v : ℂ) * I).pow 2) fun v ↦
          pow_ne_zero 2 fun h0 ↦ by have := congrArg Complex.re h0; simp at this
      exact hcont.aestronglyMeasurable.congr
        (Eventually.of_forall fun v ↦ (mellin_logTruncWeight (by simp)).symm)
    · rw [mellin_logTruncWeight (by simp), one_div, norm_inv, norm_pow, one_div]
      have hsq : 1 + v ^ 2 ≤ ‖(2 : ℂ) + (v : ℂ) * I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; nlinarith
      exact inv_anti₀ (by positivity) hsq
  have hcont_at : ContinuousAt logTruncWeight y⁻¹ := by
    rcases lt_trichotomy y⁻¹ 1 with hlt | heq1 | hgt
    · refine (continuousAt_ofReal_neg_log (inv_pos.mpr hy).ne').congr ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with r hr; simp [logTruncWeight, hr.le]
    · rw [heq1, continuousAt_iff]
      intro ε hε
      set δ : ℝ := min (1 / 2) (1 - Real.exp (-ε))
      have hδ_pos : 0 < δ := lt_min (by norm_num)
        (by linarith [Real.exp_lt_one_iff.mpr (show -ε < 0 by linarith)])
      refine ⟨δ, hδ_pos, fun r hr ↦ ?_⟩
      simp only [logTruncWeight, le_refl, ↓reduceIte, Real.log_one, neg_zero, ofReal_zero,
        dist_zero_right]
      split_ifs with hr1
      · have hr_gt : 1 - δ < r := by linarith [abs_lt.mp hr]
        have hr_pos : 0 < r := by linarith [min_le_left (1 / 2 : ℝ) (1 - Real.exp (-ε))]
        have hexp_lt : Real.exp (-ε) < r := by
          linarith [min_le_right (1 / 2 : ℝ) (1 - Real.exp (-ε))]
        have hlog_gt : -ε < Real.log r := by
          simpa using Real.log_lt_log (Real.exp_pos (-ε)) hexp_lt
        simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (Real.log_nonpos hr_pos.le hr1)]
        linarith
      · simpa using hε
    · refine (continuousAt_const (x := y⁻¹) (y := (0 : ℂ))).congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with r hr; simp [logTruncWeight, not_le.mpr hr]
  have hinv := mellinInv_mellin_eq 2 logTruncWeight (inv_pos.mpr hy)
    mellinConvergent_logTruncWeight hVI hcont_at
  rw [← heq] at hinv; unfold mellinInv at hinv
  rw [Complex.real_smul, one_div] at hinv
  have hcongr : (∫ v : ℝ, ((y⁻¹ : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (v : ℂ) * I)) •
        (1 / (((2 : ℝ) : ℂ) + (v : ℂ) * I) ^ 2)) =
      ∫ v : ℝ, (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) / ((2 : ℂ) + (v : ℂ) * I) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [smul_eq_mul, Complex.ofReal_ofNat, Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    split_ifs with harg
    · exfalso; rw [Complex.arg_ofReal_of_nonneg hy.le] at harg; linarith [Real.pi_pos]
    · rw [Complex.cpow_neg, inv_inv]; ring
  rw [hcongr, Complex.ofReal_inv] at hinv
  rw [hinv]; unfold logTruncWeight
  rcases le_or_gt 1 y with h1 | h1
  · have hinv_le : y⁻¹ ≤ 1 := (inv_le_one₀ hy).mpr h1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hinv_le h)]
    rw [Real.log_inv, Complex.ofReal_neg, neg_neg, max_eq_right (Real.log_nonneg h1)]
  · have hinv_gt : ¬ (y⁻¹ ≤ 1) := not_le.mpr ((one_lt_inv₀ hy).mpr h1)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hinv_gt),
      max_eq_left (Real.log_nonpos hy.le h1.le), ofReal_zero]

/-- Selberg's complex kernel `((X ^ w - X ^ (2 * w)) / (w ^ 2 * log X))`. -/
@[expose] noncomputable def selbergKernel (X : ℝ) (w : ℂ) : ℂ :=
  ((X : ℂ) ^ w - (X : ℂ) ^ (2 * w)) / (w ^ 2 * (Real.log X : ℂ))

lemma selbergKernel_def (X : ℝ) (w : ℂ) :
    selbergKernel X w =
      ((X : ℂ) ^ w - (X : ℂ) ^ (2 * w)) / (w ^ 2 * (Real.log X : ℂ)) :=
  rfl

lemma continuousAt_selbergKernel {X : ℝ} (hX : 1 < X) {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt (selbergKernel X) w := by
  unfold selbergKernel
  have hX_ne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hlogX_ne : (Real.log X : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hX).ne'
  have hnum : Continuous (fun z : ℂ ↦ (X : ℂ) ^ z - (X : ℂ) ^ (2 * z)) :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ)) (Or.inl hX_ne)).continuous.sub
      (Differentiable.const_cpow (differentiable_const (2 : ℂ) |>.mul differentiable_id)
        (Or.inl hX_ne)).continuous
  exact hnum.continuousAt.div ((continuousAt_id.pow 2).mul continuousAt_const)
    (mul_ne_zero (pow_ne_zero 2 hw) hlogX_ne)

lemma vertical_integral_selbergKernel_eq {X : ℝ} (hX : 1 < X) {n : ℕ} (hn : 1 ≤ n) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ v : ℝ, (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) *
        selbergKernel X ((2 : ℂ) + (v : ℂ) * I) =
      -(selbergWeight X n : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_ne : (Real.log X : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hX).ne'
  have hsplit_fn : ∀ v : ℝ,
      (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) * selbergKernel X ((2 : ℂ) + (v : ℂ) * I) =
      -(Real.log X : ℂ)⁻¹ *
        (((X ^ 2 / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) / ((2 : ℂ) + (v : ℂ) * I) ^ 2 -
         ((X / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) / ((2 : ℂ) + (v : ℂ) * I) ^ 2) := by
    intro v
    set w : ℂ := (2 : ℂ) + (v : ℂ) * I
    have hw0 : w ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [w] at this
    have h1 : (n : ℂ) ^ (-w) * (X : ℂ) ^ w = ((X / (n : ℝ) : ℝ) : ℂ) ^ w := by
      rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hX_pos.le hn_pos.le,
        Complex.ofReal_natCast, Complex.cpow_neg]; ring
    have h2 : (n : ℂ) ^ (-w) * (X : ℂ) ^ (2 * w) = ((X ^ 2 / (n : ℝ) : ℝ) : ℂ) ^ w := by
      have hX2 : (X : ℂ) ^ (2 * w) = ((X ^ 2 : ℝ) : ℂ) ^ w := by
        rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hX_pos.ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
          ← Complex.ofReal_log hX_pos.le, ← Complex.ofReal_log (by positivity), Real.log_pow]
        push_cast; ring_nf
      rw [hX2, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) hn_pos.le,
        Complex.ofReal_natCast, Complex.cpow_neg]; ring
    unfold selbergKernel
    calc (n : ℂ) ^ (-w) * (((X : ℂ) ^ w - (X : ℂ) ^ (2 * w)) / (w ^ 2 * (Real.log X : ℂ)))
        = -(Real.log X : ℂ)⁻¹ *
            (((n : ℂ) ^ (-w) * (X : ℂ) ^ (2 * w)) / w ^ 2 -
             ((n : ℂ) ^ (-w) * (X : ℂ) ^ w) / w ^ 2) := by
          field_simp [hlogX_ne, hw0]; ring
      _ = _ := by rw [h1, h2]
  have hint_y : ∀ y : ℝ, 0 < y →
      Integrable (fun v : ℝ ↦ (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) / ((2 : ℂ) + (v : ℂ) * I) ^ 2) := by
    intro y hy
    have hbase : Integrable (fun v : ℝ ↦ y ^ (2 : ℝ) / (1 + v ^ 2)) := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (y ^ (2 : ℝ))
    refine hbase.mono' ?_ (Eventually.of_forall fun v ↦ ?_)
    · have hcont_line : Continuous (fun v : ℝ ↦ (2 : ℂ) + (v : ℂ) * I) := by fun_prop
      have hcont_num : Continuous (fun v : ℝ ↦ (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)) :=
        ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hy.ne'))).continuous).comp hcont_line
      exact (hcont_num.div (hcont_line.pow 2) fun v ↦
        pow_ne_zero 2 fun h0 ↦ by have := congrArg Complex.re h0; simp at this).aestronglyMeasurable
    · rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      have hre2 : ((2 : ℂ) + (v : ℂ) * I).re = 2 := by simp
      have hsq : 1 + v ^ 2 ≤ ‖(2 : ℂ) + (v : ℂ) * I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; nlinarith
      rw [hre2]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  simp_rw [hsplit_fn]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (hint_y _ (div_pos (by positivity) hn_pos))
      (hint_y _ (div_pos hX_pos hn_pos))]
  have h1 := mellinInv_inv_sq_eq_max_log (div_pos hX_pos hn_pos)
  have h2 := mellinInv_inv_sq_eq_max_log (div_pos (pow_pos hX_pos 2) hn_pos)
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hmul1 : ∫ v : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
      ((2 : ℂ) + (v : ℂ) * I) ^ 2 =
      ((2 * Real.pi : ℝ) : ℂ) * ((max 0 (Real.log (X / (n : ℝ))) : ℝ) : ℂ) := by
    have h1' := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) h1
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at h1'
    exact h1'
  have hmul2 : ∫ v : ℝ, ((X ^ 2 / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
      ((2 : ℂ) + (v : ℂ) * I) ^ 2 =
      ((2 * Real.pi : ℝ) : ℂ) * ((max 0 (Real.log (X ^ 2 / (n : ℝ))) : ℝ) : ℂ) := by
    have h2' := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) h2
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at h2'
    exact h2'
  rw [hmul1, hmul2, selbergWeight]; push_cast
  field_simp [hlogX_ne, Real.pi_ne_zero]

/-! ### Section 2: Meromorphicity and residues of the Selberg integrand -/

lemma meromorphicAt_riemannZeta' (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz; exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt).congr hgerm.symm

lemma meromorphicAt_logDeriv_riemannZeta' (s : ℂ) :
    MeromorphicAt (logDeriv riemannZeta) s := by
  have hm := meromorphicAt_riemannZeta' s
  have hlog : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z := by
    ext z; exact logDeriv_apply riemannZeta z
  rw [hlog]; exact hm.deriv.div hm

lemma meromorphicAt_selbergIntegrand {X : ℝ} (hX : 1 < X) (s w : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ -logDeriv riemannZeta (s + z) * selbergKernel X z) w := by
  have hX_ne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hld : MeromorphicAt (fun z : ℂ ↦ -logDeriv riemannZeta (s + z)) w :=
    ((meromorphicAt_logDeriv_riemannZeta' (s + w)).comp_analyticAt
      (analyticAt_const.add analyticAt_id)).neg
  have hnum : AnalyticAt ℂ (fun z : ℂ ↦ (X : ℂ) ^ z - (X : ℂ) ^ (2 * z)) w :=
    ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ)) (Or.inl hX_ne)).analyticAt w).sub
      ((Differentiable.const_cpow (differentiable_const (2 : ℂ) |>.mul differentiable_id)
        (Or.inl hX_ne)).analyticAt w)
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 * (Real.log X : ℂ)) w :=
    (analyticAt_id.pow 2).mul analyticAt_const
  exact hld.mul (hnum.meromorphicAt.div hden.meromorphicAt)

lemma analyticAt_logDeriv_shift {f : ℂ → ℂ} {s w : ℂ} (hf : AnalyticAt ℂ f (s + w)) :
    AnalyticAt ℂ (fun z : ℂ ↦ f (s + z)) w := by
  have hcomp : AnalyticAt ℂ (f ∘ fun z : ℂ ↦ s + z) w :=
    hf.comp (analyticAt_const.add analyticAt_id)
  exact hcomp

lemma residue_selbergIntegrand_zero {X : ℝ} (hX : 1 < X) {s : ℂ} (hs1 : s ≠ 1)
    (hζs : riemannZeta s ≠ 0) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta (s + z) * selbergKernel X z) 0 =
      logDeriv riemannZeta s := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_selbergIntegrand hX s 0) ?_
  have hX_pos : (0 : ℝ) < X := by linarith
  have hX_ne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX_pos.ne'
  have hlogX_ne : (Real.log X : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hX).ne'
  have hld_cont : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta (s + z)) 0 := by
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) s :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hζs
    exact (analyticAt_logDeriv_shift (w := 0) (by simpa using hlog_an)).neg.continuousAt
  let φ : ℂ → ℂ := fun z ↦ (X : ℂ) ^ z - (X : ℂ) ^ (2 * z)
  have hφ_deriv : HasDerivAt φ (-(Real.log X : ℂ)) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (X : ℂ) ^ z)
        ((X : ℂ) ^ (0 : ℂ) * Complex.log (X : ℂ) * 1) 0 :=
      HasDerivAt.const_cpow (hasDerivAt_id (0 : ℂ)) (Or.inl hX_ne)
    have h2 : HasDerivAt (fun z : ℂ ↦ (X : ℂ) ^ (2 * z))
        ((X : ℂ) ^ (2 * (0 : ℂ)) * Complex.log (X : ℂ) * (2 * 1)) 0 :=
      HasDerivAt.const_cpow ((hasDerivAt_id (0 : ℂ)).const_mul 2) (Or.inl hX_ne)
    have hsub := h1.sub h2
    simp only [Complex.cpow_zero, mul_zero, one_mul, ← Complex.ofReal_log hX_pos.le] at hsub
    convert hsub using 1; ring
  have hslope : Tendsto (fun z : ℂ ↦ (φ z - φ 0) / (z - 0)) (𝓝[≠] 0) (𝓝 (-(Real.log X : ℂ))) := by
    have h1 : Tendsto (fun z : ℂ ↦ slope φ 0 z) (𝓝[≠] 0) (𝓝 (-(Real.log X : ℂ))) :=
      hφ_deriv.tendsto_slope
    simpa only [slope_def_field] using h1
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hlim : Tendsto
      (fun z : ℂ ↦ (-logDeriv riemannZeta (s + z)) *
        (((φ z - φ 0) / (z - 0)) / (Real.log X : ℂ)))
      (𝓝[≠] 0) (𝓝 (logDeriv riemannZeta s)) := by
    have h1 := (hld_cont.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hslope.div_const (Real.log X : ℂ))
    have hval : (-logDeriv riemannZeta (s + 0)) * (-(Real.log X : ℂ) / (Real.log X : ℂ)) =
        logDeriv riemannZeta s := by
      rw [add_zero, neg_div, div_self hlogX_ne]; ring
    rwa [hval] at h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [sub_zero, hφ0, selbergKernel, φ]
  field_simp [hz, hlogX_ne]

lemma residue_selbergIntegrand_one_sub {X : ℝ} (hX : 1 < X) {s : ℂ} (hs1 : s ≠ 1) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta (s + z) * selbergKernel X z)
      (1 - s) = selbergKernel X (1 - s) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_selbergIntegrand hX s (1 - s)) ?_
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hlog1 : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 :=
    AnalyticAt.logDeriv (RiemannZeta.analyticAt_riemannZeta₁ 1)
      (by rw [riemannZeta₁_one]; exact one_ne_zero)
  have hld_lim : Tendsto (fun z : ℂ ↦ (z - (1 - s)) * (-logDeriv riemannZeta (s + z)))
      (𝓝[≠] (1 - s)) (𝓝 1) := by
    have hcont : ContinuousAt
        (fun z : ℂ ↦ 1 - (s + z - 1) * logDeriv riemannZeta₁ (s + z)) (1 - s) := by
      have hcomp := analyticAt_logDeriv_shift (s := s) (w := 1 - s) (by simpa using hlog1)
      exact continuousAt_const.sub
        (((continuousAt_const.add continuousAt_id).sub continuousAt_const).mul hcomp.continuousAt)
    have hlim' : Tendsto
        (fun z : ℂ ↦ 1 - (s + z - 1) * logDeriv riemannZeta₁ (s + z))
        (𝓝[≠] (1 - s)) (𝓝 1) := by
      have h : Tendsto (fun z : ℂ ↦ 1 - (s + z - 1) * logDeriv riemannZeta₁ (s + z))
          (𝓝[≠] (1 - s)) (𝓝 (1 - (s + (1 - s) - 1) * logDeriv riemannZeta₁ (s + (1 - s)))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h
    refine hlim'.congr' ?_
    have hmap : Tendsto (fun z : ℂ ↦ s + z) (𝓝[≠] (1 - s)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun z : ℂ ↦ s + z) (𝓝[≠] (1 - s)) (𝓝 (s + (1 - s))) :=
          ((continuousAt_const (y := s)).add continuousAt_id (x := 1 - s)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({1 - s}ᶜ : Set ℂ)))
        simpa [add_sub_cancel] using h
      · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1 - s) h
        rw [Set.mem_singleton_iff] at h; exact hz (by linear_combination h)
    have hne0 : ∀ᶠ w in 𝓝[≠] (1 : ℂ), riemannZeta₁ w ≠ 0 :=
      riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hmap hne0] with z (hz : z ≠ 1 - s) hζ₁
    have hsz1 : s + z ≠ 1 := fun h ↦ hz (by linear_combination h)
    have hsub1 : s + z - 1 ≠ 0 := sub_ne_zero.mpr hsz1
    have hlog_eq : logDeriv riemannZeta (s + z) =
        -(s + z - 1)⁻¹ + logDeriv riemannZeta₁ (s + z) := by
      have hgerm : riemannZeta =ᶠ[𝓝 (s + z)] (fun w : ℂ ↦ (w - 1)⁻¹) * riemannZeta₁ := by
        filter_upwards [eventually_ne_nhds hsz1] with w hw
        exact riemannZeta_eq_inv_sub_mul hw
      have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1)⁻¹) (s + z) :=
        (differentiableAt_id.sub (differentiableAt_const 1)).inv hsub1
      have hd2 : DifferentiableAt ℂ riemannZeta₁ (s + z) :=
        (RiemannZeta.analyticAt_riemannZeta₁ (s + z)).differentiableAt
      have hld_congr : logDeriv riemannZeta (s + z) =
          logDeriv ((fun w : ℂ ↦ (w - 1)⁻¹) * riemannZeta₁) (s + z) := by
        rw [logDeriv_apply, logDeriv_apply, hgerm.deriv_eq, hgerm.eq_of_nhds]
      rw [hld_congr,
        logDeriv_mul (s + z) (inv_ne_zero hsub1 : (s + z - 1)⁻¹ ≠ 0) hζ₁ hd1 hd2]
      simp [logDeriv_apply, hsub1]; field_simp [hsub1]
    rw [hlog_eq, show z - (1 - s) = s + z - 1 by ring]
    field_simp [hsub1]; ring
  simpa only [mul_assoc, one_mul] using
    hld_lim.mul ((continuousAt_selbergKernel hX h1s_ne).tendsto.mono_left nhdsWithin_le_nhds)

lemma residue_selbergIntegrand_zero_point {X : ℝ} (hX : 1 < X) {s ρ : ℂ}
    (hρs : ρ ≠ s) (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta (s + z) * selbergKernel X z)
      (ρ - s) = -(RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_selbergIntegrand hX s (ρ - s)) ?_
  have hρs_ne : ρ - s ≠ 0 := sub_ne_zero.mpr hρs
  have hord : meromorphicOrderAt riemannZeta ρ =
      ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hinv_an.meromorphicAt
        (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicAt]
    have hinv0 : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) ρ = 0 := by
      rw [hinv_an.meromorphicOrderAt_eq,
        hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))]
      rfl
    rw [hinv0, zero_add, RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta' ρ) hord
  have hlogg_an : AnalyticAt ℂ (logDeriv g) ρ :=
    AnalyticAt.logDeriv hg_an hg_ne
  have hld_lim : Tendsto (fun z : ℂ ↦ (z - (ρ - s)) * (-logDeriv riemannZeta (s + z)))
      (𝓝[≠] (ρ - s)) (𝓝 (-(RiemannZeta.zetaZeroOrder ρ : ℂ))) := by
    have hcomp := analyticAt_logDeriv_shift (s := s) (w := ρ - s) (by simpa using hlogg_an)
    have hcont : ContinuousAt
        (fun z : ℂ ↦ -((RiemannZeta.zetaZeroOrder ρ : ℂ) + (s + z - ρ) * logDeriv g (s + z)))
        (ρ - s) :=
      (continuousAt_const.add (((continuousAt_const.add continuousAt_id).sub continuousAt_const).mul
        hcomp.continuousAt)).neg
    have hlim' : Tendsto
        (fun z : ℂ ↦ -((RiemannZeta.zetaZeroOrder ρ : ℂ) + (s + z - ρ) * logDeriv g (s + z)))
        (𝓝[≠] (ρ - s)) (𝓝 (-(RiemannZeta.zetaZeroOrder ρ : ℂ))) := by
      have h : Tendsto
          (fun z : ℂ ↦ -((RiemannZeta.zetaZeroOrder ρ : ℂ) + (s + z - ρ) * logDeriv g (s + z)))
          (𝓝[≠] (ρ - s))
          (𝓝 (-((RiemannZeta.zetaZeroOrder ρ : ℂ) +
            (s + (ρ - s) - ρ) * logDeriv g (s + (ρ - s))))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa [add_sub_cancel_left] using h
    refine hlim'.congr' ?_
    have hmap : Tendsto (fun z : ℂ ↦ s + z) (𝓝[≠] (ρ - s)) (𝓝[≠] ρ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun z : ℂ ↦ s + z) (𝓝[≠] (ρ - s)) (𝓝 (s + (ρ - s))) :=
          ((continuousAt_const (y := s)).add continuousAt_id (x := ρ - s)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({ρ - s}ᶜ : Set ℂ)))
        simpa [add_sub_cancel] using h
      · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ρ - s) h
        exact hz (by linear_combination Set.mem_singleton_iff.mp h)
    filter_upwards [self_mem_nhdsWithin, hmap hgerm] with z (hz : z ≠ ρ - s) hgz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hgz
    have hsubρ : s + z - ρ ≠ 0 := fun h ↦ hz (by linear_combination h)
    have hgz' : logDeriv riemannZeta (s + z) =
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (s + z - ρ)⁻¹ + logDeriv g (s + z) := by
      simpa only [Int.cast_natCast] using hgz
    rw [hgz', show z - (ρ - s) = s + z - ρ by ring]
    field_simp [hsubρ]
  simpa only [mul_assoc] using
    hld_lim.mul ((continuousAt_selbergKernel hX hρs_ne).tendsto.mono_left nhdsWithin_le_nhds)

end Papers.arxiv_2405_11084
