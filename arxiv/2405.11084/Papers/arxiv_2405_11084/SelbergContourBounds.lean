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

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2405_11084.SelbergMellinKernel

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Papers.arxiv_2405_11084.ConditionalZetaBounds
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Contour Segment and Zero-Tail Estimates for Selberg's Identity

This module establishes the right vertical-line Mellin evaluation and tail bound, the distant
non-trivial zero tail estimate under `RiemannHypothesis`, and the left vertical-line, horizontal
segment, and $w = 1 - s$ pole bounds for the Selberg integrand $-(\zeta'/\zeta)(s + w) K_X(w)$
used in `arXiv:2405.11084v2`, Lemma 2.6.

## Main declarations

- `Papers.arxiv_2405_11084.selberg_right_vertical`
- `Papers.arxiv_2405_11084.selberg_zero_tail_bound`
- `Papers.arxiv_2405_11084.selberg_left_and_hor_bounds`

## Source correspondence

- `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Lemma 2.6):
  - Contour segment and zero-tail bounds supporting `\label{lem:MV2}`.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2405_11084

/-- Integrability of `v ↦ Real.log (|v| + 2) / (1 + v ^ 2)` on `ℝ`. -/
private lemma integrable_log_add_two_div_one_add_sq :
    Integrable (fun v : ℝ ↦ Real.log (|v| + 2) / (1 + v ^ 2)) := by
  have h1 : Integrable (fun v : ℝ ↦ 16 * (1 + |v|) ^ (-(3 / 2 : ℝ))) := by
    have hioi1 : IntegrableOn (fun v : ℝ ↦ (1 + |v|) ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
        zero_lt_one).mono' ?_ ?_
      · exact (((continuous_const.add continuous_abs).rpow_const
          fun v ↦ Or.inl (by dsimp; linarith [abs_nonneg v])).aestronglyMeasurable).restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 1 < v)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact Real.rpow_le_rpow_of_nonpos (by linarith)
          (by linarith [abs_of_pos (zero_lt_one.trans hv)]) (by norm_num)
    have hiic1 : IntegrableOn (fun v : ℝ ↦ (1 + |v|) ^ (-(3 / 2 : ℝ))) (Set.Iic (-1)) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
      have hneg := hioi1.comp_neg
      rw [IntegrableOn, Set.neg_Ioi] at hneg
      have hneg' : IntegrableOn (fun v : ℝ ↦ (1 + |(-v)|) ^ (-(3 / 2 : ℝ))) (Set.Iio (-1)) := hneg
      exact hneg'.congr_fun (fun v _ ↦ by simp [abs_neg]) measurableSet_Iio
    have hicc : IntegrableOn (fun v : ℝ ↦ (1 + |v|) ^ (-(3 / 2 : ℝ))) (Set.Icc (-1) 1) := by
      refine ContinuousOn.integrableOn_Icc ?_
      exact ((continuous_const.add continuous_abs).continuousOn).rpow_const
        fun v _ ↦ Or.inl (by dsimp; linarith [abs_nonneg v])
    have huniv : (Set.univ : Set ℝ) = Set.Iic (-1) ∪ (Set.Icc (-1) 1 ∪ Set.Ioi 1) := by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ioi,
        true_iff]
      rcases le_or_gt x (-1) with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt x 1 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1.le, h2⟩)
        · exact Or.inr (Or.inr h2)
    have hwhole : Integrable (fun v : ℝ ↦ (1 + |v|) ^ (-(3 / 2 : ℝ))) := by
      rw [← integrableOn_univ, huniv]
      exact hiic1.union (hicc.union hioi1)
    exact hwhole.const_mul 16
  refine h1.mono' ?_ (Eventually.of_forall fun v ↦ ?_)
  · exact ((Real.measurable_log.comp (by fun_prop)).div (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (Real.log_nonneg (by linarith [abs_nonneg v])) (by positivity))]
    have hlog : Real.log (|v| + 2) ≤ 4 * (1 + |v|) ^ (1 / 2 : ℝ) := by
      have hu_pos : 0 < 2 * (1 + |v|) ^ (1 / 2 : ℝ) := by positivity
      have hle_sq : |v| + 2 ≤ (2 * (1 + |v|) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + |v|) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num; nlinarith [abs_nonneg v]
      calc Real.log (|v| + 2) ≤ Real.log ((2 * (1 + |v|) ^ (1 / 2 : ℝ)) ^ 2) :=
            Real.log_le_log (by positivity) hle_sq
        _ = 2 * Real.log (2 * (1 + |v|) ^ (1 / 2 : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (2 * (1 + |v|) ^ (1 / 2 : ℝ)) := by
            gcongr; linarith [Real.log_le_sub_one_of_pos hu_pos]
        _ = 4 * (1 + |v|) ^ (1 / 2 : ℝ) := by ring
    have hden : (1 + |v|) ^ (2 : ℝ) / 4 ≤ 1 + v ^ 2 := by
      have h2 : (1 + |v|) ^ (2 : ℝ) = (1 + |v|) * (1 + |v|) := by norm_num; ring
      rw [h2]; nlinarith [sq_abs v, abs_nonneg v]
    calc Real.log (|v| + 2) / (1 + v ^ 2)
        ≤ (4 * (1 + |v|) ^ (1 / 2 : ℝ)) / ((1 + |v|) ^ (2 : ℝ) / 4) :=
          div_le_div₀ (by positivity) hlog (by positivity) hden
      _ = 16 * ((1 + |v|) ^ (1 / 2 : ℝ) * ((1 + |v|) ^ (2 : ℝ))⁻¹) := by ring
      _ = 16 * ((1 + |v|) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (-(2 : ℝ))) := by
          rw [Real.rpow_neg (by positivity)]
      _ = 16 * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring

/-- Uniform bound on `‖logDeriv riemannZeta z‖` in the half-plane `2 ≤ z.re`. -/
private lemma norm_logDeriv_riemannZeta_re2_le {z : ℂ} (hz : 2 ≤ z.re) :
    ‖logDeriv riemannZeta z‖ ≤ ∑' n : ℕ, Λ n / (n : ℝ) ^ (2 : ℝ) := by
  have hz1 : 1 < z.re := by linarith
  rw [logDeriv_apply, ← norm_neg, ← neg_div]
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1
  change ∑' n : ℕ, LSeries.term (fun k ↦ (Λ k : ℂ)) z n =
    -deriv riemannZeta z / riemannZeta z at hL
  rw [← hL]
  have hsumm_base := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)).norm
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) z n‖ ≤ Λ n / (n : ℝ) ^ (2 : ℝ) := by
    intro n
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        (Real.rpow_le_rpow_of_exponent_le
          (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)) hz)
  have hsumm_re2 : Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ (2 : ℝ)) := by
    refine hsumm_base.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn <;>
      simp [*, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hsumm : Summable (fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (Λ k : ℂ)) z n‖) :=
    hsumm_re2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  exact (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_tsum hterm_le hsumm_re2)

/-- Right vertical line integral identity and tail bound for `selbergKernel` on `Re w = 2`. -/
lemma selberg_right_vertical {X : ℝ} (hX1 : 1 < X) (s : ℂ) (hs : 1 / 2 < s.re) :
    let C_re2 : ℝ := ∑' n : ℕ, Λ n / (n : ℝ) ^ (2 : ℝ)
    Integrable (fun v : ℝ ↦
      -logDeriv riemannZeta (s + ((2 : ℂ) + (v : ℂ) * I)) *
        selbergKernel X ((2 : ℂ) + (v : ℂ) * I)) ∧
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ v : ℝ, (-logDeriv riemannZeta (s + ((2 : ℂ) + (v : ℂ) * I)) *
        selbergKernel X ((2 : ℂ) + (v : ℂ) * I)) =
      -(∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
        (Λ n : ℂ) * (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s)) ∧
    ∀ {T' : ℝ}, 0 < T' →
      (2 * Real.pi)⁻¹ *
        ‖(∫ v : ℝ, (-logDeriv riemannZeta (s + ((2 : ℂ) + (v : ℂ) * I)) *
            selbergKernel X ((2 : ℂ) + (v : ℂ) * I))) -
          ∫ v : ℝ in (-T')..T', (-logDeriv riemannZeta (s + ((2 : ℂ) + (v : ℂ) * I)) *
            selbergKernel X ((2 : ℂ) + (v : ℂ) * I))‖ ≤
        (C_re2 * ((X ^ 2 + X ^ 4) / Real.log X)) / (Real.pi * T') := by
  dsimp only
  set C_re2 : ℝ := ∑' n : ℕ, Λ n / (n : ℝ) ^ (2 : ℝ)
  have hC_re2_nn : 0 ≤ C_re2 := tsum_nonneg fun _ ↦ by positivity
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  let F : ℂ → ℂ := fun w ↦ -logDeriv riemannZeta (s + w) * selbergKernel X w
  have hker_right_bd : ∀ v : ℝ,
      ‖selbergKernel X ((2 : ℂ) + (v : ℂ) * I)‖ ≤
        ((X ^ 2 + X ^ 4) / Real.log X) / (1 + v ^ 2) := by
    intro v
    set w : ℂ := (2 : ℂ) + (v : ℂ) * I
    have hnum : ‖(X : ℂ) ^ w - (X : ℂ) ^ (2 * w)‖ ≤ X ^ 2 + X ^ 4 := by
      calc ‖(X : ℂ) ^ w - (X : ℂ) ^ (2 * w)‖
          ≤ ‖(X : ℂ) ^ w‖ + ‖(X : ℂ) ^ (2 * w)‖ := norm_sub_le _ _
        _ = X ^ (2 : ℝ) + X ^ (4 : ℝ) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
              Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
            have h1 : w.re = 2 := by simp [w]
            have h2 : (2 * w).re = 4 := by simp [w]; norm_num
            rw [h1, h2]
        _ = X ^ 2 + X ^ 4 := by norm_cast
    have hden : (1 + v ^ 2) * Real.log X ≤ ‖w ^ 2 * (Real.log X : ℂ)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogX_pos]
      have hsq : 1 + v ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]; simp [w, Complex.normSq_apply]; nlinarith
      exact mul_le_mul_of_nonneg_right hsq hlogX_pos.le
    rw [selbergKernel_def, norm_div]
    calc _ ≤ (X ^ 2 + X ^ 4) / ((1 + v ^ 2) * Real.log X) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = ((X ^ 2 + X ^ 4) / Real.log X) / (1 + v ^ 2) := by field_simp
  have hker_cont : Continuous (fun v : ℝ ↦ selbergKernel X ((2 : ℂ) + (v : ℂ) * I)) := by
    rw [continuous_iff_continuousAt]; intro v
    exact (continuousAt_selbergKernel hX1 (fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this)).comp
      (by fun_prop : Continuous fun v : ℝ ↦ (2 : ℂ) + (v : ℂ) * I).continuousAt
  have hF_right_cont : Continuous (fun v : ℝ ↦ F ((2 : ℂ) + (v : ℂ) * I)) := by
    have hline : Continuous (fun v : ℝ ↦ s + ((2 : ℂ) + (v : ℂ) * I)) := by fun_prop
    have hld_cont : Continuous (fun v : ℝ ↦
        -logDeriv riemannZeta (s + ((2 : ℂ) + (v : ℂ) * I))) := by
      rw [continuous_iff_continuousAt]; intro v
      set z := s + ((2 : ℂ) + (v : ℂ) * I)
      have hz_re : 2 < z.re := by simp [z]; linarith
      have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz_re; linarith
      have hζz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
      exact ContinuousAt.comp
        (g := fun w ↦ -logDeriv riemannZeta w)
        (f := fun v : ℝ ↦ s + ((2 : ℂ) + (v : ℂ) * I))
        (AnalyticAt.logDeriv
          (analyticOn_riemannZeta z hz1) hζz).neg.continuousAt
        (hline.continuousAt)
    exact hld_cont.mul hker_cont
  have hF_int_right : Integrable (fun v : ℝ ↦ F ((2 : ℂ) + (v : ℂ) * I)) := by
    have hbase : Integrable (fun v : ℝ ↦
        (C_re2 * ((X ^ 2 + X ^ 4) / Real.log X)) / (1 + v ^ 2)) := by
      have h := integrable_inv_one_add_sq.const_mul (C_re2 * ((X ^ 2 + X ^ 4) / Real.log X))
      simpa only [div_eq_mul_inv] using h
    refine hbase.mono' hF_right_cont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    dsimp only [F]; rw [norm_mul, norm_neg]
    have hre : (s + ((2 : ℂ) + (v : ℂ) * I)).re = s.re + 2 := by simp
    calc _ ≤ C_re2 * (((X ^ 2 + X ^ 4) / Real.log X) / (1 + v ^ 2)) :=
          mul_le_mul (norm_logDeriv_riemannZeta_re2_le (by linarith)) (hker_right_bd v)
            (norm_nonneg _) hC_re2_nn
      _ = (C_re2 * ((X ^ 2 + X ^ 4) / Real.log X)) / (1 + v ^ 2) := by ring
  refine ⟨hF_int_right, ?_, ?_⟩
  · have hterm_eq : ∀ v : ℝ,
        F ((2 : ℂ) + (v : ℂ) * I) =
          ∑' n : ℕ, LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((2 : ℂ) + (v : ℂ) * I)) n *
            selbergKernel X ((2 : ℂ) + (v : ℂ) * I) := by
      intro v
      set z := s + ((2 : ℂ) + (v : ℂ) * I)
      have hz1 : 1 < z.re := by simp [z]; linarith
      have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1
      have hld : -logDeriv riemannZeta z = LSeries (fun k ↦ (Λ k : ℂ)) z := by
        rw [logDeriv_apply, ← neg_div]; exact hL.symm
      dsimp only [F]; rw [hld]
      exact ((ArithmeticFunction.LSeriesSummable_vonMangoldt hz1).tsum_mul_right _).symm
    dsimp only [F] at hterm_eq; simp_rw [hterm_eq]
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable
        (fun v : ℝ ↦ LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((2 : ℂ) + (v : ℂ) * I)) n *
          selbergKernel X ((2 : ℂ) + (v : ℂ) * I)) volume := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using aestronglyMeasurable_const
      · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hline : Continuous (fun v : ℝ ↦ s + ((2 : ℂ) + (v : ℂ) * I)) := by fun_prop
        have hterm_cont : Continuous (fun v : ℝ ↦
            LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((2 : ℂ) + (v : ℂ) * I)) n) := by
          simp only [LSeries.term_of_ne_zero hn]
          refine continuous_const.div (hline.const_cpow (Or.inl hn0)) fun v ↦ ?_
          exact fun h ↦ hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
        exact (hterm_cont.mul hker_cont).aestronglyMeasurable
    have hlint_ne_top :
        ∑' n : ℕ, ∫⁻ v : ℝ,
          ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((2 : ℂ) + (v : ℂ) * I)) n *
            selbergKernel X ((2 : ℂ) + (v : ℂ) * I)‖ₑ ≠ ⊤ := by
      set M_k : ℝ := (X ^ 2 + X ^ 4) / Real.log X
      have hMk_nn : 0 ≤ M_k := by positivity
      have hstep : ∀ n : ℕ,
          (∫⁻ v : ℝ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((2 : ℂ) + (v : ℂ) * I)) n *
            selbergKernel X ((2 : ℂ) + (v : ℂ) * I)‖ₑ) ≤
          ENNReal.ofReal ((Λ n / (n : ℝ) ^ (2 : ℝ)) * M_k) *
            ∫⁻ v : ℝ, ENNReal.ofReal ((1 + v ^ 2)⁻¹) := by
        intro n
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono fun v ↦ ?_
        have hpos1 : 0 ≤ (Λ n / (n : ℝ) ^ (2 : ℝ)) * M_k := by positivity
        have hpos2 : 0 ≤ (1 + v ^ 2)⁻¹ := by positivity
        rw [← ENNReal.ofReal_mul hpos1, ← ofReal_norm,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpos1 hpos2)]
        rw [norm_mul, LSeries.norm_term_eq]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hre_ge2 : (2 : ℝ) ≤ (s + ((2 : ℂ) + (v : ℂ) * I)).re := by simp; linarith
          have hpow_le : Λ n / (n : ℝ) ^ (s + ((2 : ℂ) + (v : ℂ) * I)).re ≤
              Λ n / (n : ℝ) ^ (2 : ℝ) :=
            div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
              (Real.rpow_le_rpow_of_exponent_le
                (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)) hre_ge2)
          calc _ ≤ (Λ n / (n : ℝ) ^ (2 : ℝ)) * (M_k / (1 + v ^ 2)) :=
                mul_le_mul hpow_le (hker_right_bd v) (norm_nonneg _) (by positivity)
            _ = (Λ n / (n : ℝ) ^ (2 : ℝ)) * M_k * (1 + v ^ 2)⁻¹ := by ring
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_lt_top ?_ ?_
      · have hsumm_c : Summable (fun n : ℕ ↦ (Λ n / (n : ℝ) ^ (2 : ℝ)) * M_k) := by
          have hb := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)).norm
          refine (hb.mul_right M_k).congr fun n ↦ ?_
          rw [LSeries.norm_term_eq]
          rcases eq_or_ne n 0 with rfl | hn <;>
            simp [*, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_c]
        exact ENNReal.ofReal_lt_top
      · exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)).mp
          integrable_inv_one_add_sq.hasFiniteIntegral
    rw [MeasureTheory.integral_tsum hmeas hlint_ne_top, ← tsum_mul_left]
    have hterm_val : ∀ n : ℕ,
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ v : ℝ, LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((2 : ℂ) + (v : ℂ) * I)) n *
            selbergKernel X ((2 : ℂ) + (v : ℂ) * I) =
        -((Λ n : ℂ) * (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hcongr : ∫ v : ℝ,
            LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((2 : ℂ) + (v : ℂ) * I)) n *
              selbergKernel X ((2 : ℂ) + (v : ℂ) * I) =
            ((Λ n : ℂ) * (n : ℂ) ^ (-s)) *
              ∫ v : ℝ, (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) *
                selbergKernel X ((2 : ℂ) + (v : ℂ) * I) := by
          rw [← MeasureTheory.integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          simp only [LSeries.term_of_ne_zero hn]
          rw [Complex.cpow_add _ _ hn0, Complex.cpow_neg, Complex.cpow_neg]
          field_simp [hn0]
        rw [hcongr, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ)⁻¹ : ℂ), mul_assoc,
          vertical_integral_selbergKernel_eq hX1 (Nat.pos_of_ne_zero hn)]
        ring
    simp_rw [hterm_val]
    rw [tsum_neg, neg_inj]
    refine tsum_eq_sum fun n hn ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hgt : ⌊X ^ 2⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and, not_le] at hn
        exact hn (Nat.pos_of_ne_zero hn0)
      have hsq_le : X ^ 2 ≤ (n : ℝ) := (Nat.floor_lt (by positivity)).mp hgt |>.le
      rw [selbergWeight_eq_zero_of_sq_le hX1 hsq_le]; simp
  · intro T' hT'_pos
    have hdiff_eq : (∫ v : ℝ, F ((2 : ℂ) + (v : ℂ) * I)) -
        ∫ v : ℝ in (-T')..T', F ((2 : ℂ) + (v : ℂ) * I) =
        ∫ v in (Set.Iic (-T') ∪ Set.Ioi T'), F ((2 : ℂ) + (v : ℂ) * I) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hcompl : (Set.Ioc (-T') T')ᶜ = Set.Iic (-T') ∪ Set.Ioi T' := Set.compl_Ioc
      rw [← hcompl, ← MeasureTheory.integral_add_compl measurableSet_Ioc hF_int_right]
      ring
    rw [hdiff_eq]
    set M_r : ℝ := C_re2 * ((X ^ 2 + X ^ 4) / Real.log X)
    have hM_r_nn : 0 ≤ M_r := by positivity
    have hpos_ioi : IntegrableOn (fun v : ℝ ↦ v ^ (-(2 : ℝ))) (Set.Ioi T') :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT'_pos
    have hneg_iic : IntegrableOn (fun v : ℝ ↦ (-v) ^ (-(2 : ℝ))) (Set.Iic (-T')) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
      have hpre : Neg.neg ⁻¹' Set.Ioi T' = Set.Iio (-T') := by ext x; simp
      rw [← hpre]; exact hpos_ioi.comp_neg
    have hdom_tail : IntegrableOn (fun v : ℝ ↦ M_r / (1 + v ^ 2))
        (Set.Iic (-T') ∪ Set.Ioi T') :=
      (integrable_inv_one_add_sq.const_mul M_r).integrableOn.congr_fun
        (fun v _ ↦ by dsimp; ring) (measurableSet_Iic.union measurableSet_Ioi)
    have hdom_iic : IntegrableOn (fun v : ℝ ↦ M_r / (1 + v ^ 2)) (Set.Iic (-T')) :=
      hdom_tail.mono_set Set.subset_union_left
    have hdom_ioi : IntegrableOn (fun v : ℝ ↦ M_r / (1 + v ^ 2)) (Set.Ioi T') :=
      hdom_tail.mono_set Set.subset_union_right
    have hpt_tail : ∀ v : ℝ, ‖F ((2 : ℂ) + (v : ℂ) * I)‖ ≤ M_r / (1 + v ^ 2) := by
      intro v; dsimp only [F]; rw [norm_mul, norm_neg]
      calc _ ≤ C_re2 * (((X ^ 2 + X ^ 4) / Real.log X) / (1 + v ^ 2)) :=
            mul_le_mul (norm_logDeriv_riemannZeta_re2_le (by simp; linarith)) (hker_right_bd v)
              (norm_nonneg _) hC_re2_nn
        _ = M_r / (1 + v ^ 2) := by dsimp [M_r]; ring
    have hle1 : ‖∫ v in (Set.Iic (-T') ∪ Set.Ioi T'), F ((2 : ℂ) + (v : ℂ) * I)‖ ≤
        M_r * (∫ v in Set.Ioi T', v ^ (-(2 : ℝ))) +
        M_r * (∫ v in Set.Iic (-T'), (-v) ^ (-(2 : ℝ))) := by
      calc _ ≤ ∫ v in (Set.Iic (-T') ∪ Set.Ioi T'), ‖F ((2 : ℂ) + (v : ℂ) * I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ v in (Set.Iic (-T') ∪ Set.Ioi T'), M_r / (1 + v ^ 2) :=
            MeasureTheory.setIntegral_mono_on (hF_int_right.norm.integrableOn) hdom_tail
              (measurableSet_Iic.union measurableSet_Ioi) (fun v _ ↦ hpt_tail v)
        _ = (∫ v in Set.Iic (-T'), M_r / (1 + v ^ 2)) +
              ∫ v in Set.Ioi T', M_r / (1 + v ^ 2) :=
            MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi (by linarith : -T' ≤ T'))
              measurableSet_Ioi hdom_iic hdom_ioi
        _ ≤ (∫ v in Set.Iic (-T'), M_r * (-v) ^ (-(2 : ℝ))) +
              ∫ v in Set.Ioi T', M_r * v ^ (-(2 : ℝ)) := by
            refine add_le_add
              (MeasureTheory.setIntegral_mono_on hdom_iic (hneg_iic.const_mul M_r)
                measurableSet_Iic fun v hv ↦ ?_)
              (MeasureTheory.setIntegral_mono_on hdom_ioi (hpos_ioi.const_mul M_r)
                measurableSet_Ioi fun v hv ↦ ?_)
            · have hv_pos : 0 < -v := by linarith [Set.mem_Iic.mp hv]
              have h2 : (-v) ^ (2 : ℝ) = (-v) ^ (2 : ℕ) := Real.rpow_natCast _ 2
              calc M_r / (1 + v ^ 2) ≤ M_r / ((-v) ^ (2 : ℝ)) := by
                    gcongr; rw [h2]; nlinarith
                _ = M_r * (-v) ^ (-(2 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg hv_pos.le]
            · have hv_pos : 0 < v := hT'_pos.trans (Set.mem_Ioi.mp hv)
              have h2 : v ^ (2 : ℝ) = v ^ (2 : ℕ) := Real.rpow_natCast _ 2
              calc M_r / (1 + v ^ 2) ≤ M_r / (v ^ (2 : ℝ)) := by gcongr; rw [h2]; nlinarith
                _ = M_r * v ^ (-(2 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg hv_pos.le]
        _ = M_r * (∫ v in Set.Ioi T', v ^ (-(2 : ℝ))) +
              M_r * (∫ v in Set.Iic (-T'), (-v) ^ (-(2 : ℝ))) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; ring
    have hpos_int : ∫ v in Set.Ioi T', v ^ (-(2 : ℝ)) = T'⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT'_pos]
      have : -(2 : ℝ) + 1 = -1 := by norm_num
      rw [this, Real.rpow_neg_one]; field_simp
    have hneg_int : ∫ v in Set.Iic (-T'), (-v) ^ (-(2 : ℝ)) = T'⁻¹ := by
      rw [← integral_comp_neg_Ioi (c := T') (f := fun v : ℝ ↦ (-v) ^ (-(2 : ℝ)))]
      simpa using hpos_int
    rw [hpos_int, hneg_int] at hle1
    calc (2 * Real.pi)⁻¹ * ‖∫ v in (Set.Iic (-T') ∪ Set.Ioi T'), F ((2 : ℂ) + (v : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ * (M_r * T'⁻¹ + M_r * T'⁻¹) := by gcongr
      _ = M_r / (Real.pi * T') := by field_simp [Real.pi_ne_zero, hT'_pos.ne']; ring

/-- Tail bound for zeros with `1 ≤ |ρ.im - t| < T'` in Selberg's explicit identity. -/
lemma selberg_zero_tail_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ (σ t X T' : ℝ), 1 / 2 < σ → σ ≤ 2 → 10 ≤ |t| → 2 ≤ X → 2 ≤ T' →
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      let S_box : Finset ℂ :=
        (RiemannZeta.zetaZerosInBox 0 (T' + |t| + 1)).filter (fun ρ ↦ |ρ.im - t| < T')
      let S_near : Finset ℂ :=
        (RiemannZeta.zetaZerosInBox 0 (|t| + 1)).filter (fun ρ ↦ |ρ.im - t| < 1)
      ‖∑ ρ ∈ S_box \ S_near,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)‖ ≤
        C * (Real.log |t| / Real.log X) := by
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  have hsumm_p : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set C_p : ℝ := ∑' k : ℕ, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hC_p_nn : 0 ≤ C_p := tsum_nonneg fun _ ↦ by positivity
  refine ⟨32 * C_cnt * C_p + 1, by positivity, fun σ t X T' hσlo hσhi ht hX hT' ↦ ?_⟩
  dsimp only
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set S_box : Finset ℂ :=
    (RiemannZeta.zetaZerosInBox 0 (T' + |t| + 1)).filter (fun ρ ↦ |ρ.im - t| < T')
  set S_near : Finset ℂ :=
    (RiemannZeta.zetaZerosInBox 0 (|t| + 1)).filter (fun ρ ↦ |ρ.im - t| < 1)
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogt_ge2 : 2 ≤ Real.log |t| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hρ_props : ∀ ρ ∈ S_box \ S_near,
      ρ.re = 1 / 2 ∧ 1 ≤ |ρ.im - t| ∧ |ρ.im - t| < T' ∧
      ‖selbergKernel X (ρ - s)‖ ≤ 2 / ((ρ.im - t) ^ 2 * Real.log X) := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    obtain ⟨hρZ, him_lt⟩ := Finset.mem_filter.mp hρ.1
    obtain ⟨hζρ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρZ
    have hρ_half : ρ.re = 1 / 2 := by
      have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
        rintro ⟨n, hρ_eq⟩; have := congrArg Complex.re hρ_eq; simp at this
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
      exact hRH ρ hζρ htriv hρ1
    have him_ge : (1 : ℝ) ≤ |ρ.im - t| := by
      by_contra hlt; push Not at hlt
      have him_le : |ρ.im| ≤ |t| + 1 := by
        calc |ρ.im| = |(ρ.im - t) + t| := by ring_nf
          _ ≤ |ρ.im - t| + |t| := abs_add_le _ _
          _ ≤ |t| + 1 := by linarith
      exact hρ.2 (Finset.mem_filter.mpr
        ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζρ, hlo, hhi, him_le⟩, hlt⟩)
    refine ⟨hρ_half, him_ge, him_lt, ?_⟩
    rw [selbergKernel_def, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlogX_pos]
    have hnum : ‖(X : ℂ) ^ (ρ - s) - (X : ℂ) ^ (2 * (ρ - s))‖ ≤ 2 := by
      have hre1 : (ρ - s).re = 1 / 2 - σ := by simp [s, hρ_half]
      have hre2 : (2 * (ρ - s)).re = 2 * (1 / 2 - σ) := by simp [s, hρ_half]
      calc _ ≤ ‖(X : ℂ) ^ (ρ - s)‖ + ‖(X : ℂ) ^ (2 * (ρ - s))‖ := norm_sub_le _ _
        _ = X ^ (1 / 2 - σ) + X ^ (2 * (1 / 2 - σ)) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
              Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre1, hre2]
        _ ≤ X ^ (0 : ℝ) + X ^ (0 : ℝ) := by gcongr <;> linarith
        _ = 2 := by rw [Real.rpow_zero]; norm_num
    have hden : (ρ.im - t) ^ 2 * Real.log X ≤ ‖ρ - s‖ ^ 2 * Real.log X := by
      have him : |(ρ - s).im| = |ρ.im - t| := by simp [s]
      have h1 : |ρ.im - t| ≤ ‖ρ - s‖ := him ▸ Complex.abs_im_le_norm (ρ - s)
      have hsq : (ρ.im - t) ^ 2 ≤ ‖ρ - s‖ ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (norm_nonneg (ρ - s))]; exact h1
      gcongr
    have hden_pos : 0 < (ρ.im - t) ^ 2 * Real.log X := by
      rw [← sq_abs (ρ.im - t)]; positivity
    exact div_le_div₀ (by positivity) hnum hden_pos hden
  set K : ℕ := ⌈T'⌉₊ + 1
  have hpart : S_box \ S_near =
      (Finset.Icc 1 K).biUnion (fun k ↦ (S_box \ S_near).filter (fun ρ ↦ ⌊|ρ.im - t|⌋₊ = k)) := by
    ext ρ
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨fun hρ ↦ ?_, fun ⟨_, _, hρ, _⟩ ↦ hρ⟩
    obtain ⟨_, hge1, hltT, _⟩ := hρ_props ρ hρ
    refine ⟨⌊|ρ.im - t|⌋₊, ⟨Nat.le_floor (by exact_mod_cast hge1), ?_⟩, hρ, rfl⟩
    have hfl : (⌊|ρ.im - t|⌋₊ : ℝ) ≤ |ρ.im - t| := Nat.floor_le (abs_nonneg _)
    have hcl : T' ≤ (⌈T'⌉₊ : ℝ) := Nat.le_ceil T'
    exact Nat.cast_le.mp (show (⌊|ρ.im - t|⌋₊ : ℝ) ≤ (K : ℝ) by push_cast [K]; linarith)
  have hshell : ∀ k ∈ Finset.Icc 1 K,
      ∑ ρ ∈ (S_box \ S_near).filter (fun ρ ↦ ⌊|ρ.im - t|⌋₊ = k),
        ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)‖ ≤
      (4 * C_cnt * Real.log (|t| + (k : ℝ) + 4)) / ((k : ℝ) ^ 2 * Real.log X) := by
    intro k hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    set B_pos := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t + k + 1 / 2 : ℝ) : ℂ) * I) 4
    set B_neg := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t - k - 1 / 2 : ℝ) : ℂ) * I) 4
    have hsub : (S_box \ S_near).filter (fun ρ ↦ ⌊|ρ.im - t|⌋₊ = k) ⊆ B_pos ∪ B_neg := by
      intro ρ hρ
      obtain ⟨hρ_diff, hfl⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hρ_half, _, _, _⟩ := hρ_props ρ hρ_diff
      obtain ⟨hρZ, _⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hρ_diff).1
      obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρZ
      have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
      have hζ₁ : riemannZeta₁ ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζρ
      have hfl_lo : (k : ℝ) ≤ |ρ.im - t| := hfl ▸ Nat.floor_le (abs_nonneg _)
      have hfl_hi : |ρ.im - t| < (k : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one _
      rw [Finset.mem_union, RiemannZeta.mem_zetaZerosInClosedBall,
        RiemannZeta.mem_zetaZerosInClosedBall, mem_closedBall, mem_closedBall,
        dist_eq_norm, dist_eq_norm]
      rcases le_or_gt 0 (ρ.im - t) with hnn | hneg
      · left; refine ⟨?_, hζ₁⟩
        rw [abs_of_nonneg hnn] at hfl_lo hfl_hi
        have hre : |(ρ - ((2 : ℂ) + ((t + k + 1 / 2 : ℝ) : ℂ) * I)).re| = 3 / 2 := by
          simp [hρ_half]; norm_num
        have him : |(ρ - ((2 : ℂ) + ((t + k + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re,
            I_im, mul_one, zero_add, add_zero]
          rw [abs_le]; constructor <;> linarith
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
      · right; refine ⟨?_, hζ₁⟩
        rw [abs_of_neg hneg] at hfl_lo hfl_hi
        have hre : |(ρ - ((2 : ℂ) + ((t - k - 1 / 2 : ℝ) : ℂ) * I)).re| = 3 / 2 := by
          simp [hρ_half]; norm_num
        have him : |(ρ - ((2 : ℂ) + ((t - k - 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re,
            I_im, mul_one, zero_add, add_zero]
          rw [abs_le]; constructor <;> linarith
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    calc ∑ ρ ∈ (S_box \ S_near).filter (fun ρ ↦ ⌊|ρ.im - t|⌋₊ = k),
            ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)‖
        ≤ ∑ ρ ∈ (S_box \ S_near).filter (fun ρ ↦ ⌊|ρ.im - t|⌋₊ = k),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * (2 / ((k : ℝ) ^ 2 * Real.log X)) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          obtain ⟨hρ_diff, hfl⟩ := Finset.mem_filter.mp hρ
          obtain ⟨_, _, _, hker⟩ := hρ_props ρ hρ_diff
          have hfl_lo : (k : ℝ) ≤ |ρ.im - t| := hfl ▸ Nat.floor_le (abs_nonneg _)
          have hsq : (k : ℝ) ^ 2 ≤ (ρ.im - t) ^ 2 := by
            refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact hfl_lo
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hker.trans (by gcongr)) (Nat.cast_nonneg _)
      _ ≤ (∑ ρ ∈ B_pos ∪ B_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ)) *
            (2 / ((k : ℝ) ^ 2 * Real.log X)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _)
            (by positivity)
      _ ≤ (C_cnt * Real.log (|t + k + 1 / 2| + 2) + C_cnt * Real.log (|t - k - 1 / 2| + 2)) *
            (2 / ((k : ℝ) ^ 2 * Real.log X)) := by
          have h1 : (∑ ρ ∈ B_pos ∪ B_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ)) ≤
              (∑ ρ ∈ B_pos, (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
              (∑ ρ ∈ B_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ)) := by
            have h := Finset.sum_union_inter (s₁ := B_pos) (s₂ := B_neg)
              (f := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ))
            have hnn : 0 ≤ ∑ ρ ∈ B_pos ∩ B_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
              Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
            linarith
          have h2 : (∑ ρ ∈ B_pos, (RiemannZeta.zetaZeroOrder ρ : ℝ)) ≤
              C_cnt * Real.log (|t + k + 1 / 2| + 2) := by
            exact_mod_cast hcnt (t + k + 1 / 2)
          have h3 : (∑ ρ ∈ B_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ)) ≤
              C_cnt * Real.log (|t - k - 1 / 2| + 2) := by
            exact_mod_cast hcnt (t - k - 1 / 2)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (2 * C_cnt * Real.log (|t| + (k : ℝ) + 4)) * (2 / ((k : ℝ) ^ 2 * Real.log X)) := by
          have hb1 : |t + k + 1 / 2| + 2 ≤ |t| + (k : ℝ) + 4 := by
            have h1 := abs_add_le (t + (k : ℝ)) (1 / 2 : ℝ)
            have h2 := abs_add_le t (k : ℝ)
            have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
            have hh_abs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
            linarith
          have hb2 : |t - k - 1 / 2| + 2 ≤ |t| + (k : ℝ) + 4 := by
            have h1 : |t - (k : ℝ) - 1 / 2| ≤ |t - (k : ℝ)| + |(-1 / 2 : ℝ)| :=
              calc |t - (k : ℝ) - 1 / 2| = |(t - (k : ℝ)) + (-1 / 2 : ℝ)| := by ring_nf
                _ ≤ |t - (k : ℝ)| + |(-1 / 2 : ℝ)| := abs_add_le _ _
            have h2 : |t - (k : ℝ)| ≤ |t| + |(-(k : ℝ))| :=
              calc |t - (k : ℝ)| = |t + (-(k : ℝ))| := by ring_nf
                _ ≤ |t| + |(-(k : ℝ))| := abs_add_le _ _
            have hk_abs : |(-(k : ℝ))| = (k : ℝ) := by
              rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
            have hh_abs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
            linarith
          have hl1 := Real.log_le_log (by positivity) hb1
          have hl2 := Real.log_le_log (by positivity) hb2
          exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (4 * C_cnt * Real.log (|t| + (k : ℝ) + 4)) / ((k : ℝ) ^ 2 * Real.log X) := by ring
  have hlog_k : ∀ k ∈ Finset.Icc 1 K,
      Real.log (|t| + (k : ℝ) + 4) / (k : ℝ) ^ 2 ≤
        8 * Real.log |t| * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk_pos : 0 < (k : ℝ) := by linarith
    have hl1 : Real.log (|t| + (k : ℝ) + 4) ≤ 2 * Real.log |t| + Real.log ((k : ℝ) + 4) := by
      have ht2 : 100 ≤ |t| ^ 2 := by nlinarith
      have hk4 : 5 ≤ (k : ℝ) + 4 := by linarith
      have hle : |t| + (k : ℝ) + 4 ≤ |t| ^ 2 * ((k : ℝ) + 4) := by nlinarith
      calc _ ≤ Real.log (|t| ^ 2 * ((k : ℝ) + 4)) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log |t| + Real.log ((k : ℝ) + 4) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    have hl2 : Real.log ((k : ℝ) + 4) ≤ 6 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      have hle : (k : ℝ) + 4 ≤ (3 * (k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hk_pos.le]
        have hhalf2 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
        rw [hhalf2, Real.rpow_one]; norm_num; linarith [hk1]
      calc _ ≤ Real.log ((3 * (k : ℝ) ^ (1 / 2 : ℝ)) ^ 2) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log (3 * (k : ℝ) ^ (1 / 2 : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (3 * (k : ℝ) ^ (1 / 2 : ℝ)) := by
            gcongr
            linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 3 * (k : ℝ) ^ (1 / 2 : ℝ))]
        _ = 6 * (k : ℝ) ^ (1 / 2 : ℝ) := by ring
    have h1_le_k : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    have h1_le_lt : (1 : ℝ) ≤ Real.log |t| := by linarith
    have hnum : Real.log (|t| + (k : ℝ) + 4) ≤ 8 * Real.log |t| * (k : ℝ) ^ (1 / 2 : ℝ) := by
      nlinarith
    have h2 : (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
    have h32 : (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hk_pos]; congr 1; norm_num
    calc Real.log (|t| + (k : ℝ) + 4) / (k : ℝ) ^ 2
        ≤ (8 * Real.log |t| * (k : ℝ) ^ (1 / 2 : ℝ)) / (k : ℝ) ^ (2 : ℝ) := by
          rw [h2]; exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = 8 * Real.log |t| * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [h32]; field_simp [Real.rpow_pos_of_pos hk_pos _ |>.ne']
  have hsum_p : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ C_p :=
    hsumm_p.sum_le_tsum (Finset.Icc 1 K) (fun _ _ ↦ by positivity)
  calc ‖∑ ρ ∈ S_box \ S_near, (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)‖
      ≤ ∑ ρ ∈ S_box \ S_near,
          ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.Icc 1 K,
          ∑ ρ ∈ (S_box \ S_near).filter (fun ρ ↦ ⌊|ρ.im - t|⌋₊ = k),
            ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)‖ := by
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion (fun i _ j _ hij ↦
          Finset.disjoint_filter.mpr fun _ _ hi hj ↦ hij (hi.symm.trans hj))]
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          (4 * C_cnt * Real.log (|t| + (k : ℝ) + 4)) / ((k : ℝ) ^ 2 * Real.log X) :=
        Finset.sum_le_sum hshell
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          (32 * C_cnt / Real.log X) * (Real.log |t| * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hlk := hlog_k k hk
        calc (4 * C_cnt * Real.log (|t| + (k : ℝ) + 4)) / ((k : ℝ) ^ 2 * Real.log X)
            = (4 * C_cnt / Real.log X) * (Real.log (|t| + (k : ℝ) + 4) / (k : ℝ) ^ 2) := by ring
          _ ≤ (4 * C_cnt / Real.log X) * (8 * Real.log |t| * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by gcongr
          _ = (32 * C_cnt / Real.log X) * (Real.log |t| * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by ring
    _ = (32 * C_cnt * Real.log |t| / Real.log X) *
          ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (32 * C_cnt * Real.log |t| / Real.log X) * C_p := by gcongr
    _ ≤ (32 * C_cnt * C_p + 1) * (Real.log |t| / Real.log X) := by
        have hpos_f : 0 ≤ Real.log |t| / Real.log X := by positivity
        have hpos_c : 0 ≤ 32 * C_cnt * Real.log |t| / Real.log X := by positivity
        have heq : 32 * C_cnt * Real.log |t| / Real.log X * C_p =
            (32 * C_cnt * C_p) * (Real.log |t| / Real.log X) := by ring
        rw [heq]; nlinarith

/-- Left vertical edge, horizontal edges, and pole-at-`1 - s` bounds for Selberg's contour. -/
lemma selberg_left_and_hor_bounds {C_hor : ℝ} (hC_hor : 0 < C_hor) :
    ∃ C > 0, ∀ (σ t X T_0 T' : ℝ), 1 / 2 < σ → σ ≤ 2 → 10 ≤ |t| → 2 ≤ X →
      T_0 = X ^ 4 + |t| + 20 → T_0 ≤ T' → T' ≤ T_0 + 1 →
      (∀ u : ℝ, (-1 : ℝ) ≤ u → u ≤ 2 →
        ‖logDeriv riemannZeta ((u : ℂ) + (T' : ℂ) * I + (t : ℂ) * I)‖ ≤
          C_hor * (Real.log (T_0 + |t| + 7)) ^ 2 ∧
        ‖logDeriv riemannZeta ((u : ℂ) - (T' : ℂ) * I + (t : ℂ) * I)‖ ≤
          C_hor * (Real.log (T_0 + |t| + 7)) ^ 2) →
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      let a : ℝ := -1 / 2 - σ
      let F : ℂ → ℂ := fun w ↦ -logDeriv riemannZeta (s + w) * selbergKernel X w
      ‖selbergKernel X (1 - s)‖ ≤ 4 * (X / |t| ^ 2) ∧
      ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ v : ℝ in (-T')..T', F ((a : ℂ) + (v : ℂ) * I)‖ ≤
        C * (Real.log |t| / Real.log X) ∧
      ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * I *
        ((∫ u : ℝ in a..2, F ((u : ℂ) + (T' : ℂ) * I)) -
         ∫ u : ℝ in a..2, F ((u : ℂ) + ((-T' : ℝ) : ℂ) * I))‖ ≤
        C * (Real.log |t| / Real.log X) := by
  obtain ⟨C_l, hC_l, hleft_bd⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_neg_half_le
  set I_abs : ℝ := ∫ v : ℝ, Real.log (|v| + 2) / (1 + v ^ 2)
  have hI_abs_nn : 0 ≤ I_abs := integral_nonneg fun v ↦ div_nonneg
    (Real.log_nonneg (by linarith [abs_nonneg v])) (by positivity)
  set C_re2 : ℝ := ∑' n : ℕ, Λ n / (n : ℝ) ^ (2 : ℝ)
  have hC_re2_nn : 0 ≤ C_re2 := tsum_nonneg fun _ ↦ by positivity
  set C_left : ℝ := (2 / Real.pi) * C_l * (2 * Real.pi + I_abs)
  refine ⟨max (max C_left (16 * (C_re2 + 1))) (16 * C_hor),
    lt_of_lt_of_le (mul_pos (by norm_num) hC_hor) (le_max_right _ _),
    fun σ t X T_0 T' hσlo hσhi ht hX hT0_eq hT'_lo _ hhor_hyp ↦ ?_⟩
  dsimp only
  set C : ℝ := max (max C_left (16 * (C_re2 + 1))) (16 * C_hor)
  have hC_ge_left : C_left ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge_re2 : 16 * (C_re2 + 1) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_ge_hor : 16 * C_hor ≤ C := le_max_right _ _
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set a : ℝ := -1 / 2 - σ
  let F : ℂ → ℂ := fun w ↦ -logDeriv riemannZeta (s + w) * selbergKernel X w
  have ha_le : a ≤ -1 := by dsimp [a]; linarith
  have ha_ge : -5 / 2 ≤ a := by dsimp [a]; linarith
  have hX1 : 1 < X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlogt_ge2 : 2 ≤ Real.log |t| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hT0_pos : 0 < T_0 := by rw [hT0_eq]; positivity
  have hT'_pos : 0 < T' := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [selbergKernel_def, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlogX_pos]
    have hnum : ‖(X : ℂ) ^ (1 - s) - (X : ℂ) ^ (2 * (1 - s))‖ ≤ 2 * X := by
      have hre1 : (1 - s).re = 1 - σ := by simp [s]
      have hre2 : (2 * (1 - s)).re = 2 * (1 - σ) := by simp [s]
      calc _ ≤ ‖(X : ℂ) ^ (1 - s)‖ + ‖(X : ℂ) ^ (2 * (1 - s))‖ := norm_sub_le _ _
        _ = X ^ (1 - σ) + X ^ (2 * (1 - σ)) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
              Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre1, hre2]
        _ ≤ X ^ (1 : ℝ) + X ^ (1 : ℝ) := by gcongr <;> linarith
        _ = 2 * X := by rw [Real.rpow_one]; ring
    have hden : |t| ^ 2 * (1 / 2) ≤ ‖1 - s‖ ^ 2 * Real.log X := by
      have him : |(1 - s).im| = |t| := by simp [s]
      have h1 : |t| ≤ ‖1 - s‖ := him ▸ Complex.abs_im_le_norm (1 - s)
      have hhalf : (1 / 2 : ℝ) ≤ Real.log X := by
        have : (1 / 2 : ℝ) < Real.log 2 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        linarith
      gcongr
    calc _ ≤ (2 * X) / (|t| ^ 2 * (1 / 2)) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 4 * (X / |t| ^ 2) := by ring
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hdom : Integrable (fun v : ℝ ↦
        (C_l * (2 * Real.log |t| + Real.log (|v| + 2)) * (2 / (X * Real.log X))) /
          (1 + v ^ 2)) := by
      convert (integrable_inv_one_add_sq.const_mul
        (C_l * (2 * Real.log |t|) * (2 / (X * Real.log X)))).add
        (integrable_log_add_two_div_one_add_sq.const_mul
          (C_l * (2 / (X * Real.log X)))) using 1
      ext v; simp only [Pi.add_apply]; ring
    have hpt : ∀ v : ℝ,
        ‖F ((a : ℂ) + (v : ℂ) * I)‖ ≤
          (C_l * (2 * Real.log |t| + Real.log (|v| + 2)) * (2 / (X * Real.log X))) /
            (1 + v ^ 2) := by
      intro v
      dsimp only [F]; rw [norm_mul, norm_neg]
      have hsw : s + ((a : ℂ) + (v : ℂ) * I) = (-1 / 2 : ℂ) + ((t + v : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [s, a]
      rw [hsw]
      have hlog_tv : Real.log (|t + v| + 2) ≤ 2 * Real.log |t| + Real.log (|v| + 2) := by
        have hle : |t + v| + 2 ≤ |t| ^ 2 * (|v| + 2) := by
          have habs : |t + v| ≤ |t| + |v| := abs_add_le t v
          have ht2 : 100 ≤ |t| ^ 2 := by nlinarith
          nlinarith [abs_nonneg v]
        calc Real.log (|t + v| + 2) ≤ Real.log (|t| ^ 2 * (|v| + 2)) :=
              Real.log_le_log (by positivity) hle
          _ = 2 * Real.log |t| + Real.log (|v| + 2) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
      have hker_v : ‖selbergKernel X ((a : ℂ) + (v : ℂ) * I)‖ ≤
          (2 / (X * Real.log X)) / (1 + v ^ 2) := by
        rw [selbergKernel_def, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hlogX_pos]
        have hnum : ‖(X : ℂ) ^ ((a : ℂ) + (v : ℂ) * I) -
            (X : ℂ) ^ (2 * ((a : ℂ) + (v : ℂ) * I))‖ ≤ 2 / X := by
          have hre1 : ((a : ℂ) + (v : ℂ) * I).re = a := by simp
          have hre2 : (2 * ((a : ℂ) + (v : ℂ) * I)).re = 2 * a := by simp
          calc _ ≤ ‖(X : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)‖ +
                  ‖(X : ℂ) ^ (2 * ((a : ℂ) + (v : ℂ) * I))‖ := norm_sub_le _ _
            _ = X ^ a + X ^ (2 * a) := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
                  Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre1, hre2]
            _ ≤ X ^ (-1 : ℝ) + X ^ (-1 : ℝ) := by gcongr <;> linarith
            _ = 2 / X := by rw [Real.rpow_neg_one]; ring
        have hden : (1 + v ^ 2) * Real.log X ≤
            ‖(a : ℂ) + (v : ℂ) * I‖ ^ 2 * Real.log X := by
          have hsq : 1 + v ^ 2 ≤ ‖(a : ℂ) + (v : ℂ) * I‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; nlinarith
          gcongr
        calc _ ≤ (2 / X) / ((1 + v ^ 2) * Real.log X) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (2 / (X * Real.log X)) / (1 + v ^ 2) := by field_simp
      have hlog_v_nn : 0 ≤ Real.log (|v| + 2) := Real.log_nonneg (by linarith [abs_nonneg v])
      calc _ ≤ (C_l * (2 * Real.log |t| + Real.log (|v| + 2))) *
              ((2 / (X * Real.log X)) / (1 + v ^ 2)) :=
            mul_le_mul ((hleft_bd (t + v)).trans (mul_le_mul_of_nonneg_left hlog_tv hC_l.le))
              hker_v (norm_nonneg _) (mul_nonneg hC_l.le (by linarith))
        _ = (C_l * (2 * Real.log |t| + Real.log (|v| + 2)) * (2 / (X * Real.log X))) /
              (1 + v ^ 2) := by ring
    have hmeas_l : AEStronglyMeasurable (fun v : ℝ ↦ F ((a : ℂ) + (v : ℂ) * I)) volume := by
      have hline : Continuous (fun v : ℝ ↦ s + ((a : ℂ) + (v : ℂ) * I)) := by fun_prop
      have hld_c : Continuous (fun v : ℝ ↦
          -logDeriv riemannZeta (s + ((a : ℂ) + (v : ℂ) * I))) := by
        rw [continuous_iff_continuousAt]; intro v
        set z := s + ((a : ℂ) + (v : ℂ) * I)
        have hz_re : z.re = -1 / 2 := by simp [z, s, a]
        have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz_re; norm_num at hz_re
        have hζz : riemannZeta z ≠ 0 :=
          RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) (by linarith)
        exact ContinuousAt.comp
          (g := fun w ↦ -logDeriv riemannZeta w)
          (f := fun v : ℝ ↦ s + ((a : ℂ) + (v : ℂ) * I))
          (AnalyticAt.logDeriv
            (analyticOn_riemannZeta z hz1) hζz).neg.continuousAt
          (hline.continuousAt)
      have hker_c : Continuous (fun v : ℝ ↦ selbergKernel X ((a : ℂ) + (v : ℂ) * I)) := by
        rw [continuous_iff_continuousAt]; intro v
        exact (continuousAt_selbergKernel hX1 (fun h0 ↦ by
          have := congrArg Complex.re h0; simp [a] at this; linarith)).comp
          (by fun_prop : Continuous fun v : ℝ ↦ (a : ℂ) + (v : ℂ) * I).continuousAt
      exact (hld_c.mul hker_c).aestronglyMeasurable
    have hint_le : ‖∫ v : ℝ in (-T')..T', F ((a : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v : ℝ, (C_l * (2 * Real.log |t| + Real.log (|v| + 2)) * (2 / (X * Real.log X))) /
          (1 + v ^ 2) := by
      have hdom_ii := hdom.intervalIntegrable (a := -T') (b := T')
      calc _ ≤ ∫ v : ℝ in (-T')..T', ‖F ((a : ℂ) + (v : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ v : ℝ in (-T')..T',
              (C_l * (2 * Real.log |t| + Real.log (|v| + 2)) * (2 / (X * Real.log X))) /
                (1 + v ^ 2) :=
            intervalIntegral.integral_mono_on (by linarith)
              (hdom_ii.mono_fun hmeas_l.norm.restrict (Eventually.of_forall fun v ↦ by
                simpa only [Real.norm_eq_abs, abs_norm] using (hpt v).trans (le_abs_self _)))
              hdom_ii (fun v _ ↦ hpt v)
        _ ≤ ∫ v : ℝ,
              (C_l * (2 * Real.log |t| + Real.log (|v| + 2)) * (2 / (X * Real.log X))) /
                (1 + v ^ 2) := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            refine MeasureTheory.setIntegral_le_integral hdom (Eventually.of_forall fun v ↦ ?_)
            have hlog_v_nn : 0 ≤ Real.log (|v| + 2) :=
              Real.log_nonneg (by linarith [abs_nonneg v])
            exact div_nonneg (mul_nonneg (mul_nonneg hC_l.le (by linarith))
              (div_nonneg (by norm_num) (mul_nonneg hX_pos.le hlogX_pos.le))) (by positivity)
    have hval_int : ∫ v : ℝ,
        (C_l * (2 * Real.log |t| + Real.log (|v| + 2)) * (2 / (X * Real.log X))) /
          (1 + v ^ 2) =
        C_l * (2 / (X * Real.log X)) * (2 * Real.log |t| * Real.pi + I_abs) := by
      have hfn : (fun v : ℝ ↦
          (C_l * (2 * Real.log |t| + Real.log (|v| + 2)) * (2 / (X * Real.log X))) /
            (1 + v ^ 2)) =
          fun v : ℝ ↦ (C_l * (2 * Real.log |t|) * (2 / (X * Real.log X))) * (1 + v ^ 2)⁻¹ +
            (C_l * (2 / (X * Real.log X))) * (Real.log (|v| + 2) / (1 + v ^ 2)) := by
        ext v; ring
      rw [hfn, MeasureTheory.integral_add (integrable_inv_one_add_sq.const_mul _)
        (integrable_log_add_two_div_one_add_sq.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_univ_inv_one_add_sq]
      dsimp only [I_abs]; ring
    rw [hval_int] at hint_le
    have hX_ge1 : 1 ≤ X := by linarith
    have h1_le_logt : 1 ≤ Real.log |t| := by linarith
    calc (2 * Real.pi)⁻¹ * ‖∫ v : ℝ in (-T')..T', F ((a : ℂ) + (v : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ *
            (C_l * (2 / (X * Real.log X)) * (2 * Real.log |t| * Real.pi + I_abs)) := by
          gcongr
      _ ≤ (2 * Real.pi)⁻¹ * (C_l * (2 / (1 * Real.log X)) *
            (2 * Real.log |t| * Real.pi + Real.log |t| * I_abs)) := by gcongr; nlinarith
      _ = ((1 / Real.pi) * C_l * (2 * Real.pi + I_abs)) * (Real.log |t| / Real.log X) := by
          field_simp [Real.pi_ne_zero, hlogX_pos.ne']
      _ ≤ C * (Real.log |t| / Real.log X) := by
          have hpos_f : 0 ≤ Real.log |t| / Real.log X := by positivity
          have hc1 : (1 / Real.pi) * C_l * (2 * Real.pi + I_abs) ≤ C_left := by
            dsimp [C_left]; gcongr; norm_num
          exact mul_le_mul_of_nonneg_right (hc1.trans hC_ge_left) hpos_f
  · rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.norm_I, mul_one]
    have hlog_sq_le : (Real.log (T_0 + |t| + 7)) ^ 2 ≤ 8 * T_0 := by
      have hu_pos : 0 < (T_0 + |t| + 7) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have hlog1 : Real.log (T_0 + |t| + 7) ≤ 2 * (T_0 + |t| + 7) ^ (1 / 2 : ℝ) := by
        calc Real.log (T_0 + |t| + 7) = Real.log (((T_0 + |t| + 7) ^ (1 / 2 : ℝ)) ^ 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ = 2 * Real.log ((T_0 + |t| + 7) ^ (1 / 2 : ℝ)) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * (T_0 + |t| + 7) ^ (1 / 2 : ℝ) := by
              gcongr; linarith [Real.log_le_sub_one_of_pos hu_pos]
      have hlog_nn : 0 ≤ Real.log (T_0 + |t| + 7) := Real.log_nonneg (by linarith [abs_nonneg t])
      calc (Real.log (T_0 + |t| + 7)) ^ 2
          ≤ (2 * (T_0 + |t| + 7) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
        _ = 4 * (T_0 + |t| + 7) := by
            rw [mul_pow, ← Real.rpow_natCast ((T_0 + |t| + 7) ^ (1 / 2 : ℝ)) 2,
              ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ 4 * (2 * T_0) := by
            have : T_0 + |t| + 7 ≤ 2 * T_0 := by
              rw [hT0_eq]; linarith [abs_nonneg t, show 0 ≤ X ^ 4 by positivity]
            linarith
        _ = 8 * T_0 := by ring
    have hpt_h : ∀ (sgn : ℝ), sgn = T' ∨ sgn = -T' → ∀ u ∈ Set.uIoc a 2,
        ‖F ((u : ℂ) + (sgn : ℂ) * I)‖ ≤ C * (1 / Real.log X) := by
      intro sgn hsgn u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      have hld_u : ‖logDeriv riemannZeta (s + ((u : ℂ) + (sgn : ℂ) * I))‖ ≤ (C / 2) * T_0 := by
        have h1_le : (1 : ℝ) ≤ (Real.log (T_0 + |t| + 7)) ^ 2 := by
          have : 2 ≤ Real.log (T_0 + |t| + 7) := by
            rw [Real.le_log_iff_exp_le (by linarith)]
            have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            rw [hsq, hT0_eq]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, abs_nonneg t]
          nlinarith
        have hbd1 : ‖logDeriv riemannZeta (s + ((u : ℂ) + (sgn : ℂ) * I))‖ ≤
            (C / 16) * (Real.log (T_0 + |t| + 7)) ^ 2 := by
          by_cases hu2 : σ + u ≤ 2
          · have hrew : s + ((u : ℂ) + (sgn : ℂ) * I) =
                ((σ + u : ℝ) : ℂ) + (sgn : ℂ) * I + (t : ℂ) * I := by push_cast; ring
            rw [hrew]
            have hhor_u := hhor_hyp (σ + u) (by dsimp [a] at hu; linarith [hu.1]) hu2
            rcases hsgn with rfl | rfl
            · exact hhor_u.1.trans
                (mul_le_mul_of_nonneg_right (by linarith [hC_ge_hor]) (by positivity))
            · rw [ofReal_neg, neg_mul, ← sub_eq_add_neg]
              exact hhor_u.2.trans
                (mul_le_mul_of_nonneg_right (by linarith [hC_ge_hor]) (by positivity))
          · push Not at hu2
            calc _ ≤ C_re2 := norm_logDeriv_riemannZeta_re2_le (by simp [s]; linarith)
              _ ≤ (C / 16) * 1 := by linarith
              _ ≤ (C / 16) * (Real.log (T_0 + |t| + 7)) ^ 2 :=
                  mul_le_mul_of_nonneg_left h1_le (by positivity)
        calc _ ≤ (C / 16) * (Real.log (T_0 + |t| + 7)) ^ 2 := hbd1
          _ ≤ (C / 16) * (8 * T_0) := mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
          _ = (C / 2) * T_0 := by ring
      have hker_u : ‖selbergKernel X ((u : ℂ) + (sgn : ℂ) * I)‖ ≤
          2 / (T_0 * Real.log X) := by
        rw [selbergKernel_def, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hlogX_pos]
        have hnum : ‖(X : ℂ) ^ ((u : ℂ) + (sgn : ℂ) * I) -
            (X : ℂ) ^ (2 * ((u : ℂ) + (sgn : ℂ) * I))‖ ≤ 2 * X ^ 4 := by
          have hre1 : ((u : ℂ) + (sgn : ℂ) * I).re = u := by simp
          have hre2 : (2 * ((u : ℂ) + (sgn : ℂ) * I)).re = 2 * u := by simp
          have hX_ge1 : 1 ≤ X := by linarith
          calc _ ≤ ‖(X : ℂ) ^ ((u : ℂ) + (sgn : ℂ) * I)‖ +
                  ‖(X : ℂ) ^ (2 * ((u : ℂ) + (sgn : ℂ) * I))‖ := norm_sub_le _ _
            _ = X ^ u + X ^ (2 * u) := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
                  Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre1, hre2]
            _ ≤ X ^ (4 : ℝ) + X ^ (4 : ℝ) := by
                have hu4 : u ≤ 4 := by linarith [hu.2]
                have h2u4 : 2 * u ≤ 4 := by linarith [hu.2]
                gcongr
            _ = 2 * X ^ 4 := by norm_num; ring
        have hden : T_0 ^ 2 * Real.log X ≤ ‖(u : ℂ) + (sgn : ℂ) * I‖ ^ 2 * Real.log X := by
          have him : |((u : ℂ) + (sgn : ℂ) * I).im| = T' := by
            rcases hsgn with rfl | rfl <;> simp [abs_of_pos hT'_pos]
          have h1 : T_0 ≤ ‖(u : ℂ) + (sgn : ℂ) * I‖ :=
            hT'_lo.trans (him ▸ Complex.abs_im_le_norm _)
          gcongr
        have hX4 : X ^ 4 ≤ T_0 := by rw [hT0_eq]; linarith [abs_nonneg t]
        calc _ ≤ (2 * X ^ 4) / (T_0 ^ 2 * Real.log X) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ ≤ (2 * T_0) / (T_0 ^ 2 * Real.log X) := by gcongr
          _ = 2 / (T_0 * Real.log X) := by field_simp [hT0_pos.ne', hlogX_pos.ne']
      dsimp only [F]; rw [norm_mul, norm_neg]
      calc _ ≤ ((C / 2) * T_0) * (2 / (T_0 * Real.log X)) :=
            mul_le_mul hld_u hker_u (norm_nonneg _) (by positivity)
        _ = C * (1 / Real.log X) := by field_simp [hT0_pos.ne', hlogX_pos.ne']
    have hlen : |2 - a| ≤ 5 := by dsimp [a]; rw [abs_of_nonneg (by linarith)]; linarith
    have h1 := (intervalIntegral.norm_integral_le_of_norm_le_const (hpt_h T' (Or.inl rfl))).trans
      (mul_le_mul_of_nonneg_left hlen (by positivity))
    have h2 := (intervalIntegral.norm_integral_le_of_norm_le_const (hpt_h (-T') (Or.inr rfl))).trans
      (mul_le_mul_of_nonneg_left hlen (by positivity))
    have h2pi_ge : 6 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h1_le_logt : 1 ≤ Real.log |t| := by linarith
    have hpos_x : 0 ≤ 1 / Real.log X := by positivity
    calc (2 * Real.pi)⁻¹ *
          ‖(∫ u : ℝ in a..2, F ((u : ℂ) + (T' : ℂ) * I)) -
           ∫ u : ℝ in a..2, F ((u : ℂ) + ((-T' : ℝ) : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ *
            (‖∫ u : ℝ in a..2, F ((u : ℂ) + (T' : ℂ) * I)‖ +
             ‖∫ u : ℝ in a..2, F ((u : ℂ) + ((-T' : ℝ) : ℂ) * I)‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (6 : ℝ)⁻¹ * (C * (1 / Real.log X) * 5 + C * (1 / Real.log X) * 5) := by gcongr
      _ ≤ 2 * (C * (1 / Real.log X)) := by linarith [show 0 ≤ C * (1 / Real.log X) by positivity]
      _ ≤ C * (Real.log |t| / Real.log X) := by
          have : 2 * (1 / Real.log X) ≤ Real.log |t| / Real.log X := by
            rw [div_eq_mul_inv, one_mul]; exact mul_le_mul_of_nonneg_right hlogt_ge2 (by positivity)
          nlinarith [show 0 ≤ C * (1 / Real.log X) by positivity]

end Papers.arxiv_2405_11084
