module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2411_05573.Z1Function

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2411_05573.PartialSummation
import Papers.arxiv_2411_05573.SecondMomentDiag
import Papers.arxiv_2411_05573.SecondMomentOffDiag

/-!
# Ingham's Second Moment Formula and the Twisted Second Moment Lemma

This module combines `Papers.arxiv_2411_05573.integral_secondMomentDiag_asymp`,
`Papers.arxiv_2411_05573.integral_secondMomentOffDiag_isBigO`, and
`Papers.arxiv_2411_05573.exists_abs_zeta_sq_sub_smoothed_le` to establish Ingham's (1926)
unweighted second moment asymptotic `secondMoment_asymp`, and applies
`Papers.arxiv_2411_05573.twistedSecondMoment_asymp_of_secondMoment` to prove the twisted second
moment asymptotic `twistedSecondMoment_asymp` (Lemma `\label{lem:TwistSecond}`).

## Main declarations

- `Papers.arxiv_2411_05573.secondMoment_asymp`: Ingham's (1926) unweighted second moment
  asymptotic with `O(T ^ (1 / 2 + ε))` error for all `ε > 0`.
- `Papers.arxiv_2411_05573.twistedSecondMoment_asymp`: Lemma `\label{lem:TwistSecond}` giving
  `-(1 / (2π)) ∫_1^T (χ'/χ)(1/2 + it) |ζ(1/2 + it)|² dt` with `O(T ^ (1 / 2 + ε))` error.

## Source correspondence

- `main.tex` (lines 237–257):
  unweighted second moment asymptotic (`secondMoment_asymp`) and twisted second moment lemma
  (`twistedSecondMoment_asymp`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2411_05573

/-- **Ingham's (1926) second moment asymptotic for `ζ(1/2 + it)`**: for every `ε > 0`,
`∫ t in 1..T, ‖ζ(1/2 + it)‖² = T * log (T / (2π)) + (2γ₀ - 1) * T + O_ε(T ^ (1 / 2 + ε))`. -/
theorem secondMoment_asymp {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦
      (∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) -
        (T * Real.log (T / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * T))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨C_afe, hC_afe, hafe⟩ := exists_abs_zeta_sq_sub_smoothed_le hδ0 hδ1
  let F : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hF_cont : Continuous F := by
    have hline : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * I) := by fun_prop
    have hζ : Continuous (fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (differentiableAt_riemannZeta (fun h ↦ by
          have := congrArg Complex.re h; simp at this)).continuousAt.comp hline.continuousAt
    exact hζ.norm.pow 2
  set K₀ : ℝ := |∫ t in (1 : ℝ)..625, F t| + |∫ t in (1 : ℝ)..625, secondMomentDiag t| +
    |∫ t in (1 : ℝ)..625, secondMomentOffDiag t|
  have hafe_int_O :
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, F t) -
        ((∫ t in (1 : ℝ)..T, secondMomentDiag t) +
          ∫ t in (1 : ℝ)..T, secondMomentOffDiag t)) =O[atTop]
        fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
    refine IsBigO.of_bound (K₀ + C_afe / (1 / 2 + δ)) ?_
    filter_upwards [eventually_ge_atTop (625 : ℝ)] with T hT
    have hT1 : 1 ≤ T := by linarith
    have hT_pos : 0 < T := by linarith
    have hF1 : IntervalIntegrable F volume 1 625 := hF_cont.intervalIntegrable 1 625
    have hF2 : IntervalIntegrable F volume 625 T := hF_cont.intervalIntegrable 625 T
    have hd1 : IntervalIntegrable secondMomentDiag volume 1 625 :=
      (continuousOn_secondMomentDiag.mono fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 625)] at ht
        exact mem_Ioi.mpr (by linarith [ht.1])).intervalIntegrable
    have hd2 : IntervalIntegrable secondMomentDiag volume 625 T :=
      (continuousOn_secondMomentDiag.mono fun t ht ↦ by
        rw [uIcc_of_le hT] at ht
        exact mem_Ioi.mpr (by linarith [ht.1])).intervalIntegrable
    have ho1 : IntervalIntegrable secondMomentOffDiag volume 1 625 :=
      (continuousOn_secondMomentOffDiag.mono fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 625)] at ht
        exact mem_Ioi.mpr (by linarith [ht.1])).intervalIntegrable
    have ho2 : IntervalIntegrable secondMomentOffDiag volume 625 T :=
      (continuousOn_secondMomentOffDiag.mono fun t ht ↦ by
        rw [uIcc_of_le hT] at ht
        exact mem_Ioi.mpr (by linarith [ht.1])).intervalIntegrable
    have h0_mem : (0 : ℝ) ∉ uIcc (625 : ℝ) T := by
      rw [uIcc_of_le hT]; intro h; linarith [h.1]
    have hrpow_int : IntervalIntegrable (fun t : ℝ ↦ C_afe * t ^ (-(1 / 2 : ℝ) + δ)) volume
        625 T :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_mem)).const_mul C_afe
    have htail : |∫ t in (625 : ℝ)..T, (F t - (secondMomentDiag t + secondMomentOffDiag t))| ≤
        (C_afe / (1 / 2 + δ)) * T ^ (1 / 2 + δ) := by
      have h1 : |∫ t in (625 : ℝ)..T, (F t - (secondMomentDiag t + secondMomentOffDiag t))| ≤
          ∫ t in (625 : ℝ)..T, |F t - (secondMomentDiag t + secondMomentOffDiag t)| :=
        intervalIntegral.abs_integral_le_integral_abs hT
      have h2 : ∫ t in (625 : ℝ)..T, |F t - (secondMomentDiag t + secondMomentOffDiag t)| ≤
          ∫ t in (625 : ℝ)..T, C_afe * t ^ (-(1 / 2 : ℝ) + δ) :=
        intervalIntegral.integral_mono_on hT (hF2.sub (hd2.add ho2)).abs hrpow_int
          fun t ht ↦ hafe t ht.1
      have h3 : ∫ t in (625 : ℝ)..T, C_afe * t ^ (-(1 / 2 : ℝ) + δ) ≤
          (C_afe / (1 / 2 + δ)) * T ^ (1 / 2 + δ) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0_mem⟩)]
        have h625_nn : 0 ≤ (625 : ℝ) ^ (1 / 2 + δ) := Real.rpow_nonneg (by norm_num) _
        have hexp : -(1 / 2 : ℝ) + δ + 1 = 1 / 2 + δ := by ring
        rw [hexp]
        calc C_afe * ((T ^ (1 / 2 + δ) - (625 : ℝ) ^ (1 / 2 + δ)) / (1 / 2 + δ))
            ≤ C_afe * (T ^ (1 / 2 + δ) / (1 / 2 + δ)) := by gcongr; linarith
          _ = (C_afe / (1 / 2 + δ)) * T ^ (1 / 2 + δ) := by ring
      exact h1.trans (h2.trans h3)
    have htail_eps : (C_afe / (1 / 2 + δ)) * T ^ (1 / 2 + δ) ≤
        (C_afe / (1 / 2 + δ)) * T ^ (1 / 2 + ε) := by
      gcongr; linarith [min_le_left (ε / 2) (1 / 4)]
    have hK_le : K₀ ≤ K₀ * T ^ (1 / 2 + ε) :=
      le_mul_of_one_le_right (by dsimp [K₀]; positivity)
        (Real.one_le_rpow hT1 (by linarith))
    have hrew :
        (∫ t in (1 : ℝ)..T, F t) -
          ((∫ t in (1 : ℝ)..T, secondMomentDiag t) +
            ∫ t in (1 : ℝ)..T, secondMomentOffDiag t) =
        ((∫ t in (1 : ℝ)..625, F t) - (∫ t in (1 : ℝ)..625, secondMomentDiag t) -
          (∫ t in (1 : ℝ)..625, secondMomentOffDiag t)) +
        ∫ t in (625 : ℝ)..T, (F t - (secondMomentDiag t + secondMomentOffDiag t)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hF1 hF2,
        ← intervalIntegral.integral_add_adjacent_intervals hd1 hd2,
        ← intervalIntegral.integral_add_adjacent_intervals ho1 ho2,
        intervalIntegral.integral_sub hF2 (hd2.add ho2),
        intervalIntegral.integral_add hd2 ho2]
      ring
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _), hrew]
    have hlow_abs : |(∫ t in (1 : ℝ)..625, F t) - (∫ t in (1 : ℝ)..625, secondMomentDiag t) -
        (∫ t in (1 : ℝ)..625, secondMomentOffDiag t)| ≤ K₀ := by
      have h1 := abs_sub ((∫ t in (1 : ℝ)..625, F t) - (∫ t in (1 : ℝ)..625, secondMomentDiag t))
        (∫ t in (1 : ℝ)..625, secondMomentOffDiag t)
      have h2 := abs_sub (∫ t in (1 : ℝ)..625, F t) (∫ t in (1 : ℝ)..625, secondMomentDiag t)
      dsimp only [K₀]; linarith
    linarith [abs_add_le
      ((∫ t in (1 : ℝ)..625, F t) - (∫ t in (1 : ℝ)..625, secondMomentDiag t) -
        (∫ t in (1 : ℝ)..625, secondMomentOffDiag t))
      (∫ t in (625 : ℝ)..T, (F t - (secondMomentDiag t + secondMomentOffDiag t)))]
  have hdiag_O :
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, secondMomentDiag t) -
        (T * Real.log (T / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * T))
        =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) :=
    integral_secondMomentDiag_asymp.trans (IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)))
  have hoff_O : (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, secondMomentOffDiag t) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
    refine integral_secondMomentOffDiag_isBigO.trans ?_
    obtain ⟨C, hC⟩ := (isLittleO_log_rpow_atTop hε).isBigO.bound
    refine IsBigO.of_bound (max C 0) ?_
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with T hT_log _
    have hT_pos : 0 < T := by linarith
    have hlog_bd : ‖Real.log T‖ ≤ max C 0 * T ^ ε := by
      have h1 : ‖Real.log T‖ ≤ C * ‖T ^ ε‖ := hT_log
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hT_pos.le _))
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le (1 / 2 : ℝ)),
      Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _)]
    calc T ^ (1 / 2 : ℝ) * ‖Real.log T‖
        ≤ T ^ (1 / 2 : ℝ) * (max C 0 * T ^ ε) :=
          mul_le_mul_of_nonneg_left hlog_bd (Real.rpow_nonneg hT_pos.le _)
      _ = max C 0 * (T ^ (1 / 2 : ℝ) * T ^ ε) := by ring
      _ = max C 0 * T ^ ((1 / 2 : ℝ) + ε) := by rw [Real.rpow_add hT_pos]
  exact ((hafe_int_O.add hdiag_O).add hoff_O).congr_left fun T ↦ by dsimp [F]; ring

/-- **Twisted second moment lemma**: for every `ε > 0`,
`-(1 / (2π)) * ∫ t in 1..T, (χ'/χ)(1/2 + it) * |ζ(1/2 + it)|² dt =
  (T / (2π)) * (log (T / (2π)))² + (T / (2π)) * log (T / (2π)) * (-2 + 2γ₀) +
  (T / (2π)) * (2 - 2γ₀) + O_ε(T ^ (1 / 2 + ε))`. -/
theorem twistedSecondMoment_asymp {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ t in (1 : ℝ)..T,
          (-logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) -
        (((T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) *
            (-2 + 2 * Real.eulerMascheroniConstant) +
          (T / (2 * Real.pi)) * (2 - 2 * Real.eulerMascheroniConstant) : ℝ) : ℂ)) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  let F : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hF_cont : Continuous F := by
    have hline : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * I) := by fun_prop
    have hζ : Continuous (fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (differentiableAt_riemannZeta (fun h ↦ by
          have := congrArg Complex.re h; simp at this)).continuousAt.comp hline.continuousAt
    exact hζ.norm.pow 2
  let w : ℝ → ℂ := fun t ↦ -logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)
  have hw_cont : Continuous w := by
    have hline : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * I) := by fun_prop
    refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hGs : Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
    have hG1s : Gammaℝ (1 - ((1 / 2 : ℂ) + (t : ℂ) * I)) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; norm_num)
    exact ContinuousAt.comp (g := logDeriv chi) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
      (analyticAt_logDeriv_chi hGs hG1s).continuousAt hline.continuousAt
  have hw_asymp : (fun t : ℝ ↦ w t - ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)) =O[atTop]
      fun t : ℝ ↦ (1 + t)⁻¹ := by
    obtain ⟨C, _, hbd⟩ := exists_norm_logDeriv_chi_sub_neg_log_le
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    have hs_re : |s.re| ≤ 2 := by simp [s]; norm_num
    have hs_im : 1 ≤ |s.im| := by simpa [s, abs_of_pos (by linarith : 0 < t)] using ht
    have hst := hbd s hs_re hs_im
    rw [show |s.im| = t by simp [s, abs_of_pos (by linarith : 0 < t)]] at hst
    have heq : w t - ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) =
        -(logDeriv chi s + (Real.log (t / (2 * Real.pi)) : ℂ)) := by
      dsimp only [w, s]; ring
    rw [heq, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    simpa only [div_eq_mul_inv] using hst
  exact twistedSecondMoment_asymp_of_secondMoment hF_cont (fun _ _ ↦ sq_nonneg _)
    hw_cont hw_asymp (fun _ hε' ↦ secondMoment_asymp hε') ε hε

end Papers.arxiv_2411_05573
