module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11371.CesaroLogContinuity
public import Papers.arxiv_2409_11371.CesaroSpectrumLeft
public import Papers.arxiv_2409_11371.CesaroSpectrumPoint
public import Papers.arxiv_2409_11371.InductiveLimits
public import Papers.arxiv_2409_11371.LogGrowthSpace
public import Papers.arxiv_2409_11371.WeightedSpaces

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_11371.CesaroIntegrals
import Papers.arxiv_2409_11371.CesaroOperator
import Papers.arxiv_2409_11371.CesaroResolvent
import Papers.arxiv_2409_11371.DiscHolomorphic

/-!
# Full Spectrum of the Classical Cesàro Operator on $VH(\mathbb{D})$ (Theorem 2.4)

This module formalizes the resolvent membership of the punctured imaginary axis
$\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda = 0,\ \lambda \ne 0\}$ (via Pedersen's radial
resolvent integral formula and stepwise maximum-modulus bounds $H_{v_{k+1}}^\infty \to
H_{v_{k+2}}^\infty$) and combines all four spectral regions to complete Theorem 2.4
(`spectrumCesaro`) of José Bonet's *Cesàro operators on the space of analytic functions with
logarithmic growth* (`arXiv:2409.11371`) under standard Lean axioms:
$$\sigma_{\mathrm{pt}}(\mathsf{C}; VH(\mathbb{D})) = \emptyset, \qquad
\sigma(\mathsf{C}; VH(\mathbb{D})) = \{0\} \cup \{\lambda \in \mathbb{C} :
\mathrm{Re}\,\lambda > 0\}.$$

## Main declarations

* `mem_lchsResolventSet_cesaroLogCLM_of_re_eq_zero`:
  stepwise boundedness $H_{v_{k+1}}^\infty \to H_{v_{k+2}}^\infty$ and continuity on
  $VH(\mathbb{D})$ of $R(\lambda, \mathsf{C})$ for $\mathrm{Re}\,\lambda = 0, \lambda \ne 0$.
* `lchsSpectrum_cesaroLogCLM`, `spectrumCesaro`:
  Theorem 2.4(ii) and the combined two-part Theorem 2.4 (`spectrumCesaro`).

## Source correspondence

* `main.tex`, Section 2 (lines 308–315, 351–387):
  Theorem `spectrumCesaro` (`mem_lchsResolventSet_cesaroLogCLM_of_re_eq_zero`,
  `lchsSpectrum_cesaroLogCLM`, `spectrumCesaro`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### Punctured imaginary axis resolvent ($\mathrm{Re}\,\lambda = 0, \lambda \ne 0$) -/

section ImaginaryAxisResolvent

private lemma norm_cpow_le_exp_of_re_eq_zero {w β : ℂ} (hw : w ≠ 0) (hβ : β.re = 0) :
    ‖w ^ β‖ ≤ Real.exp (|β.im| * Real.pi) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [Complex.mul_re, hβ, mul_zero, zero_sub, Complex.log_im]
  calc -(Complex.arg w * β.im)
      ≤ |-(Complex.arg w * β.im)| := le_abs_self _
    _ = |β.im| * |Complex.arg w| := by rw [abs_neg, abs_mul, mul_comm]
    _ ≤ |β.im| * Real.pi :=
        mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi w) (abs_nonneg _)

private lemma norm_cpow_sub_one_le_of_re_eq_zero {w β : ℂ} (hw : w ≠ 0) (hβ : β.re = 0) :
    ‖w ^ (β - 1)‖ ≤ Real.exp (|β.im| * Real.pi) * ‖w‖⁻¹ := by
  have hsplit : w ^ (β - 1) = w ^ β * w⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hw, Complex.cpow_neg_one]
  rw [hsplit, norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_right (norm_cpow_le_exp_of_re_eq_zero hw hβ) (by positivity)

private lemma integral_inv_one_sub_mul_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..1, (1 - t * r)⁻¹ = (-Real.log (1 - r)) / r := by
  let F : ℝ → ℝ := fun t ↦ -Real.log (1 - t * r) / r
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F ((1 - t * r)⁻¹) t := fun t ht ↦ by
    have hpos : 0 < 1 - t * r := by nlinarith [ht.1, ht.2]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * r) (-r) t := by
      simpa using ((hasDerivAt_id t).mul_const r).const_sub 1
    have hlog := (hlin.log hpos.ne').neg.div_const r
    convert hlog using 1
    field_simp [hr0.ne', hpos.ne']
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t * r)⁻¹) volume 0 1 :=
    (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ by dsimp; nlinarith [ht.1, ht.2]).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hF_deriv t (by simpa [uIcc_of_le zero_le_one] using ht)) hint1
  rw [hftc]
  dsimp [F]
  simp

private lemma maxModulus_cesaroResolventFormula_re_eq_zero_le (h : HolomorphicOnDisc) {lam : ℂ}
    (hre0 : lam.re = 0) (hlam0 : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (1 / lam).re - 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    maxModulus (cesaroResolventFormula h lam hlam0 hm) r ≤
      maxModulus h r / ‖lam‖ +
        (Real.exp (2 * |(1 / lam).im| * Real.pi) / ‖lam‖ ^ 2) *
          maxModulus h r * ((-Real.log (1 - r)) / r) := by
  have hinv_re0 : (1 / lam).re = 0 := by rw [one_div, Complex.inv_re, hre0, zero_div]
  have hneg_re0 : (-(1 / lam)).re = 0 := by rw [Complex.neg_re, hinv_re0, neg_zero]
  let A : ℝ := |(1 / lam).im| * Real.pi
  refine (maxModulus_le_iff _ hr0.le hr1).mpr fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := hz ▸ hr1
  rw [toFunC_cesaroResolventFormula_radial h lam hlam0 hm (by linarith) hz1]
  have hterm1 : ‖toFunC h z / lam‖ ≤ maxModulus h r / ‖lam‖ := by
    rw [norm_div]
    exact div_le_div_of_nonneg_right (norm_le_maxModulus_of_norm_le h hz.le hr1) (norm_nonneg lam)
  have hout : ‖(1 - z) ^ (-(1 / lam)) / lam ^ 2‖ ≤ Real.exp A / ‖lam‖ ^ 2 := by
    rw [norm_div, norm_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hb := norm_cpow_le_exp_of_re_eq_zero (one_sub_ne_zero_of_norm_lt_one hz1) hneg_re0
    rwa [Complex.neg_im, abs_neg] at hb
  let C_in : ℝ := Real.exp A * maxModulus h r
  have hC_in_nn : 0 ≤ C_in := mul_nonneg (Real.exp_pos A).le (maxModulus_nonneg h hr0.le hr1)
  have hcont_g : ContinuousOn (fun t : ℝ ↦ C_in * (1 - t * r)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀
        fun t ht ↦ by dsimp; nlinarith [ht.1, ht.2])
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ C_in * (1 - t * r)⁻¹) volume 0 1 :=
    hcont_g.intervalIntegrable_of_Icc zero_le_one
  have hint_le :
      ‖∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * z) ^ (1 / lam - 1) *
          toFunC h ((t : ℂ) * z)‖ ≤
      C_in * ((-Real.log (1 - r)) / r) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t : ℝ ↦ (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * z) ^ (1 / lam - 1) *
        toFunC h ((t : ℂ) * z)) zero_le_one ?_ hint_g
    · rw [intervalIntegral.integral_const_mul, integral_inv_one_sub_mul_eq hr0 hr1] at hbd
      exact hbd
    · refine ae_of_all _ fun t ht ↦ ?_
      have htz_norm : ‖(t : ℂ) * z‖ = t * r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hz]
      have htz_le : ‖(t : ℂ) * z‖ ≤ r := by
        rw [htz_norm]; exact mul_le_of_le_one_left hr0.le ht.2
      have htz_lt1 : ‖(t : ℂ) * z‖ < 1 := htz_le.trans_lt hr1
      have hden_pos : 0 < 1 - t * r := by nlinarith [ht.1, ht.2]
      have hden_le : 1 - t * r ≤ ‖(1 : ℂ) - (t : ℂ) * z‖ := by
        have hsub := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
        rwa [norm_one, htz_norm] at hsub
      have ht_pow : ‖(t : ℂ) ^ (-(1 / lam))‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1, hneg_re0, Real.rpow_zero]
      have h1tz_pow : ‖(1 - (t : ℂ) * z) ^ (1 / lam - 1)‖ ≤ Real.exp A * (1 - t * r)⁻¹ := by
        refine (norm_cpow_sub_one_le_of_re_eq_zero
          (one_sub_ne_zero_of_norm_lt_one htz_lt1) hinv_re0).trans ?_
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hden_le) (Real.exp_pos A).le
      have hf_le : ‖toFunC h ((t : ℂ) * z)‖ ≤ maxModulus h r :=
        norm_le_maxModulus_of_norm_le h htz_le hr1
      rw [norm_mul, norm_mul, ht_pow, one_mul]
      calc ‖(1 - (t : ℂ) * z) ^ (1 / lam - 1)‖ * ‖toFunC h ((t : ℂ) * z)‖
          ≤ (Real.exp A * (1 - t * r)⁻¹) * maxModulus h r :=
            mul_le_mul h1tz_pow hf_le (norm_nonneg _) (by positivity)
        _ = C_in * (1 - t * r)⁻¹ := by dsimp [C_in]; ring
  have hterm2 :
      ‖((1 - z) ^ (-(1 / lam)) / lam ^ 2) *
        ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * z) ^ (1 / lam - 1) *
            toFunC h ((t : ℂ) * z)‖ ≤
      (Real.exp (2 * A) / ‖lam‖ ^ 2) * maxModulus h r * ((-Real.log (1 - r)) / r) := by
    rw [norm_mul]
    calc ‖(1 - z) ^ (-(1 / lam)) / lam ^ 2‖ *
          ‖∫ t in (0 : ℝ)..1,
            (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * z) ^ (1 / lam - 1) *
              toFunC h ((t : ℂ) * z)‖
        ≤ (Real.exp A / ‖lam‖ ^ 2) * (C_in * ((-Real.log (1 - r)) / r)) :=
          mul_le_mul hout hint_le (norm_nonneg _) (by positivity)
      _ = (Real.exp (2 * A) / ‖lam‖ ^ 2) * maxModulus h r * ((-Real.log (1 - r)) / r) := by
          dsimp [C_in]
          have hexp2 : Real.exp A * Real.exp A = Real.exp (2 * A) := by
            rw [← Real.exp_add]; ring_nf
          calc (Real.exp A / ‖lam‖ ^ 2) * ((Real.exp A * maxModulus h r) *
                ((-Real.log (1 - r)) / r))
              = ((Real.exp A * Real.exp A) / ‖lam‖ ^ 2) * maxModulus h r *
                  ((-Real.log (1 - r)) / r) := by ring
            _ = (Real.exp (2 * A) / ‖lam‖ ^ 2) * maxModulus h r *
                  ((-Real.log (1 - r)) / r) := by rw [hexp2]
  exact (norm_add_le _ _).trans (add_le_add hterm1 (by simpa [A, mul_assoc] using hterm2))

private lemma memWeightedInfty_cesaroImagAxisStep {lam : ℂ} (hre0 : lam.re = 0) (hlam0 : lam ≠ 0)
    (k : ℕ) (f : WeightedHolomorphicInfty (logWeight k))
    (hm : ((zeroMultiplicityAtOrigin f.toHolomorphic : ℕ) : ℝ) > (1 / lam).re - 1)
    {z : ℂ} (hz1 : ‖z‖ < 1) :
    logWeight (k + 1) ‖z‖ *
        ‖toFunC (cesaroResolventFormula f.toHolomorphic lam hlam0 hm) z‖ ≤
      (‖lam‖⁻¹ +
        Real.exp (2 * |(1 / lam).im| * Real.pi) /
          (‖lam‖ ^ 2 * (1 - Real.exp (-1)))) * ‖f‖ := by
  let r₀ : ℝ := 1 - Real.exp (-1)
  let B : ℝ := Real.exp (2 * |(1 / lam).im| * Real.pi) / ‖lam‖ ^ 2
  let C_lam : ℝ := ‖lam‖⁻¹ + B * r₀⁻¹
  have hB_nn : 0 ≤ B := by positivity
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith [Real.exp_pos (-1 : ℝ)]
  let Rf : HolomorphicOnDisc := cesaroResolventFormula f.toHolomorphic lam hlam0 hm
  have hge_bd : ∀ w : ℂ, r₀ ≤ ‖w‖ → ‖w‖ < 1 →
      logWeight (k + 1) ‖w‖ * ‖toFunC Rf w‖ ≤ C_lam * ‖f‖ := by
    intro w hw0 hw1
    have hw_pos : 0 < ‖w‖ := hr₀_pos.trans_le hw0
    have hmax_Rf := (norm_le_maxModulus Rf hw1).trans
      (maxModulus_cesaroResolventFormula_re_eq_zero_le f.toHolomorphic hre0 hlam0 hm hw_pos hw1)
    have hmax_f : maxModulus f.toHolomorphic ‖w‖ ≤ ‖f‖ / logWeight k ‖w‖ := by
      refine (maxModulus_le_iff f.toHolomorphic hw_pos.le hw1).mpr fun u hu ↦ ?_
      have hle := WeightedHolomorphicInfty.norm_toFunC_le_div_of_norm_le f (norm_nonneg u)
        (by rwa [hu]) le_rfl
      rwa [hu] at hle
    have hlog_pos : 0 < logWeight k ‖w‖ := logWeight_pos k hw1
    have hwt_succ_le : logWeight (k + 1) ‖w‖ ≤ logWeight k ‖w‖ :=
      logWeight_antitone_step k ⟨hw_pos.le, hw1⟩
    have hbase : logBaseWeight ‖w‖ = (-Real.log (1 - ‖w‖))⁻¹ :=
      logBaseWeight_eq_inv_neg_log_of_ge hw0 hw1
    have hlog_neg : Real.log (1 - ‖w‖) < 0 := Real.log_neg (by linarith) (by linarith)
    have hpart1 : logWeight (k + 1) ‖w‖ * (maxModulus f.toHolomorphic ‖w‖ / ‖lam‖) ≤
        ‖lam‖⁻¹ * ‖f‖ := by
      calc logWeight (k + 1) ‖w‖ * (maxModulus f.toHolomorphic ‖w‖ / ‖lam‖)
          ≤ logWeight k ‖w‖ * ((‖f‖ / logWeight k ‖w‖) / ‖lam‖) :=
            mul_le_mul hwt_succ_le
              (div_le_div_of_nonneg_right hmax_f (norm_nonneg lam))
              (div_nonneg (maxModulus_nonneg _ hw_pos.le hw1) (norm_nonneg lam)) hlog_pos.le
        _ = ‖lam‖⁻¹ * ‖f‖ := by field_simp [hlog_pos.ne']
    have hpart2 : logWeight (k + 1) ‖w‖ *
        (B * maxModulus f.toHolomorphic ‖w‖ * ((-Real.log (1 - ‖w‖)) / ‖w‖)) ≤
        (B * r₀⁻¹) * ‖f‖ := by
      have h1 : logWeight (k + 1) ‖w‖ *
          (B * maxModulus f.toHolomorphic ‖w‖ * ((-Real.log (1 - ‖w‖)) / ‖w‖)) ≤
          logWeight (k + 1) ‖w‖ *
            (B * (‖f‖ / logWeight k ‖w‖) * ((-Real.log (1 - ‖w‖)) / ‖w‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_f hB_nn)
            (div_nonneg (by linarith) hw_pos.le))
          (logWeight_pos (k + 1) hw1).le
      have hcancel : logWeight (k + 1) ‖w‖ *
          (B * (‖f‖ / logWeight k ‖w‖) * ((-Real.log (1 - ‖w‖)) / ‖w‖)) =
          (B * ‖w‖⁻¹) * ‖f‖ := by
        rw [logWeight_succ, hbase]
        field_simp [hlog_pos.ne', hlog_neg.ne, hw_pos.ne']
      rw [hcancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inv_anti₀ hr₀_pos hw0) hB_nn) (norm_nonneg f))
    calc logWeight (k + 1) ‖w‖ * ‖toFunC Rf w‖
        ≤ logWeight (k + 1) ‖w‖ *
            (maxModulus f.toHolomorphic ‖w‖ / ‖lam‖ +
              B * maxModulus f.toHolomorphic ‖w‖ * ((-Real.log (1 - ‖w‖)) / ‖w‖)) :=
          mul_le_mul_of_nonneg_left hmax_Rf (logWeight_pos (k + 1) hw1).le
      _ ≤ ‖lam‖⁻¹ * ‖f‖ + (B * r₀⁻¹) * ‖f‖ := by
          rw [mul_add]; exact add_le_add hpart1 hpart2
      _ = C_lam * ‖f‖ := by dsimp [C_lam]; ring
  have hr₀_max : maxModulus Rf r₀ ≤ C_lam * ‖f‖ := by
    refine (maxModulus_le_iff Rf hr₀_pos.le hr₀_lt).mpr fun w hw ↦ ?_
    have hbd := hge_bd w hw.ge (hw ▸ hr₀_lt)
    have hwt : logWeight (k + 1) r₀ = 1 := by
      rw [logWeight_apply, logBaseWeight_eq_one_of_le (le_refl r₀), one_pow]
    rwa [hw, hwt, one_mul] at hbd
  have hC_eq : C_lam =
      ‖lam‖⁻¹ +
        Real.exp (2 * |(1 / lam).im| * Real.pi) /
          (‖lam‖ ^ 2 * (1 - Real.exp (-1))) := by
    dsimp [C_lam, B, r₀]; rw [div_mul_eq_div_div]; ring
  rw [← hC_eq]
  rcases le_or_gt r₀ ‖z‖ with hz0 | hz0
  · exact hge_bd z hz0 hz1
  · have hnorm_z : ‖toFunC Rf z‖ ≤ C_lam * ‖f‖ :=
      (norm_le_maxModulus_of_norm_le Rf hz0.le hr₀_lt).trans hr₀_max
    have hwt_le : logWeight (k + 1) ‖z‖ ≤ 1 := logWeight_le_one (k + 1) hz1
    calc logWeight (k + 1) ‖z‖ * ‖toFunC Rf z‖
        ≤ 1 * (C_lam * ‖f‖) := mul_le_mul hwt_le hnorm_z (norm_nonneg _) zero_le_one
      _ = C_lam * ‖f‖ := one_mul _

/-- The punctured imaginary axis $\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda = 0,\ \lambda \ne
0\}$ is contained in the resolvent set $\rho(\mathsf{C}; VH(\mathbb{D}))$. -/
theorem mem_lchsResolventSet_cesaroLogCLM_of_re_eq_zero {lam : ℂ} (hre0 : lam.re = 0)
    (hlam0 : lam ≠ 0) :
    lam ∈ lchsResolventSet cesaroLogCLM := by
  have hinv_re0 : (1 / lam).re = 0 := by rw [one_div, Complex.inv_re, hre0, zero_div]
  have hnat : ∀ n : ℕ, lam ≠ 1 / (((n + 1 : ℕ) : ℂ)) := by
    intro n heq
    have hn0 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hpos : 0 < (1 / (((n + 1 : ℕ) : ℂ))).re := by
      rw [one_div, Complex.inv_re, Complex.natCast_re]
      exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (Complex.normSq_pos.mpr hn0)
    rw [heq] at hre0
    linarith
  have hinj := injective_sub_cesaroHolomorphicCLM hnat
  have hm_all : ∀ g : HolomorphicOnDisc,
      ((zeroMultiplicityAtOrigin g : ℕ) : ℝ) > (1 / lam).re - 1 :=
    fun g ↦ by linarith [Nat.cast_nonneg (α := ℝ) (zeroMultiplicityAtOrigin g)]
  let R_hol : HolomorphicOnDisc → HolomorphicOnDisc :=
    fun g ↦ cesaroResolventFormula g lam hlam0 (hm_all g)
  have hR_eq : ∀ g : HolomorphicOnDisc,
      (lam • ContinuousLinearMap.id ℂ HolomorphicOnDisc - cesaroHolomorphicCLM) (R_hol g) = g :=
    fun g ↦ cesaroResolventFormula_eq g lam hlam0 (hm_all g)
  have hR_add : ∀ g₁ g₂ : HolomorphicOnDisc, R_hol (g₁ + g₂) = R_hol g₁ + R_hol g₂ :=
    fun g₁ g₂ ↦ hinj (by rw [map_add, hR_eq, hR_eq, hR_eq])
  have hR_smul : ∀ (c : ℂ) (g : HolomorphicOnDisc), R_hol (c • g) = c • R_hol g :=
    fun c g ↦ hinj (by rw [map_smul, hR_eq, hR_eq])
  let C_lam : ℝ :=
    ‖lam‖⁻¹ +
      Real.exp (2 * |(1 / lam).im| * Real.pi) / (‖lam‖ ^ 2 * (1 - Real.exp (-1)))
  let stepCLM (k : ℕ) :
      WeightedHolomorphicInfty (logWeight k) →L[ℂ]
        WeightedHolomorphicInfty (logWeight (k + 1)) :=
    let toLin : WeightedHolomorphicInfty (logWeight k) →ₗ[ℂ]
        WeightedHolomorphicInfty (logWeight (k + 1)) :=
      { toFun := fun f ↦
          ⟨⟨R_hol f.toHolomorphic,
            (mem_weightedInftySubmodule_iff (logWeight (k + 1))).mpr
              (memWeightedInfty_iff.mpr ⟨C_lam * ‖f‖, fun z hz ↦
                memWeightedInfty_cesaroImagAxisStep hre0 hlam0 k f (hm_all _) hz⟩)⟩⟩
        map_add' := fun f g ↦ WeightedHolomorphicInfty.ext (by
          change R_hol (f + g).toHolomorphic = _
          rw [WeightedHolomorphicInfty.toHolomorphic_add, hR_add]; rfl)
        map_smul' := fun c f ↦ WeightedHolomorphicInfty.ext (by
          change R_hol (c • f).toHolomorphic = _
          rw [WeightedHolomorphicInfty.toHolomorphic_smul, hR_smul]; rfl) }
    LinearMap.mkContinuous toLin C_lam fun f ↦
      WeightedHolomorphicInfty.norm_le_iff.mpr fun z hz ↦
        memWeightedInfty_cesaroImagAxisStep hre0 hlam0 k f (hm_all _) hz
  have hmem_log : ∀ f : LogGrowthHolomorphic, R_hol f.toHolomorphic ∈ logGrowthSubmodule :=
    fun f ↦ by
      obtain ⟨k, hk⟩ := mem_logGrowthSubmodule_iff.mp f.toSubtype.2
      exact mem_logGrowthSubmodule_iff.mpr ⟨k + 1,
        (stepCLM k ⟨⟨f.toHolomorphic,
          (mem_weightedInftySubmodule_iff (logWeight k)).mpr hk⟩⟩).toSubtype.2⟩
  let R_lin : LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic :=
    { toFun := fun f ↦ ⟨⟨R_hol f.toHolomorphic, hmem_log f⟩⟩
      map_add' := fun f g ↦ LogGrowthHolomorphic.ext (by
        change R_hol (f + g).toHolomorphic = _
        rw [LogGrowthHolomorphic.toHolomorphic_add, hR_add]; rfl)
      map_smul' := fun c f ↦ LogGrowthHolomorphic.ext (by
        change R_hol (c • f).toHolomorphic = _
        rw [LogGrowthHolomorphic.toHolomorphic_smul, hR_smul]; rfl) }
  let R : LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic :=
    { toLinearMap := R_lin
      cont := (isLBSystem_logGrowth.continuous_linearMap_iff_forall_exists_step
        isLBSystem_logGrowth R_lin).mpr fun k ↦
        ⟨k + 1, stepCLM k, LinearMap.ext fun _ ↦ LogGrowthHolomorphic.ext rfl⟩ }
  have hR_toHol : ∀ f : LogGrowthHolomorphic, (R f).toHolomorphic = R_hol f.toHolomorphic :=
    fun _ ↦ rfl
  refine mem_lchsResolventSet_iff_exists_inv.mpr ⟨R, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun f ↦ LogGrowthHolomorphic.ext ?_
    change ((lam • ContinuousLinearMap.id ℂ LogGrowthHolomorphic - cesaroLogCLM)
      (R f)).toHolomorphic = f.toHolomorphic
    rw [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, LogGrowthHolomorphic.toHolomorphic_sub,
      LogGrowthHolomorphic.toHolomorphic_smul, toHolomorphic_cesaroLogCLM, hR_toHol]
    exact hR_eq f.toHolomorphic
  · refine ContinuousLinearMap.ext fun f ↦ LogGrowthHolomorphic.ext (hinj ?_)
    change (lam • ContinuousLinearMap.id ℂ HolomorphicOnDisc - cesaroHolomorphicCLM)
      (R ((lam • ContinuousLinearMap.id ℂ LogGrowthHolomorphic - cesaroLogCLM) f)).toHolomorphic =
      (lam • ContinuousLinearMap.id ℂ HolomorphicOnDisc - cesaroHolomorphicCLM) f.toHolomorphic
    rw [hR_toHol, hR_eq, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, LogGrowthHolomorphic.toHolomorphic_sub,
      LogGrowthHolomorphic.toHolomorphic_smul, toHolomorphic_cesaroLogCLM]
    rfl

end ImaginaryAxisResolvent

/-! ### Full Spectrum of $\mathsf{C}$ on $VH(\mathbb{D})$ (Theorem 2.4) -/

section FullSpectrumCesaro

/-- The spectrum of the classical Cesàro operator $\mathsf{C}$ on $VH(\mathbb{D})$ is
$\sigma(\mathsf{C}; VH(\mathbb{D})) = \{0\} \cup \{\lambda \in \mathbb{C} :
\mathrm{Re}\,\lambda > 0\}$. -/
theorem lchsSpectrum_cesaroLogCLM :
    lchsSpectrum cesaroLogCLM = {0} ∪ {lam : ℂ | 0 < lam.re} := by
  ext lam
  constructor
  · intro hmem
    rcases lt_trichotomy lam.re 0 with hneg | hzero | hpos
    · exact False.elim ((mem_lchsSpectrum_iff.mp hmem)
        (mem_lchsResolventSet_cesaroLogCLM_of_re_neg hneg))
    · by_cases h0 : lam = 0
      · exact Or.inl h0
      · exact False.elim ((mem_lchsSpectrum_iff.mp hmem)
          (mem_lchsResolventSet_cesaroLogCLM_of_re_eq_zero hzero h0))
    · exact Or.inr hpos
  · rintro (rfl | hpos)
    · exact zero_mem_lchsSpectrum_cesaroLogCLM
    · exact mem_lchsSpectrum_cesaroLogCLM_of_re_pos hpos

/-- Combined point-spectrum and full-spectrum characterization of the classical Cesàro operator
$\mathsf{C}$ on $VH(\mathbb{D})$:
(i) $\sigma_{\mathrm{pt}}(\mathsf{C}; VH(\mathbb{D})) = \emptyset$, and
(ii) $\sigma(\mathsf{C}; VH(\mathbb{D})) = \{0\} \cup \{\lambda \in \mathbb{C} :
\mathrm{Re}\,\lambda > 0\}$. -/
theorem spectrumCesaro :
    pointSpectrum cesaroLogCLM = ∅ ∧
      lchsSpectrum cesaroLogCLM = {0} ∪ {lam : ℂ | 0 < lam.re} :=
  ⟨pointSpectrum_cesaroLogCLM, lchsSpectrum_cesaroLogCLM⟩

end FullSpectrumCesaro

end Papers.arxiv_2409_11371
