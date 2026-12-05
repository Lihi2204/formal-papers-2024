module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Segert, "A proof that HT is more
   likely to outnumber HH than vice versa in a sequence of n coin flips", arXiv:2405.16660,
   https://arxiv.org/abs/2405.16660v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2405_16660.Basic

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Combinatorics.Analytic.DeltaTransfer
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2405_16660.GeneratingFunction
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Asymptotic Analysis of Coin-Flip Win-Probability Differences

This module formalizes the Darboux / singularity-transfer asymptotic analysis of the win-probability
differences $\Delta_n = P_n(\mathrm{Bob}) - P_n(\mathrm{Alice})$ and shifted coefficients
$d_n = 2^n \Delta_n + 1/2$ from Simon Segert's preprint `arXiv:2405.16660v1`:

1. **Shifted generating function and Taylor coefficients**: series identities `hasSum_fTilde` and
   `hasSum_fTildeReal` on $|t| < 1/2$, formal power series `hasFPowerSeriesAt_fTilde`, and
   coefficient extraction `taylorCoeff_fTilde`.
2. **Holomorphic continuation**: the auxiliary factor `fTildeExt` extending
   $\tilde{f}(z)\sqrt{1/2 - z}$ holomorphically to the larger disc $|z| < 3/5$, and the
   $\Delta$-domain continuation `fTildeDelta` on `rescaledDeltaDomain (1 / 2) (π / 4) (6 / 5)`.
3. **Asymptotic expansion**: singularity-transfer estimates for `dSeq n / 2^n` via half-integer
   binomial coefficients and Gamma ratios, leading to
   $\Delta_n = \frac{1}{2\sqrt{n\pi}} + O(n^{-3/2})$, asymptotic equivalence
   `winProbDiff_isEquivalent`, and `tendsto_winProbDiff_zero`.

## Main declarations

- `Papers.arxiv_2405_16660.hasSum_fTilde`, `Papers.arxiv_2405_16660.hasSum_fTildeReal`,
  `Papers.arxiv_2405_16660.hasFPowerSeriesAt_fTilde`,
  `Papers.arxiv_2405_16660.taylorCoeff_fTilde`
- `Papers.arxiv_2405_16660.fTildeExt`, `Papers.arxiv_2405_16660.fTildeDelta`,
  `Papers.arxiv_2405_16660.analyticOnNhd_fTildeExt`,
  `Papers.arxiv_2405_16660.fTilde_mul_sqrt_eq_fTildeExt`,
  `Papers.arxiv_2405_16660.exists_holomorphic_extension_fTilde_mul_sqrt`,
  `Papers.arxiv_2405_16660.differentiableOn_fTildeDelta`,
  `Papers.arxiv_2405_16660.fTildeDelta_eq_fTilde_of_norm_lt_half`
- `Papers.arxiv_2405_16660.dSeq_div_two_pow_sub_choose_isBigO`,
  `Papers.arxiv_2405_16660.choose_sub_one_half_eq_gamma_ratio`,
  `Papers.arxiv_2405_16660.dSeq_div_two_pow_sub_gamma_ratio_isBigO`,
  `Papers.arxiv_2405_16660.gamma_ratio_half_sub_inv_sqrt_isBigO`,
  `Papers.arxiv_2405_16660.winProbDiff_sub_isBigO`,
  `Papers.arxiv_2405_16660.winProbDiff_isEquivalent`,
  `Papers.arxiv_2405_16660.tendsto_winProbDiff_zero`

## Source correspondence

- `main.tex` (`arXiv:2405.16660v1`, Section 4.1, lines 351–362):
  - Generating function for `d_n`: `hasSum_fTilde`, `hasSum_fTildeReal`, `hasFPowerSeriesAt_fTilde`,
    `taylorCoeff_fTilde`.
  - Holomorphic extension of `\tilde{f}(t)\sqrt{1/2 - t}`: `fTildeExt`, `analyticOnNhd_fTildeExt`,
    `fTilde_mul_sqrt_eq_fTildeExt`, `exists_holomorphic_extension_fTilde_mul_sqrt`.
  - Darboux asymptotic forms (Equations (35a), (35b), and (36)):
    `dSeq_div_two_pow_sub_choose_isBigO`, `choose_sub_one_half_eq_gamma_ratio`,
    `dSeq_div_two_pow_sub_gamma_ratio_isBigO`, `gamma_ratio_half_sub_inv_sqrt_isBigO`,
    `winProbDiff_sub_isBigO`, `winProbDiff_isEquivalent`, `tendsto_winProbDiff_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_16660

open Asymptotics Combinatorics.Analytic Filter Metric Set Topology
open scoped BigOperators Nat Real

section ShiftedGeneratingFunction

private lemma hasFPowerSeriesOnBall_of_hasSum_ball
    {f : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ y : ℂ, ‖y‖ < R → HasSum (fun n : ℕ ↦ c n * y ^ n) (f y)) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
    ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr'
      exact hr'
    have hs := hsum (r' : ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg r'.2] using hr'_lt)
    have hbd : Tendsto (fun n : ℕ ↦ ‖c n * (r' : ℂ) ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦ ‖c n * (r' : ℂ) ^ n‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle : ‖c n * (r' : ℂ) ^ n‖ ≤ C := by
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖c k * (r' : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right (1 : ℝ) _)
      · have := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact this.le.trans (le_max_left _ _)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r'.2] using hle
  · have hy_lt : ‖y‖ < R := by
      rw [Metric.mem_eball, edist_dist, Complex.dist_eq, sub_zero,
        ENNReal.ofReal_lt_ofReal_iff hR] at hy
      exact hy
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hsum y hy_lt

private lemma hasFPowerSeriesOnBall_iteratedDeriv_div_factorial {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) = c n := by
  have hfac := hf.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

/-- Complex generating function identity for the shifted sequence `dSeq`: on `‖t‖ < 1 / 2`,
`∑' n, d_n t^n = \tilde{f}(t)`. -/
theorem hasSum_fTilde {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (dSeq n : ℂ) * t ^ n) (fTilde t) := by
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℂ) * t ^ n) (1 / (2 * (1 - t))) := by
    have hg := (hasSum_geometric_of_norm_lt_one (by linarith : ‖t‖ < 1)).mul_left (1 / 2 : ℂ)
    refine hg.trans_eq ?_
    rw [one_div, one_div, mul_inv, mul_comm]
  have hsum := (gen_func_thm ht).add hgeom
  have hval : genFunc t + 1 / (2 * (1 - t)) = fTilde t := by
    rw [genFunc_eq_fTilde_sub, sub_add_cancel]
  rw [hval] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [dSeq_def]
  push_cast
  rw [mul_pow]
  ring

/-- `tsum` form of `hasSum_fTilde` on `‖t‖ < 1 / 2`. -/
theorem tsum_fTilde_eq {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    (∑' n : ℕ, (dSeq n : ℂ) * t ^ n) = fTilde t :=
  (hasSum_fTilde ht).tsum_eq

/-- Real generating function identity for the shifted sequence `dSeq`: on `|t| < 1 / 2`,
`∑' n, d_n t^n = \tilde{f}(t)`. -/
theorem hasSum_fTildeReal {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ dSeq n * t ^ n) (fTildeReal t) := by
  have hc := hasSum_fTilde (t := (t : ℂ)) (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht)
  have hcast : HasSum (fun n : ℕ ↦ ((dSeq n * t ^ n : ℝ) : ℂ)) ((fTildeReal t : ℝ) : ℂ) := by
    rw [ofReal_fTildeReal ht]
    exact hc.congr_fun fun n ↦ by push_cast; rfl
  exact Complex.hasSum_ofReal.mp hcast

/-- `tsum` form of `hasSum_fTildeReal` on `|t| < 1 / 2`. -/
theorem tsum_fTildeReal_eq {t : ℝ} (ht : |t| < 1 / 2) :
    (∑' n : ℕ, dSeq n * t ^ n) = fTildeReal t :=
  (hasSum_fTildeReal ht).tsum_eq

/-- `fTilde` admits the formal power series with scalar coefficients `dSeq` on `ball 0 (1 / 2)`. -/
theorem hasFPowerSeriesOnBall_fTilde :
    HasFPowerSeriesOnBall fTilde (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (dSeq n : ℂ)))
      0 (ENNReal.ofReal (1 / 2)) :=
  hasFPowerSeriesOnBall_of_hasSum_ball (by norm_num) fun _ hy ↦ hasSum_fTilde hy

/-- `fTilde` admits the formal power series with scalar coefficients `dSeq` at `0`. -/
theorem hasFPowerSeriesAt_fTilde :
    HasFPowerSeriesAt fTilde (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (dSeq n : ℂ))) 0 :=
  hasFPowerSeriesOnBall_fTilde.hasFPowerSeriesAt

/-- The `n`-th Taylor coefficient of `fTilde` at `0` equals `dSeq n`. -/
theorem taylorCoeff_fTilde (n : ℕ) :
    iteratedDeriv n fTilde 0 / (n.factorial : ℂ) = (dSeq n : ℂ) :=
  hasFPowerSeriesOnBall_iteratedDeriv_div_factorial hasFPowerSeriesOnBall_fTilde n

end ShiftedGeneratingFunction

section HolomorphicContinuation

/-- Holomorphic extension of `t ↦ \tilde{f}(t) √(1 / 2 - t)` to the disc `‖z‖ < 3 / 5`,
defined by `(2 * √2)⁻¹ * ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-1 / 2)`. -/
noncomputable def fTildeExt (z : ℂ) : ℂ :=
  (2 * (Real.sqrt 2 : ℂ))⁻¹ * ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-(1 / 2 : ℂ))

/-- Definitional unfolding of `fTildeExt`. -/
theorem fTildeExt_def (z : ℂ) :
    fTildeExt z =
      (2 * (Real.sqrt 2 : ℂ))⁻¹ * ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-(1 / 2 : ℂ)) :=
  rfl

/-- Analytic continuation of `fTilde` from `‖z‖ < 1 / 2` to the $\Delta$-domain around `ρ = 1 / 2`,
defined by `(1 / 2) * (1 - z / (1 / 2)) ^ (-1 / 2) * ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-1 / 2)`.
-/
noncomputable def fTildeDelta (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) *
    ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-(1 / 2 : ℂ))

/-- Definitional unfolding of `fTildeDelta`. -/
theorem fTildeDelta_def (z : ℂ) :
    fTildeDelta z = (1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) *
      ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-(1 / 2 : ℂ)) :=
  rfl

/-- Exact bridge relating `fTildeDelta` and `fTildeExt`. -/
theorem fTildeDelta_eq_sqrt_two_mul_fTildeExt (z : ℂ) :
    fTildeDelta z = (Real.sqrt 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) * fTildeExt z := by
  rw [fTildeDelta_def, fTildeExt_def]
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hconst : (Real.sqrt 2 : ℂ) * (2 * (Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
    field_simp
  calc (1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) *
        ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-(1 / 2 : ℂ))
      = ((Real.sqrt 2 : ℂ) * (2 * (Real.sqrt 2 : ℂ))⁻¹) *
          (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) *
          ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-(1 / 2 : ℂ)) := by rw [hconst]
    _ = (Real.sqrt 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) *
          ((2 * (Real.sqrt 2 : ℂ))⁻¹ * ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-(1 / 2 : ℂ))) := by
        ring

private lemma norm_auxPoly_sub_one_lt_one {z : ℂ} (hz : ‖z‖ < 3 / 5) :
    ‖(1 - z) * (2 * z ^ 2 + z + 1) - 1‖ < 1 := by
  have hid : (1 - z) * (2 * z ^ 2 + z + 1) - 1 = z ^ 2 - 2 * z ^ 3 := by ring
  rw [hid]
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hpow2 : ‖z‖ ^ 2 < (3 / 5 : ℝ) ^ 2 := by nlinarith
  have hpow3 : ‖z‖ ^ 3 < (3 / 5 : ℝ) ^ 3 := by
    calc ‖z‖ ^ 3 = ‖z‖ ^ 2 * ‖z‖ := by ring
      _ < (3 / 5 : ℝ) ^ 2 * (3 / 5) := by
          rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
          · rw [← hz0]; norm_num
          · exact mul_lt_mul'' hpow2 hz (by positivity) hz_nn
      _ = (3 / 5 : ℝ) ^ 3 := by ring
  calc ‖z ^ 2 - 2 * z ^ 3‖ ≤ ‖z ^ 2‖ + ‖2 * z ^ 3‖ := norm_sub_le _ _
    _ = ‖z‖ ^ 2 + 2 * ‖z‖ ^ 3 := by simp [norm_pow]
    _ < (3 / 5 : ℝ) ^ 2 + 2 * (3 / 5 : ℝ) ^ 3 := by linarith
    _ = 99 / 125 := by norm_num
    _ < 1 := by norm_num

private lemma re_pos_auxPoly_of_norm_lt {z : ℂ} (hz : ‖z‖ < 3 / 5) :
    0 < ((1 - z) * (2 * z ^ 2 + z + 1)).re :=
  TauCeti.re_pos_of_norm_sub_one_lt_one (norm_auxPoly_sub_one_lt_one hz)

private lemma auxPoly_mem_slitPlane_of_norm_lt {z : ℂ} (hz : ‖z‖ < 3 / 5) :
    (1 - z) * (2 * z ^ 2 + z + 1) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_pos_auxPoly_of_norm_lt hz))

private lemma re_pos_one_sub_two_mul_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    0 < (1 - 2 * z).re := by
  refine TauCeti.re_pos_of_norm_sub_one_lt_one ?_
  have hid : (1 - 2 * z) - 1 = -(2 * z) := by ring
  rw [hid, norm_neg, norm_mul, Complex.norm_ofNat]
  linarith

private lemma sqrt_mul_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.sqrt (a * b) = Complex.sqrt a * Complex.sqrt b := by
  set u : ℂ := Complex.sqrt a
  set v : ℂ := Complex.sqrt b
  have hu_pos : 0 < u.re :=
    (Complex.sqrt_re_pos_iff a).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl ha))
  have hv_pos : 0 < v.re :=
    (Complex.sqrt_re_pos_iff b).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl hb))
  have hua : u ^ 2 = a := Complex.sq_sqrt a
  have hvb : v ^ 2 = b := Complex.sq_sqrt b
  have hua_re : u.re ^ 2 - u.im ^ 2 = a.re := by
    have := congrArg Complex.re hua
    simpa [sq, Complex.mul_re] using this
  have hvb_re : v.re ^ 2 - v.im ^ 2 = b.re := by
    have := congrArg Complex.re hvb
    simpa [sq, Complex.mul_re] using this
  have huv_re_pos : 0 < (u * v).re := by
    have hsq_pos : 0 < (u.re * v.re) ^ 2 - (u.im * v.im) ^ 2 := by
      have hid : (u.re * v.re) ^ 2 - (u.im * v.im) ^ 2 =
          (u.re ^ 2 - u.im ^ 2) * v.re ^ 2 + u.im ^ 2 * (v.re ^ 2 - v.im ^ 2) := by ring
      rw [hid, hua_re, hvb_re]
      have h1 : 0 < a.re * v.re ^ 2 := mul_pos ha (pow_pos hv_pos 2)
      have h2 : 0 ≤ u.im ^ 2 * b.re := mul_nonneg (sq_nonneg u.im) hb.le
      linarith
    have hprod_pos : 0 < u.re * v.re := mul_pos hu_pos hv_pos
    by_contra hle
    push Not at hle
    have huv_sub : u.re * v.re - u.im * v.im ≤ 0 := by simpa [Complex.mul_re] using hle
    have huv_add : 0 < u.re * v.re + u.im * v.im := by linarith
    have hmul_np : (u.re * v.re - u.im * v.im) * (u.re * v.re + u.im * v.im) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg huv_sub huv_add.le
    linarith [show (u.re * v.re - u.im * v.im) * (u.re * v.re + u.im * v.im) =
      (u.re * v.re) ^ 2 - (u.im * v.im) ^ 2 by ring]
  have hsq_eq : (Complex.sqrt (a * b)) ^ 2 = (u * v) ^ 2 := by
    rw [Complex.sq_sqrt, mul_pow, hua, hvb]
  have hfac : (Complex.sqrt (a * b) - u * v) * (Complex.sqrt (a * b) + u * v) = 0 := by
    linear_combination hsq_eq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hneg : Complex.sqrt (a * b) = -(u * v) := eq_neg_of_add_eq_zero_left h
    have hre := congrArg Complex.re hneg
    rw [Complex.neg_re] at hre
    linarith [Complex.sqrt_re_nonneg (a * b)]

private lemma one_div_sqrt_eq_cpow_neg_half (w : ℂ) :
    1 / Complex.sqrt w = w ^ (-(1 / 2 : ℂ)) := by
  rw [one_div, Complex.sqrt, ← Complex.cpow_neg]
  congr 1
  norm_num

/-- `fTildeExt` is complex-differentiable on the open disc `Metric.ball 0 (3 / 5)`. -/
theorem differentiableOn_fTildeExt :
    DifferentiableOn ℂ fTildeExt (Metric.ball (0 : ℂ) (3 / 5)) := by
  have hpoly : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) * (2 * z ^ 2 + z + 1))
      (Metric.ball (0 : ℂ) (3 / 5)) := by fun_prop
  have hcpow : DifferentiableOn ℂ (fun z : ℂ ↦ ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-(1 / 2 : ℂ)))
      (Metric.ball (0 : ℂ) (3 / 5)) :=
    hpoly.cpow_const fun z hz ↦
      auxPoly_mem_slitPlane_of_norm_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  exact hcpow.const_mul (2 * (Real.sqrt 2 : ℂ))⁻¹

/-- `fTildeExt` is holomorphic (`AnalyticOnNhd`) on the open disc `Metric.ball 0 (3 / 5)`. -/
theorem analyticOnNhd_fTildeExt :
    AnalyticOnNhd ℂ fTildeExt (Metric.ball (0 : ℂ) (3 / 5)) :=
  differentiableOn_fTildeExt.analyticOnNhd Metric.isOpen_ball

/-- On `‖t‖ < 1 / 2`, `fTilde t * Complex.sqrt (1 / 2 - t)` agrees with `fTildeExt t`. -/
theorem fTilde_mul_sqrt_eq_fTildeExt {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    fTilde t * Complex.sqrt (1 / 2 - t) = fTildeExt t := by
  have h12 : 0 < (1 - 2 * t).re := re_pos_one_sub_two_mul_of_norm_lt_half ht
  have hQ : 0 < ((1 - t) * (2 * t ^ 2 + t + 1)).re :=
    re_pos_auxPoly_of_norm_lt (ht.trans (by norm_num))
  have hhalf_re : 0 < ((1 / 2 : ℝ) : ℂ).re := by norm_num
  have hfac1 : (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) =
      (1 - 2 * t) * ((1 - t) * (2 * t ^ 2 + t + 1)) := by ring
  have hfac2 : (1 / 2 : ℂ) - t = (1 - 2 * t) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hsqrt1 : Complex.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)) =
      Complex.sqrt (1 - 2 * t) * Complex.sqrt ((1 - t) * (2 * t ^ 2 + t + 1)) := by
    rw [hfac1]
    exact sqrt_mul_of_re_pos h12 hQ
  have hsqrt2 : Complex.sqrt (1 / 2 - t) =
      Complex.sqrt (1 - 2 * t) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [hfac2, sqrt_mul_of_re_pos h12 hhalf_re, complex_sqrt_ofReal_of_nonneg (by norm_num),
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsne : Complex.sqrt (1 - 2 * t) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hsre := (Complex.sqrt_re_pos_iff (1 - 2 * t)).mpr
      (Complex.mem_slitPlane_iff.mpr (Or.inl h12))
    rw [Complex.zero_re] at hre
    linarith
  have hQne : Complex.sqrt ((1 - t) * (2 * t ^ 2 + t + 1)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hsre := (Complex.sqrt_re_pos_iff ((1 - t) * (2 * t ^ 2 + t + 1))).mpr
      (Complex.mem_slitPlane_iff.mpr (Or.inl hQ))
    rw [Complex.zero_re] at hre
    linarith
  rw [fTilde_def, fTildeExt_def, hsqrt1, hsqrt2, ← one_div_sqrt_eq_cpow_neg_half]
  push_cast
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

/-- Segert's holomorphic extension observation: there exists `ε > 0` (`ε = 1 / 10`) and a
function `F` holomorphic on `Metric.ball 0 (1 / 2 + ε)` such that
`fTilde z * Complex.sqrt (1 / 2 - z) = F z` on `Metric.ball 0 (1 / 2)`. -/
theorem exists_holomorphic_extension_fTilde_mul_sqrt :
    ∃ ε > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) (1 / 2 + ε)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), fTilde z * Complex.sqrt (1 / 2 - z) = F z := by
  refine ⟨1 / 10, by norm_num, fTildeExt, ?_, ?_⟩
  · simpa only [show (1 / 2 : ℝ) + 1 / 10 = 3 / 5 by norm_num] using analyticOnNhd_fTildeExt
  · intro z hz
    exact fTilde_mul_sqrt_eq_fTildeExt (by simpa [Metric.mem_ball, dist_zero_right] using hz)

/-- The rescaled $\Delta$-domain `rescaledDeltaDomain (1 / 2) (π / 4) (6 / 5)` is contained in
`Metric.ball 0 (3 / 5)`. -/
theorem rescaledDeltaDomain_subset_ball_three_fifths :
    rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5) ⊆ Metric.ball (0 : ℂ) (3 / 5) := by
  intro z hz
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff, norm_div] at hz
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf] at hz
  rw [Metric.mem_ball, dist_zero_right]
  linarith [hz.1]

/-- On the open disc `‖z‖ < 1 / 2`, `fTildeDelta z = fTilde z`. -/
theorem fTildeDelta_eq_fTilde_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    fTildeDelta z = fTilde z := by
  have h12 : 0 < (1 - 2 * z).re := re_pos_one_sub_two_mul_of_norm_lt_half hz
  have hQ : 0 < ((1 - z) * (2 * z ^ 2 + z + 1)).re :=
    re_pos_auxPoly_of_norm_lt (hz.trans (by norm_num))
  have hfac : (1 - z) * (1 - 2 * z) * (2 * z ^ 2 + z + 1) =
      (1 - 2 * z) * ((1 - z) * (2 * z ^ 2 + z + 1)) := by ring
  have hdiv : 1 - z / (1 / 2 : ℂ) = 1 - 2 * z := by ring
  have hsqrt1 : Complex.sqrt ((1 - z) * (1 - 2 * z) * (2 * z ^ 2 + z + 1)) =
      Complex.sqrt (1 - 2 * z) * Complex.sqrt ((1 - z) * (2 * z ^ 2 + z + 1)) := by
    rw [hfac]
    exact sqrt_mul_of_re_pos h12 hQ
  rw [fTildeDelta_def, fTilde_def, hdiv, hsqrt1,
    ← one_div_sqrt_eq_cpow_neg_half (1 - 2 * z),
    ← one_div_sqrt_eq_cpow_neg_half ((1 - z) * (2 * z ^ 2 + z + 1))]
  ring

/-- `fTildeDelta` agrees with `fTilde` on a neighborhood of `0`. -/
theorem fTildeDelta_eventuallyEq_fTilde : fTildeDelta =ᶠ[𝓝 (0 : ℂ)] fTilde := by
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) ?_
  intro z hz
  exact fTildeDelta_eq_fTilde_of_norm_lt_half (by simpa [Metric.mem_ball, dist_zero_right] using hz)

/-- All iterated derivatives of `fTildeDelta` and `fTilde` agree at `0`. -/
theorem iteratedDeriv_fTildeDelta_zero (n : ℕ) :
    iteratedDeriv n fTildeDelta 0 = iteratedDeriv n fTilde 0 :=
  fTildeDelta_eventuallyEq_fTilde.iteratedDeriv_eq n

/-- `fTildeDelta` is complex-differentiable on `rescaledDeltaDomain (1 / 2) (π / 4) (6 / 5)`. -/
theorem differentiableOn_fTildeDelta :
    DifferentiableOn ℂ fTildeDelta (rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5)) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)))
      (rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5)) :=
    ((differentiableOn_const 1).sub (differentiableOn_id.div_const (1 / 2 : ℂ))).cpow_const
      fun z hz ↦ one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (by positivity) hz
  have h2 : DifferentiableOn ℂ fTildeExt
      (rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5)) :=
    differentiableOn_fTildeExt.mono rescaledDeltaDomain_subset_ball_three_fifths
  have heq : fTildeDelta = fun z : ℂ ↦
      (Real.sqrt 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) * fTildeExt z :=
    funext fTildeDelta_eq_sqrt_two_mul_fTildeExt
  rw [heq]
  exact ((h1.const_mul (Real.sqrt 2 : ℂ)).mul h2)

end HolomorphicContinuation

section Asymptotics

private noncomputable def fTildeRem (z : ℂ) : ℂ :=
  fTildeDelta z - (1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ))

private lemma norm_cpow_ofReal_of_ne_zero {w : ℂ} (hw : w ≠ 0) (r : ℝ) :
    ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
  congr 1
  simp [Complex.mul_re, Complex.log_re]

private lemma differentiableOn_fTildeRem :
    DifferentiableOn ℂ fTildeRem (rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5)) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)))
      (rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5)) :=
    (((differentiableOn_const 1).sub (differentiableOn_id.div_const (1 / 2 : ℂ))).cpow_const
      fun z hz ↦ one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (by positivity) hz).const_mul
      (1 / 2 : ℂ)
  exact differentiableOn_fTildeDelta.sub h1

private lemma isBigO_fTildeRem :
    fTildeRem =O[𝓝[rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5)] (1 / 2 : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (1 / 2 : ℂ)‖ ^ (-(-(1 / 2 : ℝ)))) := by
  let U : Set ℂ := rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5)
  let q : ℂ → ℂ := fun z ↦ ((1 - z) * (2 * z ^ 2 + z + 1)) ^ (-(1 / 2 : ℂ)) - 1
  have hq_diff : DifferentiableAt ℂ q (1 / 2 : ℂ) := by
    have hpoly : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z) * (2 * z ^ 2 + z + 1)) (1 / 2 : ℂ) := by
      fun_prop
    have hslit : (1 - (1 / 2 : ℂ)) * (2 * (1 / 2 : ℂ) ^ 2 + 1 / 2 + 1) ∈ Complex.slitPlane :=
      auxPoly_mem_slitPlane_of_norm_lt (by norm_num)
    exact (hpoly.cpow_const hslit).sub (differentiableAt_const 1)
  have hq_val : q (1 / 2 : ℂ) = 0 := by
    have h1 : (1 - (1 / 2 : ℂ)) * (2 * (1 / 2 : ℂ) ^ 2 + 1 / 2 + 1) = 1 := by norm_num
    dsimp only [q]
    rw [h1, Complex.one_cpow, sub_self]
  have hq_O1 : q =O[𝓝 (1 / 2 : ℂ)] (fun z : ℂ ↦ z - 1 / 2) := by
    have hsub := hq_diff.isBigO_sub
    refine hsub.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    change q z - q (1 / 2 : ℂ) = q z
    rw [hq_val, sub_zero]
  have hsub_O : (fun z : ℂ ↦ z - 1 / 2) =O[𝓝 (1 / 2 : ℂ)] (fun z : ℂ ↦ ‖1 - z / (1 / 2 : ℂ)‖) := by
    refine IsBigO.of_bound (1 / 2) (Eventually.of_forall fun z ↦ ?_)
    have hid : z - 1 / 2 = -(1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) := by ring
    rw [hid, norm_mul, norm_neg, Real.norm_of_nonneg (norm_nonneg _)]
    norm_num
  have hq_O2 : q =O[𝓝[U] (1 / 2 : ℂ)] (fun z : ℂ ↦ ‖1 - z / (1 / 2 : ℂ)‖) :=
    (hq_O1.trans hsub_O).mono nhdsWithin_le_nhds
  have hsing_O : (fun z : ℂ ↦ (1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)))
      =O[𝓝[U] (1 / 2 : ℂ)] (fun z : ℂ ↦ ‖1 - z / (1 / 2 : ℂ)‖ ^ (-(1 / 2 : ℝ))) := by
    refine IsBigO.of_bound (1 / 2) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hw_ne : 1 - z / (1 / 2 : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain
        (by positivity) hz)
    have hcp : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, hcp, norm_cpow_ofReal_of_ne_zero hw_ne, Real.norm_of_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _)]
    norm_num
  have hmul : (fun z : ℂ ↦ ((1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ))) * q z)
      =O[𝓝[U] (1 / 2 : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (1 / 2 : ℂ)‖ ^ (-(1 / 2 : ℝ)) * ‖1 - z / (1 / 2 : ℂ)‖) :=
    hsing_O.mul hq_O2
  refine hmul.congr' (Eventually.of_forall fun z ↦ ?_) ?_
  · simp only [fTildeRem, fTildeDelta_def, q]
    ring
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hw_ne : 1 - z / (1 / 2 : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain
        (by positivity) hz)
    have hw_pos : 0 < ‖1 - z / (1 / 2 : ℂ)‖ := norm_pos_iff.mpr hw_ne
    calc ‖1 - z / (1 / 2 : ℂ)‖ ^ (-(1 / 2 : ℝ)) * ‖1 - z / (1 / 2 : ℂ)‖
        = ‖1 - z / (1 / 2 : ℂ)‖ ^ (-(1 / 2 : ℝ)) * ‖1 - z / (1 / 2 : ℂ)‖ ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = ‖1 - z / (1 / 2 : ℂ)‖ ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hw_pos _ _).symm
      _ = ‖1 - z / (1 / 2 : ℂ)‖ ^ (-(-(1 / 2 : ℝ))) := by norm_num

private lemma isBigO_iteratedDeriv_fTildeRem :
    (fun n : ℕ ↦ iteratedDeriv n fTildeRem 0 / (n.factorial : ℂ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ n) := by
  have htr := isBigO_iteratedDeriv_div_factorial_of_deltaDomain
    (by positivity) (by linarith [Real.pi_pos]) (by norm_num) (by norm_num)
    differentiableOn_fTildeRem (-(1 / 2 : ℝ)) isBigO_fTildeRem
  refine htr.congr_right fun n ↦ ?_
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hnorm_half, inv_pow, inv_inv]
  norm_num

private lemma hasFPowerSeriesOnBall_half_mul_one_sub_two_inv_sqrt :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ (1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)))
      (.ofScalars ℂ fun n : ℕ ↦ (1 / 2 : ℂ) * Ring.multichoose (1 / 2 : ℂ) n * (2 : ℂ) ^ n) 0
      (ENNReal.ofReal (1 / 2)) := by
  have hball := Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose (1 / 2 : ℂ)
  refine hasFPowerSeriesOnBall_of_hasSum_ball (by norm_num) fun y hy ↦ ?_
  have hy2 : ‖y / (1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    linarith
  have hy2_eb : y / (1 / 2 : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, Complex.dist_eq, sub_zero, ENNReal.ofReal_lt_one]
    exact hy2
  have hpow : 1 / (1 - y / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (1 - y / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) := by
    rw [one_div, Complex.cpow_neg]
  have hsum := (hball.hasSum hy2_eb).mul_left (1 / 2 : ℂ)
  rw [zero_add, hpow] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    show y / (1 / 2 : ℂ) = 2 * y by ring, mul_pow]
  ring

private lemma multichoose_one_half_complex_eq_choose (n : ℕ) :
    Ring.multichoose (1 / 2 : ℂ) n = ((Ring.choose ((n : ℝ) - 1 / 2) n : ℝ) : ℂ) := by
  have hreal : Ring.multichoose (1 / 2 : ℝ) n = Ring.choose ((n : ℝ) - 1 / 2) n := by
    rw [Ring.multichoose_eq]
    congr 1
    ring
  rw [← hreal, Ring.multichoose_eq_prod_range_div_factorial (1 / 2 : ℂ) n,
    Ring.multichoose_eq_prod_range_div_factorial (1 / 2 : ℝ) n]
  push_cast
  rfl

private lemma taylorCoeff_fTildeRem (n : ℕ) :
    iteratedDeriv n fTildeRem 0 / (n.factorial : ℂ) =
      ((dSeq n - (1 / 2 : ℝ) * Ring.choose ((n : ℝ) - 1 / 2) n * (2 : ℝ) ^ n : ℝ) : ℂ) := by
  have hres_open : IsOpen (rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5)) :=
    isOpen_rescaledDeltaDomain (by positivity) (by linarith [Real.pi_pos])
  have hzero_res : (0 : ℂ) ∈ rescaledDeltaDomain (1 / 2 : ℂ) (Real.pi / 4) (6 / 5) := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain (by linarith [Real.pi_pos]) (by norm_num)
  have hf_an : AnalyticAt ℂ fTildeDelta 0 :=
    (differentiableOn_fTildeDelta.analyticOnNhd hres_open) 0 hzero_res
  have hg_fps := hasFPowerSeriesOnBall_half_mul_one_sub_two_inv_sqrt
  have hg_an : AnalyticAt ℂ (fun z : ℂ ↦ (1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)))
      0 := hg_fps.analyticAt
  have hrem_eq : fTildeRem =
      fTildeDelta - fun z : ℂ ↦ (1 / 2 : ℂ) * (1 - z / (1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) := rfl
  rw [hrem_eq, iteratedDeriv_sub (hf_an.contDiffAt) (hg_an.contDiffAt), sub_div,
    iteratedDeriv_fTildeDelta_zero, taylorCoeff_fTilde,
    hasFPowerSeriesOnBall_iteratedDeriv_div_factorial hg_fps n,
    multichoose_one_half_complex_eq_choose]
  push_cast
  rfl

/-- Half-integer binomial asymptotic for `2 ^ (-n) * d_n`:
`2 ^ (-n) * d_n - (1 / 2) * Ring.choose (n - 1 / 2) n = O(n ^ (-3 / 2))`. -/
theorem dSeq_div_two_pow_sub_choose_isBigO :
    (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ)) * dSeq n - (1 / 2 : ℝ) * Ring.choose ((n : ℝ) - 1 / 2) n)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hrem : (fun n : ℕ ↦ dSeq n - (1 / 2 : ℝ) * Ring.choose ((n : ℝ) - 1 / 2) n * (2 : ℝ) ^ n)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ n) := by
    obtain ⟨C, hC⟩ := isBigO_iteratedDeriv_fTildeRem.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with n hn
    rw [taylorCoeff_fTildeRem n, Complex.norm_real] at hn
    exact hn
  have hmul := (isBigO_refl (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) atTop).mul hrem
  refine hmul.congr (fun n ↦ ?_) (fun n ↦ ?_)
  · have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    calc (2 : ℝ) ^ (-(n : ℤ)) * (dSeq n - (1 / 2 : ℝ) * Ring.choose ((n : ℝ) - 1 / 2) n *
            (2 : ℝ) ^ n)
        = (2 : ℝ) ^ (-(n : ℤ)) * dSeq n - (1 / 2 : ℝ) * Ring.choose ((n : ℝ) - 1 / 2) n *
            ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) := by ring
      _ = (2 : ℝ) ^ (-(n : ℤ)) * dSeq n - (1 / 2 : ℝ) * Ring.choose ((n : ℝ) - 1 / 2) n := by
          rw [hpow, mul_one]
  · have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    calc (2 : ℝ) ^ (-(n : ℤ)) * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ n)
        = (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) := by ring
      _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hpow, mul_one]

/-- Exact Gamma-ratio identity for the half-integer binomial coefficient:
`(1 / 2) * Ring.choose (n - 1 / 2) n = (1 / (2 * √π)) * (Γ(n + 1 / 2) / Γ(n + 1))`. -/
theorem choose_sub_one_half_eq_gamma_ratio (n : ℕ) :
    (1 / 2 : ℝ) * Ring.choose ((n : ℝ) - 1 / 2) n =
      (1 / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) := by
  rw [← Real.centralBinomHalf_eq_choose_sub_one_half n, Real.centralBinomHalf_def,
    Nat.centralBinom_eq_two_mul_choose, Real.Gamma_nat_add_half_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  have hchoose : ((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
    have hnat : (2 * n).choose n * n ! * (2 * n - n)! = (2 * n)! :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    rw [show 2 * n - n = n by omega] at hnat
    exact_mod_cast hnat
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [← hchoose]
  field_simp

/-- Gamma-ratio asymptotic for `2 ^ (-n) * d_n`:
`2 ^ (-n) * d_n - (1 / (2 * √π)) * (Γ(n + 1 / 2) / Γ(n + 1)) = O(n ^ (-3 / 2))`. -/
theorem dSeq_div_two_pow_sub_gamma_ratio_isBigO :
    (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ)) * dSeq n -
      (1 / (2 * Real.sqrt Real.pi)) * (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
  dSeq_div_two_pow_sub_choose_isBigO.congr'
    (Eventually.of_forall fun n ↦ by dsimp only; rw [choose_sub_one_half_eq_gamma_ratio n])
    EventuallyEq.rfl

/-- Stirling/Gamma-ratio expansion at half-integer offset:
`Γ(n + 1 / 2) / Γ(n + 1) - n ^ (-1 / 2) = O(n ^ (-3 / 2))`. -/
theorem gamma_ratio_half_sub_inv_sqrt_isBigO :
    (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) -
      (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine IsBigO.of_bound 32 ?_
  filter_upwards [eventually_ge_atTop 16] with n hn16
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnorm_half : ‖(1 / 2 : ℂ)‖ ≤ (1 : ℝ) := by norm_num
  have hnorm_one : ‖(1 : ℂ)‖ ≤ (1 : ℝ) := by norm_num
  have hle : (8 : ℝ) + 6 * 1 ^ 2 + 2 * 1 ≤ n := by
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    linarith
  have hgam :=
    PaperLib.Complex.norm_gamma_ratio_sub_cpow_le (R := 1) zero_le_one hle hnorm_half hnorm_one
  have h3 : (n : ℂ) ^ ((1 / 2 : ℂ) - 1) = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
  have hgam_lhs :
      ‖Complex.Gamma ((n : ℂ) + 1 / 2) / Complex.Gamma ((n : ℂ) + 1) -
          (n : ℂ) ^ ((1 / 2 : ℂ) - 1)‖ =
        ‖Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) - (n : ℝ) ^ (-(1 / 2 : ℝ))‖ := by
    have h1 : Complex.Gamma ((n : ℂ) + 1 / 2) = (Real.Gamma ((n : ℝ) + 1 / 2) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
      push_cast
      rfl
    have h2 : Complex.Gamma ((n : ℂ) + 1) = (Real.Gamma ((n : ℝ) + 1) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
      push_cast
      rfl
    rw [h1, h2, h3, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real]
  have hgam_rhs :
      (16 + 12 * (1 : ℝ) ^ 2 + 4 * 1) * ‖(n : ℂ) ^ ((1 / 2 : ℂ) - 1)‖ / (n : ℝ) =
        32 * ‖(n : ℝ) ^ (-(3 / 2 : ℝ))‖ := by
    rw [h3, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ) = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      norm_num
    calc (16 + 12 * (1 : ℝ) ^ 2 + 4 * 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ)
        = 32 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ)) := by ring
      _ = 32 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hrpow]
  rw [hgam_lhs, hgam_rhs] at hgam
  exact hgam

private lemma inv_two_pow_mul_half_isLittleO :
    (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ)) * (1 / 2 : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-Real.log 2 * (n : ℝ)))
      atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2 : ℝ) (Real.log 2)
      (Real.log_pos one_lt_two)).comp tendsto_natCast_atTop_atTop
  have htend' : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (-(n : ℤ)) * (1 / 2 : ℝ)) /
      ((n : ℝ) ^ (-(3 / 2 : ℝ)))) atTop (𝓝 0) := by
    have hconst : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) *
        ((n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-Real.log 2 * (n : ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul htend
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hexp : Real.exp (-Real.log 2 * (n : ℝ)) = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [neg_mul, Real.exp_neg, show Real.log 2 * (n : ℝ) = (n : ℝ) * Real.log 2 by ring,
        Real.exp_nat_mul, Real.exp_log zero_lt_two, zpow_neg, zpow_natCast]
    have hrpow : ((n : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_neg hn_pos.le, neg_neg]
    rw [hexp]
    conv_rhs => rw [div_eq_mul_inv, hrpow]
    ring
  rw [isLittleO_iff_tendsto']
  · exact htend'
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact absurd h0 (Real.rpow_pos_of_pos hn_pos _).ne'

/-- Main asymptotic expansion for `winProbDiff`:
`\Delta_n - 1 / (2 * √(n * π)) = O(n ^ (-3 / 2))`. -/
theorem winProbDiff_sub_isBigO :
    (fun n : ℕ ↦ winProbDiff n - 1 / (2 * Real.sqrt ((n : ℝ) * Real.pi))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hgam_scaled :
      (fun n : ℕ ↦ (1 / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) - (n : ℝ) ^ (-(1 / 2 : ℝ))))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    gamma_ratio_half_sub_inv_sqrt_isBigO.const_mul_left (1 / (2 * Real.sqrt Real.pi))
  have hcomb := (dSeq_div_two_pow_sub_gamma_ratio_isBigO.add hgam_scaled).sub
    inv_two_pow_mul_half_isLittleO.isBigO
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_eq : (2 : ℝ) ^ (-(n : ℤ)) * dSeq n - (2 : ℝ) ^ (-(n : ℤ)) * (1 / 2 : ℝ) =
      winProbDiff n := by
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    rw [dSeq_def]
    calc (2 : ℝ) ^ (-(n : ℤ)) * ((2 : ℝ) ^ n * winProbDiff n + 1 / 2) -
          (2 : ℝ) ^ (-(n : ℤ)) * (1 / 2 : ℝ)
        = ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) * winProbDiff n := by ring
      _ = winProbDiff n := by rw [hpow, one_mul]
  have hmain : (1 / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      1 / (2 * Real.sqrt ((n : ℝ) * Real.pi)) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul hn_pos.le]
    ring
  calc ((2 : ℝ) ^ (-(n : ℤ)) * dSeq n - (1 / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1))) +
        (1 / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) - (n : ℝ) ^ (-(1 / 2 : ℝ))) -
        (2 : ℝ) ^ (-(n : ℤ)) * (1 / 2 : ℝ)
      = ((2 : ℝ) ^ (-(n : ℤ)) * dSeq n - (2 : ℝ) ^ (-(n : ℤ)) * (1 / 2 : ℝ)) -
          (1 / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ = winProbDiff n - 1 / (2 * Real.sqrt ((n : ℝ) * Real.pi)) := by rw [hd_eq, hmain]

/-- Leading asymptotic equivalence `\Delta_n ~ 1 / (2 * √(n * π))` as `n → ∞`. -/
theorem winProbDiff_isEquivalent :
    winProbDiff ~[atTop] (fun n : ℕ ↦ 1 / (2 * Real.sqrt ((n : ℝ) * Real.pi))) := by
  have hinv_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    exact ((tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop).congr'
      (Eventually.of_forall fun n ↦ by simp [Real.rpow_neg_one])
  have hrpow_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine ((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop).mul_isLittleO
      hinv_lo).congr' ?_ (Eventually.of_forall fun n ↦ by simp)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hscale_O : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop]
      (fun n : ℕ ↦ 1 / (2 * Real.sqrt ((n : ℝ) * Real.pi))) := by
    refine IsBigO.of_bound (2 * Real.sqrt Real.pi) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq : (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.sqrt Real.pi) * (1 / (2 * Real.sqrt ((n : ℝ) * Real.pi))) := by
      have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul hn_pos.le]
      field_simp
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt ((n : ℝ) * Real.pi))), heq]
  have hsub_lo : (fun n : ℕ ↦ winProbDiff n - 1 / (2 * Real.sqrt ((n : ℝ) * Real.pi))) =o[atTop]
      (fun n : ℕ ↦ 1 / (2 * Real.sqrt ((n : ℝ) * Real.pi))) :=
    winProbDiff_sub_isBigO.trans_isLittleO (hrpow_lo.trans_isBigO hscale_O)
  exact (IsEquivalent.refl.add_isLittleO hsub_lo).congr_left
    (Eventually.of_forall fun n ↦ by simp)

/-- As `n → ∞`, the win-probability difference `winProbDiff n` converges to `0`. -/
theorem tendsto_winProbDiff_zero : Filter.Tendsto winProbDiff Filter.atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 / (2 * Real.sqrt ((n : ℝ) * Real.pi))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.pi) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
    have hsqrt : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) * Real.pi)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp hmul).const_mul_atTop zero_lt_two
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt
  exact winProbDiff_isEquivalent.symm.tendsto_nhds hlim

end Asymptotics

end Papers.arxiv_2405_16660
