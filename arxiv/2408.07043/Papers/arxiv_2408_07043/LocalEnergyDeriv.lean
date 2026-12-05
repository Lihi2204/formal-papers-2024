/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hong, "On local energy decay for
   solutions to the b-family of peakon equations", arXiv:2408.07043v1,
   https://arxiv.org/abs/2408.07043v1, DOI: https://doi.org/10.1016/j.na.2024.113739. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07043.LocalWeakDecay
public import Papers.arxiv_2408_07043.Momentum

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Local Momentum Virial Functional and Exact Time Derivative

This file defines the weighted momentum functional
`ℰ(t) = ∫ sech²(x / λ_{1/2}(t)) m(t, x) dx` (`\eqref{EnergyFunctional}`), lifts the Section 4
weighted spacetime `H¹` integrability of `Lemma \ref{weak-decay}` to `H²(ℝ)` solutions with
nonnegative integrable initial momentum, establishes `C²` and `L²(ℝ)` regularity of the scaled
`sechSqWeight` weights, and computes the exact time derivative `d/dt ℰ(t)` for `t > 1`.

## Main declarations

* `Papers.«arxiv-2408.07043».integrableOn_inv_scaleLambda_half_sechSqWeight_h2_sq`
* `Papers.«arxiv-2408.07043».localMomentumVirialFun`,
  `Papers.«arxiv-2408.07043».localMomentumVirialFun_def`
* `Papers.«arxiv-2408.07043».continuous_sechSqWeightDeriv`,
  `Papers.«arxiv-2408.07043».continuous_sechSqWeightSecondDeriv`,
  `Papers.«arxiv-2408.07043».contDiff_sechSqWeight`,
  `Papers.«arxiv-2408.07043».contDiff_sechSqWeightDeriv`,
  `Papers.«arxiv-2408.07043».memLp_two_sechSqWeight_div`,
  `Papers.«arxiv-2408.07043».memLp_two_sechSqWeightDeriv_div`,
  `Papers.«arxiv-2408.07043».memLp_two_sechSqWeightSecondDeriv_div`,
  `Papers.«arxiv-2408.07043».memLp_two_mul_sechSqWeight_div`
* `Papers.«arxiv-2408.07043».hasDerivAt_localMomentumVirialFun`

## Source correspondence

* `preprint.tex`: `Lemma \ref{weak-decay}` (lines 570–578),
  `\eqref{EnergyFunctional}` (line 641), and `\eqref{e-deriv}` (lines 650–656).

## Formalization notes

None in the statements formalized below; see `README.md#formalization-notes` for line 644 of
`preprint.tex`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_07043

/-! ### `H²` wrapper of `Lemma \ref{weak-decay}` and local momentum virial functional -/

/-- Local weighted `H¹` energy integrability on `(a, ∞)` (`a > 1`) for global `H²(ℝ)` weak
`b`-family solutions (`0 < b < 3`) with nonnegative integrable initial momentum `m(0)`. -/
theorem integrableOn_inv_scaleLambda_half_sechSqWeight_h2_sq {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ ↦ (scaleLambda (1 / 2) t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) (Ioi a) volume := by
  have hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (h2ToH1L (u t)) : ℝ → ℝ) volume := fun t ht ↦ by
    rw [← h2ValueL_apply]
    exact integrable_h2ValueL_of_nonneg_h2Momentum hu hw hm0_nn hm0_int ht
  have hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (h2ToH1L (u t)) x| ≤ C :=
    ⟨∫ x : ℝ, h2Momentum (u 0) x, fun t ht ↦ by
      rw [← h2ValueL_apply]
      exact integral_abs_h2ValueL_le_integral_h2Momentum hu hw hm0_nn hm0_int ht⟩
  have hbase := integrableOn_inv_scaleLambda_half_sechSqWeight_h1_sq hb0 hb3 hw hu1 hbd ha
  have heq : ∀ t : ℝ, (∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (h2ToH1L (u t)) x) ^ 2 + (h1DerivL (h2ToH1L (u t)) x) ^ 2)) =
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) := fun t ↦
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [h2ValueL_apply, h2DerivL_apply])
  exact hbase.congr_fun (fun t _ ↦ by dsimp only; rw [heq t]) measurableSet_Ioi

/-- The local momentum virial functional
`ℰ(t) = ∫ sech²(x / λ_{1/2}(t)) m(t, x) dx` (`\eqref{EnergyFunctional}`). -/
def localMomentumVirialFun (u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2) (t : ℝ) : ℝ :=
  ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2Momentum (u t) x

/-- Definitional formula for `Papers.«arxiv-2408.07043».localMomentumVirialFun`. -/
theorem localMomentumVirialFun_def (u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2) (t : ℝ) :
    localMomentumVirialFun u t =
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2Momentum (u t) x := by
  unfold localMomentumVirialFun; rfl

/-! ### Regularity and `L²(ℝ)` membership of scaled `sechSqWeight` weights -/

private lemma continuous_tanh' : Continuous Real.tanh := by
  have heq : Real.tanh = tanhWeight := funext fun x ↦ (tanhWeight_def x).symm
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_tanhWeight y).continuousAt

/-- Continuity of `sechSqWeightDeriv`. -/
theorem continuous_sechSqWeightDeriv : Continuous sechSqWeightDeriv :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sechSqWeightDeriv x).continuousAt

/-- Continuity of `sechSqWeightSecondDeriv`. -/
theorem continuous_sechSqWeightSecondDeriv : Continuous sechSqWeightSecondDeriv := by
  have heq : sechSqWeightSecondDeriv = fun y ↦
      (4 * Real.tanh y ^ 2 - 2 * sechSqWeight y) * sechSqWeight y :=
    funext sechSqWeightSecondDeriv_def
  rw [heq]
  exact ((continuous_const.mul (continuous_tanh'.pow 2)).sub
    (continuous_const.mul continuous_sechSqWeight)).mul continuous_sechSqWeight

/-- `C²` regularity of `sechSqWeight`. -/
theorem contDiff_sechSqWeight : ContDiff ℝ 2 sechSqWeight := by
  have heq : sechSqWeight = fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2 := funext sechSqWeight_def
  rw [heq]
  exact ((Real.contDiff_cosh (n := 2)).inv fun x ↦ (Real.cosh_pos x).ne').pow 2

/-- `C¹` regularity of `sechSqWeightDeriv`. -/
theorem contDiff_sechSqWeightDeriv : ContDiff ℝ 1 sechSqWeightDeriv := by
  have heq : sechSqWeightDeriv = fun x : ℝ ↦
      -2 * (Real.sinh x / Real.cosh x) * sechSqWeight x :=
    funext fun x ↦ by rw [sechSqWeightDeriv_def, Real.tanh_eq_sinh_div_cosh]
  rw [heq]
  have hdiv : ContDiff ℝ 1 (fun x : ℝ ↦ Real.sinh x / Real.cosh x) :=
    (Real.contDiff_sinh (n := 1)).div (Real.contDiff_cosh (n := 1)) fun x ↦
      (Real.cosh_pos x).ne'
  exact (contDiff_const.mul hdiv).mul (contDiff_sechSqWeight.of_le one_le_two)

/-- `L²(ℝ)` membership of `x ↦ sechSqWeight (x / lam)` for `0 < lam`. -/
theorem memLp_two_sechSqWeight_div {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun x : ℝ ↦ sechSqWeight (x / lam)) 2 volume := by
  have hc : Continuous fun x : ℝ ↦ sechSqWeight (x / lam) :=
    continuous_sechSqWeight.comp (continuous_id.div_const _)
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
  exact (integrable_sechSqWeight.comp_div hlam.ne').mono' (hc.pow 2).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_of_le_one_left (sechSqWeight_pos _).le (sechSqWeight_le_one _))

/-- `L²(ℝ)` membership of `x ↦ sechSqWeightDeriv (x / lam)` for `0 < lam`. -/
theorem memLp_two_sechSqWeightDeriv_div {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun x : ℝ ↦ sechSqWeightDeriv (x / lam)) 2 volume := by
  have hc : Continuous fun x : ℝ ↦ sechSqWeightDeriv (x / lam) :=
    continuous_sechSqWeightDeriv.comp (continuous_id.div_const _)
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
  refine ((integrable_sechSqWeight.comp_div hlam.ne').const_mul 4).mono'
    (hc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 : |sechSqWeightDeriv (x / lam)| ≤ 2 * sechSqWeight (x / lam) :=
    abs_sechSqWeightDeriv_le _
  calc |sechSqWeightDeriv (x / lam)| ^ 2
      ≤ (2 * sechSqWeight (x / lam)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = 4 * (sechSqWeight (x / lam) * sechSqWeight (x / lam)) := by ring
    _ ≤ 4 * sechSqWeight (x / lam) :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (sechSqWeight_pos _).le (sechSqWeight_le_one _)) (by norm_num)

/-- `L²(ℝ)` membership of `x ↦ sechSqWeightSecondDeriv (x / lam)` for `0 < lam`. -/
theorem memLp_two_sechSqWeightSecondDeriv_div {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun x : ℝ ↦ sechSqWeightSecondDeriv (x / lam)) 2 volume := by
  have hc : Continuous fun x : ℝ ↦ sechSqWeightSecondDeriv (x / lam) :=
    continuous_sechSqWeightSecondDeriv.comp (continuous_id.div_const _)
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
  refine ((integrable_sechSqWeight.comp_div hlam.ne').const_mul 16).mono'
    (hc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 : |sechSqWeightSecondDeriv (x / lam)| ≤ 4 * sechSqWeight (x / lam) :=
    abs_sechSqWeightSecondDeriv_le _
  calc |sechSqWeightSecondDeriv (x / lam)| ^ 2
      ≤ (4 * sechSqWeight (x / lam)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = 16 * (sechSqWeight (x / lam) * sechSqWeight (x / lam)) := by ring
    _ ≤ 16 * sechSqWeight (x / lam) :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (sechSqWeight_pos _).le (sechSqWeight_le_one _)) (by norm_num)

/-- `L²(ℝ)` membership of `x ↦ (x / lam) * sechSqWeight (x / lam)` for `0 < lam`. -/
theorem memLp_two_mul_sechSqWeight_div {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun x : ℝ ↦ (x / lam) * sechSqWeight (x / lam)) 2 volume := by
  have hc : Continuous fun x : ℝ ↦ (x / lam) * sechSqWeight (x / lam) :=
    (continuous_id.div_const _).mul (continuous_sechSqWeight.comp (continuous_id.div_const _))
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
  refine (integrable_sq_mul_sechSqWeight.comp_div hlam.ne').mono'
    (hc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, sq (sechSqWeight (x / lam))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sechSqWeight_pos _).le (sechSqWeight_le_one _)) (sq_nonneg _)

/-! ### Exact time derivative of `localMomentumVirialFun` (`\eqref{e-deriv}`) -/

/-- Exact time derivative of `localMomentumVirialFun u` at every `t > 1` for global `H²(ℝ)` weak
`b`-family solutions with nonnegative integrable initial momentum `m(0)`. -/
theorem hasDerivAt_localMomentumVirialFun {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 1 < t) :
    let lam : ℝ := scaleLambda (1 / 2) t
    let lam' : ℝ := (t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t)
    HasDerivAt (localMomentumVirialFun u)
      (-(lam' / lam) *
          (∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) * h2Momentum (u t) x) +
        lam⁻¹ * ∫ x : ℝ, sechSqWeightDeriv (x / lam) *
          (h2ValueL (u t) x * h2Momentum (u t) x +
            ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))) t := by
  intro lam lam'
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlam_pos : 0 < lam := scaleLambda_pos (1 / 2) ht
  let a₀ : ℝ := (1 + t) / 2
  have ha₀ : 1 < a₀ := by dsimp only [a₀]; linarith
  have ha₀0 : 0 < a₀ := zero_lt_one.trans ha₀
  have hlog_a₀ : 0 < Real.log a₀ := Real.log_pos ha₀
  let I₀ : Set ℝ := Icc a₀ (t + 1)
  have hI₀ : I₀ ∈ 𝓝[Ici (0 : ℝ)] t :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by dsimp only [a₀]; linarith) (by linarith))
  let w : ℝ → ℝ → ℝ := fun s x ↦ sechSqWeight (x / scaleLambda (1 / 2) s)
  let wx : ℝ → ℝ := fun x ↦ lam⁻¹ * sechSqWeightDeriv (x / lam)
  let w' : ℝ → ℝ := fun x ↦ -(lam' / lam) * (x / lam) * sechSqWeightDeriv (x / lam)
  let B : ℝ := 2 * (a₀⁻¹ * (|(1 / 2 : ℝ)| + (Real.log a₀)⁻¹))
  have hw_meas : ∀ s ∈ I₀, AEStronglyMeasurable (w s) volume := fun _ _ ↦
    (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
  have hw'_meas : AEStronglyMeasurable w' volume :=
    ((continuous_const.mul (continuous_id.div_const _)).mul
      (continuous_sechSqWeightDeriv.comp (continuous_id.div_const _))).aestronglyMeasurable
  have hwx_cont : Continuous wx :=
    continuous_const.mul (continuous_sechSqWeightDeriv.comp (continuous_id.div_const _))
  have hw_bd : ∀ s ∈ I₀, ∀ x : ℝ, |w s x| ≤ 1 := fun _ _ x ↦ by
    rw [abs_of_pos (sechSqWeight_pos _)]; exact sechSqWeight_le_one _
  have hwx_bd : ∀ x : ℝ, |wx x| ≤ 2 * lam⁻¹ := fun x ↦ by
    dsimp only [wx]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
    calc lam⁻¹ * |sechSqWeightDeriv (x / lam)|
        ≤ lam⁻¹ * (2 * sechSqWeight (x / lam)) :=
          mul_le_mul_of_nonneg_left (abs_sechSqWeightDeriv_le _) (inv_pos.mpr hlam_pos).le
      _ ≤ lam⁻¹ * (2 * 1) := by gcongr; exact sechSqWeight_le_one _
      _ = 2 * lam⁻¹ := by ring
  have hw_space : ∀ x : ℝ, HasDerivAt (w t) (wx x) x := fun x ↦ by
    refine ((hasDerivAt_sechSqWeight (x / lam)).comp x ((hasDerivAt_id' x).div_const lam)
      ).congr_deriv ?_
    dsimp only [wx]; ring
  have hw_pt_d : ∀ (r : ℝ), 1 < r → ∀ (x : ℝ),
      HasDerivAt (fun s ↦ w s x)
        (-(((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)) /
            scaleLambda (1 / 2) r) *
          (x / scaleLambda (1 / 2) r) *
          sechSqWeightDeriv (x / scaleLambda (1 / 2) r)) r := fun r hr x ↦ by
    have hr_lam : 0 < scaleLambda (1 / 2) r := scaleLambda_pos (1 / 2) hr
    let lr' := (r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)
    have hd_arg : HasDerivAt (fun s ↦ x / scaleLambda (1 / 2) s)
        (-(lr' / scaleLambda (1 / 2) r) * (x / scaleLambda (1 / 2) r)) r := by
      refine ((hasDerivAt_const r x).div (hasDerivAt_scaleLambda (1 / 2) hr)
        hr_lam.ne').congr_deriv ?_
      dsimp only [lr']; simp only [zero_mul, zero_sub]; field_simp [hr_lam.ne']
    refine ((hasDerivAt_sechSqWeight (x / scaleLambda (1 / 2) r)).comp r hd_arg).congr_deriv ?_
    dsimp only [lr']; ring
  have hw_lip : ∀ s ∈ I₀, ∀ x : ℝ, |w s x - w t x| ≤ B * |s - t| := fun s hs x ↦ by
    have ht_mem : t ∈ I₀ := ⟨by dsimp only [a₀]; linarith, by linarith⟩
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun r ↦ w r x) (C := B)
      (fun r hr ↦ (hw_pt_d r (ha₀.trans_le (mem_Icc.mp hr).1) x).differentiableAt)
      (fun r hr ↦ by
        have hr1 : 1 < r := ha₀.trans_le (mem_Icc.mp hr).1
        have hr0 : 0 < r := zero_lt_one.trans hr1
        have hlog_r_ge : Real.log a₀ ≤ Real.log r := Real.log_le_log ha₀0 (mem_Icc.mp hr).1
        have hlog_r_pos : 0 < Real.log r := hlog_a₀.trans_le hlog_r_ge
        rw [(hw_pt_d r hr1 x).deriv, Real.norm_eq_abs]
        have hpow : r ^ ((1 / 2 : ℝ) - 1) / r ^ (1 / 2 : ℝ) = r⁻¹ := by
          rw [← Real.rpow_sub hr0]; ring_nf; exact Real.rpow_neg_one r
        have hratio : ((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)) /
              scaleLambda (1 / 2) r = r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r) := by
          rw [scaleLambda_def]
          calc ((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) *
                  ((1 / 2 : ℝ) - 1 / Real.log r)) / (r ^ (1 / 2 : ℝ) / Real.log r)
              = (r ^ ((1 / 2 : ℝ) - 1) / r ^ (1 / 2 : ℝ)) *
                  ((1 / 2 : ℝ) - 1 / Real.log r) := by field_simp [hlog_r_pos.ne']
            _ = r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r) := by rw [hpow]
        have hratio_bd : |r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r)| ≤
            a₀⁻¹ * (|(1 / 2 : ℝ)| + (Real.log a₀)⁻¹) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hr0)]
          have h1 : r⁻¹ ≤ a₀⁻¹ := (inv_le_inv₀ hr0 ha₀0).mpr (mem_Icc.mp hr).1
          have h2 : |(1 / 2 : ℝ) - 1 / Real.log r| ≤ |(1 / 2 : ℝ)| + (Real.log a₀)⁻¹ := by
            have hinv : |1 / Real.log r| ≤ (Real.log a₀)⁻¹ := by
              rw [one_div, abs_inv, abs_of_pos hlog_r_pos]
              exact (inv_le_inv₀ hlog_r_pos hlog_a₀).mpr hlog_r_ge
            exact (abs_sub _ _).trans (add_le_add le_rfl hinv)
          exact mul_le_mul h1 h2 (abs_nonneg _) (inv_nonneg.mpr ha₀0.le)
        have hder_bd : |(x / scaleLambda (1 / 2) r) *
              sechSqWeightDeriv (x / scaleLambda (1 / 2) r)| ≤ 2 := by
          rw [abs_mul]
          calc |x / scaleLambda (1 / 2) r| * |sechSqWeightDeriv (x / scaleLambda (1 / 2) r)|
              ≤ |x / scaleLambda (1 / 2) r| *
                  (2 * sechSqWeight (x / scaleLambda (1 / 2) r)) :=
                mul_le_mul_of_nonneg_left (abs_sechSqWeightDeriv_le _) (abs_nonneg _)
            _ = 2 * |(x / scaleLambda (1 / 2) r) *
                  sechSqWeight (x / scaleLambda (1 / 2) r)| := by
                rw [abs_mul, abs_of_pos (sechSqWeight_pos _)]; ring
            _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (abs_mul_sechSqWeight_le_one _) zero_le_two
            _ = 2 := mul_one 2
        have heq_m : |-(((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) *
                  ((1 / 2 : ℝ) - 1 / Real.log r)) / scaleLambda (1 / 2) r) *
                (x / scaleLambda (1 / 2) r) *
                sechSqWeightDeriv (x / scaleLambda (1 / 2) r)| =
            |r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r)| *
              |(x / scaleLambda (1 / 2) r) * sechSqWeightDeriv (x / scaleLambda (1 / 2) r)| := by
          rw [hratio, mul_assoc, abs_mul, abs_neg]
        rw [heq_m]
        calc |r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r)| *
              |(x / scaleLambda (1 / 2) r) * sechSqWeightDeriv (x / scaleLambda (1 / 2) r)|
            ≤ (a₀⁻¹ * (|(1 / 2 : ℝ)| + (Real.log a₀)⁻¹)) * 2 :=
              mul_le_mul hratio_bd hder_bd (abs_nonneg _) (by positivity)
          _ = B := by dsimp only [B]; ring)
      (convex_Icc a₀ (t + 1)) ht_mem hs
    simpa only [Real.norm_eq_abs] using hmv
  have hderiv := (hasDerivWithinAt_integral_mul_h2Momentum hu hw hm0_nn hm0_int
    (mem_Ici.mpr ht0.le) hI₀ hw_meas hw'_meas hwx_cont hw_bd hwx_bd hw_space
    (fun x ↦ (hw_pt_d t ht x).hasDerivWithinAt) hw_lip).hasDerivAt (Ici_mem_nhds ht0)
  have hcongr_fn : (fun s : ℝ ↦ ∫ x : ℝ, w s x * h2Momentum (u s) x) =
      localMomentumVirialFun u := funext fun s ↦ (localMomentumVirialFun_def u s).symm
  rw [hcongr_fn] at hderiv
  refine hderiv.congr_deriv ?_
  have heq1 : ∫ x : ℝ, w' x * h2Momentum (u t) x = -(lam' / lam) *
      ∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) * h2Momentum (u t) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [w']; ring
  have heq2 : (∫ x : ℝ, wx x * (h2ValueL (u t) x * h2Momentum (u t) x +
        ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))) =
      lam⁻¹ * ∫ x : ℝ, sechSqWeightDeriv (x / lam) *
        (h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [wx]; ring
  rw [heq1, heq2]

end Papers.arxiv_2408_07043
