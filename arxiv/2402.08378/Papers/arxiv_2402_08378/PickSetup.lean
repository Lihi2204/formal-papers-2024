/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, "A complete Bernstein
   function related to the fractal dimension of Pascal's pyramid modulo a prime",
   arXiv:2402.08378v3, https://arxiv.org/abs/2402.08378v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08378.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Upper Half-Plane Boundary Inversion and Strict Positivity for $f_r$ (`0 < r < 1`)

This module proves that for $0 < r < 1$, $\mathrm{Im}\, f_r(z) > 0$ everywhere on $\mathbb{H}$
via `Complex.eq_zero_on_or_pos_on_upperHalfPlane_of_liminf_nonneg`, establishes the locally
uniform boundary convergence $(1/\pi)\,\mathrm{Im}\, f_r(t + i y) \to \varphi_r(t)$ on
$\mathbb{R} \setminus \{-1/r, -1\}$, and computes $\mathrm{Re}\, f_r(i)$.

## Main declarations

* `Papers.arxiv_2402_08378.tendsto_im_div_pi_bergFn_nhdsWithin_of_ne`,
  `Papers.arxiv_2402_08378.tendsto_im_div_pi_bergFn_nhdsWithin_at_neg_inv`:
  pointwise boundary limits $\lim_{z \to t,\, z \in \mathbb{H}} \frac{1}{\pi}\,\mathrm{Im}\, f_r(z)$
  for all $t \in \mathbb{R}$ (finite limit $\varphi_r(t)$ off $\{-1/r\}$, $+\infty$ at $t = -1/r$).
* `Papers.arxiv_2402_08378.im_bergFn_pos`: strict positivity $\mathrm{Im}\, f_r(z) > 0$ on
  $\mathbb{H}$ for $0 < r < 1$ via `thm:min`.
* `Papers.arxiv_2402_08378.tendstoUniformlyOn_im_div_pi_bergFn`: locally uniform boundary
  convergence on open subsets avoiding $\{-1/r, -1\}$.
* `Papers.arxiv_2402_08378.bergFn_I_re_eq`: closed form for $\alpha_r = \mathrm{Re}\, f_r(i)$.

## Source correspondence

Corresponds to `berg133arxiv2.tex` (`arXiv:2402.08378v3`):
* Section 2.
* Section 3, proof of `\label{thm:main1}` (`\label{thm:min}`, boundary limits `\varphi_r(t)`).

## Formalization Notes

None in the declarations of this module.
-/

public section

noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2402_08378

/-! ### Boundary limits of $\mathrm{Im}\, f_r$ on $\mathbb{R}$ and positivity on $\mathbb{H}$ -/

private lemma continuousAt_log_norm_one_add {t : ℝ} (ht : t ≠ -1) :
    ContinuousAt (fun z : ℂ ↦ Real.log ‖1 + z‖) (t : ℂ) := by
  have h1z_ne : (1 + (t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by intro h; apply ht; linarith)
  have hnorm : ContinuousAt (fun z : ℂ ↦ ‖1 + z‖) (t : ℂ) := by fun_prop
  exact (Real.continuousAt_log (norm_ne_zero_iff.mpr h1z_ne)).comp (x := (t : ℂ)) hnorm

private lemma continuousAt_log_norm_one_add_mul {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ -r⁻¹) :
    ContinuousAt (fun z : ℂ ↦ Real.log ‖1 + (r : ℂ) * z‖) (t : ℂ) := by
  have h1rz_ne : (1 + (r : ℂ) * (t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
    refine Complex.ofReal_ne_zero.mpr (fun h0 ↦ ht ?_)
    have hmul : r * t = -1 := by linarith
    field_simp [hr] at hmul ⊢
    nlinarith
  have hnorm : ContinuousAt (fun z : ℂ ↦ ‖1 + (r : ℂ) * z‖) (t : ℂ) := by fun_prop
  exact (Real.continuousAt_log (norm_ne_zero_iff.mpr h1rz_ne)).comp (x := (t : ℂ)) hnorm

private lemma tendsto_one_add_upperHalfPlane (t : ℝ) :
    Tendsto (fun z : ℂ ↦ 1 + z) (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((1 + t : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun z : ℂ ↦ 1 + z) (t : ℂ) := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hz

private lemma tendsto_one_add_mul_upperHalfPlane {r : ℝ} (hr0 : 0 < r) (t : ℝ) :
    Tendsto (fun z : ℂ ↦ 1 + (r : ℂ) * z) (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((1 + r * t : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun z : ℂ ↦ 1 + (r : ℂ) * z) (t : ℂ) := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_im : 0 < z.im := hz
    change 0 < (1 + (r : ℂ) * z).im
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, zero_add]
    exact mul_pos hr0 hz_im

/-- At any `t ∈ ℝ` with `t ≠ -r⁻¹`, `(1 / π) * Im f_r(z) → bergPhi r t` along `𝓝[ℍ] t` for
$0 < r < 1$. -/
theorem tendsto_im_div_pi_bergFn_nhdsWithin_of_ne {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht : t ≠ -r⁻¹) :
    Tendsto (fun z : ℂ ↦ (bergFn r z).im / Real.pi)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 (bergPhi r t)) := by
  have hinv1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hne_neg1 : -r⁻¹ < -1 := by linarith
  have hlog1rz : Tendsto (fun z : ℂ ↦ Real.log ‖1 + (r : ℂ) * z‖)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 (Real.log |1 + r * t|)) := by
    have hc : Tendsto (fun z : ℂ ↦ Real.log ‖1 + (r : ℂ) * z‖)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ))
        (𝓝 (Real.log ‖1 + (r : ℂ) * (t : ℂ)‖)) :=
      (continuousAt_log_norm_one_add_mul hr0.ne' ht).tendsto.mono_left nhdsWithin_le_nhds
    have hval : ‖1 + (r : ℂ) * (t : ℂ)‖ = |1 + r * t| := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs]
    rwa [hval] at hc
  have hmaps_z := tendsto_one_add_upperHalfPlane t
  have hmaps_rz := tendsto_one_add_mul_upperHalfPlane hr0 t
  rcases lt_trichotomy t (-1) with ht_neg1 | rfl | ht_gt1
  · have ht_ne1 : t ≠ -1 := ht_neg1.ne
    have harg1z : Tendsto (fun z : ℂ ↦ Complex.arg (1 + z))
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 Real.pi) :=
      (tendsto_arg_nhdsWithin_upperHalfPlane_of_neg (by linarith : 1 + t < 0)).comp hmaps_z
    have hlog1z : Tendsto (fun z : ℂ ↦ Real.log ‖1 + z‖)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 (Real.log (-t - 1))) := by
      have hc : Tendsto (fun z : ℂ ↦ Real.log ‖1 + z‖)
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 (Real.log ‖1 + (t : ℂ)‖)) :=
        (continuousAt_log_norm_one_add ht_ne1).tendsto.mono_left nhdsWithin_le_nhds
      have hval : ‖1 + (t : ℂ)‖ = -t - 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)]
        ring
      rwa [hval] at hc
    have hden_pos : 0 < Real.log (-t - 1) ^ 2 + Real.pi ^ 2 := by positivity
    rcases lt_or_gt_of_ne ht with ht_lt_inv | ht_gt_inv
    · have h1rt_neg : 1 + r * t < 0 := by
        have hm := mul_lt_mul_of_pos_left ht_lt_inv hr0
        rw [mul_neg, mul_inv_cancel₀ hr0.ne'] at hm
        linarith
      have harg1rz : Tendsto (fun z : ℂ ↦ Complex.arg (1 + (r : ℂ) * z))
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 Real.pi) :=
        (tendsto_arg_nhdsWithin_upperHalfPlane_of_neg h1rt_neg).comp hmaps_rz
      have hlim : Tendsto
          (fun z : ℂ ↦ ((Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z) -
            Real.log ‖1 + (r : ℂ) * z‖ * Complex.arg (1 + z)) /
              (Real.log ‖1 + z‖ ^ 2 + Complex.arg (1 + z) ^ 2)) / Real.pi)
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ))
          (𝓝 (((Real.log (-t - 1) * Real.pi - Real.log |1 + r * t| * Real.pi) /
            (Real.log (-t - 1) ^ 2 + Real.pi ^ 2)) / Real.pi)) :=
        (((hlog1z.mul harg1rz).sub (hlog1rz.mul harg1z)).div
          ((hlog1z.pow 2).add (harg1z.pow 2)) hden_pos.ne').div_const Real.pi
      have hphi : bergPhi r t =
          ((Real.log (-t - 1) * Real.pi - Real.log |1 + r * t| * Real.pi) /
            (Real.log (-t - 1) ^ 2 + Real.pi ^ 2)) / Real.pi := by
        rw [bergPhi_def]
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ht_lt_inv, hne_neg1⟩))]
        have h1m : 0 < -1 - r * t := by linarith
        have htm1 : 0 < -t - 1 := by linarith
        rw [abs_of_neg h1rt_neg, show -(1 + r * t) = -1 - r * t by ring,
          Real.log_div htm1.ne' h1m.ne']
        field_simp [Real.pi_ne_zero]
      rw [hphi]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [im_bergFn_eq hz]
    · have h1rt_pos : 0 < 1 + r * t := by
        have hm := mul_lt_mul_of_pos_left ht_gt_inv hr0
        rw [mul_neg, mul_inv_cancel₀ hr0.ne'] at hm
        linarith
      have harg1rz : Tendsto (fun z : ℂ ↦ Complex.arg (1 + (r : ℂ) * z))
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 0) :=
        (tendsto_arg_nhdsWithin_upperHalfPlane_of_pos h1rt_pos).comp hmaps_rz
      have hlim : Tendsto
          (fun z : ℂ ↦ ((Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z) -
            Real.log ‖1 + (r : ℂ) * z‖ * Complex.arg (1 + z)) /
              (Real.log ‖1 + z‖ ^ 2 + Complex.arg (1 + z) ^ 2)) / Real.pi)
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ))
          (𝓝 (((Real.log (-t - 1) * 0 - Real.log |1 + r * t| * Real.pi) /
            (Real.log (-t - 1) ^ 2 + Real.pi ^ 2)) / Real.pi)) :=
        (((hlog1z.mul harg1rz).sub (hlog1rz.mul harg1z)).div
          ((hlog1z.pow 2).add (harg1z.pow 2)) hden_pos.ne').div_const Real.pi
      have hphi : bergPhi r t =
          ((Real.log (-t - 1) * 0 - Real.log |1 + r * t| * Real.pi) /
            (Real.log (-t - 1) ^ 2 + Real.pi ^ 2)) / Real.pi := by
        rw [bergPhi_def]
        dsimp only
        have hnot1 : ¬ (t < -r⁻¹ ∧ -r⁻¹ < -1) := fun h ↦ lt_asymm ht_gt_inv h.1
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot1 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ht_gt_inv, ht_neg1⟩)),
          abs_of_pos h1rt_pos]
        field_simp [Real.pi_ne_zero]
        ring
      rw [hphi]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [im_bergFn_eq hz]
  · -- Case t = -1: ‖bergFn r z‖ -> 0 since log(1 + z) -> inf and log(1 + r z) bounded
    have hphi0 : bergPhi r (-1) = 0 := by
      rw [bergPhi_def]
      dsimp only
      have h1 : ¬ ((-1 : ℝ) < -r⁻¹ ∧ -r⁻¹ < -1) := fun h ↦ by linarith
      have h2 : ¬ (-r⁻¹ < (-1 : ℝ) ∧ (-1 : ℝ) < -1) := fun h ↦ by linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]
    rw [hphi0]
    have hlog1z_bot : Tendsto (fun z : ℂ ↦ Real.log ‖1 + z‖)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-1 : ℝ) : ℂ)) atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hc : ContinuousAt (fun z : ℂ ↦ ‖1 + z‖) ((-1 : ℝ) : ℂ) := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz_im : 0 < z.im := hz
        exact mem_Ioi.mpr (norm_pos_iff.mpr fun h0 ↦ by
          have := congrArg Complex.im h0
          simp only [Complex.add_im, Complex.one_im, Complex.zero_im, zero_add] at this
          linarith)
    have hnorm_log1z : Tendsto (fun z : ℂ ↦ ‖Complex.log (1 + z)‖)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-1 : ℝ) : ℂ)) atTop := by
      refine tendsto_atTop_mono (fun z ↦ ?_) (tendsto_abs_atBot_atTop.comp hlog1z_bot)
      calc |Real.log ‖1 + z‖| = |(Complex.log (1 + z)).re| := by rw [Complex.log_re]
        _ ≤ ‖Complex.log (1 + z)‖ := Complex.abs_re_le_norm _
    have hinv_zero : Tendsto (fun z : ℂ ↦ (Complex.log (1 + z))⁻¹)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-1 : ℝ) : ℂ)) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine hnorm_log1z.inv_tendsto_atTop.congr (fun z ↦ ?_)
      simp [norm_inv]
    have hnum_cont : ContinuousAt (fun z : ℂ ↦ Complex.log (1 + (r : ℂ) * z))
        ((-1 : ℝ) : ℂ) := by
      have hmem : (1 + (r : ℂ) * ((-1 : ℝ) : ℂ)) ∈ Complex.slitPlane := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        exact Complex.ofReal_mem_slitPlane.mpr (by linarith)
      have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ 1 + (r : ℂ) * z) ((-1 : ℝ) : ℂ) := by fun_prop
      exact (DifferentiableAt.clog hlin hmem).continuousAt
    have hfn_zero : Tendsto (fun z : ℂ ↦ bergFn r z)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-1 : ℝ) : ℂ)) (𝓝 0) := by
      have hmul : Tendsto (fun z : ℂ ↦ Complex.log (1 + (r : ℂ) * z) * (Complex.log (1 + z))⁻¹)
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-1 : ℝ) : ℂ))
          (𝓝 (Complex.log (1 + (r : ℂ) * ((-1 : ℝ) : ℂ)) * 0)) :=
        (hnum_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hinv_zero
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_im : 0 < z.im := hz
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_im
      rw [bergFn_of_ne_zero r hz0, div_eq_mul_inv]
    simpa using (Complex.continuous_im.continuousAt.tendsto.comp hfn_zero).div_const Real.pi
  · -- Case -1 < t: analytic at t on R
    have hphi0 : bergPhi r t = 0 := by
      rw [bergPhi_def]
      dsimp only
      have h1 : ¬ (t < -r⁻¹ ∧ -r⁻¹ < -1) := fun h ↦ by linarith
      have h2 : ¬ (-r⁻¹ < t ∧ t < -1) := fun h ↦ by linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]
    rw [hphi0]
    have ht_dom : (t : ℂ).im ≠ 0 ∨ max (-1) (-r⁻¹) < (t : ℂ).re :=
      Or.inr (by simpa [max_lt_iff] using ⟨ht_gt1, by linarith⟩)
    have han := analyticOnNhd_bergFn hr0 (t : ℂ) ht_dom
    have him : Tendsto (fun z : ℂ ↦ (bergFn r z).im / Real.pi)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ))
        (𝓝 ((bergFn r (t : ℂ)).im / Real.pi)) :=
      ((Complex.continuous_im.continuousAt.comp han.continuousAt).div_const
        Real.pi).tendsto.mono_left nhdsWithin_le_nhds
    have hreal : (bergFn r (t : ℂ)).im / Real.pi = 0 := by
      rw [bergFn_ofReal hr0 (max_lt_iff.mpr ⟨ht_gt1, by linarith⟩), Complex.ofReal_im, zero_div]
    rwa [hreal] at him

/-- At `t = -r⁻¹` (`0 < r < 1`), `(1 / π) * Im f_r(z) → +∞` along `𝓝[ℍ] (-r⁻¹)`. -/
theorem tendsto_im_div_pi_bergFn_nhdsWithin_at_neg_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun z : ℂ ↦ (bergFn r z).im / Real.pi)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) atTop := by
  have hinv1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hne1 : (-r⁻¹ : ℝ) ≠ -1 := by linarith
  have hmaps_z := tendsto_one_add_upperHalfPlane (-r⁻¹)
  have harg1z : Tendsto (fun z : ℂ ↦ Complex.arg (1 + z))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) (𝓝 Real.pi) :=
    (tendsto_arg_nhdsWithin_upperHalfPlane_of_neg (by linarith : 1 + (-r⁻¹) < 0)).comp hmaps_z
  have hlog1z : Tendsto (fun z : ℂ ↦ Real.log ‖1 + z‖)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) (𝓝 (Real.log (r⁻¹ - 1))) := by
    have hc : Tendsto (fun z : ℂ ↦ Real.log ‖1 + z‖)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ))
        (𝓝 (Real.log ‖1 + ((-r⁻¹ : ℝ) : ℂ)‖)) :=
      (continuousAt_log_norm_one_add hne1).tendsto.mono_left nhdsWithin_le_nhds
    have hval : ‖1 + ((-r⁻¹ : ℝ) : ℂ)‖ = r⁻¹ - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      ring
    rwa [hval] at hc
  have hlog1rz_bot : Tendsto (fun z : ℂ ↦ Real.log ‖1 + (r : ℂ) * z‖)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : ContinuousAt (fun z : ℂ ↦ ‖1 + (r : ℂ) * z‖) ((-r⁻¹ : ℝ) : ℂ) := by fun_prop
      have h0 : ‖1 + (r : ℂ) * ((-r⁻¹ : ℝ) : ℂ)‖ = 0 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
        have hzero : 1 + r * (-r⁻¹) = 0 := by field_simp [hr0.ne']; ring
        rw [hzero, Complex.ofReal_zero, norm_zero]
      rw [← h0]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_im : 0 < z.im := hz
      refine mem_Ioi.mpr (norm_pos_iff.mpr fun h0 ↦ ?_)
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.zero_im] at him
      linarith [mul_pos hr0 hz_im]
  have hneg_log_top : Tendsto (fun z : ℂ ↦ -Real.log ‖1 + (r : ℂ) * z‖)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) atTop :=
    tendsto_neg_atBot_atTop.comp hlog1rz_bot
  have hden_pos : 0 < Real.log (r⁻¹ - 1) ^ 2 + Real.pi ^ 2 := by positivity
  have hden_lim : Tendsto (fun z : ℂ ↦ Real.log ‖1 + z‖ ^ 2 + Complex.arg (1 + z) ^ 2)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ))
      (𝓝 (Real.log (r⁻¹ - 1) ^ 2 + Real.pi ^ 2)) :=
    (hlog1z.pow 2).add (harg1z.pow 2)
  have hnum_top : Tendsto
      (fun z : ℂ ↦ Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z) -
        Real.log ‖1 + (r : ℂ) * z‖ * Complex.arg (1 + z))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) atTop := by
    have hterm2_top : Tendsto (fun z : ℂ ↦ (-Real.log ‖1 + (r : ℂ) * z‖) * Complex.arg (1 + z))
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) atTop :=
      hneg_log_top.atTop_mul_pos Real.pi_pos harg1z
    have hle : ∀ᶠ z in 𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ),
        -(|Real.log (r⁻¹ - 1)| + 1) * Real.pi +
          (-Real.log ‖1 + (r : ℂ) * z‖) * Complex.arg (1 + z) ≤
        Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z) -
          Real.log ‖1 + (r : ℂ) * z‖ * Complex.arg (1 + z) := by
      have hlo : -(|Real.log (r⁻¹ - 1)| + 1) < Real.log (r⁻¹ - 1) := by
        linarith [neg_abs_le (Real.log (r⁻¹ - 1))]
      have hhi : Real.log (r⁻¹ - 1) < |Real.log (r⁻¹ - 1)| + 1 := by
        linarith [le_abs_self (Real.log (r⁻¹ - 1))]
      have hlog_bd := hlog1z.eventually (Ioo_mem_nhds hlo hhi)
      filter_upwards [hlog_bd, self_mem_nhdsWithin] with z hz_log hz
      have harg_bd : |Complex.arg (1 + (r : ℂ) * z)| ≤ Real.pi := Complex.abs_arg_le_pi _
      have hlog_abs : |Real.log ‖1 + z‖| ≤ |Real.log (r⁻¹ - 1)| + 1 := abs_le.mpr
        ⟨by linarith [hz_log.1], by linarith [hz_log.2]⟩
      have hmul_abs : |Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z)| ≤
          (|Real.log (r⁻¹ - 1)| + 1) * Real.pi := by
        rw [abs_mul]
        exact mul_le_mul hlog_abs harg_bd (abs_nonneg _) (by positivity)
      linarith [neg_abs_le (Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z))]
    exact tendsto_atTop_mono' _ hle
      ((tendsto_atTop_add_const_left atTop (-(|Real.log (r⁻¹ - 1)| + 1) * Real.pi)
        tendsto_id).comp hterm2_top)
  have hpi_den : 0 < (Real.log (r⁻¹ - 1) ^ 2 + Real.pi ^ 2) * Real.pi := by positivity
  have hfull : Tendsto
      (fun z : ℂ ↦ (Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z) -
        Real.log ‖1 + (r : ℂ) * z‖ * Complex.arg (1 + z)) /
          ((Real.log ‖1 + z‖ ^ 2 + Complex.arg (1 + z) ^ 2) * Real.pi))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) atTop := by
    have hinv_lim := (hden_lim.mul_const Real.pi).inv₀ hpi_den.ne'
    simpa [div_eq_mul_inv] using hnum_top.atTop_mul_pos (inv_pos.mpr hpi_den) hinv_lim
  refine hfull.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [im_bergFn_eq hz, div_div]

/-- Closed form for `(bergFn r I).re`, giving $\alpha_r$ in `eq:fr4` and `eq:fr5`. -/
theorem bergFn_I_re_eq {r : ℝ} (hr0 : 0 < r) :
    (bergFn r I).re =
      (Real.log 2 * Real.log (1 + r ^ 2) + Real.pi * Real.arctan r) /
        (Real.log 2 ^ 2 + Real.pi ^ 2 / 4) := by
  have h1I_sq : normSq (1 + (I : ℂ)) = 2 := by
    simp [normSq_apply]; norm_num
  have h1I_norm : ‖1 + (I : ℂ)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (1 + I)), ← normSq_eq_norm_sq, h1I_sq]
  have h1rI_sq : normSq (1 + (r : ℂ) * I) = 1 + r ^ 2 := by
    simp [normSq_apply]; ring
  have h1rI_norm : ‖1 + (r : ℂ) * I‖ = Real.sqrt (1 + r ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq, h1rI_sq]
  have harg1I : Complex.arg (1 + (I : ℂ)) = Real.pi / 4 := by
    rw [Complex.arg_of_re_nonneg (by simp), h1I_norm]
    simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add]
    have hinv : (Real.sqrt 2)⁻¹ = Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      linarith [hsq]
    rw [one_div, hinv, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have harg1rI : Complex.arg (1 + (r : ℂ) * I) = Real.arctan r := by
    have hre : (1 + (r : ℂ) * I).re = 1 := by simp
    have him : (1 + (r : ℂ) * I).im = r := by simp
    rw [Complex.arg_of_re_nonneg (by simp [hre]), h1rI_norm, him, Real.arctan_eq_arcsin]
  have hs2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := Real.log_sqrt (by norm_num)
  have hsr : Real.log (Real.sqrt (1 + r ^ 2)) = Real.log (1 + r ^ 2) / 2 :=
    Real.log_sqrt (by positivity)
  rw [bergFn_of_ne_zero r Complex.I_ne_zero, Complex.div_re, Complex.log_re, Complex.log_im,
    Complex.log_re, Complex.log_im, Complex.normSq_apply, Complex.log_re, Complex.log_im,
    h1I_norm, h1rI_norm, harg1I, harg1rI, hs2, hsr]
  field_simp
  ring

/-- **Strict upper-half-plane positivity (`thm:min` instantiated):** for $0 < r < 1$ and all
$z \in \mathbb{H}$, $\mathrm{Im}\, f_r(z) > 0$. -/
theorem im_bergFn_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : 0 < (bergFn r z).im := by
  have hdiff : DifferentiableOn ℂ (bergFn r) UpperHalfPlane.upperHalfPlaneSet :=
    ((analyticOnNhd_bergFn hr0).mono fun w hw ↦ Or.inl (ne_of_gt hw)).differentiableOn
  have hharm :=
    Complex.harmonicOnNhd_im_of_differentiableOn UpperHalfPlane.isOpen_upperHalfPlaneSet hdiff
  have hbdry : ∀ t : ℝ, (0 : EReal) ≤
      Filter.liminf (fun w : ℂ ↦ ((bergFn r w).im : EReal))
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) := fun t ↦ by
    by_cases ht : t = -r⁻¹
    · subst ht
      have htop : Tendsto (fun w : ℂ ↦ (bergFn r w).im)
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) atTop := by
        simpa [div_mul_cancel₀ _ Real.pi_ne_zero] using
          (tendsto_im_div_pi_bergFn_nhdsWithin_at_neg_inv hr0 hr1).atTop_mul_pos
            Real.pi_pos tendsto_const_nhds
      exact Complex.ereal_zero_le_liminf_of_tendsto_top htop
    · have hlim : Tendsto (fun w : ℂ ↦ (bergFn r w).im)
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)) (𝓝 (Real.pi * bergPhi r t)) := by
        have hm := (tendsto_const_nhds (x := Real.pi)).mul
          (tendsto_im_div_pi_bergFn_nhdsWithin_of_ne hr0 hr1 ht)
        refine hm.congr fun w ↦ by field_simp [Real.pi_ne_zero]
      exact Complex.ereal_zero_le_liminf_of_tendsto_real
        (mul_nonneg Real.pi_pos.le (bergPhi_nonneg hr0 hr1)) hlim
  have hinf : (0 : EReal) ≤
      Filter.liminf (fun w : ℂ ↦ ((bergFn r w).im : EReal))
        (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet) := by
    have him0 : Tendsto (fun w : ℂ ↦ (bergFn r w).im)
        (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet) (𝓝 0) := by
      have h := (Complex.continuous_im.tendsto (1 : ℂ)).comp (tendsto_bergFn_cobounded hr0)
      rw [Complex.one_im] at h
      exact h
    exact Complex.ereal_zero_le_liminf_of_tendsto_real le_rfl him0
  rcases Complex.eq_zero_on_or_pos_on_upperHalfPlane_of_liminf_nonneg hharm hbdry hinf with
    hzero | hpos
  · exfalso
    have hmaps : Tendsto (fun y : ℝ ↦ ((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)
        (𝓝[>] (0 : ℝ)) (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun y : ℝ ↦ ((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I) 0 := by fun_prop
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))] with y
          (hy : 0 < y)
        simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
    have htop := (tendsto_im_div_pi_bergFn_nhdsWithin_at_neg_inv hr0 hr1).comp hmaps
    have hev1 : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
        1 < (bergFn r (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)).im / Real.pi :=
      htop.eventually_gt_atTop (1 : ℝ)
    have hev0 : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
        (bergFn r (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)).im / Real.pi = 0 := by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))] with y (hy : 0 < y)
      rw [hzero _ (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hy), zero_div]
    obtain ⟨y, hy1, hy0⟩ := (hev1.and hev0).exists
    linarith
  · exact hpos z hz

private lemma arg_of_re_ne_zero_of_im_pos {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) :
    Complex.arg ((a : ℂ) + (b : ℂ) * I) =
      if 0 < a then Real.arctan (b / a) else Real.pi + Real.arctan (b / a) := by
  have hz_im : 0 < ((a : ℂ) + (b : ℂ) * I).im := by simp [hb]
  have hz_norm : ‖(a : ℂ) + (b : ℂ) * I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq]
    simp [normSq_apply, sq]
  have htan : Real.tan (Complex.arg ((a : ℂ) + (b : ℂ) * I)) = b / a := by
    rw [Complex.tan_arg]
    simp
  have hθ_neg : -(Real.pi / 2) < Complex.arg ((a : ℂ) + (b : ℂ) * I) :=
    Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inr (by simp [hb.le]))
  have hθ_lt : Complex.arg ((a : ℂ) + (b : ℂ) * I) < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr hz_im.ne')
  rcases ha.lt_or_gt with ha_neg | ha_pos
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm ha_neg h))]
    have hre_neg : ((a : ℂ) + (b : ℂ) * I).re < 0 := by simpa using ha_neg
    have hpi2_lt : Real.pi / 2 < Complex.arg ((a : ℂ) + (b : ℂ) * I) := by
      by_contra! hle
      have := Complex.arg_le_pi_div_two_iff.mp hle
      rcases this with hre | him
      · simp at hre; linarith
      · simp at him; linarith
    have hrange : Complex.arg ((a : ℂ) + (b : ℂ) * I) - Real.pi ∈
        Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have harc : Real.arctan (Real.tan (Complex.arg ((a : ℂ) + (b : ℂ) * I) - Real.pi)) =
        Complex.arg ((a : ℂ) + (b : ℂ) * I) - Real.pi := Real.arctan_tan hrange.1 hrange.2
    rw [Real.tan_sub_pi, htan] at harc
    linarith
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha_pos))]
    have hlt_pi2 : Complex.arg ((a : ℂ) + (b : ℂ) * I) < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa using ha_pos))
    rw [← htan]
    exact (Real.arctan_tan hθ_neg hlt_pi2).symm

private lemma tendstoUniformlyOn_of_continuousOn_Icc {K : Set ℝ} (hK : IsCompact K)
    {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ K))
    (hF0 : ∀ t ∈ K, F (0, t) = φ t)
    (hFy : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ t ∈ K, F (y, t) = g y t) :
    TendstoUniformlyOn g φ (𝓝[>] 0) K := by
  let F' : ℝ → ℝ → ℝ := fun y t ↦ F (y, t)
  have hu : UniformContinuousOn (↿F') (Icc (0 : ℝ) 1 ×ˢ K) :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF
  have ht0 := hu.tendstoUniformlyOn (left_mem_Icc.mpr zero_le_one)
  rw [Metric.tendstoUniformlyOn_iff] at ht0 ⊢
  intro ε hε
  have hle : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) fun _ hy ↦ Ioc_subset_Icc_self hy⟩
  have hmem : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ t ∈ K, dist (F (0, t)) (F (y, t)) < ε :=
    (ht0 ε hε).filter_mono hle
  filter_upwards [hmem, Ioo_mem_nhdsGT one_pos] with y hy hyIoo t htK
  simpa [hF0 t htK, hFy y hyIoo t htK] using hy t htK

private lemma tendstoUniformlyOn_union {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {p : Filter ℝ}
    {K₁ K₂ : Set ℝ} (h₁ : TendstoUniformlyOn g φ p K₁) (h₂ : TendstoUniformlyOn g φ p K₂) :
    TendstoUniformlyOn g φ p (K₁ ∪ K₂) := by
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢
  intro ε hε
  filter_upwards [h₁ ε hε, h₂ ε hε] with y hy₁ hy₂ t ht
  rcases ht with ht₁ | ht₂
  · exact hy₁ t ht₁
  · exact hy₂ t ht₂

/-- Locally uniform boundary convergence: for $0 < r < 1$ and any compact $K \subseteq \mathbb{R}
\setminus \{-1/r, -1\}$, $(1/\pi)\,\mathrm{Im}\, f_r(t + i y) \to \varphi_r(t)$ uniformly for
$t \in K$ as $y \to 0^+$. -/
theorem tendstoUniformlyOn_im_div_pi_bergFn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {K : Set ℝ} (hK : IsCompact K) (hK1 : (-1 : ℝ) ∉ K) (hK2 : (-r⁻¹ : ℝ) ∉ K) :
    TendstoUniformlyOn
      (fun (y : ℝ) (t : ℝ) ↦ (bergFn r ((t : ℂ) + (y : ℂ) * I)).im / Real.pi)
      (bergPhi r) (𝓝[>] 0) K := by
  let K₁ : Set ℝ := K ∩ Iic (-1)
  let K₂ : Set ℝ := K ∩ Ici (-1)
  have hK₁ : IsCompact K₁ := hK.inter_right isClosed_Iic
  have hK₂ : IsCompact K₂ := hK.inter_right isClosed_Ici
  have hK_eq : K = K₁ ∪ K₂ := by
    ext t
    simp only [K₁, K₂, mem_union, mem_inter_iff, mem_Iic, mem_Ici]
    constructor
    · intro ht
      rcases le_total t (-1) with hle | hge
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr ⟨ht, hge⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hinv1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hneg_inv_lt : -r⁻¹ < -1 := by linarith
  have hunif₁ : TendstoUniformlyOn
      (fun (y : ℝ) (t : ℝ) ↦ (bergFn r ((t : ℂ) + (y : ℂ) * I)).im / Real.pi)
      (bergPhi r) (𝓝[>] 0) K₁ := by
    let psiArg : ℝ → ℝ → ℝ := fun a b ↦
      if 0 < a then Real.arctan (b / a) else Real.pi + Real.arctan (b / a)
    let G : ℝ × ℝ → ℝ := fun p ↦
      (Real.log (Real.sqrt ((1 + p.2) ^ 2 + p.1 ^ 2)) * psiArg (1 + r * p.2) (r * p.1) -
        Real.log (Real.sqrt ((1 + r * p.2) ^ 2 + (r * p.1) ^ 2)) * psiArg (1 + p.2) p.1) /
        ((Real.log (Real.sqrt ((1 + p.2) ^ 2 + p.1 ^ 2)) ^ 2 + psiArg (1 + p.2) p.1 ^ 2) *
          Real.pi)
    have ht_lt1 : ∀ t ∈ K₁, t < -1 := fun t ht ↦ lt_of_le_of_ne ht.2 fun h ↦ hK1 (h ▸ ht.1)
    have ht_ne2 : ∀ t ∈ K₁, 1 + r * t ≠ 0 := fun t ht h0 ↦ hK2 (by
      have hmul : t = -r⁻¹ := by field_simp [hr0.ne']; linarith
      exact hmul ▸ ht.1)
    refine tendstoUniformlyOn_of_continuousOn_Icc hK₁ (F := G) ?_ ?_ ?_
    · have hpsi_cont1 : ContinuousOn (fun p : ℝ × ℝ ↦ psiArg (1 + p.2) p.1)
          (Icc (0 : ℝ) 1 ×ˢ K₁) := by
        intro p hp
        have hlt : 1 + p.2 < 0 := by linarith [ht_lt1 p.2 hp.2]
        have hopen : IsOpen {q : ℝ × ℝ | 1 + q.2 < 0} := isOpen_lt (by fun_prop) continuous_const
        have heq : (fun q : ℝ × ℝ ↦ psiArg (1 + q.2) q.1) =ᶠ[𝓝 p]
            (fun q : ℝ × ℝ ↦ Real.pi + Real.arctan (q.1 / (1 + q.2))) := by
          filter_upwards [hopen.mem_nhds hlt] with q hq
          simp [psiArg, not_lt.mpr hq.le]
        have hc : ContinuousAt (fun q : ℝ × ℝ ↦ Real.pi + Real.arctan (q.1 / (1 + q.2))) p :=
          continuousAt_const.add
            (Real.continuous_arctan.continuousAt.comp
              (continuousAt_fst.div (continuousAt_const.add continuousAt_snd) hlt.ne))
        exact (hc.congr heq.symm).continuousWithinAt
      have hpsi_cont2 : ContinuousOn (fun p : ℝ × ℝ ↦ psiArg (1 + r * p.2) (r * p.1))
          (Icc (0 : ℝ) 1 ×ˢ K₁) := by
        intro p hp
        have hne : 1 + r * p.2 ≠ 0 := ht_ne2 p.2 hp.2
        rcases hne.lt_or_gt with hlt | hgt
        · have hopen : IsOpen {q : ℝ × ℝ | 1 + r * q.2 < 0} :=
            isOpen_lt (by fun_prop) continuous_const
          have heq : (fun q : ℝ × ℝ ↦ psiArg (1 + r * q.2) (r * q.1)) =ᶠ[𝓝 p]
              (fun q : ℝ × ℝ ↦ Real.pi + Real.arctan ((r * q.1) / (1 + r * q.2))) := by
            filter_upwards [hopen.mem_nhds hlt] with q hq
            simp [psiArg, not_lt.mpr hq.le]
          have hc : ContinuousAt
              (fun q : ℝ × ℝ ↦ Real.pi + Real.arctan ((r * q.1) / (1 + r * q.2))) p :=
            continuousAt_const.add
              (Real.continuous_arctan.continuousAt.comp
                ((continuousAt_const.mul continuousAt_fst).div
                  (continuousAt_const.add (continuousAt_const.mul continuousAt_snd)) hne))
          exact (hc.congr heq.symm).continuousWithinAt
        · have hopen : IsOpen {q : ℝ × ℝ | 0 < 1 + r * q.2} :=
            isOpen_lt continuous_const (by fun_prop)
          have heq : (fun q : ℝ × ℝ ↦ psiArg (1 + r * q.2) (r * q.1)) =ᶠ[𝓝 p]
              (fun q : ℝ × ℝ ↦ Real.arctan ((r * q.1) / (1 + r * q.2))) := by
            filter_upwards [hopen.mem_nhds hgt] with q hq
            simp [psiArg, hq]
          have hc : ContinuousAt
              (fun q : ℝ × ℝ ↦ Real.arctan ((r * q.1) / (1 + r * q.2))) p :=
            Real.continuous_arctan.continuousAt.comp
              ((continuousAt_const.mul continuousAt_fst).div
                (continuousAt_const.add (continuousAt_const.mul continuousAt_snd)) hne)
          exact (hc.congr heq.symm).continuousWithinAt
      have hlog1 : ContinuousOn
          (fun p : ℝ × ℝ ↦ Real.log (Real.sqrt ((1 + p.2) ^ 2 + p.1 ^ 2)))
          (Icc (0 : ℝ) 1 ×ˢ K₁) := fun p hp ↦ by
        have hpos : 0 < (1 + p.2) ^ 2 + p.1 ^ 2 := by
          have h := sq_pos_iff.mpr (by linarith [ht_lt1 p.2 hp.2] : 1 + p.2 ≠ 0)
          linarith [sq_nonneg p.1]
        have hc : ContinuousAt (fun q : ℝ × ℝ ↦ Real.sqrt ((1 + q.2) ^ 2 + q.1 ^ 2)) p := by
          fun_prop
        exact (hc.log (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
      have hlog2 : ContinuousOn
          (fun p : ℝ × ℝ ↦ Real.log (Real.sqrt ((1 + r * p.2) ^ 2 + (r * p.1) ^ 2)))
          (Icc (0 : ℝ) 1 ×ˢ K₁) := fun p hp ↦ by
        have hpos : 0 < (1 + r * p.2) ^ 2 + (r * p.1) ^ 2 := by
          have h := sq_pos_iff.mpr (ht_ne2 p.2 hp.2)
          linarith [sq_nonneg (r * p.1)]
        have hc :
            ContinuousAt (fun q : ℝ × ℝ ↦ Real.sqrt ((1 + r * q.2) ^ 2 + (r * q.1) ^ 2)) p := by
          fun_prop
        exact (hc.log (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
      refine ((hlog1.mul hpsi_cont2).sub (hlog2.mul hpsi_cont1)).div
        (((hlog1.pow 2).add (hpsi_cont1.pow 2)).mul continuousOn_const) fun p hp ↦ ?_
      have hlt : 1 + p.2 < 0 := by linarith [ht_lt1 p.2 hp.2]
      have harc : -(Real.pi / 2) < Real.arctan (p.1 / (1 + p.2)) :=
        Real.neg_pi_div_two_lt_arctan _
      have hpsi_pos : 0 < psiArg (1 + p.2) p.1 := by
        simp only [psiArg, not_lt.mpr hlt.le, ↓reduceIte]
        linarith [Real.pi_pos]
      have hden_pos : 0 < Real.log (Real.sqrt ((1 + p.2) ^ 2 + p.1 ^ 2)) ^ 2 +
          psiArg (1 + p.2) p.1 ^ 2 := by positivity
      exact mul_ne_zero hden_pos.ne' Real.pi_ne_zero
    · intro t ht
      have hlt1 : t < -1 := ht_lt1 t ht
      have hne2 : 1 + r * t ≠ 0 := ht_ne2 t ht
      have hsq1 : Real.sqrt ((1 + t) ^ 2 + (0 : ℝ) ^ 2) = -t - 1 := by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
        ring
      have hsq2 : Real.sqrt ((1 + r * t) ^ 2 + (r * 0) ^ 2) = |1 + r * t| := by
        rw [mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      have hpsi1 : psiArg (1 + t) 0 = Real.pi := by
        simp [psiArg, show ¬ (0 < 1 + t) by linarith]
      rcases hne2.lt_or_gt with hrt_neg | hrt_pos
      · have ht_inv : t < -r⁻¹ := by
          have hm := mul_lt_mul_of_pos_left (by linarith : r * t < -1) (inv_pos.mpr hr0)
          rwa [← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul, mul_neg, mul_one] at hm
        have hpsi2 : psiArg (1 + r * t) (r * 0) = Real.pi := by
          simp [psiArg, show ¬ (0 < 1 + r * t) by linarith]
        have hlog_eq : Real.log (-t - 1) - Real.log |1 + r * t| =
            Real.log ((-t - 1) / (-1 - r * t)) := by
          rw [abs_of_neg hrt_neg, show -(1 + r * t) = -1 - r * t by ring,
            Real.log_div (by linarith) (by linarith)]
        dsimp only [G]
        rw [hsq1, hsq2, hpsi1, hpsi2, bergPhi_def]
        dsimp only
        rw [ite_eq_left ⟨ht_inv, hneg_inv_lt⟩]
        calc (Real.log (-t - 1) * Real.pi - Real.log |1 + r * t| * Real.pi) /
              ((Real.log (-t - 1) ^ 2 + Real.pi ^ 2) * Real.pi)
            = (Real.log (-t - 1) - Real.log |1 + r * t|) /
                (Real.log (-t - 1) ^ 2 + Real.pi ^ 2) := by
              field_simp [Real.pi_ne_zero]
          _ = Real.log ((-t - 1) / (-1 - r * t)) /
                (Real.log (-t - 1) ^ 2 + Real.pi ^ 2) := by rw [hlog_eq]
      · have ht_inv : -r⁻¹ < t := by
          have hm := mul_lt_mul_of_pos_left (by linarith : -1 < r * t) (inv_pos.mpr hr0)
          rwa [← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul, mul_neg, mul_one] at hm
        have hpsi2 : psiArg (1 + r * t) (r * 0) = 0 := by
          simp [psiArg, hrt_pos]
        dsimp only [G]
        rw [hsq1, hsq2, hpsi1, hpsi2, bergPhi_def]
        dsimp only
        rw [ite_eq_right (fun h ↦ lt_asymm ht_inv h.1), ite_eq_left ⟨ht_inv, hlt1⟩,
          abs_of_pos hrt_pos]
        field_simp [Real.pi_ne_zero]
        ring
    · intro y hy t ht
      have hy_pos : 0 < y := hy.1
      have hne1 : 1 + t ≠ 0 := by linarith [ht_lt1 t ht]
      have hne2 : 1 + r * t ≠ 0 := ht_ne2 t ht
      have hzH : (t : ℂ) + (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
        simpa [UpperHalfPlane.upperHalfPlaneSet] using hy_pos
      have hn1 : ‖1 + ((t : ℂ) + (y : ℂ) * I)‖ = Real.sqrt ((1 + t) ^ 2 + y ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq]
        simp [normSq_apply]; ring
      have hn2 : ‖1 + (r : ℂ) * ((t : ℂ) + (y : ℂ) * I)‖ =
          Real.sqrt ((1 + r * t) ^ 2 + (r * y) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq]
        simp [normSq_apply]; ring
      have harg1 : Complex.arg (1 + ((t : ℂ) + (y : ℂ) * I)) = psiArg (1 + t) y := by
        rw [show 1 + ((t : ℂ) + (y : ℂ) * I) = ((1 + t : ℝ) : ℂ) + (y : ℂ) * I by
          push_cast; ring]
        exact arg_of_re_ne_zero_of_im_pos hne1 hy_pos
      have harg2 : Complex.arg (1 + (r : ℂ) * ((t : ℂ) + (y : ℂ) * I)) =
          psiArg (1 + r * t) (r * y) := by
        rw [show 1 + (r : ℂ) * ((t : ℂ) + (y : ℂ) * I) =
            ((1 + r * t : ℝ) : ℂ) + ((r * y : ℝ) : ℂ) * I by push_cast; ring]
        exact arg_of_re_ne_zero_of_im_pos hne2 (mul_pos hr0 hy_pos)
      dsimp only [G]
      rw [im_bergFn_eq hzH, hn1, hn2, harg1, harg2]
      simp only [mul_comm r t, mul_comm r y]
      field_simp [Real.pi_ne_zero]
  have hunif₂ : TendstoUniformlyOn
      (fun (y : ℝ) (t : ℝ) ↦ (bergFn r ((t : ℂ) + (y : ℂ) * I)).im / Real.pi)
      (bergPhi r) (𝓝[>] 0) K₂ := by
    let G₂ : ℝ × ℝ → ℝ := fun p ↦ (bergFn r ((p.2 : ℂ) + (p.1 : ℂ) * I)).im / Real.pi
    have ht_gt1 : ∀ t ∈ K₂, -1 < t := fun t ht ↦ lt_of_le_of_ne ht.2 (fun h ↦ hK1 (h.symm ▸ ht.1))
    refine tendstoUniformlyOn_of_continuousOn_Icc hK₂ (F := G₂) ?_ ?_ (fun _ _ _ _ ↦ rfl)
    · intro p hp
      have hdom : ((p.2 : ℂ) + (p.1 : ℂ) * I).im ≠ 0 ∨
          max (-1) (-r⁻¹) < ((p.2 : ℂ) + (p.1 : ℂ) * I).re := by
        right
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        exact lt_of_le_of_lt (max_le le_rfl hneg_inv_lt.le) (ht_gt1 p.2 hp.2)
      have han := analyticOnNhd_bergFn hr0 ((p.2 : ℂ) + (p.1 : ℂ) * I) hdom
      have hc_arg : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ) + (q.1 : ℂ) * I) p := by fun_prop
      have hcomp : ContinuousAt (fun q : ℝ × ℝ ↦ bergFn r ((q.2 : ℂ) + (q.1 : ℂ) * I)) p :=
        han.continuousAt.comp_of_eq hc_arg rfl
      exact ((Complex.continuous_im.continuousAt.comp hcomp).div_const
        Real.pi).continuousWithinAt
    · intro t ht
      have hgt1 : -1 < t := ht_gt1 t ht
      have hmax : max (-1) (-r⁻¹) < t := lt_of_le_of_lt (max_le le_rfl hneg_inv_lt.le) hgt1
      have hphi0 : bergPhi r t = 0 := by
        rw [bergPhi_def]
        dsimp only
        rw [ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith)]
      dsimp only [G₂]
      rw [Complex.ofReal_zero, zero_mul, add_zero, bergFn_ofReal hr0 hmax, Complex.ofReal_im,
        zero_div, hphi0]
  rw [hK_eq]
  exact tendstoUniformlyOn_union hunif₁ hunif₂

end Papers.arxiv_2402_08378

end

end
