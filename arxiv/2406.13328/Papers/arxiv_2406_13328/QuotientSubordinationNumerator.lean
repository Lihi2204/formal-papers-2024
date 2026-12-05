module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerator Cone Estimates for Boundary Subordination ($1 < \alpha \le 2$)

Pointwise complex-power comparison lemmas and the numerator slope estimate
$\Im N \le 2 c u_y \Re N$ used in `QuotientSubordinationBoundary.lean`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2406_13328

section CpowBounds

lemma cpow_re_eq {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    (z ^ (p : ℂ)).re = ‖z‖ ^ p * Real.cos (p * z.arg) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.log]
  have hprod : (↑(Real.log ‖z‖) + ↑z.arg * Complex.I) * (p : ℂ) =
      ((p * Real.log ‖z‖ : ℝ) : ℂ) + ((p * z.arg : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hprod, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm p]

lemma cpow_im_eq {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    (z ^ (p : ℂ)).im = ‖z‖ ^ p * Real.sin (p * z.arg) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.log]
  have hprod : (↑(Real.log ‖z‖) + ↑z.arg * Complex.I) * (p : ℂ) =
      ((p * Real.log ‖z‖ : ℝ) : ℂ) + ((p * z.arg : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hprod, Complex.exp_add, ← Complex.ofReal_exp, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm p]

lemma re_cpow_pos_and_abs_im_le_tan {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : 0 < z.re) :
    0 < (z ^ (p : ℂ)).re ∧
      |(z ^ (p : ℂ)).im| ≤ Real.tan (p * Real.pi / 2) * (z ^ (p : ℂ)).re := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hparg_lt : |p * z.arg| < p * Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp0]
    nlinarith
  have hp_pi_lt : p * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos (p * z.arg) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp (hparg_lt.trans hp_pi_lt))
  have hre_pos : 0 < (z ^ (p : ℂ)).re := by
    rw [cpow_re_eq hz_ne p]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) p) hcos_pos
  refine ⟨hre_pos, ?_⟩
  rw [cpow_re_eq hz_ne p, cpow_im_eq hz_ne p, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) p)]
  have hsin_abs : |Real.sin (p * z.arg)| = Real.sin |p * z.arg| := by
    rcases le_total 0 (p * z.arg) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [(abs_lt.mp (hparg_lt.trans hp_pi_lt)).2, Real.pi_pos])
    · have hle_pi : -(p * z.arg) ≤ Real.pi := by
        linarith [(abs_lt.mp (hparg_lt.trans hp_pi_lt)).1, Real.pi_pos]
      have hsin_le0 : Real.sin (p * z.arg) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) hle_pi
        rw [Real.sin_neg] at this
        linarith
      rw [abs_of_nonpos hsin_le0, abs_of_nonpos h, Real.sin_neg]
  have hcos_abs : Real.cos (p * z.arg) = Real.cos |p * z.arg| := (Real.cos_abs _).symm
  have htan_le : Real.tan |p * z.arg| ≤ Real.tan (p * Real.pi / 2) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg (p * z.arg), Real.pi_pos], hparg_lt.trans hp_pi_lt⟩
      ⟨by linarith [Real.pi_pos, mul_pos hp0 Real.pi_pos], hp_pi_lt⟩ hparg_lt.le
  rw [hsin_abs, hcos_abs]
  have hdiv : Real.sin |p * z.arg| / Real.cos |p * z.arg| ≤ Real.tan (p * Real.pi / 2) := by
    rwa [← Real.tan_eq_sin_div_cos]
  have hcos_abs_pos : 0 < Real.cos |p * z.arg| := by rwa [← hcos_abs]
  calc
    ‖z‖ ^ p * Real.sin |p * z.arg| =
        ‖z‖ ^ p * ((Real.sin |p * z.arg| / Real.cos |p * z.arg|) * Real.cos |p * z.arg|) := by
      field_simp [hcos_abs_pos.ne']
    _ ≤ ‖z‖ ^ p * (Real.tan (p * Real.pi / 2) * Real.cos |p * z.arg|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv hcos_abs_pos.le)
        (Real.rpow_nonneg (norm_nonneg z) p)
    _ = Real.tan (p * Real.pi / 2) * (‖z‖ ^ p * Real.cos |p * z.arg|) := by ring

private lemma hasDerivAt_ofReal_add_I_cpow {x y p : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ (((s : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)))
      ((p : ℂ) * (((x : ℂ) + (y : ℂ) * Complex.I) ^ ((p : ℂ) - 1))) x := by
  set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hw_re : 0 < w.re := by simp [w, hx]
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
  simpa [Function.comp_def, w] using
    (((hasDerivAt_id' w).cpow_const hslit (c := (p : ℂ))).scomp x hlin).congr_deriv
      (by rw [smul_eq_mul]; ring)

private lemma hasDerivAt_add_I_ofReal_cpow {x s p : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ (((x : ℂ) + (u : ℂ) * Complex.I) ^ (p : ℂ)))
      (Complex.I * (p : ℂ) * (((x : ℂ) + (s : ℂ) * Complex.I) ^ ((p : ℂ) - 1))) s := by
  set w : ℂ := (x : ℂ) + (s : ℂ) * Complex.I
  have hw_re : 0 < w.re := by simp [w, hx]
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
  have hlin : HasDerivAt (fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * Complex.I) Complex.I s := by
    simpa using ((hasDerivAt_id' s).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
  simpa [Function.comp_def, w] using
    (((hasDerivAt_id' w).cpow_const hslit (c := (p : ℂ))).scomp s hlin).congr_deriv
      (by rw [smul_eq_mul]; ring)

lemma re_cpow_mono_x {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x₁ x₂ y : ℝ}
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) :
    (((x₁ : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).re ≤
      (((x₂ : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).re := by
  let φ : ℝ → ℝ := fun x ↦ (((x : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).re
  have hdiff : ∀ x ∈ Set.Icc x₁ x₂,
      HasDerivAt φ (((p : ℂ) * (((x : ℂ) + (y : ℂ) * Complex.I) ^ ((p : ℂ) - 1))).re) x := by
    intro x hxm
    have hd := hasDerivAt_ofReal_add_I_cpow (y := y) (p := p) (hx₁.trans_le hxm.1)
    simpa [φ, Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hmono : MonotoneOn φ (Set.Icc x₁ x₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x₁ x₂)
      (fun x hxm ↦ (hdiff x hxm).continuousAt.continuousWithinAt)
      (fun x hxm ↦ (hdiff x (interior_subset hxm)).differentiableAt.differentiableWithinAt) ?_
    intro x hxm
    have hx_pos : 0 < x := hx₁.trans_le (interior_subset hxm).1
    rw [(hdiff x (interior_subset hxm)).deriv]
    set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hw_re : 0 < w.re := by simp [w, hx_pos]
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    have hexp : ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.re_ofReal_mul, hexp, cpow_re_eq hw_ne (p - 1)]
    have hcos : 0 < Real.cos ((p - 1) * w.arg) := by
      refine Real.cos_pos_of_mem_Ioo (abs_lt.mp ?_)
      rw [abs_mul, abs_of_neg (sub_neg.mpr hp1), neg_sub]
      calc
        (1 - p) * |w.arg| ≤ 1 * |w.arg| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < Real.pi / 2 := by linarith
    exact (mul_pos hp0 (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_ne) _) hcos)).le
  exact hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx

lemma im_cpow_anti_x {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x₁ x₂ y : ℝ}
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hy : 0 ≤ y) :
    (((x₂ : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).im ≤
      (((x₁ : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).im := by
  let φ : ℝ → ℝ := fun x ↦ (((x : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).im
  have hdiff : ∀ x ∈ Set.Icc x₁ x₂,
      HasDerivAt φ (((p : ℂ) * (((x : ℂ) + (y : ℂ) * Complex.I) ^ ((p : ℂ) - 1))).im) x := by
    intro x hxm
    have hd := hasDerivAt_ofReal_add_I_cpow (y := y) (p := p) (hx₁.trans_le hxm.1)
    simpa [φ, Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hanti : AntitoneOn φ (Set.Icc x₁ x₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x₁ x₂)
      (fun x hxm ↦ (hdiff x hxm).continuousAt.continuousWithinAt)
      (fun x hxm ↦ (hdiff x (interior_subset hxm)).differentiableAt.differentiableWithinAt) ?_
    intro x hxm
    have hx_pos : 0 < x := hx₁.trans_le (interior_subset hxm).1
    rw [(hdiff x (interior_subset hxm)).deriv]
    set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hw_re : 0 < w.re := by simp [w, hx_pos]
    have hw_im : 0 ≤ w.im := by simp [w, hy]
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    have harg0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im
    have harg_pi : w.arg < Real.pi / 2 :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))).2
    have hexp : ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.im_ofReal_mul, hexp, cpow_im_eq hw_ne (p - 1)]
    have hsin : Real.sin ((p - 1) * w.arg) ≤ 0 := by
      rw [show (p - 1) * w.arg = -((1 - p) * w.arg) by ring, Real.sin_neg, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) harg0)
        (by nlinarith [Real.pi_pos])
    exact mul_nonpos_of_nonneg_of_nonpos hp0.le
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg w) _) hsin)
  exact hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx

lemma re_cpow_ge_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x y : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) :
    x ^ p ≤ (((x : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).re := by
  let ψ : ℝ → ℝ := fun s ↦ (((x : ℂ) + (s : ℂ) * Complex.I) ^ (p : ℂ)).re
  have hdiff : ∀ s ∈ Set.Icc 0 y,
      HasDerivAt ψ
        ((Complex.I * (p : ℂ) * (((x : ℂ) + (s : ℂ) * Complex.I) ^ ((p : ℂ) - 1))).re) s := by
    intro s _
    have hd := hasDerivAt_add_I_ofReal_cpow (x := x) (s := s) (p := p) hx
    simpa [ψ, Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd
  have hmono : MonotoneOn ψ (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun s hsm ↦ (hdiff s hsm).continuousAt.continuousWithinAt)
      (fun s hsm ↦ (hdiff s (interior_subset hsm)).differentiableAt.differentiableWithinAt) ?_
    intro s hsm
    have hs0 : 0 ≤ s := (interior_subset hsm).1
    rw [(hdiff s (interior_subset hsm)).deriv]
    set w : ℂ := (x : ℂ) + (s : ℂ) * Complex.I
    have hw_re : 0 < w.re := by simp [w, hx]
    have hw_im : 0 ≤ w.im := by simp [w, hs0]
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    have harg0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im
    have harg_pi : w.arg < Real.pi / 2 :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))).2
    have hre_eq : (Complex.I * (p : ℂ) * w ^ ((p : ℂ) - 1)).re =
        -(p * (w ^ ((p - 1 : ℝ) : ℂ)).im) := by
      have hexp : ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hexp, mul_assoc, Complex.I_mul]
      simp
    rw [hre_eq, cpow_im_eq hw_ne (p - 1)]
    have hsin : Real.sin ((p - 1) * w.arg) ≤ 0 := by
      rw [show (p - 1) * w.arg = -((1 - p) * w.arg) by ring, Real.sin_neg, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) harg0)
        (by nlinarith [Real.pi_pos])
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp0.le
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg w) _) hsin))
  have h0 : ψ 0 = x ^ p := by
    simp only [ψ, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_cpow hx.le,
      Complex.ofReal_re]
  rw [← h0]
  exact hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy

private lemma im_cpow_deriv_le {p x s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 < x) :
    (Complex.I * (p : ℂ) * (((x : ℂ) + (s : ℂ) * Complex.I) ^ ((p : ℂ) - 1))).im ≤
      p * (max x s) ^ (p - 1) := by
  set w : ℂ := (x : ℂ) + (s : ℂ) * Complex.I
  have hw_re : 0 < w.re := by simp [w, hx]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have him_eq : (Complex.I * (p : ℂ) * w ^ ((p : ℂ) - 1)).im =
      p * (w ^ ((p - 1 : ℝ) : ℂ)).re := by
    have hexp : ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hexp, mul_assoc, Complex.I_mul]
    simp
  rw [him_eq, cpow_re_eq hw_ne (p - 1)]
  have hnorm_max : max x s ≤ ‖w‖ := by
    refine max_le ?_ ?_
    · simpa [w] using Complex.re_le_norm w
    · simpa [w] using Complex.im_le_norm w
  have hrp : ‖w‖ ^ (p - 1) ≤ (max x s) ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_left hx) hnorm_max (by linarith)
  have hcos : Real.cos ((p - 1) * w.arg) ≤ 1 := Real.cos_le_one _
  calc
    p * (‖w‖ ^ (p - 1) * Real.cos ((p - 1) * w.arg)) ≤ p * (‖w‖ ^ (p - 1) * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcos (Real.rpow_nonneg (norm_nonneg w) _)) hp0.le
    _ ≤ p * (max x s) ^ (p - 1) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left hrp hp0.le

lemma im_cpow_le_of_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x y : ℝ}
    (hx : 0 < x) (hy0 : 0 ≤ y) (hyx : y ≤ x) :
    (((x : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).im ≤ p * y * x ^ (p - 1) := by
  let ψ : ℝ → ℝ := fun s ↦ (((x : ℂ) + (s : ℂ) * Complex.I) ^ (p : ℂ)).im
  let ψ' : ℝ → ℝ := fun s ↦
    (Complex.I * (p : ℂ) * (((x : ℂ) + (s : ℂ) * Complex.I) ^ ((p : ℂ) - 1))).im
  have hdiff : ∀ s ∈ Set.Icc 0 y, HasDerivAt ψ (ψ' s) s := fun s _ ↦ by
    have hd := hasDerivAt_add_I_ofReal_cpow (x := x) (s := s) (p := p) hx
    simpa [ψ, ψ', Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd
  have hcont : ContinuousOn ψ' (Set.Icc 0 y) := fun _ _ ↦ by
    have hcont_w : Continuous (fun u : ℝ ↦
        (Complex.I * (p : ℂ) * (((x : ℂ) + (u : ℂ) * Complex.I) ^ ((p : ℂ) - 1))).im) := by
      refine Complex.continuous_im.comp (continuous_const.mul ?_)
      exact Continuous.cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        continuous_const fun u ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hx]))
    exact hcont_w.continuousAt.continuousWithinAt
  have hftc : ψ y - ψ 0 = ∫ s in (0 : ℝ)..y, ψ' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy0
      (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hdiff s (Ioo_subset_Icc_self hs))
      (hcont.intervalIntegrable_of_Icc hy0)).symm
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_cpow hx.le,
      Complex.ofReal_im]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hy0
    (hcont.intervalIntegrable_of_Icc (μ := volume) hy0)
    (intervalIntegrable_const (c := p * x ^ (p - 1))) fun s hs ↦ by
    have hsx : s ≤ x := hs.2.trans hyx
    have hbd := im_cpow_deriv_le (s := s) hp0 hp1 hx
    rwa [max_eq_left hsx] at hbd
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  change ψ y ≤ p * y * x ^ (p - 1)
  linarith [hftc, hψ0, hmono]

lemma im_cpow_le_of_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) :
    (((x : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).im ≤ y ^ p - (1 - p) * x ^ p := by
  let ψ : ℝ → ℝ := fun s ↦ (((x : ℂ) + (s : ℂ) * Complex.I) ^ (p : ℂ)).im
  let ψ' : ℝ → ℝ := fun s ↦
    (Complex.I * (p : ℂ) * (((x : ℂ) + (s : ℂ) * Complex.I) ^ ((p : ℂ) - 1))).im
  have hdiff : ∀ s ∈ Set.Icc x y, HasDerivAt ψ (ψ' s) s := fun s _ ↦ by
    have hd := hasDerivAt_add_I_ofReal_cpow (x := x) (s := s) (p := p) hx
    simpa [ψ, ψ', Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd
  have hcont : ContinuousOn ψ' (Set.Icc x y) := fun _ _ ↦ by
    have hcont_w : Continuous (fun u : ℝ ↦
        (Complex.I * (p : ℂ) * (((x : ℂ) + (u : ℂ) * Complex.I) ^ ((p : ℂ) - 1))).im) := by
      refine Complex.continuous_im.comp (continuous_const.mul ?_)
      exact Continuous.cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        continuous_const fun u ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hx]))
    exact hcont_w.continuousAt.continuousWithinAt
  have hftc : ψ y - ψ x = ∫ s in x..y, ψ' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hdiff s (Ioo_subset_Icc_self hs))
      (hcont.intervalIntegrable_of_Icc hxy)).symm
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ p * s ^ (p - 1)) (Set.Icc x y) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact fun s hs ↦ (Real.continuousAt_rpow_const s (p - 1)
      (Or.inl (hx.trans_le hs.1).ne')).continuousWithinAt
  have hpow_int : ∫ s in x..y, p * s ^ (p - 1) = y ^ p - x ^ p := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (fun s hs ↦ (Real.continuousAt_rpow_const s p
        (Or.inl (hx.trans_le hs.1).ne')).continuousWithinAt)
      (fun s hs ↦ ?_) (hpow_cont.intervalIntegrable_of_Icc hxy)
    exact Real.hasDerivAt_rpow_const (Or.inl (hx.trans_le hs.1.le).ne')
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hxy
    (hcont.intervalIntegrable_of_Icc (μ := volume) hxy)
    (hpow_cont.intervalIntegrable_of_Icc (μ := volume) hxy) fun s hs ↦ by
    have hbd := im_cpow_deriv_le (s := s) hp0 hp1 hx
    rwa [max_eq_right hs.1] at hbd
  rw [← hftc, hpow_int] at hmono
  have hψx : ψ x ≤ p * x ^ p := by
    have h := im_cpow_le_of_le hp0 hp1 hx hx.le le_rfl
    have hx_pow : x * x ^ (p - 1) = x ^ p := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx 1 (p - 1)]
      ring_nf
    calc
      ψ x ≤ p * x * x ^ (p - 1) := h
      _ = p * (x * x ^ (p - 1)) := by ring
      _ = p * x ^ p := by rw [hx_pow]
  change ψ y ≤ y ^ p - (1 - p) * x ^ p
  linarith

lemma cpow_comb_ge_of_nonneg {p K : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hK : 0 ≤ K)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ (p - 1) * (x + p * K * y) ≤
      (((x : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).re +
        K * (((x : ℂ) + (y : ℂ) * Complex.I) ^ (p : ℂ)).im := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re; linarith
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have harg0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr (by simpa [hz_im] using hy)
  have harg_pi : z.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hz_re ▸ hx)))).2
  have hcos_ge : Real.cos z.arg ≤ Real.cos (p * z.arg) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hp0.le harg0)
      (by linarith [Real.pi_pos]) (mul_le_of_le_one_left harg0 hp1.le)
  have hsin_ge : p * Real.sin z.arg ≤ Real.sin (p * z.arg) := by
    have hconc := strictConcaveOn_sin_Icc.concaveOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hθ_mem : z.arg ∈ Set.Icc 0 Real.pi := ⟨harg0, by linarith [Real.pi_pos]⟩
    have h := hconc.2 h0_mem hθ_mem (by linarith : 0 ≤ 1 - p) hp0.le (by ring)
    simpa [Real.sin_zero] using h
  have hx_eq : x = ‖z‖ * Real.cos z.arg := by
    rw [← hz_re, Complex.cos_arg hz_ne, mul_div_cancel₀ _ hz_norm.ne']
  have hy_eq : y = ‖z‖ * Real.sin z.arg := by
    rw [← hz_im, Complex.sin_arg, mul_div_cancel₀ _ hz_norm.ne']
  have hrp : ‖z‖ ^ (p - 1) * ‖z‖ = ‖z‖ ^ p := by
    conv_lhs => rhs; rw [← Real.rpow_one ‖z‖]
    rw [← Real.rpow_add hz_norm (p - 1) 1]
    simp
  rw [cpow_re_eq hz_ne p, cpow_im_eq hz_ne p]
  calc
    ‖z‖ ^ (p - 1) * (x + p * K * y) =
        ‖z‖ ^ p * (Real.cos z.arg + K * (p * Real.sin z.arg)) := by
      rw [hx_eq, hy_eq]
      calc
        ‖z‖ ^ (p - 1) * (‖z‖ * Real.cos z.arg + p * K * (‖z‖ * Real.sin z.arg)) =
            (‖z‖ ^ (p - 1) * ‖z‖) * (Real.cos z.arg + K * (p * Real.sin z.arg)) := by ring
        _ = ‖z‖ ^ p * (Real.cos z.arg + K * (p * Real.sin z.arg)) := by rw [hrp]
    _ ≤ ‖z‖ ^ p * (Real.cos (p * z.arg) + K * Real.sin (p * z.arg)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hcos_ge (mul_le_mul_of_nonneg_left hsin_ge hK))
        (Real.rpow_nonneg (norm_nonneg z) p)
    _ = ‖z‖ ^ p * Real.cos (p * z.arg) + K * (‖z‖ ^ p * Real.sin (p * z.arg)) := by ring

lemma cpow_comb_ge_of_nonpos {p K : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hK : 0 ≤ K)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    ‖(x : ℂ) - (y : ℂ) * Complex.I‖ ^ (p - 1) * (x - K * y) ≤
      (((x : ℂ) - (y : ℂ) * Complex.I) ^ (p : ℂ)).re +
        K * (((x : ℂ) - (y : ℂ) * Complex.I) ^ (p : ℂ)).im := by
  set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  set z : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
  have hz_conj : z = starRingEnd ℂ w := by
    apply Complex.ext <;> simp [z, w]
  have hw_re : 0 < w.re := by simp [w, hx]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hw_arg0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr (by simp [w, hy])
  have hw_arg_pi : w.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))).2
  have hz_ne : z ≠ 0 := by rw [hz_conj]; exact (map_ne_zero (starRingEnd ℂ)).mpr hw_ne
  have hz_norm_eq : ‖z‖ = ‖w‖ := by rw [hz_conj, Complex.norm_conj]
  have hz_arg_eq : z.arg = -w.arg := by
    have hnotpi : w.arg ≠ Real.pi := by linarith [Real.pi_pos]
    rw [hz_conj, Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotpi)]
  have hcos_ge : Real.cos w.arg ≤ Real.cos (p * w.arg) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hp0.le hw_arg0)
      (by linarith [Real.pi_pos]) (mul_le_of_le_one_left hw_arg0 hp1.le)
  have hsin_le : Real.sin (p * w.arg) ≤ Real.sin w.arg :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [mul_nonneg hp0.le hw_arg0, Real.pi_pos],
        (mul_le_of_le_one_left hw_arg0 hp1.le).trans hw_arg_pi.le⟩
      ⟨by linarith [Real.pi_pos], hw_arg_pi.le⟩
      (mul_le_of_le_one_left hw_arg0 hp1.le)
  have hx_eq : x = ‖w‖ * Real.cos w.arg := by
    have hw_re' : w.re = x := by simp [w]
    rw [← hw_re', Complex.cos_arg hw_ne, mul_div_cancel₀ _ (norm_pos_iff.mpr hw_ne).ne']
  have hy_eq : y = ‖w‖ * Real.sin w.arg := by
    have hw_im' : w.im = y := by simp [w]
    rw [← hw_im', Complex.sin_arg, mul_div_cancel₀ _ (norm_pos_iff.mpr hw_ne).ne']
  have hrp : ‖w‖ ^ (p - 1) * ‖w‖ = ‖w‖ ^ p := by
    have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    conv_lhs => rhs; rw [← Real.rpow_one ‖w‖]
    rw [← Real.rpow_add hwp (p - 1) 1]
    simp
  rw [cpow_re_eq hz_ne p, cpow_im_eq hz_ne p, hz_norm_eq, hz_arg_eq, mul_neg, Real.cos_neg,
    Real.sin_neg]
  calc
    ‖w‖ ^ (p - 1) * (x - K * y) =
        ‖w‖ ^ p * (Real.cos w.arg - K * Real.sin w.arg) := by
      rw [hx_eq, hy_eq]
      calc
        ‖w‖ ^ (p - 1) * (‖w‖ * Real.cos w.arg - K * (‖w‖ * Real.sin w.arg)) =
            (‖w‖ ^ (p - 1) * ‖w‖) * (Real.cos w.arg - K * Real.sin w.arg) := by ring
        _ = ‖w‖ ^ p * (Real.cos w.arg - K * Real.sin w.arg) := by rw [hrp]
    _ ≤ ‖w‖ ^ p * (Real.cos (p * w.arg) + K * (-Real.sin (p * w.arg))) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg (norm_nonneg w) p)
    _ = ‖w‖ ^ p * Real.cos (p * w.arg) + K * (‖w‖ ^ p * -Real.sin (p * w.arg)) := by ring

end CpowBounds

section NumeratorBound

private noncomputable def auxG (p s : ℝ) : ℝ :=
  (2 * s / (1 - s) + 1 - p) * (1 - s) ^ p * (s / (p + 1) - s ^ 2 / (p + 2)) +
    s * (1 - s) ^ (p + 1) - (1 - (1 - s) ^ (p + 2)) / (p + 2)

private lemma auxG_deriv {p s : ℝ} (hp0 : 0 < p) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (auxG p)
      ((1 - s) ^ (p - 2) * (1 - p) * (2 + p - p * s) / ((p + 1) * (p + 2))) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hp1 : p + 1 ≠ 0 := by linarith
  have hp2 : p + 2 ≠ 0 := by linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have h1m : HasDerivAt (fun t : ℝ ↦ 2 * t / (1 - t) + 1 - p) (2 / (1 - s) ^ 2) s := by
    have hd := ((hasDerivAt_id' s).const_mul 2).div hlin h1s.ne'
    exact ((hd.add_const 1).sub_const p).congr_deriv (by field_simp [h1s.ne']; ring)
  have hp_rpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (-p * (1 - s) ^ (p - 1)) s :=
    (hlin.rpow_const (Or.inl h1s.ne')).congr_deriv (by ring)
  have hq : HasDerivAt (fun t : ℝ ↦ t / (p + 1) - t ^ 2 / (p + 2))
      (1 / (p + 1) - 2 * s / (p + 2)) s := by
    have h1 := (hasDerivAt_id' s).div_const (p + 1)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (p + 2)) (2 * s / (p + 2)) s := by
      refine ((hasDerivAt_pow 2 s).div_const (p + 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    exact h1.sub h2
  have hA := (h1m.mul hp_rpow).mul hq
  have hp1_rpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (p + 1)) (-(p + 1) * (1 - s) ^ p) s := by
    have hexp : p + 1 - 1 = p := by ring
    exact (hlin.rpow_const (Or.inl h1s.ne') (p := p + 1)).congr_deriv (by rw [hexp]; ring)
  have hB := (hasDerivAt_id' s).mul hp1_rpow
  have hp2_rpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (p + 2)) (-(p + 2) * (1 - s) ^ (p + 1)) s := by
    have hexp : p + 2 - 1 = p + 1 := by ring
    exact (hlin.rpow_const (Or.inl h1s.ne') (p := p + 2)).congr_deriv (by rw [hexp]; ring)
  have hC : HasDerivAt (fun t : ℝ ↦ (1 - (1 - t) ^ (p + 2)) / (p + 2)) ((1 - s) ^ (p + 1)) s := by
    refine ((hp2_rpow.const_sub 1).div_const (p + 2)).congr_deriv ?_
    field_simp [hp2]
  refine ((hA.add hB).sub hC).congr_deriv ?_
  have hrp1 : (1 - s) ^ (p - 1) = (1 - s) ^ (p - 2) * (1 - s) := by
    conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring]
    rw [Real.rpow_add h1s (p - 2) 1, Real.rpow_one]
  have hrp0 : (1 - s) ^ p = (1 - s) ^ (p - 2) * (1 - s) ^ 2 := by
    conv_lhs => rw [show p = (p - 2) + 2 by ring]
    rw [Real.rpow_add h1s (p - 2) 2, show (1 - s) ^ (2 : ℝ) = (1 - s) ^ 2 by norm_num]
  have hrp2 : (1 - s) ^ (p + 1) = (1 - s) ^ (p - 2) * (1 - s) ^ 3 := by
    conv_lhs => rw [show p + 1 = (p - 2) + 3 by ring]
    rw [Real.rpow_add h1s (p - 2) 3, show (1 - s) ^ (3 : ℝ) = (1 - s) ^ 3 by norm_num]
  simp only [Pi.mul_apply]
  rw [hrp1, hrp0, hrp2]
  field_simp [h1s.ne', hp1, hp2]
  ring

private lemma auxG_ge_bound {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (2 + p / 2) * ((1 - s) ^ (p - 1) - 1) / ((p + 1) * (p + 2)) ≤ auxG p s := by
  have h1s_pos : 0 < 1 - s := by linarith
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp [auxG]
  let G' : ℝ → ℝ := fun t ↦
    (1 - t) ^ (p - 2) * (1 - p) * (2 + p - p * t) / ((p + 1) * (p + 2))
  let L : ℝ → ℝ := fun t ↦
    (2 + p / 2) * (1 - p) * (1 - t) ^ (p - 2) / ((p + 1) * (p + 2))
  let F : ℝ → ℝ := fun t ↦
    (2 + p / 2) * ((1 - t) ^ (p - 1) - 1) / ((p + 1) * (p + 2))
  have hG_cont : ContinuousOn (auxG p) (Set.Icc 0 s) := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hs1]
    refine (((((continuousAt_id.const_mul 2).div (continuousAt_const.sub continuousAt_id) h1t).add
      continuousAt_const).sub continuousAt_const).mul
      ((Real.continuousAt_rpow_const (1 - t) p (Or.inl h1t)).comp
        (continuousAt_const.sub continuousAt_id))).mul ?_ |>.add ?_ |>.sub ?_
        |>.continuousWithinAt
    · exact (continuousAt_id.div_const _).sub ((continuousAt_id.pow 2).div_const _)
    · exact continuousAt_id.mul ((Real.continuousAt_rpow_const (1 - t) (p + 1) (Or.inl h1t)).comp
        (continuousAt_const.sub continuousAt_id))
    · exact (continuousAt_const.sub ((Real.continuousAt_rpow_const (1 - t) (p + 2)
        (Or.inl h1t)).comp (continuousAt_const.sub continuousAt_id))).div_const _
  have hG'_cont : ContinuousOn G' (Set.Icc 0 s) := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hs1]
    refine (((((Real.continuousAt_rpow_const (1 - t) (p - 2) (Or.inl h1t)).comp
      (continuousAt_const.sub continuousAt_id)).mul continuousAt_const).mul
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))).div_const
      _).continuousWithinAt
  have hL_cont : ContinuousOn L (Set.Icc 0 s) := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hs1]
    exact ((continuousAt_const.mul ((Real.continuousAt_rpow_const (1 - t) (p - 2)
      (Or.inl h1t)).comp (continuousAt_const.sub continuousAt_id))).div_const
      _).continuousWithinAt
  have hF_deriv : ∀ t ∈ Set.Icc 0 s, HasDerivAt F (L t) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hs1]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hrp := hlin.rpow_const (Or.inl h1t) (p := p - 1)
    have hexp : p - 1 - 1 = p - 2 := by ring
    refine (((hrp.sub_const 1).const_mul (2 + p / 2)).div_const
      ((p + 1) * (p + 2))).congr_deriv ?_
    rw [hexp]
    dsimp [L]
    ring
  have hG_int : ∫ t in (0 : ℝ)..s, G' t = auxG p s - auxG p 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_pos.le hG_cont
      (fun t ht ↦ auxG_deriv hp0 ht.1 (by linarith [ht.2, hs1]))
      (hG'_cont.intervalIntegrable_of_Icc hs_pos.le)
  have hF_int : ∫ t in (0 : ℝ)..s, L t = F s - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_pos.le
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hF_deriv t (Ioo_subset_Icc_self ht))
      (hL_cont.intervalIntegrable_of_Icc hs_pos.le)
  have hmono : ∫ t in (0 : ℝ)..s, L t ≤ ∫ t in (0 : ℝ)..s, G' t :=
    intervalIntegral.integral_mono_on (μ := volume) hs_pos.le
      (hL_cont.intervalIntegrable_of_Icc hs_pos.le)
      (hG'_cont.intervalIntegrable_of_Icc hs_pos.le) fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2, hs1]
    have hfac : 0 ≤ (1 - t) ^ (p - 2) * (1 - p) :=
      mul_nonneg (Real.rpow_nonneg h1t.le _) (by linarith)
    have hlin : 2 + p / 2 ≤ 2 + p - p * t := by nlinarith [ht.2]
    dsimp only [L, G']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      (2 + p / 2) * (1 - p) * (1 - t) ^ (p - 2) =
          (2 + p / 2) * ((1 - t) ^ (p - 2) * (1 - p)) := by ring
      _ ≤ (2 + p - p * t) * ((1 - t) ^ (p - 2) * (1 - p)) :=
        mul_le_mul_of_nonneg_right hlin hfac
      _ = (1 - t) ^ (p - 2) * (1 - p) * (2 + p - p * t) := by ring
  have hG0 : auxG p 0 = 0 := by simp [auxG]
  have hF0 : F 0 = 0 := by simp [F]
  have hres : F s ≤ auxG p s := by linarith [hF_int, hG_int, hG0, hF0, hmono]
  exact hres

lemma re_N_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) :
    0 < (∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).re := by
  have hu_re : 0 < u.re := by
    have h1 : ‖u - 1‖ < 1 := mem_ball_iff_norm.mp hu
    have h2 : 1 - u.re ≤ ‖1 - u‖ := by simpa using Complex.re_le_norm (1 - u)
    rw [norm_sub_rev] at h2
    linarith
  let a : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) + (t : ℂ) * u
  have ha_re : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (a t).re := fun t ht ↦ by
    simp only [a, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · norm_num
    · nlinarith [ht.2]
  have ha_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * (a t) ^ (p : ℂ)) (Set.Icc 0 1) := by
    refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn ?_
    refine ContinuousOn.cpow ?_ continuousOn_const fun t ht ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (ha_re t ht))
    exact (continuousOn_const.sub Complex.continuous_ofReal.continuousOn).add
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
    (ha_cont.intervalIntegrable_of_Icc zero_le_one)]
  simp only [Complex.reCLM_apply]
  refine intervalIntegral.integral_pos zero_lt_one
    (Complex.reCLM.continuous.comp_continuousOn ha_cont) ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro t ht
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg ht.1.le
      (re_cpow_pos_and_abs_im_le_tan hp0 hp1 (ha_re t ⟨ht.1.le, ht.2⟩)).1.le
  · rw [Complex.re_ofReal_mul]
    exact mul_pos (by norm_num)
      (re_cpow_pos_and_abs_im_le_tan hp0 hp1 (ha_re (1 / 2) ⟨by norm_num, by norm_num⟩)).1

lemma im_N_le_two_mul_c_mul_re_N {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {u : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) (huy : 0 < u.im)
    (hmargin : 1 - c ≤ (1 + p / 4) * ((1 + u.im) ^ (1 - p) - 1)) :
    (∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im ≤
      2 * c * u.im *
        (∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).re := by
  have hu_norm : ‖u - 1‖ < 1 := mem_ball_iff_norm.mp hu
  have hu_sq : (u.re - 1) ^ 2 + u.im ^ 2 < 1 := by
    have hns : (u.re - 1) ^ 2 + u.im ^ 2 = ‖u - 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      ring
    nlinarith [norm_nonneg (u - 1)]
  have hu_re : 0 < u.re := by nlinarith [sq_nonneg u.im]
  have huy1 : u.im < 1 := by nlinarith [sq_nonneg (u.re - 1)]
  let tc : ℝ := 1 / (1 + u.im)
  have htc_pos : 0 < tc := by positivity
  have htc_lt1 : tc < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1tc_eq : 1 - tc = u.im / (1 + u.im) := by
    dsimp [tc]; field_simp [show 1 + u.im ≠ 0 by linarith]; ring
  let a : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) + (t : ℂ) * u
  have ha_re_eq : ∀ t : ℝ, (a t).re = 1 - t + t * u.re := fun t ↦ by
    simp [a, Complex.add_re, Complex.sub_re, Complex.mul_re]
  have ha_im_eq : ∀ t : ℝ, (a t).im = t * u.im := fun t ↦ by
    simp [a, Complex.add_im, Complex.sub_im, Complex.mul_im]
  have ha_re_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (a t).re := fun t ht ↦ by
    rw [ha_re_eq]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · norm_num
    · nlinarith [ht.2]
  have ha_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * (a t) ^ (p : ℂ)) (Set.Icc 0 1) := by
    refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn ?_
    refine ContinuousOn.cpow ?_ continuousOn_const fun t ht ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (ha_re_pos t ht))
    exact (continuousOn_const.sub Complex.continuous_ofReal.continuousOn).add
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have ha_int : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) * (a t) ^ (p : ℂ)) volume 0 1 :=
    ha_cont.intervalIntegrable_of_Icc zero_le_one
  have hN_re_eq : (∫ t in (0 : ℝ)..1, (t : ℂ) * (a t) ^ (p : ℂ)).re =
      ∫ t in (0 : ℝ)..1, t * ((a t) ^ (p : ℂ)).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm ha_int]
    refine intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.reCLM_apply]
  have hN_im_eq : (∫ t in (0 : ℝ)..1, (t : ℂ) * (a t) ^ (p : ℂ)).im =
      ∫ t in (0 : ℝ)..1, t * ((a t) ^ (p : ℂ)).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm ha_int]
    refine intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.imCLM_apply]
  have hre_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * (1 - t) ^ p ≤ t * ((a t) ^ (p : ℂ)).re := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
    · simp only [sub_self, Real.zero_rpow hp0.ne', mul_zero, one_mul]
      exact (re_cpow_pos_and_abs_im_le_tan hp0 hp1 (ha_re_pos 1 ⟨zero_le_one, le_rfl⟩)).1.le
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
      have hre_ge : 1 - t ≤ (a t).re := by rw [ha_re_eq]; nlinarith [ht.1]
      have hz_eq : a t = ((a t).re : ℂ) + ((a t).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      refine mul_le_mul_of_nonneg_left ?_ ht.1
      calc
        (1 - t) ^ p ≤
            ((((1 - t : ℝ) : ℂ) + ((t * u.im : ℝ) : ℂ) * Complex.I) ^ (p : ℂ)).re := by
          simpa using re_cpow_ge_rpow hp0 hp1 h1t_pos (mul_nonneg ht.1 huy.le)
        _ ≤ ((a t) ^ (p : ℂ)).re := by
          rw [hz_eq, ha_im_eq]
          exact re_cpow_mono_x hp0 hp1 h1t_pos hre_ge
  have him_pt0 : ∀ t ∈ Set.Icc (0 : ℝ) tc,
      t * ((a t) ^ (p : ℂ)).im ≤ p * u.im * (t ^ 2 * (1 - t) ^ (p - 1)) := fun t ht ↦ by
    have h1t_pos : 0 < 1 - t := by linarith [ht.2, htc_lt1]
    have hre_ge : 1 - t ≤ (a t).re := by rw [ha_re_eq]; nlinarith [ht.1]
    have hty_le : t * u.im ≤ 1 - t := by
      have htc_mul : tc * (1 + u.im) = 1 := by
        dsimp [tc]; field_simp [show 1 + u.im ≠ 0 by linarith]
      have : t * (1 + u.im) ≤ tc * (1 + u.im) := mul_le_mul_of_nonneg_right ht.2 (by linarith)
      linarith
    have hz_eq : a t = ((a t).re : ℂ) + ((a t).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have h1 : ((a t) ^ (p : ℂ)).im ≤
        ((((1 - t : ℝ) : ℂ) + ((t * u.im : ℝ) : ℂ) * Complex.I) ^ (p : ℂ)).im := by
      rw [hz_eq, ha_im_eq]
      exact im_cpow_anti_x hp0 hp1 h1t_pos hre_ge (mul_nonneg ht.1 huy.le)
    have h2 := im_cpow_le_of_le hp0 hp1 h1t_pos (mul_nonneg ht.1 huy.le) hty_le
    have hcomb := h1.trans h2
    calc
      t * ((a t) ^ (p : ℂ)).im ≤ t * (p * (t * u.im) * (1 - t) ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left hcomb ht.1
      _ = p * u.im * (t ^ 2 * (1 - t) ^ (p - 1)) := by ring
  have him_pt1 : ∀ t ∈ Set.Icc tc 1,
      t * ((a t) ^ (p : ℂ)).im ≤ u.im ^ p * t ^ (p + 1) - (1 - p) * (t * (1 - t) ^ p) := by
    intro t ht
    have ht_pos : 0 < t := htc_pos.trans_le ht.1
    have hty_ge : 1 - t ≤ t * u.im := by
      have htc_mul : tc * (1 + u.im) = 1 := by
        dsimp [tc]; field_simp [show 1 + u.im ≠ 0 by linarith]
      have : tc * (1 + u.im) ≤ t * (1 + u.im) := mul_le_mul_of_nonneg_right ht.1 (by linarith)
      linarith
    have hprod_t : u.im ^ p * t ^ (p + 1) = t * (t * u.im) ^ p := by
      rw [Real.rpow_add ht_pos p 1, Real.rpow_one, Real.mul_rpow ht_pos.le huy.le]
      ring
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
    · simp only [sub_self, Real.zero_rpow hp0.ne', mul_zero, sub_zero, one_mul, mul_one,
        Real.one_rpow]
      have ha1 : a 1 = u := by simp [a]
      rw [ha1]
      rcases le_or_gt u.re u.im with hle | hgt
      · have h2 : (u ^ (p : ℂ)).im ≤ u.im ^ p - (1 - p) * u.re ^ p := by
          have hu_eq : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
          conv_lhs => rw [hu_eq]
          exact im_cpow_le_of_ge hp0 hp1 hu_re hle
        exact h2.trans (sub_le_self (u.im ^ p)
          (mul_nonneg (sub_nonneg.mpr hp1.le) (Real.rpow_nonneg hu_re.le p)))
      · have h1 : (u ^ (p : ℂ)).im ≤ (((u.im : ℂ) + (u.im : ℂ) * Complex.I) ^ (p : ℂ)).im := by
          have hu_eq : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
          conv_lhs => rw [hu_eq]
          exact im_cpow_anti_x hp0 hp1 huy hgt.le huy.le
        have h2 := im_cpow_le_of_le hp0 hp1 huy huy.le le_rfl
        have h3 : (((u.im : ℂ) + (u.im : ℂ) * Complex.I) ^ (p : ℂ)).im ≤ p * u.im ^ p := by
          have huy_mul : u.im * u.im ^ (p - 1) = u.im ^ p := by
            conv_lhs => lhs; rw [← Real.rpow_one u.im]
            rw [← Real.rpow_add huy 1 (p - 1)]
            ring_nf
          calc
            _ ≤ p * u.im * u.im ^ (p - 1) := h2
            _ = p * (u.im * u.im ^ (p - 1)) := by ring
            _ = p * u.im ^ p := by rw [huy_mul]
        exact (h1.trans h3).trans (mul_le_of_le_one_left (Real.rpow_nonneg huy.le p) hp1.le)
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
      have hre_ge : 1 - t ≤ (a t).re := by rw [ha_re_eq]; nlinarith [ht_pos]
      have hz_eq : a t = ((a t).re : ℂ) + ((a t).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      have h1 : ((a t) ^ (p : ℂ)).im ≤
          ((((1 - t : ℝ) : ℂ) + ((t * u.im : ℝ) : ℂ) * Complex.I) ^ (p : ℂ)).im := by
        rw [hz_eq, ha_im_eq]
        exact im_cpow_anti_x hp0 hp1 h1t_pos hre_ge (mul_nonneg ht_pos.le huy.le)
      have h2 := im_cpow_le_of_ge hp0 hp1 h1t_pos hty_ge
      rw [hprod_t]
      calc
        t * ((a t) ^ (p : ℂ)).im ≤ t * ((t * u.im) ^ p - (1 - p) * (1 - t) ^ p) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) ht_pos.le
        _ = t * (t * u.im) ^ p - (1 - p) * (t * (1 - t) ^ p) := by ring
  have h1t_cont : ContinuousOn (fun t : ℝ ↦ t * (1 - t) ^ p) (Set.Icc 0 1) :=
    continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ ↦ Or.inr hp0.le)
  have h1t_int_01 : ∫ t in (0 : ℝ)..1, t * (1 - t) ^ p = 1 / ((p + 1) * (p + 2)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ (1 - s) * s ^ p) 1
      (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hcomp
    have heq_fn : (fun t : ℝ ↦ (1 - (1 - t)) * (1 - t) ^ p) = fun t : ℝ ↦ t * (1 - t) ^ p := by
      ext t; ring
    rw [heq_fn] at hcomp
    have hanti : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (p + 1) / (p + 1) - x ^ (p + 2) / (p + 2))
          ((1 - s) * s ^ p) s := fun s _ ↦ by
      have hd1 := (Real.hasDerivAt_rpow_const (x := s) (p := p + 1)
        (Or.inr (by linarith))).div_const (p + 1)
      have hd2 := (Real.hasDerivAt_rpow_const (x := s) (p := p + 2)
        (Or.inr (by linarith))).div_const (p + 2)
      refine (hd1.sub hd2).congr_deriv ?_
      have hp1_ne : p + 1 ≠ 0 := by linarith
      have hp2_ne : p + 2 ≠ 0 := by linarith
      have he1 : p + 1 - 1 = p := by ring
      have he2 : p + 2 - 1 = p + 1 := by ring
      rw [he1, he2]
      by_cases hs0 : s = 0
      · subst hs0
        simp [Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p + 1 ≠ 0)]
      · have hs_add : s ^ (p + 1) = s * s ^ p := by
          rw [Real.rpow_add_one hs0 p]; ring
        rw [hs_add]
        field_simp [hp1_ne, hp2_ne]
    have hs_cont : ContinuousOn (fun s : ℝ ↦ (1 - s) * s ^ p) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul (continuousOn_id.rpow_const
        fun _ _ ↦ Or.inr hp0.le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun s hs ↦ (hanti s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hanti s (Ioo_subset_Icc_self hs))
      (hs_cont.intervalIntegrable_of_Icc zero_le_one)
    rw [hcomp, hftc]
    simp only [Real.one_rpow, one_div, Real.zero_rpow (by linarith : p + 1 ≠ 0),
      Real.zero_rpow (by linarith : p + 2 ≠ 0), zero_div, sub_self, sub_zero]
    field_simp [show p + 1 ≠ 0 by linarith, show p + 2 ≠ 0 by linarith]
    ring
  have h1t_int_tc1 : ∫ t in tc..1, t * (1 - t) ^ p =
      (1 - tc) ^ (p + 1) / (p + 1) - (1 - tc) ^ (p + 2) / (p + 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ (1 - s) * s ^ p) 1
      (a := tc) (b := 1)
    simp only [sub_self] at hcomp
    have heq_fn : (fun t : ℝ ↦ (1 - (1 - t)) * (1 - t) ^ p) = fun t : ℝ ↦ t * (1 - t) ^ p := by
      ext t; ring
    rw [heq_fn] at hcomp
    have hanti : ∀ s ∈ Set.Icc (0 : ℝ) (1 - tc),
        HasDerivAt (fun x : ℝ ↦ x ^ (p + 1) / (p + 1) - x ^ (p + 2) / (p + 2))
          ((1 - s) * s ^ p) s := fun s _ ↦ by
      have hd1 := (Real.hasDerivAt_rpow_const (x := s) (p := p + 1)
        (Or.inr (by linarith))).div_const (p + 1)
      have hd2 := (Real.hasDerivAt_rpow_const (x := s) (p := p + 2)
        (Or.inr (by linarith))).div_const (p + 2)
      refine (hd1.sub hd2).congr_deriv ?_
      have hp1_ne : p + 1 ≠ 0 := by linarith
      have hp2_ne : p + 2 ≠ 0 := by linarith
      have he1 : p + 1 - 1 = p := by ring
      have he2 : p + 2 - 1 = p + 1 := by ring
      rw [he1, he2]
      by_cases hs0 : s = 0
      · subst hs0
        simp [Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p + 1 ≠ 0)]
      · have hs_add : s ^ (p + 1) = s * s ^ p := by
          rw [Real.rpow_add_one hs0 p]; ring
        rw [hs_add]
        field_simp [hp1_ne, hp2_ne]
    have hs_cont : ContinuousOn (fun s : ℝ ↦ (1 - s) * s ^ p) (Set.Icc 0 (1 - tc)) :=
      (continuousOn_const.sub continuousOn_id).mul (continuousOn_id.rpow_const
        fun _ _ ↦ Or.inr hp0.le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (sub_nonneg.mpr htc_lt1.le)
      (fun s hs ↦ (hanti s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hanti s (Ioo_subset_Icc_self hs))
      (hs_cont.intervalIntegrable_of_Icc (sub_nonneg.mpr htc_lt1.le))
    rw [hcomp, hftc]
    simp only [Real.zero_rpow (by linarith : p + 1 ≠ 0),
      Real.zero_rpow (by linarith : p + 2 ≠ 0), zero_div, sub_self, sub_zero]
  have hIBP_tc : ∫ t in (0 : ℝ)..tc, p * u.im * (t ^ 2 * (1 - t) ^ (p - 1)) =
      u.im * (2 * (∫ t in (0 : ℝ)..tc, t * (1 - t) ^ p) - tc ^ 2 * (1 - tc) ^ p) := by
    have hcont_l : ContinuousOn (fun t : ℝ ↦ p * t ^ 2 * (1 - t) ^ (p - 1)) (Set.Icc 0 tc) := by
      refine (continuousOn_const.mul (continuousOn_id.pow 2)).mul ?_
      exact fun t ht ↦ (Real.continuousAt_rpow_const (1 - t) (p - 1)
        (Or.inl (by linarith [ht.2, htc_lt1]))).comp
        (continuousAt_const.sub continuousAt_id) |>.continuousWithinAt
    have hderiv_t2 : ∀ t ∈ Set.Icc (0 : ℝ) tc,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ p)
          (2 * (t * (1 - t) ^ p) - p * t ^ 2 * (1 - t) ^ (p - 1)) t := fun t ht ↦ by
      have h1t : 0 < 1 - t := by linarith [ht.2, htc_lt1]
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hd2 := hlin.rpow_const (Or.inl h1t.ne') (p := p)
      have hrp : (1 - t) ^ p = (1 - t) * (1 - t) ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add h1t 1 (p - 1), Real.rpow_one]
      refine (hd1.mul hd2).congr_deriv ?_
      rw [hrp]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htc_pos.le
      (fun t ht ↦ (hderiv_t2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv_t2 t (Ioo_subset_Icc_self ht))
      ((h1t_cont.mono (Set.Icc_subset_Icc_right htc_lt1.le) |>.const_mul 2).sub hcont_l
        |>.intervalIntegrable_of_Icc htc_pos.le)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_mul] at hftc
    have hsplit_int : ∫ t in (0 : ℝ)..tc, p * t ^ 2 * (1 - t) ^ (p - 1) =
        2 * (∫ t in (0 : ℝ)..tc, t * (1 - t) ^ p) - tc ^ 2 * (1 - tc) ^ p := by
      have hi1 := (h1t_cont.mono (Set.Icc_subset_Icc_right htc_lt1.le)).intervalIntegrable_of_Icc
        (μ := volume) htc_pos.le
      have hi2 := hcont_l.intervalIntegrable_of_Icc (μ := volume) htc_pos.le
      rw [intervalIntegral.integral_sub (hi1.const_mul 2) hi2, intervalIntegral.integral_const_mul]
        at hftc
      linarith
    have heq_u : (fun t : ℝ ↦ p * u.im * (t ^ 2 * (1 - t) ^ (p - 1))) =
        fun t : ℝ ↦ u.im * (p * t ^ 2 * (1 - t) ^ (p - 1)) := by ext t; ring
    rw [heq_u, intervalIntegral.integral_const_mul, hsplit_int]
  have hpow_tc1 : ∫ t in tc..1, u.im ^ p * t ^ (p + 1) =
      u.im ^ p * ((1 - tc ^ (p + 2)) / (p + 2)) := by
    have hcont_t : ContinuousOn (fun t : ℝ ↦ t ^ (p + 1)) (Set.Icc tc 1) :=
      fun t ht ↦ (Real.continuousAt_rpow_const t (p + 1)
        (Or.inl (htc_pos.trans_le ht.1).ne')).continuousWithinAt
    have hderiv_t : ∀ t ∈ Set.Icc tc 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (p + 2) / (p + 2)) (t ^ (p + 1)) t := fun t ht ↦ by
      have ht_pos : 0 < t := htc_pos.trans_le ht.1
      have hd := (Real.hasDerivAt_rpow_const (x := t) (p := p + 2)
        (Or.inl ht_pos.ne')).div_const (p + 2)
      refine hd.congr_deriv ?_
      have hexp : p + 2 - 1 = p + 1 := by ring
      rw [hexp]
      field_simp [show p + 2 ≠ 0 by linarith]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htc_lt1.le
      (fun t ht ↦ (hderiv_t t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv_t t (Ioo_subset_Icc_self ht))
      (hcont_t.intervalIntegrable_of_Icc htc_lt1.le)
    rw [Real.one_rpow] at hftc
    rw [intervalIntegral.integral_const_mul, hftc]
    ring
  have hre_cont : ContinuousOn (fun t : ℝ ↦ t * ((a t) ^ (p : ℂ)).re) (Set.Icc 0 1) := by
    have heq : (fun t : ℝ ↦ t * ((a t) ^ (p : ℂ)).re) =
        fun t : ℝ ↦ Complex.reCLM ((t : ℂ) * (a t) ^ (p : ℂ)) := by
      ext t; simp [Complex.reCLM_apply]
    rw [heq]
    exact Complex.reCLM.continuous.comp_continuousOn ha_cont
  have hN_re_ge : 1 / ((p + 1) * (p + 2)) ≤
      (∫ t in (0 : ℝ)..1, (t : ℂ) * (a t) ^ (p : ℂ)).re := by
    rw [hN_re_eq, ← h1t_int_01]
    exact intervalIntegral.integral_mono_on zero_le_one
      (h1t_cont.intervalIntegrable_of_Icc zero_le_one)
      (hre_cont.intervalIntegrable_of_Icc zero_le_one) hre_pt
  have hN_im_le : (∫ t in (0 : ℝ)..1, (t : ℂ) * (a t) ^ (p : ℂ)).im ≤
      u.im * (2 * (∫ t in (0 : ℝ)..tc, t * (1 - t) ^ p) - tc ^ 2 * (1 - tc) ^ p) +
        (u.im ^ p * ((1 - tc ^ (p + 2)) / (p + 2)) -
          (1 - p) * (∫ t in tc..1, t * (1 - t) ^ p)) := by
    have him_cont : ContinuousOn (fun t : ℝ ↦ t * ((a t) ^ (p : ℂ)).im) (Set.Icc 0 1) := by
      have heq : (fun t : ℝ ↦ t * ((a t) ^ (p : ℂ)).im) =
          fun t : ℝ ↦ Complex.imCLM ((t : ℂ) * (a t) ^ (p : ℂ)) := by
        ext t; simp [Complex.imCLM_apply]
      rw [heq]
      exact Complex.imCLM.continuous.comp_continuousOn ha_cont
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((him_cont.mono (Set.Icc_subset_Icc_right htc_lt1.le)).intervalIntegrable_of_Icc htc_pos.le)
      ((him_cont.mono (Set.Icc_subset_Icc_left htc_pos.le)).intervalIntegrable_of_Icc
        htc_lt1.le)).symm
    have hleft_cont : ContinuousOn (fun t : ℝ ↦ p * u.im * (t ^ 2 * (1 - t) ^ (p - 1)))
        (Set.Icc 0 tc) := by
      refine continuousOn_const.mul ((continuousOn_id.pow 2).mul ?_)
      exact fun t ht ↦ (Real.continuousAt_rpow_const (1 - t) (p - 1)
        (Or.inl (by linarith [ht.2, htc_lt1]))).comp
        (continuousAt_const.sub continuousAt_id) |>.continuousWithinAt
    have hright_cont1 : ContinuousOn (fun t : ℝ ↦ u.im ^ p * t ^ (p + 1)) (Set.Icc tc 1) :=
      continuousOn_const.mul (fun t ht ↦ (Real.continuousAt_rpow_const t (p + 1)
        (Or.inl (htc_pos.trans_le ht.1).ne')).continuousWithinAt)
    have hright_cont2 : ContinuousOn (fun t : ℝ ↦ (1 - p) * (t * (1 - t) ^ p)) (Set.Icc tc 1) :=
      continuousOn_const.mul (h1t_cont.mono (Set.Icc_subset_Icc_left htc_pos.le))
    have hle0 := intervalIntegral.integral_mono_on (μ := volume) htc_pos.le
      ((him_cont.mono (Set.Icc_subset_Icc_right htc_lt1.le)).intervalIntegrable_of_Icc
        (μ := volume) htc_pos.le)
      (hleft_cont.intervalIntegrable_of_Icc (μ := volume) htc_pos.le) him_pt0
    have hle1 := intervalIntegral.integral_mono_on (μ := volume) htc_lt1.le
      ((him_cont.mono (Set.Icc_subset_Icc_left htc_pos.le)).intervalIntegrable_of_Icc
        (μ := volume) htc_lt1.le)
      ((hright_cont1.sub hright_cont2).intervalIntegrable_of_Icc (μ := volume) htc_lt1.le)
      him_pt1
    dsimp only [Pi.sub_apply] at hle1
    rw [intervalIntegral.integral_sub
        (hright_cont1.intervalIntegrable_of_Icc (μ := volume) htc_lt1.le)
        (hright_cont2.intervalIntegrable_of_Icc (μ := volume) htc_lt1.le)] at hle1
    rw [hpow_tc1, intervalIntegral.integral_const_mul] at hle1
    rw [hIBP_tc] at hle0
    rw [hN_im_eq, hsplit]
    exact add_le_add hle0 hle1
  let s : ℝ := u.im / (1 + u.im)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 / 2 := by
    dsimp [s]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1s_eq : 1 - s = tc := by
    dsimp [s, tc]
    field_simp [show 1 + u.im ≠ 0 by linarith]
    ring
  have hs_eq_uy : u.im = s / (1 - s) := by
    rw [h1s_eq]
    dsimp [s, tc]
    field_simp [show 1 + u.im ≠ 0 by linarith]
  have htc_uy : tc * u.im = s := by
    dsimp [tc, s]; ring
  have h01_split : ∫ t in (0 : ℝ)..tc, t * (1 - t) ^ p =
      1 / ((p + 1) * (p + 2)) - ∫ t in tc..1, t * (1 - t) ^ p := by
    have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((h1t_cont.mono (Set.Icc_subset_Icc_right htc_lt1.le)).intervalIntegrable_of_Icc htc_pos.le)
      ((h1t_cont.mono (Set.Icc_subset_Icc_left htc_pos.le)).intervalIntegrable_of_Icc htc_lt1.le)
    linarith [h1t_int_01]
  have halg_G : 2 * u.im * (1 / ((p + 1) * (p + 2))) -
      (u.im * (2 * (∫ t in (0 : ℝ)..tc, t * (1 - t) ^ p) - tc ^ 2 * (1 - tc) ^ p) +
        (u.im ^ p * ((1 - tc ^ (p + 2)) / (p + 2)) -
          (1 - p) * (∫ t in tc..1, t * (1 - t) ^ p))) =
      u.im ^ p * auxG p s := by
    rw [h01_split, h1t_int_tc1, h1tc_eq]
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have h1tc_pos : 0 < 1 - s := by rw [h1s_eq]; exact htc_pos
    have hsp : s ^ p = u.im ^ p * (1 - s) ^ p := by
      calc
        s ^ p = (u.im * (1 - s)) ^ p := by rw [h1s_eq, ← htc_uy, mul_comm]
        _ = u.im ^ p * (1 - s) ^ p := Real.mul_rpow huy.le h1tc_pos.le
    have hsp1 : s ^ (p + 1) = u.im ^ p * (1 - s) ^ p * s := by
      rw [Real.rpow_add hs_pos p 1, Real.rpow_one, hsp]
    have hsp2 : s ^ (p + 2) = u.im ^ p * (1 - s) ^ p * s ^ 2 := by
      rw [Real.rpow_add hs_pos p 2, show s ^ (2 : ℝ) = s ^ 2 by norm_num, hsp]
    have ht1s : tc = 1 - s := h1s_eq.symm
    have htcp1 : (1 - s) ^ (p + 1) = (1 - s) ^ p * (1 - s) := by
      rw [Real.rpow_add h1tc_pos p 1, Real.rpow_one]
    have htcp2 : (1 - s) ^ (p + 2) = (1 - s) ^ p * (1 - s) ^ 2 := by
      rw [Real.rpow_add h1tc_pos p 2, show (1 - s) ^ (2 : ℝ) = (1 - s) ^ 2 by norm_num]
    rw [hsp1, hsp2, hsp, ht1s]
    dsimp only [auxG]
    rw [htcp1, htcp2]
    have heq1 : u.im * (1 - s) ^ 2 = s * (1 - s) := by
      rw [hs_eq_uy]
      field_simp [h1tc_pos.ne']
    have heq2 : 2 * u.im + 1 - p = 2 * s / (1 - s) + 1 - p := by
      rw [hs_eq_uy]
      ring
    calc
      2 * u.im * (1 / ((p + 1) * (p + 2))) -
          (u.im * (2 * (1 / ((p + 1) * (p + 2)) -
            (u.im ^ p * (1 - s) ^ p * s / (p + 1) - u.im ^ p * (1 - s) ^ p * s ^ 2 / (p + 2))) -
            (1 - s) ^ 2 * (u.im ^ p * (1 - s) ^ p)) +
            (u.im ^ p * ((1 - (1 - s) ^ p * (1 - s) ^ 2) / (p + 2)) -
              (1 - p) * (u.im ^ p * (1 - s) ^ p * s / (p + 1) -
                u.im ^ p * (1 - s) ^ p * s ^ 2 / (p + 2))))
        = u.im ^ p * ((2 * u.im + 1 - p) * (1 - s) ^ p * (s / (p + 1) - s ^ 2 / (p + 2)) +
            (u.im * (1 - s) ^ 2) * (1 - s) ^ p -
            (1 - (1 - s) ^ p * (1 - s) ^ 2) / (p + 2)) := by ring
      _ = u.im ^ p * ((2 * s / (1 - s) + 1 - p) * (1 - s) ^ p * (s / (p + 1) - s ^ 2 / (p + 2)) +
            s * ((1 - s) ^ p * (1 - s)) - (1 - (1 - s) ^ p * (1 - s) ^ 2) / (p + 2)) := by
          rw [heq1, heq2]; ring
  have hG_lb := auxG_ge_bound hp0 hp1 hs0 hs1
  have h1s_rpow : (1 - s) ^ (p - 1) = (1 + u.im) ^ (1 - p) := by
    rw [h1s_eq]
    dsimp [tc]
    rw [one_div, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
    ring_nf
  rw [h1s_rpow] at hG_lb
  have huy_split : u.im = u.im ^ p * u.im ^ (1 - p) := by
    conv_lhs => rw [← Real.rpow_one u.im]
    rw [← Real.rpow_add huy p (1 - p)]
    ring_nf
  have huy_1p_le : u.im ^ (1 - p) ≤ 1 := Real.rpow_le_one huy.le huy1.le (by linarith)
  have hdiff_nonneg : 2 * (1 - c) * u.im * (1 / ((p + 1) * (p + 2))) ≤ u.im ^ p * auxG p s := by
    have hm1 : 2 * (1 - c) * u.im ^ (1 - p) ≤ 2 * (1 - c) :=
      mul_le_of_le_one_right (mul_nonneg zero_le_two (sub_nonneg.mpr hc1)) huy_1p_le
    have hm2 : 2 * (1 - c) ≤ (2 + p / 2) * ((1 + u.im) ^ (1 - p) - 1) := by linarith
    have hdiv : 2 * (1 - c) * u.im ^ (1 - p) / ((p + 1) * (p + 2)) ≤
        (2 + p / 2) * ((1 + u.im) ^ (1 - p) - 1) / ((p + 1) * (p + 2)) :=
      div_le_div_of_nonneg_right (hm1.trans hm2) (by positivity)
    calc
      2 * (1 - c) * u.im * (1 / ((p + 1) * (p + 2))) =
          u.im ^ p * (2 * (1 - c) * u.im ^ (1 - p) / ((p + 1) * (p + 2))) := by
        conv_lhs => rw [huy_split]
        ring
      _ ≤ u.im ^ p * ((2 + p / 2) * ((1 + u.im) ^ (1 - p) - 1) / ((p + 1) * (p + 2))) :=
        mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg huy.le p)
      _ ≤ u.im ^ p * auxG p s :=
        mul_le_mul_of_nonneg_left hG_lb (Real.rpow_nonneg huy.le p)
  have hre_mul : 2 * c * u.im * (1 / ((p + 1) * (p + 2))) ≤
      2 * c * u.im * (∫ t in (0 : ℝ)..1, (t : ℂ) * (a t) ^ (p : ℂ)).re :=
    mul_le_mul_of_nonneg_left hN_re_ge (by positivity)
  linarith

end NumeratorBound

end Papers.arxiv_2406_13328
