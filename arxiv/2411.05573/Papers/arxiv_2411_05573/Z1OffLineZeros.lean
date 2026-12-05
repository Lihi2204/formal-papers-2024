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

public import Papers.arxiv_2411_05573.Z1HorizontalLine

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2411_05573.Z1CriticalLine
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Global Upper-Half-Plane Off-Line Zero Finiteness for `Z₁(s)`

This module removes the vertical-strip restriction `-1 ≤ Re s ≤ 2` from Lemma 1(3) for the
Conrey–Ghosh auxiliary function
`Z₁(s) = ζ'(s) - (1 / 2) (χ'/χ)(s) ζ(s)`, proving unconditionally that `Z₁` has only finitely
many zeros in `{s : ℂ | 2 ≤ s.re ∧ 0 < s.im}` and concluding that `Z₁` has only finitely many
off-line zeros in the entire open upper half-plane `{s : ℂ | 0 < s.im}` (hence at most `log T` up
to height `T` for all sufficiently large `T`).

Each global off-line zero result is proved conditionally as `*_of_rh` under
`(hRH : RiemannHypothesis)` using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and instantiated unconditionally as the headline theorem using
`RiemannZeta.riemannHypothesis`.

## Main declarations

* `Papers.arxiv_2411_05573.finite_Z1_zeros_re_ne_half_upperHalf_of_rh`,
  `Papers.arxiv_2411_05573.finite_Z1_zeros_re_ne_half_upperHalf`: the set
  `{s : ℂ | s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}` of all off-line zeros of `Z₁` in the open
  upper half-plane is finite (conditional `_of_rh` companion and unconditional headline).
* `Papers.arxiv_2411_05573.Z1_zeros_re_ne_half_upperHalf_card_le_log_of_rh`,
  `Papers.arxiv_2411_05573.Z1_zeros_re_ne_half_upperHalf_card_le_log`: for all sufficiently
  large `T`, the number of off-line zeros of `Z₁` in `{0 < Im s ≤ T}` is at most `log T`
  (conditional `_of_rh` companion and unconditional headline).

## Source correspondence

`main.tex` (Hughes–Lugmayer–Pearce-Crump), Lemma 1(3)
(`\label{lem:CGLemma}`, line 227).

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Real Set Topology
open PaperLib
open scoped ComplexConjugate

namespace Papers.arxiv_2411_05573

/-! ### Trigonometric, digamma, and zeta logarithmic-derivative estimates on `Re s ≥ 2` -/

private lemma sin_nat_mul_pi_complex (k : ℕ) :
    Complex.sin ((k : ℂ) * (Real.pi : ℂ)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Complex.sin_add, ih, Complex.cos_pi, Complex.sin_pi]
    ring

private lemma cos_nat_mul_pi_complex (k : ℕ) :
    Complex.cos ((k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Complex.cos_add, ih, Complex.cos_pi, Complex.sin_pi]
    ring

private lemma cot_im_le_neg_div {z : ℂ} (hz : 0 < z.im) :
    (Complex.cot z).im ≤ -(z.im / (2 * (1 + 2 * z.im))) := by
  set u : ℂ := Complex.exp (2 * z * I)
  have hu_norm : ‖u‖ = Real.exp (-2 * z.im) := by
    rw [Complex.norm_exp]; congr 1; simp
  have hu_lt1 : ‖u‖ < 1 := by
    rw [hu_norm, Real.exp_lt_one_iff]; linarith
  have h1u_ne : 1 - u ≠ 0 := fun h ↦ by
    have : ‖u‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  have h1u_le : ‖1 - u‖ ≤ 2 :=
    (norm_sub_le 1 u).trans (by rw [norm_one]; linarith)
  have hcot_eq : Complex.cot z = -I * ((1 + u) / (1 - u)) := by
    set q : ℂ := Complex.exp (z * I)
    have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
    have hq_inv : Complex.exp (-z * I) = q⁻¹ := by
      rw [show -z * I = -(z * I) by ring, Complex.exp_neg]
    have hu_eq : u = q ^ 2 := by
      dsimp [u, q]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hsin_ne : q - q⁻¹ ≠ 0 := fun h ↦ h1u_ne <| by
      have hq2 : q ^ 2 = 1 := by
        calc q ^ 2 = q * q := sq q
          _ = q * q⁻¹ := by rw [← sub_eq_zero.mp h]
          _ = 1 := mul_inv_cancel₀ hq_ne
      rw [hu_eq, hq2, sub_self]
    rw [Complex.cot, Complex.cos, Complex.sin, hq_inv, hu_eq]
    field_simp [hq_ne, hsin_ne, h1u_ne, I_ne_zero]
    rw [I_sq]; ring
  have hre_div : ((1 + u) / (1 - u)).re = (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
    have hns : (Complex.normSq (1 - u) : ℝ) = ‖1 - u‖ ^ 2 := (Complex.sq_norm (1 - u)).symm
    have hmul : ((1 + u) * starRingEnd ℂ (1 - u)).re = 1 - ‖u‖ ^ 2 := by
      have h1 : (1 + u) * starRingEnd ℂ (1 - u) =
          1 - (u * conj u) + (u - conj u) := by simp only [map_sub, map_one]; ring
      rw [h1, Complex.mul_conj, Complex.sq_norm]
      simp [sub_re, add_re]
    rw [div_eq_mul_inv, Complex.inv_def, hns, ← mul_assoc, Complex.re_mul_ofReal, hmul,
      div_eq_mul_inv]
  have hpos : 0 < 1 + 2 * z.im := by linarith
  have hexp_inv : 1 - ‖u‖ ≥ 2 * z.im / (1 + 2 * z.im) := by
    rw [hu_norm]
    have h1 : Real.exp (-2 * z.im) ≤ 1 / (1 + 2 * z.im) := by
      rw [show -2 * z.im = -(2 * z.im) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (2 * z.im)])
    have h2 : 1 - 1 / (1 + 2 * z.im) = 2 * z.im / (1 + 2 * z.im) := by
      field_simp [hpos.ne']; ring
    linarith
  have hre_ge : z.im / (2 * (1 + 2 * z.im)) ≤ ((1 + u) / (1 - u)).re := by
    rw [hre_div]
    have hnum : 1 - ‖u‖ ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hden : ‖1 - u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - u)]
    have hpos_d : 0 < ‖1 - u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1u_ne)
    calc z.im / (2 * (1 + 2 * z.im))
        = (2 * z.im / (1 + 2 * z.im)) / 4 := by field_simp [hpos.ne']; ring
      _ ≤ (1 - ‖u‖) / 4 := div_le_div_of_nonneg_right hexp_inv (by norm_num)
      _ ≤ (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 :=
          div_le_div₀ (by linarith [norm_nonneg u]) hnum hpos_d hden
  have him_cot : (Complex.cot z).im = -((1 + u) / (1 - u)).re := by
    rw [hcot_eq]; simp
  linarith

private lemma analyticAt_digamma_slit {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ Complex.digamma z :=
  (TauCeti.analyticOnNhd_logGamma.deriv z hz).congr <| by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw; exact TauCeti.deriv_logGamma hw

private lemma abs_im_digamma_le_of_four_le_re {w : ℂ} (hre : 4 ≤ w.re) (him : 0 < w.im) :
    |(Complex.digamma w).im| ≤ 6 * w.im / w.re := by
  have hconj : conj (Complex.digamma (w.re : ℂ)) = Complex.digamma (w.re : ℂ) := by
    have hne : ∀ m : ℕ, (w.re : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Complex.digamma_def, logDeriv_apply, map_div₀, ← Complex.Gamma_conj, Complex.conj_ofReal]
    congr 1
    have hd : HasDerivAt Complex.Gamma (conj (deriv Complex.Gamma (w.re : ℂ))) (w.re : ℂ) := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hmap : Tendsto (starRingEnd ℂ) (𝓝[≠] (w.re : ℂ)) (𝓝[≠] (w.re : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (Complex.continuous_conj.tendsto (w.re : ℂ)).mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with z hz h
              exact hz ((starRingEnd ℂ).injective (by simpa using h)))
      refine (((Complex.continuous_conj.tendsto _).comp
        (hasDerivAt_iff_tendsto_slope.mp
          (Complex.differentiableAt_Gamma _ hne).hasDerivAt)).comp hmap).congr fun z ↦ ?_
      simp only [Function.comp_apply, slope_def_field, Complex.Gamma_conj, map_div₀, map_sub,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
      rw [← Complex.Gamma_conj, Complex.conj_ofReal]
    exact hd.deriv.symm
  have him0 : (Complex.digamma (w.re : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have hderiv_bd : ∀ z : ℂ, z.re = w.re → ‖deriv Complex.digamma z‖ ≤ 6 / w.re := fun z hzre ↦ by
    set r : ℝ := w.re / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    set g : ℂ → ℂ := fun ζ ↦ Complex.digamma ζ - Complex.log ζ
    have hslit_cl : ∀ ζ ∈ closedBall z r, 0 < ζ.re ∧ r ≤ ‖ζ‖ := fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hζ
      have hre_diff : |ζ.re - z.re| ≤ r := by
        simpa [sub_re] using (Complex.abs_re_le_norm (ζ - z)).trans hζ
      have hre_lo : r ≤ ζ.re := by dsimp [r] at hre_diff ⊢; linarith [(abs_le.mp hre_diff).1]
      exact ⟨hr_pos.trans_le hre_lo,
        hre_lo.trans ((le_abs_self ζ.re).trans (Complex.abs_re_le_norm ζ))⟩
    have hdiff_g : DiffContOnCl ℂ g (ball z r) := DifferentiableOn.diffContOnCl fun ζ hζ ↦ by
      have hpos := (hslit_cl ζ (closure_ball z hr_pos.ne' ▸ hζ)).1
      have hsl : ζ ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
      exact ((analyticAt_digamma_slit hsl).differentiableAt.sub
        (Complex.differentiableAt_log hsl)).differentiableWithinAt
    have hsphere : ∀ ζ ∈ sphere z r, ‖g ζ‖ ≤ 5 / r := fun ζ hζ ↦ by
      obtain ⟨hpos, hnorm⟩ := hslit_cl ζ (sphere_subset_closedBall hζ)
      have hbd := Complex.norm_digamma_sub_log_le_of_abs_arg_le (s := ζ) (δ := Real.pi / 2)
        (by positivity) (by linarith [Real.pi_pos])
        (by rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
            exact Complex.abs_arg_le_pi_div_two_iff.mpr hpos.le)
      rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hbd
      exact hbd.trans ((div_le_div_of_nonneg_left (by norm_num) hr_pos hnorm).trans_eq (by ring))
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff_g hsphere
    have hsl_z : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have hdg : deriv g z = deriv Complex.digamma z - z⁻¹ :=
      ((analyticAt_digamma_slit hsl_z).differentiableAt.hasDerivAt.sub
        (Complex.hasDerivAt_log hsl_z)).deriv
    rw [hdg] at hcauchy
    have hz_norm : w.re ≤ ‖z‖ := hzre ▸ (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    have hinv_le : ‖z⁻¹‖ ≤ 1 / w.re := by
      rw [norm_inv, one_div]; exact inv_anti₀ (by linarith) hz_norm
    have h5r : 5 / r / r ≤ 5 / w.re := by
      have heq : 5 / r / r = 20 / w.re ^ 2 := by
        dsimp [r]; field_simp [show w.re ≠ 0 by linarith]; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    have hsum6 : 5 / w.re + 1 / w.re = 6 / w.re := by ring
    linarith [norm_sub_norm_le (deriv Complex.digamma z) z⁻¹, hsum6]
  set S : Set ℂ := {z : ℂ | z.re = w.re}
  have hS_conv : Convex ℝ S := fun a ha b hb u v _ _ huv ↦ by
    change (u • a + v • b).re = w.re
    simp only [add_re, smul_re, smul_eq_mul]
    rw [ha, hb]; linear_combination w.re * huv
  have hmvt := hS_conv.norm_image_sub_le_of_norm_deriv_le (f := Complex.digamma)
    (fun z hz ↦ (analyticAt_digamma_slit
      (Complex.mem_slitPlane_iff.mpr
        (Or.inl (by change z.re = w.re at hz; linarith)))).differentiableAt)
    (fun z hz ↦ hderiv_bd z hz) (show (w.re : ℂ) ∈ S by simp [S]) (show w ∈ S from rfl)
  have hw_sub : ‖w - (w.re : ℂ)‖ = w.im := by
    rw [show w - (w.re : ℂ) = (w.im : ℂ) * I by apply Complex.ext <;> simp,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg him.le]
  have him_le : |(Complex.digamma w).im| ≤ ‖Complex.digamma w - Complex.digamma (w.re : ℂ)‖ := by
    simpa [sub_im, him0] using
      Complex.abs_im_le_norm (Complex.digamma w - Complex.digamma (w.re : ℂ))
  exact him_le.trans (hmvt.trans_eq (by rw [hw_sub]; ring))

private lemma abs_im_logDeriv_zeta_le_of_eight_le_re {s : ℂ} (hre : 8 ≤ s.re) (him : 0 < s.im) :
    |(logDeriv riemannZeta s).im| ≤
      2 * (‖logDeriv riemannZeta 2‖ + 1) * s.im / s.re := by
  set M₂ : ℝ := ‖logDeriv riemannZeta 2‖ + 1
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
  have hconj_ld : ∀ z : ℂ, 2 ≤ z.re →
      logDeriv riemannZeta (conj z) = conj (logDeriv riemannZeta z) := fun z hz ↦ by
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hd : HasDerivAt riemannZeta (conj (deriv riemannZeta z)) (conj z) := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hmap : Tendsto (starRingEnd ℂ) (𝓝[≠] (conj z)) (𝓝[≠] z) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (Complex.continuous_conj.tendsto (conj z)).mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with ζ hζ h
              exact hζ ((starRingEnd ℂ).injective (by simpa using h)))
      refine (((Complex.continuous_conj.tendsto _).comp
        (hasDerivAt_iff_tendsto_slope.mp
          (differentiableAt_riemannZeta hz1).hasDerivAt)).comp hmap).congr fun ζ ↦ ?_
      simp [slope_def_field, riemannZeta_conj]
    rw [logDeriv_apply, logDeriv_apply, hd.deriv, riemannZeta_conj, map_div₀]
  have him0 : (logDeriv riemannZeta (s.re : ℂ)).im = 0 := by
    have h := hconj_ld (s.re : ℂ) (by simp; linarith)
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hderiv_bd : ∀ z : ℂ, z.re = s.re → ‖deriv (logDeriv riemannZeta) z‖ ≤ 2 * M₂ / s.re :=
    fun z hzre ↦ by
      set r : ℝ := s.re / 2
      have hr_pos : 0 < r := by dsimp [r]; linarith
      have hcl : ∀ ζ ∈ closedBall z r, 2 ≤ ζ.re := fun ζ hζ ↦ by
        rw [mem_closedBall, dist_eq_norm] at hζ
        have hd : |ζ.re - z.re| ≤ r := by
          simpa [sub_re] using (Complex.abs_re_le_norm (ζ - z)).trans hζ
        dsimp [r] at hd; linarith [(abs_le.mp hd).1]
      have hdiff : DiffContOnCl ℂ (logDeriv riemannZeta) (ball z r) :=
        DifferentiableOn.diffContOnCl fun ζ hζ ↦ by
          have h2 := hcl ζ (closure_ball z hr_pos.ne' ▸ hζ)
          have hζ1 : ζ ≠ 1 := fun h ↦ by simp [h] at h2
          have han : AnalyticAt ℂ riemannZeta ζ :=
            (DifferentiableOn.analyticOnNhd
              (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt)
              isOpen_ne) ζ hζ1
          exact (han.deriv.div han
            (riemannZeta_ne_zero_of_one_lt_re
              (by linarith))).differentiableAt.differentiableWithinAt
      have hsphere : ∀ ζ ∈ sphere z r, ‖logDeriv riemannZeta ζ‖ ≤ M₂ := fun ζ hζ ↦ by
        have h1 := Complex.norm_neg_logDeriv_riemannZeta_le_of_two_le_re
          (hcl ζ (sphere_subset_closedBall hζ))
        rw [norm_neg] at h1
        have h2 : (-logDeriv riemannZeta 2).re ≤ ‖logDeriv riemannZeta 2‖ :=
          (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (norm_neg _))
        dsimp [M₂]; linarith
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff hsphere
      exact hcauchy.trans_eq (by dsimp [r]; ring)
  set S : Set ℂ := {z : ℂ | z.re = s.re}
  have hS_conv : Convex ℝ S := fun a ha b hb u v _ _ huv ↦ by
    change (u • a + v • b).re = s.re
    simp only [add_re, smul_re, smul_eq_mul]; rw [ha, hb]; linear_combination s.re * huv
  have hmvt := hS_conv.norm_image_sub_le_of_norm_deriv_le (f := logDeriv riemannZeta)
    (fun z hz ↦ by
      have hz2 : 2 ≤ z.re := by change z.re = s.re at hz; linarith
      have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz2
      have han : AnalyticAt ℂ riemannZeta z :=
        (DifferentiableOn.analyticOnNhd
          (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne) z hz1
      exact (han.deriv.div han (riemannZeta_ne_zero_of_one_lt_re (by linarith))).differentiableAt)
    (fun z hz ↦ hderiv_bd z hz) (show (s.re : ℂ) ∈ S by simp [S]) (show s ∈ S from rfl)
  have hs_sub : ‖s - (s.re : ℂ)‖ = s.im := by
    rw [show s - (s.re : ℂ) = (s.im : ℂ) * I by apply Complex.ext <;> simp,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg him.le]
  have him_le : |(logDeriv riemannZeta s).im| ≤
      ‖logDeriv riemannZeta s - logDeriv riemannZeta (s.re : ℂ)‖ := by
    simpa [sub_im, him0] using
      Complex.abs_im_le_norm (logDeriv riemannZeta s - logDeriv riemannZeta (s.re : ℂ))
  exact him_le.trans (hmvt.trans_eq (by rw [hs_sub]; ring))

/-! ### Nonvanishing of `Z₁` for large `Re s` or `Im s` and compact isolation on `Re s ≥ 2` -/

private lemma exists_Z1_ne_zero_of_im_pos_le (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∃ σ₀ : ℝ, 8 ≤ σ₀ ∧ ∀ s : ℂ, σ₀ ≤ s.re → 0 < s.im → s.im ≤ T₀ → Z1 s ≠ 0 := by
  set M₂ : ℝ := ‖logDeriv riemannZeta 2‖ + 1
  set c₀ : ℝ := Real.pi ^ 2 / (16 * (1 + Real.pi * T₀))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  set σ₀ : ℝ := max 8 ((2 * M₂ + 4) / c₀)
  refine ⟨σ₀, le_max_left _ _, fun s hre him0 himT ↦ ?_⟩
  have hre8 : 8 ≤ s.re := (le_max_left _ _).trans hre
  have hGs := Gammaℝ_ne_zero_of_im_ne him0.ne'
  have hG1s := Gammaℝ_ne_zero_of_im_ne (s := 1 - s) (by simp; linarith)
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  set w : ℂ := (1 + s) / 2
  have hrefl : Complex.digamma ((1 - s) / 2) =
      Complex.digamma w + (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) := by
    rw [show (1 - s) / 2 = 1 - w by dsimp [w]; ring]
    exact Complex.digamma_one_sub fun n hn ↦ by
      have := congrArg Complex.im hn; simp [w] at this; linarith
  have hf_im : (fAux s).im =
      (1 / 4 : ℝ) * (Complex.digamma w).im + (1 / 4 : ℝ) * (Complex.digamma (s / 2)).im +
        (Real.pi / 4) * (Complex.cot ((Real.pi : ℂ) * w)).im := by
    have hf_rew : -(1 / 2 : ℂ) * ((Real.log Real.pi : ℂ) - (1 / 2 : ℂ) * (Complex.digamma w +
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)) -
          (1 / 2 : ℂ) * Complex.digamma (s / 2)) =
      ((1 / 4 : ℝ) : ℂ) * Complex.digamma w + ((1 / 4 : ℝ) : ℂ) * Complex.digamma (s / 2) +
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.cot ((Real.pi : ℂ) * w) -
        (((1 / 2 : ℝ) * Real.log Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [fAux_def, logDeriv_chi_eq_digamma hGs hG1s, hrefl, hf_rew]
    simp only [sub_im, add_im, Complex.im_ofReal_mul, ofReal_im, sub_zero]
  have hd1 : |(Complex.digamma w).im| ≤ 6 * s.im / s.re := by
    have h := abs_im_digamma_le_of_four_le_re (w := w) (by simp [w]; linarith)
      (by simp [w]; linarith)
    have hw_im : w.im = s.im / 2 := by simp [w]
    have hw_re : s.re / 2 ≤ w.re := by simp [w]; linarith
    rw [hw_im] at h
    exact h.trans ((div_le_div_of_nonneg_left (by positivity) (by linarith) hw_re).trans_eq
      (by ring))
  have hd2 : |(Complex.digamma (s / 2)).im| ≤ 6 * s.im / s.re := by
    have h := abs_im_digamma_le_of_four_le_re (w := s / 2) (by simp; linarith) (by simp; linarith)
    simpa [show (6 : ℝ) * (s.im / 2) / (s.re / 2) = 6 * s.im / s.re by ring] using h
  have hζ_im := abs_im_logDeriv_zeta_le_of_eight_le_re hre8 him0
  have hcot_im : (Real.pi / 4) * (Complex.cot ((Real.pi : ℂ) * w)).im ≤ -c₀ * s.im := by
    set z : ℂ := (Real.pi : ℂ) * w
    have hz_im : z.im = Real.pi * s.im / 2 := by simp [z, w]; ring
    have h1 := cot_im_le_neg_div (z := z) (by rw [hz_im]; positivity)
    have h2 : c₀ * s.im ≤ (Real.pi / 4) * (z.im / (2 * (1 + 2 * z.im))) := by
      rw [hz_im, show 2 * (Real.pi * s.im / 2) = Real.pi * s.im by ring]
      dsimp [c₀]
      have hden : 1 + Real.pi * s.im ≤ 1 + Real.pi * T₀ := by nlinarith [Real.pi_pos]
      have hden_pos : 0 < 1 + Real.pi * s.im := by positivity
      calc Real.pi ^ 2 / (16 * (1 + Real.pi * T₀)) * s.im
          = Real.pi ^ 2 * s.im / (16 * (1 + Real.pi * T₀)) := by ring
        _ ≤ Real.pi ^ 2 * s.im / (16 * (1 + Real.pi * s.im)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = (Real.pi / 4) * ((Real.pi * s.im / 2) / (2 * (1 + Real.pi * s.im))) := by
            field_simp [hden_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi / 4 by positivity)]
  have hsmall : (2 * M₂ + 3) * s.im / s.re < c₀ * s.im := by
    have hσ : (2 * M₂ + 4) / c₀ ≤ s.re := (le_max_right _ _).trans hre
    have hlt : 2 * M₂ + 3 < c₀ * s.re := by
      have := (div_le_iff₀ hc₀_pos).mp hσ; linarith
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have him_neg : (logDeriv riemannZeta s + fAux s).im < 0 := by
    rw [add_im, hf_im]
    have hcomb : (logDeriv riemannZeta s).im + (1 / 4 : ℝ) * (Complex.digamma w).im +
        (1 / 4 : ℝ) * (Complex.digamma (s / 2)).im ≤ (2 * M₂ + 3) * s.im / s.re := by
      have h1 := (abs_le.mp hζ_im).2
      have h2 := (abs_le.mp hd1).2
      have h3 := (abs_le.mp hd2).2
      have halg : 2 * M₂ * s.im / s.re + (1 / 4 : ℝ) * (6 * s.im / s.re) +
          (1 / 4 : ℝ) * (6 * s.im / s.re) = (2 * M₂ + 3) * s.im / s.re := by ring
      linarith
    linarith
  intro hZ1
  have hsum0 : logDeriv riemannZeta s + fAux s = 0 := by
    rw [Z1_eq_add_fAux] at hZ1
    simpa [logDeriv_apply, add_div, mul_div_cancel_right₀ _ hζ] using
      congrArg (· / riemannZeta s) hZ1
  rw [hsum0, zero_im] at him_neg
  exact lt_irrefl 0 him_neg

private lemma eventually_Z1_ne_zero_nhdsWithin_odd (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ w : ℂ in 𝓝[≠] ((2 * m + 1 : ℕ) : ℂ), Z1 w ≠ 0 := by
  set z₀ : ℂ := ((2 * m + 1 : ℕ) : ℂ)
  have hz₀_re : 2 ≤ z₀.re := by dsimp [z₀]; exact_mod_cast (by omega : 2 ≤ 2 * m + 1)
  have hζ_ne : riemannZeta z₀ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  set θ : ℂ → ℂ := fun w ↦ (Real.pi : ℂ) * ((1 + w) / 2)
  have hθ_z₀ : θ z₀ = ((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) := by
    dsimp [θ, z₀]; push_cast; ring
  have hsin_z₀ : Complex.sin (θ z₀) = 0 := by
    rw [hθ_z₀]; exact sin_nat_mul_pi_complex (m + 1)
  have hcos_z₀ : Complex.cos (θ z₀) = (-1 : ℂ) ^ (m + 1) := by
    rw [hθ_z₀]; exact cos_nat_mul_pi_complex (m + 1)
  have hθ_deriv : HasDerivAt θ ((Real.pi : ℂ) / 2) z₀ :=
    ((((hasDerivAt_id z₀).const_add (1 : ℂ)).div_const 2).const_mul
      (Real.pi : ℂ)).congr_deriv (by ring)
  have hsin_deriv : HasDerivAt (fun w ↦ Complex.sin (θ w))
      ((-1 : ℂ) ^ (m + 1) * ((Real.pi : ℂ) / 2)) z₀ :=
    ((Complex.hasDerivAt_sin (θ z₀)).comp z₀ hθ_deriv).congr_deriv (by rw [hcos_z₀])
  have hsl_lim : Tendsto (fun w : ℂ ↦ Complex.sin (θ w) / (w - z₀)) (𝓝[≠] z₀)
      (𝓝 ((-1 : ℂ) ^ (m + 1) * ((Real.pi : ℂ) / 2))) :=
    (hasDerivAt_iff_tendsto_slope.mp hsin_deriv).congr fun w ↦ by
      rw [slope_def_field, hsin_z₀, sub_zero]
  have hden_ne : (-1 : ℂ) ^ (m + 1) * ((Real.pi : ℂ) / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
  have hcot_lim : Tendsto (fun w : ℂ ↦ (w - z₀) * (((Real.pi : ℂ) / 4) * Complex.cot (θ w)))
      (𝓝[≠] z₀) (𝓝 (1 / 2 : ℂ)) := by
    have hcos_cont : Tendsto (fun w : ℂ ↦ ((Real.pi : ℂ) / 4) * Complex.cos (θ w)) (𝓝[≠] z₀)
        (𝓝 (((Real.pi : ℂ) / 4) * (-1 : ℂ) ^ (m + 1))) := by
      rw [← hcos_z₀]
      have hc : ContinuousAt (fun w : ℂ ↦ ((Real.pi : ℂ) / 4) * Complex.cos (θ w)) z₀ := by
        fun_prop
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hdiv := hcos_cont.div hsl_lim hden_ne
    have hval : (((Real.pi : ℂ) / 4) * (-1 : ℂ) ^ (m + 1)) /
        ((-1 : ℂ) ^ (m + 1) * ((Real.pi : ℂ) / 2)) = (1 / 2 : ℂ) := by
      have hp : (-1 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hp, hpi]; ring
    rw [hval] at hdiv
    refine hdiv.congr fun w ↦ ?_
    dsimp only [Pi.div_apply]
    rw [Complex.cot, div_div_eq_mul_div]
    ring
  have hsl1 : (1 + z₀) / 2 ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hsl2 : z₀ / 2 ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hsub0 : Tendsto (fun w : ℂ ↦ w - z₀) (𝓝[≠] z₀) (𝓝 0) := by
    rw [show (0 : ℂ) = z₀ - z₀ by simp]
    exact ((continuous_id.sub continuous_const).tendsto z₀).mono_left nhdsWithin_le_nhds
  have hreg_cont : ContinuousAt (fun w : ℂ ↦
      deriv riemannZeta w + ((1 / 4 : ℂ) * Complex.digamma ((1 + w) / 2) +
        (1 / 4 : ℂ) * Complex.digamma (w / 2) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ)) *
        riemannZeta w) z₀ := by
    have hz1 : z₀ ≠ 1 := fun h ↦ by simp [h] at hz₀_re
    have han_ζ : AnalyticAt ℂ riemannZeta z₀ :=
      (DifferentiableOn.analyticOnNhd
        (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne) z₀ hz1
    have hc1 : ContinuousAt (fun w : ℂ ↦ Complex.digamma ((1 + w) / 2)) z₀ :=
      ContinuousAt.comp (g := Complex.digamma) (f := fun w : ℂ ↦ (1 + w) / 2)
        (analyticAt_digamma_slit hsl1).continuousAt (by fun_prop)
    have hc2 : ContinuousAt (fun w : ℂ ↦ Complex.digamma (w / 2)) z₀ :=
      ContinuousAt.comp (g := Complex.digamma) (f := fun w : ℂ ↦ w / 2)
        (analyticAt_digamma_slit hsl2).continuousAt (by fun_prop)
    exact han_ζ.deriv.continuousAt.add
      ((((continuousAt_const.mul hc1).add (continuousAt_const.mul hc2)).sub
        continuousAt_const).mul han_ζ.continuousAt)
  have hζ_lim : Tendsto riemannZeta (𝓝[≠] z₀) (𝓝 (riemannZeta z₀)) :=
    ((differentiableAt_riemannZeta (fun h ↦ by simp [h] at hz₀_re)).continuousAt.tendsto)
      |>.mono_left nhdsWithin_le_nhds
  have hprod_lim : Tendsto (fun w : ℂ ↦ (w - z₀) * Z1 w) (𝓝[≠] z₀)
      (𝓝 ((1 / 2 : ℂ) * riemannZeta z₀)) := by
    have hsum := ((hsub0.mul (hreg_cont.tendsto.mono_left nhdsWithin_le_nhds)).add
      (hcot_lim.mul hζ_lim))
    simp only [zero_mul, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with w hw_ball hw_ne
    have hw_dist : ‖w - z₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw_ball
    have hw_re : 1 < w.re := by
      have hd : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (w - z₀)
      linarith [(abs_le.mp hd).1]
    have hGw : Gammaℝ w ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hG1w : Gammaℝ (1 - w) ≠ 0 := by
      rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
      rintro ⟨n, hn⟩
      have hwn : w = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; linear_combination -hn
      rw [hwn] at hw_dist hw_ne
      have hdiff : |(2 * (n : ℝ) + 1) - (2 * (m : ℝ) + 1)| < 1 := by
        have hcast : ((2 * n + 1 : ℕ) : ℂ) - z₀ =
            (((2 * (n : ℝ) + 1) - (2 * (m : ℝ) + 1) : ℝ) : ℂ) := by
          dsimp [z₀]; push_cast; ring
        rwa [hcast, Complex.norm_real, Real.norm_eq_abs] at hw_dist
      have hnm : n = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          linarith [(abs_lt.mp hdiff).1]
        · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          linarith [(abs_lt.mp hdiff).2]
      exact hw_ne (by subst hnm; rfl)
    have hrefl : Complex.digamma ((1 - w) / 2) =
        Complex.digamma ((1 + w) / 2) + (Real.pi : ℂ) * Complex.cot (θ w) := by
      rw [show (1 - w) / 2 = 1 - (1 + w) / 2 by ring]
      exact Complex.digamma_one_sub fun n hn ↦ by
        rcases le_or_gt n 0 with hn0 | hn0
        · have hre := congrArg Complex.re hn
          simp only [div_ofNat_re, add_re, one_re, intCast_re] at hre
          have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
          linarith
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨n.toNat - 1, by omega⟩
          exact hG1w (Complex.Gammaℝ_eq_zero_iff.mpr
            ⟨k, by push_cast at hn ⊢; linear_combination -2 * hn⟩)
    rw [Z1_eq_add_fAux, fAux_def, logDeriv_chi_eq_digamma hGw hG1w, hrefl]
    ring
  filter_upwards [hprod_lim.eventually_ne (mul_ne_zero (by norm_num) hζ_ne)] with w hw hZ0
  exact hw (by simp [hZ0])

private lemma finite_zeros_Z1_two_le_re_upperHalf :
    {s : ℂ | 2 ≤ s.re ∧ 0 < s.im ∧ Z1 s = 0}.Finite := by
  obtain ⟨T_lb, hT_lb, hcenter⟩ := exists_one_fourth_le_norm_Z1_two_add
  set M₂ : ℝ := max 0 (-logDeriv riemannZeta 2).re
  set T₂ : ℝ := max 100 (2 * Real.exp (2 * (M₂ + 10)))
  have hT₂_pos : 0 < T₂ := by dsimp [T₂]; positivity
  have hhi_nz : ∀ s : ℂ, 2 ≤ s.re → T₂ ≤ s.im → Z1 s ≠ 0 := fun s hre him ↦ by
    have ht100 : 100 ≤ s.im := (le_max_left _ _).trans him
    have ht0 : 0 < s.im := by linarith
    have hGs := Gammaℝ_ne_zero_of_im_ne ht0.ne'
    have hG1s := Gammaℝ_ne_zero_of_im_ne (s := 1 - s) (by simp; linarith)
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    set w : ℂ := (1 + s) / 2
    have hrefl : Complex.digamma ((1 - s) / 2) =
        Complex.digamma w + (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) := by
      rw [show (1 - s) / 2 = 1 - w by dsimp [w]; ring]
      exact Complex.digamma_one_sub fun n hn ↦ by
        have := congrArg Complex.im hn; simp [w] at this; linarith
    have hdig_ge : ∀ z : ℂ, 0 < z.re → s.im / 2 ≤ z.im →
        Real.log (s.im / 2) - 10 / s.im ≤ (Complex.digamma z).re := fun z hzr hzi ↦ by
      have hbd := Complex.norm_digamma_sub_log_le_of_abs_arg_le (s := z) (δ := Real.pi / 2)
        (by positivity) (by linarith [Real.pi_pos]) (by
          rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
          exact Complex.abs_arg_le_pi_div_two_iff.mpr hzr.le)
      rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hbd
      have hnorm : s.im / 2 ≤ ‖z‖ := by
        have h1 := Complex.abs_im_le_norm z; rw [abs_of_pos (by linarith)] at h1; linarith
      have hre_diff : |(Complex.digamma z).re - (Complex.log z).re| ≤ 10 / s.im := by
        simpa [sub_re] using (Complex.abs_re_le_norm (Complex.digamma z - Complex.log z)).trans <|
          hbd.trans ((div_le_div_of_nonneg_left (by norm_num) (by linarith) hnorm).trans_eq
            (by ring : (1 + 4) / (s.im / 2) = 10 / s.im))
      linarith [(abs_le.mp hre_diff).1,
        (by rw [Complex.log_re]; exact Real.log_le_log (by linarith) hnorm :
          Real.log (s.im / 2) ≤ (Complex.log z).re)]
    have hd1 := hdig_ge (s / 2) (by simp; linarith) (by simp)
    have hd2 := hdig_ge w (by simp [w]; linarith) (by simp [w])
    have hcot_re : -3 ≤ (Complex.cot ((Real.pi : ℂ) * w)).re := by
      set zc : ℂ := (Real.pi : ℂ) * w
      have hzc_im : 1 ≤ zc.im := by
        simp only [zc, w, mul_im, ofReal_re, ofReal_im, div_ofNat_im, add_im, one_im, zero_add,
          zero_mul, add_zero]; nlinarith [Real.pi_gt_three]
      have hn1 : ‖Complex.exp (zc * I)‖ = Real.exp (-zc.im) := by rw [Complex.norm_exp]; simp
      have hn2 : ‖Complex.exp (-zc * I)‖ = Real.exp zc.im := by rw [Complex.norm_exp]; simp
      have he2 : (3 : ℝ) ≤ Real.exp (2 * zc.im) := (by norm_num : (3 : ℝ) ≤ (2.71 : ℝ) ^ 2).trans <|
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] :
          (2.71 : ℝ) ≤ Real.exp 1) 2).trans <| (by rw [← Real.exp_nat_mul]; norm_num :
            (Real.exp 1) ^ 2 = Real.exp 2).trans_le (Real.exp_le_exp.mpr (by linarith))
      have hratio : Real.exp (-zc.im) ≤ (1 / 3) * Real.exp zc.im := by
        linarith [mul_le_mul_of_nonneg_right he2 (Real.exp_pos (-zc.im)).le,
          show Real.exp (2 * zc.im) * Real.exp (-zc.im) = Real.exp zc.im by
            rw [← Real.exp_add]; ring_nf]
      have hnum : ‖Complex.exp (zc * I) + Complex.exp (-zc * I)‖ ≤ 2 * Real.exp zc.im := by
        linarith [norm_add_le (Complex.exp (zc * I)) (Complex.exp (-zc * I)), hn1, hn2,
          Real.exp_pos zc.im]
      have hden : (2 / 3) * Real.exp zc.im ≤ ‖Complex.exp (-zc * I) - Complex.exp (zc * I)‖ := by
        linarith [norm_sub_norm_le (Complex.exp (-zc * I)) (Complex.exp (zc * I)), hn1, hn2]
      have hcot_norm : ‖Complex.cot zc‖ ≤ 3 := by
        rw [Complex.cot, Complex.cos, Complex.sin, norm_div, norm_div, norm_div, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_ofNat,
          show ‖Complex.exp (zc * I) + Complex.exp (-zc * I)‖ / 2 /
              (‖Complex.exp (-zc * I) - Complex.exp (zc * I)‖ / 2) =
            ‖Complex.exp (zc * I) + Complex.exp (-zc * I)‖ /
              ‖Complex.exp (-zc * I) - Complex.exp (zc * I)‖ by field_simp]
        exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
          (by field_simp [(Real.exp_pos zc.im).ne'])
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hcot_norm)).1]
    have hf_eq : (fAux s).re =
        (1 / 4 : ℝ) * (Complex.digamma w).re + (1 / 4 : ℝ) * (Complex.digamma (s / 2)).re +
          (Real.pi / 4) * (Complex.cot ((Real.pi : ℂ) * w)).re - (1 / 2) * Real.log Real.pi := by
      have hf_rew : -(1 / 2 : ℂ) * ((Real.log Real.pi : ℂ) - (1 / 2 : ℂ) * (Complex.digamma w +
          (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)) -
            (1 / 2 : ℂ) * Complex.digamma (s / 2)) =
        ((1 / 4 : ℝ) : ℂ) * Complex.digamma w + ((1 / 4 : ℝ) : ℂ) * Complex.digamma (s / 2) +
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.cot ((Real.pi : ℂ) * w) -
          (((1 / 2 : ℝ) * Real.log Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [fAux_def, logDeriv_chi_eq_digamma hGs hG1s, hrefl, hf_rew]
      simp only [sub_re, add_re, Complex.re_ofReal_mul, ofReal_re]
    have hlog_pi : Real.log Real.pi ≤ 2 :=
      (Real.log_le_log Real.pi_pos <| Real.pi_lt_four.le.trans <|
        (by norm_num : (4 : ℝ) ≤ (2.71 : ℝ) ^ 2).trans <| (pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) ≤ Real.exp 1) 2).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num)).trans_eq (Real.log_exp 2)
    have hlog_im : 2 * (M₂ + 10) ≤ Real.log (s.im / 2) := (Real.log_exp _).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) (by linarith [(le_max_right (100 : ℝ) _).trans him]))
    have hf_ge : M₂ + 1 ≤ (fAux s).re := by
      have h10 : 10 / s.im ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
      linarith [mul_le_mul_of_nonneg_left hcot_re (show 0 ≤ Real.pi / 4 by positivity),
        Real.pi_lt_four]
    have hζ_bd : |(logDeriv riemannZeta s).re| ≤ M₂ := by
      have h1 := Complex.norm_neg_logDeriv_riemannZeta_le_of_two_le_re hre; rw [norm_neg] at h1
      exact ((Complex.abs_re_le_norm _).trans h1).trans (le_max_right 0 _)
    have hsum_pos : 0 < (logDeriv riemannZeta s + fAux s).re := by
      rw [add_re]; linarith [(abs_le.mp hζ_bd).1]
    intro hZ1
    have hsum0 : logDeriv riemannZeta s + fAux s = 0 := by
      rw [Z1_eq_add_fAux] at hZ1
      simpa [logDeriv_apply, add_div, mul_div_cancel_right₀ _ hζ] using
        congrArg (· / riemannZeta s) hZ1
    rw [hsum0, zero_re] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  obtain ⟨σ₀, hσ₀8, hfar_nz⟩ := exists_Z1_ne_zero_of_im_pos_le T₂ hT₂_pos
  set K : Set ℂ := Icc (2 : ℝ) σ₀ ×ℂ Icc (0 : ℝ) T₂
  have hsub : {s : ℂ | 2 ≤ s.re ∧ 0 < s.im ∧ Z1 s = 0} ⊆ K ∩ {s : ℂ | Z1 s = 0} :=
    fun s ⟨h2, him, hZ1⟩ ↦ ⟨⟨⟨h2, by
      by_contra hgt; push Not at hgt
      rcases le_or_gt s.im T₂ with hle | hhi
      · exact hfar_nz s hgt.le him hle hZ1
      · exact hhi_nz s h2 hhi.le hZ1⟩,
      ⟨him.le, by by_contra hgt; push Not at hgt; exact hhi_nz s h2 hgt.le hZ1⟩⟩, hZ1⟩
  have hopenΩ : IsOpen {w : ℂ | w ≠ 1 ∧ Gammaℝ w ≠ 0 ∧ Gammaℝ (1 - w) ≠ 0} := by
    have h2' : IsOpen {w : ℂ | Gammaℝ w ≠ 0} :=
      (by ext w; simp : {w : ℂ | Gammaℝ w ≠ 0} = (fun w ↦ (Gammaℝ w)⁻¹) ⁻¹' {0}ᶜ) ▸
        isOpen_ne.preimage Complex.differentiable_Gammaℝ_inv.continuous
    have h3 : IsOpen {w : ℂ | Gammaℝ (1 - w) ≠ 0} :=
      (by ext w; simp : {w : ℂ | Gammaℝ (1 - w) ≠ 0} = (fun w ↦ (Gammaℝ (1 - w))⁻¹) ⁻¹' {0}ᶜ) ▸
        isOpen_ne.preimage
          (Complex.differentiable_Gammaℝ_inv.continuous.comp (continuous_const.sub continuous_id))
    exact isOpen_ne.inter (h2'.inter h3)
  have hisol : ∀ z ∈ K, ∀ᶠ w in 𝓝[≠] z, Z1 w ≠ 0 := fun z hz ↦ by
    by_cases hG1 : Gammaℝ (1 - z) = 0
    · obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp hG1
      have hzm : z = ((2 * m + 1 : ℕ) : ℂ) := by push_cast; linear_combination -hm
      have hm1 : 1 ≤ m := by
        have hre := congrArg Complex.re hzm
        simp only [natCast_re] at hre
        have h2m : (2 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by linarith [hz.1.1]
        have h2m_nat : 2 ≤ 2 * m + 1 := by exact_mod_cast h2m
        omega
      simpa [hzm] using eventually_Z1_ne_zero_nhdsWithin_odd m hm1
    · have hz1 : z ≠ 1 := fun h ↦ by have := hz.1.1; simp [h] at this
      have hGz : Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith [hz.1.1])
      rcases (analyticAt_Z1 hz1 hGz hG1).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
      · exfalso
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopenΩ z ⟨hz1, hGz, hG1⟩
        set U : Set ℂ := {w : ℂ | 0 < w.im} ∪ ball z r
        have hU_an : AnalyticOnNhd ℂ Z1 U := fun w hw ↦ by
          rcases hw with him_w | hball_w
          · exact analyticOnNhd_Z1_upperHalf w him_w
          · obtain ⟨h1, h2', h3⟩ := hr_sub hball_w; exact analyticAt_Z1 h1 h2' h3
        have hU_conn : IsPreconnected U := IsPreconnected.union' ⟨z + ((r / 2 : ℝ) : ℂ) * I,
            by change 0 < (z + ((r / 2 : ℝ) : ℂ) * I).im; simp; linarith [hz.2.1],
            by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]; linarith⟩
          (convex_halfSpace_im_gt 0).isPreconnected (convex_ball z r).isPreconnected
        set w₀ : ℂ := (2 : ℂ) + (T_lb : ℂ) * I
        have hw₀_nz : Z1 w₀ ≠ 0 := fun h0 ↦ by
          have := hcenter T_lb le_rfl; rw [h0, norm_zero] at this; norm_num at this
        exact hw₀_nz (hU_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn
          (Or.inr (mem_ball_self hr_pos)) hzero
          (Or.inl (by change 0 < w₀.im; simp [w₀]; linarith)))
      · exact hne
  classical
  let U : ℂ → Set ℂ := fun z ↦ if z ∈ K then {w | w ≠ z → Z1 w ≠ 0} else Set.univ
  have hU_nhds : ∀ z ∈ K, U z ∈ 𝓝 z := fun z hz ↦ by
    dsimp only [U]; simp only [hz, ↓reduceIte]; exact eventually_nhdsWithin_iff.mp (hisol z hz)
  obtain ⟨t, htK, hcover⟩ := (isCompact_Icc.reProdIm isCompact_Icc).elim_nhds_subcover U hU_nhds
  have hK_fin : (K ∩ {s : ℂ | Z1 s = 0}).Finite := t.finite_toSet.subset fun w ⟨hwK, hwZ⟩ ↦ by
    obtain ⟨z, hzt, hwUz⟩ := mem_iUnion₂.mp (hcover hwK); by_contra hwt
    have hUz : U z = {v | v ≠ z → Z1 v ≠ 0} := by
      dsimp only [U]; exact ite_eq_left_iff.mpr fun h ↦ (h (htK z hzt)).elim
    have hwUz' : w ∈ U z := hwUz; rw [hUz] at hwUz'; exact hwUz' (fun h ↦ hwt (h ▸ hzt)) hwZ
  exact hK_fin.subset hsub

/-! ### Global upper-half-plane off-line zero finiteness (`\label{lem:CGLemma}`(3)) -/

/-- Conditional version under `(hRH : RiemannHypothesis)` of
`finite_Z1_zeros_re_ne_half_upperHalf`: the set `{s : ℂ | s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}`
of all off-line zeros of `Z₁` in the entire open upper half-plane is finite. -/
theorem finite_Z1_zeros_re_ne_half_upperHalf_of_rh (hRH : RiemannHypothesis) :
    {s : ℂ | s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}.Finite := by
  have hright : {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im ∧ Z1 s = 0}.Finite := by
    refine ((finite_Z1_zeros_re_ne_half_strip_of_rh hRH).union
        finite_zeros_Z1_two_le_re_upperHalf).subset fun s ⟨hgt, him, hZ1⟩ ↦ ?_
    rcases le_or_gt s.re 2 with hle | h2
    · exact Or.inl ⟨by linarith, hle, hgt.ne', him, hZ1⟩
    · exact Or.inr ⟨h2.le, him, hZ1⟩
  have hleft : {s : ℂ | s.re < 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}.Finite := by
    refine (hright.image (fun w : ℂ ↦ 1 - conj w)).subset fun s ⟨hlt, him, hZ1⟩ ↦ ?_
    refine ⟨1 - conj s, ⟨by simp; linarith, by simpa using him, ?_⟩, by simp⟩
    have hGs := Gammaℝ_ne_zero_of_im_ne him.ne'
    have hG1s := Gammaℝ_ne_zero_of_im_ne (s := 1 - s) (by simp; linarith)
    have hfe := Z1_functional_eq (fun h ↦ by simp [h] at him) (fun h ↦ by simp [h] at him) hGs hG1s
    rw [hZ1] at hfe
    have hZ1_1s : Z1 (1 - s) = 0 :=
      (mul_eq_zero.mp hfe.symm).resolve_left (neg_ne_zero.mpr (chi_ne_zero hGs hG1s))
    rw [show 1 - conj s = conj (1 - s) by simp, Z1_conj, hZ1_1s, map_zero]
  exact (hleft.union hright).subset fun s ⟨hne, him, hZ1⟩ ↦
    (lt_or_gt_of_ne hne).imp (⟨·, him, hZ1⟩) (⟨·, him, hZ1⟩)

/-- Unconditional headline version of `finite_Z1_zeros_re_ne_half_upperHalf_of_rh` using the
registered `RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: the set
`{s : ℂ | s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}` of all off-line zeros of `Z₁` in the entire open
upper half-plane is finite. -/
theorem finite_Z1_zeros_re_ne_half_upperHalf :
    {s : ℂ | s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}.Finite :=
  finite_Z1_zeros_re_ne_half_upperHalf_of_rh RiemannZeta.riemannHypothesis

/-- Conditional version under `(hRH : RiemannHypothesis)` of
`Z1_zeros_re_ne_half_upperHalf_card_le_log`: for all sufficiently large `T`, the number of
off-line zeros of `Z₁` in the entire open upper half-plane up to height `T`
(`0 < Im s ≤ T`, `Re s ≠ 1 / 2`) is bounded by `log T`. -/
theorem Z1_zeros_re_ne_half_upperHalf_card_le_log_of_rh (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ({s : ℂ | s.re ≠ 1 / 2 ∧ 0 < s.im ∧ s.im ≤ T ∧ Z1 s = 0}.ncard : ℝ) ≤ Real.log T := by
  have hfin := finite_Z1_zeros_re_ne_half_upperHalf_of_rh hRH
  set M : ℕ := {s : ℂ | s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}.ncard
  refine ⟨Real.exp (M : ℝ), Real.one_le_exp (Nat.cast_nonneg M), fun T hT ↦ ?_⟩
  have hle : ({s : ℂ | s.re ≠ 1 / 2 ∧ 0 < s.im ∧ s.im ≤ T ∧ Z1 s = 0}.ncard : ℝ) ≤ (M : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩) hfin)
  exact hle.trans ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT))

/-- Unconditional headline version of `Z1_zeros_re_ne_half_upperHalf_card_le_log_of_rh` using the
registered `RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: for all sufficiently
large `T`, the number of off-line zeros of `Z₁` in the entire open upper half-plane up to height `T`
(`0 < Im s ≤ T`, `Re s ≠ 1 / 2`) is bounded by `log T`. -/
theorem Z1_zeros_re_ne_half_upperHalf_card_le_log :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ({s : ℂ | s.re ≠ 1 / 2 ∧ 0 < s.im ∧ s.im ≤ T ∧ Z1 s = 0}.ncard : ℝ) ≤ Real.log T :=
  Z1_zeros_re_ne_half_upperHalf_card_le_log_of_rh RiemannZeta.riemannHypothesis

end Papers.arxiv_2411_05573
