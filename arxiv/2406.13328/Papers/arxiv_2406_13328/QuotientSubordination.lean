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

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Rogosinski
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2406_13328.QuotientSubordinationBoundary
import Papers.arxiv_2406_13328.QuotientSubordinationMidpoint
import Papers.arxiv_2406_13328.SubordinationBounds
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Quotient Subordination for $\mathcal{G}(\alpha)$ (Lemma 2.2(c))

Formalization of Lemma 2.2(c) in its repaired range $0 < \alpha \le 2$,
together with an explicit disproof at $\alpha = 100$ of the unrestricted statement, from
*"Radii for sections of functions convex in one direction"* (`arXiv:2406.13328`):

- For $0 < \alpha \le 1$: Study's convexity of $(1 - z)^\alpha$ and the Hallenbeck--Ruscheweyh
  differential subordination method via Jack's boundary lemma.
- For $1 < \alpha \le 2$: Noshiro--Warschawski univalence of $q_\alpha(z) = f_{2,\alpha}(z)/z$,
  midpoint image containment (`QuotientSubordinationMidpoint`), and the Miller--Mocanu
  boundary-ray integral inequality (`QuotientSubordinationBoundary`).
- At $\alpha = 100$: counterexample $f'(z) = (1 - z)^{95} (1 + z)^5 \in \mathcal{G}(100)$
  violating Rogosinski's partial-sum bound (`not_isSubordinate_dslope_extremalTwo_hundred`,
  `not_isSubordinate_dslope_extremalTwo_unrestricted`).

## Main declarations

- `Papers.arxiv_2406_13328.isSubordinate_dslope_extremalTwo` (Lemma 2.2(c), `\eqref{lemma2.2c}`)
- `Papers.arxiv_2406_13328.dslope_extremalTwo_of_ne_zero`
- `Papers.arxiv_2406_13328.not_isSubordinate_dslope_extremalTwo_hundred`
- `Papers.arxiv_2406_13328.not_isSubordinate_dslope_extremalTwo_unrestricted`

## Source correspondence

In `maing.tex`:
- Section 2 (`\label{lemma2.2c}`, `maing.tex:112`): `isSubordinate_dslope_extremalTwo`,
  `dslope_extremalTwo_of_ne_zero`, `not_isSubordinate_dslope_extremalTwo_hundred`,
  `not_isSubordinate_dslope_extremalTwo_unrestricted`.

## Formalization Notes

In `maing.tex` (`arXiv:2406.13328v1`), Lemma 2.2(c) states $f(z)/z \prec q_\alpha(z)$ without an
upper bound on $\alpha > 0$.
The subordination holds for $0 < \alpha \le 2$ (`isSubordinate_dslope_extremalTwo`; Section 3 uses
$\alpha = 1$ in Theorem 3.4), while for $\alpha = 100$ the function with
$f'(z) = (1 - z)^{95}(1 + z)^5 \in \mathcal{G}(100)$ refutes it via Rogosinski's inequality
(`not_isSubordinate_dslope_extremalTwo_hundred`). Contrast Lemma 2.2(d) in
`LogDerivSubordination.lean`, which already fails at $\alpha = 2$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2406_13328

/-! ### 1. Integral representation and univalence of $q_\alpha(z) = f_{2,\alpha}(z)/z$ -/

section QuotientPrelims

private lemma one_sub_re_pos_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 - w).re := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma re_one_sub_cpow_alpha_sub_one_pos {α : ℝ} (hα2 : α ≤ 2)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (hα0 : 0 < α) :
    0 < ((1 - w) ^ ((α : ℂ) - 1)).re := by
  set ζ : ℂ := 1 - w
  have hζ_re : 0 < ζ.re := one_sub_re_pos_of_mem_ball hw
  have hζ_ne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_re
  have harg_bd : |ζ.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hζ_re)
  have hexp_eq : ((α : ℂ) - 1) = (((α - 1 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hexp_eq, Complex.cpow_def_of_ne_zero hζ_ne, Complex.log]
  have hprod : (↑(Real.log ‖ζ‖) + ↑ζ.arg * Complex.I) * ↑(α - 1) =
      (((α - 1) * Real.log ‖ζ‖ : ℝ) : ℂ) + (((α - 1) * ζ.arg : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hprod, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  have hcos_pos : 0 < Real.cos ((α - 1) * ζ.arg) := by
    refine Real.cos_pos_of_mem_Ioo (abs_lt.mp ?_)
    rw [abs_mul]
    have h1α : |α - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |α - 1| * |ζ.arg| ≤ 1 * |ζ.arg| := mul_le_mul_of_nonneg_right h1α (abs_nonneg _)
      _ = |ζ.arg| := one_mul _
      _ < Real.pi / 2 := harg_bd
  exact mul_pos (Real.exp_pos _) hcos_pos

private lemma re_div_one_sub_gt_neg_half_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -(1 / 2 : ℝ) < (z / (1 - z)).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := by rw [sub_ne_zero]; rintro rfl; simp at hz1
  have hhalf : (1 / 2 : ℝ) < ((1 - z)⁻¹).re := by
    rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr h1z)]
    have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hz_sq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub]
    nlinarith
  have hdecomp : z / (1 - z) = (1 - z)⁻¹ - 1 := by field_simp [h1z]; ring
  rw [hdecomp]
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma hasDerivAt_one_sub_real_mul_cpow {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ) * z) ^ p)
      (-p * z * (1 - (t : ℂ) * z) ^ (p - 1)) t := by
  have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hslit : 1 - (t : ℂ) * z ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne htz)
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * z) (-z) t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const z).const_sub (1 : ℂ)
  have hcp := ((hasDerivAt_id (1 - (t : ℂ) * z)).cpow_const hslit (c := p)).scomp t hlin
  refine hcp.congr_deriv ?_
  rw [smul_eq_mul, id_eq]
  ring

private lemma dslope_extremalTwo_eq_integral {α : ℝ} (hα : 0 < α)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (extremalTwo α) 0 z = ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z) ^ (α : ℂ) := by
  have hα1 : α ≠ -1 := by linarith
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [dslope_same, deriv_extremalTwo hα1 (mem_ball_self one_pos)]
  · have h1α : (1 : ℂ) + (α : ℂ) ≠ 0 := by
      intro h
      have hre : ((1 : ℂ) + (α : ℂ)).re = 0 := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith
    have hanti : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 - (s : ℂ) * z) ^ ((1 : ℂ) + α) / ((1 : ℂ) + α))
          (z * (1 - (t : ℂ) * z) ^ (α : ℂ)) t := by
      intro t ht
      have hpow := hasDerivAt_one_sub_real_mul_cpow hz ht ((1 : ℂ) + α)
      refine ((hpow.neg).div_const ((1 : ℂ) + α)).congr_deriv ?_
      have hexp : (1 : ℂ) + α - 1 = α := by ring
      rw [hexp]
      field_simp [h1α]
    have hcont : ContinuousOn (fun t : ℝ ↦ z * (1 - (t : ℂ) * z) ^ (α : ℂ)) (Set.Icc 0 1) :=
      fun t ht ↦ ((hasDerivAt_one_sub_real_mul_cpow hz ht (α : ℂ)).continuousAt.const_mul
        z).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht ↦ (hanti t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hanti t (Ioo_subset_Icc_self ht)) (hcont.intervalIntegrable_of_Icc zero_le_one)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero,
      Complex.one_cpow] at hftc
    have hext : extremalTwo α z = z * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z) ^ (α : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, hftc, extremalTwo_apply]
      field_simp [h1α]
      ring
    have hdsl : dslope (extremalTwo α) 0 z = extremalTwo α z / z := by
      rw [dslope_of_ne _ hz0, slope_def_field, extremalTwo_apply]
      simp
    rw [hdsl, hext, mul_div_cancel_left₀ _ hz0]

private lemma dslope_extremalTwo_add_mul_deriv {α : ℝ} (hα : 0 < α)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (extremalTwo α) 0 z + z * deriv (dslope (extremalTwo α) 0) z =
      (1 - z) ^ (α : ℂ) := by
  have hα1 : α ≠ -1 := by linarith
  have hnorm := (inClassGAlpha_extremalTwo hα).isNormalizedAnalytic
  have hd_q : DifferentiableOn ℂ (dslope (extremalTwo α) 0) (Metric.ball 0 1) :=
    hnorm.differentiableOn_dslope
  have heq : extremalTwo α = fun w ↦ w * dslope (extremalTwo α) 0 w :=
    funext hnorm.eq_mul_dslope
  have hq_at : DifferentiableAt ℂ (dslope (extremalTwo α) 0) z :=
    hd_q.differentiableAt (isOpen_ball.mem_nhds hz)
  have hmul : HasDerivAt (fun w ↦ w * dslope (extremalTwo α) 0 w)
      (1 * dslope (extremalTwo α) 0 z + z * deriv (dslope (extremalTwo α) 0) z) z :=
    (hasDerivAt_id' z).mul hq_at.hasDerivAt
  rw [← heq] at hmul
  rw [← deriv_extremalTwo hα1 hz, hmul.deriv, one_mul]

private lemma deriv_dslope_extremalTwo_eq_integral {α : ℝ} (hα : 0 < α)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (dslope (extremalTwo α) 0) z =
      ∫ t in (0 : ℝ)..1, -(α : ℂ) * (t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1) := by
  have hα1 : α ≠ -1 := by linarith
  have hnorm := (inClassGAlpha_extremalTwo hα).isNormalizedAnalytic
  have hd_q : DifferentiableOn ℂ (dslope (extremalTwo α) 0) (Metric.ball 0 1) :=
    hnorm.differentiableOn_dslope
  rcases eq_or_ne z 0 with rfl | hz0
  · have hfn : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        deriv (extremalTwo α) w = dslope (extremalTwo α) 0 w +
          w * deriv (dslope (extremalTwo α) 0) w := fun w hw ↦
      (deriv_extremalTwo hα1 hw).trans (dslope_extremalTwo_add_mul_deriv hα hw).symm
    have hev : deriv (extremalTwo α) =ᶠ[𝓝 (0 : ℂ)] fun w ↦
        dslope (extremalTwo α) 0 w + w * deriv (dslope (extremalTwo α) 0) w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hfn
    have hq_at : DifferentiableAt ℂ (dslope (extremalTwo α) 0) 0 :=
      hd_q.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hdq_at : DifferentiableAt ℂ (deriv (dslope (extremalTwo α) 0)) 0 :=
      (hd_q.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hd_rhs : HasDerivAt (fun w ↦ dslope (extremalTwo α) 0 w +
        w * deriv (dslope (extremalTwo α) 0) w) (2 * deriv (dslope (extremalTwo α) 0) 0) 0 := by
      have h1 := hq_at.hasDerivAt
      have h2 := (hasDerivAt_id' (0 : ℂ)).mul hdq_at.hasDerivAt
      refine (h1.add h2).congr_deriv ?_
      ring
    have hd2_0 : deriv (deriv (extremalTwo α)) 0 = -(α : ℂ) := by
      rw [deriv_deriv_extremalTwo hα1 (mem_ball_self one_pos)]
      simp
    rw [hev.deriv_eq, hd_rhs.deriv] at hd2_0
    have hdq0 : deriv (dslope (extremalTwo α) 0) 0 = -(α : ℂ) / 2 := by
      linear_combination hd2_0 / 2
    have hrhs : (∫ t in (0 : ℝ)..1,
        -(α : ℂ) * (t : ℂ) * (1 - (t : ℂ) * 0) ^ ((α : ℂ) - 1)) = -(α : ℂ) / 2 := by
      simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one,
        intervalIntegral.integral_const_mul]
      have hanti : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ ((s ^ 2 / 2 : ℝ) : ℂ)) (t : ℂ) t := fun t _ ↦ by
        have h : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
        simpa using h.ofReal_comp
      have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ)) (Set.Icc 0 1) :=
        Complex.continuous_ofReal.continuousOn
      have hit := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun t ht ↦ (hanti t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hanti t (Ioo_subset_Icc_self ht)) (hcont.intervalIntegrable_of_Icc zero_le_one)
      rw [hit]
      norm_num
      ring
    rw [hdq0, hrhs]
  · have hderiv_ibp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (1 - (s : ℂ) * z) ^ (α : ℂ))
          ((1 - (t : ℂ) * z) ^ (α : ℂ) +
            z * (-(α : ℂ) * (t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1))) t := by
      intro t ht
      have ht_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
        simpa using (hasDerivAt_id' t).ofReal_comp
      have hpow := hasDerivAt_one_sub_real_mul_cpow hz ht (α : ℂ)
      refine (ht_d.mul hpow).congr_deriv ?_
      ring
    have hcont1 : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z) ^ (α : ℂ)) (Set.Icc 0 1) :=
      fun t ht ↦ (hasDerivAt_one_sub_real_mul_cpow hz ht (α : ℂ)).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn
        (fun t : ℝ ↦ z * (-(α : ℂ) * (t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1)))
        (Set.Icc 0 1) := fun t ht ↦ by
      have hc := (hasDerivAt_one_sub_real_mul_cpow hz ht ((α : ℂ) - 1)).continuousAt
      exact ((continuousAt_const.mul ((continuousAt_const.mul
        Complex.continuous_ofReal.continuousAt).mul hc))).continuousWithinAt
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - (t : ℂ) * z) ^ (α : ℂ)) volume 0 1 :=
      hcont1.intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ z * (-(α : ℂ) * (t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1))) volume 0 1 :=
      hcont2.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht ↦ (hderiv_ibp t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv_ibp t (Ioo_subset_Icc_self ht)) (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, ← dslope_extremalTwo_eq_integral hα hz] at hftc
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero] at hftc
    rw [← dslope_extremalTwo_add_mul_deriv hα hz] at hftc
    exact mul_left_cancel₀ hz0 (add_left_cancel hftc).symm

private lemma re_neg_deriv_dslope_extremalTwo_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (-deriv (dslope (extremalTwo α) 0) z).re := by
  rw [deriv_dslope_extremalTwo_eq_integral hα0 hz]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have htz_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1))
      (Set.Icc 0 1) := fun t ht ↦
    (Complex.continuous_ofReal.continuousAt.mul
      (hasDerivAt_one_sub_real_mul_cpow hz ht ((α : ℂ) - 1)).continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1))
      volume 0 1 := hcont.intervalIntegrable_of_Icc zero_le_one
  have hrewrite : -(∫ t in (0 : ℝ)..1,
      -(α : ℂ) * (t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1)) =
      (α : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1) := by
    have heq : (fun t : ℝ ↦ -(α : ℂ) * (t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1)) =
        fun t : ℝ ↦ -(α : ℂ) * ((t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1)) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_const_mul]
    ring
  rw [hrewrite, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm hint]
  simp only [Complex.reCLM_apply]
  refine mul_pos hα0 ?_
  have hre_cont : ContinuousOn
      (fun t : ℝ ↦ ((t : ℂ) * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1)).re) (Set.Icc 0 1) :=
    Complex.reCLM.continuous.comp_continuousOn hcont
  refine intervalIntegral.integral_pos zero_lt_one hre_cont ?_ ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · intro t ht
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg ht.1.le
      (re_one_sub_cpow_alpha_sub_one_pos hα2 (htz_ball t ⟨ht.1.le, ht.2⟩) hα0).le
  · simp only [Complex.ofReal_one, one_mul]
    exact re_one_sub_cpow_alpha_sub_one_pos hα2 hz hα0

private lemma injOn_dslope_extremalTwo {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    Set.InjOn (dslope (extremalTwo α) 0) (Metric.ball 0 1) := by
  refine (convex_ball (0 : ℂ) 1).injOn_of_re_mul_deriv_pos (-1 : ℂ) fun z hz ↦ ?_
  simpa using re_neg_deriv_dslope_extremalTwo_pos hα0 hα2 hz

end QuotientPrelims

/-! ### 2. Quotient subordination for $0 < \alpha \le 2$ (Lemma 2.2(c)) -/

section Lemma22c

private lemma hasDerivAt_one_sub_scaled_cpow {α R : ℝ} (hR0 : 0 < R)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / R)) :
    HasDerivAt (fun w : ℂ ↦ (1 - (R : ℂ) * w) ^ (α : ℂ))
      (-(α : ℂ) * (R : ℂ) * (1 - (R : ℂ) * z) ^ ((α : ℂ) - 1)) z := by
  have hRz : (R : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR0).trans_eq
      (mul_one_div_cancel hR0.ne')
  have hslit : 1 - (R : ℂ) * z ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hRz)
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (R : ℂ) * w) (-(R : ℂ)) z := by
    simpa using ((hasDerivAt_id' z).const_mul (R : ℂ)).const_sub (1 : ℂ)
  exact (hlin.cpow_const hslit).congr_deriv (by ring)

private lemma injOn_one_sub_scaled_cpow {α R : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hR0 : 0 < R) :
    Set.InjOn (fun w : ℂ ↦ (1 - (R : ℂ) * w) ^ (α : ℂ)) (Metric.ball 0 (1 / R)) := by
  refine (convex_ball (0 : ℂ) (1 / R)).injOn_of_re_mul_deriv_pos (-1 : ℂ) fun z hz ↦ ?_
  have hRz : (R : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR0).trans_eq
      (mul_one_div_cancel hR0.ne')
  rw [(hasDerivAt_one_sub_scaled_cpow hR0 hz).deriv]
  have heq : (-1 : ℂ) * (-(α : ℂ) * (R : ℂ) * (1 - (R : ℂ) * z) ^ ((α : ℂ) - 1)) =
      ((α * R : ℝ) : ℂ) * (1 - (R : ℂ) * z) ^ ((α : ℂ) - 1) := by
    push_cast; ring
  rw [heq]
  change 0 < (((α * R : ℝ) : ℂ) * (1 - (R : ℂ) * z) ^ ((α : ℂ) - 1)).re
  rw [Complex.re_ofReal_mul]
  exact mul_pos (mul_pos hα0 hR0) (re_one_sub_cpow_alpha_sub_one_pos hα2 hRz hα0)

private lemma convex_image_ball_one_sub_cpow_scaled {α R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR0 : 0 < R) (hR1 : R < 1) :
    Convex ℝ ((fun z : ℂ ↦ (1 - (R : ℂ) * z) ^ (α : ℂ)) '' Metric.ball 0 1) := by
  let hR : ℂ → ℂ := fun z ↦ (1 - (R : ℂ) * z) ^ (α : ℂ)
  have h1_lt_R : (1 : ℝ) < 1 / R := (one_lt_div hR0).mpr hR1
  have hdiff : DifferentiableOn ℂ hR (Metric.ball 0 1) := fun z hz ↦
    (hasDerivAt_one_sub_scaled_cpow hR0
      (Metric.ball_subset_ball h1_lt_R.le hz)).differentiableAt.differentiableWithinAt
  have hinj : Set.InjOn hR (Metric.ball 0 1) :=
    (injOn_one_sub_scaled_cpow hα0 (hα1.trans (by norm_num)) hR0).mono
      (Metric.ball_subset_ball h1_lt_R.le)
  refine Complex.convex_image_ball_of_re_one_add_mul_deriv_div_pos hdiff hinj fun z hz ↦ ?_
  have hRz : (R : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) hR1.le).trans_lt (mem_ball_zero_iff.mp hz)
  have h1Rz : 1 - (R : ℂ) * z ≠ 0 := fun h ↦ by
    have hre := one_sub_re_pos_of_mem_ball hRz
    simp [h] at hre
  have hslit : 1 - (R : ℂ) * z ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hRz)
  have hev : deriv hR =ᶠ[𝓝 z]
      fun w ↦ -(α : ℂ) * (R : ℂ) * (1 - (R : ℂ) * w) ^ ((α : ℂ) - 1) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hasDerivAt_one_sub_scaled_cpow hR0 (Metric.ball_subset_ball h1_lt_R.le hw)).deriv
  have hd2 : deriv (deriv hR) z =
      (α : ℂ) * ((α : ℂ) - 1) * (R : ℂ) ^ 2 * (1 - (R : ℂ) * z) ^ ((α : ℂ) - 2) := by
    rw [hev.deriv_eq]
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (R : ℂ) * w) (-(R : ℂ)) z := by
      simpa using ((hasDerivAt_id' z).const_mul (R : ℂ)).const_sub (1 : ℂ)
    have hpow := (hlin.cpow_const hslit (c := (α : ℂ) - 1)).const_mul (-(α : ℂ) * (R : ℂ))
    refine (hpow.congr_deriv ?_).deriv
    have hexp : (α : ℂ) - 1 - 1 = (α : ℂ) - 2 := by ring
    rw [hexp]; ring
  have hd1 : deriv hR z = -(α : ℂ) * (R : ℂ) * (1 - (R : ℂ) * z) ^ ((α : ℂ) - 1) :=
    (hasDerivAt_one_sub_scaled_cpow hR0 (Metric.ball_subset_ball h1_lt_R.le hz)).deriv
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  have hpow_ne : (1 - (R : ℂ) * z) ^ ((α : ℂ) - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1Rz)
  have hpow_split : (1 - (R : ℂ) * z) ^ ((α : ℂ) - 2) =
      (1 - (R : ℂ) * z) ^ ((α : ℂ) - 1) * (1 - (R : ℂ) * z)⁻¹ := by
    rw [show (α : ℂ) - 2 = ((α : ℂ) - 1) + (-1 : ℂ) by ring, Complex.cpow_add _ _ h1Rz,
      Complex.cpow_neg_one]
  have hid : 1 + z * deriv (deriv hR) z / deriv hR z =
      1 + (1 - (α : ℂ)) * (((R : ℂ) * z) / (1 - (R : ℂ) * z)) := by
    rw [hd1, hd2, hpow_split]
    set P : ℂ := (1 - (R : ℂ) * z) ^ ((α : ℂ) - 1)
    field_simp [hαc, hRc, hpow_ne, h1Rz]
    ring
  rw [hid]
  have h1α_eq : (1 - (α : ℂ)) = ((1 - α : ℝ) : ℂ) := by push_cast; rfl
  rw [h1α_eq, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  have hre_div := re_div_one_sub_gt_neg_half_ball hRz
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  nlinarith

private lemma dslope_extremalTwo_scaled_mem_image {α R : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hR0 : 0 < R) (hR1 : R < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    dslope (extremalTwo α) 0 ((R : ℂ) * ζ) ∈
      (fun w : ℂ ↦ (1 - (R : ℂ) * w) ^ (α : ℂ)) '' Metric.ball 0 1 := by
  have hRz_ball : (R : ℂ) * ζ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hζ, mul_one]
    exact hR1
  rcases le_or_gt α 1 with hα1 | hα1
  · let hR : ℂ → ℂ := fun w ↦ (1 - (R : ℂ) * w) ^ (α : ℂ)
    let K : Set ℂ := hR '' Metric.ball 0 1
    have h1_lt_R : (1 : ℝ) < 1 / R := (one_lt_div hR0).mpr hR1
    have hhR_diff : DifferentiableOn ℂ hR (Metric.ball 0 1) := fun w hw ↦
      (hasDerivAt_one_sub_scaled_cpow hR0
        (Metric.ball_subset_ball h1_lt_R.le hw)).differentiableAt.differentiableWithinAt
    have hhR_inj : Set.InjOn hR (Metric.ball 0 1) :=
      (injOn_one_sub_scaled_cpow hα0 hα2 hR0).mono (Metric.ball_subset_ball h1_lt_R.le)
    have hK_open : IsOpen K := TauCeti.isOpen_image_of_differentiableOn_of_injOn
      isOpen_ball hhR_diff hhR_inj
    have hK_conv : Convex ℝ K := convex_image_ball_one_sub_cpow_scaled hα0 hα1 hR0 hR1
    rw [dslope_extremalTwo_eq_integral hα0 hRz_ball]
    let φ : ℝ → ℂ := fun t ↦ hR ((t : ℂ) * ζ)
    have hφ_eq : (fun t : ℝ ↦ (1 - (t : ℂ) * ((R : ℂ) * ζ)) ^ (α : ℂ)) = φ := by
      ext t; simp only [φ, hR]; congr 2; ring
    rw [hφ_eq]
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := fun t ht ↦ by
      have hcp := hasDerivAt_one_sub_real_mul_cpow hRz_ball ht (α : ℂ)
      have heq : (fun s : ℝ ↦ (1 - (s : ℂ) * ((R : ℂ) * ζ)) ^ (α : ℂ)) = φ := hφ_eq
      rw [heq] at hcp
      exact hcp.continuousAt.continuousWithinAt
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hμ_univ : μ Set.univ = 1 := by
      simp [μ, Real.volume_Ioc]
    have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
    let tSet : Set ℝ := Set.Ioc (0 : ℝ) (1 / 2)
    have hμ_t : μ tSet ≠ 0 := by
      have hsub : tSet ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
      rw [Measure.restrict_apply' measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
      simp [tSet, Real.volume_Ioc]
    have hφ_int : Integrable φ μ :=
      hφ_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hφ_mem_K : ∀ᵐ x ∂μ, φ x ∈ K := by
      have hne1 : ∀ᵐ x ∂μ, x ≠ (1 : ℝ) := by
        rw [ae_iff, show {x : ℝ | ¬ x ≠ 1} = {1} by ext x; simp]
        simp [μ]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with x hx hx1
      refine ⟨(x : ℂ) * ζ, ?_, rfl⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le, hζ, mul_one]
      exact lt_of_le_of_ne hx.2 hx1
    let C₁ : Set ℂ := convexHull ℝ (hR '' Metric.closedBall (0 : ℂ) (1 / 2))
    have hC₁_comp : IsCompact C₁ :=
      ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
        (hhR_diff.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).convexHull
    have hC₁_sub : C₁ ⊆ K := by
      refine convexHull_min (fun _ hy ↦ ?_) hK_conv
      rcases hy with ⟨w, hw, rfl⟩
      exact ⟨w, Metric.closedBall_subset_ball (by norm_num) hw, rfl⟩
    have havg_t : (⨍ x in tSet, φ x ∂μ) ∈ interior K := by
      rw [hK_open.interior_eq]
      refine hC₁_sub (Convex.set_average_mem (convex_convexHull ℝ _) hC₁_comp.isClosed hμ_t
        (measure_ne_top μ tSet) ?_ ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        refine subset_convexHull ℝ _ ⟨(x : ℂ) * ζ, ?_, rfl⟩
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le,
          hζ, mul_one]
        exact hx.2
      · exact hφ_int.integrableOn
    have havg_mem := Convex.average_mem_interior_of_set hK_conv hμ_t hφ_mem_K hφ_int havg_t
    rw [hK_open.interior_eq] at havg_mem
    have havg_eq : (⨍ x, φ x ∂μ) = ∫ t in (0 : ℝ)..1, φ t := by
      rw [MeasureTheory.average_eq_integral, intervalIntegral.integral_of_le zero_le_one]
    rwa [← havg_eq]
  · rw [dslope_extremalTwo_eq_integral hα0 hRz_ball]
    exact integral_one_sub_mul_cpow_mem_image_gt_one hα1 hα2 hR0 hR1 hζ

private lemma exists_radius_mapsTo_open_of_closedBall {g : ℂ → ℂ} {W : Set ℂ} {ρ₀ Rmax : ℝ}
    (hρ₀ : ρ₀ < Rmax) (hg : DifferentiableOn ℂ g (Metric.ball 0 Rmax)) (hW : IsOpen W)
    (hm : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ₀, g z ∈ W) :
    ∃ ρ₁ : ℝ, ρ₀ < ρ₁ ∧ ρ₁ < Rmax ∧ ∀ z ∈ Metric.ball (0 : ℂ) ρ₁, g z ∈ W := by
  let Rmid : ℝ := (ρ₀ + Rmax) / 2
  have hρ₀_mid : ρ₀ < Rmid := by dsimp [Rmid]; linarith
  have hmid_max : Rmid < Rmax := by dsimp [Rmid]; linarith
  let B : Set ℂ := Metric.closedBall (0 : ℂ) Rmid ∩ {z | g z ∉ W}
  have hB_closed : IsClosed B :=
    (hg.mono (Metric.closedBall_subset_ball hmid_max)).continuousOn.preimage_isClosed_of_isClosed
      isClosed_closedBall hW.isClosed_compl
  have hB_comp : IsCompact B :=
    (isCompact_closedBall (0 : ℂ) Rmid).of_isClosed_subset hB_closed Set.inter_subset_left
  by_cases hB_ne : B.Nonempty
  · obtain ⟨w₀, hw₀B, hw₀_min⟩ := hB_comp.exists_isMinOn hB_ne continuous_norm.continuousOn
    have hw₀_gt : ρ₀ < ‖w₀‖ := by
      by_contra hle
      push Not at hle
      exact hw₀B.2 (hm w₀ (mem_closedBall_zero_iff.mpr hle))
    refine ⟨(ρ₀ + ‖w₀‖) / 2, by linarith, by
      have : ‖w₀‖ ≤ Rmid := mem_closedBall_zero_iff.mp hw₀B.1
      linarith, fun z hz ↦ ?_⟩
    by_contra hzW
    have hzm : z ∈ Metric.closedBall (0 : ℂ) Rmid := by
      have : ‖z‖ < (ρ₀ + ‖w₀‖) / 2 := mem_ball_zero_iff.mp hz
      have hw₀_le : ‖w₀‖ ≤ Rmid := mem_closedBall_zero_iff.mp hw₀B.1
      rw [mem_closedBall_zero_iff]
      linarith
    have hle := hw₀_min ⟨hzm, hzW⟩
    have hlt : ‖z‖ < ‖w₀‖ := by
      have : ‖z‖ < (ρ₀ + ‖w₀‖) / 2 := mem_ball_zero_iff.mp hz
      linarith
    exact hlt.not_ge hle
  · rw [Set.not_nonempty_iff_eq_empty] at hB_ne
    refine ⟨Rmid, hρ₀_mid, hmid_max, fun z hz ↦ ?_⟩
    by_contra hzW
    have hmem : z ∈ B := ⟨Metric.ball_subset_closedBall hz, hzW⟩
    rw [hB_ne] at hmem
    exact hmem

private lemma isSubordinate_dslope_extremalTwo_on_subdisk {α r R : ℝ} (hα : α ≤ 2)
    {f : ℂ → ℂ} (hf : InClassGAlpha α f) (hr0 : 0 < r) (hrR : r < R) (hR1 : R < 1) :
    (fun z ↦ dslope f 0 ((r : ℂ) * z)) '' Metric.closedBall 0 1 ⊆
      (fun z ↦ dslope (extremalTwo α) 0 ((R : ℂ) * z)) '' Metric.ball 0 1 := by
  have hα0 : 0 < α := hf.alpha_pos
  have hr1 : r < 1 := hrR.trans hR1
  have hR0 : 0 < R := hr0.trans hrR
  let p : ℂ → ℂ := dslope f 0
  let q : ℂ → ℂ := dslope (extremalTwo α) 0
  let p_r : ℂ → ℂ := fun z ↦ p ((r : ℂ) * z)
  let q_R : ℂ → ℂ := fun z ↦ q ((R : ℂ) * z)
  let h_R : ℂ → ℂ := fun z ↦ (1 - (R : ℂ) * z) ^ (α : ℂ)
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (inClassGAlpha_extremalTwo hα0).isNormalizedAnalytic.differentiableOn_dslope
  have hq_inj : Set.InjOn q (Metric.ball 0 1) := injOn_dslope_extremalTwo hα0 hα
  have hp_r_diff : DifferentiableOn ℂ p_r (Metric.ball 0 (1 / r)) := by
    refine hp_diff.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) fun z hz ↦ ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr0).trans_eq
      (mul_one_div_cancel hr0.ne')
  have hq_R_diff : DifferentiableOn ℂ q_R (Metric.ball 0 (1 / R)) := by
    refine hq_diff.comp ((differentiableOn_const (R : ℂ)).mul differentiableOn_id) fun z hz ↦ ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR0).trans_eq
      (mul_one_div_cancel hR0.ne')
  have hq_R_inj : Set.InjOn q_R (Metric.ball 0 (1 / R)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁' : (R : ℂ) * z₁ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz₁) hR0).trans_eq
        (mul_one_div_cancel hR0.ne')
    have hz₂' : (R : ℂ) * z₂ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz₂) hR0).trans_eq
        (mul_one_div_cancel hR0.ne')
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR0.ne') (hq_inj hz₁' hz₂' heq)
  have hh_R_inj : Set.InjOn h_R (Metric.ball 0 (1 / R)) :=
    injOn_one_sub_scaled_cpow hα0 hα hR0
  let U : Set ℂ := q_R '' Metric.ball 0 1
  let W : Set ℂ := q_R '' Metric.ball 0 (1 / R)
  have h1_lt_R : (1 : ℝ) < 1 / R := (one_lt_div hR0).mpr hR1
  have h1_lt_r : (1 : ℝ) < 1 / r := (one_lt_div hr0).mpr hr1
  have hU_open : IsOpen U := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hq_R_diff.mono (Metric.ball_subset_ball h1_lt_R.le))
    (hq_R_inj.mono (Metric.ball_subset_ball h1_lt_R.le))
  have hW_open : IsOpen W := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    hq_R_diff hq_R_inj
  have hp_ode : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      p_r z + z * deriv p_r z ∈ h_R '' Metric.ball 0 1 := by
    intro z hz
    have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr1
    have hf_mul : f = fun w ↦ w * p w := funext hf.isNormalizedAnalytic.eq_mul_dslope
    have hp_at : DifferentiableAt ℂ p ((r : ℂ) * z) :=
      hp_diff.differentiableAt (isOpen_ball.mem_nhds hrz)
    have hlin : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z := by
      simpa using (hasDerivAt_id' z).const_mul (r : ℂ)
    have hp_r_deriv : deriv p_r z = (r : ℂ) * deriv p ((r : ℂ) * z) :=
      ((hp_at.hasDerivAt.comp z hlin).congr_deriv (by ring)).deriv
    have hmul_at : HasDerivAt (fun w ↦ w * p w)
        (1 * p ((r : ℂ) * z) + ((r : ℂ) * z) * deriv p ((r : ℂ) * z)) ((r : ℂ) * z) :=
      (hasDerivAt_id' _).mul hp_at.hasDerivAt
    rw [← hf_mul] at hmul_at
    have hp_eq_df : p_r z + z * deriv p_r z = deriv f ((r : ℂ) * z) := by
      simp only [p_r]
      rw [hp_r_deriv, hmul_at.deriv]
      ring
    obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp (isSubordinate_deriv_one_sub_cpow hf)
    have hω_mem : ω ((r : ℂ) * z) / (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      have hnorm_le : ‖ω ((r : ℂ) * z)‖ ≤ r := by
        have := hω.norm_le_norm hrz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at this
        exact this.trans (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp hz))
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact (div_lt_one hR0).mpr (hnorm_le.trans_lt hrR)
    refine ⟨ω ((r : ℂ) * z) / (R : ℂ), hω_mem, ?_⟩
    rw [hp_eq_df, heq hrz, Function.comp_apply]
    simp only [h_R]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR0.ne')]
  by_contra hnot
  rw [Set.not_subset] at hnot
  obtain ⟨y₁, ⟨z₁, hz₁, rfl⟩, hy₁⟩ := hnot
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ {z | p_r z ∉ U}
  have hK_closed : IsClosed K := by
    have hcont := (hp_r_diff.mono (Metric.closedBall_subset_ball h1_lt_r)).continuousOn
    exact hcont.preimage_isClosed_of_isClosed isClosed_closedBall hU_open.isClosed_compl
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_ne : K.Nonempty := ⟨z₁, hz₁, hy₁⟩
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_norm.continuousOn
  have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := hz₀K.1
  have hz₀_notU : p_r z₀ ∉ U := hz₀K.2
  have hz₀_ne : z₀ ≠ 0 := by
    rintro rfl
    have h0U : p_r 0 ∈ U := ⟨0, mem_ball_self one_pos, by
      simp only [p_r, q_R, p, q, mul_zero, hf.isNormalizedAnalytic.dslope_zero,
        (inClassGAlpha_extremalTwo hα0).isNormalizedAnalytic.dslope_zero]⟩
    exact hz₀_notU h0U
  set ρ₀ : ℝ := ‖z₀‖
  have hρ₀_pos : 0 < ρ₀ := norm_pos_iff.mpr hz₀_ne
  have hρ₀_le1 : ρ₀ ≤ 1 := mem_closedBall_zero_iff.mp hz₀_cb
  have hball_U : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀, p_r z ∈ U := fun z hz ↦ by
    by_contra hnotU
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans hρ₀_le1)
    exact (mem_ball_zero_iff.mp hz).not_ge (hz₀_min ⟨hz_cb, hnotU⟩)
  have hcb_clU : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ₀, p_r z ∈ closure U := fun z hz ↦ by
    have hz_ball_r : z ∈ Metric.ball (0 : ℂ) (1 / r) :=
      Metric.closedBall_subset_ball (hρ₀_le1.trans_lt h1_lt_r) hz
    have hcont : ContinuousWithinAt p_r (Metric.ball 0 ρ₀) z :=
      (hp_r_diff.continuousOn.continuousWithinAt hz_ball_r).mono_left
        (nhdsWithin_mono z (Metric.ball_subset_ball (hρ₀_le1.trans_lt h1_lt_r).le))
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) ρ₀) := by
      rw [closure_ball (0 : ℂ) hρ₀_pos.ne', mem_closedBall_zero_iff]
      exact mem_closedBall_zero_iff.mp hz
    have : NeBot (𝓝[Metric.ball 0 ρ₀] z) := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact mem_closure_of_tendsto hcont (eventually_nhdsWithin_of_forall hball_U)
  have hclU_sub : closure U ⊆ q_R '' Metric.closedBall 0 1 := by
    have hcomp_im : IsCompact (q_R '' Metric.closedBall 0 1) :=
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (hq_R_diff.continuousOn.mono (Metric.closedBall_subset_ball h1_lt_R))
    exact closure_minimal (Set.image_mono Metric.ball_subset_closedBall) hcomp_im.isClosed
  have hcb_W : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ₀, p_r z ∈ W := fun z hz ↦ by
    obtain ⟨w, hw, heq⟩ := hclU_sub (hcb_clU z hz)
    exact ⟨w, Metric.closedBall_subset_ball h1_lt_R hw, heq⟩
  obtain ⟨ρ₁, hρ₀_ρ₁, hρ₁_r, hball_W⟩ := exists_radius_mapsTo_open_of_closedBall
    (hρ₀_le1.trans_lt h1_lt_r) hp_r_diff hW_open hcb_W
  let ω₀ : ℂ → ℂ := Function.invFunOn q_R (Metric.ball 0 (1 / R)) ∘ p_r
  have hω₀_diff : DifferentiableOn ℂ ω₀ (Metric.ball 0 ρ₁) :=
    (DifferentiableOn.invFunOn hq_R_diff isOpen_ball hq_R_inj).comp
      (hp_r_diff.mono (Metric.ball_subset_ball hρ₁_r.le)) hball_W
  have hω₀_0 : ω₀ 0 = 0 := by
    have h0_eq : p_r 0 = q_R 0 := by
      simp only [p_r, q_R, p, q, mul_zero, hf.isNormalizedAnalytic.dslope_zero,
        (inClassGAlpha_extremalTwo hα0).isNormalizedAnalytic.dslope_zero]
    dsimp only [ω₀]
    rw [Function.comp_apply, h0_eq]
    exact hq_R_inj.leftInvOn_invFunOn (mem_ball_self (by positivity))
  have hω₀_ball : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀, ‖ω₀ z‖ < 1 := fun z hz ↦ by
    obtain ⟨w, hw, heq⟩ := hball_U z hz
    have hw_big : w ∈ Metric.ball (0 : ℂ) (1 / R) := Metric.ball_subset_ball h1_lt_R.le hw
    have hω_eq : ω₀ z = w := by
      simpa [ω₀, heq] using hq_R_inj.leftInvOn_invFunOn hw_big
    rw [hω_eq]
    exact mem_ball_zero_iff.mp hw
  have hω₀_max : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ₀, ‖ω₀ z‖ ≤ 1 := fun z hz ↦ by
    have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ₁ := Metric.closedBall_subset_ball hρ₀_ρ₁ hz
    have hcont : ContinuousWithinAt (fun w ↦ ‖ω₀ w‖) (Metric.ball 0 ρ₀) z :=
      ((hω₀_diff.continuousOn.continuousWithinAt hz_ball).mono_left
        (nhdsWithin_mono z (Metric.ball_subset_ball hρ₀_ρ₁.le))).norm
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) ρ₀) := by
      rw [closure_ball (0 : ℂ) hρ₀_pos.ne', mem_closedBall_zero_iff]
      exact mem_closedBall_zero_iff.mp hz
    have : NeBot (𝓝[Metric.ball 0 ρ₀] z) := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact le_of_tendsto hcont
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hω₀_ball w hw).le)
  obtain ⟨ζ₀, hζ₀_cb, hq_ζ₀⟩ := hclU_sub (hcb_clU z₀ (mem_closedBall_zero_iff.mpr le_rfl))
  have hζ₀_big : ζ₀ ∈ Metric.ball (0 : ℂ) (1 / R) := Metric.closedBall_subset_ball h1_lt_R hζ₀_cb
  have hω₀_z₀ : ω₀ z₀ = ζ₀ := by
    simpa [ω₀, hq_ζ₀] using hq_R_inj.leftInvOn_invFunOn hζ₀_big
  have hζ₀_not_ball : ζ₀ ∉ Metric.ball (0 : ℂ) 1 := fun hmem ↦ hz₀_notU ⟨ζ₀, hmem, hq_ζ₀⟩
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    have hle : ‖ζ₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ₀_cb
    have hge : 1 ≤ ‖ζ₀‖ := by simpa [mem_ball_zero_iff] using hζ₀_not_ball
    exact le_antisymm hle hge
  have hω₀_z₀_ne : ω₀ z₀ ≠ 0 := by
    rw [hω₀_z₀]
    exact norm_pos_iff.mp (hζ₀_norm ▸ one_pos)
  obtain ⟨k, hk1, hjack⟩ := Complex.exists_real_ge_one_mul_deriv_eq_of_isMaxOn_norm
    hρ₀_pos hρ₀_ρ₁ hω₀_diff hω₀_0 (mem_sphere_zero_iff_norm.mpr rfl) hω₀_z₀_ne
    (fun z hz ↦ (hω₀_max z hz).trans_eq (by rw [hω₀_z₀, hζ₀_norm]))
  have hpr_eq_comp : ∀ z ∈ Metric.ball (0 : ℂ) ρ₁, p_r z = q_R (ω₀ z) := fun z hz ↦
    (Function.invFunOn_eq (hball_W z hz)).symm
  have hderiv_pr : deriv p_r z₀ = deriv q_R ζ₀ * deriv ω₀ z₀ := by
    have hev : p_r =ᶠ[𝓝 z₀] q_R ∘ ω₀ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hρ₀_ρ₁)) hpr_eq_comp
    have hq_at : DifferentiableAt ℂ q_R (ω₀ z₀) := by
      rw [hω₀_z₀]
      exact hq_R_diff.differentiableAt (isOpen_ball.mem_nhds hζ₀_big)
    have hω_at := hω₀_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hρ₀_ρ₁))
    rw [hev.deriv_eq, (hq_at.hasDerivAt.comp z₀ hω_at.hasDerivAt).deriv, hω₀_z₀]
  have hq_R_ode : q_R ζ₀ + ζ₀ * deriv q_R ζ₀ = h_R ζ₀ := by
    have hRζ : (R : ℂ) * ζ₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        hζ₀_norm, mul_one]
      exact hR1
    have hq_at : DifferentiableAt ℂ q ((R : ℂ) * ζ₀) :=
      hq_diff.differentiableAt (isOpen_ball.mem_nhds hRζ)
    have hlin : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * w) (R : ℂ) ζ₀ := by
      simpa using (hasDerivAt_id' ζ₀).const_mul (R : ℂ)
    have hdq_R : deriv q_R ζ₀ = (R : ℂ) * deriv q ((R : ℂ) * ζ₀) :=
      ((hq_at.hasDerivAt.comp ζ₀ hlin).congr_deriv (by ring)).deriv
    simp only [q_R, h_R]
    rw [hdq_R]
    have hbase := dslope_extremalTwo_add_mul_deriv hα0 hRζ
    dsimp only [q]
    linear_combination hbase
  have hC_eq : p_r z₀ + z₀ * deriv p_r z₀ =
      (k : ℂ) * h_R ζ₀ - (((k - 1 : ℝ) : ℂ)) * q_R ζ₀ := by
    rw [← hq_ζ₀, hderiv_pr]
    have hmul : z₀ * (deriv q_R ζ₀ * deriv ω₀ z₀) = (k : ℂ) * (ζ₀ * deriv q_R ζ₀) := by
      calc
        z₀ * (deriv q_R ζ₀ * deriv ω₀ z₀) = (z₀ * deriv ω₀ z₀) * deriv q_R ζ₀ := by ring
        _ = ((k : ℂ) * ω₀ z₀) * deriv q_R ζ₀ := by rw [hjack]
        _ = (k : ℂ) * (ζ₀ * deriv q_R ζ₀) := by rw [hω₀_z₀]; ring
    rw [hmul, show ζ₀ * deriv q_R ζ₀ = h_R ζ₀ - q_R ζ₀ from eq_sub_of_add_eq' hq_R_ode]
    push_cast
    ring
  have hC_mem : p_r z₀ + z₀ * deriv p_r z₀ ∈ h_R '' Metric.ball 0 1 := hp_ode z₀ hz₀_cb
  rcases le_or_gt α 1 with hα1 | hα1
  · have hA_mem : q_R ζ₀ ∈ h_R '' Metric.ball 0 1 := by
      simpa [q_R, h_R] using dslope_extremalTwo_scaled_mem_image hα0 hα hR0 hR1 hζ₀_norm
    have hK_conv : Convex ℝ (h_R '' Metric.ball 0 1) :=
      convex_image_ball_one_sub_cpow_scaled hα0 hα1 hR0 hR1
    have hk_pos : 0 < k := lt_of_lt_of_le one_pos hk1
    have hcomb : h_R ζ₀ =
        ((1 - 1 / k : ℝ) • q_R ζ₀) + ((1 / k : ℝ) • (p_r z₀ + z₀ * deriv p_r z₀)) := by
      rw [hC_eq, Complex.real_smul, Complex.real_smul]
      push_cast
      have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
      field_simp [hkc]
      ring
    have hB_mem : h_R ζ₀ ∈ h_R '' Metric.ball 0 1 := by
      rw [hcomb]
      refine hK_conv hA_mem hC_mem ?_ ?_ (by ring)
      · have : 1 / k ≤ 1 := div_le_one_of_le₀ hk1 hk_pos.le
        linarith
      · exact div_nonneg one_pos.le hk_pos.le
    obtain ⟨w, hw_ball, hw_eq⟩ := hB_mem
    have hw_big : w ∈ Metric.ball (0 : ℂ) (1 / R) := Metric.ball_subset_ball h1_lt_R.le hw_ball
    have heq_w : w = ζ₀ := hh_R_inj hw_big hζ₀_big hw_eq
    rw [heq_w] at hw_ball
    rw [mem_ball_zero_iff, hζ₀_norm] at hw_ball
    exact lt_irrefl 1 hw_ball
  · obtain ⟨ζ₁, hζ₁_ball, hζ₁_eq⟩ := hC_mem
    have hdiff_eq : h_R ζ₁ - h_R ζ₀ = ((k - 1 : ℝ) : ℂ) * (h_R ζ₀ - q_R ζ₀) := by
      rw [hζ₁_eq, hC_eq]
      push_cast
      ring
    have hk_gt : 1 < k := by
      refine lt_of_le_of_ne hk1 fun hk_eq ↦ ?_
      have h0 : h_R ζ₁ = h_R ζ₀ := by
        have hsub0 : h_R ζ₁ - h_R ζ₀ = 0 := by rw [hdiff_eq, ← hk_eq]; simp
        exact sub_eq_zero.mp hsub0
      have hζ₁_big : ζ₁ ∈ Metric.ball (0 : ℂ) (1 / R) :=
        Metric.ball_subset_ball h1_lt_R.le hζ₁_ball
      have heq_ζ : ζ₁ = ζ₀ := hh_R_inj hζ₁_big hζ₀_big h0
      have hnorm1 : ‖ζ₁‖ < 1 := mem_ball_zero_iff.mp hζ₁_ball
      rw [heq_ζ, hζ₀_norm] at hnorm1
      exact lt_irrefl 1 hnorm1
    set p_exp : ℝ := α - 1
    have hp0 : 0 < p_exp := sub_pos.mpr hα1
    have hp1 : p_exp ≤ 1 := by dsimp [p_exp]; linarith
    set u : ℂ := 1 - (R : ℂ) * ζ₀
    set v : ℂ := 1 - (R : ℂ) * ζ₁
    have hu : u ∈ Metric.ball (1 : ℂ) 1 := by
      rw [mem_ball_iff_norm, show u - 1 = -((R : ℂ) * ζ₀) by dsimp [u]; ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hζ₀_norm, mul_one]
      exact hR1
    have hv : v ∈ Metric.ball (1 : ℂ) 1 := by
      rw [mem_ball_iff_norm, show v - 1 = -((R : ℂ) * ζ₁) by dsimp [v]; ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact (mul_lt_of_lt_one_right hR0 (mem_ball_zero_iff.mp hζ₁_ball)).trans hR1
    have hv_lt_u : ‖v - 1‖ < ‖u - 1‖ := by
      rw [show v - 1 = -((R : ℂ) * ζ₁) by dsimp [v]; ring,
        show u - 1 = -((R : ℂ) * ζ₀) by dsimp [u]; ring,
        norm_neg, norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR0.le, hζ₀_norm, mul_one]
      exact mul_lt_of_lt_one_right hR0 (mem_ball_zero_iff.mp hζ₁_ball)
    set N : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p_exp : ℂ)
    set D : ℂ := ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p_exp : ℂ)
    have hRζ₀ : (R : ℂ) * ζ₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        hζ₀_norm, mul_one]
      exact hR1
    have hN_id : h_R ζ₀ - q_R ζ₀ = (α : ℂ) * (u - 1) * N := by
      have hq_int : q_R ζ₀ = ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * ((R : ℂ) * ζ₀)) ^ (α : ℂ) :=
        dslope_extremalTwo_eq_integral hα0 hRζ₀
      have hw_eq : ∀ s : ℝ, 1 - (s : ℂ) * ((R : ℂ) * ζ₀) = (1 - (s : ℂ)) + (s : ℂ) * u :=
        fun s ↦ by dsimp [u]; ring
      have hderiv_ibp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ((1 - (s : ℂ)) + (s : ℂ) * u) ^ (α : ℂ))
            ((1 - (t : ℂ) * ((R : ℂ) * ζ₀)) ^ (α : ℂ) +
              (α : ℂ) * (u - 1) * ((t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p_exp : ℂ)))
            t := fun t ht ↦ by
        have ht_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
          simpa using (hasDerivAt_id' t).ofReal_comp
        have hpow := hasDerivAt_one_sub_real_mul_cpow hRζ₀ ht (α : ℂ)
        have hpow' : HasDerivAt (fun s : ℝ ↦ ((1 - (s : ℂ)) + (s : ℂ) * u) ^ (α : ℂ))
            (-(α : ℂ) * ((R : ℂ) * ζ₀) *
              ((1 - (t : ℂ)) + (t : ℂ) * u) ^ ((α : ℂ) - 1)) t := by
          simpa only [hw_eq] using hpow
        refine (ht_d.mul hpow').congr_deriv ?_
        have hRζ_u : -((R : ℂ) * ζ₀) = u - 1 := by dsimp [u]; ring
        have hp_c : (α : ℂ) - 1 = (p_exp : ℂ) := by push_cast [p_exp]; rfl
        rw [hp_c]
        calc
          1 * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (α : ℂ) +
              (t : ℂ) * (-(α : ℂ) * ((R : ℂ) * ζ₀) *
                ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p_exp : ℂ))
              = (1 - (t : ℂ) * ((R : ℂ) * ζ₀)) ^ (α : ℂ) +
                  (α : ℂ) * (-((R : ℂ) * ζ₀)) *
                    ((t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p_exp : ℂ)) := by
              rw [hw_eq t]; ring
          _ = (1 - (t : ℂ) * ((R : ℂ) * ζ₀)) ^ (α : ℂ) +
                (α : ℂ) * (u - 1) * ((t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p_exp : ℂ)) := by
              rw [hRζ_u]
      have hcont1 : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * ((R : ℂ) * ζ₀)) ^ (α : ℂ))
          (Set.Icc 0 1) := fun t ht ↦
        (hasDerivAt_one_sub_real_mul_cpow hRζ₀ ht (α : ℂ)).continuousAt.continuousWithinAt
      have hcont2 : ContinuousOn (fun t : ℝ ↦
          (α : ℂ) * (u - 1) * ((t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p_exp : ℂ)))
          (Set.Icc 0 1) := fun t ht ↦ by
        have hc := (hasDerivAt_one_sub_real_mul_cpow hRζ₀ ht (p_exp : ℂ)).continuousAt
        have hc' : ContinuousAt (fun s : ℝ ↦ ((1 - (s : ℂ)) + (s : ℂ) * u) ^ (p_exp : ℂ)) t := by
          simpa only [hw_eq] using hc
        exact (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.mul hc')).continuousWithinAt
      have hint1 := hcont1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have hint2 := hcont2.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun t ht ↦ (hderiv_ibp t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv_ibp t (Ioo_subset_Icc_self ht)) (hint1.add hint2)
      rw [intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul, ← hq_int] at hftc
      simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_self, sub_zero, zero_add, one_mul,
        zero_mul] at hftc
      have hu_eq : h_R ζ₀ = u ^ (α : ℂ) := rfl
      rw [← hu_eq] at hftc
      linear_combination -hftc
    have hD_id : h_R ζ₁ - h_R ζ₀ = (α : ℂ) * (v - u) * D := by
      have hγ_slit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ((1 - (t : ℂ)) * u + (t : ℂ) * v) ∈ Complex.slitPlane := fun t ht ↦ by
        have hmem : (1 - (t : ℂ)) * u + (t : ℂ) * v ∈ Metric.ball (1 : ℂ) 1 := by
          have hc := (convex_ball (1 : ℂ) 1) hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
          simpa only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] using hc
        have hre : 0 < ((1 - (t : ℂ)) * u + (t : ℂ) * v).re := by
          have hle := Complex.re_le_norm (1 - ((1 - (t : ℂ)) * u + (t : ℂ) * v))
          have h1 := mem_ball_iff_norm'.mp hmem
          simp only [Complex.sub_re, Complex.one_re] at hle
          linarith
        exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
      have hderiv_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ ((1 - (s : ℂ)) * u + (s : ℂ) * v) ^ (α : ℂ))
            ((α : ℂ) * (v - u) * ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p_exp : ℂ)) t :=
        fun t ht ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * u + (s : ℂ) * v) (v - u) t := by
            have hd := (((hasDerivAt_id' t).ofReal_comp.const_sub (1 : ℂ)).mul_const u).add
              ((hasDerivAt_id' t).ofReal_comp.mul_const v)
            exact hd.congr_deriv (by simp only [Complex.ofReal_one]; ring)
          have hcp := ((hasDerivAt_id ((1 - (t : ℂ)) * u + (t : ℂ) * v)).cpow_const
            (hγ_slit t ht) (c := (α : ℂ))).comp t hlin
          refine hcp.congr_deriv ?_
          have hp_c : (α : ℂ) - 1 = (p_exp : ℂ) := by push_cast [p_exp]; rfl
          rw [id_eq, hp_c]
          ring
      have hcont : ContinuousOn
          (fun t : ℝ ↦ (α : ℂ) * (v - u) * ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p_exp : ℂ))
          (Set.Icc 0 1) := fun t ht ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * u + (s : ℂ) * v) (v - u) t := by
          have hd := (((hasDerivAt_id' t).ofReal_comp.const_sub (1 : ℂ)).mul_const u).add
            ((hasDerivAt_id' t).ofReal_comp.mul_const v)
          exact hd.congr_deriv (by simp only [Complex.ofReal_one]; ring)
        have hcp := ((hasDerivAt_id ((1 - (t : ℂ)) * u + (t : ℂ) * v)).cpow_const
          (hγ_slit t ht) (c := (p_exp : ℂ))).comp t hlin
        exact (continuousAt_const.mul hcp.continuousAt).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun t ht ↦ (hderiv_γ t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv_γ t (Ioo_subset_Icc_self ht))
        (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      rw [intervalIntegral.integral_const_mul] at hftc
      simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_self, sub_zero, zero_mul,
        one_mul, zero_add, add_zero] at hftc
      exact hftc.symm
    rw [hD_id, hN_id] at hdiff_eq
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    have hrel : (v - u) * D = ((k - 1 : ℝ) : ℂ) * N * (u - 1) := by
      apply mul_left_cancel₀ hαc
      linear_combination hdiff_eq
    have hnorm_rel : D * (v - 1) = (D + ((k - 1 : ℝ) : ℂ) * N) * (u - 1) := by
      calc
        D * (v - 1) = (v - u) * D + D * (u - 1) := by ring
        _ = ((k - 1 : ℝ) : ℂ) * N * (u - 1) + D * (u - 1) := by rw [hrel]
        _ = (D + ((k - 1 : ℝ) : ℂ) * N) * (u - 1) := by ring
    have hray_pos : 0 < (N * star D).re :=
      re_ray_integrals_mul_conj_pos hp0 hp1 hu hv
    have hD_ne : D ≠ 0 := fun h0 ↦ by simp [h0] at hray_pos
    have hD_nsq_pos : 0 < Complex.normSq D := Complex.normSq_pos.mpr hD_ne
    have hsum_nsq_gt : Complex.normSq D < Complex.normSq (D + ((k - 1 : ℝ) : ℂ) * N) := by
      have hexp : Complex.normSq (D + ((k - 1 : ℝ) : ℂ) * N) =
          Complex.normSq D + 2 * (k - 1) * (N * star D).re +
            (k - 1) ^ 2 * Complex.normSq N := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hexp]
      have hk_sub : 0 < k - 1 := sub_pos.mpr hk_gt
      have hN_nsq : 0 ≤ Complex.normSq N := Complex.normSq_nonneg N
      nlinarith
    have hvu_nsq : Complex.normSq (v - 1) < Complex.normSq (u - 1) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      exact sq_lt_sq' (by linarith [norm_nonneg (v - 1), norm_nonneg (u - 1)]) hv_lt_u
    have hnsq_eq : Complex.normSq D * Complex.normSq (v - 1) =
        Complex.normSq (D + ((k - 1 : ℝ) : ℂ) * N) * Complex.normSq (u - 1) := by
      simpa only [map_mul] using congrArg Complex.normSq hnorm_rel
    have hlt_nsq : Complex.normSq D * Complex.normSq (v - 1) <
        Complex.normSq (D + ((k - 1 : ℝ) : ℂ) * N) * Complex.normSq (u - 1) := by
      calc
        Complex.normSq D * Complex.normSq (v - 1) <
            Complex.normSq D * Complex.normSq (u - 1) :=
          mul_lt_mul_of_pos_left hvu_nsq hD_nsq_pos
        _ ≤ Complex.normSq (D + ((k - 1 : ℝ) : ℂ) * N) * Complex.normSq (u - 1) :=
          mul_le_mul_of_nonneg_right hsum_nsq_gt.le (Complex.normSq_nonneg _)
    linarith

/-- **Lemma 2.2(c)** (`\label{lemma2.2c}`, `maing.tex:112`): for `f ∈ InClassGAlpha α` with
`α ≤ 2`, `dslope f 0` is subordinate to `dslope (extremalTwo α) 0` on `Metric.ball (0 : ℂ) 1`
(for `z ≠ 0`, `f(z)/z ≺ (1 - (1 - z)^{1 + α}) / (z (1 + α))`). -/
theorem isSubordinate_dslope_extremalTwo {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) :
    Complex.IsSubordinate (dslope f 0) (dslope (extremalTwo α) 0) := by
  have hα0 : 0 < α := hf.alpha_pos
  have hnorm_ext := (inClassGAlpha_extremalTwo hα0).isNormalizedAnalytic
  refine Complex.isSubordinate_of_injOn hf.isNormalizedAnalytic.differentiableOn_dslope
    hnorm_ext.differentiableOn_dslope (injOn_dslope_extremalTwo hα0 hα) ?_ ?_
  · rw [hf.isNormalizedAnalytic.dslope_zero, hnorm_ext.dslope_zero]
  · rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let r : ℝ := (2 * ‖z‖ + 1) / 3
    let R : ℝ := (‖z‖ + 2) / 3
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hrR : r < R := by dsimp [r, R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hzr : ‖z‖ < r := by dsimp [r]; linarith
    let w : ℂ := z / (r : ℂ)
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (div_le_one hr0).mpr hzr.le
    have hw_eq : (r : ℂ) * w = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr0.ne')
    have him := isSubordinate_dslope_extremalTwo_on_subdisk hα hf hr0 hrR hR1
    have hmem : dslope f 0 z ∈
        (fun u ↦ dslope (extremalTwo α) 0 ((R : ℂ) * u)) '' Metric.ball 0 1 :=
      him ⟨w, hw_cb, by simp only [hw_eq]⟩
    rcases hmem with ⟨u, hu, hu_eq⟩
    refine ⟨(R : ℂ) * u, ?_, hu_eq⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0.trans hrR).le]
    exact (mul_le_of_le_one_left (norm_nonneg u) hR1.le).trans_lt (mem_ball_zero_iff.mp hu)

/-- Away from `0`, `dslope (extremalTwo α) 0 z` evaluates to
`(1 - (1 - z) ^ (1 + (α : ℂ))) / ((1 + (α : ℂ)) * z)`. -/
theorem dslope_extremalTwo_of_ne_zero (α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    dslope (extremalTwo α) 0 z =
      (1 - (1 - z) ^ (1 + (α : ℂ))) / ((1 + (α : ℂ)) * z) := by
  rw [dslope_of_ne _ hz, slope_def_field, extremalTwo_apply, sub_zero,
    show extremalTwo α 0 = 0 by simp [extremalTwo_apply], sub_zero, div_div]

end Lemma22c

/-! ### 3. Disproof of unrestricted Lemma 2.2(c) at $\alpha = 100$ -/

section CounterexampleAlphaHundred

private noncomputable def ceAntideriv (z : ℂ) : ℂ :=
  -((1 / 3 : ℂ) * (1 - z) ^ 96 - (80 / 97 : ℂ) * (1 - z) ^ 97 +
    (40 / 49 : ℂ) * (1 - z) ^ 98 - (40 / 99 : ℂ) * (1 - z) ^ 99 +
    (1 / 10 : ℂ) * (1 - z) ^ 100 - (1 / 101 : ℂ) * (1 - z) ^ 101)

private noncomputable def ceFun (z : ℂ) : ℂ := ceAntideriv z - ceAntideriv 0

private lemma hasDerivAt_ceFun (z : ℂ) :
    HasDerivAt ceFun ((1 - z) ^ 95 * (1 + z) ^ 5) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  have h96 := (hsub.pow 96).const_mul (1 / 3 : ℂ)
  have h97 := (hsub.pow 97).const_mul (80 / 97 : ℂ)
  have h98 := (hsub.pow 98).const_mul (40 / 49 : ℂ)
  have h99 := (hsub.pow 99).const_mul (40 / 99 : ℂ)
  have h100 := (hsub.pow 100).const_mul (1 / 10 : ℂ)
  have h101 := (hsub.pow 101).const_mul (1 / 101 : ℂ)
  have hall := ((((h96.sub h97).add h98).sub h99).add h100).sub h101
  refine (hall.neg.sub_const (ceAntideriv 0)).congr_deriv ?_
  simp only [Nat.reduceSub]
  let P : ℂ := (1 - z) ^ 95
  have hP0 : (1 - z) ^ 95 = P := rfl
  have hP1 : (1 - z) ^ 96 = P * (1 - z) := by rw [← hP0, pow_succ]
  have hP2 : (1 - z) ^ 97 = P * (1 - z) ^ 2 := by rw [show (97 : ℕ) = 95 + 2 by norm_num, pow_add]
  have hP3 : (1 - z) ^ 98 = P * (1 - z) ^ 3 := by rw [show (98 : ℕ) = 95 + 3 by norm_num, pow_add]
  have hP4 : (1 - z) ^ 99 = P * (1 - z) ^ 4 := by rw [show (99 : ℕ) = 95 + 4 by norm_num, pow_add]
  have hP5 : (1 - z) ^ 100 = P * (1 - z) ^ 5 := by
    rw [show (100 : ℕ) = 95 + 5 by norm_num, pow_add]
  rw [hP0, hP1, hP2, hP3, hP4, hP5]
  ring

private lemma hasDerivAt_ceDeriv (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 95 * (1 + w) ^ 5)
      ((1 - z) ^ 94 * (1 + z) ^ 4 * (-90 - 100 * z)) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  have hadd : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id' z).const_add (1 : ℂ)
  refine ((hsub.pow 95).mul (hadd.pow 5)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.reduceSub]
  let P : ℂ := (1 - z) ^ 94
  let Q : ℂ := (1 + z) ^ 4
  have hP0 : (1 - z) ^ 94 = P := rfl
  have hP1 : (1 - z) ^ 95 = P * (1 - z) := by rw [← hP0, pow_succ]
  have hQ0 : (1 + z) ^ 4 = Q := rfl
  have hQ1 : (1 + z) ^ 5 = Q * (1 + z) := by rw [← hQ0, pow_succ]
  rw [hP0, hP1, hQ0, hQ1]
  ring

private lemma inClassGAlpha_ceFun : InClassGAlpha 100 ceFun := by
  have hdiff : DifferentiableOn ℂ ceFun (Metric.ball 0 1) := fun z _ ↦
    (hasDerivAt_ceFun z).differentiableAt.differentiableWithinAt
  have hd_eq : deriv ceFun = fun w : ℂ ↦ (1 - w) ^ 95 * (1 + w) ^ 5 :=
    funext fun w ↦ (hasDerivAt_ceFun w).deriv
  have h0 : ceFun 0 = 0 := sub_self _
  have hd0 : deriv ceFun 0 = 1 := by rw [hd_eq]; norm_num
  have hnorm : Complex.IsNormalizedAnalytic ceFun :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, h0, hd0⟩
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv ceFun z ≠ 0 := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 1 - z ≠ 0 := by rw [sub_ne_zero]; rintro rfl; simp at hz1
    have h1pz : 1 + z ≠ 0 := by
      intro h
      have hzeq : z = -1 := eq_neg_of_add_eq_zero_right h
      rw [hzeq, norm_neg, norm_one] at hz1
      exact lt_irrefl 1 hz1
    rw [hd_eq]
    exact mul_ne_zero (pow_ne_zero 95 h1z) (pow_ne_zero 5 h1pz)
  rw [inClassGAlpha_iff]
  refine ⟨hnorm, hd_ne, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := by rw [sub_ne_zero]; rintro rfl; simp at hz1
  have h1pz : 1 + z ≠ 0 := by
    intro h
    have hzeq : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [hzeq, norm_neg, norm_one] at hz1
    exact lt_irrefl 1 hz1
  have hd2 : deriv (deriv ceFun) z = (1 - z) ^ 94 * (1 + z) ^ 4 * (-90 - 100 * z) := by
    rw [hd_eq]
    exact (hasDerivAt_ceDeriv z).deriv
  rw [hd2, hd_eq]
  dsimp only
  let P : ℂ := (1 - z) ^ 94
  let Q : ℂ := (1 + z) ^ 4
  have hP_ne : P ≠ 0 := pow_ne_zero 94 h1z
  have hQ_ne : Q ≠ 0 := pow_ne_zero 4 h1pz
  have hP0 : (1 - z) ^ 94 = P := rfl
  have hP1 : (1 - z) ^ 95 = P * (1 - z) := by rw [← hP0, pow_succ]
  have hQ0 : (1 + z) ^ 4 = Q := rfl
  have hQ1 : (1 + z) ^ 5 = Q * (1 + z) := by rw [← hQ0, pow_succ]
  have hid : (1 : ℂ) + z * (P * Q * (-90 - 100 * z)) / (P * (1 - z) * (Q * (1 + z))) =
      1 - 95 * (z / (1 - z)) - 5 * ((-z) / (1 - (-z))) := by
    have h1pz' : 1 - -z ≠ 0 := by simpa only [sub_neg_eq_add] using h1pz
    field_simp [hP_ne, hQ_ne, h1z, h1pz']
    ring
  rw [hP0, hQ0, hP1, hQ1, hid]
  have hneg_z : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff, norm_neg] using hz1
  have hre1 := re_div_one_sub_gt_neg_half_ball hz
  have hre2 := re_div_one_sub_gt_neg_half_ball hneg_z
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  linarith

private lemma taylorCoeffZero_deriv_eq (F : ℂ → ℂ) (k : ℕ) :
    Complex.taylorCoeffZero (deriv F) k =
      ((k : ℂ) + 1) * Complex.taylorCoeffZero F (k + 1) := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ',
    Nat.factorial_succ]
  push_cast
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk0, hk1]

private lemma taylorCoeffZero_dslope_eq_deriv_div {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (k : ℕ) :
    Complex.taylorCoeffZero (dslope f 0) k =
      Complex.taylorCoeffZero (deriv f) k / ((k : ℂ) + 1) := by
  let q := dslope f 0
  have hq_an : AnalyticAt ℂ q 0 :=
    hf.differentiableOn_dslope.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have heq : f = fun z : ℂ ↦ (id z) * q z := funext hf.eq_mul_dslope
  have hmul : iteratedDeriv (k + 1) f 0 = ((k : ℂ) + 1) * iteratedDeriv k q 0 := by
    rw [heq]
    change iteratedDeriv (k + 1) (id * q) 0 = _
    rw [iteratedDeriv_mul analyticAt_id.contDiffAt hq_an.contDiffAt]
    rw [Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right]
    · intro i _ hi1
      have hid : iteratedDeriv i (id : ℂ → ℂ) 0 = 0 := by
        rcases i with _ | _ | i
        · simp
        · exact absurd rfl hi1
        · rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
          have hd1 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 :=
            funext fun _ ↦ deriv_const _ _
          rw [hd, hd1]
          simp
      rw [hid, mul_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hsucc : Complex.taylorCoeffZero q k = Complex.taylorCoeffZero f (k + 1) := by
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, hmul, Nat.factorial_succ]
    push_cast
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp [hk0, hk1]
  rw [hsucc, taylorCoeffZero_deriv_eq f k]
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk1]

private lemma taylorCoeffZero_dslope_ceFun :
    Complex.taylorCoeffZero (dslope ceFun 0) 0 = 1 ∧
      Complex.taylorCoeffZero (dslope ceFun 0) 1 = -45 ∧
      Complex.taylorCoeffZero (dslope ceFun 0) 2 = 4000 / 3 ∧
      Complex.taylorCoeffZero (dslope ceFun 0) 3 = -58515 / 2 := by
  let g0 : ℂ → ℂ := fun z ↦ (1 - z) ^ 95 * (1 + z) ^ 5
  let g1 : ℂ → ℂ := fun z ↦ (1 - z) ^ 94 * (1 + z) ^ 4 * (-90 - 100 * z)
  let g2 : ℂ → ℂ := fun z ↦ (1 - z) ^ 93 * (1 + z) ^ 3 * (8000 + 17820 * z + 9900 * z ^ 2)
  have hd_eq : deriv ceFun = g0 := funext fun z ↦ (hasDerivAt_ceFun z).deriv
  have hd_g0 : deriv g0 = g1 := funext fun z ↦ (hasDerivAt_ceDeriv z).deriv
  have hd_g1 : deriv g1 = g2 := funext fun z ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    have hadd : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id' z).const_add (1 : ℂ)
    have hlin : HasDerivAt (fun w : ℂ ↦ (-90 : ℂ) - 100 * w) (-100) z := by
      simpa using ((hasDerivAt_id' z).const_mul (100 : ℂ)).const_sub (-90 : ℂ)
    refine ((((hsub.pow 94).mul (hadd.pow 4)).mul hlin).congr_deriv ?_).deriv
    simp only [Pi.pow_apply, Pi.mul_apply, Nat.reduceSub]
    let P : ℂ := (1 - z) ^ 93
    let Q : ℂ := (1 + z) ^ 3
    have hP0 : (1 - z) ^ 93 = P := rfl
    have hP1 : (1 - z) ^ 94 = P * (1 - z) := by rw [← hP0, pow_succ]
    have hQ0 : (1 + z) ^ 3 = Q := rfl
    have hQ1 : (1 + z) ^ 4 = Q * (1 + z) := by rw [← hQ0, pow_succ]
    rw [hP0, hP1, hQ0, hQ1]
    ring
  have hd_g2_0 : deriv g2 0 = -702180 := by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_sub (1 : ℂ)
    have hadd : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_add (1 : ℂ)
    have hquad : HasDerivAt (fun w : ℂ ↦ (8000 : ℂ) + 17820 * w + 9900 * w ^ 2) 17820 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℂ)).const_mul (17820 : ℂ)).const_add (8000 : ℂ)
      have h2 := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (9900 : ℂ))
      exact (h1.add h2).congr_deriv (by norm_num)
    exact ((((hsub.pow 93).mul (hadd.pow 3)).mul hquad).congr_deriv (by norm_num)).deriv
  have hf := inClassGAlpha_ceFun.isNormalizedAnalytic
  have h0 : Complex.taylorCoeffZero (dslope ceFun 0) 0 = 1 := by
    rw [taylorCoeffZero_dslope_eq_deriv_div hf 0, Complex.taylorCoeffZero_zero, hd_eq]
    norm_num [g0]
  have h1 : Complex.taylorCoeffZero (dslope ceFun 0) 1 = -45 := by
    rw [taylorCoeffZero_dslope_eq_deriv_div hf 1, Complex.taylorCoeffZero_one, hd_eq, hd_g0]
    norm_num [g1]
  have h2 : Complex.taylorCoeffZero (dslope ceFun 0) 2 = 4000 / 3 := by
    rw [taylorCoeffZero_dslope_eq_deriv_div hf 2, Complex.taylorCoeffZero_two,
      iteratedDeriv_succ', iteratedDeriv_one, hd_eq, hd_g0, hd_g1]
    norm_num [g2]
  have h3 : Complex.taylorCoeffZero (dslope ceFun 0) 3 = -58515 / 2 := by
    rw [taylorCoeffZero_dslope_eq_deriv_div hf 3, Complex.taylorCoeffZero_three,
      iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, hd_eq, hd_g0, hd_g1, hd_g2_0]
    norm_num
  exact ⟨h0, h1, h2, h3⟩

private lemma taylorCoeffZero_dslope_extremalTwo_hundred :
    Complex.taylorCoeffZero (dslope (extremalTwo 100) 0) 0 = 1 ∧
      Complex.taylorCoeffZero (dslope (extremalTwo 100) 0) 1 = -50 ∧
      Complex.taylorCoeffZero (dslope (extremalTwo 100) 0) 2 = 1650 ∧
      Complex.taylorCoeffZero (dslope (extremalTwo 100) 0) 3 = -40425 := by
  let h0 : ℂ → ℂ := fun z ↦ (1 - z) ^ 100
  let h1 : ℂ → ℂ := fun z ↦ -100 * (1 - z) ^ 99
  let h2 : ℂ → ℂ := fun z ↦ 9900 * (1 - z) ^ 98
  have hev : deriv (extremalTwo 100) =ᶠ[𝓝 (0 : ℂ)] h0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    rw [deriv_extremalTwo (by norm_num : (100 : ℝ) ≠ -1) hz,
      show ((100 : ℝ) : ℂ) = ((100 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hd_h0 : deriv h0 = h1 := funext fun z ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    exact ((hsub.pow 100).congr_deriv (by ring)).deriv
  have hd_h1 : deriv h1 = h2 := funext fun z ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    exact (((hsub.pow 99).const_mul (-100 : ℂ)).congr_deriv (by ring)).deriv
  have hd_h2_0 : deriv h2 0 = -970200 := by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_sub (1 : ℂ)
    exact (((hsub.pow 98).const_mul (9900 : ℂ)).congr_deriv (by norm_num)).deriv
  have hf := (inClassGAlpha_extremalTwo (by norm_num : (0 : ℝ) < 100)).isNormalizedAnalytic
  have htc : ∀ k : ℕ, Complex.taylorCoeffZero (deriv (extremalTwo 100)) k =
      Complex.taylorCoeffZero h0 k := fun k ↦ by
    simp only [Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq k]
  have c0 : Complex.taylorCoeffZero (dslope (extremalTwo 100) 0) 0 = 1 := by
    rw [taylorCoeffZero_dslope_eq_deriv_div hf 0, htc 0, Complex.taylorCoeffZero_zero]
    norm_num [h0]
  have c1 : Complex.taylorCoeffZero (dslope (extremalTwo 100) 0) 1 = -50 := by
    rw [taylorCoeffZero_dslope_eq_deriv_div hf 1, htc 1, Complex.taylorCoeffZero_one, hd_h0]
    norm_num [h1]
  have c2 : Complex.taylorCoeffZero (dslope (extremalTwo 100) 0) 2 = 1650 := by
    rw [taylorCoeffZero_dslope_eq_deriv_div hf 2, htc 2, Complex.taylorCoeffZero_two,
      iteratedDeriv_succ', iteratedDeriv_one, hd_h0, hd_h1]
    norm_num [h2]
  have c3 : Complex.taylorCoeffZero (dslope (extremalTwo 100) 0) 3 = -40425 := by
    rw [taylorCoeffZero_dslope_eq_deriv_div hf 3, htc 3, Complex.taylorCoeffZero_three,
      iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, hd_h0, hd_h1, hd_h2_0]
    norm_num
  exact ⟨c0, c1, c2, c3⟩

private lemma taylorCoeffZero_comp_three {G ω : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) (hω : Complex.IsSchwarzMap ω) :
    Complex.taylorCoeffZero (G ∘ ω) 3 =
      Complex.taylorCoeffZero G 1 * Complex.taylorCoeffZero ω 3 +
        2 * Complex.taylorCoeffZero G 2 * Complex.taylorCoeffZero ω 1 *
          Complex.taylorCoeffZero ω 2 +
        Complex.taylorCoeffZero G 3 * (Complex.taylorCoeffZero ω 1) ^ 3 := by
  let D : ℂ → ℂ := deriv G ∘ ω
  let W : ℂ → ℂ := deriv ω
  have hG1 : DifferentiableOn ℂ (deriv G) (Metric.ball 0 1) := hG.deriv isOpen_ball
  have hω1 : DifferentiableOn ℂ W (Metric.ball 0 1) := hω.differentiableOn.deriv isOpen_ball
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) :=
    hG1.comp hω.differentiableOn hω.mapsTo
  have hD_an : AnalyticAt ℂ D 0 := hD_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hW_an : AnalyticAt ℂ W 0 := hω1.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hderiv_ev : deriv (G ∘ ω) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ D z * W z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hg_at := hG.differentiableAt (isOpen_ball.mem_nhds (hω.mapsTo hz))
    have hω_at := hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hg_at.hasDerivAt.comp z hω_at.hasDerivAt).deriv
  have h3_eq : iteratedDeriv 3 (G ∘ ω) 0 = iteratedDeriv 2 (D * W) 0 := by
    rw [iteratedDeriv_succ']
    exact hderiv_ev.iteratedDeriv_eq 2
  rw [Complex.taylorCoeffZero_three, h3_eq,
    iteratedDeriv_mul hD_an.contDiffAt hW_an.contDiffAt,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  obtain ⟨hc0, hc1, hc2⟩ := Complex.taylorCoeffZero_comp_zero_one_two hG1 hω
  have hD0 : D 0 = Complex.taylorCoeffZero G 1 := by
    simp [D, hω.map_zero, Complex.taylorCoeffZero_one]
  have hD1 : iteratedDeriv 1 D 0 =
      2 * Complex.taylorCoeffZero G 2 * Complex.taylorCoeffZero ω 1 := by
    rw [iteratedDeriv_one, ← Complex.taylorCoeffZero_one D, hc1, taylorCoeffZero_deriv_eq G 1]
    norm_num
  have hD2 : iteratedDeriv 2 D 0 =
      4 * Complex.taylorCoeffZero G 2 * Complex.taylorCoeffZero ω 2 +
        6 * Complex.taylorCoeffZero G 3 * (Complex.taylorCoeffZero ω 1) ^ 2 := by
    have h2 : iteratedDeriv 2 D 0 = 2 * Complex.taylorCoeffZero D 2 := by
      rw [Complex.taylorCoeffZero_two]; ring
    rw [h2, hc2, taylorCoeffZero_deriv_eq G 1, taylorCoeffZero_deriv_eq G 2]
    norm_num
    ring
  have hW0 : W 0 = Complex.taylorCoeffZero ω 1 := by simp [W, Complex.taylorCoeffZero_one]
  have hW1 : iteratedDeriv 1 W 0 = 2 * Complex.taylorCoeffZero ω 2 := by
    rw [iteratedDeriv_one, ← Complex.taylorCoeffZero_one W,
      show W = deriv ω from rfl, taylorCoeffZero_deriv_eq ω 1]
    norm_num
  have hW2 : iteratedDeriv 2 W 0 = 6 * Complex.taylorCoeffZero ω 3 := by
    have h2 : iteratedDeriv 2 W 0 = 2 * Complex.taylorCoeffZero W 2 := by
      rw [Complex.taylorCoeffZero_two]; ring
    rw [h2, show W = deriv ω from rfl, taylorCoeffZero_deriv_eq ω 2]
    norm_num
    ring
  have hD0' : iteratedDeriv 0 D 0 = D 0 := congrFun iteratedDeriv_zero 0
  have hW0' : iteratedDeriv 0 W 0 = W 0 := congrFun iteratedDeriv_zero 0
  rw [hD0', hW0', hD0, hD1, hD2, hW0, hW1, hW2]
  norm_num
  ring

private lemma not_isSubordinate_dslope_extremalTwo_ceFun :
    ¬ Complex.IsSubordinate (dslope ceFun 0) (dslope (extremalTwo 100) 0) := by
  intro hsub
  let q := dslope ceFun 0
  let Q := dslope (extremalTwo 100) 0
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    (inClassGAlpha_extremalTwo
      (by norm_num : (0 : ℝ) < 100)).isNormalizedAnalytic.differentiableOn_dslope
  obtain ⟨ω, hω, heq, _, htc1, htc2⟩ := hsub.exists_isSchwarzMap_taylorCoeffZero hQ_diff
  have htc3 : Complex.taylorCoeffZero q 3 = Complex.taylorCoeffZero (Q ∘ ω) 3 :=
    Complex.taylorCoeffZero_congr_ball heq 3
  rw [taylorCoeffZero_comp_three hQ_diff hω] at htc3
  obtain ⟨_, hq1, hq2, hq3⟩ := taylorCoeffZero_dslope_ceFun
  obtain ⟨_, hQ1, hQ2, hQ3⟩ := taylorCoeffZero_dslope_extremalTwo_hundred
  rw [hq1, hQ1] at htc1
  rw [hq2, hQ1, hQ2] at htc2
  rw [hq3, hQ1, hQ2, hQ3] at htc3
  have hω1 : Complex.taylorCoeffZero ω 1 = 9 / 10 := by linear_combination htc1 / 50
  have hω2 : Complex.taylorCoeffZero ω 2 = 19 / 300 := by
    rw [hω1] at htc2
    linear_combination htc2 / 50
  have hω3 : Complex.taylorCoeffZero ω 3 = -969 / 2000 := by
    rw [hω1, hω2] at htc3
    linear_combination htc3 / 50
  have hsub_id : Complex.IsSubordinate ω id :=
    Complex.isSubordinate_iff.mpr ⟨ω, hω, fun _ _ ↦ rfl⟩
  have hrog := hsub_id.sum_Icc_norm_taylorCoeffZero_sq_le hω.differentiableOn
    differentiableOn_id 3
  have hsum_ω : (∑ k ∈ Finset.Icc 1 3, ‖Complex.taylorCoeffZero ω k‖ ^ 2) =
      37755049 / 36000000 := by
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hω1, hω2, hω3]
    norm_num
  have hsum_id : (∑ k ∈ Finset.Icc 1 3, ‖Complex.taylorCoeffZero id k‖ ^ 2) = 1 := by
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    have hid2 : Complex.taylorCoeffZero id 2 = 0 := by
      rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ', iteratedDeriv_one,
        show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext deriv_id, deriv_const]
      simp
    have hid3 : Complex.taylorCoeffZero id 3 = 0 := by
      rw [Complex.taylorCoeffZero_three, iteratedDeriv_succ', iteratedDeriv_succ',
        iteratedDeriv_one, show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext deriv_id]
      simp [show deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 from funext (fun _ ↦ deriv_const _ _)]
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Complex.taylorCoeffZero_one, deriv_id, hid2, hid3]
    norm_num
  rw [hsum_ω, hsum_id] at hrog
  norm_num at hrog

/-- Explicit counterexample at `α = 100` (`f'(z) = (1 - z)^95 * (1 + z)^5`) disproving the
unrestricted statement of Lemma 2.2(c) (`\label{lemma2.2c}`, `maing.tex:112`). -/
theorem not_isSubordinate_dslope_extremalTwo_hundred :
    ∃ f : ℂ → ℂ, InClassGAlpha 100 f ∧
      ¬ Complex.IsSubordinate (dslope f 0) (dslope (extremalTwo 100) 0) :=
  ⟨ceFun, inClassGAlpha_ceFun, not_isSubordinate_dslope_extremalTwo_ceFun⟩

/-- Refutation of the unrestricted statement of Lemma 2.2(c) (`\label{lemma2.2c}`,
`maing.tex:112`) without an upper parameter bound on `α`. -/
theorem not_isSubordinate_dslope_extremalTwo_unrestricted :
    ∃ (α : ℝ) (f : ℂ → ℂ), InClassGAlpha α f ∧
      ¬ Complex.IsSubordinate (dslope f 0) (dslope (extremalTwo α) 0) :=
  ⟨100, not_isSubordinate_dslope_extremalTwo_hundred⟩

end CounterexampleAlphaHundred

end Papers.arxiv_2406_13328
