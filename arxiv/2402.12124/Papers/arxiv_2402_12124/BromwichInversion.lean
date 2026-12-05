module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Brownian oscillator with
   time-dependent strength: a delta function protocol", arXiv:2402.12124 (v1),
   https://arxiv.org/abs/2402.12124v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12124.BromwichAndHankel

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bromwich Contour Inversion Theorem (Eqs. A7–A13, Fig. 4 of `arXiv:2402.12124v1`)

Full contour deformation and limiting proof of the Bromwich inversion formula Eq. (A7) for the
dimensionless work probability density $f(w)$ along any vertical line $\mathrm{Re}(s) = \gamma \in
(t_1, t_2)$ inside the bilateral Laplace convergence strip:
$$f(w) = \frac{1}{2\pi i} \lim_{R \to \infty} \int_{\gamma - i R}^{\gamma + i R}
\frac{e^{s w}\,ds}{|\alpha|\sqrt{(s - t_1)(t_2 - s)}} \qquad (\alpha \ne 0,\; w \ne 0).$$

## Main declarations

- `bromwich_gamma_contour_eq`: exact Cauchy–Goursat contour identity connecting the vertical
  Bromwich segment $\gamma + i y$ ($y \in [-R, R]$) to the $t_1$-keyhole contour across
  $(-\infty, t_1]$ (Eqs. A8–A9, Fig. 4).
- `bromwich_gamma_cut_cutoff_eq`: $\delta \to 0^+$ branch-cut limit for fixed inner radius $r$ and
  outer radius $R$.
- `bromwich_inversion_pos`: $R \to \infty$ and $r \to 0^+$ proof of Eq. (A7) for $w > 0$ via the
  Hankel representation Eq. (A11).
- `bromwich_right_gamma_contour_eq`: symmetric right-half-plane Cauchy–Goursat contour identity
  connecting $\mathrm{Re}(s) = \gamma$ to the $t_2$-keyhole contour across $[t_2, \infty)$.
- `bromwich_inversion_neg`: proof of Eq. (A7) for $w < 0$ via $s \mapsto 1 - s$ symmetry and the
  right-half-plane branch cut (Eq. A12).
- `bromwich_inversion`, `bromwich_inversion_real`: unified Eq. (A7) Bromwich inversion theorem
  for all $\alpha \ne 0$, $w \ne 0$, and $\gamma \in (t_1, t_2)$.

## Source correspondence

- Appendix (`main.tex` lines 1010–1073, `figure4.eps`): Eqs. (`w7`)–(`w9`) [Eqs. A7–A9],
  (`w_positive`) [Eq. A11], (`w_negative`) [Eq. A12], and Eq. (A13).
-/

namespace Papers.arxiv_2402_12124

open Filter MeasureTheory Set
open scoped Topology

public section

private noncomputable def arcIntegrand (α w c r θ : ℝ) : ℂ :=
  bromwichIntegrand α w (c + r * Complex.exp (Complex.I * θ)) *
    (r * Complex.I * Complex.exp (Complex.I * θ))

private noncomputable def realHankelCut (α w ρ : ℝ) : ℝ :=
  (1 / (Real.pi * |α|)) * Real.exp (bromwichLowerRoot α * w) *
    (Real.exp (-ρ * w) / Real.sqrt (ρ * (deltaParam α + ρ)))

private lemma inv_two_pi_I_mul_I :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I = 1 / (2 * (Real.pi : ℂ)) := by
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.I_ne_zero]

private lemma exp_pi_div_two_mul_I :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_neg_pi_div_two_mul_I :
    Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_neg_pi_mul_I :
    Complex.exp ((-Real.pi : ℂ) * Complex.I) = -1 := by
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

private lemma continuous_bromwichIntegrand_vert {α w γ : ℝ} (hα : α ≠ 0)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α)) :
    Continuous (fun y : ℝ ↦ bromwichIntegrand α w (γ + (y : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  have hs : ¬(((γ : ℂ) + (y : ℂ) * Complex.I).im = 0 ∧
      (((γ : ℂ) + (y : ℂ) * Complex.I).re ≤ bromwichLowerRoot α ∨
        bromwichUpperRoot α ≤ ((γ : ℂ) + (y : ℂ) * Complex.I).re)) := by
    rintro ⟨_, hle | hge⟩
    · simp at hle; linarith [hγ.1]
    · simp at hge; linarith [hγ.2]
  have hd : DifferentiableAt ℂ (bromwichIntegrand α w) ((γ : ℂ) + (y : ℂ) * Complex.I) :=
    differentiableAt_bromwichIntegrand hα hs
  have hmap : Continuous (fun u : ℝ ↦ (γ : ℂ) + (u : ℂ) * Complex.I) := by fun_prop
  exact hd.continuousAt.comp_of_eq (hmap.continuousAt (x := y)) rfl

private lemma tendsto_intervalIntegral_sub_right {a b C : ℝ} (hab : a < b) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Ioo a b)) (hC : ∀ θ ∈ Ioo a b, ‖g θ‖ ≤ C) :
    IntervalIntegrable g volume a b ∧
      Tendsto (fun δ : ℝ ↦ ∫ θ in a..(b - δ), g θ) (nhdsWithin 0 (Ioi 0))
        (nhds (∫ θ in a..b, g θ)) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hg_meas : AEStronglyMeasurable g μ := hg.aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ᵐ θ ∂μ, ‖g θ‖ ≤ max C 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact (hC θ hθ).trans (le_max_left C 0)
  have hg_int : Integrable g μ := (integrable_const (max C 0)).mono' hg_meas hbound
  have hg_ioc : IntegrableOn g (Ioc a b) := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hg_ii : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hg_ioc
  refine ⟨hg_ii, ?_⟩
  let F : ℝ → ℝ → ℂ := fun δ θ ↦ (Ioo a (b - δ)).indicator g θ
  have hF_meas : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), AEStronglyMeasurable (F δ) μ :=
    Eventually.of_forall fun δ ↦ hg_meas.indicator measurableSet_Ioo
  have hF_bound : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ θ ∂μ, ‖F δ θ‖ ≤ max C 0 := by
    refine Eventually.of_forall fun δ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact (norm_indicator_le_norm_self g θ).trans ((hC θ hθ).trans (le_max_left C 0))
  have hF_lim : ∀ᵐ θ ∂μ, Tendsto (fun δ ↦ F δ θ) (nhdsWithin 0 (Ioi 0)) (nhds (g θ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hθ.2)] with δ hδ
    have hmem : θ ∈ Ioo a (b - δ) := ⟨hθ.1, by linarith [hδ.2]⟩
    simp [F, indicator_of_mem hmem]
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0)
    hF_meas hF_bound (integrable_const (max C 0)) hF_lim
  have heq_target : (∫ θ in Ioo a b, g θ) = ∫ θ in a..b, g θ := by
    rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hab.le]
  rw [heq_target] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with δ hδ
  have hsub : Ioo a (b - δ) ⊆ Ioo a b := Ioo_subset_Ioo_right (by linarith [hδ.1])
  calc ∫ θ in Ioo a b, F δ θ
    _ = ∫ θ in Ioo a b ∩ Ioo a (b - δ), g θ := setIntegral_indicator measurableSet_Ioo
    _ = ∫ θ in Ioo a (b - δ), g θ := by rw [inter_eq_right.mpr hsub]
    _ = ∫ θ in Ioc a (b - δ), g θ := integral_Ioc_eq_integral_Ioo.symm
    _ = ∫ θ in a..(b - δ), g θ := (intervalIntegral.integral_of_le (by linarith [hδ.2])).symm

private lemma tendsto_intervalIntegral_add_left {a b C : ℝ} (hab : a < b) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Ioo a b)) (hC : ∀ θ ∈ Ioo a b, ‖g θ‖ ≤ C) :
    IntervalIntegrable g volume a b ∧
      Tendsto (fun δ : ℝ ↦ ∫ θ in (a + δ)..b, g θ) (nhdsWithin 0 (Ioi 0))
        (nhds (∫ θ in a..b, g θ)) := by
  let g' : ℝ → ℂ := fun θ ↦ g (a + b - θ)
  have hg' : ContinuousOn g' (Ioo a b) := by
    refine hg.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro θ hθ; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hC' : ∀ θ ∈ Ioo a b, ‖g' θ‖ ≤ C := fun θ hθ ↦
    hC (a + b - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  obtain ⟨hg'_ii, hlim⟩ := tendsto_intervalIntegral_sub_right hab g' hg' hC'
  have hii : IntervalIntegrable g volume a b := by
    have hcomp := hg'_ii.comp_sub_left (a + b)
    simpa [g', sub_sub_cancel] using hcomp.symm
  refine ⟨hii, ?_⟩
  have htarget : ∫ θ in a..b, g' θ = ∫ θ in a..b, g θ := by
    have h := intervalIntegral.integral_comp_sub_left g (a + b) (a := a) (b := b)
    rw [add_sub_cancel_right, add_sub_cancel_left] at h
    exact h
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with δ hδ
  have h := intervalIntegral.integral_comp_sub_left g (a + b) (a := a) (b := b - δ)
  rw [add_sub_cancel_left, show a + b - (b - δ) = a + δ by ring] at h
  exact h

private lemma arcIntegrand_continuousOn_upper {α w ρ : ℝ} (hα : α ≠ 0) (hρ : 0 < ρ) :
    ContinuousOn (arcIntegrand α w (bromwichLowerRoot α) ρ) (Ioo (Real.pi / 2) Real.pi) := by
  intro θ hθ
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) hθ.2).ne'
  have hs_im : ((bromwichLowerRoot α : ℂ) + ρ * Complex.exp (Complex.I * θ)).im ≠ 0 := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add]
    exact mul_ne_zero hρ.ne' hsin
  have hd1 := differentiableAt_bromwichIntegrand (w := w) hα (fun h ↦ hs_im h.1)
  have hmap : Continuous (fun t : ℝ ↦
      (bromwichLowerRoot α : ℂ) + ρ * Complex.exp (Complex.I * t)) := by fun_prop
  have hfac : Continuous (fun t : ℝ ↦ (ρ : ℂ) * Complex.I * Complex.exp (Complex.I * t)) := by
    fun_prop
  exact ((hd1.continuousAt.comp_of_eq (hmap.continuousAt (x := θ)) rfl).mul
    (hfac.continuousAt (x := θ))).continuousWithinAt

private lemma arcIntegrand_continuousOn_lower {α w ρ : ℝ} (hα : α ≠ 0) (hρ : 0 < ρ) :
    ContinuousOn (arcIntegrand α w (bromwichLowerRoot α) ρ) (Ioo (-Real.pi) (-Real.pi / 2)) := by
  intro θ hθ
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2, Real.pi_pos]) hθ.1).ne
  have hs_im : ((bromwichLowerRoot α : ℂ) + ρ * Complex.exp (Complex.I * θ)).im ≠ 0 := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add]
    exact mul_ne_zero hρ.ne' hsin
  have hd1 := differentiableAt_bromwichIntegrand (w := w) hα (fun h ↦ hs_im h.1)
  have hmap : Continuous (fun t : ℝ ↦
      (bromwichLowerRoot α : ℂ) + ρ * Complex.exp (Complex.I * t)) := by fun_prop
  have hfac : Continuous (fun t : ℝ ↦ (ρ : ℂ) * Complex.I * Complex.exp (Complex.I * t)) := by
    fun_prop
  exact ((hd1.continuousAt.comp_of_eq (hmap.continuousAt (x := θ)) rfl).mul
    (hfac.continuousAt (x := θ))).continuousWithinAt

private lemma norm_arcIntegrand_le {α w ρ : ℝ} (hα : α ≠ 0) (hρ : 0 < ρ)
    (hne : ρ ≠ deltaParam α) (θ : ℝ) :
    ‖arcIntegrand α w (bromwichLowerRoot α) ρ θ‖ ≤
      Real.exp ((|bromwichLowerRoot α| + ρ) * |w|) /
        (|α| * Real.sqrt (ρ * |deltaParam α - ρ|)) * ρ := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  set s : ℂ := t₁ + ρ * Complex.exp (Complex.I * θ)
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hΔ_pos : 0 < Δ := deltaParam_pos α
  have hunit : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hs1 : ‖s - t₁‖ = ρ := by
    have : s - t₁ = (ρ : ℂ) * Complex.exp (Complex.I * θ) := by dsimp [s]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hunit, mul_one]
  have ht2s : |Δ - ρ| ≤ ‖t₂ - s‖ := by
    have ht₂₁ : t₂ - t₁ = Δ := bromwichUpperRoot_sub_lowerRoot α
    have hdiff : (t₂ : ℂ) - s = (Δ : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * θ) := by
      dsimp [s]; rw [← ht₂₁]; push_cast; ring
    have hrev := abs_norm_sub_norm_le (Δ : ℂ) ((ρ : ℂ) * Complex.exp (Complex.I * θ))
    rwa [← hdiff, Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, hunit, mul_one] at hrev
  have hcpow_norm : Real.sqrt (ρ * |Δ - ρ|) ≤
      ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ := by
    have h1 : ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ =
        Real.sqrt ‖(s - t₁) * (t₂ - s)‖ := by
      rw [Complex.cpow_eq_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_real, Real.sqrt_eq_rpow]
    rw [h1, norm_mul, hs1]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht2s hρ.le)
  have hexp_norm : ‖Complex.exp (s * w)‖ ≤ Real.exp ((|t₁| + ρ) * |w|) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hs_re : s.re = t₁ + ρ * Real.cos θ := by
      dsimp [s]; simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hre : (s * (w : ℂ)).re = (t₁ + ρ * Real.cos θ) * w := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hs_re]
    rw [hre]
    have habs : |(t₁ + ρ * Real.cos θ) * w| ≤ (|t₁| + ρ) * |w| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg w)
      exact (abs_add_le t₁ (ρ * Real.cos θ)).trans (by
        rw [abs_mul, abs_of_pos hρ]
        linarith [mul_le_of_le_one_right hρ.le (Real.abs_cos_le_one θ)])
    exact (le_abs_self _).trans habs
  have hfac : ‖(ρ : ℂ) * Complex.I * Complex.exp (Complex.I * θ)‖ = ρ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_I,
      hunit, mul_one, mul_one]
  dsimp [arcIntegrand]; rw [bromwichIntegrand_def, norm_mul, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_abs, hfac]
  have hden_pos : 0 < |α| * Real.sqrt (ρ * |Δ - ρ|) :=
    mul_pos hα_pos (Real.sqrt_pos.mpr (mul_pos hρ (abs_pos.mpr (sub_ne_zero.mpr hne.symm))))
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (Real.exp_nonneg _) hexp_norm hden_pos
      (mul_le_mul_of_nonneg_left hcpow_norm hα_pos.le)) hρ.le

private lemma intervalIntegrable_bromwich_ray {α w r R θ : ℝ} (hα : α ≠ 0) (hr : 0 < r)
    (hrR : r ≤ R) (hsin : Real.sin θ ≠ 0) :
    IntervalIntegrable
      (fun ρ : ℝ ↦
        bromwichIntegrand α w
            (bromwichLowerRoot α + ρ * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp ((θ : ℂ) * Complex.I))
      volume r R := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hrR]
  intro ρ hρ
  have hρ_pos : 0 < ρ := hr.trans_le hρ.1
  have hs_im : ((bromwichLowerRoot α : ℂ) + ρ * Complex.exp ((θ : ℂ) * Complex.I)).im ≠ 0 := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add]
    exact mul_ne_zero hρ_pos.ne' hsin
  have hd1 := differentiableAt_bromwichIntegrand (w := w) hα (fun h ↦ hs_im h.1)
  have hmap : Continuous (fun u : ℝ ↦
      (bromwichLowerRoot α : ℂ) + u * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
  exact ((hd1.continuousAt.comp_of_eq (hmap.continuousAt (x := ρ)) rfl).mul_const
    _).continuousWithinAt

private lemma intervalIntegrable_bromwich_horiz {α w a b c : ℝ} (hα : α ≠ 0) (hc : c ≠ 0) :
    IntervalIntegrable
      (fun x : ℝ ↦ bromwichIntegrand α w (x + (c : ℂ) * Complex.I)) volume a b := by
  refine Continuous.intervalIntegrable ?_ a b
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hs_im : ((x : ℂ) + (c : ℂ) * Complex.I).im ≠ 0 := by simp [hc]
  have hd1 := differentiableAt_bromwichIntegrand (w := w) hα (fun h ↦ hs_im h.1)
  have hmap : Continuous (fun u : ℝ ↦ (u : ℂ) + (c : ℂ) * Complex.I) := by fun_prop
  exact hd1.continuousAt.comp_of_eq (hmap.continuousAt (x := x)) rfl

/-- **Exact Bromwich–Hankel contour identity** (Eqs. A8–A9, Fig. 4): for $\alpha \ne 0$,
$\gamma \in (t_1, t_2)$, $0 < r \le R$, and $0 < \delta < \pi / 2$, applying Cauchy–Goursat to
the two strip rectangles $[t_1, \gamma] \times [r, R]$ and $[t_1, \gamma] \times [-R, -r]$ together
with the $t_1$-keyhole sectors expresses the vertical Bromwich integral along $\mathrm{Re}(s) =
\gamma$ in terms of the tilted branch-cut rays and boundary error arcs. -/
theorem bromwich_gamma_contour_eq {α w γ r R δ : ℝ} (hα : α ≠ 0)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α))
    (hr : 0 < r) (hrR : r ≤ R) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    let t₁ := bromwichLowerRoot α
    (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I) =
      -(1 / (2 * Real.pi * Complex.I)) * (∫ ρ : ℝ in r..R,
          (bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
              Complex.exp ((-Real.pi + δ) * Complex.I) -
            bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
              Complex.exp ((Real.pi - δ) * Complex.I))) +
        (1 / (2 * Real.pi : ℂ)) *
          (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I)) +
        (1 / (2 * Real.pi * Complex.I)) *
          (((∫ θ in (Real.pi / 2)..(Real.pi - δ),
                bromwichIntegrand α w (t₁ + r * Complex.exp (Complex.I * θ)) *
                  (r * Complex.I * Complex.exp (Complex.I * θ))) +
            (∫ θ in (-Real.pi + δ)..(-Real.pi / 2),
                bromwichIntegrand α w (t₁ + r * Complex.exp (Complex.I * θ)) *
                  (r * Complex.I * Complex.exp (Complex.I * θ)))) -
           ((∫ θ in (Real.pi / 2)..(Real.pi - δ),
                bromwichIntegrand α w (t₁ + R * Complex.exp (Complex.I * θ)) *
                  (R * Complex.I * Complex.exp (Complex.I * θ))) +
            (∫ θ in (-Real.pi + δ)..(-Real.pi / 2),
                bromwichIntegrand α w (t₁ + R * Complex.exp (Complex.I * θ)) *
                  (R * Complex.I * Complex.exp (Complex.I * θ)))) +
           ((∫ x in t₁..γ, bromwichIntegrand α w (x + R * Complex.I) -
               bromwichIntegrand α w (x - R * Complex.I)) -
            (∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
               bromwichIntegrand α w (x - r * Complex.I)))) := by
  intro t₁
  have hR : 0 < R := hr.trans_le hrR
  have hkey := bromwich_keyhole_contour_integral_eq_zero (w := w) hα hr hrR hδ0 hδ
  dsimp only at hkey
  change ((∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) *
            Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) -
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
            Complex.exp ((Real.pi - δ) * Complex.I)) +
      Complex.I • (∫ θ : ℝ in (Real.pi / 2)..(Real.pi - δ),
          bromwichIntegrand α w (t₁ + R * Complex.exp (θ * Complex.I)) *
            (R * Complex.exp (θ * Complex.I))) -
      Complex.I • (∫ θ : ℝ in (Real.pi / 2)..(Real.pi - δ),
          bromwichIntegrand α w (t₁ + r * Complex.exp (θ * Complex.I)) *
            (r * Complex.exp (θ * Complex.I)))) +
    ((∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
            Complex.exp ((-Real.pi + δ) * Complex.I)) -
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)) *
            Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)) +
      Complex.I • (∫ θ : ℝ in (-Real.pi + δ)..(-Real.pi / 2),
          bromwichIntegrand α w (t₁ + R * Complex.exp (θ * Complex.I)) *
            (R * Complex.exp (θ * Complex.I))) -
      Complex.I • (∫ θ : ℝ in (-Real.pi + δ)..(-Real.pi / 2),
          bromwichIntegrand α w (t₁ + r * Complex.exp (θ * Complex.I)) *
            (r * Complex.exp (θ * Complex.I)))) = 0 at hkey
  have hrect_u := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (bromwichIntegrand α w) ⟨t₁, r⟩ ⟨γ, R⟩ fun z hz ↦ by
    have him : z.im ∈ Icc r R := by simpa [uIcc_of_le hrR] using hz.2
    have hne : z.im ≠ 0 := (hr.trans_le him.1).ne'
    exact (differentiableAt_bromwichIntegrand hα fun h ↦ hne h.1).differentiableWithinAt
  have hrect_l := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (bromwichIntegrand α w) ⟨t₁, -R⟩ ⟨γ, -r⟩ fun z hz ↦ by
    have him : z.im ∈ Icc (-R) (-r) := by simpa [uIcc_of_le (by linarith : -R ≤ -r)] using hz.2
    have hne : z.im ≠ 0 := (lt_of_le_of_lt him.2 (neg_lt_zero.mpr hr)).ne
    exact (differentiableAt_bromwichIntegrand hα fun h ↦ hne h.1).differentiableWithinAt
  dsimp only at hrect_u hrect_l
  have hneg_R : (∫ x in t₁..γ, bromwichIntegrand α w (x + ((-R : ℝ) : ℂ) * Complex.I)) =
      ∫ x in t₁..γ, bromwichIntegrand α w (x - R * Complex.I) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have hneg_r : (∫ x in t₁..γ, bromwichIntegrand α w (x + ((-r : ℝ) : ℂ) * Complex.I)) =
      ∫ x in t₁..γ, bromwichIntegrand α w (x - r * Complex.I) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  rw [hneg_R, hneg_r] at hrect_l
  have ht1_u : (∫ ρ : ℝ in r..R,
        bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) *
          Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) =
      Complex.I * ∫ y : ℝ in r..R, bromwichIntegrand α w (t₁ + y * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    rw [exp_pi_div_two_mul_I]; ring
  have ht1_l : -(∫ ρ : ℝ in r..R,
        bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)) *
          Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)) =
      Complex.I * ∫ y : ℝ in (-R)..(-r), bromwichIntegrand α w (t₁ + y * Complex.I) := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun y : ℝ ↦ bromwichIntegrand α w (t₁ + y * Complex.I)) (a := r) (b := R)
    rw [← hneg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    have harg : (t₁ : ℂ) + (ρ : ℂ) * (-Complex.I) =
        (t₁ : ℂ) + ((-ρ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [exp_neg_pi_div_two_mul_I, harg]; ring
  have harc_rew : ∀ (ρ a b : ℝ),
      Complex.I * (∫ θ : ℝ in a..b,
        bromwichIntegrand α w (t₁ + ρ * Complex.exp (θ * Complex.I)) *
          (ρ * Complex.exp (θ * Complex.I))) =
      ∫ θ in a..b, arcIntegrand α w t₁ ρ θ := fun ρ a b ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [arcIntegrand]; rw [mul_comm Complex.I (θ : ℂ)]; ring
  have hsin_u : Real.sin (Real.pi - δ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)).ne'
  have hsin_l : Real.sin (-Real.pi + δ) ≠ 0 :=
    (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) (by linarith)).ne
  have hray_u := intervalIntegrable_bromwich_ray (w := w) hα hr hrR hsin_u
  have hray_l := intervalIntegrable_bromwich_ray (w := w) hα hr hrR hsin_l
  simp only [Complex.ofReal_sub] at hray_u
  simp only [Complex.ofReal_add, Complex.ofReal_neg] at hray_l
  have hjump_eq : (∫ ρ : ℝ in r..R,
        bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
          Complex.exp ((-Real.pi + δ) * Complex.I)) -
      (∫ ρ : ℝ in r..R,
        bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
          Complex.exp ((Real.pi - δ) * Complex.I)) =
      ∫ ρ : ℝ in r..R,
        (bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
            Complex.exp ((-Real.pi + δ) * Complex.I) -
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
            Complex.exp ((Real.pi - δ) * Complex.I)) :=
    (intervalIntegral.integral_sub hray_l hray_u).symm
  have hR_horiz : (∫ x in t₁..γ, bromwichIntegrand α w (x + R * Complex.I)) -
      (∫ x in t₁..γ, bromwichIntegrand α w (x - R * Complex.I)) =
      ∫ x in t₁..γ,
        bromwichIntegrand α w (x + R * Complex.I) - bromwichIntegrand α w (x - R * Complex.I) := by
    have h1 := intervalIntegrable_bromwich_horiz (w := w) (a := t₁) (b := γ) hα hR.ne'
    have h2 := intervalIntegrable_bromwich_horiz (w := w) (a := t₁) (b := γ) hα
      (neg_ne_zero.mpr hR.ne')
    have h2' : IntervalIntegrable (fun x : ℝ ↦ bromwichIntegrand α w (x - R * Complex.I))
        volume t₁ γ := by
      simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h2
    exact (intervalIntegral.integral_sub h1 h2').symm
  have hr_horiz : (∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I)) -
      (∫ x in t₁..γ, bromwichIntegrand α w (x - r * Complex.I)) =
      ∫ x in t₁..γ,
        bromwichIntegrand α w (x + r * Complex.I) - bromwichIntegrand α w (x - r * Complex.I) := by
    have h1 := intervalIntegrable_bromwich_horiz (w := w) (a := t₁) (b := γ) hα hr.ne'
    have h2 := intervalIntegrable_bromwich_horiz (w := w) (a := t₁) (b := γ) hα
      (neg_ne_zero.mpr hr.ne')
    have h2' : IntervalIntegrable (fun x : ℝ ↦ bromwichIntegrand α w (x - r * Complex.I))
        volume t₁ γ := by
      simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h2
    exact (intervalIntegral.integral_sub h1 h2').symm
  have hcont_γ := continuous_bromwichIntegrand_vert (w := w) hα hγ
  have hvert_split :
      (∫ y : ℝ in (-R)..(-r), bromwichIntegrand α w (γ + y * Complex.I)) +
        (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I)) +
        (∫ y : ℝ in r..R, bromwichIntegrand α w (γ + y * Complex.I)) =
      ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont_γ.intervalIntegrable (-R) (-r)) (hcont_γ.intervalIntegrable (-r) r),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont_γ.intervalIntegrable (-R) r) (hcont_γ.intervalIntegrable r R)]
  simp only [smul_eq_mul] at hkey hrect_u hrect_l
  have hsum : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (Complex.I *
      ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I)) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ ρ : ℝ in r..R,
          (bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
              Complex.exp ((-Real.pi + δ) * Complex.I) -
            bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
              Complex.exp ((Real.pi - δ) * Complex.I))) +
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (Complex.I *
          (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I))) +
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (((∫ θ in (Real.pi / 2)..(Real.pi - δ), arcIntegrand α w t₁ r θ) +
            (∫ θ in (-Real.pi + δ)..(-Real.pi / 2), arcIntegrand α w t₁ r θ)) -
           ((∫ θ in (Real.pi / 2)..(Real.pi - δ), arcIntegrand α w t₁ R θ) +
            (∫ θ in (-Real.pi + δ)..(-Real.pi / 2), arcIntegrand α w t₁ R θ)) +
           ((∫ x in t₁..γ, bromwichIntegrand α w (x + R * Complex.I) -
               bromwichIntegrand α w (x - R * Complex.I)) -
            (∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
               bromwichIntegrand α w (x - r * Complex.I)))) := by
    linear_combination (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      (hkey + hrect_u + hrect_l - ht1_u - ht1_l -
        harc_rew R (Real.pi / 2) (Real.pi - δ) -
        harc_rew R (-Real.pi + δ) (-Real.pi / 2) +
        harc_rew r (Real.pi / 2) (Real.pi - δ) +
        harc_rew r (-Real.pi + δ) (-Real.pi / 2) -
        hjump_eq + hR_horiz - hr_horiz - Complex.I * hvert_split)
  rw [← mul_assoc, ← mul_assoc, inv_two_pi_I_mul_I] at hsum
  dsimp only [arcIntegrand] at hsum
  exact hsum

private lemma bromwich_tilted_ray_norm_le {α w r R ρ δ : ℝ} (hα : α ≠ 0) (hr : 0 < r)
    (hρ : ρ ∈ Ioc r R) (hδ : δ ∈ Ioo 0 (Real.pi / 2)) {s : ℂ}
    (hs_re : s.re = bromwichLowerRoot α - ρ * Real.cos δ)
    (hs_sub : ‖s - bromwichLowerRoot α‖ = ρ) :
    ‖bromwichIntegrand α w s‖ ≤
      Real.exp ((|bromwichLowerRoot α| + R) * |w|) /
        (|α| * Real.sqrt (r * deltaParam α)) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hΔ_pos : 0 < Δ := deltaParam_pos α
  have hρ_pos : 0 < ρ := hr.trans hρ.1
  have hcos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ.1], hδ.2⟩
  have hcos_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have ht2s : Δ ≤ ‖t₂ - s‖ := by
    have ht₂₁ : t₂ - t₁ = Δ := bromwichUpperRoot_sub_lowerRoot α
    have hre : ((t₂ : ℂ) - s).re = Δ + ρ * Real.cos δ := by
      rw [Complex.sub_re, Complex.ofReal_re, hs_re, ← ht₂₁]; ring
    have hle : Δ ≤ ((t₂ : ℂ) - s).re := by
      rw [hre]; linarith [mul_nonneg hρ_pos.le hcos.le]
    exact hle.trans (Complex.re_le_norm _)
  have hcpow : Real.sqrt (r * Δ) ≤ ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ := by
    have h1 : ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ =
        Real.sqrt ‖(s - t₁) * (t₂ - s)‖ := by
      rw [Complex.cpow_eq_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_real, Real.sqrt_eq_rpow]
    rw [h1, norm_mul, hs_sub]
    exact Real.sqrt_le_sqrt (mul_le_mul hρ.1.le ht2s hΔ_pos.le hρ_pos.le)
  have hexp : ‖Complex.exp (s * w)‖ ≤ Real.exp ((|t₁| + R) * |w|) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hre : (s * (w : ℂ)).re = (t₁ - ρ * Real.cos δ) * w := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hs_re]
    rw [hre]
    have habs : |(t₁ - ρ * Real.cos δ) * w| ≤ (|t₁| + R) * |w| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg w)
      have hsub := abs_sub t₁ (ρ * Real.cos δ)
      rw [abs_of_pos (mul_pos hρ_pos hcos)] at hsub
      exact hsub.trans (by nlinarith [hρ.2])
    exact (le_abs_self _).trans habs
  rw [bromwichIntegrand_def, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  have hden_pos : 0 < |α| * Real.sqrt (r * Δ) :=
    mul_pos hα_pos (Real.sqrt_pos.mpr (mul_pos hr hΔ_pos))
  exact div_le_div₀ (Real.exp_nonneg _) hexp hden_pos
    (mul_le_mul_of_nonneg_left hcpow hα_pos.le)

private lemma realHankelCut_eq_jump {α w ρ : ℝ} :
    -(1 / (2 * Real.pi * Complex.I)) *
        (Complex.exp (((bromwichLowerRoot α - ρ : ℝ) : ℂ) * w) /
            (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) * (-1) -
          Complex.exp (((bromwichLowerRoot α - ρ : ℝ) : ℂ) * w) /
            (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) * (-1)) =
      (realHankelCut α w ρ : ℂ) := by
  set t₁ := bromwichLowerRoot α; set Δ := deltaParam α
  let E : ℂ := Complex.exp (((t₁ - ρ : ℝ) : ℂ) * w)
  let S : ℂ := ((|α| : ℝ) : ℂ) * Real.sqrt (ρ * (Δ + ρ))
  have hexp : E = ((Real.exp (t₁ * w) * Real.exp (-ρ * w) : ℝ) : ℂ) := by
    dsimp [E]; rw [← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hi1 : (1 : ℂ) / Complex.I = -Complex.I := by
    rw [div_eq_iff Complex.I_ne_zero]; linear_combination Complex.I_sq
  have hi2 : (1 : ℂ) / (-Complex.I) = Complex.I := by
    rw [div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)]; linear_combination Complex.I_sq
  have hdiff : E / (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ)))) * (-1) -
      E / (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ)))) * (-1) =
      (-2 * Complex.I) * (E / S) := by
    calc E / (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ)))) * (-1) -
          E / (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ)))) * (-1)
      _ = (E / S) * ((1 : ℂ) / Complex.I - (1 : ℂ) / (-Complex.I)) := by dsimp [S]; ring
      _ = (-2 * Complex.I) * (E / S) := by rw [hi1, hi2]; ring
  have hpi : -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (-2 * Complex.I) = 1 / (Real.pi : ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.I_ne_zero]
  calc -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (E / (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ)))) * (-1) -
          E / (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ)))) * (-1))
    _ = (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (-2 * Complex.I)) * (E / S) := by
          rw [hdiff]; ring
    _ = (1 / (Real.pi : ℂ)) * (((Real.exp (t₁ * w) * Real.exp (-ρ * w) : ℝ) : ℂ) / S) := by
          rw [hpi, hexp]
    _ = (realHankelCut α w ρ : ℂ) := by
          dsimp [realHankelCut, S]; push_cast; ring

/-- Taking the keyhole cutout angle $\delta \to 0^+$ for fixed radii $0 < r < \Delta < R$
converts the tilted rays into the real Hankel branch-cut integral and extends the circular arcs
up to the real axis $\pm \pi$ (Eqs. A8–A10). -/
theorem bromwich_gamma_cut_cutoff_eq {α w γ r R : ℝ} (hα : α ≠ 0)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α))
    (hr : 0 < r) (hrΔ : r < deltaParam α) (hΔR : deltaParam α < R) :
    let t₁ := bromwichLowerRoot α
    (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I) =
      ((∫ ρ : ℝ in r..R,
          (1 / (Real.pi * |α|)) * Real.exp (t₁ * w) *
            (Real.exp (-ρ * w) / Real.sqrt (ρ * (deltaParam α + ρ))) : ℝ) : ℂ) +
      (1 / (2 * Real.pi : ℂ)) *
        (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I)) +
      (1 / (2 * Real.pi * Complex.I)) *
        (((∫ θ in (Real.pi / 2)..Real.pi,
              bromwichIntegrand α w (t₁ + r * Complex.exp (Complex.I * θ)) *
                (r * Complex.I * Complex.exp (Complex.I * θ))) +
          (∫ θ in (-Real.pi)..(-Real.pi / 2),
              bromwichIntegrand α w (t₁ + r * Complex.exp (Complex.I * θ)) *
                (r * Complex.I * Complex.exp (Complex.I * θ)))) -
         ((∫ θ in (Real.pi / 2)..Real.pi,
              bromwichIntegrand α w (t₁ + R * Complex.exp (Complex.I * θ)) *
                (R * Complex.I * Complex.exp (Complex.I * θ))) +
          (∫ θ in (-Real.pi)..(-Real.pi / 2),
              bromwichIntegrand α w (t₁ + R * Complex.exp (Complex.I * θ)) *
                (R * Complex.I * Complex.exp (Complex.I * θ)))) +
         ((∫ x in t₁..γ, bromwichIntegrand α w (x + R * Complex.I) -
             bromwichIntegrand α w (x - R * Complex.I)) -
          (∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
             bromwichIntegrand α w (x - r * Complex.I)))) := by
  intro t₁
  have hrR : r ≤ R := (hrΔ.trans hΔR).le
  have hR : 0 < R := hr.trans_le hrR
  let μ : Measure ℝ := volume.restrict (Ioc r R)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let F : ℝ → ℝ → ℂ := fun δ ρ ↦
    -(1 / (2 * Real.pi * Complex.I)) *
      (bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
          Complex.exp ((-Real.pi + δ) * Complex.I) -
        bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
          Complex.exp ((Real.pi - δ) * Complex.I))
  have hF_meas : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), AEStronglyMeasurable (F δ) μ := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with δ hδ
    have hsin_u : Real.sin (Real.pi - δ) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hδ.2])
        (by linarith [hδ.1])).ne'
    have hsin_l : Real.sin (-Real.pi + δ) ≠ 0 :=
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos, hδ.2])
        (by linarith [hδ.1])).ne
    have hru := intervalIntegrable_bromwich_ray (w := w) hα hr hrR hsin_u
    have hrl := intervalIntegrable_bromwich_ray (w := w) hα hr hrR hsin_l
    simp only [Complex.ofReal_sub] at hru
    simp only [Complex.ofReal_add, Complex.ofReal_neg] at hrl
    have hsub := (hrl.sub hru).def'.1
    rw [uIoc_of_le hrR] at hsub
    exact hsub.const_mul _
  set C : ℝ := (1 / Real.pi) *
    (Real.exp ((|t₁| + R) * |w|) / (|α| * Real.sqrt (r * deltaParam α)))
  have hF_bound : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ ρ ∂μ, ‖F δ ρ‖ ≤ C := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with δ hδ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hρ_pos : 0 < ρ := hr.trans hρ.1
    have hcos_u :
        Complex.exp (((Real.pi : ℂ) - δ) * Complex.I) =
          ((-Real.cos δ : ℝ) : ℂ) + (Real.sin δ : ℂ) * Complex.I := by
      rw [show ((Real.pi : ℂ) - δ) * Complex.I = ((Real.pi - δ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_sub, Real.sin_pi_sub]
    have hcos_l :
        Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I) =
          ((-Real.cos δ : ℝ) : ℂ) - (Real.sin δ : ℂ) * Complex.I := by
      rw [show (-Real.pi + (δ : ℂ)) * Complex.I = ((-(Real.pi - δ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub]
      push_cast; ring
    have hnorm_eu : ‖Complex.exp (((Real.pi : ℂ) - δ) * Complex.I)‖ = 1 := by
      rw [show ((Real.pi : ℂ) - δ) * Complex.I = ((Real.pi - δ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hnorm_el : ‖Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I)‖ = 1 := by
      rw [show (-Real.pi + (δ : ℂ)) * Complex.I = ((-Real.pi + δ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hsu_re : (t₁ + ρ * Complex.exp (((Real.pi : ℂ) - δ) * Complex.I)).re =
        t₁ - ρ * Real.cos δ := by
      rw [hcos_u]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]; ring
    have hsl_re : (t₁ + ρ * Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I)).re =
        t₁ - ρ * Real.cos δ := by
      rw [hcos_l]; simp only [Complex.add_re, Complex.ofReal_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, mul_one]
      ring
    have hsu_sub : ‖(t₁ : ℂ) + ρ * Complex.exp (((Real.pi : ℂ) - δ) * Complex.I) - t₁‖ = ρ := by
      rw [show (t₁ : ℂ) + ρ * Complex.exp (((Real.pi : ℂ) - δ) * Complex.I) - t₁ =
        (ρ : ℂ) * Complex.exp (((Real.pi : ℂ) - δ) * Complex.I) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hnorm_eu, mul_one]
    have hsl_sub : ‖(t₁ : ℂ) + ρ * Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I) - t₁‖ = ρ := by
      rw [show (t₁ : ℂ) + ρ * Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I) - t₁ =
        (ρ : ℂ) * Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hnorm_el, mul_one]
    have hbu := bromwich_tilted_ray_norm_le (w := w) hα hr hρ hδ hsu_re hsu_sub
    have hbl := bromwich_tilted_ray_norm_le (w := w) hα hr hρ hδ hsl_re hsl_sub
    have hpref : ‖-(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_neg, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    dsimp [F]
    rw [norm_mul, hpref]
    have hdiff : ‖bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
          Complex.exp ((-Real.pi + δ) * Complex.I) -
        bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
          Complex.exp ((Real.pi - δ) * Complex.I)‖ ≤
        2 * (Real.exp ((|t₁| + R) * |w|) / (|α| * Real.sqrt (r * deltaParam α))) := by
      calc _ ≤ ‖bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
              Complex.exp ((-Real.pi + δ) * Complex.I)‖ +
            ‖bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
              Complex.exp ((Real.pi - δ) * Complex.I)‖ := norm_sub_le _ _
        _ = ‖bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I))‖ +
              ‖bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I))‖ := by
              rw [norm_mul, norm_mul, hnorm_el, hnorm_eu, mul_one, mul_one]
        _ ≤ _ := by linarith
    calc (1 / (2 * Real.pi)) * _ ≤ (1 / (2 * Real.pi)) *
          (2 * (Real.exp ((|t₁| + R) * |w|) / (|α| * Real.sqrt (r * deltaParam α)))) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = C := by dsimp [C]; ring
  have hF_lim : ∀ᵐ ρ ∂μ,
      Tendsto (fun δ ↦ F δ ρ) (nhdsWithin 0 (Ioi 0)) (nhds (realHankelCut α w ρ : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hρ_pos : 0 < ρ := hr.trans hρ.1
    have hΔ_pos : 0 < deltaParam α := deltaParam_pos α
    have hexp_u : Tendsto (fun δ : ℝ ↦ Complex.exp (((Real.pi : ℂ) - δ) * Complex.I))
        (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
      have hc : Continuous (fun δ : ℝ ↦ Complex.exp (((Real.pi : ℂ) - δ) * Complex.I)) := by
        fun_prop
      simpa [Complex.exp_pi_mul_I] using (hc.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hexp_l : Tendsto (fun δ : ℝ ↦ Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I))
        (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
      have hc : Continuous (fun δ : ℝ ↦ Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I)) := by
        fun_prop
      simpa [exp_neg_pi_mul_I] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hnum_u : Tendsto (fun δ : ℝ ↦
          Complex.exp ((t₁ + ρ * Complex.exp (((Real.pi : ℂ) - δ) * Complex.I)) * w))
        (nhdsWithin 0 (Ioi 0)) (nhds (Complex.exp (((t₁ - ρ : ℝ) : ℂ) * w))) := by
      have harg : Tendsto (fun δ : ℝ ↦
            (t₁ + ρ * Complex.exp (((Real.pi : ℂ) - δ) * Complex.I)) * w)
          (nhdsWithin 0 (Ioi 0)) (nhds (((t₁ - ρ : ℝ) : ℂ) * w)) := by
        have h1 : Tendsto (fun δ : ℝ ↦
              ((t₁ : ℂ) + (ρ : ℂ) * Complex.exp (((Real.pi : ℂ) - δ) * Complex.I)) * (w : ℂ))
            (nhdsWithin 0 (Ioi 0)) (nhds (((t₁ : ℂ) + (ρ : ℂ) * (-1)) * (w : ℂ))) :=
          ((tendsto_const_nhds (x := (t₁ : ℂ))).add
            ((tendsto_const_nhds (x := (ρ : ℂ))).mul hexp_u)).mul_const (w : ℂ)
        simpa [sub_eq_add_neg, Complex.ofReal_sub] using h1
      exact Complex.continuous_exp.continuousAt.tendsto.comp harg
    have hnum_l : Tendsto (fun δ : ℝ ↦
          Complex.exp ((t₁ + ρ * Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I)) * w))
        (nhdsWithin 0 (Ioi 0)) (nhds (Complex.exp (((t₁ - ρ : ℝ) : ℂ) * w))) := by
      have harg : Tendsto (fun δ : ℝ ↦
            (t₁ + ρ * Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I)) * w)
          (nhdsWithin 0 (Ioi 0)) (nhds (((t₁ - ρ : ℝ) : ℂ) * w)) := by
        have h1 : Tendsto (fun δ : ℝ ↦
              ((t₁ : ℂ) + (ρ : ℂ) * Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I)) * (w : ℂ))
            (nhdsWithin 0 (Ioi 0)) (nhds (((t₁ : ℂ) + (ρ : ℂ) * (-1)) * (w : ℂ))) :=
          ((tendsto_const_nhds (x := (t₁ : ℂ))).add
            ((tendsto_const_nhds (x := (ρ : ℂ))).mul hexp_l)).mul_const (w : ℂ)
        simpa [sub_eq_add_neg, Complex.ofReal_sub] using h1
      exact Complex.continuous_exp.continuousAt.tendsto.comp harg
    have hsqrt_ne : Real.sqrt (ρ * (deltaParam α + ρ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hρ_pos (by linarith))).ne'
    have hα_c : ((|α| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hα)
    have hden_u_ne : ((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (deltaParam α + ρ))) ≠ 0 :=
      mul_ne_zero hα_c (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_ne))
    have hden_l_ne : ((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (deltaParam α + ρ))) ≠ 0 :=
      mul_ne_zero hα_c
        (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsqrt_ne))
    have hden_u : Tendsto (fun δ : ℝ ↦ ((|α| : ℝ) : ℂ) * Complex.cpow
          ((t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I) - t₁) *
            (bromwichUpperRoot α - (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I))))
          (1 / 2 : ℂ))
        (nhdsWithin 0 (Ioi 0))
        (nhds (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (deltaParam α + ρ))))) :=
      (tendsto_branchPoly_cpow_tilted_upper (α := α) hρ_pos).const_mul _
    have hden_l : Tendsto (fun δ : ℝ ↦ ((|α| : ℝ) : ℂ) * Complex.cpow
          ((t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I) - t₁) *
            (bromwichUpperRoot α - (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I))))
          (1 / 2 : ℂ))
        (nhdsWithin 0 (Ioi 0))
        (nhds (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (deltaParam α + ρ))))) :=
      (tendsto_branchPoly_cpow_tilted_lower (α := α) hρ_pos).const_mul _
    have hterm_u : Tendsto (fun δ : ℝ ↦
          bromwichIntegrand α w (t₁ + ρ * Complex.exp (((Real.pi : ℂ) - δ) * Complex.I)) *
            Complex.exp (((Real.pi : ℂ) - δ) * Complex.I))
        (nhdsWithin 0 (Ioi 0))
        (nhds (Complex.exp (((t₁ - ρ : ℝ) : ℂ) * w) /
          (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) * (-1))) :=
      ((hnum_u.div hden_u hden_u_ne).mul hexp_u).congr fun δ ↦ by
        dsimp only [t₁]; rw [bromwichIntegrand_def]; rfl
    have hterm_l : Tendsto (fun δ : ℝ ↦
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I)) *
            Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I))
        (nhdsWithin 0 (Ioi 0))
        (nhds (Complex.exp (((t₁ - ρ : ℝ) : ℂ) * w) /
          (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) * (-1))) :=
      ((hnum_l.div hden_l hden_l_ne).mul hexp_l).congr fun δ ↦ by
        dsimp only [t₁]; rw [bromwichIntegrand_def]; rfl
    have hlim_all := (hterm_l.sub hterm_u).const_mul (-(1 / (2 * (Real.pi : ℂ) * Complex.I)))
    rwa [realHankelCut_eq_jump] at hlim_all
  have hjump_lim := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    hF_meas hF_bound (integrable_const C) hF_lim
  have hr_arc_u := tendsto_intervalIntegral_sub_right
    (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)
    (arcIntegrand α w t₁ r) (arcIntegrand_continuousOn_upper hα hr)
    (fun θ _ ↦ norm_arcIntegrand_le hα hr hrΔ.ne θ)
  have hr_arc_l := tendsto_intervalIntegral_add_left
    (by linarith [Real.pi_pos] : -Real.pi < -Real.pi / 2)
    (arcIntegrand α w t₁ r) (arcIntegrand_continuousOn_lower hα hr)
    (fun θ _ ↦ norm_arcIntegrand_le hα hr hrΔ.ne θ)
  have hR_arc_u := tendsto_intervalIntegral_sub_right
    (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)
    (arcIntegrand α w t₁ R) (arcIntegrand_continuousOn_upper hα hR)
    (fun θ _ ↦ norm_arcIntegrand_le hα hR hΔR.ne' θ)
  have hR_arc_l := tendsto_intervalIntegral_add_left
    (by linarith [Real.pi_pos] : -Real.pi < -Real.pi / 2)
    (arcIntegrand α w t₁ R) (arcIntegrand_continuousOn_lower hα hR)
    (fun θ _ ↦ norm_arcIntegrand_le hα hR hΔR.ne' θ)
  have hr_arcs := hr_arc_u.2.add hr_arc_l.2
  have hR_arcs := hR_arc_u.2.add hR_arc_l.2
  have hjump_lim' :
      Tendsto (fun δ : ℝ ↦
        -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ ρ : ℝ in r..R,
          (bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
              Complex.exp ((-Real.pi + δ) * Complex.I) -
            bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
              Complex.exp ((Real.pi - δ) * Complex.I))))
        (nhdsWithin 0 (Ioi 0))
        (nhds ((∫ ρ : ℝ in r..R, realHankelCut α w ρ : ℝ) : ℂ)) := by
    have heq_target : (∫ ρ in Ioc r R, (realHankelCut α w ρ : ℂ)) =
        ((∫ ρ : ℝ in r..R, realHankelCut α w ρ : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_of_le hrR, intervalIntegral.integral_ofReal]
    rw [heq_target] at hjump_lim
    refine hjump_lim.congr fun δ ↦ ?_
    rw [← intervalIntegral.integral_of_le hrR, intervalIntegral.integral_const_mul]
  have hrhs_lim :=
    ((hjump_lim'.add (tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ)) *
      (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I))))).add
      (((hr_arcs.sub hR_arcs).add (tendsto_const_nhds (x :=
        (∫ x in t₁..γ, bromwichIntegrand α w (x + R * Complex.I) -
          bromwichIntegrand α w (x - R * Complex.I)) -
        (∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
          bromwichIntegrand α w (x - r * Complex.I))))).const_mul
        (1 / (2 * (Real.pi : ℂ) * Complex.I))))
  have hconst_lim : Tendsto (fun _ : ℝ ↦
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I))
      (nhdsWithin 0 (Ioi 0))
      (nhds ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I))) := tendsto_const_nhds
  have hconst_lim' : Tendsto (fun _ : ℝ ↦
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I))
      (nhdsWithin 0 (Ioi 0))
      (nhds (((∫ ρ : ℝ in r..R, realHankelCut α w ρ : ℝ) : ℂ) +
        (1 / (2 * Real.pi : ℂ)) *
          (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I)) +
        (1 / (2 * Real.pi * Complex.I)) *
          (((∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ r θ) +
            (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ r θ)) -
           ((∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ R θ) +
            (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ R θ)) +
           ((∫ x in t₁..γ, bromwichIntegrand α w (x + R * Complex.I) -
               bromwichIntegrand α w (x - R * Complex.I)) -
            (∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
               bromwichIntegrand α w (x - r * Complex.I)))))) := by
    refine hrhs_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with δ hδ
    exact (bromwich_gamma_contour_eq hα hγ hr hrR hδ.1 hδ.2).symm
  dsimp only [realHankelCut, arcIntegrand] at hconst_lim'
  exact tendsto_nhds_unique hconst_lim hconst_lim'

private noncomputable def bromwichLimR (α w γ r : ℝ) : ℂ :=
  let t₁ := bromwichLowerRoot α
  ((∫ ρ in Ioi r, realHankelCut α w ρ : ℝ) : ℂ) +
    (1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I)) +
    (1 / (2 * Real.pi * Complex.I)) *
      (((∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ r θ) +
        (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ r θ)) -
       (∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
         bromwichIntegrand α w (x - r * Complex.I)))

private lemma tendsto_bromwich_outer_arc_zero {α w : ℝ} (hα : α ≠ 0) (hw : 0 < w) :
    Tendsto (fun R : ℝ ↦
        (∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w (bromwichLowerRoot α) R θ) +
          (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w (bromwichLowerRoot α) R θ))
      atTop (nhds 0) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  have hΔ_pos : 0 < Δ := deltaParam_pos α
  have hle_R : ∀ {R : ℝ}, 2 * Δ < R →
      ‖(∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ R θ) +
          (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ R θ)‖ ≤
        (2 * Real.exp (t₁ * w) / |α|) * (Real.pi / (R * w)) := by
    intro R hR2
    have hR : 0 < R := (mul_pos zero_lt_two hΔ_pos).trans hR2
    have hΔR : Δ < R := by linarith
    have hu := tendsto_intervalIntegral_sub_right
      (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)
      (arcIntegrand α w t₁ R) (arcIntegrand_continuousOn_upper hα hR)
      (fun θ _ ↦ norm_arcIntegrand_le hα hR hΔR.ne' θ)
    have hl := tendsto_intervalIntegral_add_left
      (by linarith [Real.pi_pos] : -Real.pi < -Real.pi / 2)
      (arcIntegrand α w t₁ R) (arcIntegrand_continuousOn_lower hα hR)
      (fun θ _ ↦ norm_arcIntegrand_le hα hR hΔR.ne' θ)
    have hnorm_lim := (hu.2.add hl.2).norm
    have hmax : 2 * max |t₁ - t₁| |t₂ - t₁| < R := by
      rwa [sub_self, abs_zero, bromwichUpperRoot_sub_lowerRoot α, abs_of_pos hΔ_pos,
        max_eq_right hΔ_pos.le]
    have hbound : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
        ‖(∫ θ in (Real.pi / 2)..(Real.pi - δ), arcIntegrand α w t₁ R θ) +
            (∫ θ in (-Real.pi + δ)..(-Real.pi / 2), arcIntegrand α w t₁ R θ)‖ ≤
          (2 * Real.exp (t₁ * w) / |α|) * (Real.pi / (R * w)) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with δ hδ
      have hshift : ∫ θ in (-Real.pi + δ)..(-Real.pi / 2), arcIntegrand α w t₁ R θ =
          ∫ θ in (Real.pi + δ)..(3 * Real.pi / 2), arcIntegrand α w t₁ R θ := by
        have hc := intervalIntegral.integral_comp_sub_right
          (arcIntegrand α w t₁ R) (2 * Real.pi) (a := Real.pi + δ) (b := 3 * Real.pi / 2)
        rw [show Real.pi + δ - 2 * Real.pi = -Real.pi + δ by ring,
          show 3 * Real.pi / 2 - 2 * Real.pi = -Real.pi / 2 by ring] at hc
        rw [← hc]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hexp : Complex.exp (Complex.I * ((θ - 2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (Complex.I * θ) := by
          push_cast
          rw [mul_sub, Complex.exp_sub,
            show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
            Complex.exp_two_pi_mul_I, div_one]
        dsimp [arcIntegrand]; rw [hexp]
      rw [hshift]
      exact norm_bromwich_left_semicircle_le (γ := t₁) hα hw hmax hδ.1 hδ.2.le
    exact le_of_tendsto hnorm_lim hbound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := 2 * Real.exp (t₁ * w) / |α|
  have hlim : Tendsto (fun R : ℝ ↦ C * (Real.pi / (R * w))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hw)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (2 * Δ)] with R hR
  exact hle_R hR

private lemma tendsto_bromwich_horiz_R_zero {α w γ : ℝ} (hα : α ≠ 0) (hw : 0 < w)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α)) :
    Tendsto (fun R : ℝ ↦
        ∫ x in bromwichLowerRoot α..γ,
          bromwichIntegrand α w (x + R * Complex.I) - bromwichIntegrand α w (x - R * Complex.I))
      atTop (nhds 0) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hpt : ∀ {R x : ℝ}, 0 < R → x ∈ uIoc t₁ γ →
      ‖bromwichIntegrand α w (x + R * Complex.I) - bromwichIntegrand α w (x - R * Complex.I)‖ ≤
        2 * Real.exp (γ * w) / (|α| * R) := by
    intro R x hR hx
    rw [uIoc_of_le hγ.1.le] at hx
    have hbranch : ∀ (c : ℝ), |c| = R →
        ‖bromwichIntegrand α w (x + c * Complex.I)‖ ≤ Real.exp (γ * w) / (|α| * R) := by
      intro c hc
      set s : ℂ := (x : ℂ) + c * Complex.I
      have hs1 : R ≤ ‖s - t₁‖ := by
        have him : (s - t₁).im = c := by simp [s]
        calc R = |c| := hc.symm
          _ = |(s - t₁).im| := by rw [him]
          _ ≤ ‖s - t₁‖ := Complex.abs_im_le_norm _
      have hs2 : R ≤ ‖t₂ - s‖ := by
        have him : (t₂ - s).im = -c := by simp [s]
        calc R = |c| := hc.symm
          _ = |-c| := (abs_neg c).symm
          _ = |(t₂ - s).im| := by rw [him]
          _ ≤ ‖t₂ - s‖ := Complex.abs_im_le_norm _
      have hcpow : R ≤ ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ := by
        have h1 : ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ =
            Real.sqrt ‖(s - t₁) * (t₂ - s)‖ := by
          rw [Complex.cpow_eq_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
            Complex.norm_cpow_real, Real.sqrt_eq_rpow]
        rw [h1, norm_mul, ← Real.sqrt_sq hR.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hexp : ‖Complex.exp (s * w)‖ ≤ Real.exp (γ * w) := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        have hre : (s * (w : ℂ)).re = x * w := by simp [s]
        rw [hre]; exact mul_le_mul_of_nonneg_right hx.2 hw.le
      rw [bromwichIntegrand_def, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
      exact div_le_div₀ (Real.exp_nonneg _) hexp (mul_pos hα_pos hR)
        (mul_le_mul_of_nonneg_left hcpow hα_pos.le)
    have hplus := hbranch R (abs_of_pos hR)
    have hminus := hbranch (-R) (by rw [abs_neg, abs_of_pos hR])
    have heq_m : (x : ℂ) - R * Complex.I = (x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq_m]
    calc _ ≤ ‖bromwichIntegrand α w ((x : ℂ) + R * Complex.I)‖ +
          ‖bromwichIntegrand α w ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ Real.exp (γ * w) / (|α| * R) + Real.exp (γ * w) / (|α| * R) := add_le_add hplus hminus
      _ = 2 * Real.exp (γ * w) / (|α| * R) := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := (2 * Real.exp (γ * w) / |α|) * |γ - t₁|
  have hlim : Tendsto (fun R : ℝ ↦ C / R) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x : ℝ ↦
      bromwichIntegrand α w (x + R * Complex.I) - bromwichIntegrand α w (x - R * Complex.I))
    (a := t₁) (b := γ) (C := 2 * Real.exp (γ * w) / (|α| * R))
    (fun x hx ↦ hpt hR hx)
  calc _ ≤ (2 * Real.exp (γ * w) / (|α| * R)) * |γ - t₁| := hle
    _ = C / R := by dsimp [C]; ring

private lemma bromwich_tendsto_gamma_limit_r {α w γ r : ℝ} (hα : α ≠ 0) (hw : 0 < w)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α))
    (hr : 0 < r) (hrΔ : r < deltaParam α) :
    Tendsto (fun R : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I))
      atTop (nhds (bromwichLimR α w γ r)) := by
  set t₁ := bromwichLowerRoot α; set Δ := deltaParam α
  have hint_hankel : IntegrableOn (realHankelCut α w) (Ioi r) := by
    have h0 : IntegrableOn (realHankelCut α w) (Ioi 0) :=
      (integrableOn_hankelCut_Ioi (deltaParam_pos α) hw).const_mul
        ((1 / (Real.pi * |α|)) * Real.exp (t₁ * w))
    exact h0.mono_set (Ioi_subset_Ioi hr.le)
  have h1 : Tendsto (fun R : ℝ ↦ ((∫ ρ : ℝ in r..R, realHankelCut α w ρ : ℝ) : ℂ))
      atTop (nhds ((∫ ρ in Ioi r, realHankelCut α w ρ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi r hint_hankel tendsto_id)
  have h2 := tendsto_bromwich_outer_arc_zero (w := w) hα hw
  have h3 := tendsto_bromwich_horiz_R_zero (w := w) hα hw hγ
  have h2' : Tendsto (fun R : ℝ ↦
      ((∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ r θ) +
        (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ r θ)) -
      ((∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ R θ) +
        (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ R θ)))
      atTop (nhds
        ((∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ r θ) +
          (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ r θ))) := by
    simpa using (tendsto_const_nhds.sub h2)
  have h3' : Tendsto (fun R : ℝ ↦
      (∫ x in t₁..γ, bromwichIntegrand α w (x + R * Complex.I) -
        bromwichIntegrand α w (x - R * Complex.I)) -
      (∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
        bromwichIntegrand α w (x - r * Complex.I)))
      atTop (nhds
        (-(∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
          bromwichIntegrand α w (x - r * Complex.I)))) := by
    simpa using (h3.sub tendsto_const_nhds)
  have hrhs : Tendsto (fun R : ℝ ↦
      ((∫ ρ : ℝ in r..R, realHankelCut α w ρ : ℝ) : ℂ) +
        (1 / (2 * Real.pi : ℂ)) *
          (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I)) +
        (1 / (2 * Real.pi * Complex.I)) *
          (((∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ r θ) +
            (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ r θ)) -
           ((∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ R θ) +
            (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ R θ)) +
           ((∫ x in t₁..γ, bromwichIntegrand α w (x + R * Complex.I) -
               bromwichIntegrand α w (x - R * Complex.I)) -
            (∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
               bromwichIntegrand α w (x - r * Complex.I)))))
      atTop (nhds (bromwichLimR α w γ r)) := by
    have hlim := ((h1.add (tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ)) *
      (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I))))).add
      ((h2'.add h3').const_mul (1 / (2 * (Real.pi : ℂ) * Complex.I))))
    simpa [bromwichLimR, sub_eq_add_neg] using hlim
  refine hrhs.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Δ)] with R hR2
  have hΔR : Δ < R := by linarith [deltaParam_pos α]
  have heq := (bromwich_gamma_cut_cutoff_eq (w := w) hα hγ hr hrΔ hΔR).symm
  dsimp only [realHankelCut, arcIntegrand]
  exact heq

/-- **Positive-$w$ Bromwich inversion theorem** (Eqs. A7–A11): for $\alpha \ne 0$, $w > 0$,
and $\gamma \in (t_1, t_2)$, the symmetric Bromwich line integral along $\mathrm{Re}(s) = \gamma$
converges to the modified-Bessel work probability density $f(w)$. -/
theorem bromwich_inversion_pos {α w γ : ℝ} (hα : α ≠ 0) (hw : 0 < w)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α)) :
    Tendsto (fun R : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I))
      atTop (nhds (dimensionlessWorkPDF α w : ℂ)) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  have hΔ : 0 < Δ := deltaParam_pos α
  set r₀ : ℝ := Δ / 4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀Δ : r₀ < Δ := by dsimp [r₀]; linarith
  have hL_eq : ∀ r ∈ Ioo (0 : ℝ) (Δ / 2), bromwichLimR α w γ r = bromwichLimR α w γ r₀ := by
    intro r hr
    exact tendsto_nhds_unique
      (bromwich_tendsto_gamma_limit_r hα hw hγ hr.1 (by linarith [hr.2]))
      (bromwich_tendsto_gamma_limit_r hα hw hγ hr₀ hr₀Δ)
  have hint_0 : IntegrableOn (realHankelCut α w) (Ioi 0) :=
    (integrableOn_hankelCut_Ioi hΔ hw).const_mul ((1 / (Real.pi * |α|)) * Real.exp (t₁ * w))
  have hlim_hankel :
      Tendsto (fun r : ℝ ↦ ((∫ ρ in Ioi r, realHankelCut α w ρ : ℝ) : ℂ))
        (nhdsWithin 0 (Ioi 0)) (nhds (dimensionlessWorkPDF α w : ℂ)) := by
    let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let F : ℝ → ℝ → ℝ := fun r ρ ↦ (Ioi r).indicator (realHankelCut α w) ρ
    have hF_meas : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), AEStronglyMeasurable (F r) μ :=
      Eventually.of_forall fun r ↦ hint_0.aestronglyMeasurable.indicator measurableSet_Ioi
    have hF_bound : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
        ∀ᵐ ρ ∂μ, ‖F r ρ‖ ≤ ‖realHankelCut α w ρ‖ :=
      Eventually.of_forall fun r ↦ Eventually.of_forall fun ρ ↦ norm_indicator_le_norm_self _ _
    have hF_lim : ∀ᵐ ρ ∂μ,
        Tendsto (fun r ↦ F r ρ) (nhdsWithin 0 (Ioi 0)) (nhds (realHankelCut α w ρ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
      simp [F, indicator_of_mem (mem_Ioi.mpr hr.2)]
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (fun ρ ↦ ‖realHankelCut α w ρ‖) hF_meas hF_bound hint_0.norm hF_lim
    have hlim' : Tendsto (fun r : ℝ ↦ ∫ ρ in Ioi r, realHankelCut α w ρ)
        (nhdsWithin 0 (Ioi 0)) (nhds (dimensionlessWorkPDF α w)) := by
      rw [← dimensionlessWorkPDF_eq_hankel_pos hα hw, ← integral_const_mul]
      change Tendsto (fun r : ℝ ↦ ∫ ρ in Ioi r, realHankelCut α w ρ)
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ ρ in Ioi (0 : ℝ), realHankelCut α w ρ))
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      calc ∫ ρ in Ioi (0 : ℝ), F r ρ
        _ = ∫ ρ in Ioi (0 : ℝ) ∩ Ioi r, realHankelCut α w ρ :=
              setIntegral_indicator measurableSet_Ioi
        _ = ∫ ρ in Ioi r, realHankelCut α w ρ := by
              rw [inter_eq_right.mpr (Ioi_subset_Ioi hr.le)]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlim'
  have hlim_vert_r :
      Tendsto (fun r : ℝ ↦ ∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont := continuous_bromwichIntegrand_vert (w := w) hα hγ
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2C : Tendsto (fun r : ℝ ↦ C * (2 * r)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (((continuous_id.const_mul (2 : ℝ)).const_mul C).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2C
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := C)
      fun y hy ↦ by
        rw [uIoc_of_le (by linarith [hr.1])] at hy
        exact hC y ⟨by linarith [hy.1, hr.2], by linarith [hy.2, hr.2]⟩
    calc _ ≤ C * |r - -r| := hle
      _ = C * (2 * r) := by rw [show r - -r = 2 * r by ring, abs_of_pos (by linarith [hr.1])]
  have hlim_arcs_r :
      Tendsto (fun r : ℝ ↦
          (∫ θ in (Real.pi / 2)..Real.pi, arcIntegrand α w t₁ r θ) +
            (∫ θ in (-Real.pi)..(-Real.pi / 2), arcIntegrand α w t₁ r θ))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 := tendsto_bromwich_keyhole_arc_zero (w := w) hα
      (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)
    have h2 := tendsto_bromwich_keyhole_arc_zero (w := w) hα
      (by linarith [Real.pi_pos] : -Real.pi ≤ -Real.pi / 2)
    simpa [arcIntegrand] using h1.add h2
  have hlim_horiz_r :
      Tendsto (fun r : ℝ ↦
          ∫ x in t₁..γ, bromwichIntegrand α w (x + r * Complex.I) -
            bromwichIntegrand α w (x - r * Complex.I))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    let μ : Measure ℝ := volume.restrict (Ioc t₁ γ)
    have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    let G : ℝ → ℝ → ℂ := fun r x ↦
      bromwichIntegrand α w (x + r * Complex.I) - bromwichIntegrand α w (x - r * Complex.I)
    let bound : ℝ → ℝ := fun x ↦
      (2 * Real.exp (γ * w) / (|α| * Real.sqrt (t₂ - γ))) * (x - t₁) ^ (-1 / 2 : ℝ)
    have hG_meas : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), AEStronglyMeasurable (G r) μ := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have h1 := intervalIntegrable_bromwich_horiz (w := w) (a := t₁) (b := γ) hα hr.ne'
      have h2 := intervalIntegrable_bromwich_horiz (w := w) (a := t₁) (b := γ) hα
        (neg_ne_zero.mpr hr.ne')
      have h2' : IntervalIntegrable (fun x : ℝ ↦ bromwichIntegrand α w (x - r * Complex.I))
          volume t₁ γ := by
        simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h2
      have hsub := (h1.sub h2').def'.1
      rwa [uIoc_of_le hγ.1.le] at hsub
    have hbound_int : Integrable bound μ := by
      have hii : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume 0 (γ - t₁) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      have hii' : IntervalIntegrable (fun x : ℝ ↦ (x - t₁) ^ (-1 / 2 : ℝ)) volume t₁ γ := by
        simpa [zero_add, sub_add_cancel] using hii.comp_sub_right t₁
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.1.le).mp hii').const_mul _
    have hG_bound : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ x ∂μ, ‖G r x‖ ≤ bound x := by
      filter_upwards [self_mem_nhdsWithin] with r _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hα_pos : 0 < |α| := abs_pos.mpr hα
      have hxt₁ : 0 < x - t₁ := sub_pos.mpr hx.1
      have ht₂γ : 0 < t₂ - γ := sub_pos.mpr hγ.2
      have hpt_b : ∀ (c : ℝ),
          ‖bromwichIntegrand α w (x + c * Complex.I)‖ ≤
            Real.exp (γ * w) / (|α| * Real.sqrt (t₂ - γ)) * (x - t₁) ^ (-1 / 2 : ℝ) := by
        intro c
        set s : ℂ := (x : ℂ) + c * Complex.I
        have hs1 : x - t₁ ≤ ‖s - t₁‖ := by
          have hre : (s - t₁).re = x - t₁ := by simp [s]
          rw [← hre]; exact Complex.re_le_norm _
        have hs2 : t₂ - γ ≤ ‖t₂ - s‖ := by
          have hre : (t₂ - s).re = t₂ - x := by simp [s]
          exact (by linarith [hx.2] : t₂ - γ ≤ t₂ - x).trans
            (hre ▸ Complex.re_le_norm _)
        have hcpow : Real.sqrt (x - t₁) * Real.sqrt (t₂ - γ) ≤
            ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ := by
          have h1 : ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ =
              Real.sqrt ‖(s - t₁) * (t₂ - s)‖ := by
            rw [Complex.cpow_eq_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
              Complex.norm_cpow_real, Real.sqrt_eq_rpow]
          rw [h1, norm_mul, ← Real.sqrt_mul hxt₁.le]
          exact Real.sqrt_le_sqrt (mul_le_mul hs1 hs2 ht₂γ.le (norm_nonneg _))
        have hexp : ‖Complex.exp (s * w)‖ ≤ Real.exp (γ * w) := by
          rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
          have hre : (s * (w : ℂ)).re = x * w := by simp [s]
          rw [hre]; exact mul_le_mul_of_nonneg_right hx.2 hw.le
        have hden_pos : 0 < |α| * (Real.sqrt (x - t₁) * Real.sqrt (t₂ - γ)) :=
          mul_pos hα_pos (mul_pos (Real.sqrt_pos.mpr hxt₁) (Real.sqrt_pos.mpr ht₂γ))
        rw [bromwichIntegrand_def, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_abs]
        calc ‖Complex.exp (s * w)‖ /
              (|α| * ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖)
          _ ≤ Real.exp (γ * w) / (|α| * (Real.sqrt (x - t₁) * Real.sqrt (t₂ - γ))) :=
                div_le_div₀ (Real.exp_nonneg _) hexp hden_pos
                  (mul_le_mul_of_nonneg_left hcpow hα_pos.le)
          _ = Real.exp (γ * w) / (|α| * Real.sqrt (t₂ - γ)) * (x - t₁) ^ (-1 / 2 : ℝ) := by
                rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hxt₁.le,
                  ← Real.sqrt_eq_rpow]
                simp only [div_eq_mul_inv, mul_inv]; ring
      have heq_m : (x : ℂ) - r * Complex.I = (x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      dsimp [G]; rw [heq_m]
      calc _ ≤ ‖bromwichIntegrand α w ((x : ℂ) + r * Complex.I)‖ +
            ‖bromwichIntegrand α w ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ ≤ Real.exp (γ * w) / (|α| * Real.sqrt (t₂ - γ)) * (x - t₁) ^ (-1 / 2 : ℝ) +
            Real.exp (γ * w) / (|α| * Real.sqrt (t₂ - γ)) * (x - t₁) ^ (-1 / 2 : ℝ) :=
              add_le_add (hpt_b r) (hpt_b (-r))
        _ = bound x := by dsimp [bound]; ring
    have hG_lim : ∀ᵐ x ∂μ, Tendsto (fun r ↦ G r x) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hs : ¬(((x : ℂ)).im = 0 ∧
          (((x : ℂ)).re ≤ t₁ ∨ t₂ ≤ ((x : ℂ)).re)) := by
        rintro ⟨_, hle | hge⟩
        · simp at hle; linarith [hx.1]
        · simp at hge; linarith [hx.2, hγ.2]
      have hc := (differentiableAt_bromwichIntegrand (w := w) hα hs).continuousAt
      have hplus : Tendsto (fun r : ℝ ↦ bromwichIntegrand α w ((x : ℂ) + r * Complex.I))
          (nhdsWithin 0 (Ioi 0)) (nhds (bromwichIntegrand α w x)) := by
        have harg : Tendsto (fun r : ℝ ↦ (x : ℂ) + r * Complex.I)
            (nhdsWithin 0 (Ioi 0)) (nhds (x : ℂ)) := by
          have hc' : Continuous (fun r : ℝ ↦ (x : ℂ) + r * Complex.I) := by fun_prop
          simpa using (hc'.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        exact hc.tendsto.comp harg
      have hminus : Tendsto (fun r : ℝ ↦ bromwichIntegrand α w ((x : ℂ) - r * Complex.I))
          (nhdsWithin 0 (Ioi 0)) (nhds (bromwichIntegrand α w x)) := by
        have harg : Tendsto (fun r : ℝ ↦ (x : ℂ) - r * Complex.I)
            (nhdsWithin 0 (Ioi 0)) (nhds (x : ℂ)) := by
          have hc' : Continuous (fun r : ℝ ↦ (x : ℂ) - r * Complex.I) := by fun_prop
          simpa using (hc'.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        exact hc.tendsto.comp harg
      simpa [G, sub_self] using hplus.sub hminus
    have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
      hG_meas hG_bound hbound_int hG_lim
    simp only [integral_zero] at hint_lim
    exact hint_lim.congr fun r ↦ (intervalIntegral.integral_of_le hγ.1.le).symm
  have hL_tend : Tendsto (bromwichLimR α w γ) (nhdsWithin 0 (Ioi 0))
      (nhds (dimensionlessWorkPDF α w : ℂ)) := by
    have h := ((hlim_hankel.add (hlim_vert_r.const_mul (1 / (2 * (Real.pi : ℂ))))).add
      ((hlim_arcs_r.sub hlim_horiz_r).const_mul (1 / (2 * (Real.pi : ℂ) * Complex.I))))
    change Tendsto (fun r ↦ bromwichLimR α w γ r) (nhdsWithin 0 (Ioi 0))
      (nhds (dimensionlessWorkPDF α w : ℂ))
    simpa [bromwichLimR] using h
  have hL_const : Tendsto (bromwichLimR α w γ) (nhdsWithin 0 (Ioi 0))
      (nhds (bromwichLimR α w γ r₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hΔ)] with r hr
    exact (hL_eq r hr).symm
  have hL0 : bromwichLimR α w γ r₀ = (dimensionlessWorkPDF α w : ℂ) :=
    tendsto_nhds_unique hL_const hL_tend
  rw [← hL0]
  exact bromwich_tendsto_gamma_limit_r hα hw hγ hr₀ hr₀Δ

/-- **Right-half-plane Bromwich contour identity** (Eq. A12): for $\alpha \ne 0$,
$\gamma \in (t_1, t_2)$, $0 < r \le R$, and $0 < \delta < \pi / 2$, applying the $s \mapsto 1 - s$
reflection symmetry connects the vertical line $\mathrm{Re}(s) = \gamma$ to the right-half-plane
keyhole contour encircling the branch cut $[t_2, \infty)$. -/
theorem bromwich_right_gamma_contour_eq {α w γ r R δ : ℝ} (hα : α ≠ 0)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α))
    (hr : 0 < r) (hrR : r ≤ R) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    let t₂ := bromwichUpperRoot α
    (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I) =
      (1 / (2 * Real.pi * Complex.I)) * (∫ ρ : ℝ in r..R,
          (bromwichIntegrand α w (t₂ + ρ * Complex.exp ((δ : ℂ) * Complex.I)) *
              Complex.exp ((δ : ℂ) * Complex.I) -
            bromwichIntegrand α w (t₂ + ρ * Complex.exp ((-δ : ℂ) * Complex.I)) *
              Complex.exp ((-δ : ℂ) * Complex.I))) +
        (1 / (2 * Real.pi : ℂ)) *
          (∫ y : ℝ in (-r)..r, bromwichIntegrand α w (γ + y * Complex.I)) -
        (1 / (2 * Real.pi * Complex.I)) *
          (((∫ θ in (-Real.pi / 2)..(-δ),
                bromwichIntegrand α w (t₂ + r * Complex.exp (Complex.I * θ)) *
                  (r * Complex.I * Complex.exp (Complex.I * θ))) +
            (∫ θ in δ..(Real.pi / 2),
                bromwichIntegrand α w (t₂ + r * Complex.exp (Complex.I * θ)) *
                  (r * Complex.I * Complex.exp (Complex.I * θ)))) -
           ((∫ θ in (-Real.pi / 2)..(-δ),
                bromwichIntegrand α w (t₂ + R * Complex.exp (Complex.I * θ)) *
                  (R * Complex.I * Complex.exp (Complex.I * θ))) +
            (∫ θ in δ..(Real.pi / 2),
                bromwichIntegrand α w (t₂ + R * Complex.exp (Complex.I * θ)) *
                  (R * Complex.I * Complex.exp (Complex.I * θ)))) +
           ((∫ x in γ..t₂, bromwichIntegrand α w (x + R * Complex.I) -
               bromwichIntegrand α w (x - R * Complex.I)) -
            (∫ x in γ..t₂, bromwichIntegrand α w (x + r * Complex.I) -
               bromwichIntegrand α w (x - r * Complex.I)))) := by
  intro t₂
  set t₁ := bromwichLowerRoot α
  have hsum : (t₁ : ℂ) + t₂ = 1 := by
    dsimp [t₁, t₂]; exact_mod_cast bromwichLowerRoot_add_upperRoot α
  have hγ' : (1 - γ) ∈ Ioo t₁ t₂ := by
    have hsum_r := bromwichLowerRoot_add_upperRoot α
    exact ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have hleft := bromwich_gamma_contour_eq (w := -w) hα hγ' hr hrR hδ0 hδ
  dsimp only at hleft
  have hvert : ∀ (ρ : ℝ),
      (Real.exp w : ℂ) *
          ∫ y : ℝ in (-ρ)..ρ, bromwichIntegrand α (-w) ((1 - γ : ℝ) + y * Complex.I) =
        ∫ y : ℝ in (-ρ)..ρ, bromwichIntegrand α w (γ + y * Complex.I) := fun ρ ↦ by
    have hneg := intervalIntegral.integral_comp_neg
      (fun y : ℝ ↦ bromwichIntegrand α w (γ + y * Complex.I)) (a := -ρ) (b := ρ)
    rw [neg_neg] at hneg
    rw [← hneg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have harg : (γ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        1 - (((1 - γ : ℝ) : ℂ) + y * Complex.I) := by push_cast; ring
    rw [harg, bromwichIntegrand_one_sub]
  have hray : (Real.exp w : ℂ) * ∫ ρ : ℝ in r..R,
        (bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
            Complex.exp ((-Real.pi + δ) * Complex.I) -
          bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
            Complex.exp ((Real.pi - δ) * Complex.I)) =
      -∫ ρ : ℝ in r..R,
        (bromwichIntegrand α w (t₂ + ρ * Complex.exp ((δ : ℂ) * Complex.I)) *
            Complex.exp ((δ : ℂ) * Complex.I) -
          bromwichIntegrand α w (t₂ + ρ * Complex.exp ((-δ : ℂ) * Complex.I)) *
            Complex.exp ((-δ : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    have hep : Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I) =
        -Complex.exp ((δ : ℂ) * Complex.I) := by
      rw [add_mul, Complex.exp_add, exp_neg_pi_mul_I]; ring
    have hem : Complex.exp (((Real.pi : ℂ) - δ) * Complex.I) =
        -Complex.exp ((-δ : ℂ) * Complex.I) := by
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, neg_mul, Complex.exp_neg]; ring
    have harg1 : (t₂ : ℂ) + ρ * Complex.exp ((δ : ℂ) * Complex.I) =
        1 - (t₁ + ρ * Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I)) := by
      rw [hep]; linear_combination hsum
    have harg2 : (t₂ : ℂ) + ρ * Complex.exp ((-δ : ℂ) * Complex.I) =
        1 - (t₁ + ρ * Complex.exp (((Real.pi : ℂ) - δ) * Complex.I)) := by
      rw [hem]; linear_combination hsum
    rw [harg1, harg2, bromwichIntegrand_one_sub, bromwichIntegrand_one_sub, hep, hem]; ring
  have harc_u : ∀ (ρ : ℝ),
      (Real.exp w : ℂ) * ∫ θ in (Real.pi / 2)..(Real.pi - δ),
          bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp (Complex.I * θ)) *
            (ρ * Complex.I * Complex.exp (Complex.I * θ)) =
        -∫ θ in (-Real.pi / 2)..(-δ),
          bromwichIntegrand α w (t₂ + ρ * Complex.exp (Complex.I * θ)) *
            (ρ * Complex.I * Complex.exp (Complex.I * θ)) := fun ρ ↦ by
    have hc := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ bromwichIntegrand α w (t₂ + ρ * Complex.exp (Complex.I * θ)) *
        (ρ * Complex.I * Complex.exp (Complex.I * θ))) (-Real.pi)
      (a := Real.pi / 2) (b := Real.pi - δ)
    rw [show Real.pi / 2 + -Real.pi = -Real.pi / 2 by ring,
      show Real.pi - δ + -Real.pi = -δ by ring] at hc
    rw [← hc, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp (Complex.I * ((θ + -Real.pi : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * θ) := by
      push_cast
      rw [mul_add, Complex.exp_add, show Complex.I * -(Real.pi : ℂ) = (-Real.pi : ℂ) * Complex.I
        by ring, exp_neg_pi_mul_I]; ring
    have harg : (t₂ : ℂ) + ρ * Complex.exp (Complex.I * ((θ + -Real.pi : ℝ) : ℂ)) =
        1 - (t₁ + ρ * Complex.exp (Complex.I * θ)) := by
      rw [hexp]; linear_combination hsum
    rw [harg, bromwichIntegrand_one_sub, hexp]; ring
  have harc_l : ∀ (ρ : ℝ),
      (Real.exp w : ℂ) * ∫ θ in (-Real.pi + δ)..(-Real.pi / 2),
          bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp (Complex.I * θ)) *
            (ρ * Complex.I * Complex.exp (Complex.I * θ)) =
        -∫ θ in δ..(Real.pi / 2),
          bromwichIntegrand α w (t₂ + ρ * Complex.exp (Complex.I * θ)) *
            (ρ * Complex.I * Complex.exp (Complex.I * θ)) := fun ρ ↦ by
    have hc := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ bromwichIntegrand α w (t₂ + ρ * Complex.exp (Complex.I * θ)) *
        (ρ * Complex.I * Complex.exp (Complex.I * θ))) Real.pi
      (a := -Real.pi + δ) (b := -Real.pi / 2)
    rw [show -Real.pi + δ + Real.pi = δ by ring,
      show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring] at hc
    rw [← hc, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * θ) := by
      push_cast
      rw [mul_add, Complex.exp_add, show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I
        by ring, Complex.exp_pi_mul_I]; ring
    have harg : (t₂ : ℂ) + ρ * Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
        1 - (t₁ + ρ * Complex.exp (Complex.I * θ)) := by
      rw [hexp]; linear_combination hsum
    rw [harg, bromwichIntegrand_one_sub, hexp]; ring
  have hhoriz : ∀ (c : ℝ),
      (Real.exp w : ℂ) * ∫ x in t₁..(1 - γ),
          (bromwichIntegrand α (-w) (x + c * Complex.I) -
            bromwichIntegrand α (-w) (x - c * Complex.I)) =
        -∫ x in γ..t₂,
          (bromwichIntegrand α w (x + c * Complex.I) -
            bromwichIntegrand α w (x - c * Complex.I)) := fun c ↦ by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ bromwichIntegrand α w (x + c * Complex.I) -
        bromwichIntegrand α w (x - c * Complex.I)) 1 (a := t₁) (b := 1 - γ)
    have ht1' : (1 : ℝ) - t₁ = t₂ := by
      dsimp [t₁, t₂]; linarith [bromwichLowerRoot_add_upperRoot α]
    rw [ht1', sub_sub_cancel] at hc
    rw [← hc, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have ha1 : ((1 - x : ℝ) : ℂ) + c * Complex.I = 1 - ((x : ℂ) - c * Complex.I) := by
      push_cast; ring
    have ha2 : ((1 - x : ℝ) : ℂ) - c * Complex.I = 1 - ((x : ℂ) + c * Complex.I) := by
      push_cast; ring
    rw [ha1, ha2, bromwichIntegrand_one_sub, bromwichIntegrand_one_sub]; ring
  dsimp only [t₁] at hray harc_u harc_l hhoriz
  calc (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I)
    _ = (1 / (2 * Real.pi : ℂ)) * ((Real.exp w : ℂ) *
          ∫ y : ℝ in (-R)..R, bromwichIntegrand α (-w) ((1 - γ : ℝ) + y * Complex.I)) := by
          rw [hvert R]
    _ = (Real.exp w : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
          ∫ y : ℝ in (-R)..R, bromwichIntegrand α (-w) ((1 - γ : ℝ) + y * Complex.I)) := by ring
    _ = (Real.exp w : ℂ) * _ := by rw [hleft]
    _ = _ := by
          linear_combination -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * hray +
            (1 / (2 * (Real.pi : ℂ))) * hvert r +
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              ((harc_u r + harc_l r) - (harc_u R + harc_l R) + (hhoriz R - hhoriz r))

/-- **Negative-$w$ Bromwich inversion theorem** (Eq. A12): for $\alpha \ne 0$, $w < 0$, and
$\gamma \in (t_1, t_2)$, the symmetric Bromwich line integral along $\mathrm{Re}(s) = \gamma$
converges to $f(w)$ via the $s \mapsto 1 - s$ symmetry and the positive-$w$ inversion theorem. -/
theorem bromwich_inversion_neg {α w γ : ℝ} (hα : α ≠ 0) (hw : w < 0)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α)) :
    Tendsto (fun R : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I))
      atTop (nhds (dimensionlessWorkPDF α w : ℂ)) := by
  have hsum := bromwichLowerRoot_add_upperRoot α
  have hγ' : (1 - γ) ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α) :=
    ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have hpos := (bromwich_inversion_pos hα (neg_pos.mpr hw) hγ').const_mul (Real.exp w : ℂ)
  have htarget : (Real.exp w : ℂ) * (dimensionlessWorkPDF α (-w) : ℂ) =
      (dimensionlessWorkPDF α w : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [dimensionlessWorkPDF_def, dimensionlessWorkPDF_def, abs_neg]
    have hexp : Real.exp w * Real.exp (-w / 2) = Real.exp (w / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp w * (1 / (Real.pi * |α|) * Real.exp (-w / 2) *
          Real.besselK 0 (deltaParam α / 2 * |w|))
      _ = 1 / (Real.pi * |α|) * (Real.exp w * Real.exp (-w / 2)) *
            Real.besselK 0 (deltaParam α / 2 * |w|) := by ring
      _ = _ := by rw [hexp]
  rw [htarget] at hpos
  refine hpos.congr fun R ↦ ?_
  have hneg := intervalIntegral.integral_comp_neg
    (fun y : ℝ ↦ bromwichIntegrand α w (γ + y * Complex.I)) (a := -R) (b := R)
  rw [neg_neg] at hneg
  have heq : (Real.exp w : ℂ) *
      ∫ y : ℝ in (-R)..R, bromwichIntegrand α (-w) ((1 - γ : ℝ) + y * Complex.I) =
      ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I) := by
    rw [← hneg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have harg : (γ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        1 - (((1 - γ : ℝ) : ℂ) + y * Complex.I) := by push_cast; ring
    rw [harg, bromwichIntegrand_one_sub]
  calc (Real.exp w : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
        ∫ y : ℝ in (-R)..R, bromwichIntegrand α (-w) ((1 - γ : ℝ) + y * Complex.I))
    _ = (1 / (2 * Real.pi : ℂ)) * ((Real.exp w : ℂ) *
        ∫ y : ℝ in (-R)..R, bromwichIntegrand α (-w) ((1 - γ : ℝ) + y * Complex.I)) := by ring
    _ = _ := by rw [heq]

/-- **Bromwich inversion theorem** (real-parameterized form, Eq. A7): for all $\alpha \ne 0$,
$w \ne 0$, and $\gamma \in (t_1, t_2)$,
$\frac{1}{2\pi} \lim_{R \to \infty} \int_{-R}^R f_{\mathrm{Br}}(w; \gamma + i y)\,dy = f(w)$. -/
theorem bromwich_inversion_real {α w γ : ℝ} (hα : α ≠ 0) (hw : w ≠ 0)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α)) :
    Tendsto (fun R : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I))
      atTop (nhds (dimensionlessWorkPDF α w : ℂ)) := by
  rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
  · exact bromwich_inversion_neg hα hw_neg hγ
  · exact bromwich_inversion_pos hα hw_pos hγ

/-- **Bromwich contour inversion theorem** (Eq. A7): for all $\alpha \ne 0$, $w \ne 0$, and
$\gamma \in (t_1, t_2)$ inside the bilateral Laplace strip,
$\frac{1}{2\pi i} \lim_{R \to \infty} \int_{\gamma - i R}^{\gamma + i R}
\frac{e^{s w}\,ds}{|\alpha|\sqrt{(s - t_1)(t_2 - s)}} = f(w)$. -/
theorem bromwich_inversion {α w γ : ℝ} (hα : α ≠ 0) (hw : w ≠ 0)
    (hγ : γ ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α)) :
    Tendsto (fun R : ℝ ↦
        (1 / (2 * Real.pi * Complex.I)) *
          ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I) * Complex.I)
      atTop (nhds (dimensionlessWorkPDF α w : ℂ)) := by
  refine (bromwich_inversion_real hα hw hγ).congr fun R ↦ ?_
  rw [intervalIntegral.integral_mul_const]
  calc (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I)
    _ = ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I) *
          ∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I) := by
          rw [inv_two_pi_I_mul_I]
    _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((∫ y : ℝ in (-R)..R, bromwichIntegrand α w (γ + y * Complex.I)) * Complex.I) := by
          ring

end

end Papers.arxiv_2402_12124
