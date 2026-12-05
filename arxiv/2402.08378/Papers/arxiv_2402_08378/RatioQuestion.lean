/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, "A complete Bernstein
   function related to the fractal dimension of Pascal's pyramid modulo a prime",
   arXiv:2402.08378v2, https://arxiv.org/abs/2402.08378v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08378.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness

/-!
# Derivative Formula, Sharp Quotient Bounds, and Section 5 Counterexamples for `arxiv-2402.08378`

This module formalizes Equation `\label{eq:cor3}`, the sharp domain-aware repairs of the errata in
Equations `\label{eq:cor1}` and `\label{eq:2cor1}` together with explicit counterexamples on the
negative subintervals and at $x = 0$, the Section 5 necessity theorem ($f(0) = 0$ or $f$ constant),
the refutation of Berg's Section 5 candidate $x/(x+1) + x/(x+3)$ at $r = 1/4$ (Erratum 3), and a
genuine counterexample $g(x) = x/(x+1) + x/(x+5)$ with $r = 1/2$ showing that $f \in \mathcal{CBF}$
does not imply $f(r x)/f(x) \in \mathcal{CBF}$.

## Main declarations

* `Papers.arxiv_2402_08378.hasDerivAt_bergFnReal_of_ne_zero`,
  `Papers.arxiv_2402_08378.deriv_bergFnReal_mul_log_sq`: derivative of $f_r(x)$ away from $0$
  and Equation `\label{eq:cor3}`.
* `Papers.arxiv_2402_08378.strictMonoOn_one_add_mul_log_div`: strict monotonicity of
  $y \mapsto (1 + y)\log(1 + y)/y$ on $(-1, \infty)$ (continuously extended to $1$ at $y = 0$).
* `Papers.arxiv_2402_08378.bergFnReal_cor1_sharp`,
  `Papers.arxiv_2402_08378.eq_cor1_counterexample`,
  `Papers.arxiv_2402_08378.bergFnReal_2cor1_sharp`,
  `Papers.arxiv_2402_08378.eq_2cor1_counterexample`: sharp repairs and explicit counterexamples
  for Equations `\label{eq:cor1}` and `\label{eq:2cor1}`.
* `Papers.arxiv_2402_08378.eqOn_const_of_isCompleteBernsteinFunction_ratio`,
  `Papers.arxiv_2402_08378.eqOn_const_of_isCompleteBernsteinFunction_div`: Section 5 necessity
  that $f(0) = 0$ or $f$ is constant on $[0, \infty)$.
* `Papers.arxiv_2402_08378.isCompleteBernsteinFunction_bergSection5ClaimedRatio`: proof that
  Berg's claimed Section 5 ratio $(x+1)(x+3)(x+8)/((x+2)(x+4)(x+12))$ is in fact a complete
  Bernstein function.
* `Papers.arxiv_2402_08378.not_isCompleteBernsteinFunction_bergRatioCounterexample_half`,
  `exists_isCompleteBernsteinFunction_and_not_isCompleteBernsteinFunction_ratio`:
  explicit counterexample $g(x) = x/(x+1) + x/(x+5)$ with $r = 1/2$.

## Source correspondence

Corresponds to `berg133arxiv2.tex` (`arXiv:2402.08378v2`):
* Section 3, Corollaries `\label{eq:cor1}`–`\label{eq:cor3}` and `\label{eq:2cor1}`.
* Section 5 ("A question answered in the negative").

## Formalization Notes

Formalizes the disproofs and sharp repairs for Errata 1, 2,
and 3 (Section 5 candidate $x/(x+1) + x/(x+3)$ at $r = 1/4$).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2402_08378

/-! ### Derivative formula (`eq:cor3`) and sharp repairs of `eq:cor1` and `eq:2cor1` -/

private lemma one_add_pos_of_gt_max {r x : ℝ} (hr : 0 < r) (hx : max (-1) (-r⁻¹) < x) :
    -1 < x ∧ 0 < 1 + x ∧ 0 < 1 + r * x := by
  have hx1 : -1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx2 : -r⁻¹ < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hr0 : 1 + r * (-r⁻¹) = 0 := by field_simp [hr.ne']; ring
  exact ⟨hx1, by linarith, by linarith [mul_lt_mul_of_pos_left hx2 hr]⟩

/-- For $r > 0$, $x > \max(-1, -1/r)$, and $x \neq 0$, `bergFnReal r` is differentiable at $x$
with derivative $(\log(1+x)\frac{r}{1+rx} - \log(1+rx)\frac{1}{1+x}) / \log^2(1+x)$. -/
theorem hasDerivAt_bergFnReal_of_ne_zero {r x : ℝ} (hr : 0 < r)
    (hx : max (-1) (-r⁻¹) < x) (hx0 : x ≠ 0) :
    HasDerivAt (bergFnReal r)
      ((Real.log (1 + x) * (r / (1 + r * x)) - Real.log (1 + r * x) * (1 / (1 + x))) /
        Real.log (1 + x) ^ 2) x := by
  obtain ⟨_, h1x, h1rx⟩ := one_add_pos_of_gt_max hr hx
  have hlogx : Real.log (1 + x) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one h1x (fun h ↦ hx0 (by linarith))
  have hd_num : HasDerivAt (fun y : ℝ ↦ Real.log (1 + r * y)) (r / (1 + r * x)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + r * y) r x := by
      simpa using ((hasDerivAt_id x).const_mul r).const_add 1
    simpa [div_eq_mul_inv] using hlin.log h1rx.ne'
  have hd_den : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    simpa [div_eq_mul_inv] using hlin.log h1x.ne'
  refine ((hd_num.div hd_den hlogx).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
  exact bergFnReal_of_ne_zero r hy

/-- Equation `\label{eq:cor3}`: away from $x = 0$,
$f_r'(x)\log^2(1 + x) = \log(1 + x)\frac{r}{1 + r x} - \log(1 + r x)\frac{1}{1 + x}$. -/
theorem deriv_bergFnReal_mul_log_sq {r x : ℝ} (hr : 0 < r) (hx : max (-1) (-r⁻¹) < x)
    (hx0 : x ≠ 0) :
    deriv (bergFnReal r) x * Real.log (1 + x) ^ 2 =
      Real.log (1 + x) * (r / (1 + r * x)) - Real.log (1 + r * x) * (1 / (1 + x)) := by
  obtain ⟨_, h1x, _⟩ := one_add_pos_of_gt_max hr hx
  have hlogx : Real.log (1 + x) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one h1x (fun h ↦ hx0 (by linarith))
  rw [(hasDerivAt_bergFnReal_of_ne_zero hr hx hx0).deriv]
  field_simp [hlogx]

private lemma hasDerivAt_one_add_mul_log_div {y : ℝ} (hy1 : -1 < y) (hy0 : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ if t = 0 then 1 else (1 + t) * Real.log (1 + t) / t)
      ((y - Real.log (1 + y)) / y ^ 2) y := by
  have h1y : 0 < 1 + y := by linarith
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 y := by
    simpa using (hasDerivAt_id y).const_add 1
  have hd_num : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
      (Real.log (1 + y) + 1) y := by
    refine (hd_lin.mul (hd_lin.log h1y.ne')).congr_deriv ?_
    rw [one_mul, mul_one_div_cancel h1y.ne']
  refine ((hd_num.div (hasDerivAt_id y) hy0).congr_deriv
    (by simp only [id_eq]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hy0] with t ht
  simp [ht]

private lemma continuousOn_one_add_mul_log_div :
    ContinuousOn (fun y : ℝ ↦ if y = 0 then 1 else (1 + y) * Real.log (1 + y) / y)
      (Ioi (-1 : ℝ)) := by
  intro y hy
  have hy1 : -1 < y := mem_Ioi.mp hy
  rcases eq_or_ne y 0 with rfl | hy0
  · refine ContinuousAt.continuousWithinAt ?_
    rw [← continuousWithinAt_compl_self]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using hlin.log (by norm_num)
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have h1 : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[≠] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ ↦ 1 + t) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field, div_eq_mul_inv]
    have hlim : Tendsto (fun t : ℝ ↦ (1 + t) * (Real.log (1 + t) / t)) (𝓝[≠] 0) (𝓝 1) := by
      simpa using h1.mul h2
    change Tendsto (fun t : ℝ ↦ if t = 0 then 1 else (1 + t) * Real.log (1 + t) / t)
      (𝓝[≠] 0) (𝓝 (if (0 : ℝ) = 0 then 1 else (1 + 0) * Real.log (1 + 0) / 0))
    simp only [↓reduceIte]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp [ht, mul_div_assoc]
  · have h1y : 0 < 1 + y := by linarith
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t) / t) y := by
      refine ContinuousAt.div ?_ continuousAt_id hy0
      exact (continuousAt_const.add continuousAt_id).mul
        ((Real.continuousAt_log h1y.ne').comp (continuousAt_const.add continuousAt_id))
    refine (hcont.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [isOpen_ne.mem_nhds hy0] with t ht
    simp [ht]

/-- The auxiliary function $y \mapsto (1 + y)\log(1 + y)/y$ (extended by $1$ at $y = 0$) is
strictly increasing on $(-1, \infty)$. -/
theorem strictMonoOn_one_add_mul_log_div :
    StrictMonoOn (fun y : ℝ ↦ if y = 0 then 1 else (1 + y) * Real.log (1 + y) / y)
      (Ioi (-1 : ℝ)) := by
  let φ : ℝ → ℝ := fun y ↦ if y = 0 then 1 else (1 + y) * Real.log (1 + y) / y
  have hderiv_pos : ∀ y : ℝ, -1 < y → y ≠ 0 → 0 < deriv φ y := fun y hy1 hy0 ↦ by
    rw [(hasDerivAt_one_add_mul_log_div hy1 hy0).deriv]
    have hlog := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + y) (fun h ↦ hy0 (by linarith))
    exact div_pos (by linarith) (sq_pos_of_ne_zero hy0)
  have hmono_neg : StrictMonoOn φ (Ioc (-1 : ℝ) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc (-1) 0)
      (continuousOn_one_add_mul_log_div.mono Ioc_subset_Ioi_self) fun y hy ↦ ?_
    rw [interior_Ioc] at hy; exact hderiv_pos y hy.1 hy.2.ne
  have hmono_pos : StrictMonoOn φ (Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuousOn_one_add_mul_log_div.mono (Ici_subset_Ioi.mpr (by norm_num))) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    exact hderiv_pos y (by linarith [mem_Ioi.mp hy]) (mem_Ioi.mp hy).ne'
  intro a ha b hb hab
  rcases le_or_gt b 0 with hb0 | hb0
  · exact hmono_neg ⟨ha, hab.le.trans hb0⟩ ⟨hb, hb0⟩ hab
  · rcases le_or_gt 0 a with ha0 | ha0
    · exact hmono_pos ha0 hb0.le hab
    · exact (hmono_neg ⟨ha, ha0.le⟩ ⟨by norm_num, le_rfl⟩ ha0).trans
        (hmono_pos le_rfl hb0.le hb0)

private lemma bergFnReal_pos_of_gt {r x : ℝ} (hr : 0 < r) (hx : max (-1) (-r⁻¹) < x) :
    0 < bergFnReal r x := by
  obtain ⟨hx1, h1x, h1rx⟩ := one_add_pos_of_gt_max hr hx
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [bergFnReal_of_ne_zero r hx_neg.ne]
    exact div_pos_of_neg_of_neg (Real.log_neg h1rx (by nlinarith)) (Real.log_neg h1x (by linarith))
  · simp [hr]
  · rw [bergFnReal_of_ne_zero r hx_pos.ne']
    exact div_pos (Real.log_pos (by nlinarith)) (Real.log_pos (by linarith))

private lemma phi_scale_pos {r x : ℝ} (hr : 0 < r) (hx : max (-1) (-r⁻¹) < x) (hx0 : x ≠ 0) :
    0 < r / (1 + r * x) * (x / Real.log (1 + x)) ∧
      1 + x ≠ 0 ∧ 1 + r * x ≠ 0 ∧ Real.log (1 + x) ≠ 0 := by
  obtain ⟨hx1, h1x, h1rx⟩ := one_add_pos_of_gt_max hr hx
  have hlogx : Real.log (1 + x) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one h1x (fun h ↦ hx0 (by linarith))
  refine ⟨mul_pos (div_pos hr h1rx) ?_, h1x.ne', h1rx.ne', hlogx⟩
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · exact div_pos_of_neg_of_neg hx_neg (Real.log_neg h1x (by linarith))
  · exact div_pos hx_pos (Real.log_pos (by linarith))

private lemma bergFnReal_lt_ratio_of_phi_lt {r x : ℝ} (hr : 0 < r)
    (hx : max (-1) (-r⁻¹) < x) (hx0 : x ≠ 0)
    (hphi : ((1 + r * x) * Real.log (1 + r * x) / (r * x)) <
      ((1 + x) * Real.log (1 + x) / x)) :
    bergFnReal r x < r * (1 + x) / (1 + r * x) := by
  obtain ⟨hmul, _, h1rx, hlogx⟩ := phi_scale_pos hr hx hx0
  rw [bergFnReal_of_ne_zero r hx0]
  convert mul_lt_mul_of_pos_right hphi hmul using 1 <;> field_simp [hr.ne', hx0, h1rx, hlogx]

private lemma ratio_lt_bergFnReal_of_lt_phi {r x : ℝ} (hr : 0 < r)
    (hx : max (-1) (-r⁻¹) < x) (hx0 : x ≠ 0)
    (hphi : ((1 + x) * Real.log (1 + x) / x) <
      ((1 + r * x) * Real.log (1 + r * x) / (r * x))) :
    r * (1 + x) / (1 + r * x) < bergFnReal r x := by
  obtain ⟨hmul, _, h1rx, hlogx⟩ := phi_scale_pos hr hx hx0
  rw [bergFnReal_of_ne_zero r hx0]
  convert mul_lt_mul_of_pos_right hphi hmul using 1 <;> field_simp [hr.ne', hx0, h1rx, hlogx]

/-- Sharp repair of `\label{eq:cor1}` for $0 < r < 1$: positivity holds on $(-1, \infty)$,
$f_r(x) < r\frac{1+x}{1+rx}$ holds for $x > 0$, equality holds at $x = 0$, and
$r\frac{1+x}{1+rx} < f_r(x)$ holds on $(-1, 0)$. -/
theorem bergFnReal_cor1_sharp {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ x : ℝ, -1 < x → 0 < bergFnReal r x) ∧
      (∀ x : ℝ, 0 < x → bergFnReal r x < r * (1 + x) / (1 + r * x)) ∧
      bergFnReal r 0 = r * (1 + 0) / (1 + r * 0) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 0, r * (1 + x) / (1 + r * x) < bergFnReal r x) := by
  have hinv1 : -r⁻¹ < -1 := by linarith [(one_lt_inv₀ hr0).mpr hr1]
  have hmax : max (-1) (-r⁻¹) = -1 := max_eq_left hinv1.le
  refine ⟨fun x hx ↦ bergFnReal_pos_of_gt hr0 (hmax.symm ▸ hx), fun x hx ↦ ?_, by simp,
    fun x hx ↦ ?_⟩
  · have hrx_pos : 0 < r * x := mul_pos hr0 hx
    have hphi := strictMonoOn_one_add_mul_log_div (by linarith : -1 < r * x)
      (by linarith : -1 < x) (by nlinarith)
    simp only [hrx_pos.ne', hx.ne', ↓reduceIte] at hphi
    refine bergFnReal_lt_ratio_of_phi_lt hr0 (hmax.symm ▸ (by linarith : -1 < x)) hx.ne' hphi
  · have hrx_neg : r * x < 0 := mul_neg_of_pos_of_neg hr0 hx.2
    have hphi := strictMonoOn_one_add_mul_log_div hx.1 (by nlinarith [hx.1] : -1 < r * x)
      (by nlinarith [hx.2])
    simp only [hx.2.ne, hrx_neg.ne, ↓reduceIte] at hphi
    exact ratio_lt_bergFnReal_of_lt_phi hr0 (hmax.symm ▸ hx.1) hx.2.ne hphi

/-- Disproof of the unrestricted Equation `\label{eq:cor1}`: the strict inequality fails on
$(-1, 0)$ (witnessed at $r = 1/2, x = -1/2$) and also fails at $x = 0$ where equality holds. -/
theorem eq_cor1_counterexample :
    ¬ (∀ r ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, -1 < x → bergFnReal r x < r * (1 + x) / (1 + r * x)) := by
  intro h
  have hlt := h (1 / 2) ⟨by norm_num, by norm_num⟩ (-1 / 2) (by norm_num)
  have hgt := (bergFnReal_cor1_sharp (r := 1 / 2) (by norm_num) (by norm_num)).2.2.2
    (-1 / 2) ⟨by norm_num, by norm_num⟩
  linarith

/-- Sharp repair of `\label{eq:2cor1}` for $r > 1$: $r\frac{1+x}{1+rx} < f_r(x)$ holds for
$x > 0$, equality holds at $x = 0$, and $f_r(x) < r\frac{1+x}{1+rx}$ holds on $(-1/r, 0)$. -/
theorem bergFnReal_2cor1_sharp {r : ℝ} (hr : 1 < r) :
    (∀ x : ℝ, 0 < x → r * (1 + x) / (1 + r * x) < bergFnReal r x) ∧
      bergFnReal r 0 = r * (1 + 0) / (1 + r * 0) ∧
      (∀ x ∈ Ioo (-r⁻¹) 0, bergFnReal r x < r * (1 + x) / (1 + r * x)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
  have hinv1 : -1 < -r⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hr]
  have hmax : max (-1) (-r⁻¹) = -r⁻¹ := max_eq_right hinv1.le
  refine ⟨fun x hx ↦ ?_, by simp, fun x hx ↦ ?_⟩
  · have hrx_pos : 0 < r * x := mul_pos hr0 hx
    have hphi := strictMonoOn_one_add_mul_log_div (by linarith : -1 < x)
      (by linarith : -1 < r * x) (by nlinarith)
    simp only [hx.ne', hrx_pos.ne', ↓reduceIte] at hphi
    exact ratio_lt_bergFnReal_of_lt_phi hr0
      (hmax.symm ▸ (by linarith [hinv_pos])) hx.ne' hphi
  · have h1rx : 0 < 1 + r * x := by
      have hr_id : 1 + r * (-r⁻¹) = 0 := by field_simp [hr0.ne']; ring
      linarith [mul_lt_mul_of_pos_left hx.1 hr0]
    have hrx_neg : r * x < 0 := mul_neg_of_pos_of_neg hr0 hx.2
    have hphi := strictMonoOn_one_add_mul_log_div (by linarith : -1 < r * x)
      (hinv1.trans hx.1) (by nlinarith [hx.2])
    simp only [hrx_neg.ne, hx.2.ne, ↓reduceIte] at hphi
    exact bergFnReal_lt_ratio_of_phi_lt hr0 (hmax.symm ▸ hx.1) hx.2.ne hphi

/-- Disproof of the unrestricted Equation `\label{eq:2cor1}`: the strict inequality fails on
$(-1/r, 0)$ (witnessed at $r = 2, x = -1/4$) and also fails at $x = 0$. -/
theorem eq_2cor1_counterexample :
    ¬ (∀ r : ℝ, 1 < r → ∀ x : ℝ, -r⁻¹ < x → bergFnReal r x > r * (1 + x) / (1 + r * x)) := by
  intro h
  have hgt := h 2 (by norm_num) (-1 / 4) (by norm_num)
  have hlt := (bergFnReal_2cor1_sharp (r := 2) (by norm_num)).2.2
    (-1 / 4) ⟨by norm_num, by norm_num⟩
  linarith

/-! ### Section 5 necessity: `f(0) = 0` or `f` is constant -/

private lemma norm_mul_div_add_le_stieltjesWeight {z : ℂ} (hz : 0 < z.im) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (t : ℝ≥0) :
    ‖((r : ℂ) * z) / ((r : ℂ) * z + (t : ℂ))‖ ≤
      max (4 * ‖z‖) ((1 + max 1 (2 * ‖z‖)) * ‖z‖ / z.im) * TauCeti.stieltjesWeight t := by
  let M : ℝ := max 1 (2 * ‖z‖)
  let C : ℝ := max (4 * ‖z‖) ((1 + M) * ‖z‖ / z.im)
  have hnum : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have him_le : r * z.im ≤ ‖(r : ℂ) * z + (t : ℂ)‖ := by
    have him : ((r : ℂ) * z + (t : ℂ)).im = r * z.im := by simp
    calc r * z.im = |r * z.im| := (abs_of_pos (mul_pos hr0 hz)).symm
      _ = |((r : ℂ) * z + (t : ℂ)).im| := by rw [him]
      _ ≤ ‖(r : ℂ) * z + (t : ℂ)‖ := Complex.abs_im_le_norm _
  rw [norm_div, hnum, TauCeti.stieltjesWeight_apply]
  by_cases ht : (t : ℝ) ≤ M
  · have hdiv1 : r * ‖z‖ / ‖(r : ℂ) * z + (t : ℂ)‖ ≤ ‖z‖ / z.im := by
      calc r * ‖z‖ / ‖(r : ℂ) * z + (t : ℂ)‖
          ≤ r * ‖z‖ / (r * z.im) :=
            div_le_div_of_nonneg_left (mul_nonneg hr0.le (norm_nonneg _)) (mul_pos hr0 hz) him_le
        _ = ‖z‖ / z.im := by field_simp [hr0.ne']
    calc r * ‖z‖ / ‖(r : ℂ) * z + (t : ℂ)‖
        ≤ ‖z‖ / z.im := hdiv1
      _ = ((1 + M) * ‖z‖ / z.im) * (1 + M)⁻¹ := by
          have hM_ne : (1 + M : ℝ) ≠ 0 := by positivity
          field_simp [hM_ne]
      _ ≤ C * (1 + (t : ℝ))⁻¹ :=
        mul_le_mul (le_max_right _ _) (inv_anti₀ (by positivity) (by linarith))
          (by positivity) (le_trans (by positivity) (le_max_left _ _))
  · push Not at ht
    have hM1 : 1 < (t : ℝ) := lt_of_le_of_lt (le_max_left 1 _) ht
    have hM2 : 2 * ‖z‖ < (t : ℝ) := lt_of_le_of_lt (le_max_right _ (2 * ‖z‖)) ht
    have htri : (t : ℝ) / 2 ≤ ‖(r : ℂ) * z + (t : ℂ)‖ := by
      have hsub := norm_sub_le ((t : ℂ) + (r : ℂ) * z) ((r : ℂ) * z)
      have hnt : ‖(t : ℂ)‖ = (t : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg t.coe_nonneg]
      have hrz_le : r * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) hr1
      rw [add_sub_cancel_right, hnt, add_comm ((t : ℂ))] at hsub
      linarith [hnum]
    have ht_pos : 0 < (t : ℝ) := by linarith
    calc r * ‖z‖ / ‖(r : ℂ) * z + (t : ℂ)‖
        ≤ ‖z‖ / ((t : ℝ) / 2) :=
          div_le_div₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg z) hr1)
            (by positivity) htri
      _ = (4 * ‖z‖) * (2 * (t : ℝ))⁻¹ := by field_simp [ht_pos.ne']; ring
      _ ≤ C * (1 + (t : ℝ))⁻¹ :=
        mul_le_mul (le_max_left _ _) (inv_anti₀ (by positivity) (by linarith))
          (by positivity) (le_trans (by positivity) (le_max_left _ _))

/-- Section 5 necessity: if $f$ is a complete Bernstein function such that for every
$r \in (0, 1)$ the ratio $x \mapsto f(rx)/f(x)$ agrees on $(0, \infty)$ with a complete Bernstein
function, then either $f(0) = 0$ or $f$ is constant on $[0, \infty)$. -/
theorem eqOn_const_of_isCompleteBernsteinFunction_ratio {f : ℝ → ℝ}
    (hf : TauCeti.IsCompleteBernsteinFunction f)
    (hratio : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ h : ℝ → ℝ,
      TauCeti.IsCompleteBernsteinFunction h ∧ EqOn h (fun x ↦ f (r * x) / f x) (Ioi 0)) :
    f 0 = 0 ∨ ∃ c : ℝ, EqOn f (fun _ ↦ c) (Ici 0) := by
  by_cases hf0 : f 0 = 0
  · exact Or.inl hf0
  refine Or.inr ⟨f 1, ?_⟩
  obtain ⟨a, b, μ, hrep⟩ := TauCeti.isCompleteBernsteinFunction_iff.mp hf
  have hμ0 : μ {0} = 0 := hrep.measure_singleton_zero
  have hμ : Integrable TauCeti.stieltjesWeight μ := hrep.integrable_weight
  have ha_pos : (0 : ℝ) < a := by
    have h0 : 0 ≤ f 0 := hf.isBernsteinFunction.nonneg le_rfl
    linarith [lt_of_le_of_ne h0 (Ne.symm hf0), hrep.apply_zero]
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha_pos
  let S : ℂ → ℂ := fun z ↦ ((a : ℝ) : ℂ) / z + ((b : ℝ) : ℂ) + ∫ t : ℝ≥0, (z + (t : ℂ))⁻¹ ∂μ
  have hS_an : AnalyticOnNhd ℂ S slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_slitPlane
    have hd1 : HasDerivAt (fun w : ℂ ↦ ((a : ℝ) : ℂ) / w + ((b : ℝ) : ℂ))
        (-((a : ℝ) : ℂ) / z ^ 2) z := by
      simpa [div_eq_mul_inv, neg_mul] using
        ((hasDerivAt_inv (slitPlane_ne_zero hz)).const_mul ((a : ℝ) : ℂ)).add_const ((b : ℝ) : ℂ)
    have hd2 := TauCeti.hasDerivAt_integral_inv_add hμ hz
    exact (hd1.add hd2).differentiableAt.differentiableWithinAt
  have hS_ext : EqOn S (TauCeti.stieltjesExtension μ a b) slitPlane := by
    refine hrep.representsStieltjes_div.eqOn_stieltjesExtension hS_an fun t ht ↦ ?_
    simp only [S]
    rw [hrep.representsStieltjes_div.eq_div_add_add_integral_inv_add ht]
    push_cast [← integral_complex_ofReal]
    rfl
  let F : ℂ → ℂ := fun z ↦ z * TauCeti.stieltjesExtension μ a b z
  have hF_an : AnalyticOnNhd ℂ F slitPlane :=
    analyticOnNhd_id.mul TauCeti.analyticOnNhd_stieltjesExtension
  have hF_real : ∀ t : ℝ, 0 < t → F t = f t := fun t ht ↦ hrep.ofReal_mul_stieltjesExtension ht
  have hF_ne : ∀ z ∈ slitPlane, F z ≠ 0 := fun z hz ↦
    mul_ne_zero (slitPlane_ne_zero hz) fun h0 ↦
      ha_ne ((TauCeti.stieltjesExtension_eq_zero_iff hμ hz).mp h0).1
  have hF_eq : ∀ z ∈ slitPlane,
      F z = (a : ℂ) + (b : ℂ) * z + ∫ t : ℝ≥0, z / (z + (t : ℂ)) ∂μ := by
    intro z hz
    have hmul_int : z * ∫ t : ℝ≥0, (z + (t : ℂ))⁻¹ ∂μ =
        ∫ t : ℝ≥0, z / (z + (t : ℂ)) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [div_eq_mul_inv])
    change z * TauCeti.stieltjesExtension μ a b z = _
    rw [← hS_ext hz]
    simp only [S]
    rw [mul_add, mul_add, mul_div_cancel₀ _ (slitPlane_ne_zero hz),
      mul_comm z ((b : ℝ) : ℂ), hmul_int]
  have him_ratio : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ∀ r ∈ Ioo (0 : ℝ) 1,
      0 ≤ (F ((r : ℂ) * z) / F z).im := by
    intro z hz r hr
    obtain ⟨h_r, hh_cbf, hh_eq⟩ := hratio r hr
    obtain ⟨H_r, hH_an, hH_real, hH_im⟩ := hh_cbf.exists_analyticOnNhd_slitPlane
    let Q_r : ℂ → ℂ := fun w ↦ F ((r : ℂ) * w) / F w
    have hQ_an : AnalyticOnNhd ℂ Q_r slitPlane := fun w hw ↦
      ((hF_an _ (TauCeti.ofReal_mul_mem_slitPlane hr.1 hw)).comp
        (analyticAt_const.mul analyticAt_id)).div (hF_an w hw) (hF_ne w hw)
    have hHQ : EqOn H_r Q_r slitPlane := by
      refine hH_an.eqOn_slitPlane_of_ofReal_pos_eq hQ_an fun t ht ↦ ?_
      have hF_rt : F ((r : ℂ) * (t : ℂ)) = (f (r * t) : ℂ) := by
        rw [← Complex.ofReal_mul]; exact hF_real (r * t) (mul_pos hr.1 ht)
      rw [hH_real t ht]
      simp only [Q_r, hF_rt, hF_real t ht, ← Complex.ofReal_div, hh_eq (mem_Ioi.mpr ht)]
    have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hz.ne')
    change 0 ≤ (Q_r z).im; rw [← hHQ hz_slit]
    exact nonneg_of_mul_nonneg_right (hH_im z hz_slit) hz
  have him_inv : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ ((F z)⁻¹).im := by
    intro z hz
    have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hz.ne')
    let C : ℝ := max (4 * ‖z‖) ((1 + max 1 (2 * ‖z‖)) * ‖z‖ / z.im)
    have h_int_lim : Tendsto
        (fun r : ℝ ↦ ∫ t : ℝ≥0, ((r : ℂ) * z) / ((r : ℂ) * z + (t : ℂ)) ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h_ae_pos : ∀ᵐ t : ℝ≥0 ∂μ, 0 < (t : ℝ) := by
        rw [ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) hμ0
        rw [Set.mem_singleton_iff, ← NNReal.coe_eq_zero]
        exact le_antisymm (not_lt.mp ht) t.coe_nonneg
      have h_ev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
      have key := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (F := fun (r : ℝ) (t : ℝ≥0) ↦ ((r : ℂ) * z) / ((r : ℂ) * z + (t : ℂ)))
        (f := fun _ : ℝ≥0 ↦ (0 : ℂ)) (bound := fun t : ℝ≥0 ↦ C * TauCeti.stieltjesWeight t)
        (μ := μ) (l := 𝓝[>] (0 : ℝ))
        (h_ev.mono fun r _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
        (h_ev.mono fun r hr ↦ ae_of_all μ fun t ↦
          norm_mul_div_add_le_stieltjesWeight hz hr.1 hr.2.le t)
        (hμ.const_mul C) ?_
      · simpa using key
      · filter_upwards [h_ae_pos] with t ht
        have hnum : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * z) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hdiv := hnum.div (by simpa using hnum.add tendsto_const_nhds :
          Tendsto (fun r : ℝ ↦ (r : ℂ) * z + (t : ℂ)) (𝓝[>] 0) (𝓝 (t : ℂ)))
          (Complex.ofReal_ne_zero.mpr ht.ne')
        rw [zero_div] at hdiv; exact hdiv
    have hF_lim : Tendsto (fun r : ℝ ↦ F ((r : ℂ) * z)) (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)) := by
      have hc : ContinuousAt (fun r : ℝ ↦ (a : ℂ) + (b : ℂ) * ((r : ℂ) * z)) 0 := by fun_prop
      have hlin : Tendsto (fun r : ℝ ↦ (a : ℂ) + (b : ℂ) * ((r : ℂ) * z))
          (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)) := by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine (by simpa using hlin.add h_int_lim :
          Tendsto (fun r : ℝ ↦ (a : ℂ) + (b : ℂ) * ((r : ℂ) * z) +
            ∫ t : ℝ≥0, ((r : ℂ) * z) / ((r : ℂ) * z + (t : ℂ)) ∂μ)
            (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      exact (hF_eq _ (TauCeti.ofReal_mul_mem_slitPlane hr.1 hz_slit)).symm
    have hlim_nonneg : 0 ≤ ((a : ℂ) / F z).im := ge_of_tendsto
      (Complex.continuous_im.continuousAt.tendsto.comp (hF_lim.div_const (F z)))
      (by filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr; exact him_ratio z hz r hr)
    rw [div_eq_mul_inv, Complex.im_ofReal_mul] at hlim_nonneg
    exact nonneg_of_mul_nonneg_right hlim_nonneg ha_pos
  have hinv_cbf : TauCeti.IsCompleteBernsteinFunction (fun x ↦ (f x)⁻¹) := by
    rw [TauCeti.isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
    refine ⟨(hf.isBernsteinFunction.continuousOn.continuousWithinAt
      (mem_Ici.mpr le_rfl)).inv₀ hf0, fun t ht ↦
      inv_nonneg.mpr (hf.isBernsteinFunction.nonneg ht.le), fun z ↦ (F z)⁻¹,
      hF_an.inv hF_ne, fun t ht ↦ ?_, him_inv⟩
    dsimp only; rw [hF_real t ht, Complex.ofReal_inv]
  have hf_cm := (by simpa [inv_inv] using hinv_cbf.isStieltjesFunction_inv :
    TauCeti.IsStieltjesFunction f).isCompletelyMonotoneOnIoi
  have hf_anti : AntitoneOn f (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (hf.isBernsteinFunction.continuousOn.mono Ioi_subset_Ici_self)
      (hf.isBernsteinFunction.differentiableOn.mono (by rw [interior_Ioi])) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; exact hf_cm.deriv_nonpos ht
  have hf_mono := hf.isBernsteinFunction.monotoneOn
  have heq_Ioi : EqOn f (fun _ ↦ f 1) (Ioi 0) := fun x hx ↦ by
    rcases le_total x 1 with hx1 | hx1
    · exact le_antisymm (hf_mono (Ioi_subset_Ici_self hx) (by norm_num) hx1)
        (hf_anti hx (by norm_num) hx1)
    · exact le_antisymm (hf_anti (by norm_num) hx hx1)
        (hf_mono (by norm_num) (Ioi_subset_Ici_self hx) hx1)
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
  · have h_tend0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (continuousWithinAt_Ioi_iff_Ici.mpr
        (hf.isBernsteinFunction.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl))).tendsto
    have h_tend1 : Tendsto f (𝓝[>] 0) (𝓝 (f 1)) :=
      (tendsto_const_nhds (x := f 1)).congr' (heq_Ioi.symm.eventuallyEq_of_mem self_mem_nhdsWithin)
    exact tendsto_nhds_unique' (nhdsGT_neBot 0) h_tend0 h_tend1
  · exact heq_Ioi (mem_Ioi.mpr hx_pos)

/-- Direct version of Section 5 necessity assuming $x \mapsto f(rx)/f(x)$ itself is a complete
Bernstein function for all $r \in (0, 1)$. -/
theorem eqOn_const_of_isCompleteBernsteinFunction_div {f : ℝ → ℝ}
    (hf : TauCeti.IsCompleteBernsteinFunction f)
    (hdiv : ∀ r ∈ Ioo (0 : ℝ) 1,
      TauCeti.IsCompleteBernsteinFunction (fun x ↦ f (r * x) / f x)) :
    f 0 = 0 ∨ ∃ c : ℝ, EqOn f (fun _ ↦ c) (Ici 0) :=
  eqOn_const_of_isCompleteBernsteinFunction_ratio hf fun r hr ↦
    ⟨fun x ↦ f (r * x) / f x, hdiv r hr, fun _ _ ↦ rfl⟩

/-! ### Section 5 Erratum 3 and genuine counterexample -/

/-- Berg's Section 5 candidate function $x \mapsto \frac{x}{x + 1} + \frac{x}{x + 3}$. -/
def bergSection5CounterexampleCandidate (x : ℝ) : ℝ :=
  x / (x + 1) + x / (x + 3)

/-- Definitional unfolding of `bergSection5CounterexampleCandidate`. -/
theorem bergSection5CounterexampleCandidate_def :
    bergSection5CounterexampleCandidate = fun x : ℝ ↦ x / (x + 1) + x / (x + 3) := by rfl

@[simp]
theorem bergSection5CounterexampleCandidate_apply (x : ℝ) :
    bergSection5CounterexampleCandidate x = x / (x + 1) + x / (x + 3) := by rfl

/-- Berg's Section 5 candidate $x/(x+1) + x/(x+3)$ is a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_bergSection5CounterexampleCandidate :
    TauCeti.IsCompleteBernsteinFunction bergSection5CounterexampleCandidate := by
  have h1 := TauCeti.isCompleteBernsteinFunction_div_add zero_lt_one
  have h3 := TauCeti.isCompleteBernsteinFunction_div_add (by norm_num : (0 : ℝ) < 3)
  exact (h1.add h3).congr fun x _ ↦ by simp [bergSection5CounterexampleCandidate_def]

/-- Rational form of $f(x/4)/f(x)$ for $f(x) = x/(x+1) + x/(x+3)$:
$\frac{(x+1)(x+3)(x+8)}{(x+2)(x+4)(x+12)}$ (extended continuously at $x = 0$ to $1/4$). -/
def bergSection5ClaimedRatio (x : ℝ) : ℝ :=
  (x + 1) * (x + 3) * (x + 8) / ((x + 2) * (x + 4) * (x + 12))

/-- Definitional unfolding of `bergSection5ClaimedRatio`. -/
theorem bergSection5ClaimedRatio_def :
    bergSection5ClaimedRatio =
      fun x : ℝ ↦ (x + 1) * (x + 3) * (x + 8) / ((x + 2) * (x + 4) * (x + 12)) := by rfl

@[simp]
theorem bergSection5ClaimedRatio_apply (x : ℝ) :
    bergSection5ClaimedRatio x =
      (x + 1) * (x + 3) * (x + 8) / ((x + 2) * (x + 4) * (x + 12)) := by rfl

/-- On $(0, \infty)$, `bergSection5ClaimedRatio` agrees with
$f(x/4)/f(x)$ for $f(x) = x/(x+1) + x/(x+3)$ (whereas at $x = 0$ Lean's totalized $0/0 = 0 \neq
1/4$). -/
theorem eqOn_bergSection5ClaimedRatio :
    EqOn bergSection5ClaimedRatio
      (fun x ↦ bergSection5CounterexampleCandidate (x / 4) /
        bergSection5CounterexampleCandidate x)
      (Ioi 0) := by
  intro x hx
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have hden : x / (x + 1) + x / (x + 3) ≠ 0 := by positivity
  simp only [bergSection5ClaimedRatio_apply, bergSection5CounterexampleCandidate_apply]
  field_simp [hx_pos.ne', hden]
  ring

/-- Partial-fraction decomposition stated in Section 5 of the paper on $[0, \infty)$:
$\frac{(x+1)(x+3)(x+8)}{(x+2)(x+4)(x+12)} = 1 - \frac{3/10}{x+2} - \frac{3/4}{x+4} -
\frac{99/20}{x+12}$. -/
theorem bergSection5ClaimedRatio_eq_partial_fraction :
    EqOn bergSection5ClaimedRatio
      (fun x ↦ 1 - (3 / 10) / (x + 2) - (3 / 4) / (x + 4) - (99 / 20) / (x + 12)) (Ici 0) := by
  intro x hx
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  rw [bergSection5ClaimedRatio_apply]
  field_simp
  ring

/-- Positive complete-Bernstein decomposition of `bergSection5ClaimedRatio` on $[0, \infty)$:
$\frac{1}{4} + \frac{3}{20}\frac{x}{x+2} + \frac{3}{16}\frac{x}{x+4} +
\frac{33}{80}\frac{x}{x+12}$. -/
theorem bergSection5ClaimedRatio_eq_cbf_sum :
    EqOn bergSection5ClaimedRatio
      (fun x ↦ 1 / 4 + (3 / 20) * (x / (x + 2)) + (3 / 16) * (x / (x + 4)) +
        (33 / 80) * (x / (x + 12)))
      (Ici 0) := by
  intro x hx
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  rw [bergSection5ClaimedRatio_apply]
  field_simp
  ring

/-- Refutation of Berg's Section 5 claim (Erratum 3): the ratio function
$(x+1)(x+3)(x+8)/((x+2)(x+4)(x+12))$ IS a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_bergSection5ClaimedRatio :
    TauCeti.IsCompleteBernsteinFunction bergSection5ClaimedRatio := by
  have hterm : ∀ c a : ℝ, 0 ≤ c → 0 < a →
      TauCeti.IsCompleteBernsteinFunction (fun x : ℝ ↦ c * (x / (x + a))) := by
    intro c a hc ha
    simpa [Pi.smul_def, smul_eq_mul] using (TauCeti.isCompleteBernsteinFunction_div_add ha).smul hc
  have hc := TauCeti.isCompleteBernsteinFunction_const (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hsum := (hc.add (hterm (3 / 20) 2 (by norm_num) (by norm_num))).add
    ((hterm (3 / 16) 4 (by norm_num) (by norm_num)).add
      (hterm (33 / 80) 12 (by norm_num) (by norm_num)))
  refine hsum.congr fun x hx ↦ ?_
  rw [bergSection5ClaimedRatio_eq_cbf_sum hx]
  simp only [Pi.add_apply]
  ring

/-- Genuine Section 5 counterexample function $g(x) = \frac{x}{x + 1} + \frac{x}{x + 5}$. -/
def bergRatioCounterexample (x : ℝ) : ℝ :=
  x / (x + 1) + x / (x + 5)

/-- Definitional unfolding of `bergRatioCounterexample`. -/
theorem bergRatioCounterexample_def :
    bergRatioCounterexample = fun x : ℝ ↦ x / (x + 1) + x / (x + 5) := by rfl

@[simp]
theorem bergRatioCounterexample_apply (x : ℝ) :
    bergRatioCounterexample x = x / (x + 1) + x / (x + 5) := by rfl

/-- `bergRatioCounterexample` ($x/(x+1) + x/(x+5)$) is a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_bergRatioCounterexample :
    TauCeti.IsCompleteBernsteinFunction bergRatioCounterexample :=
  ((TauCeti.isCompleteBernsteinFunction_div_add zero_lt_one).add
    (TauCeti.isCompleteBernsteinFunction_div_add (by norm_num : (0 : ℝ) < 5))).congr
    fun _ _ ↦ by simp [bergRatioCounterexample_def]

/-- No complete Bernstein function can agree on $(0, \infty)$ with $g(x/2)/g(x)$ for
$g(x) = x/(x+1) + x/(x+5)$, because its unique holomorphic slit-plane extension
$\frac{(z+1)(z+5)(z+6)}{(z+2)(z+3)(z+10)}$ has strictly negative imaginary part at
$z_0 = -3 + \frac{i}{10} \in \mathbb{H}$. -/
theorem not_isCompleteBernsteinFunction_bergRatioCounterexample_half :
    ∀ h : ℝ → ℝ,
      EqOn h (fun x ↦ bergRatioCounterexample ((1 / 2 : ℝ) * x) / bergRatioCounterexample x)
        (Ioi 0) →
      ¬ TauCeti.IsCompleteBernsteinFunction h := by
  intro h hh_eq hh_cbf
  obtain ⟨G, hG_an, hG_real, hG_im⟩ := hh_cbf.exists_analyticOnNhd_slitPlane
  let R : ℂ → ℂ := fun z ↦ (z + 1) * (z + 5) * (z + 6) / ((z + 2) * (z + 3) * (z + 10))
  have hadd_ne : ∀ (c : ℝ) (hc : 0 < c) {z : ℂ}, z ∈ slitPlane → z + (c : ℂ) ≠ 0 := by
    intro c hc z hz h0
    have hz_eq : z = -(c : ℂ) := eq_neg_of_add_eq_zero_left h0
    rcases Complex.mem_slitPlane_iff.mp hz with hre | him
    · simp only [hz_eq, Complex.neg_re, Complex.ofReal_re] at hre; linarith
    · simp only [hz_eq, Complex.neg_im, Complex.ofReal_im, neg_zero] at him; exact him rfl
  have hR_an : AnalyticOnNhd ℂ R slitPlane := fun z hz ↦ by
    have h2 : z + 2 ≠ 0 := by simpa using hadd_ne 2 (by norm_num) hz
    have h3 : z + 3 ≠ 0 := by simpa using hadd_ne 3 (by norm_num) hz
    have h10 : z + 10 ≠ 0 := by simpa using hadd_ne 10 (by norm_num) hz
    exact ((by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ (w + 1) * (w + 5) * (w + 6)) z).div
      (by fun_prop) (mul_ne_zero (mul_ne_zero h2 h3) h10))
  have hGR : EqOn G R slitPlane := by
    refine hG_an.eqOn_slitPlane_of_ofReal_pos_eq hR_an fun t ht ↦ ?_
    rw [hG_real t ht, hh_eq (mem_Ioi.mpr ht)]
    have hden_g : t / (t + 1) + t / (t + 5) ≠ 0 := by positivity
    have hreal :
        bergRatioCounterexample ((1 / 2 : ℝ) * t) / bergRatioCounterexample t =
          (t + 1) * (t + 5) * (t + 6) / ((t + 2) * (t + 3) * (t + 10)) := by
      simp only [bergRatioCounterexample_apply]
      have h1 : (1 / 2 : ℝ) * t + 1 ≠ 0 := by positivity
      have h5 : (1 / 2 : ℝ) * t + 5 ≠ 0 := by positivity
      field_simp [ht.ne', hden_g, h1, h5]
      ring
    dsimp only; rw [hreal]; simp only [R]; push_cast; rfl
  let z₀ : ℂ := (-3 : ℂ) + (1 / 10 : ℝ) * Complex.I
  have hz₀_im : 0 < z₀.im := by simp [z₀]
  have hz₀_slit : z₀ ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz₀_im.ne')
  have hG_nonneg : 0 ≤ (G z₀).im := nonneg_of_mul_nonneg_right (hG_im z₀ hz₀_slit) hz₀_im
  rw [hGR hz₀_slit] at hG_nonneg
  have hnum_eq : (z₀ + 1) * (z₀ + 5) * (z₀ + 6) =
      ((-1203 / 100 : ℝ) : ℂ) + ((-401 / 1000 : ℝ) : ℂ) * Complex.I := by
    simp only [z₀]; apply Complex.ext <;> norm_num
  have hden_eq : (z₀ + 2) * (z₀ + 3) * (z₀ + 10) =
      ((-6 / 100 : ℝ) : ℂ) + ((-701 / 1000 : ℝ) : ℂ) * Complex.I := by
    simp only [z₀]; apply Complex.ext <;> norm_num
  have hR_neg : (R z₀).im < 0 := by
    dsimp only [R]
    rw [hnum_eq, hden_eq, Complex.div_im]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
  linarith

/-- The unguarded quotient $x \mapsto g(x/2)/g(x)$ for $g(x) = x/(x+1) + x/(x+5)$ is not a
complete Bernstein function. -/
theorem not_isCompleteBernsteinFunction_bergRatioCounterexample_div :
    ¬ TauCeti.IsCompleteBernsteinFunction
      (fun x ↦ bergRatioCounterexample ((1 / 2 : ℝ) * x) / bergRatioCounterexample x) :=
  not_isCompleteBernsteinFunction_bergRatioCounterexample_half _ fun _ _ ↦ rfl

/-- The continuously extended quotient $x \mapsto g(x/2)/g(x)$ (with value $1/2$ at $x = 0$) for
$g(x) = x/(x+1) + x/(x+5)$ is not a complete Bernstein function. -/
theorem not_isCompleteBernsteinFunction_bergRatioCounterexample_ratio :
    ¬ TauCeti.IsCompleteBernsteinFunction
      (fun x ↦ if x = 0 then (1 / 2 : ℝ)
        else bergRatioCounterexample ((1 / 2 : ℝ) * x) / bergRatioCounterexample x) :=
  not_isCompleteBernsteinFunction_bergRatioCounterexample_half _ fun x hx ↦ by
    simp [(mem_Ioi.mp hx).ne']

/-- Negative answer to the Section 5 question: there exist a complete Bernstein function $f$ and
$r \in (0, 1)$ such that no complete Bernstein function agrees with $x \mapsto f(rx)/f(x)$ on
$(0, \infty)$. -/
theorem exists_isCompleteBernsteinFunction_and_not_isCompleteBernsteinFunction_ratio :
    ∃ f : ℝ → ℝ, ∃ r ∈ Ioo (0 : ℝ) 1, TauCeti.IsCompleteBernsteinFunction f ∧
      ∀ h : ℝ → ℝ, EqOn h (fun x ↦ f (r * x) / f x) (Ioi 0) →
        ¬ TauCeti.IsCompleteBernsteinFunction h :=
  ⟨bergRatioCounterexample, 1 / 2, ⟨by norm_num, by norm_num⟩,
    isCompleteBernsteinFunction_bergRatioCounterexample,
    not_isCompleteBernsteinFunction_bergRatioCounterexample_half⟩

/-- Direct witness of the negative Section 5 answer using the continuously extended quotient at
$x = 0$. -/
theorem exists_isCompleteBernsteinFunction_and_not_isCompleteBernsteinFunction_div :
    ∃ f : ℝ → ℝ, ∃ r ∈ Ioo (0 : ℝ) 1, TauCeti.IsCompleteBernsteinFunction f ∧
      ¬ TauCeti.IsCompleteBernsteinFunction
        (fun x ↦ if x = 0 then r else f (r * x) / f x) :=
  ⟨bergRatioCounterexample, 1 / 2, ⟨by norm_num, by norm_num⟩,
    isCompleteBernsteinFunction_bergRatioCounterexample,
    not_isCompleteBernsteinFunction_bergRatioCounterexample_ratio⟩

end Papers.arxiv_2402_08378

end

end
