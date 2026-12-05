module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Costa, "Approximations of the
   integral of a class of sinusoidal composite functions", arXiv:2401.08080 (v1),
   https://arxiv.org/abs/2401.08080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Composite Integration Rule, Initial Approximation, and Sine-Residual Kernel

This module formalizes the composite-function integration rule, its integration-by-parts
counterpart, the exact antiderivative $C(x) = \int_0^x \cos(\cos(t))\,\mathrm{d}t$, its initial
elementary approximation $\tilde{C}(x) = \tilde{P}(x) + \tilde{L}(x)$, and the entire
sine-residual power-series kernel $\Phi(v)$ governing the smooth extension and alternating
polynomial bounds of the periodic component $\tilde{P}(x)$.

## Main declarations

* **Composite integration rule and integration-by-parts counterpart**:
  `hasDerivAt_composite_quotient`, `intervalIntegral_comp_eq_div_deriv_sub_integral`,
  `intervalIntegral_comp_eq_antideriv_div_deriv_sub_integral`, `exists_const_antideriv_comp_eq`,
  `hasDerivAt_div_deriv_by_parts`, `intervalIntegral_div_deriv_eq`,
  `intervalIntegral_div_deriv_eq_antideriv_sub_integral`, `exists_const_antideriv_div_deriv_eq`.
* **Target integrand and exact integral**:
  `cosCos`, `cosCos_def`, `contDiff_cosCos`, `cosCos_neg`, `periodic_cosCos_pi`,
  `isLeast_pos_period_cosCos`, `sInf_pos_period_cosCos`,
  `exactIntegral`, `exactIntegral_def`, `exactIntegral_zero`, `hasDerivAt_exactIntegral`,
  `deriv_exactIntegral`, `contDiff_exactIntegral`, `exactIntegral_neg`,
  `intervalIntegral_cos_cos`.
* **Application to $\cos(\cos(x))$ and shared structure of $\sin(\cos(x))$ and $\cos(x)$**:
  `hasDerivAt_neg_inv_sin`, `deriv_neg_inv_sin`,
  `intervalIntegral_cos_cos_eq_neg_sin_cos_div_sin_sub`,
  `intervalIntegral_sin_cos_mul_deriv_neg_inv_sin_eq`,
  `sin_cos_eq_zero_iff`, `sin_cos_eq_zero_iff_exists_int`,
  `periodic_sin_cos_iff`, `periodic_sin_cos`, `isLeast_pos_period_cos`,
  `isLeast_pos_period_sin_cos`, `sInf_pos_period_sin_cos`, `sInf_pos_period_sin_cos_eq_two_pi`,
  `isMaxOn_sin_cos_univ_iff`, `isMaxOn_sin_cos_univ_iff_cos_eq_one`,
  `isMaxOn_sin_cos_univ_iff_exists_int`,
  `isMinOn_sin_cos_univ_iff`, `isMinOn_sin_cos_univ_iff_cos_eq_neg_one`,
  `isMinOn_sin_cos_univ_iff_exists_int`, `sin_cos_zero_div_cos_zero_mul_cos`,
  `hasDerivAt_cot`, `hasDerivAt_neg_sin_one_mul_cot_add`, `intervalIntegral_sin_one_mul_cot_sq`.
* **Initial approximation $\tilde{C} = \tilde{P} + \tilde{L}$ and entire kernel $\Phi$**:
  `periodicPart`, `periodicPart_def`, `linearInitial`, `linearInitial_def`,
  `approxInitial`, `approxInitial_def`, `approxInitial_eq_periodicPart_add_linearInitial`,
  `sinResidualTerm`, `sinResidualTerm_def`, `sinResidualKernel`, `sinResidualKernel_def`,
  `sinResidualPoly4`, `sinResidualPoly4_def`, `sinResidualDeriv1Term`, `sinResidualDeriv1Term_def`,
  `sinResidualDeriv2Term`, `sinResidualDeriv2Term_def`,
  `summable_sinResidualTerm`, `contDiff_sinResidualKernel`, `sin_one_mul_sub_sin_eq`,
  `periodicPart_eq_sin_mul_cos_mul_kernel`, `sinResidualKernel_zero`, `sinResidualKernel_one`,
  `contDiff_periodicPart`, `continuous_periodicPart`, `periodicPart_int_mul_pi`,
  `periodicPart_zero`, `periodicPart_pi`, `tendsto_periodicPart_nhdsNE_int_mul_pi`,
  `tendsto_periodicPart_nhdsNE_zero`, `tendsto_periodicPart_nhdsNE_pi`,
  `periodicPart_neg`, `periodic_periodicPart_pi`,
  `sinResidualPoly4_eq`, `sinResidualTerm_four_eq`, `sum_range_four_sinResidualDeriv1Term_eq`,
  `sinResidualDeriv1Term_four_eq`, `sum_range_four_sinResidualDeriv2Term_eq`,
  `sinResidualDeriv2Term_four_eq`,
  `sinResidualKernel_ge_poly4_add_term4`, `sinResidualKernel_le_poly4`,
  `sinResidualKernel_lt_neg_three_div_twenty`, `sinResidualKernel_neg`,
  `sinResidualKernel_cos_sq_neg`, `periodicPart_eq_zero_iff`,
  `isLeast_pos_period_periodicPart`, `sInf_pos_period_periodicPart`,
  `hasDerivAt_periodicPart`, `deriv_periodicPart`, `deriv_periodicPart_eq_div_sin_sq`,
  `deriv_periodicPart_zero`, `deriv_periodicPart_pi_div_two`,
  `deriv_sinResidualKernel_ge`, `deriv_sinResidualKernel_le`,
  `deriv_deriv_sinResidualKernel_ge`, `deriv_deriv_sinResidualKernel_le`,
  `hasDerivAt_mul_sinResidualKernel`, `deriv_mul_sinResidualKernel_lt`,
  `deriv_mul_sinResidualKernel_neg`.

## Source correspondence

* Alberto Costa, *"Approximations of the integral of a class of sinusoidal composite functions"*,
  `arXiv:2401.08080v1`, Section 2 (`\label{sec:c}`, lines 160–237):
  * Proposition 1 (`\label{eq:formula}`, lines 163–172):
    `hasDerivAt_composite_quotient`, `intervalIntegral_comp_eq_div_deriv_sub_integral`,
    `intervalIntegral_comp_eq_antideriv_div_deriv_sub_integral`, `exists_const_antideriv_comp_eq`.
  * Integration-by-parts counterpart (`\label{eq:part}`, line 178):
    `hasDerivAt_div_deriv_by_parts`, `intervalIntegral_div_deriv_eq`,
    `intervalIntegral_div_deriv_eq_antideriv_sub_integral`, `exists_const_antideriv_div_deriv_eq`.
  * Target integral $C(x)$ (`\label{eq:cos}`, line 185):
    `cosCos`, `exactIntegral`, `hasDerivAt_exactIntegral`, `intervalIntegral_cos_cos`.
  * Composite rule applied to $\cos(\cos(x))$ (`\label{eq:cosequat}`, line 191, and line 197):
    `deriv_neg_inv_sin`, `intervalIntegral_cos_cos_eq_neg_sin_cos_div_sin_sub`,
    `intervalIntegral_sin_cos_mul_deriv_neg_inv_sin_eq`.
  * Structural comparison of $\sin(\cos(x))$ and $\cos(x)$ (lines 200–204):
    `sin_cos_eq_zero_iff`, `sin_cos_eq_zero_iff_exists_int`, `periodic_sin_cos_iff`,
    `periodic_sin_cos`, `isLeast_pos_period_cos`, `isLeast_pos_period_sin_cos`,
    `sInf_pos_period_sin_cos`, `isMaxOn_sin_cos_univ_iff`, `isMinOn_sin_cos_univ_iff`,
    `sin_cos_zero_div_cos_zero_mul_cos`.
  * Cotangent antiderivative and initial approximation $\tilde{C} = \tilde{P} + \tilde{L}$
    (line 214, lines 220–236):
    `hasDerivAt_cot`, `hasDerivAt_neg_sin_one_mul_cot_add`, `intervalIntegral_sin_one_mul_cot_sq`,
    `periodicPart`, `linearInitial`, `approxInitial`,
    `approxInitial_eq_periodicPart_add_linearInitial`, and the smooth kernel API around
    `sinResidualKernel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08080

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Composite Integration Rule and Integration-by-Parts Counterpart -/

/-- Pointwise derivative identity underlying the composite-function integration rule: if $F$ has
derivative $f(g(x))$ at $g(x)$, $g$ and $g'$ are differentiable at $x$, and $g'(x) \neq 0$, then
$t \mapsto F(g(t)) / g'(t)$ has derivative $f(g(x)) + F(g(x)) (1 / g')'(x)$ at $x$. -/
theorem hasDerivAt_composite_quotient {f F g : ℝ → ℝ} {x : ℝ}
    (hF : HasDerivAt F (f (g x)) (g x)) (hg : DifferentiableAt ℝ g x)
    (hg' : DifferentiableAt ℝ (deriv g) x) (hg0 : deriv g x ≠ 0) :
    HasDerivAt (fun t ↦ F (g t) / deriv g t)
      (f (g x) + F (g x) * deriv (fun t ↦ 1 / deriv g t) x) x := by
  have hFg : HasDerivAt (fun t ↦ F (g t)) (f (g x) * deriv g x) x := hF.comp x hg.hasDerivAt
  have hinv : HasDerivAt (fun t ↦ 1 / deriv g t) (deriv (fun t ↦ 1 / deriv g t) x) x :=
    ((differentiableAt_const (1 : ℝ)).div hg' hg0).hasDerivAt
  have hmul : HasDerivAt (fun t ↦ F (g t) * (1 / deriv g t))
      (f (g x) + F (g x) * deriv (fun t ↦ 1 / deriv g t) x) x := by
    refine (hFg.mul hinv).congr_deriv ?_
    field_simp [hg0]
  exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp
    rw [← div_eq_mul_one_div])

/-- Definite interval-integral form of the composite integration rule for an explicit primitive $F$
of $f$ on $g([a, b])$, when $g$ is $C^2$ with nonvanishing derivative on the interval between $a$
and $b$. -/
theorem intervalIntegral_comp_eq_div_deriv_sub_integral {f F g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (g '' uIcc a b))
    (hF : ∀ y ∈ g '' uIcc a b, HasDerivAt F (f y) y)
    (hg : ∀ x ∈ uIcc a b, ContDiffAt ℝ 2 g x)
    (hg0 : ∀ x ∈ uIcc a b, deriv g x ≠ 0) :
    ∫ x in a..b, f (g x) =
      (F (g b) / deriv g b - F (g a) / deriv g a) -
        ∫ x in a..b, F (g x) * deriv (fun t ↦ 1 / deriv g t) x := by
  have hg_diff : ∀ x ∈ uIcc a b, DifferentiableAt ℝ g x := fun x hx ↦
    (hg x hx).differentiableAt (by norm_num)
  have hg'_c1 : ∀ x ∈ uIcc a b, ContDiffAt ℝ 1 (deriv g) x := fun x hx ↦
    (hg x hx).derivWithin (by norm_num)
  have hg'_diff : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (deriv g) x := fun x hx ↦
    (hg'_c1 x hx).differentiableAt one_ne_zero
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ F (g t) / deriv g t)
        (f (g x) + F (g x) * deriv (fun t ↦ 1 / deriv g t) x) x := fun x hx ↦
    hasDerivAt_composite_quotient (hF (g x) ⟨x, hx, rfl⟩) (hg_diff x hx) (hg'_diff x hx) (hg0 x hx)
  have hfg_cont : ContinuousOn (fun x ↦ f (g x)) (uIcc a b) :=
    hf.comp (fun x hx ↦ (hg_diff x hx).continuousAt.continuousWithinAt) (mapsTo_image g _)
  have hFg_cont : ContinuousOn (fun x ↦ F (g x)) (uIcc a b) := fun x hx ↦
    ((hF (g x) ⟨x, hx, rfl⟩).comp x (hg_diff x hx).hasDerivAt).continuousAt.continuousWithinAt
  have hinv'_cont : ContinuousOn (fun x ↦ deriv (fun t ↦ 1 / deriv g t) x) (uIcc a b) := by
    intro x hx
    have hinv_c1 : ContDiffAt ℝ 1 (fun t ↦ 1 / deriv g t) x :=
      contDiffAt_const.div (hg'_c1 x hx) (hg0 x hx)
    exact ((hinv_c1.derivWithin (m := 0) (by norm_num)).continuousAt).continuousWithinAt
  have hint₁ : IntervalIntegrable (fun x ↦ f (g x)) volume a b :=
    hfg_cont.intervalIntegrable
  have hint₂ : IntervalIntegrable (fun x ↦ F (g x) * deriv (fun t ↦ 1 / deriv g t) x) volume a b :=
    (hFg_cont.mul hinv'_cont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂] at hftc
  linarith

/-- Definite interval-integral form of the composite integration rule stated purely in terms of $f$
and $g$ using the canonical antiderivative $y \mapsto \int_0^y f(t)\,\mathrm{d}t$. -/
theorem intervalIntegral_comp_eq_antideriv_div_deriv_sub_integral {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f)
    (hg : ∀ x ∈ uIcc a b, ContDiffAt ℝ 2 g x)
    (hg0 : ∀ x ∈ uIcc a b, deriv g x ≠ 0) :
    ∫ x in a..b, f (g x) =
      ((∫ t in (0 : ℝ)..g b, f t) / deriv g b - (∫ t in (0 : ℝ)..g a, f t) / deriv g a) -
        ∫ x in a..b, (∫ t in (0 : ℝ)..g x, f t) * deriv (fun t ↦ 1 / deriv g t) x :=
  intervalIntegral_comp_eq_div_deriv_sub_integral hf.continuousOn
    (fun y _ ↦ intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
      (hf.stronglyMeasurableAtFilter volume (𝓝 y)) hf.continuousAt)
    hg hg0

/-- Indefinite antiderivative form of the composite integration rule on an open interval
$(a, b)$: any antiderivatives $G_1$ of $f \circ g$ and $G_2$ of $(F \circ g) \cdot (1 / g')'$
satisfy $G_1(x) = F(g(x)) / g'(x) - G_2(x) + R$ for some constant $R \in \mathbb{R}$. -/
theorem exists_const_antideriv_comp_eq {f F g G₁ G₂ : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ y ∈ g '' Ioo a b, HasDerivAt F (f y) y)
    (hg : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x)
    (hg' : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv g) x)
    (hg0 : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hG₁ : ∀ x ∈ Ioo a b, HasDerivAt G₁ (f (g x)) x)
    (hG₂ : ∀ x ∈ Ioo a b, HasDerivAt G₂ (F (g x) * deriv (fun t ↦ 1 / deriv g t) x) x) :
    ∃ R : ℝ, ∀ x ∈ Ioo a b, G₁ x = F (g x) / deriv g x - G₂ x + R := by
  let H : ℝ → ℝ := fun x ↦ G₁ x - (F (g x) / deriv g x - G₂ x)
  have hH : ∀ x ∈ Ioo a b, HasDerivAt H 0 x := by
    intro x hx
    have hq := hasDerivAt_composite_quotient (hF (g x) ⟨x, hx, rfl⟩) (hg x hx) (hg' x hx) (hg0 x hx)
    exact ((hG₁ x hx).sub (hq.sub (hG₂ x hx))).congr_deriv (by ring)
  obtain ⟨R, hR⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx ↦ (hH x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hH x hx).deriv)
  exact ⟨R, fun x hx ↦ by linarith [hR x hx]⟩

/-- Pointwise derivative identity for the integration-by-parts counterpart of $f(x) / g'(x)$:
if $F' = f$ at $x$, $g'$ is differentiable at $x$, and $g'(x) \neq 0$, then $t \mapsto F(t) / g'(t)$
has derivative $f(x) / g'(x) + F(x) (1 / g')'(x)$ at $x$. -/
theorem hasDerivAt_div_deriv_by_parts {f F g : ℝ → ℝ} {x : ℝ}
    (hF : HasDerivAt F (f x) x) (hg' : DifferentiableAt ℝ (deriv g) x) (hg0 : deriv g x ≠ 0) :
    HasDerivAt (fun t ↦ F t / deriv g t)
      (f x / deriv g x + F x * deriv (fun t ↦ 1 / deriv g t) x) x := by
  have hinv : HasDerivAt (fun t ↦ 1 / deriv g t) (deriv (fun t ↦ 1 / deriv g t) x) x :=
    ((differentiableAt_const (1 : ℝ)).div hg' hg0).hasDerivAt
  have hmul : HasDerivAt (fun t ↦ F t * (1 / deriv g t))
      (f x / deriv g x + F x * deriv (fun t ↦ 1 / deriv g t) x) x :=
    (hF.mul hinv).congr_deriv (by rw [← div_eq_mul_one_div])
  exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp
    rw [← div_eq_mul_one_div])

/-- Definite interval-integral form of the integration-by-parts identity for $f(x) / g'(x)$ with an
explicit primitive $F$ of $f$. -/
theorem intervalIntegral_div_deriv_eq {f F g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x)
    (hg : ∀ x ∈ uIcc a b, ContDiffAt ℝ 2 g x)
    (hg0 : ∀ x ∈ uIcc a b, deriv g x ≠ 0) :
    ∫ x in a..b, f x / deriv g x =
      (F b / deriv g b - F a / deriv g a) -
        ∫ x in a..b, F x * deriv (fun t ↦ 1 / deriv g t) x := by
  have hg'_c1 : ∀ x ∈ uIcc a b, ContDiffAt ℝ 1 (deriv g) x := fun x hx ↦
    (hg x hx).derivWithin (by norm_num)
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ F t / deriv g t)
        (f x / deriv g x + F x * deriv (fun t ↦ 1 / deriv g t) x) x := fun x hx ↦
    hasDerivAt_div_deriv_by_parts (hF x hx) ((hg'_c1 x hx).differentiableAt one_ne_zero) (hg0 x hx)
  have hg'_cont : ContinuousOn (deriv g) (uIcc a b) := fun x hx ↦
    (hg'_c1 x hx).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn F (uIcc a b) := fun x hx ↦
    (hF x hx).continuousAt.continuousWithinAt
  have hinv'_cont : ContinuousOn (fun x ↦ deriv (fun t ↦ 1 / deriv g t) x) (uIcc a b) := by
    intro x hx
    have hinv_c1 : ContDiffAt ℝ 1 (fun t ↦ 1 / deriv g t) x :=
      contDiffAt_const.div (hg'_c1 x hx) (hg0 x hx)
    exact ((hinv_c1.derivWithin (m := 0) (by norm_num)).continuousAt).continuousWithinAt
  have hint₁ : IntervalIntegrable (fun x ↦ f x / deriv g x) volume a b :=
    (hf.div hg'_cont hg0).intervalIntegrable
  have hint₂ : IntervalIntegrable (fun x ↦ F x * deriv (fun t ↦ 1 / deriv g t) x) volume a b :=
    (hF_cont.mul hinv'_cont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂] at hftc
  linarith

/-- Definite interval-integral form of the integration-by-parts identity for $f(x) / g'(x)$ stated
purely in terms of $f$ and $g$ via the canonical antiderivative
$x \mapsto \int_0^x f(t)\,\mathrm{d}t$. -/
theorem intervalIntegral_div_deriv_eq_antideriv_sub_integral {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f)
    (hg : ∀ x ∈ uIcc a b, ContDiffAt ℝ 2 g x)
    (hg0 : ∀ x ∈ uIcc a b, deriv g x ≠ 0) :
    ∫ x in a..b, f x / deriv g x =
      ((∫ t in (0 : ℝ)..b, f t) / deriv g b - (∫ t in (0 : ℝ)..a, f t) / deriv g a) -
        ∫ x in a..b, (∫ t in (0 : ℝ)..x, f t) * deriv (fun t ↦ 1 / deriv g t) x :=
  intervalIntegral_div_deriv_eq hf.continuousOn
    (fun x _ ↦ intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt)
    hg hg0

/-- Indefinite antiderivative form of the integration-by-parts identity for $f(x) / g'(x)$ on an
open interval $(a, b)$. -/
theorem exists_const_antideriv_div_deriv_eq {f F g G₁ G₂ : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hg' : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv g) x)
    (hg0 : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hG₁ : ∀ x ∈ Ioo a b, HasDerivAt G₁ (f x / deriv g x) x)
    (hG₂ : ∀ x ∈ Ioo a b, HasDerivAt G₂ (F x * deriv (fun t ↦ 1 / deriv g t) x) x) :
    ∃ R : ℝ, ∀ x ∈ Ioo a b, G₁ x = F x / deriv g x - G₂ x + R := by
  let H : ℝ → ℝ := fun x ↦ G₁ x - (F x / deriv g x - G₂ x)
  have hH : ∀ x ∈ Ioo a b, HasDerivAt H 0 x := by
    intro x hx
    have hq := hasDerivAt_div_deriv_by_parts (hF x hx) (hg' x hx) (hg0 x hx)
    exact ((hG₁ x hx).sub (hq.sub (hG₂ x hx))).congr_deriv (by ring)
  obtain ⟨R, hR⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx ↦ (hH x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hH x hx).deriv)
  exact ⟨R, fun x hx ↦ by linarith [hR x hx]⟩

/-! ### 2. Target Integrand $\cos(\cos(x))$ and Exact Integral $C(x)$ -/

/-- The sinusoidal composite integrand $\cos(\cos(x))$. -/
noncomputable def cosCos (x : ℝ) : ℝ := Real.cos (Real.cos x)

@[simp]
theorem cosCos_def (x : ℝ) : cosCos x = Real.cos (Real.cos x) := rfl

/-- The composite function $\cos(\cos(x))$ is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_cosCos : ContDiff ℝ ∞ cosCos :=
  Real.contDiff_cos.comp Real.contDiff_cos

/-- Evenness of $\cos(\cos(x))$. -/
theorem cosCos_neg (x : ℝ) : cosCos (-x) = cosCos x := by
  simp [cosCos_def]

/-- $\cos(\cos(x))$ is $\pi$-periodic. -/
theorem periodic_cosCos_pi : Function.Periodic cosCos Real.pi := fun x ↦ by
  simp [cosCos_def, Real.cos_add_pi]

/-- $\pi$ is the least positive period of $\cos(\cos(x))$. -/
theorem isLeast_pos_period_cosCos :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic cosCos p} Real.pi := by
  refine ⟨⟨Real.pi_pos, periodic_cosCos_pi⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h0 : Real.cos (Real.cos p) = Real.cos 1 := by
    simpa [cosCos_def] using hper 0
  have hlt1 : Real.cos p < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hp.le, hlt.le⟩ hp
  have hgt_neg1 : -1 < Real.cos p := by
    simpa using Real.strictAntiOn_cos ⟨hp.le, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
  have habs_lt : |Real.cos p| < 1 := abs_lt.mpr ⟨hgt_neg1, hlt1⟩
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hstrict := Real.strictAntiOn_cos
    ⟨abs_nonneg (Real.cos p), habs_lt.le.trans hpi⟩ ⟨by norm_num, hpi⟩ habs_lt
  rw [Real.cos_abs, h0] at hstrict
  exact lt_irrefl _ hstrict

/-- The infimum of all positive periods of $\cos(\cos(x))$ equals $\pi$. -/
theorem sInf_pos_period_cosCos :
    sInf {p : ℝ | 0 < p ∧ Function.Periodic cosCos p} = Real.pi :=
  isLeast_pos_period_cosCos.csInf_eq

/-- The canonical antiderivative $C(x) = \int_0^x \cos(\cos(t))\,\mathrm{d}t$ normalized at $0$. -/
noncomputable def exactIntegral (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.cos (Real.cos t)

theorem exactIntegral_def (x : ℝ) :
    exactIntegral x = ∫ t in (0 : ℝ)..x, Real.cos (Real.cos t) := rfl

@[simp]
theorem exactIntegral_zero : exactIntegral 0 = 0 := by
  simp [exactIntegral_def]

/-- Fundamental theorem of calculus for $C(x)$: $C'(x) = \cos(\cos(x))$ for every
$x \in \mathbb{R}$. -/
theorem hasDerivAt_exactIntegral (x : ℝ) :
    HasDerivAt exactIntegral (Real.cos (Real.cos x)) x := by
  have hcont : Continuous (fun t : ℝ ↦ Real.cos (Real.cos t)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

/-- Pointwise derivative of $C(x)$. -/
theorem deriv_exactIntegral (x : ℝ) :
    deriv exactIntegral x = Real.cos (Real.cos x) :=
  (hasDerivAt_exactIntegral x).deriv

/-- Smoothness ($C^\infty$) of $C(x)$ on $\mathbb{R}$. -/
theorem contDiff_exactIntegral : ContDiff ℝ ∞ exactIntegral := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_exactIntegral x).differentiableAt, ?_⟩
  rw [funext deriv_exactIntegral]
  exact contDiff_cosCos

/-- Oddness of $C(x) = \int_0^x \cos(\cos(t))\,\mathrm{d}t$. -/
theorem exactIntegral_neg (x : ℝ) : exactIntegral (-x) = -exactIntegral x := by
  rw [exactIntegral_def, exactIntegral_def]
  have hcomp := intervalIntegral.integral_comp_neg (f := fun t ↦ Real.cos (Real.cos t))
    (a := (0 : ℝ)) (b := x)
  simp only [Real.cos_neg, neg_zero] at hcomp
  rw [intervalIntegral.integral_symm (-x) 0, ← hcomp]

/-- Definite integral $\int_l^u \cos(\cos(x))\,\mathrm{d}x = C(u) - C(l)$ for all
$l, u \in \mathbb{R}$. -/
theorem intervalIntegral_cos_cos (l u : ℝ) :
    ∫ x in l..u, Real.cos (Real.cos x) = exactIntegral u - exactIntegral l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_exactIntegral x)
    ((by fun_prop : Continuous (fun x : ℝ ↦ Real.cos (Real.cos x))).intervalIntegrable l u)

/-! ### 3. Application to $\cos(\cos(x))$ and Comparison of $\sin(\cos(x))$ with $\cos(x)$ -/

/-- Derivative of $t \mapsto -1 / \sin(t)$ away from zeros of $\sin$. -/
theorem hasDerivAt_neg_inv_sin {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt (fun t ↦ -1 / Real.sin t) (Real.cos x / Real.sin x ^ 2) x :=
  (((hasDerivAt_const x (-1 : ℝ)).div (Real.hasDerivAt_sin x) hx)).congr_deriv (by ring)

/-- Pointwise `deriv` formula for $(-1 / \sin)'(x) = \cos(x) / \sin(x)^2$ when $\sin(x) \neq 0$. -/
theorem deriv_neg_inv_sin {x : ℝ} (hx : Real.sin x ≠ 0) :
    deriv (fun t ↦ -1 / Real.sin t) x = Real.cos x / Real.sin x ^ 2 :=
  (hasDerivAt_neg_inv_sin hx).deriv

/-- Application of the composite integration rule to $\cos(\cos(x))$ on any interval where
$\sin(x) \neq 0$:
$\int_a^b \cos(\cos(x))\,\mathrm{d}x = [-\sin(\cos(x)) / \sin(x)]_a^b -
\int_a^b \sin(\cos(x)) (-1 / \sin)'(x)\,\mathrm{d}x$. -/
theorem intervalIntegral_cos_cos_eq_neg_sin_cos_div_sin_sub {a b : ℝ}
    (hsin : ∀ x ∈ uIcc a b, Real.sin x ≠ 0) :
    ∫ x in a..b, Real.cos (Real.cos x) =
      (-Real.sin (Real.cos b) / Real.sin b - (-Real.sin (Real.cos a) / Real.sin a)) -
        ∫ x in a..b, Real.sin (Real.cos x) * deriv (fun t ↦ -1 / Real.sin t) x := by
  have h := intervalIntegral_comp_eq_div_deriv_sub_integral
    (f := Real.cos) (F := Real.sin) (g := Real.cos) (a := a) (b := b)
    Real.continuous_cos.continuousOn
    (fun y _ ↦ Real.hasDerivAt_sin y)
    (fun x _ ↦ Real.contDiff_cos.contDiffAt)
    (fun x hx ↦ by simpa [Real.deriv_cos] using hsin x hx)
  simp only [Real.deriv_cos, div_neg, ← neg_div] at h
  exact h

/-- Rewriting the remainder integral $\int_a^b \sin(\cos(x)) (-1 / \sin)'(x)\,\mathrm{d}x$ as
$\int_a^b \sin(\cos(x)) \cos(x) / \sin(x)^2\,\mathrm{d}x$ on intervals avoiding zeros of $\sin$. -/
theorem intervalIntegral_sin_cos_mul_deriv_neg_inv_sin_eq {a b : ℝ}
    (hsin : ∀ x ∈ uIcc a b, Real.sin x ≠ 0) :
    ∫ x in a..b, Real.sin (Real.cos x) * deriv (fun t ↦ -1 / Real.sin t) x =
      ∫ x in a..b, Real.sin (Real.cos x) * Real.cos x / Real.sin x ^ 2 :=
  intervalIntegral.integral_congr fun x hx ↦ by
    rw [deriv_neg_inv_sin (hsin x hx), mul_div_assoc]

private lemma cos_mem_Icc_pi_div_two (x : ℝ) :
    Real.cos x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [Real.neg_one_le_cos x, Real.one_le_pi_div_two],
    by linarith [Real.cos_le_one x, Real.one_le_pi_div_two]⟩

private lemma sin_cos_le_iff (x y : ℝ) :
    Real.sin (Real.cos x) ≤ Real.sin (Real.cos y) ↔ Real.cos x ≤ Real.cos y :=
  Real.strictMonoOn_sin.le_iff_le (cos_mem_Icc_pi_div_two x) (cos_mem_Icc_pi_div_two y)

private lemma sin_cos_eq_iff (x y : ℝ) :
    Real.sin (Real.cos x) = Real.sin (Real.cos y) ↔ Real.cos x = Real.cos y :=
  Real.strictMonoOn_sin.injOn.eq_iff (cos_mem_Icc_pi_div_two x) (cos_mem_Icc_pi_div_two y)

/-- $\sin(\cos(x))$ and $\cos(x)$ have the exact same real roots. -/
theorem sin_cos_eq_zero_iff (x : ℝ) :
    Real.sin (Real.cos x) = 0 ↔ Real.cos x = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simpa using Real.strictMonoOn_sin.injOn.eq_iff (cos_mem_Icc_pi_div_two x) h0

/-- Explicit lattice characterization of the real roots of $\sin(\cos(x))$. -/
theorem sin_cos_eq_zero_iff_exists_int (x : ℝ) :
    Real.sin (Real.cos x) = 0 ↔ ∃ k : ℤ, x = Real.pi / 2 + k * Real.pi := by
  rw [sin_cos_eq_zero_iff, Real.cos_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- $\sin(\cos(x))$ and $\cos(x)$ have the exact same periods $p \in \mathbb{R}$. -/
theorem periodic_sin_cos_iff (p : ℝ) :
    Function.Periodic (fun x ↦ Real.sin (Real.cos x)) p ↔ Function.Periodic Real.cos p :=
  ⟨fun h x ↦ (sin_cos_eq_iff (x + p) x).mp (h x), fun h x ↦ congrArg Real.sin (h x)⟩

/-- $x \mapsto \sin(\cos(x))$ is $2\pi$-periodic. -/
theorem periodic_sin_cos : Function.Periodic (fun x ↦ Real.sin (Real.cos x)) (2 * Real.pi) :=
  (periodic_sin_cos_iff (2 * Real.pi)).mpr Real.cos_periodic

/-- $2\pi$ is the least positive period of $\cos(x)$. -/
theorem isLeast_pos_period_cos :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic Real.cos p} (2 * Real.pi) := by
  refine ⟨⟨by positivity, Real.cos_periodic⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : Real.cos p = 1 := by simpa using hper 0
  have hp0 : p = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).mp h1
  linarith

/-- $2\pi$ is the least positive period of $x \mapsto \sin(\cos(x))$. -/
theorem isLeast_pos_period_sin_cos :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun x ↦ Real.sin (Real.cos x)) p}
      (2 * Real.pi) := by
  simpa only [periodic_sin_cos_iff] using isLeast_pos_period_cos

/-- $x \mapsto \sin(\cos(x))$ and $\cos$ have equal infima of positive periods. -/
theorem sInf_pos_period_sin_cos :
    sInf {p : ℝ | 0 < p ∧ Function.Periodic (fun x ↦ Real.sin (Real.cos x)) p} =
      sInf {p : ℝ | 0 < p ∧ Function.Periodic Real.cos p} := by
  simp only [periodic_sin_cos_iff]

/-- The infimum of positive periods of $x \mapsto \sin(\cos(x))$ equals $2\pi$. -/
theorem sInf_pos_period_sin_cos_eq_two_pi :
    sInf {p : ℝ | 0 < p ∧ Function.Periodic (fun x ↦ Real.sin (Real.cos x)) p} = 2 * Real.pi :=
  isLeast_pos_period_sin_cos.csInf_eq

/-- $x \mapsto \sin(\cos(x))$ and $\cos(x)$ have the same global maximum points on $\mathbb{R}$. -/
theorem isMaxOn_sin_cos_univ_iff (x : ℝ) :
    IsMaxOn (fun t ↦ Real.sin (Real.cos t)) univ x ↔ IsMaxOn Real.cos univ x :=
  forall_congr' fun t ↦ forall_congr' fun _ ↦ sin_cos_le_iff t x

/-- Global maximum points of $x \mapsto \sin(\cos(x))$ are characterized by $\cos(x) = 1$. -/
theorem isMaxOn_sin_cos_univ_iff_cos_eq_one (x : ℝ) :
    IsMaxOn (fun t ↦ Real.sin (Real.cos t)) univ x ↔ Real.cos x = 1 := by
  rw [isMaxOn_sin_cos_univ_iff]
  refine ⟨fun h ↦ le_antisymm (Real.cos_le_one x) (by simpa using h (mem_univ 0)),
    fun hx t _ ↦ hx ▸ Real.cos_le_one t⟩

/-- Explicit integer-lattice characterization of the global maximum points of $\sin(\cos(x))$. -/
theorem isMaxOn_sin_cos_univ_iff_exists_int (x : ℝ) :
    IsMaxOn (fun t ↦ Real.sin (Real.cos t)) univ x ↔ ∃ k : ℤ, x = 2 * k * Real.pi := by
  rw [isMaxOn_sin_cos_univ_iff_cos_eq_one, Real.cos_eq_one_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- $x \mapsto \sin(\cos(x))$ and $\cos(x)$ have the same global minimum points on $\mathbb{R}$. -/
theorem isMinOn_sin_cos_univ_iff (x : ℝ) :
    IsMinOn (fun t ↦ Real.sin (Real.cos t)) univ x ↔ IsMinOn Real.cos univ x :=
  forall_congr' fun t ↦ forall_congr' fun _ ↦ sin_cos_le_iff x t

/-- Global minimum points of $x \mapsto \sin(\cos(x))$ are characterized by $\cos(x) = -1$. -/
theorem isMinOn_sin_cos_univ_iff_cos_eq_neg_one (x : ℝ) :
    IsMinOn (fun t ↦ Real.sin (Real.cos t)) univ x ↔ Real.cos x = -1 := by
  rw [isMinOn_sin_cos_univ_iff]
  refine ⟨fun h ↦ le_antisymm (by simpa using h (mem_univ Real.pi)) (Real.neg_one_le_cos x),
    fun hx t _ ↦ hx ▸ Real.neg_one_le_cos t⟩

/-- Explicit integer-lattice characterization of the global minimum points of $\sin(\cos(x))$. -/
theorem isMinOn_sin_cos_univ_iff_exists_int (x : ℝ) :
    IsMinOn (fun t ↦ Real.sin (Real.cos t)) univ x ↔ ∃ k : ℤ, x = (2 * k + 1) * Real.pi := by
  rw [isMinOn_sin_cos_univ_iff_cos_eq_neg_one, Real.cos_eq_neg_one_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- Amplitude-scaling normalization at $x = 0$:
$(\sin(\cos(0)) / \cos(0)) \cos(x) = \sin(1) \cos(x)$. -/
theorem sin_cos_zero_div_cos_zero_mul_cos (x : ℝ) :
    (Real.sin (Real.cos 0) / Real.cos 0) * Real.cos x = Real.sin 1 * Real.cos x := by
  simp

/-- Derivative of $\cot(x)$ away from zeros of $\sin(x)$: $\cot'(x) = -(1 + \cot(x)^2)$. -/
theorem hasDerivAt_cot {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-(1 + Real.cot x ^ 2)) x := by
  have hfun : Real.cot = fun t ↦ Real.cos t / Real.sin t := funext Real.cot_eq_cos_div_sin
  rw [hfun]
  refine ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx).congr_deriv ?_
  dsimp only
  field_simp [hx]
  ring

/-- Antiderivative verification for $\sin(1) \cot(x)^2$:
$(-\sin(1)(\cot(t) + t))' = \sin(1) \cot(x)^2$ whenever $\sin(x) \neq 0$. -/
theorem hasDerivAt_neg_sin_one_mul_cot_add {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt (fun t ↦ -Real.sin 1 * (Real.cot t + t)) (Real.sin 1 * Real.cot x ^ 2) x :=
  (((hasDerivAt_cot hx).add (hasDerivAt_id x)).const_mul (-Real.sin 1)).congr_deriv (by ring)

/-- Definite integral of $\sin(1) \cot(x)^2$ on any interval avoiding zeros of $\sin(x)$. -/
theorem intervalIntegral_sin_one_mul_cot_sq {a b : ℝ}
    (hsin : ∀ x ∈ uIcc a b, Real.sin x ≠ 0) :
    ∫ x in a..b, Real.sin 1 * Real.cot x ^ 2 =
      (-Real.sin 1 * (Real.cot b + b)) - (-Real.sin 1 * (Real.cot a + a)) := by
  have hcot_cont : ContinuousOn Real.cot (uIcc a b) := by
    have hfun : Real.cot = fun t ↦ Real.cos t / Real.sin t := funext Real.cot_eq_cos_div_sin
    rw [hfun]
    exact Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_neg_sin_one_mul_cot_add (hsin x hx))
    ((continuousOn_const.mul (hcot_cont.pow 2)).intervalIntegrable)

/-! ### 4. Initial Approximation $\tilde{C} = \tilde{P} + \tilde{L}$ and Entire Kernel $\Phi$ -/

/-- Periodic component $\tilde{P}(x) = -\sin(\cos(x)) / \sin(x) + \sin(1) \cot(x)$ of the initial
approximation. At multiples of $\pi$, division by zero evaluates both terms to $0$, matching its
removable-singularity limit. -/
noncomputable def periodicPart (x : ℝ) : ℝ :=
  -Real.sin (Real.cos x) / Real.sin x + Real.sin 1 * Real.cot x

theorem periodicPart_def (x : ℝ) :
    periodicPart x = -Real.sin (Real.cos x) / Real.sin x + Real.sin 1 * Real.cot x := rfl

/-- Initial linear component $\tilde{L}(x) = \sin(1) x$. -/
noncomputable def linearInitial (x : ℝ) : ℝ :=
  Real.sin 1 * x

theorem linearInitial_def (x : ℝ) : linearInitial x = Real.sin 1 * x := rfl

/-- Initial approximation $\tilde{C}(x) = -\sin(\cos(x)) / \sin(x) + \sin(1)(\cot(x) + x)$ to the
antiderivative of $\cos(\cos(x))$. -/
noncomputable def approxInitial (x : ℝ) : ℝ :=
  -Real.sin (Real.cos x) / Real.sin x + Real.sin 1 * (Real.cot x + x)

theorem approxInitial_def (x : ℝ) :
    approxInitial x = -Real.sin (Real.cos x) / Real.sin x + Real.sin 1 * (Real.cot x + x) := rfl

/-- Exact additive decomposition $\tilde{C}(x) = \tilde{P}(x) + \tilde{L}(x)$ for all
$x \in \mathbb{R}$. -/
theorem approxInitial_eq_periodicPart_add_linearInitial (x : ℝ) :
    approxInitial x = periodicPart x + linearInitial x := by
  rw [approxInitial_def, periodicPart_def, linearInitial_def]
  ring

/-- $n$-th series term $((-1)^{n + 1} / (2n + 3)!) \sum_{j = 0}^n v^j$ of the entire sine-residual
kernel $\Phi(v)$. -/
noncomputable def sinResidualTerm (n : ℕ) (v : ℝ) : ℝ :=
  ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) *
    ∑ j ∈ Finset.range (n + 1), v ^ j

theorem sinResidualTerm_def (n : ℕ) (v : ℝ) :
    sinResidualTerm n v =
      ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), v ^ j := rfl

/-- Entire sine-residual kernel $\Phi(v) = \sum_{n = 0}^\infty \mathrm{sinResidualTerm}_n(v)$
satisfying $\sin(1) u - \sin(u) = u(1 - u^2) \Phi(u^2)$ globally on $\mathbb{R}$. -/
noncomputable def sinResidualKernel (v : ℝ) : ℝ :=
  ∑' n : ℕ, sinResidualTerm n v

theorem sinResidualKernel_def (v : ℝ) :
    sinResidualKernel v = ∑' n : ℕ, sinResidualTerm n v := rfl

/-- Four-term degree-$3$ polynomial truncation $\sum_{n = 0}^3 \mathrm{sinResidualTerm}_n(v)$ of
$\Phi(v)$. -/
noncomputable def sinResidualPoly4 (v : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 4, sinResidualTerm n v

theorem sinResidualPoly4_def (v : ℝ) :
    sinResidualPoly4 v = ∑ n ∈ Finset.range 4, sinResidualTerm n v := rfl

/-- Termwise first derivative of `sinResidualTerm n` at $v$. -/
noncomputable def sinResidualDeriv1Term (n : ℕ) (v : ℝ) : ℝ :=
  ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) *
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) * v ^ (j - 1)

theorem sinResidualDeriv1Term_def (n : ℕ) (v : ℝ) :
    sinResidualDeriv1Term n v =
      ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), (j : ℝ) * v ^ (j - 1) := rfl

/-- Termwise second derivative of `sinResidualTerm n` at $v$. -/
noncomputable def sinResidualDeriv2Term (n : ℕ) (v : ℝ) : ℝ :=
  ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) *
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((j : ℝ) - 1) * v ^ (j - 2)

theorem sinResidualDeriv2Term_def (n : ℕ) (v : ℝ) :
    sinResidualDeriv2Term n v =
      ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((j : ℝ) - 1) * v ^ (j - 2) := rfl

private noncomputable def cSinResidualTerm (n : ℕ) (z : ℂ) : ℂ :=
  ((-1 : ℂ) ^ (n + 1) / ((2 * n + 3).factorial : ℂ)) *
    ∑ j ∈ Finset.range (n + 1), z ^ j

private lemma summable_pow_div_odd_factorial (R : ℝ) :
    Summable (fun n : ℕ ↦ R ^ (2 * n + 3) / ((2 * n + 3).factorial : ℝ)) :=
  (NormedSpace.expSeries_div_summable R).comp_injective fun _ _ h ↦ by omega

private lemma nat_add_one_cube_le_four_pow (n : ℕ) :
    (n + 1 : ℝ) ^ 3 ≤ 4 ^ (2 * n + 3) := by
  have hlt : (n + 1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have hpow : (2 : ℝ) ^ (3 * n + 3) ≤ 2 ^ (4 * n + 6) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc (n + 1 : ℝ) ^ 3
      ≤ ((2 : ℝ) ^ (n + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) hlt 3
    _ = (2 : ℝ) ^ (3 * n + 3) := by rw [← pow_mul]; ring_nf
    _ ≤ (2 : ℝ) ^ (4 * n + 6) := hpow
    _ = 4 ^ (2 * n + 3) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        ring_nf

private lemma summable_poly_mul_pow_div_odd_factorial {R : ℝ} (hR : 1 ≤ R) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ 3 * R ^ n / ((2 * n + 3).factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_pow_div_odd_factorial (4 * R))
  rw [div_le_div_iff_of_pos_right (by positivity)]
  have hRn : R ^ n ≤ R ^ (2 * n + 3) := pow_le_pow_right₀ hR (by omega)
  calc (n + 1 : ℝ) ^ 3 * R ^ n
      ≤ 4 ^ (2 * n + 3) * R ^ (2 * n + 3) :=
        mul_le_mul (nat_add_one_cube_le_four_pow n) hRn (by positivity) (by positivity)
    _ = (4 * R) ^ (2 * n + 3) := by rw [mul_pow]

private lemma norm_cSinResidualTerm_le {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖cSinResidualTerm n z‖ ≤ (n + 1 : ℝ) ^ 3 * R ^ n / ((2 * n + 3).factorial : ℝ) := by
  rw [cSinResidualTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsum : ‖∑ j ∈ Finset.range (n + 1), z ^ j‖ ≤ ∑ _j ∈ Finset.range (n + 1), R ^ n := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz j).trans
      (pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hn1 : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 3 := le_self_pow₀ h1 (by omega)
  calc ‖∑ j ∈ Finset.range (n + 1), z ^ j‖
      ≤ ∑ _j ∈ Finset.range (n + 1), R ^ n := hsum
    _ = (n + 1 : ℝ) * R ^ n := by simp
    _ ≤ (n + 1 : ℝ) ^ 3 * R ^ n := mul_le_mul_of_nonneg_right hn1 (by positivity)

private lemma cSinResidualTerm_ofReal (n : ℕ) (v : ℝ) :
    cSinResidualTerm n (v : ℂ) = (sinResidualTerm n v : ℂ) := by
  simp [cSinResidualTerm, sinResidualTerm]

/-- Absolute summability (hence summability) of `sinResidualTerm · v` for every
$v \in \mathbb{R}$. -/
theorem summable_sinResidualTerm (v : ℝ) : Summable (fun n : ℕ ↦ sinResidualTerm n v) := by
  have hR : 1 ≤ |v| + 1 := by linarith [abs_nonneg v]
  refine .of_norm_bounded (summable_poly_mul_pow_div_odd_factorial hR) fun n ↦ ?_
  have h := norm_cSinResidualTerm_le hR (z := (v : ℂ)) (by simp) n
  rwa [cSinResidualTerm_ofReal, Complex.norm_real] at h

/-- Smoothness ($C^\infty$) of the entire sine-residual kernel $\Phi = \mathrm{sinResidualKernel}$
on $\mathbb{R}$. -/
theorem contDiff_sinResidualKernel : ContDiff ℝ ∞ sinResidualKernel := by
  let F : ℂ → ℂ := fun z ↦ ∑' n : ℕ, cSinResidualTerm n z
  have hF_diff : Differentiable ℂ F := by
    intro z₀
    let R : ℝ := ‖z₀‖ + 2
    have hR : 1 ≤ R := by linarith [norm_nonneg z₀]
    have hdiffOn : DifferentiableOn ℂ F (Metric.ball 0 R) :=
      Complex.differentiableOn_tsum_of_summable_norm
        (summable_poly_mul_pow_div_odd_factorial hR)
        (fun n ↦ (Differentiable.const_mul
          (Differentiable.fun_sum fun j _ ↦ differentiable_id.pow j) _).differentiableOn)
        Metric.isOpen_ball
        (fun n w hw ↦ norm_cSinResidualTerm_le hR (le_of_lt (by simpa using hw)) n)
    exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds (by
      simp only [Metric.mem_ball, dist_zero_right, R]
      linarith))
  have hF_re : sinResidualKernel = fun v : ℝ ↦ (F (v : ℂ)).re := by
    ext v
    simp only [sinResidualKernel_def, F, cSinResidualTerm_ofReal]
    exact (Complex.reCLM.map_tsum (Complex.ofRealCLM.summable (summable_sinResidualTerm v))).symm
  rw [hF_re]
  exact Complex.reCLM.contDiff.comp
    ((hF_diff.contDiff (n := ∞)).restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff)

/-- Exact global factoring identity $\sin(1) u - \sin(u) = u(1 - u^2) \Phi(u^2)$ for all
$u \in \mathbb{R}$. -/
theorem sin_one_mul_sub_sin_eq (u : ℝ) :
    Real.sin 1 * u - Real.sin u = u * (1 - u ^ 2) * sinResidualKernel (u ^ 2) := by
  have h1 := ((Real.hasSum_sin 1).mul_right u).sub (Real.hasSum_sin u)
  have hshift : HasSum
      (fun n : ℕ ↦
        ((-1 : ℝ) ^ (n + 1) * 1 ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ) * u -
          (-1 : ℝ) ^ (n + 1) * u ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ)))
      (Real.sin 1 * u - Real.sin u) := by
    rw [← hasSum_nat_add_iff' 1] at h1
    simpa [Finset.sum_range_one] using h1
  have h2 : HasSum (fun n : ℕ ↦ u * (1 - u ^ 2) * sinResidualTerm n (u ^ 2))
      (u * (1 - u ^ 2) * sinResidualKernel (u ^ 2)) :=
    (summable_sinResidualTerm (u ^ 2)).hasSum.mul_left (u * (1 - u ^ 2))
  refine hshift.unique (h2.congr_fun fun n ↦ ?_)
  have hgeom := mul_neg_geom_sum (u ^ 2) (n + 1)
  have hu_pow : (u ^ 2) ^ (n + 1) = u ^ (2 * n + 2) := by rw [← pow_mul]; ring_nf
  rw [sinResidualTerm_def]
  have h2n : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  rw [h2n, one_pow, mul_one]
  exact (calc
    u * (1 - u ^ 2) *
        ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ) *
          ∑ j ∈ Finset.range (n + 1), (u ^ 2) ^ j)
      = ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) *
          (u * ((1 - u ^ 2) * ∑ j ∈ Finset.range (n + 1), (u ^ 2) ^ j)) := by ring
    _ = ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) * (u * (1 - u ^ (2 * n + 2))) := by
          rw [hgeom, hu_pow]
    _ = ((-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) * (u - u ^ (2 * n + 3)) := by
          have hp : u * u ^ (2 * n + 2) = u ^ (2 * n + 3) := by rw [← pow_succ']
          rw [mul_sub, mul_one, hp]
    _ = (-1 : ℝ) ^ (n + 1) / ((2 * n + 3).factorial : ℝ) * u -
          (-1 : ℝ) ^ (n + 1) * u ^ (2 * n + 3) / ((2 * n + 3).factorial : ℝ) := by ring).symm

/-- Global singularity-free representation $\tilde{P}(x) = \sin(x) \cos(x) \Phi(\cos^2(x))$ valid
for EVERY $x \in \mathbb{R}$, including all integer multiples of $\pi$. -/
theorem periodicPart_eq_sin_mul_cos_mul_kernel (x : ℝ) :
    periodicPart x = Real.sin x * Real.cos x * sinResidualKernel (Real.cos x ^ 2) := by
  by_cases hsin : Real.sin x = 0
  · simp [periodicPart_def, Real.cot_eq_cos_div_sin, hsin]
  · rw [periodicPart_def, Real.cot_eq_cos_div_sin]
    have hfac := sin_one_mul_sub_sin_eq (Real.cos x)
    have hsq : 1 - Real.cos x ^ 2 = Real.sin x ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    rw [hsq] at hfac
    calc -Real.sin (Real.cos x) / Real.sin x + Real.sin 1 * (Real.cos x / Real.sin x)
        = (Real.sin 1 * Real.cos x - Real.sin (Real.cos x)) / Real.sin x := by ring
      _ = (Real.cos x * Real.sin x ^ 2 * sinResidualKernel (Real.cos x ^ 2)) / Real.sin x := by
            rw [hfac]
      _ = Real.sin x * Real.cos x * sinResidualKernel (Real.cos x ^ 2) := by
            field_simp [hsin]

private lemma differentiable_sinResidualKernel : Differentiable ℝ sinResidualKernel :=
  (contDiff_sinResidualKernel.of_le (m := 1) (by decide)).differentiable one_ne_zero

private lemma sin_one_sub_cos_eq_kernel_deriv (u : ℝ) :
    Real.sin 1 - Real.cos u =
      (1 - 3 * u ^ 2) * sinResidualKernel (u ^ 2) +
        2 * u ^ 2 * (1 - u ^ 2) * deriv sinResidualKernel (u ^ 2) := by
  have hlhs : HasDerivAt (fun t ↦ Real.sin 1 * t - Real.sin t) (Real.sin 1 - Real.cos u) u :=
    (hasDerivAt_const_mul (Real.sin 1)).sub (Real.hasDerivAt_sin u)
  have hpoly : HasDerivAt (fun t ↦ t * (1 - t ^ 2)) (1 - 3 * u ^ 2) u := by
    have hsub : (fun t : ℝ ↦ t * (1 - t ^ 2)) = fun t ↦ t - t ^ 3 := funext fun t ↦ by ring
    rw [hsub]
    exact ((hasDerivAt_id u).sub (hasDerivAt_pow 3 u)).congr_deriv (by norm_num)
  have hsq_u : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u :=
    (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
  have hker : HasDerivAt (fun t ↦ sinResidualKernel (t ^ 2))
      (deriv sinResidualKernel (u ^ 2) * (2 * u)) u :=
    HasDerivAt.comp (h₂ := sinResidualKernel) u
      (differentiable_sinResidualKernel (u ^ 2)).hasDerivAt hsq_u
  have hrhs : HasDerivAt (fun t ↦ Real.sin 1 * t - Real.sin t)
      ((1 - 3 * u ^ 2) * sinResidualKernel (u ^ 2) +
        u * (1 - u ^ 2) * (deriv sinResidualKernel (u ^ 2) * (2 * u))) u :=
    (hpoly.mul hker).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ sin_one_mul_sub_sin_eq t)
  linear_combination hlhs.unique hrhs

/-- Value of the sine-residual kernel at $v = 0$: $\Phi(0) = \sin(1) - 1$. -/
theorem sinResidualKernel_zero : sinResidualKernel 0 = Real.sin 1 - 1 := by
  have h := sin_one_sub_cos_eq_kernel_deriv 0
  simp only [Real.cos_zero, sq, mul_zero, sub_zero, one_mul, zero_mul, add_zero] at h
  linarith

/-- Value of the sine-residual kernel at $v = 1$: $\Phi(1) = (\cos(1) - \sin(1)) / 2$. -/
theorem sinResidualKernel_one : sinResidualKernel 1 = (Real.cos 1 - Real.sin 1) / 2 := by
  have h := sin_one_sub_cos_eq_kernel_deriv 1
  norm_num at h
  linarith

/-- Smoothness ($C^\infty$) of $\tilde{P} = \mathrm{periodicPart}$ across the entire real line
$\mathbb{R}$. -/
theorem contDiff_periodicPart : ContDiff ℝ ∞ periodicPart := by
  rw [funext periodicPart_eq_sin_mul_cos_mul_kernel]
  exact (Real.contDiff_sin.mul Real.contDiff_cos).mul
    (contDiff_sinResidualKernel.comp (Real.contDiff_cos.pow 2))

/-- Continuity of $\tilde{P}$ on all of $\mathbb{R}$. -/
theorem continuous_periodicPart : Continuous periodicPart :=
  contDiff_periodicPart.continuous

/-- Evaluation of $\tilde{P}$ at integer multiples of $\pi$. -/
theorem periodicPart_int_mul_pi (n : ℤ) : periodicPart (n * Real.pi) = 0 := by
  rw [periodicPart_eq_sin_mul_cos_mul_kernel, Real.sin_int_mul_pi, zero_mul, zero_mul]

@[simp]
theorem periodicPart_zero : periodicPart 0 = 0 := by
  simpa using periodicPart_int_mul_pi 0

@[simp]
theorem periodicPart_pi : periodicPart Real.pi = 0 := by
  simpa using periodicPart_int_mul_pi 1

/-- Punctured-neighborhood limit $\lim_{x \to n\pi,\, x \neq n\pi} \tilde{P}(x) = 0$ for every
$n \in \mathbb{Z}$. -/
theorem tendsto_periodicPart_nhdsNE_int_mul_pi (n : ℤ) :
    Tendsto periodicPart (𝓝[≠] ((n : ℝ) * Real.pi)) (𝓝 0) := by
  have h := (continuous_periodicPart.continuousAt (x := (n : ℝ) * Real.pi)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {((n : ℝ) * Real.pi)}ᶜ))
  rwa [periodicPart_int_mul_pi n] at h

/-- Punctured-neighborhood limit $\lim_{x \to 0,\, x \neq 0} \tilde{P}(x) = 0$. -/
theorem tendsto_periodicPart_nhdsNE_zero :
    Tendsto periodicPart (𝓝[≠] 0) (𝓝 0) := by
  simpa using tendsto_periodicPart_nhdsNE_int_mul_pi 0

/-- Punctured-neighborhood limit $\lim_{x \to \pi,\, x \neq \pi} \tilde{P}(x) = 0$. -/
theorem tendsto_periodicPart_nhdsNE_pi :
    Tendsto periodicPart (𝓝[≠] Real.pi) (𝓝 0) := by
  simpa using tendsto_periodicPart_nhdsNE_int_mul_pi 1

/-- Oddness of $\tilde{P}(x)$: $\tilde{P}(-x) = -\tilde{P}(x)$ for all $x \in \mathbb{R}$. -/
theorem periodicPart_neg (x : ℝ) : periodicPart (-x) = -periodicPart x := by
  rw [periodicPart_eq_sin_mul_cos_mul_kernel, periodicPart_eq_sin_mul_cos_mul_kernel,
    Real.sin_neg, Real.cos_neg]
  ring

/-- $\tilde{P}(x)$ is $\pi$-periodic. -/
theorem periodic_periodicPart_pi : Function.Periodic periodicPart Real.pi := fun x ↦ by
  rw [periodicPart_eq_sin_mul_cos_mul_kernel, periodicPart_eq_sin_mul_cos_mul_kernel,
    Real.sin_add_pi, Real.cos_add_pi, neg_sq]
  ring

/-! ### 5. Alternating Polynomial Sandwiches, Negativity, Roots, Period, and Derivative -/

/-- Explicit rational-coefficient polynomial expansion of `sinResidualPoly4 v`. -/
theorem sinResidualPoly4_eq (v : ℝ) :
    sinResidualPoly4 v =
      -1 / 6 + (1 + v) / 120 - (1 + v + v ^ 2) / 5040 + (1 + v + v ^ 2 + v ^ 3) / 362880 := by
  simp only [sinResidualPoly4_def, sinResidualTerm_def, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.factorial]
  norm_num
  ring

/-- Explicit rational-coefficient polynomial expansion of `sinResidualTerm 4 v`. -/
theorem sinResidualTerm_four_eq (v : ℝ) :
    sinResidualTerm 4 v = -(1 + v + v ^ 2 + v ^ 3 + v ^ 4) / 39916800 := by
  simp only [sinResidualTerm_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
  ring

/-- Explicit rational-coefficient polynomial expansion of
$\sum_{n = 0}^3 \mathrm{sinResidualDeriv1Term}_n(v)$. -/
theorem sum_range_four_sinResidualDeriv1Term_eq (v : ℝ) :
    ∑ n ∈ Finset.range 4, sinResidualDeriv1Term n v =
      1 / 120 - (1 + 2 * v) / 5040 + (1 + 2 * v + 3 * v ^ 2) / 362880 := by
  simp only [sinResidualDeriv1Term_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
  ring

/-- Explicit rational-coefficient polynomial expansion of `sinResidualDeriv1Term 4 v`. -/
theorem sinResidualDeriv1Term_four_eq (v : ℝ) :
    sinResidualDeriv1Term 4 v = -(1 + 2 * v + 3 * v ^ 2 + 4 * v ^ 3) / 39916800 := by
  simp only [sinResidualDeriv1Term_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
  ring

/-- Explicit rational-coefficient polynomial expansion of
$\sum_{n = 0}^3 \mathrm{sinResidualDeriv2Term}_n(v)$. -/
theorem sum_range_four_sinResidualDeriv2Term_eq (v : ℝ) :
    ∑ n ∈ Finset.range 4, sinResidualDeriv2Term n v =
      -2 / 5040 + (2 + 6 * v) / 362880 := by
  simp only [sinResidualDeriv2Term_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
  ring

/-- Explicit rational-coefficient polynomial expansion of `sinResidualDeriv2Term 4 v`. -/
theorem sinResidualDeriv2Term_four_eq (v : ℝ) :
    sinResidualDeriv2Term 4 v = -(2 + 6 * v + 12 * v ^ 2) / 39916800 := by
  simp only [sinResidualDeriv2Term_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
  ring

private lemma tsum_alternating_nonneg {c : ℕ → ℝ}
    (hc : Summable c) (hpos : ∀ k, 0 ≤ c k) (hanti : ∀ k, c (k + 1) ≤ c k) :
    0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * c k := by
  let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * c k
  have hg : Summable g := .of_norm_bounded hc fun k ↦ by
    simp [g, abs_of_nonneg (hpos k)]
  have heven : Summable (fun m : ℕ ↦ g (2 * m)) :=
    hg.comp_injective fun _ _ h ↦ by omega
  have hodd : Summable (fun m : ℕ ↦ g (2 * m + 1)) :=
    hg.comp_injective fun _ _ h ↦ by omega
  rw [← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
  refine tsum_nonneg fun m ↦ ?_
  have h0 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, h0]; norm_num
  simp only [g, h0, h1, one_mul, neg_one_mul]
  linarith [hanti (2 * m)]

private lemma alternating_four_sandwich {f c : ℕ → ℝ}
    (hf_eq : ∀ n, f n = (-1 : ℝ) ^ (n + 1) * c n)
    (hc : Summable c) (hpos : ∀ n, 4 ≤ n → 0 ≤ c n) (hanti : ∀ n, 4 ≤ n → c (n + 1) ≤ c n) :
    ∑ n ∈ Finset.range 4, f n + f 4 ≤ ∑' n : ℕ, f n ∧
      ∑' n : ℕ, f n ≤ ∑ n ∈ Finset.range 4, f n := by
  have hf : Summable f := .of_norm_bounded hc.abs fun n ↦ by
    rw [hf_eq n]
    simp
  constructor
  · have hsplit := (Summable.sum_add_tsum_nat_add 5 hf).symm
    rw [Finset.sum_range_succ] at hsplit
    have htail_pos : 0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 5) :=
      tsum_alternating_nonneg (hc.comp_injective fun _ _ h ↦ by omega)
        (fun k ↦ hpos (k + 5) (by omega)) (fun k ↦ hanti (k + 5) (by omega))
    have htail_eq : (∑' k : ℕ, f (k + 5)) = ∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 5) :=
      tsum_congr fun k ↦ by
        rw [hf_eq (k + 5), show k + 5 + 1 = k + 6 by omega, pow_add]
        norm_num
    linarith
  · have hsplit := (Summable.sum_add_tsum_nat_add 4 hf).symm
    have htail_pos : 0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 4) :=
      tsum_alternating_nonneg (hc.comp_injective fun _ _ h ↦ by omega)
        (fun k ↦ hpos (k + 4) (by omega)) (fun k ↦ hanti (k + 4) (by omega))
    have htail_eq : (∑' k : ℕ, f (k + 4)) = -(∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 4)) := by
      rw [← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      rw [hf_eq (k + 4), show k + 4 + 1 = k + 5 by omega, pow_add]
      norm_num
    linarith

private lemma odd_factorial_succ (n : ℕ) :
    ((2 * (n + 1) + 3).factorial : ℝ) =
      (2 * n + 4 : ℝ) * (2 * n + 5 : ℝ) * ((2 * n + 3).factorial : ℝ) := by
  have h1 : 2 * (n + 1) + 3 = (2 * n + 4) + 1 := by omega
  have h2 : 2 * n + 4 = (2 * n + 3) + 1 := by omega
  rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
  push_cast
  ring

private lemma sinResidual_abs_sandwich {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    sinResidualPoly4 v + sinResidualTerm 4 v ≤ sinResidualKernel v ∧
      sinResidualKernel v ≤ sinResidualPoly4 v := by
  let c : ℕ → ℝ := fun n ↦ (∑ j ∈ Finset.range (n + 1), v ^ j) / ((2 * n + 3).factorial : ℝ)
  have hc_sum : Summable c := by
    refine .of_nonneg_of_le (fun n ↦ div_nonneg
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg hv.1 j) (by positivity)) (fun n ↦ ?_)
      (summable_poly_mul_pow_div_odd_factorial (R := 1) le_rfl)
    rw [div_le_div_iff_of_pos_right (by positivity), one_pow, mul_one]
    have hle : ∑ j ∈ Finset.range (n + 1), v ^ j ≤ ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hv.1 hv.2
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    calc ∑ j ∈ Finset.range (n + 1), v ^ j
        ≤ (n + 1 : ℝ) := by simpa using hle
      _ ≤ (n + 1 : ℝ) ^ 3 := le_self_pow₀ hn1 (by omega)
  have hc_anti : ∀ n, 4 ≤ n → c (n + 1) ≤ c n := by
    intro n _
    dsimp only [c]
    rw [odd_factorial_succ n, ← div_div, div_le_div_iff_of_pos_right (by positivity),
      div_le_iff₀ (by positivity), Finset.sum_range_succ]
    have h0 : 1 ≤ ∑ j ∈ Finset.range (n + 1), v ^ j := by
      have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      simpa using Finset.single_le_sum (fun j _ ↦ pow_nonneg hv.1 j) hmem
    have hvn : v ^ (n + 1) ≤ 1 := pow_le_one₀ hv.1 hv.2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hfac : 20 ≤ (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 5) := by nlinarith
    nlinarith
  have hsand := alternating_four_sandwich (f := fun n ↦ sinResidualTerm n v) (c := c)
    (fun n ↦ by dsimp only [c]; rw [sinResidualTerm_def]; ring)
    hc_sum
    (fun n _ ↦ div_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg hv.1 j) (by positivity))
    hc_anti
  simpa only [sinResidualPoly4_def, sinResidualKernel_def] using hsand

/-- Lower alternating-series bound $\Phi_4(v) + \mathrm{sinResidualTerm}_4(v) \le \Phi(v)$ for all
$v \in [0, 1]$. -/
theorem sinResidualKernel_ge_poly4_add_term4 {v : ℝ} (hv : v ∈ Icc 0 1) :
    sinResidualPoly4 v + sinResidualTerm 4 v ≤ sinResidualKernel v :=
  (sinResidual_abs_sandwich hv).1

/-- Upper alternating-series bound $\Phi(v) \le \Phi_4(v)$ for all $v \in [0, 1]$. -/
theorem sinResidualKernel_le_poly4 {v : ℝ} (hv : v ∈ Icc 0 1) :
    sinResidualKernel v ≤ sinResidualPoly4 v :=
  (sinResidual_abs_sandwich hv).2

/-- Uniform negative upper bound $\Phi(v) < -3 / 20$ on $[0, 1]$. -/
theorem sinResidualKernel_lt_neg_three_div_twenty {v : ℝ} (hv : v ∈ Icc 0 1) :
    sinResidualKernel v < -3 / 20 := by
  have hle := sinResidualKernel_le_poly4 hv
  rw [sinResidualPoly4_eq] at hle
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v ≤ 1 := hv.2
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hv3 : v ^ 3 ≤ 1 := pow_le_one₀ hv0 hv1
  linarith

/-- Strict negativity $\Phi(v) < 0$ for every $v \in [0, 1]$. -/
theorem sinResidualKernel_neg {v : ℝ} (hv : v ∈ Icc 0 1) : sinResidualKernel v < 0 :=
  (sinResidualKernel_lt_neg_three_div_twenty hv).trans (by norm_num)

/-- Strict negativity $\Phi(\cos^2(x)) < 0$ for every $x \in \mathbb{R}$. -/
theorem sinResidualKernel_cos_sq_neg (x : ℝ) : sinResidualKernel (Real.cos x ^ 2) < 0 :=
  sinResidualKernel_neg
    ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]⟩

/-- Exact characterization of the real zeros of $\tilde{P}(x)$:
$\tilde{P}(x) = 0$ if and only if $x = h \frac{\pi}{2}$ for some $h \in \mathbb{Z}$. -/
theorem periodicPart_eq_zero_iff (x : ℝ) :
    periodicPart x = 0 ↔ ∃ h : ℤ, x = h * (Real.pi / 2) := by
  rw [periodicPart_eq_sin_mul_cos_mul_kernel, mul_eq_zero]
  have hker : sinResidualKernel (Real.cos x ^ 2) ≠ 0 := (sinResidualKernel_cos_sq_neg x).ne
  simp only [hker, or_false]
  have hsin2 : Real.sin x * Real.cos x = 0 ↔ Real.sin (2 * x) = 0 := by
    rw [Real.sin_two_mul, mul_assoc, mul_eq_zero]
    norm_num
  rw [hsin2, Real.sin_eq_zero_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, by linarith⟩, fun ⟨h, hh⟩ ↦ ⟨h, by linarith⟩⟩

/-- $\pi$ is the least positive period of $\tilde{P}(x)$. -/
theorem isLeast_pos_period_periodicPart :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic periodicPart p} Real.pi := by
  refine ⟨⟨Real.pi_pos, periodic_periodicPart_pi⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hp_zero : periodicPart p = 0 := by simpa using hper 0
  obtain ⟨h, rfl⟩ := (periodicPart_eq_zero_iff p).mp hp_zero
  have hh_pos : (0 : ℝ) < (h : ℝ) := by
    by_contra hh0
    push Not at hh0
    linarith [mul_nonpos_of_nonpos_of_nonneg hh0 (half_pos Real.pi_pos).le]
  have hh_lt : (h : ℝ) < 2 := by
    nlinarith [Real.pi_pos]
  have hh_eq : h = 1 := by
    have h1 : 0 < h := Int.cast_pos.mp hh_pos
    have h2 : h < 2 := by exact_mod_cast hh_lt
    omega
  subst hh_eq
  have hq := hper (Real.pi / 4)
  have hshift : (Real.pi / 4 : ℝ) + (1 : ℤ) * (Real.pi / 2) = -(Real.pi / 4) + Real.pi := by
    push_cast; ring
  rw [hshift, periodic_periodicPart_pi (-(Real.pi / 4)), periodicPart_neg] at hq
  have hpi4_zero : periodicPart (Real.pi / 4) = 0 := by linarith
  obtain ⟨m, hm⟩ := (periodicPart_eq_zero_iff (Real.pi / 4)).mp hpi4_zero
  have hm_int : (1 : ℝ) = 2 * (m : ℝ) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi_ne] at hm
    linarith
  have hm_z : (1 : ℤ) = 2 * m := by exact_mod_cast hm_int
  omega

/-- The infimum of all positive periods of $\tilde{P}(x)$ equals $\pi$. -/
theorem sInf_pos_period_periodicPart :
    sInf {p : ℝ | 0 < p ∧ Function.Periodic periodicPart p} = Real.pi :=
  isLeast_pos_period_periodicPart.csInf_eq

/-- Global smooth derivative identity for $\tilde{P}$:
$\tilde{P}'(x) = \cos(\cos(x)) - \sin(1) - \cos^2(x) \Phi(\cos^2(x))$ for every
$x \in \mathbb{R}$. -/
theorem hasDerivAt_periodicPart (x : ℝ) :
    HasDerivAt periodicPart
      (Real.cos (Real.cos x) - Real.sin 1 - Real.cos x ^ 2 * sinResidualKernel (Real.cos x ^ 2))
      x := by
  have hsc : HasDerivAt (fun t ↦ Real.sin t * Real.cos t) (Real.cos x ^ 2 - Real.sin x ^ 2) x :=
    ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hcos2 : HasDerivAt (fun t ↦ Real.cos t ^ 2) (-2 * Real.sin x * Real.cos x) x :=
    ((hasDerivAt_pow 2 (Real.cos x)).comp x (Real.hasDerivAt_cos x)).congr_deriv (by norm_num; ring)
  have hker : HasDerivAt (fun t ↦ sinResidualKernel (Real.cos t ^ 2))
      (deriv sinResidualKernel (Real.cos x ^ 2) * (-2 * Real.sin x * Real.cos x)) x :=
    HasDerivAt.comp (h₂ := sinResidualKernel) x
      (differentiable_sinResidualKernel (Real.cos x ^ 2)).hasDerivAt hcos2
  have hprod : HasDerivAt periodicPart
      ((Real.cos x ^ 2 - Real.sin x ^ 2) * sinResidualKernel (Real.cos x ^ 2) +
        Real.sin x * Real.cos x *
          (deriv sinResidualKernel (Real.cos x ^ 2) * (-2 * Real.sin x * Real.cos x))) x :=
    (hsc.mul hker).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ periodicPart_eq_sin_mul_cos_mul_kernel t)
  refine hprod.congr_deriv ?_
  have hu := sin_one_sub_cos_eq_kernel_deriv (Real.cos x)
  have hsq : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  calc (Real.cos x ^ 2 - Real.sin x ^ 2) * sinResidualKernel (Real.cos x ^ 2) +
        Real.sin x * Real.cos x *
          (deriv sinResidualKernel (Real.cos x ^ 2) * (-2 * Real.sin x * Real.cos x))
      = (2 * Real.cos x ^ 2 - 1) * sinResidualKernel (Real.cos x ^ 2) -
          2 * Real.cos x ^ 2 * (1 - Real.cos x ^ 2) *
            deriv sinResidualKernel (Real.cos x ^ 2) := by
          linear_combination (-sinResidualKernel (Real.cos x ^ 2) -
            2 * Real.cos x ^ 2 * deriv sinResidualKernel (Real.cos x ^ 2)) * hsq
    _ = Real.cos (Real.cos x) - Real.sin 1 -
          Real.cos x ^ 2 * sinResidualKernel (Real.cos x ^ 2) := by
          linarith

/-- Pointwise `deriv` formula for $\tilde{P}'(x)$ valid for all $x \in \mathbb{R}$. -/
theorem deriv_periodicPart (x : ℝ) :
    deriv periodicPart x =
      Real.cos (Real.cos x) - Real.sin 1 - Real.cos x ^ 2 * sinResidualKernel (Real.cos x ^ 2) :=
  (hasDerivAt_periodicPart x).deriv

/-- Quotient expression
$\tilde{P}'(x) = \cos(\cos(x)) + (\cos(x)\sin(\cos(x)) - \sin(1)) / \sin^2(x)$
for all $x \in \mathbb{R}$ with $\sin(x) \neq 0$. -/
theorem deriv_periodicPart_eq_div_sin_sq {x : ℝ} (hx : Real.sin x ≠ 0) :
    deriv periodicPart x =
      Real.cos (Real.cos x) +
        (Real.cos x * Real.sin (Real.cos x) - Real.sin 1) / Real.sin x ^ 2 := by
  rw [deriv_periodicPart]
  have hfac := sin_one_mul_sub_sin_eq (Real.cos x)
  have hsq := Real.sin_sq_add_cos_sq x
  have hsin2 : Real.sin x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  field_simp [hsin2]
  linear_combination Real.cos x * hfac -
    (Real.sin 1 + Real.cos x ^ 2 * sinResidualKernel (Real.cos x ^ 2)) * hsq

/-- Exact derivative $\tilde{P}'(0) = (\cos(1) - \sin(1)) / 2$ at $x = 0$. -/
theorem deriv_periodicPart_zero :
    deriv periodicPart 0 = (Real.cos 1 - Real.sin 1) / 2 := by
  rw [deriv_periodicPart, Real.cos_zero, one_pow, one_mul, sinResidualKernel_one]
  ring

/-- Exact derivative $\tilde{P}'(\pi / 2) = 1 - \sin(1)$ at $x = \pi / 2$. -/
theorem deriv_periodicPart_pi_div_two :
    deriv periodicPart (Real.pi / 2) = 1 - Real.sin 1 := by
  rw [deriv_periodicPart, Real.cos_pi_div_two, Real.cos_zero]
  ring

private lemma hasDerivAt_sinResidualTerm (n : ℕ) (v : ℝ) :
    HasDerivAt (sinResidualTerm n) (sinResidualDeriv1Term n v) v := by
  rw [funext (sinResidualTerm_def n), sinResidualDeriv1Term_def]
  exact (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_pow j v).const_mul _

private lemma hasDerivAt_sinResidualDeriv1Term (n : ℕ) (v : ℝ) :
    HasDerivAt (sinResidualDeriv1Term n) (sinResidualDeriv2Term n v) v := by
  rw [funext (sinResidualDeriv1Term_def n), sinResidualDeriv2Term_def]
  refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul _
  rcases j with _ | m
  · exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp) |>.congr_deriv (by norm_num)
  · refine ((hasDerivAt_pow m v).const_mul ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
    push_cast
    ring

private lemma norm_sinResidualDeriv1Term_le_on_ball {v : ℝ} (hv : v ∈ Ioo (-2 : ℝ) 2) (n : ℕ) :
    ‖sinResidualDeriv1Term n v‖ ≤
      (n + 1 : ℝ) ^ 3 * 2 ^ n / ((2 * n + 3).factorial : ℝ) := by
  have hv_abs : |v| ≤ 2 := abs_le.mpr ⟨hv.1.le, hv.2.le⟩
  rw [sinResidualDeriv1Term_def, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, Nat.abs_cast, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsum : |∑ j ∈ Finset.range (n + 1), (j : ℝ) * v ^ (j - 1)| ≤
      ∑ _j ∈ Finset.range (n + 1), (n + 1 : ℝ) * 2 ^ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_lt : j < n + 1 := Finset.mem_range.mp hj
    have hj_le : (j : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hj_lt.le
    rw [abs_mul, Nat.abs_cast, abs_pow]
    exact mul_le_mul hj_le
      ((pow_le_pow_left₀ (abs_nonneg v) hv_abs (j - 1)).trans
        (pow_le_pow_right₀ (by norm_num) (by omega)))
      (by positivity) (by positivity)
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  calc |∑ j ∈ Finset.range (n + 1), (j : ℝ) * v ^ (j - 1)|
      ≤ (n + 1 : ℝ) * ((n + 1 : ℝ) * 2 ^ n) := by simpa using hsum
    _ = (n + 1 : ℝ) ^ 2 * 2 ^ n := by ring
    _ ≤ (n + 1 : ℝ) ^ 3 * 2 ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith

private lemma norm_sinResidualDeriv2Term_le_on_ball {v : ℝ} (hv : v ∈ Ioo (-2 : ℝ) 2) (n : ℕ) :
    ‖sinResidualDeriv2Term n v‖ ≤
      (n + 1 : ℝ) ^ 3 * 2 ^ n / ((2 * n + 3).factorial : ℝ) := by
  have hv_abs : |v| ≤ 2 := abs_le.mpr ⟨hv.1.le, hv.2.le⟩
  rw [sinResidualDeriv2Term_def, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, Nat.abs_cast, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsum : |∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((j : ℝ) - 1) * v ^ (j - 2)| ≤
      ∑ _j ∈ Finset.range (n + 1), (n + 1 : ℝ) ^ 2 * 2 ^ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_lt : j < n + 1 := Finset.mem_range.mp hj
    have hj_coef : |(j : ℝ) * ((j : ℝ) - 1)| ≤ (n + 1 : ℝ) ^ 2 := by
      rcases j with _ | m
      · norm_num
        positivity
      · have hm : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hj_lt.le
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) := by
          push_cast; nlinarith
        rw [abs_of_nonneg hnonneg]
        push_cast
        nlinarith
    rw [abs_mul, abs_pow]
    exact mul_le_mul hj_coef
      ((pow_le_pow_left₀ (abs_nonneg v) hv_abs (j - 2)).trans
        (pow_le_pow_right₀ (by norm_num) (by omega)))
      (by positivity) (by positivity)
  calc |∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((j : ℝ) - 1) * v ^ (j - 2)|
      ≤ (n + 1 : ℝ) * ((n + 1 : ℝ) ^ 2 * 2 ^ n) := by simpa using hsum
    _ = (n + 1 : ℝ) ^ 3 * 2 ^ n := by ring

private lemma hasDerivAt_sinResidualKernel_on_ball {v : ℝ} (hv : v ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt sinResidualKernel (∑' n : ℕ, sinResidualDeriv1Term n v) v :=
  hasDerivAt_tsum_of_isPreconnected
    (summable_poly_mul_pow_div_odd_factorial (R := 2) (by norm_num))
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ hasDerivAt_sinResidualTerm n y)
    (fun n y hy ↦ norm_sinResidualDeriv1Term_le_on_ball hy n)
    (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2)
    (summable_sinResidualTerm 0) hv

private lemma deriv_sinResidualKernel_eq_tsum {v : ℝ} (hv : v ∈ Ioo (-2 : ℝ) 2) :
    deriv sinResidualKernel v = ∑' n : ℕ, sinResidualDeriv1Term n v :=
  (hasDerivAt_sinResidualKernel_on_ball hv).deriv

private lemma deriv_deriv_sinResidualKernel_eq_tsum {v : ℝ} (hv : v ∈ Ioo (-2 : ℝ) 2) :
    deriv (deriv sinResidualKernel) v = ∑' n : ℕ, sinResidualDeriv2Term n v := by
  have hsum0 : Summable (fun n : ℕ ↦ sinResidualDeriv1Term n 0) :=
    .of_norm_bounded (summable_poly_mul_pow_div_odd_factorial (R := 2) (by norm_num))
      (norm_sinResidualDeriv1Term_le_on_ball (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2))
  have hd2 := hasDerivAt_tsum_of_isPreconnected
    (summable_poly_mul_pow_div_odd_factorial (R := 2) (by norm_num))
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ hasDerivAt_sinResidualDeriv1Term n y)
    (fun n y hy ↦ norm_sinResidualDeriv2Term_le_on_ball hy n)
    (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2)
    hsum0 hv
  have heq : deriv sinResidualKernel =ᶠ[𝓝 v] fun y ↦ ∑' n : ℕ, sinResidualDeriv1Term n y := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with y hy
    exact deriv_sinResidualKernel_eq_tsum hy
  exact (hd2.congr_of_eventuallyEq heq).deriv

private lemma sinResidualDeriv1_sandwich {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∑ n ∈ Finset.range 4, sinResidualDeriv1Term n v + sinResidualDeriv1Term 4 v ≤
        deriv sinResidualKernel v ∧
      deriv sinResidualKernel v ≤ ∑ n ∈ Finset.range 4, sinResidualDeriv1Term n v := by
  have hv_ball : v ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [deriv_sinResidualKernel_eq_tsum hv_ball]
  let c : ℕ → ℝ := fun n ↦
    (∑ j ∈ Finset.range (n + 1), (j : ℝ) * v ^ (j - 1)) / ((2 * n + 3).factorial : ℝ)
  have hc_pos : ∀ n, 0 ≤ c n := fun n ↦
    div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hv.1 _))
      (by positivity)
  have hc_sum : Summable c := by
    refine .of_nonneg_of_le hc_pos (fun n ↦ ?_)
      (summable_poly_mul_pow_div_odd_factorial (R := 2) (by norm_num))
    have hnorm := norm_sinResidualDeriv1Term_le_on_ball hv_ball n
    rw [sinResidualDeriv1Term_def, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, Nat.abs_cast, one_div_mul_eq_div,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hv.1 _))] at hnorm
    exact hnorm
  have hc_anti : ∀ n, 4 ≤ n → c (n + 1) ≤ c n := by
    intro n hn
    dsimp only [c]
    rw [odd_factorial_succ n, ← div_div, div_le_div_iff_of_pos_right (by positivity),
      div_le_iff₀ (by positivity), Finset.sum_range_succ, Nat.add_sub_cancel]
    have hterm_n : (n : ℝ) * v ^ (n - 1) ≤ ∑ j ∈ Finset.range (n + 1), (j : ℝ) * v ^ (j - 1) :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hv.1 (j - 1)))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hpow : v ^ n ≤ v ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hv.1 _) hv.2
    have hnext : ((n + 1 : ℕ) : ℝ) * v ^ n ≤ 2 * ((n : ℝ) * v ^ (n - 1)) := by
      have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc ((n + 1 : ℕ) : ℝ) * v ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * v ^ (n - 1) :=
            mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ ≤ (2 * (n : ℝ)) * v ^ (n - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hv.1 _)
            push_cast; linarith
        _ = 2 * ((n : ℝ) * v ^ (n - 1)) := by ring
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hfac : 20 ≤ (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 5) := by nlinarith
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), (j : ℝ) * v ^ (j - 1) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hv.1 (j - 1))
    nlinarith
  exact alternating_four_sandwich
    (fun n ↦ by dsimp only [c]; rw [sinResidualDeriv1Term_def]; ring)
    hc_sum (fun n _ ↦ hc_pos n) hc_anti

private lemma nat_mul_pred_nonneg (j : ℕ) : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) := by
  rcases j with _ | m
  · norm_num
  · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    nlinarith

private lemma sinResidualDeriv2_sandwich {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∑ n ∈ Finset.range 4, sinResidualDeriv2Term n v + sinResidualDeriv2Term 4 v ≤
        deriv (deriv sinResidualKernel) v ∧
      deriv (deriv sinResidualKernel) v ≤ ∑ n ∈ Finset.range 4, sinResidualDeriv2Term n v := by
  have hv_ball : v ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [deriv_deriv_sinResidualKernel_eq_tsum hv_ball]
  let c : ℕ → ℝ := fun n ↦
    (∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((j : ℝ) - 1) * v ^ (j - 2)) /
      ((2 * n + 3).factorial : ℝ)
  have hterm_nn : ∀ j : ℕ, 0 ≤ (j : ℝ) * ((j : ℝ) - 1) * v ^ (j - 2) := fun j ↦
    mul_nonneg (nat_mul_pred_nonneg j) (pow_nonneg hv.1 _)
  have hc_pos : ∀ n, 0 ≤ c n := fun n ↦
    div_nonneg (Finset.sum_nonneg fun j _ ↦ hterm_nn j) (by positivity)
  have hc_sum : Summable c := by
    refine .of_nonneg_of_le hc_pos (fun n ↦ ?_)
      (summable_poly_mul_pow_div_odd_factorial (R := 2) (by norm_num))
    have hnorm := norm_sinResidualDeriv2Term_le_on_ball hv_ball n
    rw [sinResidualDeriv2Term_def, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, Nat.abs_cast, one_div_mul_eq_div,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hterm_nn j)] at hnorm
    exact hnorm
  have hc_anti : ∀ n, 4 ≤ n → c (n + 1) ≤ c n := by
    intro n hn
    dsimp only [c]
    rw [odd_factorial_succ n, ← div_div, div_le_div_iff_of_pos_right (by positivity),
      div_le_iff₀ (by positivity), Finset.sum_range_succ]
    have hterm_n : (n : ℝ) * ((n : ℝ) - 1) * v ^ (n - 2) ≤
        ∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((j : ℝ) - 1) * v ^ (j - 2) :=
      Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hpow : v ^ ((n + 1) - 2) ≤ v ^ (n - 2) := by
      have hn2 : (n + 1) - 2 = (n - 2) + 1 := by omega
      rw [hn2, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hv.1 _) hv.2
    have hnext : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * v ^ ((n + 1) - 2) ≤
        3 * ((n : ℝ) * ((n : ℝ) - 1) * v ^ (n - 2)) := by
      have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * v ^ ((n + 1) - 2)
          ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * v ^ (n - 2) :=
            mul_le_mul_of_nonneg_left hpow (nat_mul_pred_nonneg (n + 1))
        _ ≤ (3 * ((n : ℝ) * ((n : ℝ) - 1))) * v ^ (n - 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hv.1 _)
            push_cast; nlinarith
        _ = 3 * ((n : ℝ) * ((n : ℝ) - 1) * v ^ (n - 2)) := by ring
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hfac : 20 ≤ (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 5) := by nlinarith
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((j : ℝ) - 1) * v ^ (j - 2) :=
      Finset.sum_nonneg fun j _ ↦ hterm_nn j
    nlinarith
  exact alternating_four_sandwich
    (fun n ↦ by dsimp only [c]; rw [sinResidualDeriv2Term_def]; ring)
    hc_sum (fun n _ ↦ hc_pos n) hc_anti

/-- Lower alternating-series polynomial bound on $\Phi'(v)$ for all $v \in [0, 1]$. -/
theorem deriv_sinResidualKernel_ge {v : ℝ} (hv : v ∈ Icc 0 1) :
    ∑ n ∈ Finset.range 4, sinResidualDeriv1Term n v + sinResidualDeriv1Term 4 v ≤
      deriv sinResidualKernel v :=
  (sinResidualDeriv1_sandwich hv).1

/-- Upper alternating-series polynomial bound on $\Phi'(v)$ for all $v \in [0, 1]$. -/
theorem deriv_sinResidualKernel_le {v : ℝ} (hv : v ∈ Icc 0 1) :
    deriv sinResidualKernel v ≤ ∑ n ∈ Finset.range 4, sinResidualDeriv1Term n v :=
  (sinResidualDeriv1_sandwich hv).2

/-- Lower alternating-series polynomial bound on $\Phi''(v)$ for all $v \in [0, 1]$. -/
theorem deriv_deriv_sinResidualKernel_ge {v : ℝ} (hv : v ∈ Icc 0 1) :
    ∑ n ∈ Finset.range 4, sinResidualDeriv2Term n v + sinResidualDeriv2Term 4 v ≤
      deriv (deriv sinResidualKernel) v :=
  (sinResidualDeriv2_sandwich hv).1

/-- Upper alternating-series polynomial bound on $\Phi''(v)$ for all $v \in [0, 1]$. -/
theorem deriv_deriv_sinResidualKernel_le {v : ℝ} (hv : v ∈ Icc 0 1) :
    deriv (deriv sinResidualKernel) v ≤ ∑ n ∈ Finset.range 4, sinResidualDeriv2Term n v :=
  (sinResidualDeriv2_sandwich hv).2

/-- Product-rule derivative of $w \mapsto w \Phi(w)$ at any $v \in \mathbb{R}$. -/
theorem hasDerivAt_mul_sinResidualKernel (v : ℝ) :
    HasDerivAt (fun w ↦ w * sinResidualKernel w)
      (sinResidualKernel v + v * deriv sinResidualKernel v) v :=
  (((hasDerivAt_id v).mul (differentiable_sinResidualKernel v).hasDerivAt).congr_deriv
    (by dsimp only [id]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Uniform negative upper bound $(w \mapsto w \Phi(w))'(v) < -17 / 120$ across $[0, 1]$
(note that at $v = 1$ the exact value is $(\cos(1) - 2\sin(1)) / 8 \approx -0.14283$, strictly
below $-17 / 120 \approx -0.14167$). -/
theorem deriv_mul_sinResidualKernel_lt {v : ℝ} (hv : v ∈ Icc 0 1) :
    deriv (fun w ↦ w * sinResidualKernel w) v < -17 / 120 := by
  rw [(hasDerivAt_mul_sinResidualKernel v).deriv]
  have h0 := sinResidualKernel_le_poly4 hv
  have h1 := deriv_sinResidualKernel_le hv
  rw [sinResidualPoly4_eq] at h0
  rw [sum_range_four_sinResidualDeriv1Term_eq] at h1
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v ≤ 1 := hv.2
  have hv_mul : v * deriv sinResidualKernel v ≤
      v * (1 / 120 - (1 + 2 * v) / 5040 + (1 + 2 * v + 3 * v ^ 2) / 362880) :=
    mul_le_mul_of_nonneg_left h1 hv0
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hv3 : v ^ 3 ≤ 1 := pow_le_one₀ hv0 hv1
  linarith

/-- Strict negativity $(w \mapsto w \Phi(w))'(v) < 0$ for all $v \in [0, 1]$. -/
theorem deriv_mul_sinResidualKernel_neg {v : ℝ} (hv : v ∈ Icc 0 1) :
    deriv (fun w ↦ w * sinResidualKernel w) v < 0 :=
  (deriv_mul_sinResidualKernel_lt hv).trans (by norm_num)

end Papers.arxiv_2401_08080
