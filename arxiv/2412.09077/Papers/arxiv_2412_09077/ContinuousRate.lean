module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2412_09077.ContinuousLyapunov

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2412_09077.Auxiliary

/-!
# Continuous-Time Symplectic ODE Convergence Rate and Integral Bounds

This module formalizes Theorem 1 of Yuan–Zhang (`arXiv:2412.09077v1`, Section 2): monotonicity and
finite nonnegative asymptotic limit of the continuous-time Lyapunov function
(`\eqref{eq:continuouscondition}`), the $O(1/(a_t b_t))$ objective-gap convergence rate
(`\eqref{eq:continuousrate}`), the dissipation integral bounds (`\eqref{eq:integralvalue}` and
the $L^{-1}$-weighted `\eqref{eq:integralnorm}`), and the counterexample resolving the missing
$L^{-1}$-subscript in `\eqref{eq:integralnorm}`.

## Main declarations

* `Papers.arxiv_2412_09077.antitoneOn_continuousLyapunov`: monotonicity and nonnegative limit of
  `continuousLyapunov` along symplectic ODE trajectories.
* `Papers.arxiv_2412_09077.continuous_rate_bound`: $O(1/(a_t b_t))$ objective-gap rate bound.
* `Papers.arxiv_2412_09077.integrableOn_and_integral_inner_grad_le`: integrability and upper bound
  for `(a_t - A'_t) ⟪∇f(X_t), X_t - x*⟫` on `(0, ∞)`.
* `Papers.arxiv_2412_09077.integrableOn_and_integral_normL_grad_sq_le`,
  `Papers.arxiv_2412_09077.integral_norm_grad_sq_le_of_id`: repaired $L^{-1}$-weighted
  gradient-norm integral bound and `L = id` specialization.
* `Papers.arxiv_2412_09077.counterexample_continuous_integral_unweighted_norm`: counterexample
  refuting the unweighted gradient-norm integral inequality for general `L ≠ I`.

## Source correspondence

* Section 2 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 223–265,
  `\eqref{eq:continuouscondition}`, `\eqref{eq:continuousrate}`, `\eqref{eq:integralvalue}`,
  `\eqref{eq:integralnorm}`): `Papers.arxiv_2412_09077.antitoneOn_continuousLyapunov`,
  `Papers.arxiv_2412_09077.continuous_rate_bound`,
  `Papers.arxiv_2412_09077.integrableOn_and_integral_inner_grad_le`,
  `Papers.arxiv_2412_09077.integrableOn_and_integral_normL_grad_sq_le`.

## Formalization Notes

* Section 2, line 237 (`\eqref{eq:integralnorm}` in `\label{thm:continuousrate}`,
  `arXiv:2412.09077v1`): the displayed bound uses the unweighted norm squared
  `‖∇ f(X(t))‖²` rather than `‖∇ f(X(t))‖_{L⁻¹}²` from the proof (line 262). The bound holds
  with `normL (posDefInv L hL)`
  (`Papers.arxiv_2412_09077.integrableOn_and_integral_normL_grad_sq_le`) and for `L = id`
  (`Papers.arxiv_2412_09077.integral_norm_grad_sq_le_of_id`), and is refuted for general `L ≠ I`
  by `Papers.arxiv_2412_09077.counterexample_continuous_integral_unweighted_norm` (`32 > 8` for
  `L = 8 I`, `f(x) = 4 x²`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2412_09077

section ContinuousRateTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuousOn_lyapunov_ab {L : H →L[ℝ] H} {hL : IsPosDefOp L} {f : H → ℝ}
    {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_diff : ContDiff ℝ 1 f) (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) (xStar : H) :
    ContinuousOn (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar) (Ici 0) :=
  continuousOn_continuousLyapunov hL.isPositive xStar hf_diff.continuous hsol.continuousOn_mul_ab
    hsol.continuousOn_X hsol.continuousOn_Z

private lemma differentiableAt_lyapunov_ab {L : H →L[ℝ] H} {hL : IsPosDefOp L} {f : H → ℝ}
    {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_diff : ContDiff ℝ 1 f) (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) (xStar : H) :
    ∀ t > 0, DifferentiableAt ℝ (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar) t :=
  fun _ ht ↦
    (hasDerivAt_continuousLyapunov hsol hf_diff.differentiable_one xStar ht).differentiableAt

private lemma nonneg_lyapunov_ab {L : H →L[ℝ] H} {hL : IsPosDefOp L} {f : H → ℝ}
    {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) {xStar : H}
    (hxStar : xStar ∈ realMinimizerSet f) :
    ∀ t ≥ 0, 0 ≤ continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar t :=
  fun _ ht ↦ continuousLyapunov_nonneg L X Z
    (mul_nonneg (hsol.a_nonneg ht) (hsol.b_nonneg ht))
    (isMinOn_univ_iff.2 (mem_realMinimizerSet_iff.1 hxStar))

private lemma inner_gradient_sub_minimizer_nonneg {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_diff : ContDiff ℝ 1 f) {xStar : H} (hxStar : xStar ∈ realMinimizerSet f) (x : H) :
    0 ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hf_diff.differentiable_one z).hasGradientAt)).1 hf_conv
    x (mem_univ _) xStar (mem_univ _)
  have hfx : 0 ≤ f x - f xStar := sub_nonneg.2 (mem_realMinimizerSet_iff.1 hxStar x)
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at htan
  linarith

/-- Monotonicity and finite nonnegative asymptotic limit of `continuousLyapunov` along a
symplectic ODE solution when `0 ≤ deriv (fun s ↦ a s * b s) t ≤ a t` on `(0, ∞)`. -/
theorem antitoneOn_continuousLyapunov {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    (hA_nonneg : ∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t)
    {xStar : H} (hxStar : xStar ∈ realMinimizerSet f) :
    AntitoneOn (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar) (Ici 0) ∧
      ∃ E_inf : ℝ, 0 ≤ E_inf ∧
        Tendsto (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar) atTop (𝓝 E_inf) := by
  have hderiv : ∀ t > 0,
      deriv (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar) t ≤ -(0 : ℝ) := fun t ht ↦ by
    have hle := deriv_continuousLyapunov_le hf_conv hf_diff.differentiable_one hsol hA_nonneg
      xStar ht
    have h1 : 0 ≤ (a t - deriv (fun s ↦ a s * b s) t) * ⟪gradient f (X t), X t - xStar⟫_ℝ :=
      mul_nonneg (sub_nonneg.2 (hA_le t ht))
        (inner_gradient_sub_minimizer_nonneg hf_conv hf_diff hxStar (X t))
    have h2 : 0 ≤ a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2 :=
      mul_nonneg (mul_nonneg (hsol.a_pos ht).le (hsol.c_pos ht).le) (sq_nonneg _)
    linarith
  obtain ⟨hanti, hlim, _, _⟩ := antitoneOn_and_integrableOn_of_deriv_le_neg (t₀ := 0)
    (continuousOn_lyapunov_ab hf_diff hsol xStar) (differentiableAt_lyapunov_ab hf_diff hsol xStar)
    (nonneg_lyapunov_ab hsol hxStar) aestronglyMeasurable_const (fun _ _ ↦ le_rfl) hderiv
  exact ⟨hanti, hlim⟩

/-- `O(1 / (a_t b_t))` objective-gap convergence rate for the continuous-time symplectic ODE
trajectory. -/
theorem continuous_rate_bound {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    (hA_nonneg : ∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t)
    {t : ℝ} (ht : 0 < t) :
    f (X t) - realMinValue f ≤
      ((a 0 * b 0) / (a t * b t)) * (f x₀ - realMinValue f) +
        distL L x₀ (realMinimizerSet f) ^ 2 / (2 * (a t * b t)) := by
  have hAt_pos : 0 < a t * b t := mul_pos (hsol.a_pos ht) (hsol.b_pos ht)
  have hmul_le : (a t * b t) * (f (X t) - realMinValue f) ≤
      (a 0 * b 0) * (f x₀ - realMinValue f) +
        (1 / 2 : ℝ) * distL L x₀ (realMinimizerSet f) ^ 2 := by
    refine le_add_mul_distL_sq_of_forall hΩ (by norm_num) fun xStar hxStar ↦ ?_
    have hanti := (antitoneOn_continuousLyapunov hf_conv hf_diff hsol hA_nonneg hA_le hxStar).1
    have hEt : (a t * b t) * (f (X t) - f xStar) ≤
        continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar t :=
      le_continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar t
    have hE0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht.le
    rw [continuousLyapunov_zero L f _ hsol.X_zero hsol.Z_zero xStar] at hE0
    rw [realMinValue_eq_apply hxStar]
    exact hEt.trans hE0
  calc f (X t) - realMinValue f
      = ((a t * b t) * (f (X t) - realMinValue f)) / (a t * b t) := by
          rw [mul_div_cancel_left₀ _ hAt_pos.ne']
    _ ≤ ((a 0 * b 0) * (f x₀ - realMinValue f) +
          (1 / 2 : ℝ) * distL L x₀ (realMinimizerSet f) ^ 2) / (a t * b t) :=
        div_le_div_of_nonneg_right hmul_le hAt_pos.le
    _ = ((a 0 * b 0) / (a t * b t)) * (f x₀ - realMinValue f) +
          distL L x₀ (realMinimizerSet f) ^ 2 / (2 * (a t * b t)) := by ring

/-- Integrability and integral bound for `(a_t - A'_t) ⟪∇f(X_t), X_t - x*⟫` on `(0, ∞)`. -/
theorem integrableOn_and_integral_inner_grad_le {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    (hA_nonneg : ∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t)
    {xStar : H} (hxStar : xStar ∈ realMinimizerSet f) :
    IntegrableOn
        (fun t ↦ (a t - deriv (fun s ↦ a s * b s) t) * ⟪gradient f (X t), X t - xStar⟫_ℝ)
        (Ioi 0) volume ∧
      (∫ t in Ioi 0,
          (a t - deriv (fun s ↦ a s * b s) t) * ⟪gradient f (X t), X t - xStar⟫_ℝ) ≤
        (a 0 * b 0) * (f x₀ - realMinValue f) + (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2 := by
  let g₁ : ℝ → ℝ :=
    fun t ↦ (a t - deriv (fun s ↦ a s * b s) t) * ⟪gradient f (X t), X t - xStar⟫_ℝ
  have hg₁_nn : ∀ t > 0, 0 ≤ g₁ t := fun t ht ↦
    mul_nonneg (sub_nonneg.2 (hA_le t ht))
      (inner_gradient_sub_minimizer_nonneg hf_conv hf_diff hxStar (X t))
  have hderiv : ∀ t > 0,
      deriv (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar) t ≤ -g₁ t := fun t ht ↦ by
    have hle := deriv_continuousLyapunov_le hf_conv hf_diff.differentiable_one hsol hA_nonneg
      xStar ht
    have h2 : 0 ≤ a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2 :=
      mul_nonneg (mul_nonneg (hsol.a_pos ht).le (hsol.c_pos ht).le) (sq_nonneg _)
    linarith
  obtain ⟨_, _, hint, hbound⟩ := antitoneOn_and_integrableOn_of_deriv_le_neg (t₀ := 0)
    (continuousOn_lyapunov_ab hf_diff hsol xStar) (differentiableAt_lyapunov_ab hf_diff hsol xStar)
    (nonneg_lyapunov_ab hsol hxStar)
    (aestronglyMeasurable_sub_deriv_mul_inner_grad hsol hf_diff xStar) hg₁_nn hderiv
  rw [continuousLyapunov_zero L f _ hsol.X_zero hsol.Z_zero xStar, ← realMinValue_eq_apply hxStar]
    at hbound
  exact ⟨hint, hbound⟩

/-- Integrability and integral bound for `a_t c_t ‖∇f(X_t)‖_{L⁻¹}²` on `(0, ∞)` (repaired
preconditioned norm form). -/
theorem integrableOn_and_integral_normL_grad_sq_le {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    (hA_nonneg : ∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t) :
    IntegrableOn (fun t ↦ a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2)
        (Ioi 0) volume ∧
      (∫ t in Ioi 0, a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2) ≤
        (a 0 * b 0) * (f x₀ - realMinValue f) +
          (1 / 2 : ℝ) * distL L x₀ (realMinimizerSet f) ^ 2 := by
  let g₂ : ℝ → ℝ := fun t ↦ a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2
  have hg₂_nn : ∀ t > 0, 0 ≤ g₂ t := fun t ht ↦
    mul_nonneg (mul_nonneg (hsol.a_pos ht).le (hsol.c_pos ht).le) (sq_nonneg _)
  have hfor : ∀ xStar ∈ realMinimizerSet f,
      IntegrableOn g₂ (Ioi 0) volume ∧
        (∫ t in Ioi 0, g₂ t) ≤
          (a 0 * b 0) * (f x₀ - realMinValue f) + (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2 := by
    intro xStar hxStar
    have hderiv : ∀ t > 0,
        deriv (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar) t ≤ -g₂ t := fun t ht ↦ by
      have hle := deriv_continuousLyapunov_le hf_conv hf_diff.differentiable_one hsol hA_nonneg
        xStar ht
      have h1 : 0 ≤ (a t - deriv (fun s ↦ a s * b s) t) * ⟪gradient f (X t), X t - xStar⟫_ℝ :=
        mul_nonneg (sub_nonneg.2 (hA_le t ht))
          (inner_gradient_sub_minimizer_nonneg hf_conv hf_diff hxStar (X t))
      linarith
    obtain ⟨_, _, hint, hbound⟩ := antitoneOn_and_integrableOn_of_deriv_le_neg (t₀ := 0)
      (continuousOn_lyapunov_ab hf_diff hsol xStar)
      (differentiableAt_lyapunov_ab hf_diff hsol xStar) (nonneg_lyapunov_ab hsol hxStar)
      (aestronglyMeasurable_mul_normL_posDefInv_grad_sq hsol hf_diff) hg₂_nn hderiv
    rw [continuousLyapunov_zero L f _ hsol.X_zero hsol.Z_zero xStar,
      ← realMinValue_eq_apply hxStar] at hbound
    exact ⟨hint, hbound⟩
  have ⟨xStar₀, hxStar₀⟩ := hΩ
  refine ⟨(hfor xStar₀ hxStar₀).1, le_add_mul_distL_sq_of_forall hΩ (by norm_num) ?_⟩
  exact fun xStar hxStar ↦ (hfor xStar hxStar).2

/-- Specialization of `Papers.arxiv_2412_09077.integrableOn_and_integral_normL_grad_sq_le` to
the unpreconditioned identity operator `L = id`. -/
theorem integral_norm_grad_sq_le_of_id
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty)
    (hsol : IsSymplecticODESol (ContinuousLinearMap.id ℝ H) isPosDefOp_id f a b c x₀ X Z)
    (hA_nonneg : ∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t) :
    IntegrableOn (fun t ↦ a t * c t * ‖gradient f (X t)‖ ^ 2) (Ioi 0) volume ∧
      (∫ t in Ioi 0, a t * c t * ‖gradient f (X t)‖ ^ 2) ≤
        (a 0 * b 0) * (f x₀ - realMinValue f) +
          (1 / 2 : ℝ) * distL (ContinuousLinearMap.id ℝ H) x₀ (realMinimizerSet f) ^ 2 := by
  simpa only [posDefInv_id, normL_id] using
    integrableOn_and_integral_normL_grad_sq_le hf_conv hf_diff hΩ hsol hA_nonneg hA_le

/-- Counterexample refuting the unweighted gradient-norm integral inequality for general `L ≠ I`:
for `H = ℝ`, `L = 8 I`, `f(x) = 4 x²`, `x₀ = 1`, `a = b = c = 1`, and `X(t) = Z(t) = exp(-t)`, all
standing and local hypotheses hold, yet `∫₀^∞ a_t c_t ‖∇f(X(t))‖² dt = 32 > 8`. -/
theorem counterexample_continuous_integral_unweighted_norm :
    let L : ℝ →L[ℝ] ℝ := (8 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun x ↦ 4 * x ^ 2
    let a : ℝ → ℝ := fun _ ↦ 1
    let b : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun _ ↦ 1
    let x₀ : ℝ := 1
    let X : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let Z : ℝ → ℝ := fun t ↦ Real.exp (-t)
    ∃ hL : IsPosDefOp L,
      ConvexOn ℝ univ f ∧
      ContDiff ℝ 1 f ∧
      (realMinimizerSet f).Nonempty ∧
      IsSymplecticODESol L hL f a b c x₀ X Z ∧
      (∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t) ∧
      (∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t) ∧
      IntegrableOn (fun t ↦ a t * c t * ‖gradient f (X t)‖ ^ 2) (Ioi 0) volume ∧
      (a 0 * b 0) * (f x₀ - realMinValue f) +
          (1 / 2 : ℝ) * distL L x₀ (realMinimizerSet f) ^ 2 <
        ∫ t in Ioi 0, a t * c t * ‖gradient f (X t)‖ ^ 2 := by
  intro L f a b c x₀ X Z
  have hL : IsPosDefOp L := isPosDefOp_id.smul (by norm_num)
  have hf_conv : ConvexOn ℝ univ f := (even_two.convexOn_pow (𝕜 := ℝ)).smul (by norm_num)
  have hf_diff : ContDiff ℝ 1 f := contDiff_const.mul (contDiff_id.pow 2)
  have hmin0 : (0 : ℝ) ∈ realMinimizerSet f := by
    rw [mem_realMinimizerSet_iff]
    intro y
    change 4 * (0 : ℝ) ^ 2 ≤ 4 * y ^ 2
    norm_num
    positivity
  have hmin_eq : realMinimizerSet f = {0} := by
    ext x
    rw [mem_realMinimizerSet_iff, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ mem_realMinimizerSet_iff.1 hmin0⟩
    have hle := hx 0
    change 4 * x ^ 2 ≤ 4 * (0 : ℝ) ^ 2 at hle
    nlinarith [sq_nonneg x]
  have hgrad : ∀ x : ℝ, gradient f x = 8 * x := fun x ↦ by
    have hd : HasDerivAt f (8 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (4 : ℝ) using 1
      ring
    exact hd.hasGradientAt'.gradient
  have hinv_grad : ∀ x : ℝ, posDefInv L hL (gradient f x) = x := fun x ↦ by
    apply hL.equiv.injective
    rw [hL.equiv_apply, apply_posDefInv, hgrad]
    simp [L]
  have hderiv_exp : ∀ t : ℝ, HasDerivAt X (-Real.exp (-t)) t := fun t ↦ by
    simpa [X] using (hasDerivAt_id t).neg.exp
  have hsol : IsSymplecticODESol L hL f a b c x₀ X Z := by
    rw [isSymplecticODESol_iff]
    refine ⟨fun _ _ ↦ ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩,
      ⟨zero_le_one, zero_le_one, zero_le_one⟩,
      by simp [a, b],
      fun t _ ↦ (hderiv_exp t).differentiableAt.differentiableWithinAt,
      fun t _ ↦ (hderiv_exp t).differentiableAt.differentiableWithinAt,
      by simp [X, x₀], by simp [Z, x₀], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hd := (hderiv_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
      rw [hd, hinv_grad]
      simp [b, c, X, Z]
    · have hd := (hderiv_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
      rw [hd, hinv_grad]
      simp [a, X]
  have hA_nonneg : ∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t := fun _ _ ↦ by
    simp [a, b]
  have hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t := fun _ _ ↦ by
    simp [a, b]
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp ((-2 : ℝ) * t)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hval_exp : ∫ t in Ioi 0, Real.exp ((-2 : ℝ) * t) = 1 / 2 := by
    simpa using integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have heq_fn : (fun t : ℝ ↦ a t * c t * ‖gradient f (X t)‖ ^ 2) =
      fun t : ℝ ↦ (64 : ℝ) * Real.exp ((-2 : ℝ) * t) := by
    ext t
    rw [hgrad, Real.norm_eq_abs, sq_abs]
    simp only [a, c, X, one_mul, mul_pow, ← Real.exp_nat_mul]
    norm_num
  have hint : IntegrableOn (fun t ↦ a t * c t * ‖gradient f (X t)‖ ^ 2) (Ioi 0) volume := by
    rw [heq_fn]
    exact hint_exp.const_mul 64
  have hint_val : ∫ t in Ioi 0, a t * c t * ‖gradient f (X t)‖ ^ 2 = 32 := by
    rw [heq_fn, integral_const_mul, hval_exp]
    norm_num
  have hdist : distL L x₀ (realMinimizerSet f) ^ 2 = 8 := by
    rw [hmin_eq, distL_def, Set.image_singleton, csInf_singleton, normL_sq hL.isPositive]
    simp [L, x₀]
  refine ⟨hL, hf_conv, hf_diff, ⟨0, hmin0⟩, hsol, hA_nonneg, hA_le, hint, ?_⟩
  rw [hint_val, realMinValue_eq_apply hmin0, hdist]
  norm_num [a, b, f, x₀]

end ContinuousRateTheorem

end Papers.arxiv_2412_09077
