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

public import Papers.arxiv_2412_09077.ContinuousSchedules

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2412_09077.Auxiliary

/-!
# Combined Lyapunov Function $E_\alpha$, Lemma 1, and Boundary Witnesses

This module formalizes the auxiliary quadratic–potential function $G(t)$ (`continuousAuxG`),
the combined Lyapunov function $E_\alpha(t) = E(t) + \alpha G(t)$ (`continuousLyapunovAlpha`),
repaired Lemma 1 from Section 2 of Yuan–Zhang (`arXiv:2412.09077v1`,
lines 318–367), and explicit witnesses documenting the two boundary conditions required in Lemma 1.

## Main declarations

* `Papers.arxiv_2412_09077.continuousAuxG`, `Papers.arxiv_2412_09077.continuousLyapunovAlpha`,
  `Papers.arxiv_2412_09077.hasDerivAt_continuousAuxG`,
  `Papers.arxiv_2412_09077.hasDerivAt_continuousLyapunovAlpha`,
  `Papers.arxiv_2412_09077.antitoneOn_continuousLyapunovAlpha`,
  `Papers.arxiv_2412_09077.bounded_normL_X_sub_sq`,
  `integrableOn_b_mul_normL_deriv_X_sq`: repaired Lemma 1 under eventual `c'_t ≤ M a_t` on `[t₁,
  ∞)` and `0 < α`,
  `α * (1 + max 0 M) ≤ 1 - d`.
* `Papers.arxiv_2412_09077.counterexample_continuousLyapunovAlpha_neg`: explicit closed-form ODE
  witness showing `E_α(0) < 0` can occur for `α ∈ (0, (1 - d) / (1 + sup c'/a))` when
  `sup c'/a < 0`.
* `Papers.arxiv_2412_09077.counterexample_polyODEC_deriv_div_a_unbounded`: witness showing
  `t ↦ c'_t / a_t = (p - 1) / t` is unbounded above on `(0, ∞)` for `p > 1`.

## Source correspondence

* Section 2 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 318–367):
  `Papers.arxiv_2412_09077.continuousAuxG`,
  `Papers.arxiv_2412_09077.continuousLyapunovAlpha`,
  `Papers.arxiv_2412_09077.hasDerivAt_continuousAuxG`,
  `Papers.arxiv_2412_09077.hasDerivAt_continuousLyapunovAlpha`,
  `Papers.arxiv_2412_09077.antitoneOn_continuousLyapunovAlpha`,
  `Papers.arxiv_2412_09077.bounded_normL_X_sub_sq`,
  `Papers.arxiv_2412_09077.integrableOn_b_mul_normL_deriv_X_sq`,
  `Papers.arxiv_2412_09077.counterexample_continuousLyapunovAlpha_neg`,
  `Papers.arxiv_2412_09077.counterexample_polyODEC_deriv_div_a_unbounded`.

## Formalization Notes

* `\label{lem:continuouso}` (Section 2, lines 318–338): (a) the range
  `(0, (1 - d) / (1 + sup c'/a))` can include `α > 1` when `sup c'/a < 0`, making `E_α(0) < 0`
  (`Papers.arxiv_2412_09077.counterexample_continuousLyapunovAlpha_neg`); (b) global
  `sup_{t > 0} c'_t / a_t < ∞` fails for the polynomial `o(1/t^p)` schedule when `p > 1`
  (`Papers.arxiv_2412_09077.counterexample_polyODEC_deriv_div_a_unbounded`). Restricting to
  `[t₁, ∞)` with `t₁ > 0` and requiring `α * (1 + max 0 M) ≤ 1 - d` repairs both Lemma 1 and
  Theorem 3.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section ContinuousLyapunovAlpha

private lemma inner_gradient_sub_minimizer_nonneg' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_diff : ContDiff ℝ 1 f) {xStar : H} (hxStar : xStar ∈ realMinimizerSet f) (x : H) :
    0 ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hf_diff.differentiable_one z).hasGradientAt)).1 hf_conv
    x (mem_univ _) xStar (mem_univ _)
  have hfx : 0 ≤ f x - f xStar := sub_nonneg.2 (mem_realMinimizerSet_iff.1 hxStar x)
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at htan
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Auxiliary quadratic–potential function `G(t)` from Lemma 1:
`G(t) = c_t (f(X_t) - f(x*)) + (1/2) ‖X_t - x*‖_L² - ⟪X_t - x*, Z_t - x*⟫_L`. -/
def continuousAuxG (L : H →L[ℝ] H) (f : H → ℝ) (c : ℝ → ℝ) (X Z : ℝ → H)
    (xStar : H) (t : ℝ) : ℝ :=
  c t * (f (X t) - f xStar) + (1 / 2 : ℝ) * normL L (X t - xStar) ^ 2 -
    innerL L (X t - xStar) (Z t - xStar)

/-- Definitional formula for `Papers.arxiv_2412_09077.continuousAuxG`. -/
theorem continuousAuxG_def (L : H →L[ℝ] H) (f : H → ℝ) (c : ℝ → ℝ) (X Z : ℝ → H)
    (xStar : H) (t : ℝ) :
    continuousAuxG L f c X Z xStar t =
      c t * (f (X t) - f xStar) + (1 / 2 : ℝ) * normL L (X t - xStar) ^ 2 -
        innerL L (X t - xStar) (Z t - xStar) := (rfl)

/-- Combined Lyapunov function `E_α(t) = E(t) + α G(t)` from Lemma 1.
-/
def continuousLyapunovAlpha (L : H →L[ℝ] H) (f : H → ℝ) (a b c : ℝ → ℝ) (X Z : ℝ → H)
    (xStar : H) (α t : ℝ) : ℝ :=
  continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar t + α * continuousAuxG L f c X Z xStar t

/-- Definitional formula for `Papers.arxiv_2412_09077.continuousLyapunovAlpha`. -/
theorem continuousLyapunovAlpha_def (L : H →L[ℝ] H) (f : H → ℝ) (a b c : ℝ → ℝ) (X Z : ℝ → H)
    (xStar : H) (α t : ℝ) :
    continuousLyapunovAlpha L f a b c X Z xStar α t =
      continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar t +
        α * continuousAuxG L f c X Z xStar t := (rfl)

/-- Sum-of-squares representation of `E_α(t)` (`Manuscript.tex` line 356):
`E_α(t) = (A_t + α c_t) (f(X_t) - f(x*)) + ((α - α²)/2) ‖X_t - x*‖_L² +`
`(1/2) ‖Z_t - x* - α (X_t - x*)‖_L²`. -/
theorem continuousLyapunovAlpha_eq (L : H →L[ℝ] H) (hL : L.IsPositive) (f : H → ℝ)
    (a b c : ℝ → ℝ) (X Z : ℝ → H) (xStar : H) (α t : ℝ) :
    continuousLyapunovAlpha L f a b c X Z xStar α t =
      (a t * b t + α * c t) * (f (X t) - f xStar) +
        ((α - α ^ 2) / 2) * normL L (X t - xStar) ^ 2 +
        (1 / 2 : ℝ) * normL L (Z t - xStar - α • (X t - xStar)) ^ 2 := by
  have hmix := lyapunov_mixed_quad_eq hL α (X t - xStar) (Z t - xStar)
  simp only [continuousLyapunovAlpha_def, continuousLyapunov_def, continuousAuxG_def]
  linarith

/-- Nonnegativity of `E_α(t)` when `0 ≤ α ≤ 1`, `0 ≤ a_t * b_t + α * c_t`, `L.IsPositive`, and
`x* ∈ realMinimizerSet f`. -/
theorem continuousLyapunovAlpha_nonneg (L : H →L[ℝ] H) (hL : L.IsPositive) {f : H → ℝ}
    {a b c : ℝ → ℝ} (X Z : ℝ → H) {xStar : H} (hxStar : xStar ∈ realMinimizerSet f)
    {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hcoeff : 0 ≤ a t * b t + α * c t) :
    0 ≤ continuousLyapunovAlpha L f a b c X Z xStar α t := by
  rw [continuousLyapunovAlpha_eq L hL f a b c X Z xStar α t]
  have hfx : 0 ≤ f (X t) - f xStar := sub_nonneg.2 (mem_realMinimizerSet_iff.1 hxStar (X t))
  have hαα : 0 ≤ (α - α ^ 2) / 2 := by nlinarith
  exact add_nonneg (add_nonneg (mul_nonneg hcoeff hfx) (mul_nonneg hαα (sq_nonneg _)))
    (mul_nonneg (by norm_num) (sq_nonneg _))

section CompleteLemma1

variable [CompleteSpace H]

/-- Exact derivative of `G(t)` along a symplectic ODE solution at any `t > 0` where `c` is
differentiable (`Manuscript.tex` lines 342–346). -/
theorem hasDerivAt_continuousAuxG {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) (hf_diff : Differentiable ℝ f)
    (xStar : H) {t : ℝ} (ht : 0 < t) (hc_diff : DifferentiableAt ℝ c t) :
    HasDerivAt (continuousAuxG L f c X Z xStar)
      (-(b t) * normL L (deriv X t) ^ 2 + a t * ⟪gradient f (X t), X t - xStar⟫_ℝ +
        deriv c t * (f (X t) - f xStar)) t := by
  have hX := hsol.hasDerivAt_X ht
  have hZ := hsol.hasDerivAt_Z ht
  have hc := hc_diff.hasDerivAt
  have hfX_fd : HasFDerivAt f (innerSL ℝ (gradient f (X t))) (X t) :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff (X t)).hasGradientAt
  have hfX : HasDerivAt (fun s ↦ f (X s) - f xStar) ⟪gradient f (X t), deriv X t⟫_ℝ t := by
    simpa [innerSL_apply_apply] using (hfX_fd.comp_hasDerivAt t hX).sub_const (f xStar)
  have h1 := hc.mul hfX
  have h2 := hasDerivAt_half_normL_sub_sq hL.isPositive xStar hX
  have h3 := hasDerivAt_innerL L (hX.sub_const xStar) (hZ.sub_const xStar)
  have hsum := (h1.add h2).sub h3
  have hZ_diff : X t - Z t = -(b t • deriv X t) - c t • posDefInv L hL (gradient f (X t)) := by
    have hz := hsol.Z_eq_of_pos ht
    abel_nf at hz ⊢
    rw [hz]
    abel
  have hmid : innerL L (deriv X t) (X t - xStar) - innerL L (deriv X t) (Z t - xStar) =
      -(b t) * normL L (deriv X t) ^ 2 - c t * ⟪gradient f (X t), deriv X t⟫_ℝ := by
    rw [← innerL_sub_right, show (X t - xStar) - (Z t - xStar) = X t - Z t by abel, hZ_diff,
      innerL_sub_right, innerL_neg_right, innerL_smul_right, innerL_smul_right,
      normL_sq_eq_innerL hL.isPositive, innerL_posDefInv_right, real_inner_comm]
    ring
  have hlast : -innerL L (X t - xStar) (deriv Z t) =
      a t * ⟪gradient f (X t), X t - xStar⟫_ℝ := by
    rw [hsol.deriv_Z_eq_of_pos ht, innerL_smul_right, innerL_posDefInv_right, real_inner_comm]
    ring
  convert hsum using 1
  · ext s
    simp only [continuousAuxG_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  · linarith [hmid, hlast]

/-- Exact derivative of `E_α(t)` along a symplectic ODE solution at `t > 0` where `c` is
differentiable (`Manuscript.tex` lines 349–350). -/
theorem hasDerivAt_continuousLyapunovAlpha {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) (hf_diff : Differentiable ℝ f)
    (xStar : H) (α : ℝ) {t : ℝ} (ht : 0 < t) (hc_diff : DifferentiableAt ℝ c t) :
    HasDerivAt (continuousLyapunovAlpha L f a b c X Z xStar α)
      ((deriv (fun s ↦ a s * b s) t + α * deriv c t) * (f (X t) - f xStar) -
        (1 - α) * a t * ⟪gradient f (X t), X t - xStar⟫_ℝ -
        α * b t * normL L (deriv X t) ^ 2 -
        a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2) t := by
  have hE := hasDerivAt_continuousLyapunov hsol hf_diff xStar ht
  have hG := hasDerivAt_continuousAuxG hsol hf_diff xStar ht hc_diff
  convert hE.add (hG.const_mul α) using 1
  · ext s
    simp only [continuousLyapunovAlpha_def, Pi.add_apply]
  · ring

omit [CompleteSpace H] in
private lemma continuousOn_continuousAuxG_of_continuousOn {L : H →L[ℝ] H} (hL : L.IsPositive)
    {f : H → ℝ} {c : ℝ → ℝ} {X Z : ℝ → H} (xStar : H) (hf : Continuous f)
    {s : Set ℝ} (hc : ContinuousOn c s) (hX : ContinuousOn X s) (hZ : ContinuousOn Z s) :
    ContinuousOn (continuousAuxG L f c X Z xStar) s := by
  have hnorm_eq : ∀ t : ℝ,
      continuousAuxG L f c X Z xStar t =
        c t * (f (X t) - f xStar) + (1 / 2 : ℝ) * ⟪L (X t - xStar), X t - xStar⟫_ℝ -
          ⟪L (X t - xStar), Z t - xStar⟫_ℝ := fun t ↦ by
    rw [continuousAuxG_def, normL_sq hL, innerL_def]
  refine ContinuousOn.congr ?_ (fun t _ ↦ hnorm_eq t)
  have hXsub : ContinuousOn (fun t ↦ X t - xStar) s := hX.sub continuousOn_const
  have hZsub : ContinuousOn (fun t ↦ Z t - xStar) s := hZ.sub continuousOn_const
  have h1 : ContinuousOn (fun t ↦ c t * (f (X t) - f xStar)) s :=
    hc.mul ((hf.comp_continuousOn hX).sub continuousOn_const)
  have h2 : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ⟪L (X t - xStar), X t - xStar⟫_ℝ) s :=
    continuousOn_const.mul ((L.continuous.comp_continuousOn hXsub).inner hXsub)
  have h3 : ContinuousOn (fun t ↦ ⟪L (X t - xStar), Z t - xStar⟫_ℝ) s :=
    (L.continuous.comp_continuousOn hXsub).inner hZsub
  exact (h1.add h2).sub h3

/-- **Repaired Lemma 1, Part 1:** Under `A'_t ≤ d a_t` (`d ∈ (0, 1)`),
eventual bound `c'_t ≤ M a_t` on `[t₁, ∞)` (`t₁ > 0`), and `0 < α` with
`α * (1 + max 0 M) ≤ 1 - d`, `E_α` is nonincreasing on `[t₁, ∞)`, nonnegative on `[0, ∞)`,
converges to a finite nonnegative limit, and `t ↦ b_t ‖X'(t)‖_L²` is integrable on `(t₁, ∞)`.
(Note that `0 ≤ A'_t` from Assumption `\ref{ass:continuous1}` is not required here.) -/
theorem antitoneOn_continuousLyapunovAlpha {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    {d : ℝ} (hd : d ∈ Ioo 0 1)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ d * a t)
    {t₁ M : ℝ} (ht₁ : 0 < t₁)
    (hc_diff : ∀ t ≥ t₁, DifferentiableAt ℝ c t)
    (hc_le : ∀ t ≥ t₁, deriv c t ≤ M * a t)
    {xStar : H} (hxStar : xStar ∈ realMinimizerSet f)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α * (1 + max 0 M) ≤ 1 - d) :
    AntitoneOn (continuousLyapunovAlpha L f a b c X Z xStar α) (Ici t₁) ∧
      (∀ t ≥ 0, 0 ≤ continuousLyapunovAlpha L f a b c X Z xStar α t) ∧
      (∃ Eα_inf : ℝ, 0 ≤ Eα_inf ∧
        Tendsto (continuousLyapunovAlpha L f a b c X Z xStar α) atTop (𝓝 Eα_inf)) ∧
      IntegrableOn (fun t ↦ b t * normL L (deriv X t) ^ 2) (Ioi t₁) volume := by
  have h1M_pos : 0 < 1 + max 0 M := by linarith [le_max_left 0 M]
  have hα_lt1 : α < 1 := by
    have h1 : α ≤ α * (1 + max 0 M) :=
      le_mul_of_one_le_right hα_pos.le (by linarith [le_max_left 0 M])
    linarith [hd.1]
  have hEα_nn : ∀ t ≥ 0, 0 ≤ continuousLyapunovAlpha L f a b c X Z xStar α t := fun t ht ↦
    continuousLyapunovAlpha_nonneg L hL.isPositive X Z hxStar hα_pos.le hα_lt1.le
      (add_nonneg (mul_nonneg (hsol.a_nonneg ht) (hsol.b_nonneg ht))
        (mul_nonneg hα_pos.le (hsol.c_nonneg ht)))
  have hc_cont : ContinuousOn c (Ici t₁) := fun t ht ↦
    (hc_diff t ht).continuousAt.continuousWithinAt
  have hEα_cont : ContinuousOn (continuousLyapunovAlpha L f a b c X Z xStar α) (Ici t₁) := by
    have hE_cont := (continuousOn_continuousLyapunov hL.isPositive xStar hf_diff.continuous
      hsol.continuousOn_mul_ab hsol.continuousOn_X hsol.continuousOn_Z).mono
      (Ici_subset_Ici.2 ht₁.le)
    have hG_cont := continuousOn_continuousAuxG_of_continuousOn hL.isPositive xStar
      hf_diff.continuous hc_cont (hsol.continuousOn_X.mono (Ici_subset_Ici.2 ht₁.le))
      (hsol.continuousOn_Z.mono (Ici_subset_Ici.2 ht₁.le))
    exact hE_cont.add (continuousOn_const.mul hG_cont)
  have hEα_diff : ∀ t > t₁, DifferentiableAt ℝ (continuousLyapunovAlpha L f a b c X Z xStar α) t :=
    fun t ht ↦ (hasDerivAt_continuousLyapunovAlpha hsol hf_diff.differentiable_one xStar α
      (lt_trans ht₁ ht) (hc_diff t ht.le)).differentiableAt
  have hg_meas : AEStronglyMeasurable (fun t ↦ α * b t * normL L (deriv X t) ^ 2)
      (volume.restrict (Ioi t₁)) := by
    have hgrad_cont : ContinuousOn (fun t ↦ gradient f (X t)) (Ioi t₁) :=
      ((InnerProductSpace.toDual ℝ H).symm.continuous.comp
        (hf_diff.continuous_fderiv one_ne_zero)).comp_continuousOn
        (hsol.continuousOn_X.mono (fun _ ht ↦ (lt_trans ht₁ ht).le))
    have hcoef_cont : ContinuousOn
        (fun t ↦ Z t - X t - c t • posDefInv L hL (gradient f (X t))) (Ioi t₁) :=
      ((hsol.continuousOn_Z.mono (fun _ ht ↦ (lt_trans ht₁ ht).le)).sub
        (hsol.continuousOn_X.mono (fun _ ht ↦ (lt_trans ht₁ ht).le))).sub
        ((hc_cont.mono Ioi_subset_Ici_self).smul
          ((posDefInv L hL).continuous.comp_continuousOn hgrad_cont))
    have hcoef_meas : AEStronglyMeasurable
        (fun t ↦ α • L (Z t - X t - c t • posDefInv L hL (gradient f (X t))))
        (volume.restrict (Ioi t₁)) :=
      (continuousOn_const.smul (L.continuous.comp_continuousOn hcoef_cont)).aestronglyMeasurable
        measurableSet_Ioi
    have hdX_meas : AEStronglyMeasurable (deriv X) (volume.restrict (Ioi t₁)) :=
      aestronglyMeasurable_deriv X _
    have hinner_meas : AEStronglyMeasurable
        (fun t ↦ ⟪α • L (Z t - X t - c t • posDefInv L hL (gradient f (X t))), deriv X t⟫_ℝ)
        (volume.restrict (Ioi t₁)) :=
      continuous_inner.comp_aestronglyMeasurable (hcoef_meas.prodMk hdX_meas)
    refine hinner_meas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans ht₁ ht
    have hbx : Z t - X t - c t • posDefInv L hL (gradient f (X t)) = b t • deriv X t := by
      have hz := hsol.Z_eq_of_pos ht_pos
      abel_nf at hz ⊢
      rw [hz]
      abel
    rw [hbx, map_smul, smul_smul, real_inner_smul_left, ← innerL_def,
      ← normL_sq_eq_innerL hL.isPositive, mul_assoc]
  have hg_nn : ∀ t > t₁, 0 ≤ α * b t * normL L (deriv X t) ^ 2 := fun t ht ↦
    mul_nonneg (mul_nonneg hα_pos.le (hsol.b_pos (lt_trans ht₁ ht)).le) (sq_nonneg _)
  have hderiv_le : ∀ t > t₁,
      deriv (continuousLyapunovAlpha L f a b c X Z xStar α) t ≤
        -(α * b t * normL L (deriv X t) ^ 2) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans ht₁ ht
    have hd_at := (hasDerivAt_continuousLyapunovAlpha hsol hf_diff.differentiable_one xStar α
      ht_pos (hc_diff t ht.le)).deriv
    have hgap_nn : 0 ≤ f (X t) - f xStar := sub_nonneg.2 (mem_realMinimizerSet_iff.1 hxStar (X t))
    have hinner_nn := inner_gradient_sub_minimizer_nonneg' hf_conv hf_diff hxStar (X t)
    have htan : f (X t) - f xStar ≤ ⟪gradient f (X t), X t - xStar⟫_ℝ := by
      have h1 := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
        (fun z _ ↦ (hf_diff.differentiable_one z).hasGradientAt)).1 hf_conv
        (X t) (mem_univ _) xStar (mem_univ _)
      rw [show xStar - X t = -(X t - xStar) by abel, inner_neg_right] at h1
      linarith
    have hat_nn := (hsol.a_pos ht_pos).le
    have hterm1 : deriv (fun s ↦ a s * b s) t * (f (X t) - f xStar) ≤
        d * a t * ⟪gradient f (X t), X t - xStar⟫_ℝ :=
      (mul_le_mul_of_nonneg_right (hA_le t ht_pos) hgap_nn).trans
        (mul_le_mul_of_nonneg_left htan (mul_nonneg hd.1.le hat_nn))
    have hterm2 : α * deriv c t * (f (X t) - f xStar) ≤
        α * max 0 M * a t * ⟪gradient f (X t), X t - xStar⟫_ℝ := by
      have h1 : α * deriv c t ≤ α * max 0 M * a t := by
        have := mul_le_mul_of_nonneg_left ((hc_le t ht.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right 0 M) hat_nn)) hα_pos.le
        linarith
      have h2 : α * max 0 M * a t * (f (X t) - f xStar) ≤
          α * max 0 M * a t * ⟪gradient f (X t), X t - xStar⟫_ℝ :=
        mul_le_mul_of_nonneg_left htan (mul_nonneg (mul_nonneg hα_pos.le (le_max_left 0 M)) hat_nn)
      exact (mul_le_mul_of_nonneg_right h1 hgap_nn).trans h2
    have hgrad_term : (d + α * max 0 M - (1 - α)) * a t * ⟪gradient f (X t), X t - xStar⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hat_nn) hinner_nn
    have hnorm_term : 0 ≤ a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2 :=
      mul_nonneg (mul_nonneg hat_nn (hsol.c_pos ht_pos).le) (sq_nonneg _)
    rw [hd_at]
    linarith
  obtain ⟨hanti, hlim, hint, _⟩ := antitoneOn_and_integrableOn_of_deriv_le_neg (t₀ := t₁)
    hEα_cont hEα_diff (fun t ht ↦ hEα_nn t (lt_of_lt_of_le ht₁ ht).le) hg_meas hg_nn hderiv_le
  have hint_b : IntegrableOn (fun t ↦ b t * normL L (deriv X t) ^ 2) (Ioi t₁) volume := by
    have hmul : IntegrableOn (fun t ↦ α⁻¹ * (α * b t * normL L (deriv X t) ^ 2))
        (Ioi t₁) volume := hint.const_mul α⁻¹
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    field_simp [hα_pos.ne']
  exact ⟨hanti, hEα_nn, hlim, hint_b⟩

private lemma choose_alpha_bounds {d : ℝ} (hd : d ∈ Ioo 0 1) (M : ℝ) :
    let α : ℝ := (1 - d) / (2 * (1 + max 0 M))
    0 < α ∧ α * (1 + max 0 M) ≤ 1 - d ∧ α < 1 := by
  intro α
  have h1d : 0 < 1 - d := sub_pos.2 hd.2
  have h1M : 0 < 1 + max 0 M := by linarith [le_max_left 0 M]
  have hα_pos : 0 < α := div_pos h1d (by positivity)
  have hα_le : α * (1 + max 0 M) ≤ 1 - d := by
    rw [show α * (1 + max 0 M) = (1 - d) / 2 by dsimp only [α]; field_simp [h1M.ne']]
    linarith
  have hα_lt1 : α < 1 := by
    have : α ≤ α * (1 + max 0 M) := le_mul_of_one_le_right hα_pos.le (by linarith [le_max_left 0 M])
    linarith [hd.1]
  exact ⟨hα_pos, hα_le, hα_lt1⟩

/-- **Repaired Lemma 1, Part 2:** `normL L (X t - xStar)^2` is uniformly
bounded on `[0, ∞)`. -/
theorem bounded_normL_X_sub_sq {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    {d : ℝ} (hd : d ∈ Ioo 0 1)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ d * a t)
    {t₁ M : ℝ} (ht₁ : 0 < t₁)
    (hc_diff : ∀ t ≥ t₁, DifferentiableAt ℝ c t)
    (hc_le : ∀ t ≥ t₁, deriv c t ≤ M * a t)
    {xStar : H} (hxStar : xStar ∈ realMinimizerSet f) :
    ∃ C : ℝ, ∀ t ≥ 0, normL L (X t - xStar) ^ 2 ≤ C := by
  set α : ℝ := (1 - d) / (2 * (1 + max 0 M))
  obtain ⟨hα_pos, hα_le, hα_lt1⟩ := choose_alpha_bounds hd M
  have hαα_pos : 0 < (α - α ^ 2) / 2 := by nlinarith
  obtain ⟨hanti, _, _, _⟩ := antitoneOn_continuousLyapunovAlpha hf_conv hf_diff hsol hd
    hA_le ht₁ hc_diff hc_le hxStar hα_pos hα_le
  have hcont_norm : ContinuousOn (fun t ↦ normL L (X t - xStar) ^ 2) (Icc 0 t₁) := by
    refine ContinuousOn.congr ?_ (fun t _ ↦ normL_sq hL.isPositive (X t - xStar))
    have hXsub := (hsol.continuousOn_X.mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) t₁ ⊆ Ici 0)).sub (continuousOn_const (c := xStar))
    exact (L.continuous.comp_continuousOn hXsub).inner hXsub
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 ht₁.le⟩ hcont_norm
  set C₁ : ℝ := normL L (X t_max - xStar) ^ 2
  set C₂ : ℝ := continuousLyapunovAlpha L f a b c X Z xStar α t₁ / ((α - α ^ 2) / 2)
  refine ⟨max C₁ C₂, fun t ht ↦ ?_⟩
  rcases le_or_gt t t₁ with hle | hgt
  · exact (ht_max ⟨ht, hle⟩).trans (le_max_left C₁ C₂)
  · have hE_le : continuousLyapunovAlpha L f a b c X Z xStar α t ≤
        continuousLyapunovAlpha L f a b c X Z xStar α t₁ :=
      hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hgt.le) hgt.le
    have hquad_le : ((α - α ^ 2) / 2) * normL L (X t - xStar) ^ 2 ≤
        continuousLyapunovAlpha L f a b c X Z xStar α t := by
      rw [continuousLyapunovAlpha_eq L hL.isPositive f a b c X Z xStar α t]
      have h1 : 0 ≤ (a t * b t + α * c t) * (f (X t) - f xStar) :=
        mul_nonneg (add_nonneg (mul_nonneg (hsol.a_nonneg ht) (hsol.b_nonneg ht))
          (mul_nonneg hα_pos.le (hsol.c_nonneg ht)))
          (sub_nonneg.2 (mem_realMinimizerSet_iff.1 hxStar (X t)))
      have h2 : 0 ≤ (1 / 2 : ℝ) * normL L (Z t - xStar - α • (X t - xStar)) ^ 2 := by positivity
      linarith
    have hdiv : normL L (X t - xStar) ^ 2 ≤ C₂ := (le_div_iff₀' hαα_pos).2 (hquad_le.trans hE_le)
    exact hdiv.trans (le_max_right C₁ C₂)

/-- **Repaired Lemma 1, Part 3:** `t ↦ b_t ‖X'(t)‖_L²` is integrable
on `(t₁, ∞)`. -/
theorem integrableOn_b_mul_normL_deriv_X_sq {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    {d : ℝ} (hd : d ∈ Ioo 0 1)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ d * a t)
    {t₁ M : ℝ} (ht₁ : 0 < t₁)
    (hc_diff : ∀ t ≥ t₁, DifferentiableAt ℝ c t)
    (hc_le : ∀ t ≥ t₁, deriv c t ≤ M * a t) :
    IntegrableOn (fun t ↦ b t * normL L (deriv X t) ^ 2) (Ioi t₁) volume := by
  obtain ⟨xStar, hxStar⟩ := hΩ
  obtain ⟨hα_pos, hα_le, _⟩ := choose_alpha_bounds hd M
  exact (antitoneOn_continuousLyapunovAlpha hf_conv hf_diff hsol hd hA_le
    ht₁ hc_diff hc_le hxStar hα_pos hα_le).2.2.2

/-- **Erratum 2a witness:** when `sup_{t > 0} c'_t / a_t < 0`, the literal interval
`(0, (1 - d) / (1 + sup c'/a))` of Lemma 1 includes `α > 1`, where `E_α(0)` can be strictly
negative (`E_{3/2}(0) = -7/162 < 0`). All standing and local assumptions of Lemma 1 hold on this
explicit elementary 1D symplectic ODE trajectory. -/
theorem counterexample_continuousLyapunovAlpha_neg :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let a : ℝ → ℝ := fun t ↦ (2 / 9 : ℝ) * Real.exp (-t)
    let b : ℝ → ℝ := fun t ↦ (10 / 9 : ℝ) * Real.exp t
    let c : ℝ → ℝ := fun t ↦ (1 / 9 : ℝ) * Real.exp (-t)
    let x₀ : ℝ := 1
    let X : ℝ → ℝ := fun t ↦ (9 / 10 : ℝ) + (1 / 10 : ℝ) * Real.exp (-t)
    let Z : ℝ → ℝ := fun t ↦ (71 / 90 : ℝ) + (1 / 5 : ℝ) * Real.exp (-t) +
      (1 / 90 : ℝ) * Real.exp (-2 * t)
    let d : ℝ := 1 / 20
    let M : ℝ := -1 / 2
    let α : ℝ := 3 / 2
    ∃ hL : IsPosDefOp L,
      ConvexOn ℝ univ f ∧
      ContDiff ℝ 1 f ∧
      (0 : ℝ) ∈ realMinimizerSet f ∧
      IsSymplecticODESol L hL f a b c x₀ X Z ∧
      d ∈ Ioo 0 1 ∧
      (∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t) ∧
      (∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ d * a t) ∧
      (∀ t : ℝ, DifferentiableAt ℝ c t) ∧
      (∀ t > 0, deriv c t / a t = M) ∧
      α ∈ Ioo 0 ((1 - d) / (1 + M)) ∧
      continuousLyapunovAlpha L f a b c X Z 0 α 0 < 0 := by
  intro L f a b c x₀ X Z d M α
  have hL : IsPosDefOp L := isPosDefOp_id
  have hf_conv : ConvexOn ℝ univ f := (even_two.convexOn_pow (𝕜 := ℝ)).smul (by norm_num)
  have hf_diff : ContDiff ℝ 1 f := contDiff_const.mul (contDiff_id.pow 2)
  have hmin0 : (0 : ℝ) ∈ realMinimizerSet f := by
    rw [mem_realMinimizerSet_iff]
    intro y
    change (1 / 2 : ℝ) * (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * y ^ 2
    norm_num
    positivity
  have hgrad : ∀ x : ℝ, gradient f x = x := fun x ↦ by
    have hd : HasDerivAt f x x := by
      convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1
      ring
    exact hd.hasGradientAt'.gradient
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (-(1 / 10 : ℝ) * Real.exp (-t)) t := fun t ↦ by
    have h := (hasDerivAt_const t (9 / 10 : ℝ)).add
      (((hasDerivAt_id t).neg.exp).const_mul (1 / 10 : ℝ))
    convert h using 1
    · ext y; dsimp [X]
    · dsimp; ring
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z
      (-(1 / 5 : ℝ) * Real.exp (-t) - (1 / 45 : ℝ) * Real.exp (-2 * t)) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).neg.exp).const_mul (1 / 5 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    have h3 := ((hasDerivAt_const t (71 / 90 : ℝ)).add h1).add (h2.const_mul (1 / 90 : ℝ))
    convert h3 using 1
    · ext y; dsimp [Z]
    · dsimp; ring
  have hc_deriv : ∀ t : ℝ, HasDerivAt c (-(1 / 9 : ℝ) * Real.exp (-t)) t := fun t ↦ by
    have h := ((hasDerivAt_id t).neg.exp).const_mul (1 / 9 : ℝ)
    convert h using 1
    · ext y; dsimp [c]
    · dsimp; ring
  have hsol : IsSymplecticODESol L hL f a b c x₀ X Z := by
    rw [isSymplecticODESol_iff]
    refine ⟨fun t _ ↦ ⟨by dsimp [a]; positivity, by dsimp [b]; positivity,
        by dsimp [c]; positivity⟩,
      ⟨by dsimp [a]; positivity, by dsimp [b]; positivity, by dsimp [c]; positivity⟩,
      ?_, fun t _ ↦ (hX_deriv t).differentiableAt.differentiableWithinAt,
      fun t _ ↦ (hZ_deriv t).differentiableAt.differentiableWithinAt,
      by simp [X, x₀]; norm_num, by simp [Z, x₀]; norm_num, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have heq : (fun s ↦ a s * b s) = fun _ ↦ (20 / 81 : ℝ) := funext fun s ↦ by
        dsimp [a, b]
        rw [mul_mul_mul_comm, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero s)]
        ring
      rw [heq]
      exact differentiableOn_const _
    · rw [(hX_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht), posDefInv_id, hgrad]
      dsimp only [b, c, X, Z, smul_eq_mul]
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero t)]
      have hexp2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
        rw [← Real.exp_add]
        ring_nf
      calc (71 / 90 : ℝ) + (1 / 5 : ℝ) * Real.exp (-t) + (1 / 90 : ℝ) * Real.exp (-2 * t)
          = -(1 / 9 : ℝ) * (Real.exp t * Real.exp (-t)) +
              (1 / 10 : ℝ) * Real.exp (-t) + (1 / 90 : ℝ) * (Real.exp (-t) * Real.exp (-t)) +
              ((9 / 10 : ℝ) + (1 / 10 : ℝ) * Real.exp (-t)) := by
            rw [hexp, hexp2]; ring
        _ = (10 / 9 : ℝ) * Real.exp t * (-(1 / 10 : ℝ) * Real.exp (-t)) +
              (1 / 9 : ℝ) * Real.exp (-t) * ((9 / 10 : ℝ) + (1 / 10 : ℝ) * Real.exp (-t)) +
              ((9 / 10 : ℝ) + (1 / 10 : ℝ) * Real.exp (-t)) := by ring
    · rw [(hZ_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht), posDefInv_id, hgrad]
      dsimp only [a, X, smul_eq_mul, L]
      rw [ContinuousLinearMap.id_apply]
      have hexp2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
        rw [← Real.exp_add]; ring_nf
      linarith [hexp2]
  have hA_eq : (fun s ↦ a s * b s) = fun _ ↦ (20 / 81 : ℝ) := funext fun s ↦ by
    dsimp [a, b]
    rw [mul_mul_mul_comm, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero s)]
    ring
  refine ⟨hL, hf_conv, hf_diff, hmin0, hsol, ⟨by norm_num [d], by norm_num [d]⟩,
    fun t _ ↦ by rw [hA_eq, deriv_const],
    fun t _ ↦ by rw [hA_eq, deriv_const]; dsimp [d, a]; positivity,
    fun t ↦ (hc_deriv t).differentiableAt, fun t _ ↦ ?_,
    ⟨by norm_num [α], by norm_num [α, d, M]⟩, ?_⟩
  · rw [(hc_deriv t).deriv]
    dsimp [a, M]
    have hne : Real.exp (-t) ≠ 0 := Real.exp_ne_zero _
    field_simp [hne]
  · dsimp only [L]
    simp only [continuousLyapunovAlpha_def, continuousLyapunov_def, continuousAuxG_def,
      normL_id, innerL_def, ContinuousLinearMap.id_apply]
    norm_num [a, b, c, f, X, Z, α]

/-- **Erratum 2b witness:** for the polynomial schedule `polyODEA p`, `polyODEC p` with `p > 1`,
`t ↦ deriv (polyODEC p) t / polyODEA p t = (p - 1) / t` is not bounded above on `(0, ∞)` (it blows
up as `t → 0⁺`), so global `BddAbove` on `Ioi 0` fails while eventual `BddAbove` on `Ici t₁`
(`t₁ > 0`) holds. -/
theorem counterexample_polyODEC_deriv_div_a_unbounded {p : ℝ} (hp : 1 < p) :
    ¬ BddAbove ((fun t ↦ deriv (polyODEC p) t / polyODEA p t) '' Ioi 0) ∧
      ∀ {t₁ : ℝ}, 0 < t₁ →
        ∀ t ≥ t₁, deriv (polyODEC p) t ≤ ((p - 1) / t₁) * polyODEA p t := by
  have hderiv : ∀ t > 0, deriv (polyODEC p) t = p * (p - 1) * t ^ (p - 2) := fun t ht ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ p * s ^ (p - 1)) (p * ((p - 1) * t ^ (p - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul p
    have heq : polyODEC p = fun s : ℝ ↦ p * s ^ (p - 1) :=
      funext (polyODEC_def p)
    rw [heq, hd.deriv]
    ring_nf
  have hquot : ∀ t > 0, deriv (polyODEC p) t / polyODEA p t = (p - 1) / t := fun t ht ↦ by
    rw [hderiv t ht, polyODEA_def]
    have hp0 : p ≠ 0 := by linarith
    have hrpow : t ^ (p - 2) = t ^ (p - 1) / t := by
      rw [show p - 2 = p - 1 - 1 by ring, Real.rpow_sub_one ht.ne' (p - 1)]
    rw [hrpow]
    have ht_pow_ne : t ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp [hp0, ht_pow_ne, ht.ne']
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun {t₁} ht₁ t ht ↦ ?_⟩
  · have hp1 : 0 < p - 1 := sub_pos.2 hp
    set M : ℝ := max B 0 + 1
    have hM_pos : 0 < M := by positivity
    set t : ℝ := (p - 1) / M
    have ht_pos : 0 < t := div_pos hp1 hM_pos
    have hmem : (p - 1) / t ∈ (fun s ↦ deriv (polyODEC p) s / polyODEA p s) '' Ioi 0 :=
      ⟨t, ht_pos, hquot t ht_pos⟩
    have hle := hB hmem
    have hval : (p - 1) / t = M := by
      dsimp only [t]
      field_simp [hp1.ne', hM_pos.ne']
    rw [hval] at hle
    linarith [le_max_left B 0]
  · have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht
    have ha_pos : 0 < polyODEA p t := polyODEA_pos hp.le ht_pos
    rw [← div_le_iff₀ ha_pos, hquot t ht_pos]
    exact div_le_div_of_nonneg_left (sub_pos.2 hp).le ht₁ ht

end CompleteLemma1

end ContinuousLyapunovAlpha

end Papers.arxiv_2412_09077
