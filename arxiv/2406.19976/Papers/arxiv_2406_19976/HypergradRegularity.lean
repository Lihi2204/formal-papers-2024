/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Dylan Zhang, Hanning Zhang,
   Xingyuan Pan, Minrui Xu, Jipeng Zhang, Renjie Pi, Xiaoyu Wang, Tong Zhang, "ScaleBiO:
   Scalable Bilevel Optimization for LLM Data Reweighting", arXiv:2406.19976 (v1),
   https://arxiv.org/abs/2406.19976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19976.ImplicitArgmin

import PaperLib.Optimization.Convex.WeightedInverse
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Envelope Gradient, Hypergradient Approximation, and `Γ^α` Smoothness

Envelope gradient formula for the reduced minimax penalty objective `Γ^α`, first-order
hypergradient approximation error `‖∇ℒ(λ) - ∇Γ^α(λ)‖ ≤ O(1 / α)` without Hessian-Lipschitzness
of `L₁`, `α`-independent Hessian operator bound `‖∇²Γ^α(λ)‖ ≤ O(κ³)`, and global `ℓ_Γ`-smoothness
of `Γ^α` (Lemma 1 and Lemma 3 of Pan et al., `arXiv:2406.19976v1`).

## Main declarations

* Envelope gradient of `Γ^α`:
  `Papers.arxiv_2406_19976.hasFDerivAt_minimaxReducedObj`,
  `Papers.arxiv_2406_19976.hasGradientAt_minimaxReducedObj`,
  `Papers.arxiv_2406_19976.gradient_minimaxReducedObj_eq`,
  `Papers.arxiv_2406_19976.gradient_minimaxReducedObj_eq_gradFst_minimaxPenalty`.
* Partial Hessian Taylor bounds and hypergradient approximation (Lemma 1, eq. `(7)`):
  `Papers.arxiv_2406_19976.norm_gradFst_L₂_sub_sub_hessFstSnd_le`,
  `Papers.arxiv_2406_19976.norm_gradSnd_L₂_sub_sub_hessSndSnd_le`,
  `Papers.arxiv_2406_19976.hypergradGapConst`,
  `Papers.arxiv_2406_19976.hypergradGapConst_nonneg`,
  `Papers.arxiv_2406_19976.hypergradGapConst_le_condNum`,
  `Papers.arxiv_2406_19976.norm_gradient_bilevelObj_sub_minimaxReducedObj_le`.
* Smoothness and second-order regularity of `Γ^α` (Lemma 3 and Lemma 1, eqs. `(6)`–`(8)`):
  `Papers.arxiv_2406_19976.smoothnessConstantGamma`,
  `Papers.arxiv_2406_19976.smoothnessConstantGamma_nonneg`,
  `Papers.arxiv_2406_19976.smoothnessConstantGamma_le_condNum`,
  `Papers.arxiv_2406_19976.smoothnessConstantGamma_le_condNum_cube`,
  `Papers.arxiv_2406_19976.hasFDerivAt_gradient_minimaxReducedObj`,
  `Papers.arxiv_2406_19976.norm_hessianOperator_minimaxReducedObj_le`,
  `Papers.arxiv_2406_19976.norm_hessianOperator_minimaxReducedObj_le_condNum`,
  `Papers.arxiv_2406_19976.norm_hessianOperator_minimaxReducedObj_le_condNum_cube`,
  `Papers.arxiv_2406_19976.hasLipschitzGrad_minimaxReducedObj`,
  `Papers.arxiv_2406_19976.bilevel_minimax_equivalence`,
  `Papers.arxiv_2406_19976.bilevel_minimax_equivalence_condNum`.

## Source correspondence

From `acl_latex.tex` (`arXiv:2406.19976v1`):

* Lemma `\label{lem:equiv}`, inequalities `\eqref{inequ:zero:dif}`, `\eqref{inequ:one:dif}`,
  `\eqref{inequ:sec:dif}` (`acl_latex.tex:351-359`):
  `norm_gradient_bilevelObj_sub_minimaxReducedObj_le`,
  `norm_hessianOperator_minimaxReducedObj_le`, `bilevel_minimax_equivalence`,
  `bilevel_minimax_equivalence_condNum`.
* Lemma `\label{lem:gamma:smooth}` (`acl_latex.tex:740-742`):
  `smoothnessConstantGamma`, `hasLipschitzGrad_minimaxReducedObj`.

## Formalization Notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2406_19976

open Filter PaperLib.Optimization PaperLib.Optimization.FirstOrder Set Topology
open scoped RealInnerProductSpace

section EnvelopeGradient

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}

private lemma lt_of_two_mul_div_lt {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hα : 2 * a / b < α) :
    a / b < α :=
  (div_le_div_of_nonneg_right (by linarith) hb.le).trans_lt hα

private lemma hasFDerivAt_eval_comp {f : H₁ → H₂ → ℝ} {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {l : H₁}
    (hf : DifferentiableAt ℝ (prodEval f) (WithLp.toLp 2 (l, g l))) (hg : HasFDerivAt g Dg l) :
    HasFDerivAt (fun x ↦ f x (g x))
      (innerSL ℝ (gradFst f l (g l)) + (innerSL ℝ (gradSnd f l (g l))).comp Dg) l := by
  refine ((hasFDerivAt_joint_of_prodEval hf).comp l ((hasFDerivAt_id l).prodMk hg)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro u; simp

/-- Fréchet derivative of the reduced minimax penalty objective `minimaxReducedObj L₁ L₂ α` at `l`
for `2 * ℓ₁₁ / μ₂ < α`: inner-variable derivatives cancel by first-order stationarity of
`penalizedOpt` and `lowerOpt`. -/
theorem hasFDerivAt_minimaxReducedObj (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    HasFDerivAt (minimaxReducedObj L₁ L₂ α)
      (innerSL ℝ (gradFst L₁ l (penalizedOpt L₁ L₂ α l) +
        α • (gradFst L₂ l (penalizedOpt L₁ L₂ α l) - gradFst L₂ l (lowerOpt L₂ l)))) l := by
  have hα' : ℓ₁₁ / μ₂ < α := lt_of_two_mul_div_lt h.hℓ₁₁ h.hμ₂ hα
  have hDα := (hasFDerivAt_penalizedOpt h hα l).differentiableAt.hasFDerivAt
  have hDstar := (hasFDerivAt_lowerOpt h l).differentiableAt.hasFDerivAt
  have h1 := hasFDerivAt_eval_comp (h.L₁_lipGrad.differentiable _) hDα
  have h2 := hasFDerivAt_eval_comp (h.L₂_lipGrad.differentiable _) hDα
  have h3 := hasFDerivAt_eval_comp (h.L₂_lipGrad.differentiable _) hDstar
  have hcomb := h1.add ((h2.sub h3).const_mul α)
  have hstat_α := gradSnd_penalizedOpt_eq_zero h hα' l
  have hstat_star := gradSnd_L₂_lowerOpt_eq_zero h l
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, minimaxReducedObj_def, upperEnvelope_def]
  · apply ContinuousLinearMap.ext; intro u
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left, real_inner_smul_left,
      inner_sub_left, hstat_star, inner_zero_left]
    have hvan : ⟪gradSnd L₁ l (penalizedOpt L₁ L₂ α l), fderiv ℝ (penalizedOpt L₁ L₂ α) l u⟫ +
        α * ⟪gradSnd L₂ l (penalizedOpt L₁ L₂ α l), fderiv ℝ (penalizedOpt L₁ L₂ α) l u⟫ = 0 := by
      rw [← real_inner_smul_left, ← inner_add_left, hstat_α, inner_zero_left]
    linarith

/-- Envelope `HasGradientAt` formula for `minimaxReducedObj L₁ L₂ α` when `2 * ℓ₁₁ / μ₂ < α`. -/
theorem hasGradientAt_minimaxReducedObj (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    HasGradientAt (minimaxReducedObj L₁ L₂ α)
      (gradFst L₁ l (penalizedOpt L₁ L₂ α l) +
        α • (gradFst L₂ l (penalizedOpt L₁ L₂ α l) - gradFst L₂ l (lowerOpt L₂ l))) l :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_minimaxReducedObj h hα l)

/-- Explicit formula for `gradient (minimaxReducedObj L₁ L₂ α) l` when `2 * ℓ₁₁ / μ₂ < α`. -/
theorem gradient_minimaxReducedObj_eq (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    gradient (minimaxReducedObj L₁ L₂ α) l =
      gradFst L₁ l (penalizedOpt L₁ L₂ α l) +
        α • (gradFst L₂ l (penalizedOpt L₁ L₂ α l) - gradFst L₂ l (lowerOpt L₂ l)) :=
  (hasGradientAt_minimaxReducedObj h hα l).gradient

/-- Saddle-point Danskin identity `∇Γ^α(λ) = ∇_λ ℒ^α(λ, w_*^α(λ), w_*(λ))` for
`2 * ℓ₁₁ / μ₂ < α`. -/
theorem gradient_minimaxReducedObj_eq_gradFst_minimaxPenalty
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    gradient (minimaxReducedObj L₁ L₂ α) l =
      gradFst (fun l' w' ↦ minimaxPenalty L₁ L₂ α l' w' (lowerOpt L₂ l))
        l (penalizedOpt L₁ L₂ α l) := by
  rw [gradient_minimaxReducedObj_eq h hα l,
    gradFst_minimaxPenalty h α l (penalizedOpt L₁ L₂ α l) (lowerOpt L₂ l)]

end EnvelopeGradient

section HypergradApproximation

section HypergradGapConstDef

/-- Explicit constant `C₁(ℓ₁₀, ℓ₁₁, ℓ₂₁, ℓ₂₂, μ₂)` in the first-order hypergradient approximation
bound `‖∇ℒ(λ) - ∇Γ^α(λ)‖ ≤ C₁ / α` (Lemma 1, eq. `\eqref{inequ:one:dif}`). -/
def hypergradGapConst (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) : ℝ :=
  (ℓ₁₁ + ℓ₂₁ * (ℓ₁₁ / μ₂) + ℓ₂₂ * (ℓ₁₀ / μ₂) * (1 + ℓ₂₁ / (2 * μ₂))) * (ℓ₁₀ / μ₂)

/-- Defining formula for `hypergradGapConst`. -/
theorem hypergradGapConst_def (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) :
    hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ =
      (ℓ₁₁ + ℓ₂₁ * (ℓ₁₁ / μ₂) + ℓ₂₂ * (ℓ₁₀ / μ₂) * (1 + ℓ₂₁ / (2 * μ₂))) * (ℓ₁₀ / μ₂) := by rfl

end HypergradGapConstDef

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}

/-- Nonnegativity of `hypergradGapConst` under `ScaleBiOAssumptions`. -/
theorem hypergradGapConst_nonneg (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    0 ≤ hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
  rw [hypergradGapConst_def]
  have h10 := h.hℓ₁₀; have h11 := h.hℓ₁₁; have h21 := h.hℓ₂₁; have h22 := h.hℓ₂₂
  have hμ := h.hμ₂.le
  positivity

/-- Condition-number upper bound `hypergradGapConst ≤ ℓ_max * κ * (1 + κ) ^ 2`. -/
theorem hypergradGapConst_le_condNum (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ≤
      lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ *
        (1 + condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 2 := by
  set ℓ := lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂
  set κ := condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂
  have hℓ0 : 0 ≤ ℓ := lipMax_nonneg h
  have hκ0 : 0 ≤ κ := condNum_nonneg h
  have h10κ : ℓ₁₀ / μ₂ ≤ κ := by
    rw [show κ = ℓ / μ₂ from condNum_def ..]; exact div_le_div_of_nonneg_right le_lipMax.1 h.hμ₂.le
  have h11κ : ℓ₁₁ / μ₂ ≤ κ := by
    rw [show κ = ℓ / μ₂ from condNum_def ..]
    exact div_le_div_of_nonneg_right le_lipMax.2.1 h.hμ₂.le
  have h21κ : ℓ₂₁ / μ₂ ≤ κ := by
    rw [show κ = ℓ / μ₂ from condNum_def ..]
    exact div_le_div_of_nonneg_right le_lipMax.2.2.1 h.hμ₂.le
  have ht1 : ℓ₁₁ ≤ ℓ := le_lipMax.2.1
  have ht2 : ℓ₂₁ * (ℓ₁₁ / μ₂) ≤ ℓ * κ :=
    mul_le_mul le_lipMax.2.2.1 h11κ (div_nonneg h.hℓ₁₁ h.hμ₂.le) hℓ0
  have h21_half : 1 + ℓ₂₁ / (2 * μ₂) ≤ 1 + κ / 2 := by
    rw [show ℓ₂₁ / (2 * μ₂) = (ℓ₂₁ / μ₂) / 2 by ring]; linarith
  have ht3 : ℓ₂₂ * (ℓ₁₀ / μ₂) * (1 + ℓ₂₁ / (2 * μ₂)) ≤ ℓ * κ * (1 + κ / 2) :=
    mul_le_mul (mul_le_mul le_lipMax.2.2.2 h10κ (div_nonneg h.hℓ₁₀ h.hμ₂.le) hℓ0) h21_half
      (by positivity [h.hℓ₂₁, h.hμ₂.le]) (mul_nonneg hℓ0 hκ0)
  have hsum : ℓ₁₁ + ℓ₂₁ * (ℓ₁₁ / μ₂) + ℓ₂₂ * (ℓ₁₀ / μ₂) * (1 + ℓ₂₁ / (2 * μ₂)) ≤
      ℓ * (1 + κ) ^ 2 := by
    have hpoly : ℓ + ℓ * κ + ℓ * κ * (1 + κ / 2) ≤ ℓ * (1 + κ) ^ 2 := by nlinarith [sq_nonneg κ]
    linarith
  rw [hypergradGapConst_def]
  exact (mul_le_mul hsum h10κ (div_nonneg h.hℓ₁₀ h.hμ₂.le) (by positivity)).trans_eq (by ring)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma toLp_sub_toLp_snd_eq_inrLp (l : H₁) (w₁ w₂ : H₂) :
    WithLp.toLp 2 (l, w₂) - WithLp.toLp 2 (l, w₁) = inrLp H₁ H₂ (w₂ - w₁) := by
  apply (WithLp.equiv 2 (H₁ × H₂)).injective; ext <;> simp

/-- Partial Taylor remainder bound on `gradFst L₂ l` along the inner variable `w`:
`‖gradFst L₂ l w₂ - gradFst L₂ l w₁ - hessFstSnd L₂ l w₁ (w₂ - w₁)‖ ≤ (ℓ₂₂ / 2) * ‖w₂ - w₁‖ ^ 2`. -/
theorem norm_gradFst_L₂_sub_sub_hessFstSnd_le
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w₁ w₂ : H₂) :
    ‖gradFst L₂ l w₂ - gradFst L₂ l w₁ - hessFstSnd L₂ l w₁ (w₂ - w₁)‖ ≤
      ℓ₂₂ / 2 * ‖w₂ - w₁‖ ^ 2 := by
  set x := WithLp.toLp 2 (l, w₁)
  set y := WithLp.toLp 2 (l, w₂)
  have hproj : fstLp H₁ H₂ (gradient (prodEval L₂) y - gradient (prodEval L₂) x -
      TauCeti.hessianOperator (prodEval L₂) x (y - x)) =
      gradFst L₂ l w₂ - gradFst L₂ l w₁ - hessFstSnd L₂ l w₁ (w₂ - w₁) := by
    rw [map_sub, map_sub, gradient_prodEval_eq (h.L₂_lipGrad.differentiable y),
      gradient_prodEval_eq (h.L₂_lipGrad.differentiable x), toLp_sub_toLp_snd_eq_inrLp,
      fstLp_apply, fstLp_apply,
      hessFstSnd_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
        (h.L₂_lipHess.differentiable_gradient x),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [← hproj, ← norm_toLp_sub_toLp_snd l w₂ w₁]
  exact (norm_fstLp_apply_le _).trans (h.L₂_lipHess.norm_gradient_sub_sub_hessian_le x y)

/-- Partial Taylor remainder bound on `gradSnd L₂ l` along the inner variable `w`:
`‖gradSnd L₂ l w₂ - gradSnd L₂ l w₁ - hessSndSnd L₂ l w₁ (w₂ - w₁)‖ ≤ (ℓ₂₂ / 2) * ‖w₂ - w₁‖ ^ 2`. -/
theorem norm_gradSnd_L₂_sub_sub_hessSndSnd_le
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w₁ w₂ : H₂) :
    ‖gradSnd L₂ l w₂ - gradSnd L₂ l w₁ - hessSndSnd L₂ l w₁ (w₂ - w₁)‖ ≤
      ℓ₂₂ / 2 * ‖w₂ - w₁‖ ^ 2 := by
  set x := WithLp.toLp 2 (l, w₁)
  set y := WithLp.toLp 2 (l, w₂)
  have hproj : sndLp H₁ H₂ (gradient (prodEval L₂) y - gradient (prodEval L₂) x -
      TauCeti.hessianOperator (prodEval L₂) x (y - x)) =
      gradSnd L₂ l w₂ - gradSnd L₂ l w₁ - hessSndSnd L₂ l w₁ (w₂ - w₁) := by
    rw [map_sub, map_sub, gradient_prodEval_eq (h.L₂_lipGrad.differentiable y),
      gradient_prodEval_eq (h.L₂_lipGrad.differentiable x), toLp_sub_toLp_snd_eq_inrLp,
      sndLp_apply, sndLp_apply,
      hessSndSnd_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
        (h.L₂_lipHess.differentiable_gradient x),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [← hproj, ← norm_toLp_sub_toLp_snd l w₂ w₁]
  exact (norm_sndLp_apply_le _).trans (h.L₂_lipHess.norm_gradient_sub_sub_hessian_le x y)

/-- **Lemma 1, inequality `(7)`** (`\eqref{inequ:one:dif}`): first-order hypergradient
approximation `‖∇ℒ(λ) - ∇Γ^α(λ)‖ ≤ hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α` for
`2 * ℓ₁₁ / μ₂ < α`, proved without Hessian-Lipschitzness of `L₁`. -/
theorem norm_gradient_bilevelObj_sub_minimaxReducedObj_le
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    ‖gradient (bilevelObj L₁ L₂) l - gradient (minimaxReducedObj L₁ L₂ α) l‖ ≤
      hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α := by
  have hα' : ℓ₁₁ / μ₂ < α := lt_of_two_mul_div_lt h.hℓ₁₁ h.hμ₂ hα
  have hαpos : 0 < α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt hα'
  set wα : H₂ := penalizedOpt L₁ L₂ α l
  set wstar : H₂ := lowerOpt L₂ l
  set Δ : H₂ := wα - wstar
  set Hstar : H₂ →L[ℝ] H₂ := hessSndSnd L₂ l wstar
  set Kstar : H₂ →L[ℝ] H₁ := hessFstSnd L₂ l wstar
  have hΔ_le : ‖Δ‖ ≤ (ℓ₁₀ / μ₂) / α := norm_penalizedOpt_sub_lowerOpt_le h hα l
  have h1_lip : ‖gradFst L₁ l wstar - gradFst L₁ l wα‖ ≤ ℓ₁₁ * ‖Δ‖ := by
    rw [norm_sub_rev]
    simpa only [norm_toLp_sub_toLp_snd] using
      norm_gradFst_sub_le_of_hasLipschitzGrad h.L₁_lipGrad l l wα wstar
  have h1_snd_lip : ‖gradSnd L₁ l wstar - gradSnd L₁ l wα‖ ≤ ℓ₁₁ * ‖Δ‖ := by
    rw [norm_sub_rev]
    simpa only [norm_toLp_sub_toLp_snd] using
      norm_gradSnd_sub_le_of_hasLipschitzGrad h.L₁_lipGrad l l wα wstar
  set r₁ : H₁ := gradFst L₂ l wα - gradFst L₂ l wstar - Kstar Δ
  set r₂ : H₂ := gradSnd L₂ l wα - gradSnd L₂ l wstar - Hstar Δ
  have hr₁ : ‖r₁‖ ≤ ℓ₂₂ / 2 * ‖Δ‖ ^ 2 := norm_gradFst_L₂_sub_sub_hessFstSnd_le h l wstar wα
  have hr₂ : ‖r₂‖ ≤ ℓ₂₂ / 2 * ‖Δ‖ ^ 2 := norm_gradSnd_L₂_sub_sub_hessSndSnd_le h l wstar wα
  have hunit : IsUnit Hstar := ContinuousLinearMap.isUnit_of_coercive Hstar h.hμ₂
    (by simpa using coercive_hessSndSnd_L₂ h l wstar)
  have hinv_comp : (Ring.inverse Hstar).comp Hstar = .id ℝ H₂ := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      Ring.inverse_mul_cancel Hstar hunit
  have hstat_α : gradSnd L₁ l wα + α • gradSnd L₂ l wα = 0 := gradSnd_penalizedOpt_eq_zero h hα' l
  have hstat_star : gradSnd L₂ l wstar = 0 := gradSnd_L₂_lowerOpt_eq_zero h l
  have hH_rel : Hstar (α • Δ) + gradSnd L₁ l wstar =
      (gradSnd L₁ l wstar - gradSnd L₁ l wα) - α • r₂ := by
    have hα_grad : α • gradSnd L₂ l wα = -gradSnd L₁ l wα := eq_neg_of_add_eq_zero_right hstat_α
    simp only [r₂, hstat_star, sub_zero, smul_sub, hα_grad, map_smul]; abel
  have hvec_eq : α • Δ + Ring.inverse Hstar (gradSnd L₁ l wstar) =
      Ring.inverse Hstar ((gradSnd L₁ l wstar - gradSnd L₁ l wα) - α • r₂) := by
    rw [← hH_rel, map_add]
    have hid := DFunLike.congr_fun hinv_comp (α • Δ)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid]
  have hH_norm : ‖(gradSnd L₁ l wstar - gradSnd L₁ l wα) - α • r₂‖ ≤
      ℓ₁₁ * ‖Δ‖ + α * (ℓ₂₂ / 2 * ‖Δ‖ ^ 2) := by
    refine (norm_sub_le _ _).trans (add_le_add h1_snd_lip ?_)
    rw [norm_smul, Real.norm_of_nonneg hαpos.le]
    exact mul_le_mul_of_nonneg_left hr₂ hαpos.le
  have hinv_le := TauCeti.norm_ringInverse_le_of_coercive Hstar h.hμ₂
    (coercive_hessSndSnd_L₂ h l wstar)
  have hvec_le : ‖α • Δ + Ring.inverse Hstar (gradSnd L₁ l wstar)‖ ≤
      μ₂⁻¹ * (ℓ₁₁ * ‖Δ‖ + α * (ℓ₂₂ / 2 * ‖Δ‖ ^ 2)) := by
    rw [hvec_eq]
    exact ((Ring.inverse Hstar).le_opNorm _).trans
      (mul_le_mul hinv_le hH_norm (norm_nonneg _) (inv_nonneg.2 h.hμ₂.le))
  have hKvec_le : ‖Kstar (α • Δ + Ring.inverse Hstar (gradSnd L₁ l wstar))‖ ≤
      ℓ₂₁ * (μ₂⁻¹ * (ℓ₁₁ * ‖Δ‖ + α * (ℓ₂₂ / 2 * ‖Δ‖ ^ 2))) :=
    (Kstar.le_opNorm _).trans (mul_le_mul (norm_hessFstSnd_L₂_le h l wstar) hvec_le
      (norm_nonneg _) h.hℓ₂₁)
  have hdecomp : gradient (bilevelObj L₁ L₂) l - gradient (minimaxReducedObj L₁ L₂ α) l =
      (gradFst L₁ l wstar - gradFst L₁ l wα) -
        (α • r₁ + Kstar (α • Δ + Ring.inverse Hstar (gradSnd L₁ l wstar))) := by
    rw [gradient_bilevelObj_eq h l, gradient_minimaxReducedObj_eq h hα l]
    simp only [r₁, map_add, map_smul, smul_sub]; abel
  have hαr₁_le : ‖α • r₁‖ ≤ α * (ℓ₂₂ / 2 * ‖Δ‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hαpos.le]; exact mul_le_mul_of_nonneg_left hr₁ hαpos.le
  have hraw : ‖gradient (bilevelObj L₁ L₂) l - gradient (minimaxReducedObj L₁ L₂ α) l‖ ≤
      (ℓ₁₁ + ℓ₂₁ * (ℓ₁₁ / μ₂)) * ‖Δ‖ +
        (1 / 2 + ℓ₂₁ / (2 * μ₂)) * ℓ₂₂ * (α * ‖Δ‖ ^ 2) := by
    rw [hdecomp]
    refine (norm_sub_le _ _).trans ((add_le_add h1_lip ((norm_add_le _ _).trans
      (add_le_add hαr₁_le hKvec_le))).trans_eq ?_)
    ring
  have hΔ_sq : α * ‖Δ‖ ^ 2 ≤ (ℓ₁₀ / μ₂) ^ 2 / α := by
    have hsq : ‖Δ‖ ^ 2 ≤ ((ℓ₁₀ / μ₂) / α) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ_le 2
    exact (mul_le_mul_of_nonneg_left hsq hαpos.le).trans_eq
      (by field_simp [hαpos.ne'])
  have hlin_le : (ℓ₁₁ + ℓ₂₁ * (ℓ₁₁ / μ₂)) * ‖Δ‖ ≤
      (ℓ₁₁ + ℓ₂₁ * (ℓ₁₁ / μ₂)) * ((ℓ₁₀ / μ₂) / α) :=
    mul_le_mul_of_nonneg_left hΔ_le (by positivity [h.hℓ₁₁, h.hℓ₂₁, h.hμ₂.le])
  have hquad_le : (1 / 2 + ℓ₂₁ / (2 * μ₂)) * ℓ₂₂ * (α * ‖Δ‖ ^ 2) ≤
      (1 + ℓ₂₁ / (2 * μ₂)) * ℓ₂₂ * ((ℓ₁₀ / μ₂) ^ 2 / α) := by
    have hc : (1 / 2 + ℓ₂₁ / (2 * μ₂)) * ℓ₂₂ ≤ (1 + ℓ₂₁ / (2 * μ₂)) * ℓ₂₂ :=
      mul_le_mul_of_nonneg_right (by linarith) h.hℓ₂₂
    exact mul_le_mul hc hΔ_sq (mul_nonneg hαpos.le (sq_nonneg _))
      (mul_nonneg (by positivity [h.hℓ₂₁, h.hμ₂.le]) h.hℓ₂₂)
  refine hraw.trans ((add_le_add hlin_le hquad_le).trans_eq ?_)
  rw [hypergradGapConst_def]; ring

end HypergradApproximation

section SmoothnessGamma

section SmoothnessConstantDef

/-- Explicit `α`-independent smoothness constant `ℓ_Γ` of the reduced minimax penalty objective
`Γ^α(λ)` (Lemma 3, and Lemma 1, eq. `\eqref{inequ:sec:dif}`). -/
def smoothnessConstantGamma (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) : ℝ :=
  ℓ₁₁ + ℓ₁₁ * (1 + 2 * (ℓ₂₁ / μ₂)) + ℓ₂₂ * (ℓ₁₀ / μ₂) +
    ℓ₂₂ * (ℓ₁₀ / μ₂) * (1 + 2 * (ℓ₂₁ / μ₂)) +
    2 * (ℓ₂₁ / μ₂) * (ℓ₁₁ + ℓ₂₂ * (ℓ₁₀ / μ₂)) * (1 + ℓ₂₁ / μ₂)

/-- Defining formula for `smoothnessConstantGamma`. -/
theorem smoothnessConstantGamma_def (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) :
    smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ =
      ℓ₁₁ + ℓ₁₁ * (1 + 2 * (ℓ₂₁ / μ₂)) + ℓ₂₂ * (ℓ₁₀ / μ₂) +
        ℓ₂₂ * (ℓ₁₀ / μ₂) * (1 + 2 * (ℓ₂₁ / μ₂)) +
        2 * (ℓ₂₁ / μ₂) * (ℓ₁₁ + ℓ₂₂ * (ℓ₁₀ / μ₂)) * (1 + ℓ₂₁ / μ₂) := by rfl

end SmoothnessConstantDef

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}

/-- Nonnegativity of `smoothnessConstantGamma` under `ScaleBiOAssumptions`. -/
theorem smoothnessConstantGamma_nonneg (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    0 ≤ smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
  rw [smoothnessConstantGamma_def]
  have h10 := h.hℓ₁₀; have h11 := h.hℓ₁₁; have h21 := h.hℓ₂₁; have h22 := h.hℓ₂₂
  have hμ := h.hμ₂.le
  positivity

/-- Unconditional `O((1 + κ)³)` bound on `smoothnessConstantGamma`:
`smoothnessConstantGamma ≤ 2 * lipMax * (1 + condNum) ^ 3`. -/
theorem smoothnessConstantGamma_le_condNum (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ≤
      2 * lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * (1 + condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 3 := by
  set ℓ := lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂
  set κ := condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂
  have hℓ0 : 0 ≤ ℓ := lipMax_nonneg h
  have hκ0 : 0 ≤ κ := condNum_nonneg h
  have h10κ : ℓ₁₀ / μ₂ ≤ κ := by
    rw [show κ = ℓ / μ₂ from condNum_def ..]; exact div_le_div_of_nonneg_right le_lipMax.1 h.hμ₂.le
  have h21κ : ℓ₂₁ / μ₂ ≤ κ := by
    rw [show κ = ℓ / μ₂ from condNum_def ..]
    exact div_le_div_of_nonneg_right le_lipMax.2.2.1 h.hμ₂.le
  have ht1 : ℓ₁₁ ≤ ℓ := le_lipMax.2.1
  have ht2 : ℓ₁₁ * (1 + 2 * (ℓ₂₁ / μ₂)) ≤ ℓ * (1 + 2 * κ) :=
    mul_le_mul le_lipMax.2.1 (by linarith) (by positivity [h.hℓ₂₁, h.hμ₂.le]) hℓ0
  have ht3 : ℓ₂₂ * (ℓ₁₀ / μ₂) ≤ ℓ * κ :=
    mul_le_mul le_lipMax.2.2.2 h10κ (div_nonneg h.hℓ₁₀ h.hμ₂.le) hℓ0
  have ht4 : ℓ₂₂ * (ℓ₁₀ / μ₂) * (1 + 2 * (ℓ₂₁ / μ₂)) ≤ ℓ * κ * (1 + 2 * κ) :=
    mul_le_mul ht3 (by linarith) (by positivity [h.hℓ₂₁, h.hμ₂.le]) (mul_nonneg hℓ0 hκ0)
  have ht5a : 2 * (ℓ₂₁ / μ₂) * (ℓ₁₁ + ℓ₂₂ * (ℓ₁₀ / μ₂)) ≤ 2 * κ * (ℓ + ℓ * κ) :=
    mul_le_mul (by linarith) (add_le_add ht1 ht3)
      (add_nonneg h.hℓ₁₁ (mul_nonneg h.hℓ₂₂ (div_nonneg h.hℓ₁₀ h.hμ₂.le))) (by positivity)
  have ht5 : 2 * (ℓ₂₁ / μ₂) * (ℓ₁₁ + ℓ₂₂ * (ℓ₁₀ / μ₂)) * (1 + ℓ₂₁ / μ₂) ≤
      2 * κ * (ℓ + ℓ * κ) * (1 + κ) :=
    mul_le_mul ht5a (by linarith) (by positivity [h.hℓ₂₁, h.hμ₂.le]) (by positivity)
  have hpoly : ℓ + ℓ * (1 + 2 * κ) + ℓ * κ + ℓ * κ * (1 + 2 * κ) +
      2 * κ * (ℓ + ℓ * κ) * (1 + κ) = 2 * ℓ * (1 + κ) ^ 3 := by ring
  rw [smoothnessConstantGamma_def]
  linarith

/-- Pure `O(κ³)` bound on nontrivial inner spaces (`1 ≤ κ`):
`smoothnessConstantGamma ≤ 16 * lipMax * condNum ^ 3`. -/
theorem smoothnessConstantGamma_le_condNum_cube [Nontrivial H₂]
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ≤
      16 * lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ^ 3 := by
  have h1 : 1 ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := one_le_condNum h
  have hcube : (1 + condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 3 ≤
      (2 * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  refine (smoothnessConstantGamma_le_condNum h).trans ?_
  exact (mul_le_mul_of_nonneg_left hcube
    (mul_nonneg zero_le_two (lipMax_nonneg h))).trans_eq (by ring)

omit [CompleteSpace H₂] in
private lemma hasFDerivAt_gradFst_comp {f : H₁ → H₂ → ℝ} {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {l : H₁}
    (hf : HasFDerivAt (fun p : H₁ × H₂ ↦ gradFst f p.1 p.2)
      ((hessFstFst f l (g l)).comp (.fst ℝ H₁ H₂) +
        (hessFstSnd f l (g l)).comp (.snd ℝ H₁ H₂)) (l, g l))
    (hg : HasFDerivAt g Dg l) :
    HasFDerivAt (fun x ↦ gradFst f x (g x))
      (hessFstFst f l (g l) + (hessFstSnd f l (g l)).comp Dg) l := by
  refine (hf.comp l ((hasFDerivAt_id l).prodMk hg)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro u; simp

/-- Chain-rule Fréchet derivative of `gradient (minimaxReducedObj L₁ L₂ α)` at `l` for
`2 * ℓ₁₁ / μ₂ < α`, decomposed into five `α`-bounded operator blocks. -/
theorem hasFDerivAt_gradient_minimaxReducedObj
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    HasFDerivAt (gradient (minimaxReducedObj L₁ L₂ α))
      (hessFstFst L₁ l (penalizedOpt L₁ L₂ α l) +
        (hessFstSnd L₁ l (penalizedOpt L₁ L₂ α l)).comp
          (fderiv ℝ (penalizedOpt L₁ L₂ α) l) +
        α • (hessFstFst L₂ l (penalizedOpt L₁ L₂ α l) -
          hessFstFst L₂ l (lowerOpt L₂ l)) +
        α • ((hessFstSnd L₂ l (penalizedOpt L₁ L₂ α l) -
          hessFstSnd L₂ l (lowerOpt L₂ l)).comp (fderiv ℝ (penalizedOpt L₁ L₂ α) l)) +
        (hessFstSnd L₂ l (lowerOpt L₂ l)).comp
          (α • (fderiv ℝ (penalizedOpt L₁ L₂ α) l - fderiv ℝ (lowerOpt L₂) l))) l := by
  set wα : H₂ := penalizedOpt L₁ L₂ α l
  set wstar : H₂ := lowerOpt L₂ l
  have hDα := (hasFDerivAt_penalizedOpt h hα l).differentiableAt.hasFDerivAt
  have hDstar := (hasFDerivAt_lowerOpt h l).differentiableAt.hasFDerivAt
  have hg1 := hasFDerivAt_gradFst_comp (hasFDerivAt_gradFst_L₁ h l wα) hDα
  have hg2 := hasFDerivAt_gradFst_comp (hasFDerivAt_gradFst_L₂ h l wα) hDα
  have hg3 := hasFDerivAt_gradFst_comp (hasFDerivAt_gradFst_L₂ h l wstar) hDstar
  refine ((hg1.add ((hg2.sub hg3).const_smul α)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ gradient_minimaxReducedObj_eq h hα x)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro u
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, map_smul, map_sub]
  module

/-- **Lemma 1, inequality `(8)`** (`\eqref{inequ:sec:dif}`): explicit `α`-independent Hessian
operator-norm bound `‖∇²Γ^α(λ)‖ ≤ smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂` for
`2 * ℓ₁₁ / μ₂ < α`. -/
theorem norm_hessianOperator_minimaxReducedObj_le
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    ‖TauCeti.hessianOperator (minimaxReducedObj L₁ L₂ α) l‖ ≤
      smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
  have hα' : ℓ₁₁ / μ₂ < α := lt_of_two_mul_div_lt h.hℓ₁₁ h.hμ₂ hα
  have hαpos : 0 < α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt hα'
  set wα : H₂ := penalizedOpt L₁ L₂ α l
  set wstar : H₂ := lowerOpt L₂ l
  set Dα : H₁ →L[ℝ] H₂ := fderiv ℝ (penalizedOpt L₁ L₂ α) l
  set Dstar : H₁ →L[ℝ] H₂ := fderiv ℝ (lowerOpt L₂) l
  rw [← TauCeti.fderiv_gradient, (hasFDerivAt_gradient_minimaxReducedObj h hα l).fderiv]
  have hDα_le : ‖Dα‖ ≤ 1 + 2 * (ℓ₂₁ / μ₂) := norm_fderiv_penalizedOpt_le h hα l
  have hαw : α * ‖wα - wstar‖ ≤ ℓ₁₀ / μ₂ :=
    (mul_le_mul_of_nonneg_left (norm_penalizedOpt_sub_lowerOpt_le h hα l) hαpos.le).trans_eq
      (mul_div_cancel₀ _ hαpos.ne')
  have hb1 : ‖hessFstFst L₁ l wα‖ ≤ ℓ₁₁ := norm_hessFstFst_L₁_le h l wα
  have hb2 : ‖(hessFstSnd L₁ l wα).comp Dα‖ ≤ ℓ₁₁ * (1 + 2 * (ℓ₂₁ / μ₂)) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_hessFstSnd_L₁_le h l wα) hDα_le (norm_nonneg _) h.hℓ₁₁)
  have hff_lip : ‖hessFstFst L₂ l wα - hessFstFst L₂ l wstar‖ ≤ ℓ₂₂ * ‖wα - wstar‖ := by
    simpa only [norm_toLp_sub_toLp_snd] using norm_hessFstFst_L₂_sub_le h l l wα wstar
  have hb3 : ‖α • (hessFstFst L₂ l wα - hessFstFst L₂ l wstar)‖ ≤ ℓ₂₂ * (ℓ₁₀ / μ₂) := by
    rw [norm_smul, Real.norm_of_nonneg hαpos.le]
    exact (mul_le_mul_of_nonneg_left hff_lip hαpos.le).trans
      ((by ring : α * (ℓ₂₂ * ‖wα - wstar‖) = ℓ₂₂ * (α * ‖wα - wstar‖)).trans_le
        (mul_le_mul_of_nonneg_left hαw h.hℓ₂₂))
  have hfs_lip : ‖hessFstSnd L₂ l wα - hessFstSnd L₂ l wstar‖ ≤ ℓ₂₂ * ‖wα - wstar‖ := by
    simpa only [norm_toLp_sub_toLp_snd] using norm_hessFstSnd_L₂_sub_le h l l wα wstar
  have hαfs : ‖α • (hessFstSnd L₂ l wα - hessFstSnd L₂ l wstar)‖ ≤ ℓ₂₂ * (ℓ₁₀ / μ₂) := by
    rw [norm_smul, Real.norm_of_nonneg hαpos.le]
    exact (mul_le_mul_of_nonneg_left hfs_lip hαpos.le).trans
      ((by ring : α * (ℓ₂₂ * ‖wα - wstar‖) = ℓ₂₂ * (α * ‖wα - wstar‖)).trans_le
        (mul_le_mul_of_nonneg_left hαw h.hℓ₂₂))
  have hb4 : ‖α • ((hessFstSnd L₂ l wα - hessFstSnd L₂ l wstar).comp Dα)‖ ≤
      ℓ₂₂ * (ℓ₁₀ / μ₂) * (1 + 2 * (ℓ₂₁ / μ₂)) := by
    have hsm : α • ((hessFstSnd L₂ l wα - hessFstSnd L₂ l wstar).comp Dα) =
        (α • (hessFstSnd L₂ l wα - hessFstSnd L₂ l wstar)).comp Dα := by
      apply ContinuousLinearMap.ext; intro u; simp
    rw [hsm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hαfs hDα_le (norm_nonneg _) (mul_nonneg h.hℓ₂₂ (div_nonneg h.hℓ₁₀ h.hμ₂.le)))
  have hαD : ‖α • (Dα - Dstar)‖ ≤
      (2 / μ₂) * (ℓ₁₁ + ℓ₂₂ * (ℓ₁₀ / μ₂)) * (1 + ℓ₂₁ / μ₂) := by
    rw [norm_smul, Real.norm_of_nonneg hαpos.le]
    exact norm_mul_fderiv_penalizedOpt_sub_lowerOpt_le h hα l
  have hb5 : ‖(hessFstSnd L₂ l wstar).comp (α • (Dα - Dstar))‖ ≤
      2 * (ℓ₂₁ / μ₂) * (ℓ₁₁ + ℓ₂₂ * (ℓ₁₀ / μ₂)) * (1 + ℓ₂₁ / μ₂) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_hessFstSnd_L₂_le h l wstar) hαD (norm_nonneg _) h.hℓ₂₁).trans_eq
        (by ring))
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hb1 hb2)) hb3)) hb4)) hb5 |>.trans_eq ?_)
  rw [smoothnessConstantGamma_def]

/-- Condition-number form of Lemma 1 `(8)`:
`‖∇²Γ^α(λ)‖ ≤ 2 * lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * (1 + condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 3`. -/
theorem norm_hessianOperator_minimaxReducedObj_le_condNum
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    ‖TauCeti.hessianOperator (minimaxReducedObj L₁ L₂ α) l‖ ≤
      2 * lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * (1 + condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 3 :=
  (norm_hessianOperator_minimaxReducedObj_le h hα l).trans (smoothnessConstantGamma_le_condNum h)

/-- Pure `O(κ³)` Hessian operator bound on nontrivial inner spaces (`1 ≤ κ`):
`‖∇²Γ^α(λ)‖ ≤ 16 * lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ^ 3`. -/
theorem norm_hessianOperator_minimaxReducedObj_le_condNum_cube [Nontrivial H₂]
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    ‖TauCeti.hessianOperator (minimaxReducedObj L₁ L₂ α) l‖ ≤
      16 * lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ^ 3 :=
  (norm_hessianOperator_minimaxReducedObj_le h hα l).trans
    (smoothnessConstantGamma_le_condNum_cube h)

/-- **Lemma 3**: for `2 * ℓ₁₁ / μ₂ < α`, `minimaxReducedObj L₁ L₂ α`
is `smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂`-smooth globally on `H₁`. -/
theorem hasLipschitzGrad_minimaxReducedObj
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) :
    TauCeti.HasLipschitzGrad (smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
      (minimaxReducedObj L₁ L₂ α) (gradient (minimaxReducedObj L₁ L₂ α)) := by
  refine ⟨smoothnessConstantGamma_nonneg h, fun l ↦ ?_, fun l₁ l₂ ↦ ?_⟩
  · rw [gradient_minimaxReducedObj_eq h hα l]
    exact hasFDerivAt_minimaxReducedObj h hα l
  · exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hasFDerivAt_gradient_minimaxReducedObj h hα x).differentiableAt)
      (fun x _ ↦ by
        rw [TauCeti.fderiv_gradient]
        exact norm_hessianOperator_minimaxReducedObj_le h hα x)
      convex_univ (mem_univ l₂) (mem_univ l₁)

/-- **Lemma 1** (`\label{lem:equiv}`, inequalities `(6)`, `(7)`, `(8)`): combined zeroth-, first-,
and second-order equivalence between the bilevel objective `ℒ` and the reduced minimax penalty
objective `Γ^α` for `2 * ℓ₁₁ / μ₂ < α`. -/
theorem bilevel_minimax_equivalence
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    |bilevelObj L₁ L₂ l - minimaxReducedObj L₁ L₂ α l| ≤ (ℓ₁₀ ^ 2 / (2 * μ₂)) / α ∧
      ‖gradient (bilevelObj L₁ L₂) l - gradient (minimaxReducedObj L₁ L₂ α) l‖ ≤
        hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α ∧
      ‖TauCeti.hessianOperator (minimaxReducedObj L₁ L₂ α) l‖ ≤
        smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ :=
  ⟨abs_bilevelObj_sub_minimaxReducedObj_le h hα l,
    norm_gradient_bilevelObj_sub_minimaxReducedObj_le h hα l,
    norm_hessianOperator_minimaxReducedObj_le h hα l⟩

/-- Condition-number form of **Lemma 1** on nontrivial inner spaces
(`1 ≤ κ`): explicit `O(1 / α)` value and hypergradient bounds and `O(κ³)` Hessian operator bound. -/
theorem bilevel_minimax_equivalence_condNum [Nontrivial H₂]
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    |bilevelObj L₁ L₂ l - minimaxReducedObj L₁ L₂ α l| ≤ (ℓ₁₀ ^ 2 / (2 * μ₂)) / α ∧
      ‖gradient (bilevelObj L₁ L₂) l - gradient (minimaxReducedObj L₁ L₂ α) l‖ ≤
        (4 * lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ^ 3) / α ∧
      ‖TauCeti.hessianOperator (minimaxReducedObj L₁ L₂ α) l‖ ≤
        16 * lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ^ 3 := by
  have hαpos : 0 < α :=
    (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt (lt_of_two_mul_div_lt h.hℓ₁₁ h.hμ₂ hα)
  have h1 : 1 ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := one_le_condNum h
  have hsq : (1 + condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 2 ≤ (2 * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hgap : hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ≤
      4 * lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ^ 3 :=
    (hypergradGapConst_le_condNum h).trans ((mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (lipMax_nonneg h) (condNum_nonneg h))).trans_eq (by ring))
  exact ⟨abs_bilevelObj_sub_minimaxReducedObj_le h hα l,
    (norm_gradient_bilevelObj_sub_minimaxReducedObj_le h hα l).trans
      (div_le_div_of_nonneg_right hgap hαpos.le),
    norm_hessianOperator_minimaxReducedObj_le_condNum_cube h hα l⟩

end SmoothnessGamma

end Papers.arxiv_2406_19976
