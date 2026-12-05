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

public import Papers.arxiv_2406_19976.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.Minimax.DanskinEnvelope
import PaperLib.Optimization.Nonconvex.WeaklyConvex

/-!
# Minimax Penalty Properties, Approximation Bounds, and Argmin Lipschitz Continuity

Slice smoothness, strong concavity/convexity of the minimax penalty `ℒ^α`, existence,
uniqueness, and first-order stationarity of `w_*(λ)` and `w_*^α(λ)`, penalty approximation
error bounds, and Lipschitz continuity of both optimal response maps.

## Main declarations

* Slice smoothness and partial gradients:
  `Papers.arxiv_2406_19976.hasLipschitzGrad_L₁_snd`,
  `Papers.arxiv_2406_19976.hasLipschitzGrad_L₁_fst`,
  `Papers.arxiv_2406_19976.hasLipschitzGrad_L₂_snd`,
  `Papers.arxiv_2406_19976.hasLipschitzGrad_L₂_fst`,
  `Papers.arxiv_2406_19976.norm_gradSnd_L₁_le`,
  `Papers.arxiv_2406_19976.gradFst_minimaxPenalty`,
  `Papers.arxiv_2406_19976.gradSnd_minimaxPenalty`,
  `Papers.arxiv_2406_19976.gradSnd_minimaxPenalty_u`.
* Minimax curvature:
  `Papers.arxiv_2406_19976.strongConcaveOn_minimaxPenalty_u`,
  `Papers.arxiv_2406_19976.strongConvexOn_add_mul_L₂`,
  `Papers.arxiv_2406_19976.strongConvexOn_minimaxPenalty_w`.
* Saddle and variational optimality:
  `Papers.arxiv_2406_19976.existsUnique_isMinOn_L₂`,
  `Papers.arxiv_2406_19976.isMinOn_lowerOpt_of_assumptions`,
  `Papers.arxiv_2406_19976.gradSnd_L₂_lowerOpt_eq_zero`,
  `Papers.arxiv_2406_19976.lowerOpt_eq_iff_gradSnd_eq_zero`,
  `Papers.arxiv_2406_19976.isMaxOn_minimaxPenalty_lowerOpt`,
  `Papers.arxiv_2406_19976.existsUnique_isMaxOn_minimaxPenalty`,
  `Papers.arxiv_2406_19976.upperEnvelope_eq_sSup_minimaxPenalty`,
  `Papers.arxiv_2406_19976.existsUnique_isMinOn_penalized`,
  `Papers.arxiv_2406_19976.isMinOn_penalizedOpt_of_assumptions`,
  `Papers.arxiv_2406_19976.gradSnd_penalizedOpt_eq_zero`,
  `Papers.arxiv_2406_19976.penalizedOpt_eq_iff_gradSnd_eq_zero`,
  `Papers.arxiv_2406_19976.minimaxReducedObj_eq_sInf_upperEnvelope`,
  `Papers.arxiv_2406_19976.minimaxReducedObj_le_bilevelObj`.
* Approximation and Lipschitz bounds:
  `Papers.arxiv_2406_19976.norm_penalizedOpt_sub_lowerOpt_le`,
  `Papers.arxiv_2406_19976.abs_bilevelObj_sub_minimaxReducedObj_le`,
  `Papers.arxiv_2406_19976.bddBelow_minimaxReducedObj_of_bilevelBoundedBelow`,
  `Papers.arxiv_2406_19976.lipschitz_lowerOpt`,
  `Papers.arxiv_2406_19976.lipschitz_penalizedOpt`.

## Source correspondence

From `acl_latex.tex` (`arXiv:2406.19976v1`):

* Minimax saddle definitions `\label{P:minimax:u}` (`acl_latex.tex:336-341`):
  `isMaxOn_minimaxPenalty_lowerOpt`, `existsUnique_isMaxOn_minimaxPenalty`,
  `upperEnvelope_eq_sSup_minimaxPenalty`, `existsUnique_isMinOn_penalized`,
  `isMinOn_penalizedOpt_of_assumptions`, `minimaxReducedObj_eq_sInf_upperEnvelope`.
* Lemma `\label{lem: smoothness_minmax_prob}` (`acl_latex.tex:731-738`):
  `strongConcaveOn_minimaxPenalty_u`, `strongConvexOn_minimaxPenalty_w`.
* Lemma `\label{lem:y:ast}` (`acl_latex.tex:744-750`):
  `norm_penalizedOpt_sub_lowerOpt_le`.
* Lemma `\label{lem:equiv}`, inequality `\eqref{inequ:zero:dif}` (`acl_latex.tex:351-354`):
  `abs_bilevelObj_sub_minimaxReducedObj_le`.
* Lemma `\label{lem:appendix:zy}` (`acl_latex.tex:752-759`):
  `lipschitz_lowerOpt`, `lipschitz_penalizedOpt`.

## Formalization Notes

* Lemma `\label{lem:y:ast}` omits a positivity/uniqueness condition on `α`; the bound holds for
  any `α > 0` admitting a global minimizer (`norm_sub_lowerOpt_le_of_isMinOn`) and unconditionally
  for `α > 2 * ℓ₁₁ / μ₂` (`norm_penalizedOpt_sub_lowerOpt_le`).
* Lemma `\label{lem:appendix:zy}` uses `1 ≤ κ` in part (ii), which holds whenever `H₂` is
  nontrivial (`one_le_condNum`); in a subsingleton `H₂` both argmins coincide and the Lipschitz
  bound holds trivially with constant `3 * κ ≥ 0`.
-/

noncomputable section

public section

namespace Papers.arxiv_2406_19976

open PaperLib.Optimization Optimization Set
open scoped RealInnerProductSpace

section SliceSmoothnessAndGradients

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Under `ScaleBiOAssumptions`, `L₁ l` has `ℓ₁₁`-Lipschitz gradient `gradSnd L₁ l` in `w`. -/
theorem hasLipschitzGrad_L₁_snd {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    TauCeti.HasLipschitzGrad ℓ₁₁ (L₁ l) (gradSnd L₁ l) :=
  hasLipschitzGrad_snd_of_prodEval h.L₁_lipGrad l

/-- Under `ScaleBiOAssumptions`, `L₁ · w` has `ℓ₁₁`-Lipschitz gradient `gradFst L₁ · w` in `λ`. -/
theorem hasLipschitzGrad_L₁_fst {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (w : H₂) :
    TauCeti.HasLipschitzGrad ℓ₁₁ (fun l ↦ L₁ l w) (fun l ↦ gradFst L₁ l w) :=
  hasLipschitzGrad_fst_of_prodEval h.L₁_lipGrad w

/-- Under `ScaleBiOAssumptions`, `L₂ l` has `ℓ₂₁`-Lipschitz gradient `gradSnd L₂ l` in `w`. -/
theorem hasLipschitzGrad_L₂_snd {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    TauCeti.HasLipschitzGrad ℓ₂₁ (L₂ l) (gradSnd L₂ l) :=
  hasLipschitzGrad_snd_of_prodEval h.L₂_lipGrad l

/-- Under `ScaleBiOAssumptions`, `L₂ · w` has `ℓ₂₁`-Lipschitz gradient `gradFst L₂ · w` in `λ`. -/
theorem hasLipschitzGrad_L₂_fst {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (w : H₂) :
    TauCeti.HasLipschitzGrad ℓ₂₁ (fun l ↦ L₂ l w) (fun l ↦ gradFst L₂ l w) :=
  hasLipschitzGrad_fst_of_prodEval h.L₂_lipGrad w

/-- Uniform gradient bound `‖gradSnd L₁ l w‖ ≤ ℓ₁₀` from `ℓ₁₀`-Lipschitz continuity of `L₁` in `w`.
-/
theorem norm_gradSnd_L₁_le {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    ‖gradSnd L₁ l w‖ ≤ ℓ₁₀ := by
  set g : H₂ := gradSnd L₁ l w
  by_contra! hlt
  have hgpos : 0 < ‖g‖ := h.hℓ₁₀.trans_lt hlt
  set δ : ℝ := ‖g‖ - ℓ₁₀
  have hδpos : 0 < δ := sub_pos.2 hlt
  have hden_pos : 0 < (ℓ₁₁ + 1) * ‖g‖ := mul_pos (by linarith [h.hℓ₁₁]) hgpos
  set t : ℝ := δ / ((ℓ₁₁ + 1) * ‖g‖)
  have htpos : 0 < t := div_pos hδpos hden_pos
  have hlow := (hasLipschitzGrad_L₁_snd h l).neg.apply_le_add_inner_add_div_norm_sq w (w + t • g)
  simp only [Pi.neg_apply, add_sub_cancel_left, inner_neg_left, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg htpos.le, mul_pow] at hlow
  have hinner : ⟪gradSnd L₁ l w, g⟫ = ‖g‖ ^ 2 := by
    change ⟪g, g⟫ = ‖g‖ ^ 2
    exact real_inner_self_eq_norm_sq g
  rw [hinner] at hlow
  have hlip : L₁ l (w + t • g) - L₁ l w ≤ ℓ₁₀ * (t * ‖g‖) := by
    have habs := (le_abs_self _).trans (h.L₁_lipschitz_w l (w + t • g) w)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le] at habs
    exact habs
  have hstep : ℓ₁₁ / 2 * (t ^ 2 * ‖g‖ ^ 2) < t * (δ * ‖g‖) := by
    have htl : (ℓ₁₁ + 1) * t * ‖g‖ = δ := by
      calc (ℓ₁₁ + 1) * t * ‖g‖
          = ((ℓ₁₁ + 1) * ‖g‖) * (δ / ((ℓ₁₁ + 1) * ‖g‖)) := by ring
        _ = δ := mul_div_cancel₀ δ hden_pos.ne'
    have hlt1 : ℓ₁₁ / 2 * ‖g‖ < (ℓ₁₁ + 1) * ‖g‖ := by
      nlinarith [h.hℓ₁₁]
    have hlt2 : ℓ₁₁ / 2 * t * ‖g‖ < δ := by
      have hmul := mul_lt_mul_of_pos_right hlt1 htpos
      have heq1 : ℓ₁₁ / 2 * ‖g‖ * t = ℓ₁₁ / 2 * t * ‖g‖ := by ring
      have heq2 : (ℓ₁₁ + 1) * ‖g‖ * t = (ℓ₁₁ + 1) * t * ‖g‖ := by ring
      linarith
    have hmul2 := mul_lt_mul_of_pos_right hlt2 (mul_pos htpos hgpos)
    calc ℓ₁₁ / 2 * (t ^ 2 * ‖g‖ ^ 2)
        = (ℓ₁₁ / 2 * t * ‖g‖) * (t * ‖g‖) := by ring
      _ < δ * (t * ‖g‖) := hmul2
      _ = t * (δ * ‖g‖) := by ring
  have hcomb : t * (δ * ‖g‖) + t * (ℓ₁₀ * ‖g‖) = t * ‖g‖ ^ 2 := by
    dsimp only [δ]
    ring
  linarith

/-- Fréchet derivative of `minimaxPenalty L₁ L₂ α · w u` with respect to `λ`. -/
theorem hasFDerivAt_minimaxPenalty_l {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (α : ℝ) (l : H₁) (w u : H₂) :
    HasFDerivAt (fun l' ↦ minimaxPenalty L₁ L₂ α l' w u)
      (innerSL ℝ (gradFst L₁ l w + α • (gradFst L₂ l w - gradFst L₂ l u))) l := by
  have h1 := (hasLipschitzGrad_L₁_fst h w).hasFDerivAt l
  have h2w := (hasLipschitzGrad_L₂_fst h w).hasFDerivAt l
  have h2u := (hasLipschitzGrad_L₂_fst h u).hasFDerivAt l
  have hcomb := h1.add ((h2w.sub h2u).const_mul α)
  refine (hcomb.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun l' ↦ ?_)
  · ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, sub_apply, smul_eq_mul,
      innerSL_apply_apply, inner_add_left, real_inner_smul_left, inner_sub_left]
  · simp only [Pi.add_apply, Pi.sub_apply, minimaxPenalty_def]

/-- Partial gradient `gradFst` of `minimaxPenalty` with respect to `λ`. -/
theorem gradFst_minimaxPenalty {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (α : ℝ) (l : H₁) (w u : H₂) :
    gradFst (fun l' w' ↦ minimaxPenalty L₁ L₂ α l' w' u) l w =
      gradFst L₁ l w + α • (gradFst L₂ l w - gradFst L₂ l u) := by
  rw [gradFst_def]
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_minimaxPenalty_l h α l w u)).gradient

/-- Fréchet derivative of `minimaxPenalty L₁ L₂ α l · u` with respect to `w`. -/
theorem hasFDerivAt_minimaxPenalty_w {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (α : ℝ) (l : H₁) (w u : H₂) :
    HasFDerivAt (fun w' ↦ minimaxPenalty L₁ L₂ α l w' u)
      (innerSL ℝ (gradSnd L₁ l w + α • gradSnd L₂ l w)) w := by
  have h1 := (hasLipschitzGrad_L₁_snd h l).hasFDerivAt w
  have h2 := ((hasLipschitzGrad_L₂_snd h l).hasFDerivAt w).sub_const (L₂ l u) |>.const_mul α
  have hcomb := h1.add h2
  refine (hcomb.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' ↦ ?_)
  · ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left]
  · simp only [Pi.add_apply, minimaxPenalty_def]

/-- Partial gradient `gradSnd` of `minimaxPenalty` with respect to `w`. -/
theorem gradSnd_minimaxPenalty {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (α : ℝ) (l : H₁) (w u : H₂) :
    gradSnd (fun l' w' ↦ minimaxPenalty L₁ L₂ α l' w' u) l w =
      gradSnd L₁ l w + α • gradSnd L₂ l w := by
  rw [gradSnd_def]
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_minimaxPenalty_w h α l w u)).gradient

/-- Fréchet derivative of `minimaxPenalty L₁ L₂ α l w` with respect to `u`. -/
theorem hasFDerivAt_minimaxPenalty_u {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (α : ℝ) (l : H₁) (w u : H₂) :
    HasFDerivAt (minimaxPenalty L₁ L₂ α l w) (innerSL ℝ (-(α • gradSnd L₂ l u))) u := by
  have h2 := ((hasLipschitzGrad_L₂_snd h l).hasFDerivAt u).const_sub (L₂ l w) |>.const_mul α
  have hcomb := h2.const_add (L₁ l w)
  have hfun : (fun u' ↦ L₁ l w + α * (L₂ l w - L₂ l u')) = minimaxPenalty L₁ L₂ α l w := by
    ext u'
    exact (minimaxPenalty_def L₁ L₂ α l w u').symm
  rw [hfun] at hcomb
  refine hcomb.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply,
    inner_neg_left, real_inner_smul_left]
  ring

/-- Partial gradient of `minimaxPenalty L₁ L₂ α l w` with respect to `u`. -/
theorem gradSnd_minimaxPenalty_u {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (α : ℝ) (l : H₁) (w u : H₂) :
    gradSnd (minimaxPenalty L₁ L₂ α l) w u = -(α • gradSnd L₂ l u) := by
  rw [gradSnd_def]
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_minimaxPenalty_u h α l w u)).gradient

/-- Fréchet derivative of `upperEnvelope L₁ L₂ α l` with respect to `w`. -/
theorem hasFDerivAt_upperEnvelope_w {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (α : ℝ) (l : H₁) (w : H₂) :
    HasFDerivAt (upperEnvelope L₁ L₂ α l) (innerSL ℝ (gradSnd L₁ l w + α • gradSnd L₂ l w)) w := by
  have hfun : (fun w' ↦ minimaxPenalty L₁ L₂ α l w' (lowerOpt L₂ l)) =
      upperEnvelope L₁ L₂ α l := by
    ext w'
    rw [upperEnvelope_def, minimaxPenalty_def]
  simpa only [hfun] using hasFDerivAt_minimaxPenalty_w h α l w (lowerOpt L₂ l)

/-- For `0 ≤ α`, `w ↦ L₁ l w + α * L₂ l w` has `(ℓ₁₁ + α * ℓ₂₁)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_add_mul_L₂ {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 0 ≤ α) (l : H₁) :
    TauCeti.HasLipschitzGrad (ℓ₁₁ + α * ℓ₂₁) (fun w ↦ L₁ l w + α * L₂ l w)
      (fun w ↦ gradSnd L₁ l w + α • gradSnd L₂ l w) := by
  have h1 := hasLipschitzGrad_L₁_snd h l
  have h2 := hasLipschitzGrad_L₂_snd h l
  refine ⟨add_nonneg h.hℓ₁₁ (mul_nonneg hα h.hℓ₂₁), fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hfd := (h1.hasFDerivAt w).add ((h2.hasFDerivAt w).const_mul α)
    refine hfd.congr_fderiv ?_
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left]
  · have hsplit : (gradSnd L₁ l w₁ + α • gradSnd L₂ l w₁) -
        (gradSnd L₁ l w₂ + α • gradSnd L₂ l w₂) =
        (gradSnd L₁ l w₁ - gradSnd L₁ l w₂) + α • (gradSnd L₂ l w₁ - gradSnd L₂ l w₂) := by
      rw [smul_sub]
      abel
    have htri : ‖(gradSnd L₁ l w₁ + α • gradSnd L₂ l w₁) -
          (gradSnd L₁ l w₂ + α • gradSnd L₂ l w₂)‖ ≤
        ‖gradSnd L₁ l w₁ - gradSnd L₁ l w₂‖ +
          ‖α • (gradSnd L₂ l w₁ - gradSnd L₂ l w₂)‖ :=
      hsplit ▸ norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hα] at htri
    have hl1 := h1.lipschitz w₁ w₂
    have hl2 := mul_le_mul_of_nonneg_left (h2.lipschitz w₁ w₂) hα
    nlinarith

end SliceSmoothnessAndGradients

section Lemma2SmoothnessMinimax

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- For `0 ≤ α`, `minimaxPenalty L₁ L₂ α l w` is `(μ₂ * α)`-strongly concave on `Set.univ` in `u`.
-/
theorem strongConcaveOn_minimaxPenalty_u {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 0 ≤ α)
    (l : H₁) (w : H₂) :
    StrongConcaveOn Set.univ (μ₂ * α) (fun u ↦ minimaxPenalty L₁ L₂ α l w u) := by
  refine Optimization.strongConcaveOn_iff_strongConvexOn_neg.2 ?_
  rw [strongConvexOn_iff_convex]
  have hL₂ : ConvexOn ℝ Set.univ (fun u ↦ L₂ l u - μ₂ / 2 * ‖u‖ ^ 2) :=
    strongConvexOn_iff_convex.1 (h.L₂_strongConvex l)
  have hscaled := (hL₂.smul hα).add (convexOn_const (-(L₁ l w + α * L₂ l w)) convex_univ)
  refine hscaled.congr fun u _ ↦ ?_
  simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul, minimaxPenalty_def]
  ring

/-- For `0 ≤ α`, `w ↦ L₁ l w + α * L₂ l w` is `(α * μ₂ - ℓ₁₁)`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_add_mul_L₂ {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 0 ≤ α) (l : H₁) :
    StrongConvexOn Set.univ (α * μ₂ - ℓ₁₁) (fun w ↦ L₁ l w + α * L₂ l w) := by
  have h1 : PaperLib.Optimization.IsLipschitzGradOn ℓ₁₁ (L₁ l) (gradSnd L₁ l) Set.univ :=
    PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2
      (hasLipschitzGrad_L₁_snd h l)
  have hsc1 : StrongConvexOn Set.univ (-ℓ₁₁) (L₁ l) :=
    (h1.isWeaklyConvexOn convex_univ).strongConvexOn_neg
  have hconv1 : ConvexOn ℝ Set.univ (fun w ↦ L₁ l w - (-ℓ₁₁) / 2 * ‖w‖ ^ 2) :=
    strongConvexOn_iff_convex.1 hsc1
  have hconv2 : ConvexOn ℝ Set.univ (fun w ↦ α * (L₂ l w - μ₂ / 2 * ‖w‖ ^ 2)) :=
    (strongConvexOn_iff_convex.1 (h.L₂_strongConvex l)).smul hα
  rw [strongConvexOn_iff_convex]
  refine (hconv1.add hconv2).congr fun w _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- For `α > 2 * ℓ₁₁ / μ₂`, `w ↦ minimaxPenalty L₁ L₂ α l w u` is `(μ₂ * α / 2)`-strongly convex
on `Set.univ`. -/
theorem strongConvexOn_minimaxPenalty_w {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l : H₁) (u : H₂) :
    StrongConvexOn Set.univ (μ₂ * α / 2) (fun w ↦ minimaxPenalty L₁ L₂ α l w u) := by
  have hα0 : 0 ≤ α := (div_nonneg (mul_nonneg zero_le_two h.hℓ₁₁) h.hμ₂.le).trans hα.le
  have hmod_le : μ₂ * α / 2 ≤ α * μ₂ - ℓ₁₁ := by
    have hmul : 2 * ℓ₁₁ < α * μ₂ := (div_lt_iff₀ h.hμ₂).1 hα
    linarith
  have hsc : StrongConvexOn Set.univ (α * μ₂ - ℓ₁₁) (fun w ↦ minimaxPenalty L₁ L₂ α l w u) := by
    rw [strongConvexOn_iff_convex]
    have hbase := (strongConvexOn_iff_convex.1 (strongConvexOn_add_mul_L₂ h hα0 l)).add
      (convexOn_const (-(α * L₂ l u)) convex_univ)
    refine hbase.congr fun w _ ↦ ?_
    simp only [Pi.add_apply, minimaxPenalty_def]
    ring
  exact hsc.mono hmod_le

/-- For `α > 2 * ℓ₁₁ / μ₂`, `upperEnvelope L₁ L₂ α l` is `(μ₂ * α / 2)`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_upperEnvelope {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l : H₁) :
    StrongConvexOn Set.univ (μ₂ * α / 2) (upperEnvelope L₁ L₂ α l) := by
  have hfun : (fun w ↦ minimaxPenalty L₁ L₂ α l w (lowerOpt L₂ l)) = upperEnvelope L₁ L₂ α l := by
    ext w
    rw [upperEnvelope_def, minimaxPenalty_def]
  simpa only [hfun] using strongConvexOn_minimaxPenalty_w h hα l (lowerOpt L₂ l)

end Lemma2SmoothnessMinimax

section MinimaxOptimality

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma existsUnique_isMinOn_univ_of_strongConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {μ : ℝ} (hcont : Continuous f) (hf : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) : ∃! w : E, IsMinOn f Set.univ w := by
  have hex := Optimization.existsUnique_isMaxOn_of_strongConcaveOn
    (Set.univ_nonempty (α := E)) isClosed_univ hcont.neg.continuousOn
    (Optimization.strongConcaveOn_iff_strongConvexOn_neg.2 (by rwa [neg_neg])) hμ
  obtain ⟨w, ⟨_, hw⟩, huniq⟩ := hex
  refine ⟨w, fun v hv ↦ neg_le_neg_iff.1 (hw hv), fun v hv ↦ ?_⟩
  exact huniq v ⟨Set.mem_univ v, fun z hz ↦ neg_le_neg_iff.2 (hv hz)⟩

private lemma div_lt_of_two_mul_div_lt {ℓ₁₁ μ₂ α : ℝ} (hℓ₁₁ : 0 ≤ ℓ₁₁) (hμ₂ : 0 < μ₂)
    (hα : 2 * ℓ₁₁ / μ₂ < α) : ℓ₁₁ / μ₂ < α := by
  have hle : ℓ₁₁ / μ₂ ≤ 2 * ℓ₁₁ / μ₂ := div_le_div_of_nonneg_right (by linarith) hμ₂.le
  exact hle.trans_lt hα

/-- Existence and uniqueness of the global minimizer of `L₂ l` under `ScaleBiOAssumptions`. -/
theorem existsUnique_isMinOn_L₂ {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    ∃! w : H₂, IsMinOn (L₂ l) Set.univ w :=
  existsUnique_isMinOn_univ_of_strongConvexOn
    (hasLipschitzGrad_L₂_snd h l).continuous (h.L₂_strongConvex l) h.hμ₂

/-- Under `ScaleBiOAssumptions`, `lowerOpt L₂ l` globally minimizes `L₂ l`. -/
theorem isMinOn_lowerOpt_of_assumptions {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    IsMinOn (L₂ l) Set.univ (lowerOpt L₂ l) :=
  isMinOn_lowerOpt (existsUnique_isMinOn_L₂ h l)

/-- First-order optimality condition `gradSnd L₂ l (lowerOpt L₂ l) = 0`. -/
theorem gradSnd_L₂_lowerOpt_eq_zero {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    gradSnd L₂ l (lowerOpt L₂ l) = 0 :=
  (hasLipschitzGrad_L₂_snd h l).grad_eq_zero_of_isMin (isMinOn_lowerOpt_of_assumptions h l)

/-- Stationarity characterization `lowerOpt L₂ l = w ↔ gradSnd L₂ l w = 0`. -/
theorem lowerOpt_eq_iff_gradSnd_eq_zero {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    lowerOpt L₂ l = w ↔ gradSnd L₂ l w = 0 := by
  constructor
  · rintro rfl
    exact gradSnd_L₂_lowerOpt_eq_zero h l
  · intro hw
    have hmin : IsMinOn (L₂ l) Set.univ w := by
      intro v _
      change L₂ l w ≤ L₂ l v
      have hle := (h.L₂_strongConvex l).add_inner_add_half_le_of_hasFDerivAt
        ((hasLipschitzGrad_L₂_snd h l).hasFDerivAt w) v
      rw [hw, inner_zero_left, add_zero] at hle
      have hnn : 0 ≤ μ₂ / 2 * ‖v - w‖ ^ 2 := mul_nonneg (half_pos h.hμ₂).le (sq_nonneg _)
      linarith
    exact lowerOpt_eq_of_isMinOn (existsUnique_isMinOn_L₂ h l) hmin

/-- For `0 ≤ α`, `lowerOpt L₂ l` globally maximizes `u ↦ minimaxPenalty L₁ L₂ α l w u`. -/
theorem isMaxOn_minimaxPenalty_lowerOpt {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 0 ≤ α)
    (l : H₁) (w : H₂) :
    IsMaxOn (minimaxPenalty L₁ L₂ α l w) Set.univ (lowerOpt L₂ l) := by
  intro u _
  change minimaxPenalty L₁ L₂ α l w u ≤ minimaxPenalty L₁ L₂ α l w (lowerOpt L₂ l)
  simp only [minimaxPenalty_def]
  have hmin : L₂ l (lowerOpt L₂ l) ≤ L₂ l u :=
    isMinOn_lowerOpt_of_assumptions h l (Set.mem_univ u)
  nlinarith

/-- For `0 < α`, `u ↦ minimaxPenalty L₁ L₂ α l w u` admits a unique global maximizer. -/
theorem existsUnique_isMaxOn_minimaxPenalty {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 0 < α)
    (l : H₁) (w : H₂) :
    ∃! u : H₂, IsMaxOn (minimaxPenalty L₁ L₂ α l w) Set.univ u := by
  refine ⟨lowerOpt L₂ l, isMaxOn_minimaxPenalty_lowerOpt h hα.le l w, fun u hu ↦ ?_⟩
  have hgrow := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    (strongConcaveOn_minimaxPenalty_u h hα.le l w)
    (isMaxOn_minimaxPenalty_lowerOpt h hα.le l w) (Set.mem_univ _) (Set.mem_univ u)
  have hle : minimaxPenalty L₁ L₂ α l w (lowerOpt L₂ l) ≤ minimaxPenalty L₁ L₂ α l w u :=
    hu (Set.mem_univ _)
  have hpos : 0 < μ₂ * α / 2 := half_pos (mul_pos h.hμ₂ hα)
  have hsq : ‖u - lowerOpt L₂ l‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖u - lowerOpt L₂ l‖ = 0 := by nlinarith [norm_nonneg (u - lowerOpt L₂ l)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

/-- For `0 ≤ α`, `upperEnvelope L₁ L₂ α l w` equals the supremum of `minimaxPenalty` over `u`. -/
theorem upperEnvelope_eq_sSup_minimaxPenalty {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 0 ≤ α)
    (l : H₁) (w : H₂) :
    upperEnvelope L₁ L₂ α l w = sSup ((minimaxPenalty L₁ L₂ α l w) '' Set.univ) := by
  rw [upperEnvelope_def, ← minimaxPenalty_def L₁ L₂ α l w (lowerOpt L₂ l)]
  exact (Optimization.sSup_image_eq_of_isMaxOn (Set.mem_univ (lowerOpt L₂ l))
    (isMaxOn_minimaxPenalty_lowerOpt h hα l w)).symm

/-- For `α > ℓ₁₁ / μ₂`, the penalized inner objective `w ↦ L₁ l w + α * L₂ l w` admits a unique
global minimizer on `Set.univ`. -/
theorem existsUnique_isMinOn_penalized {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : ℓ₁₁ / μ₂ < α)
    (l : H₁) :
    ∃! w : H₂, IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ w := by
  have hα0 : 0 ≤ α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans hα.le
  have hpos : 0 < α * μ₂ - ℓ₁₁ := sub_pos.2 ((div_lt_iff₀ h.hμ₂).1 hα)
  exact existsUnique_isMinOn_univ_of_strongConvexOn
    (hasLipschitzGrad_add_mul_L₂ h hα0 l).continuous
    (strongConvexOn_add_mul_L₂ h hα0 l) hpos

/-- For `α > ℓ₁₁ / μ₂`, `penalizedOpt L₁ L₂ α l` globally minimizes `upperEnvelope L₁ L₂ α l`. -/
theorem isMinOn_penalizedOpt_of_assumptions {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : ℓ₁₁ / μ₂ < α)
    (l : H₁) :
    IsMinOn (upperEnvelope L₁ L₂ α l) Set.univ (penalizedOpt L₁ L₂ α l) :=
  isMinOn_penalizedOpt_of_existsUnique (existsUnique_isMinOn_penalized h hα l)

/-- First-order optimality condition for `penalizedOpt` when `α > ℓ₁₁ / μ₂`. -/
theorem gradSnd_penalizedOpt_eq_zero {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : ℓ₁₁ / μ₂ < α)
    (l : H₁) :
    gradSnd L₁ l (penalizedOpt L₁ L₂ α l) + α • gradSnd L₂ l (penalizedOpt L₁ L₂ α l) = 0 := by
  have hα0 : 0 ≤ α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans hα.le
  have hmin : IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ (penalizedOpt L₁ L₂ α l) :=
    (isMinOn_add_mul_iff_upperEnvelope L₁ L₂ α l (penalizedOpt L₁ L₂ α l)).2
      (isMinOn_penalizedOpt_of_assumptions h hα l)
  exact (hasLipschitzGrad_add_mul_L₂ h hα0 l).grad_eq_zero_of_isMin hmin

/-- Stationarity characterization
`penalizedOpt L₁ L₂ α l = w ↔ gradSnd L₁ l w + α • gradSnd L₂ l w = 0` for `α > ℓ₁₁ / μ₂`. -/
theorem penalizedOpt_eq_iff_gradSnd_eq_zero {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : ℓ₁₁ / μ₂ < α)
    (l : H₁) (w : H₂) :
    penalizedOpt L₁ L₂ α l = w ↔ gradSnd L₁ l w + α • gradSnd L₂ l w = 0 := by
  constructor
  · rintro rfl
    exact gradSnd_penalizedOpt_eq_zero h hα l
  · intro hw
    have hα0 : 0 ≤ α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans hα.le
    have hpos : 0 < α * μ₂ - ℓ₁₁ := sub_pos.2 ((div_lt_iff₀ h.hμ₂).1 hα)
    have hmin : IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ w := by
      intro v _
      change L₁ l w + α * L₂ l w ≤ L₁ l v + α * L₂ l v
      have hle := (strongConvexOn_add_mul_L₂ h hα0 l).add_inner_add_half_le_of_hasFDerivAt
        (g := fun z ↦ gradSnd L₁ l z + α • gradSnd L₂ l z)
        ((hasLipschitzGrad_add_mul_L₂ h hα0 l).hasFDerivAt w) v
      rw [hw, inner_zero_left, add_zero] at hle
      have hnn : 0 ≤ (α * μ₂ - ℓ₁₁) / 2 * ‖v - w‖ ^ 2 :=
        mul_nonneg (half_pos hpos).le (sq_nonneg _)
      linarith
    exact penalizedOpt_eq_of_isMinOn (existsUnique_isMinOn_penalized h hα l)
      ((isMinOn_add_mul_iff_upperEnvelope L₁ L₂ α l w).1 hmin)

/-- For `α > ℓ₁₁ / μ₂`, `minimaxReducedObj L₁ L₂ α l` equals the infimum of `upperEnvelope` over
`w`. -/
theorem minimaxReducedObj_eq_sInf_upperEnvelope {L₁ L₂ : H₁ → H₂ → ℝ}
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : ℓ₁₁ / μ₂ < α) (l : H₁) :
    minimaxReducedObj L₁ L₂ α l = sInf ((upperEnvelope L₁ L₂ α l) '' Set.univ) := by
  rw [minimaxReducedObj_def]
  have hleast : IsLeast ((upperEnvelope L₁ L₂ α l) '' Set.univ)
      (upperEnvelope L₁ L₂ α l (penalizedOpt L₁ L₂ α l)) :=
    ⟨⟨penalizedOpt L₁ L₂ α l, Set.mem_univ _, rfl⟩, by
      rintro _ ⟨v, hv, rfl⟩
      exact isMinOn_penalizedOpt_of_assumptions h hα l hv⟩
  exact hleast.csInf_eq.symm

/-- For `α > ℓ₁₁ / μ₂`, the reduced minimax objective never exceeds the bilevel objective:
`Γ^α(λ) ≤ ℒ(λ)`. -/
theorem minimaxReducedObj_le_bilevelObj {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : ℓ₁₁ / μ₂ < α)
    (l : H₁) :
    minimaxReducedObj L₁ L₂ α l ≤ bilevelObj L₁ L₂ l := by
  have hle := isMinOn_penalizedOpt_of_assumptions h hα l (Set.mem_univ (lowerOpt L₂ l))
  rw [← minimaxReducedObj_def] at hle
  refine hle.trans_eq ?_
  simp only [upperEnvelope_def, bilevelObj_def, sub_self, mul_zero, add_zero]

end MinimaxOptimality

section Lemma4AndValueGap

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Distance bound `‖w - w_*(λ)‖ ≤ (ℓ₁₀ / μ₂) / α` for any `α > 0` and any global minimizer `w`
of `v ↦ L₁ λ v + α * L₂ λ v`. -/
theorem norm_sub_lowerOpt_le_of_isMinOn {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 0 < α)
    {l : H₁} {w : H₂} (hw : IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ w) :
    ‖w - lowerOpt L₂ l‖ ≤ (ℓ₁₀ / μ₂) / α := by
  have hstat : gradSnd L₁ l w + α • gradSnd L₂ l w = 0 :=
    (hasLipschitzGrad_add_mul_L₂ h hα.le l).grad_eq_zero_of_isMin hw
  have hstat_neg : α • gradSnd L₂ l w = -gradSnd L₁ l w := eq_neg_of_add_eq_zero_right hstat
  have hnorm_grad₂ : α * ‖gradSnd L₂ l w‖ ≤ ℓ₁₀ := by
    have heq : ‖α • gradSnd L₂ l w‖ = ‖gradSnd L₁ l w‖ := by
      rw [hstat_neg, norm_neg]
    rw [norm_smul, Real.norm_of_nonneg hα.le] at heq
    exact heq.le.trans (norm_gradSnd_L₁_le h l w)
  have hcoerc := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn
    (h.L₂_strongConvex l) (hasLipschitzGrad_L₂_snd h l).hasFDerivAt w (lowerOpt L₂ l)
  rw [gradSnd_L₂_lowerOpt_eq_zero h l, sub_zero] at hcoerc
  have hmul : (α * μ₂) * ‖w - lowerOpt L₂ l‖ ≤ ℓ₁₀ := by
    calc (α * μ₂) * ‖w - lowerOpt L₂ l‖
        = α * (μ₂ * ‖w - lowerOpt L₂ l‖) := by ring
      _ ≤ α * ‖gradSnd L₂ l w‖ := mul_le_mul_of_nonneg_left hcoerc hα.le
      _ ≤ ℓ₁₀ := hnorm_grad₂
  rw [le_div_iff₀ hα, le_div_iff₀ h.hμ₂]
  linarith [hmul]

/-- Distance bound `‖w_*^α(λ) - w_*(λ)‖ ≤ (ℓ₁₀ / μ₂) / α` whenever `α > 0` and the penalized
inner problem admits a unique global minimizer. -/
theorem norm_penalizedOpt_sub_lowerOpt_le_of_existsUnique
    {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 0 < α) {l : H₁}
    (hex : ∃! w : H₂, IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ w) :
    ‖penalizedOpt L₁ L₂ α l - lowerOpt L₂ l‖ ≤ (ℓ₁₀ / μ₂) / α := by
  have hmin : IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ (penalizedOpt L₁ L₂ α l) :=
    (isMinOn_add_mul_iff_upperEnvelope L₁ L₂ α l (penalizedOpt L₁ L₂ α l)).2
      (isMinOn_penalizedOpt_of_existsUnique hex)
  exact norm_sub_lowerOpt_le_of_isMinOn h hα hmin

/-- Distance bound `‖w_*^α(λ) - w_*(λ)‖ ≤ (ℓ₁₀ / μ₂) / α` for `α > 2 * ℓ₁₁ / μ₂`. -/
theorem norm_penalizedOpt_sub_lowerOpt_le {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l : H₁) :
    ‖penalizedOpt L₁ L₂ α l - lowerOpt L₂ l‖ ≤ (ℓ₁₀ / μ₂) / α := by
  have hα' : ℓ₁₁ / μ₂ < α := div_lt_of_two_mul_div_lt h.hℓ₁₁ h.hμ₂ hα
  have hαpos : 0 < α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt hα'
  exact norm_penalizedOpt_sub_lowerOpt_le_of_existsUnique h hαpos
    (existsUnique_isMinOn_penalized h hα' l)

/-- Nonnegativity of `ℒ(λ) - Γ^α(λ)` for `α > ℓ₁₁ / μ₂`. -/
theorem bilevelObj_sub_minimaxReducedObj_nonneg
    {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : ℓ₁₁ / μ₂ < α)
    (l : H₁) :
    0 ≤ bilevelObj L₁ L₂ l - minimaxReducedObj L₁ L₂ α l :=
  sub_nonneg.2 (minimaxReducedObj_le_bilevelObj h hα l)

/-- Sharp one-sided approximation gap `ℒ(λ) - Γ^α(λ) ≤ (ℓ₁₀ ^ 2 / (2 * μ₂)) / α` for
`α > ℓ₁₁ / μ₂`. -/
theorem bilevelObj_sub_minimaxReducedObj_le {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : ℓ₁₁ / μ₂ < α)
    (l : H₁) :
    bilevelObj L₁ L₂ l - minimaxReducedObj L₁ L₂ α l ≤ (ℓ₁₀ ^ 2 / (2 * μ₂)) / α := by
  have hαpos : 0 < α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt hα
  set wstar : H₂ := lowerOpt L₂ l
  set wα : H₂ := penalizedOpt L₁ L₂ α l
  have hdiff_eq : bilevelObj L₁ L₂ l - minimaxReducedObj L₁ L₂ α l =
      (L₁ l wstar - L₁ l wα) - α * (L₂ l wα - L₂ l wstar) := by
    simp only [bilevelObj_def, minimaxReducedObj_def, upperEnvelope_def]
    ring
  have hlip : L₁ l wstar - L₁ l wα ≤ ℓ₁₀ * ‖wα - wstar‖ := by
    rw [norm_sub_rev]
    exact (le_abs_self _).trans (h.L₁_lipschitz_w l wstar wα)
  have hgrow := (h.L₂_strongConvex l).half_mul_norm_sub_sq_le_of_isMin
    (isMinOn_lowerOpt_of_assumptions h l) wα
  have hquad : bilevelObj L₁ L₂ l - minimaxReducedObj L₁ L₂ α l ≤
      ℓ₁₀ * ‖wα - wstar‖ - α * (μ₂ / 2 * ‖wα - wstar‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hgrow hαpos.le
    linarith
  have hden : 0 < 2 * μ₂ * α := mul_pos (mul_pos zero_lt_two h.hμ₂) hαpos
  rw [div_div, le_div_iff₀ hden]
  have hsq : 0 ≤ (ℓ₁₀ - α * μ₂ * ‖wα - wstar‖) ^ 2 := sq_nonneg _
  have hmul_quad := mul_le_mul_of_nonneg_left hquad hden.le
  nlinarith

/-- Zeroth-order value approximation `|ℒ(λ) - Γ^α(λ)| ≤ (ℓ₁₀ ^ 2 / (2 * μ₂)) / α` for
`α > 2 * ℓ₁₁ / μ₂`. -/
theorem abs_bilevelObj_sub_minimaxReducedObj_le
    {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l : H₁) :
    |bilevelObj L₁ L₂ l - minimaxReducedObj L₁ L₂ α l| ≤ (ℓ₁₀ ^ 2 / (2 * μ₂)) / α := by
  have hα' : ℓ₁₁ / μ₂ < α := div_lt_of_two_mul_div_lt h.hℓ₁₁ h.hμ₂ hα
  rw [abs_of_nonneg (bilevelObj_sub_minimaxReducedObj_nonneg h hα' l)]
  exact bilevelObj_sub_minimaxReducedObj_le h hα' l

/-- If the bilevel objective `ℒ` is globally bounded below, then `Γ^α` is also bounded below for
any `α > 2 * ℓ₁₁ / μ₂`. -/
theorem bddBelow_minimaxReducedObj_of_bilevelBoundedBelow
    {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (hbdd : BilevelBoundedBelow L₁ L₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) :
    BddBelow (Set.range (minimaxReducedObj L₁ L₂ α)) := by
  obtain ⟨L_min, hL⟩ := (bilevelBoundedBelow_iff L₁ L₂).1 hbdd
  have hα' : ℓ₁₁ / μ₂ < α := div_lt_of_two_mul_div_lt h.hℓ₁₁ h.hμ₂ hα
  refine ⟨L_min - (ℓ₁₀ ^ 2 / (2 * μ₂)) / α, ?_⟩
  rintro _ ⟨l, rfl⟩
  have hgap := bilevelObj_sub_minimaxReducedObj_le h hα' l
  linarith [hL l]

end Lemma4AndValueGap

section ProdNormHelper

private lemma norm_toLp_sub_toLp_fst {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] (l₁ l₂ : H₁) (w : H₂) :
    ‖WithLp.toLp 2 (l₁, w) - WithLp.toLp 2 (l₂, w)‖ = ‖l₁ - l₂‖ := by
  have hsq : ‖WithLp.toLp 2 (l₁, w) - WithLp.toLp 2 (l₂, w)‖ ^ 2 = ‖l₁ - l₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

end ProdNormHelper

section Lemma5ArgminLipschitz

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Sharper Lipschitz bound `‖w_*(λ₁) - w_*(λ₂)‖ ≤ (ℓ₂₁ / μ₂) * ‖λ₁ - λ₂‖`. -/
theorem norm_lowerOpt_sub_le {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l₁ l₂ : H₁) :
    ‖lowerOpt L₂ l₁ - lowerOpt L₂ l₂‖ ≤ (ℓ₂₁ / μ₂) * ‖l₁ - l₂‖ := by
  set w₁ : H₂ := lowerOpt L₂ l₁
  set w₂ : H₂ := lowerOpt L₂ l₂
  have hcoerc := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn
    (h.L₂_strongConvex l₁) (hasLipschitzGrad_L₂_snd h l₁).hasFDerivAt w₁ w₂
  rw [gradSnd_L₂_lowerOpt_eq_zero h l₁, zero_sub, norm_neg,
    ← sub_zero (gradSnd L₂ l₁ w₂), ← gradSnd_L₂_lowerOpt_eq_zero h l₂] at hcoerc
  have hgrad_lip : ‖gradSnd L₂ l₁ w₂ - gradSnd L₂ l₂ w₂‖ ≤ ℓ₂₁ * ‖l₁ - l₂‖ := by
    have h1 := norm_gradSnd_sub_le_of_hasLipschitzGrad h.L₂_lipGrad l₁ l₂ w₂ w₂
    rwa [norm_toLp_sub_toLp_fst] at h1
  have hmul : μ₂ * ‖w₁ - w₂‖ ≤ ℓ₂₁ * ‖l₁ - l₂‖ := hcoerc.trans hgrad_lip
  rw [div_mul_eq_mul_div, le_div_iff₀' h.hμ₂]
  exact hmul

/-- Lipschitz continuity of `w_*(λ)` with constant `κ = condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂`. -/
theorem lipschitz_lowerOpt {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l₁ l₂ : H₁) :
    ‖lowerOpt L₂ l₁ - lowerOpt L₂ l₂‖ ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ * ‖l₁ - l₂‖ := by
  refine (norm_lowerOpt_sub_le h l₁ l₂).trans ?_
  have hle : ℓ₂₁ / μ₂ ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
    rw [condNum_def]
    exact div_le_div_of_nonneg_right le_lipMax.2.2.1 h.hμ₂.le
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Sharper Lipschitz bound `‖w_*^α(λ₁) - w_*^α(λ₂)‖ ≤ (1 + 2 * (ℓ₂₁ / μ₂)) * ‖λ₁ - λ₂‖` for
`α > 2 * ℓ₁₁ / μ₂`. -/
theorem norm_penalizedOpt_sub_le {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l₁ l₂ : H₁) :
    ‖penalizedOpt L₁ L₂ α l₁ - penalizedOpt L₁ L₂ α l₂‖ ≤
      (1 + 2 * (ℓ₂₁ / μ₂)) * ‖l₁ - l₂‖ := by
  have hα' : ℓ₁₁ / μ₂ < α := div_lt_of_two_mul_div_lt h.hℓ₁₁ h.hμ₂ hα
  have hαpos : 0 < α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt hα'
  set w₁ : H₂ := penalizedOpt L₁ L₂ α l₁
  set w₂ : H₂ := penalizedOpt L₁ L₂ α l₂
  have hsc : StrongConvexOn Set.univ (μ₂ * α / 2) (fun w ↦ L₁ l₁ w + α * L₂ l₁ w) := by
    have hmod_le : μ₂ * α / 2 ≤ α * μ₂ - ℓ₁₁ := by
      have hmul : 2 * ℓ₁₁ < α * μ₂ := (div_lt_iff₀ h.hμ₂).1 hα
      linarith
    exact (strongConvexOn_add_mul_L₂ h hαpos.le l₁).mono hmod_le
  have hcoerc := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hsc
    ((hasLipschitzGrad_add_mul_L₂ h hαpos.le l₁).hasFDerivAt) w₁ w₂
  have hstat1 := gradSnd_penalizedOpt_eq_zero h hα' l₁
  have hstat2 := gradSnd_penalizedOpt_eq_zero h hα' l₂
  change μ₂ * α / 2 * ‖w₁ - w₂‖ ≤
      ‖gradSnd L₁ l₁ w₁ + α • gradSnd L₂ l₁ w₁ - (gradSnd L₁ l₁ w₂ + α • gradSnd L₂ l₁ w₂)‖
    at hcoerc
  rw [hstat1, zero_sub, norm_neg, ← sub_zero (gradSnd L₁ l₁ w₂ + α • gradSnd L₂ l₁ w₂),
    ← hstat2] at hcoerc
  have hsplit : (gradSnd L₁ l₁ w₂ + α • gradSnd L₂ l₁ w₂) -
        (gradSnd L₁ l₂ w₂ + α • gradSnd L₂ l₂ w₂) =
      (gradSnd L₁ l₁ w₂ - gradSnd L₁ l₂ w₂) + α • (gradSnd L₂ l₁ w₂ - gradSnd L₂ l₂ w₂) := by
    rw [smul_sub]
    abel
  have htri : ‖(gradSnd L₁ l₁ w₂ + α • gradSnd L₂ l₁ w₂) -
        (gradSnd L₁ l₂ w₂ + α • gradSnd L₂ l₂ w₂)‖ ≤
      (ℓ₁₁ + α * ℓ₂₁) * ‖l₁ - l₂‖ := by
    rw [hsplit]
    have h1 := norm_gradSnd_sub_le_of_hasLipschitzGrad h.L₁_lipGrad l₁ l₂ w₂ w₂
    have h2 := norm_gradSnd_sub_le_of_hasLipschitzGrad h.L₂_lipGrad l₁ l₂ w₂ w₂
    rw [norm_toLp_sub_toLp_fst] at h1 h2
    have hna := norm_add_le (gradSnd L₁ l₁ w₂ - gradSnd L₁ l₂ w₂)
      (α • (gradSnd L₂ l₁ w₂ - gradSnd L₂ l₂ w₂))
    rw [norm_smul, Real.norm_of_nonneg hαpos.le] at hna
    have hmul2 := mul_le_mul_of_nonneg_left h2 hαpos.le
    linarith
  have hmul : μ₂ * α / 2 * ‖w₁ - w₂‖ ≤ (ℓ₁₁ + α * ℓ₂₁) * ‖l₁ - l₂‖ := hcoerc.trans htri
  have hlt_coeff : 2 * ℓ₁₁ < μ₂ * α := by
    have hmul' := (div_lt_iff₀ h.hμ₂).1 hα
    linarith
  have hcoeff_le : 2 * (ℓ₁₁ + α * ℓ₂₁) ≤ (1 + 2 * (ℓ₂₁ / μ₂)) * (μ₂ * α) := by
    have h1 : 2 * (α * ℓ₂₁) = 2 * (ℓ₂₁ / μ₂) * (μ₂ * α) := by
      field_simp [h.hμ₂.ne']
    linarith
  have hmul2 : (μ₂ * α) * ‖w₁ - w₂‖ ≤ (1 + 2 * (ℓ₂₁ / μ₂)) * (μ₂ * α) * ‖l₁ - l₂‖ := by
    calc (μ₂ * α) * ‖w₁ - w₂‖
        = 2 * (μ₂ * α / 2 * ‖w₁ - w₂‖) := by ring
      _ ≤ 2 * ((ℓ₁₁ + α * ℓ₂₁) * ‖l₁ - l₂‖) := mul_le_mul_of_nonneg_left hmul zero_le_two
      _ = (2 * (ℓ₁₁ + α * ℓ₂₁)) * ‖l₁ - l₂‖ := by ring
      _ ≤ ((1 + 2 * (ℓ₂₁ / μ₂)) * (μ₂ * α)) * ‖l₁ - l₂‖ :=
          mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      _ = (1 + 2 * (ℓ₂₁ / μ₂)) * (μ₂ * α) * ‖l₁ - l₂‖ := by ring
  have hdiv := le_of_mul_le_mul_right (by linarith [hmul2] :
    ‖w₁ - w₂‖ * (μ₂ * α) ≤ ((1 + 2 * (ℓ₂₁ / μ₂)) * ‖l₁ - l₂‖) * (μ₂ * α))
    (mul_pos h.hμ₂ hαpos)
  exact hdiv

/-- Lipschitz continuity of `w_*^α(λ)` with constant `3 * κ = 3 * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂`
for `α > 2 * ℓ₁₁ / μ₂`. -/
theorem lipschitz_penalizedOpt {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l₁ l₂ : H₁) :
    ‖penalizedOpt L₁ L₂ α l₁ - penalizedOpt L₁ L₂ α l₂‖ ≤
      (3 * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) * ‖l₁ - l₂‖ := by
  rcases subsingleton_or_nontrivial H₂ with hsub | hnt
  · rw [Subsingleton.elim (penalizedOpt L₁ L₂ α l₁) (penalizedOpt L₁ L₂ α l₂), sub_self,
      norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (condNum_nonneg h)) (norm_nonneg _)
  · refine (norm_penalizedOpt_sub_le h hα l₁ l₂).trans ?_
    have hone : 1 ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := one_le_condNum h
    have h2 : ℓ₂₁ / μ₂ ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
      rw [condNum_def]
      exact div_le_div_of_nonneg_right le_lipMax.2.2.1 h.hμ₂.le
    have hle : 1 + 2 * (ℓ₂₁ / μ₂) ≤ 3 * condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by linarith
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

end Lemma5ArgminLipschitz

end Papers.arxiv_2406_19976
