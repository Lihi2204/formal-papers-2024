/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Dylan Zhang, Hanning Zhang,
   Xingyuan Pan, Minrui Xu, Jipeng Zhang, Renjie Pi, Xiaoyu Wang, Tong Zhang, "ScaleBiO:
   Scalable Bilevel Optimization for LLM Data Reweighting", arXiv:2406.19976 (v2),
   https://arxiv.org/abs/2406.19976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Minimax.LocalMinimax.SchurHessian
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# ScaleBiO Problem Formulation, Assumptions, and Minimax Penalty Functions

Core definitions for the bilevel optimization problem, softmax data reweighting instantiation,
minimax penalty reformulation, and smoothness/strong-convexity regularity assumptions on real
Hilbert spaces.

## Main declarations

* `Papers.arxiv_2406_19976.prodEval` and product-gradient splitting lemmas using canonical
  `PaperLib.Optimization.gradFst` and `PaperLib.Optimization.gradSnd`.
* `Papers.arxiv_2406_19976.ScaleBiOAssumptions`: twice continuous differentiability and
  Lipschitz continuity of `L₁`, Lipschitz gradient, Lipschitz Hessian, and strong convexity of `L₂`.
* `Papers.arxiv_2406_19976.condNum`, `Papers.arxiv_2406_19976.lipMax`,
  `Papers.arxiv_2406_19976.BilevelBoundedBelow`: condition number, max Lipschitz constant, and
  global lower-boundedness of the bilevel objective.
* `Papers.arxiv_2406_19976.lowerOpt`, `Papers.arxiv_2406_19976.bilevelObj`,
  `Papers.arxiv_2406_19976.minimaxPenalty`, `Papers.arxiv_2406_19976.upperEnvelope`,
  `Papers.arxiv_2406_19976.penalizedOpt`, `Papers.arxiv_2406_19976.minimaxReducedObj`:
  lower-level argmin `w_*(λ)`, bilevel objective `ℒ(λ)`, minimax penalty `ℒ^α(λ, w, u)`,
  upper envelope `Φ^α(λ, w)`, penalized argmin `w_*^α(λ)`, and reduced function `Γ^α(λ)`.
* `Papers.arxiv_2406_19976.dataReweightInnerObj`: reweighted training objective defined via
  canonical `InformationTheory.softmax`.

## Source correspondence

From `acl_latex.tex` (`arXiv:2406.19976v2`):

* Section `\label{sec:prob_form}` (`acl_latex.tex:272-292`): `dataReweightInnerObj` (with
  `InformationTheory.softmax`), simplex normalization and strong convexity/smoothness preservation.
* Problem `\label{P:bilevel}` (`acl_latex.tex:187-190`): `lowerOpt`, `bilevelObj`.
* Minimax reformulation `\label{P:minimax}`, `\label{P:minimax:u}` (`acl_latex.tex:325-341`):
  `minimaxPenalty`, `upperEnvelope`, `penalizedOpt`, `minimaxReducedObj`.
* Assumption `\label{assumpt:v2}` (`acl_latex.tex:343-349`): `ScaleBiOAssumptions`, `condNum`.

## Formalization Notes

Lower-boundedness of `ℒ` (required for `Γ_min^α` in Appendix D) is separated into
`BilevelBoundedBelow` rather than folded into `ScaleBiOAssumptions`.
-/

noncomputable section

public section

namespace InformationTheory

/-- Softmax probability weights `i ↦ exp (x i) / ∑ j, exp (x j)` on a finite index type. -/
def softmax {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (x i) / ∑ j : ι, Real.exp (x j)

/-- Every softmax weight is nonnegative. -/
theorem softmax_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : 0 ≤ softmax x i :=
  div_nonneg (Real.exp_pos (x i)).le (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos (x j)).le)

/-- On any nonempty finite index type, softmax weights sum to `1`. -/
theorem sum_softmax {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∑ i : ι, softmax x i = 1 := by
  simp only [softmax, ← Finset.sum_div]
  have hpos : 0 < ∑ j : ι, Real.exp (x j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (x j)) Finset.univ_nonempty
  exact div_self hpos.ne'

end InformationTheory

namespace TauCeti

open scoped RealInnerProductSpace

/-- Compatibility alias for `PaperLib.Optimization.HasLipschitzGrad.differentiable`. -/
theorem HasLipschitzGrad.differentiable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) : Differentiable ℝ f :=
  PaperLib.Optimization.HasLipschitzGrad.differentiable h

/-- Compatibility alias for `PaperLib.Optimization.HasLipschitzGrad.gradient_eq`. -/
theorem HasLipschitzGrad.gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (x : E) : gradient f x = g x :=
  PaperLib.Optimization.HasLipschitzGrad.gradient_eq h x

/-- Compatibility alias for `PaperLib.Optimization.HasLipschitzGrad.norm_hessianOperator_le`. -/
theorem HasLipschitzGrad.norm_hessianOperator_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (x : E) :
    ‖TauCeti.hessianOperator f x‖ ≤ L :=
  PaperLib.Optimization.HasLipschitzGrad.norm_hessianOperator_le h x

/-- Compatibility alias for `PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le`. -/
theorem HasLipschitzGrad.apply_sub_smul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (x d : E) (s : ℝ) :
    f (x - s • d) ≤ f x - s * ⟪g x, d⟫ + L / 2 * s ^ 2 * ‖d‖ ^ 2 :=
  PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le h x d s

/-- Compatibility alias for `PaperLib.Optimization.hasLipschitzGrad_gradient_iff`. -/
theorem hasLipschitzGrad_gradient_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ} :
    HasLipschitzGrad L f (gradient f) ↔
      0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  PaperLib.Optimization.hasLipschitzGrad_gradient_iff

/-- Compatibility alias for `PaperLib.Optimization.gradient_sum`. -/
theorem gradient_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) (f_comp : ι → E → ℝ) {x : E}
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f_comp i) x) :
    gradient (fun y ↦ ∑ i ∈ s, f_comp i y) x = ∑ i ∈ s, gradient (f_comp i) x :=
  PaperLib.Optimization.gradient_sum s f_comp hd

/-- Compatibility alias for `PaperLib.Optimization.HasLipschitzHessian`. -/
abbrev HasLipschitzHessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ρ : ℝ) (f : E → ℝ) : Prop :=
  PaperLib.Optimization.HasLipschitzHessian ρ f

/-- Compatibility alias for `PaperLib.Optimization.hasLipschitzHessian_iff_fderiv`. -/
theorem hasLipschitzHessian_iff_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ρ : ℝ} {f : E → ℝ} :
    HasLipschitzHessian ρ f ↔
      0 ≤ ρ ∧ Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
        ∀ x y : E, ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ ρ * ‖x - y‖ :=
  PaperLib.Optimization.hasLipschitzHessian_iff_fderiv

end TauCeti

namespace Papers.arxiv_2406_19976

open PaperLib.Optimization Optimization Set
open scoped RealInnerProductSpace

section ProductCalculus

section ProdEvalSection

variable {H₁ H₂ : Type*}

/-- Evaluation of a two-argument objective `f : H₁ → H₂ → ℝ` on the `L²` product space
`WithLp 2 (H₁ × H₂)`. -/
def prodEval (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) : ℝ :=
  f (WithLp.ofLp z).1 (WithLp.ofLp z).2

/-- Unfolding formula for `prodEval`. -/
theorem prodEval_def (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    prodEval f z = f (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by rfl

/-- Evaluation of `prodEval` on `WithLp.toLp 2 (x, y)`. -/
@[simp, grind =]
theorem prodEval_toLp (f : H₁ → H₂ → ℝ) (x : H₁) (y : H₂) :
    prodEval f (WithLp.toLp 2 (x, y)) = f x y := by rfl

end ProdEvalSection

section SliceDerivs

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Slice derivative with respect to the first variable from a joint Fréchet derivative on
`WithLp 2 (H₁ × H₂)`. -/
theorem hasFDerivAt_fst_of_prodEval {f : H₁ → H₂ → ℝ} {gx : H₁} {gy : H₂} {x : H₁} {y : H₂}
    (hf : HasFDerivAt (prodEval f) (innerSL ℝ (WithLp.toLp 2 (gx, gy))) (WithLp.toLp 2 (x, y))) :
    HasFDerivAt (fun x' : H₁ ↦ f x' y) (innerSL ℝ gx) x := by
  let ι : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H₁ H₂)
  have hι : HasFDerivAt (fun x' : H₁ ↦ WithLp.toLp 2 (x', y)) ι x := by
    have h1 : HasFDerivAt (fun x' : H₁ ↦ (WithLp.toLp 2 (x', (0 : H₂)) +
        WithLp.toLp 2 ((0 : H₁), y))) ι x := by
      simpa [ι] using (ι.hasFDerivAt (x := x)).add_const (WithLp.toLp 2 ((0 : H₁), y))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ ?_)
    apply (WithLp.equiv 2 (H₁ × H₂)).injective
    simp
  refine (hf.comp x hι).congr_fderiv ?_
  ext h
  simp [ι]

/-- Slice derivative with respect to the second variable from a joint Fréchet derivative on
`WithLp 2 (H₁ × H₂)`. -/
theorem hasFDerivAt_snd_of_prodEval {f : H₁ → H₂ → ℝ} {gx : H₁} {gy : H₂} {x : H₁} {y : H₂}
    (hf : HasFDerivAt (prodEval f) (innerSL ℝ (WithLp.toLp 2 (gx, gy))) (WithLp.toLp 2 (x, y))) :
    HasFDerivAt (f x) (innerSL ℝ gy) y := by
  let ι : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H₁ H₂)
  have hι : HasFDerivAt (fun y' : H₂ ↦ WithLp.toLp 2 (x, y')) ι y := by
    have h1 : HasFDerivAt (fun y' : H₂ ↦ (WithLp.toLp 2 ((0 : H₁), y') +
        WithLp.toLp 2 (x, (0 : H₂)))) ι y := by
      simpa [ι] using (ι.hasFDerivAt (x := y)).add_const (WithLp.toLp 2 (x, (0 : H₂)))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ ?_)
    apply (WithLp.equiv 2 (H₁ × H₂)).injective
    simp
  refine (hf.comp y hι).congr_fderiv ?_
  ext h
  simp [ι]

end SliceDerivs

section Complete

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Joint gradient of `prodEval f` splits into `(gradFst f x y, gradSnd f x y)` whenever
`prodEval f` is Fréchet differentiable at `WithLp.toLp 2 (x, y)`. -/
theorem gradient_prodEval_eq {f : H₁ → H₂ → ℝ} {x : H₁} {y : H₂}
    (hf : DifferentiableAt ℝ (prodEval f) (WithLp.toLp 2 (x, y))) :
    gradient (prodEval f) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (gradFst f x y, gradSnd f x y) := by
  let g : WithLp 2 (H₁ × H₂) := gradient (prodEval f) (WithLp.toLp 2 (x, y))
  have hfd : HasFDerivAt (prodEval f) (innerSL ℝ g) (WithLp.toLp 2 (x, y)) :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1 hf.hasGradientAt
  have hg_eq : g = WithLp.toLp 2 ((WithLp.ofLp g).1, (WithLp.ofLp g).2) := by rfl
  have hfd' : HasFDerivAt (prodEval f)
      (innerSL ℝ (WithLp.toLp 2 ((WithLp.ofLp g).1, (WithLp.ofLp g).2)))
      (WithLp.toLp 2 (x, y)) := hg_eq ▸ hfd
  have h1 : gradient (fun x' ↦ f x' y) x = (WithLp.ofLp g).1 :=
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hasFDerivAt_fst_of_prodEval hfd')).gradient
  have h2 : gradient (f x) y = (WithLp.ofLp g).2 :=
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hasFDerivAt_snd_of_prodEval hfd')).gradient
  rw [gradFst_def, gradSnd_def, h1, h2]

/-- First coordinate of `gradient (prodEval f)` equals `gradFst f`. -/
@[simp]
theorem gradient_prodEval_fst {f : H₁ → H₂ → ℝ} {x : H₁} {y : H₂}
    (hf : DifferentiableAt ℝ (prodEval f) (WithLp.toLp 2 (x, y))) :
    (gradient (prodEval f) (WithLp.toLp 2 (x, y))).fst = gradFst f x y := by
  rw [gradient_prodEval_eq hf]
  rfl

/-- Second coordinate of `gradient (prodEval f)` equals `gradSnd f`. -/
@[simp]
theorem gradient_prodEval_snd {f : H₁ → H₂ → ℝ} {x : H₁} {y : H₂}
    (hf : DifferentiableAt ℝ (prodEval f) (WithLp.toLp 2 (x, y))) :
    (gradient (prodEval f) (WithLp.toLp 2 (x, y))).snd = gradSnd f x y := by
  rw [gradient_prodEval_eq hf]
  rfl

/-- When `prodEval f` has `L`-Lipschitz gradient, `gradFst f` is `L`-Lipschitz on
`WithLp 2 (H₁ × H₂)`. -/
theorem norm_gradFst_sub_le_of_hasLipschitzGrad {L : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L (prodEval f) (gradient (prodEval f)))
    (x₁ x₂ : H₁) (y₁ y₂ : H₂) :
    ‖gradFst f x₁ y₁ - gradFst f x₂ y₂‖ ≤
      L * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ := by
  have hdiff₁ := hf.differentiable (WithLp.toLp 2 (x₁, y₁))
  have hdiff₂ := hf.differentiable (WithLp.toLp 2 (x₂, y₂))
  have h1 : ‖gradFst f x₁ y₁ - gradFst f x₂ y₂‖ ≤
      ‖gradient (prodEval f) (WithLp.toLp 2 (x₁, y₁)) -
        gradient (prodEval f) (WithLp.toLp 2 (x₂, y₂))‖ := by
    have hsq : ‖gradFst f x₁ y₁ - gradFst f x₂ y₂‖ ^ 2 ≤
        ‖gradient (prodEval f) (WithLp.toLp 2 (x₁, y₁)) -
          gradient (prodEval f) (WithLp.toLp 2 (x₂, y₂))‖ ^ 2 := by
      rw [gradient_prodEval_eq hdiff₁, gradient_prodEval_eq hdiff₂,
        WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact h1.trans (hf.lipschitz (WithLp.toLp 2 (x₁, y₁)) (WithLp.toLp 2 (x₂, y₂)))

/-- When `prodEval f` has `L`-Lipschitz gradient, `gradSnd f` is `L`-Lipschitz on
`WithLp 2 (H₁ × H₂)`. -/
theorem norm_gradSnd_sub_le_of_hasLipschitzGrad {L : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L (prodEval f) (gradient (prodEval f)))
    (x₁ x₂ : H₁) (y₁ y₂ : H₂) :
    ‖gradSnd f x₁ y₁ - gradSnd f x₂ y₂‖ ≤
      L * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ := by
  have hdiff₁ := hf.differentiable (WithLp.toLp 2 (x₁, y₁))
  have hdiff₂ := hf.differentiable (WithLp.toLp 2 (x₂, y₂))
  have h2 : ‖gradSnd f x₁ y₁ - gradSnd f x₂ y₂‖ ≤
      ‖gradient (prodEval f) (WithLp.toLp 2 (x₁, y₁)) -
        gradient (prodEval f) (WithLp.toLp 2 (x₂, y₂))‖ := by
    have hsq : ‖gradSnd f x₁ y₁ - gradSnd f x₂ y₂‖ ^ 2 ≤
        ‖gradient (prodEval f) (WithLp.toLp 2 (x₁, y₁)) -
          gradient (prodEval f) (WithLp.toLp 2 (x₂, y₂))‖ ^ 2 := by
      rw [gradient_prodEval_eq hdiff₁, gradient_prodEval_eq hdiff₂,
        WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact h2.trans (hf.lipschitz (WithLp.toLp 2 (x₁, y₁)) (WithLp.toLp 2 (x₂, y₂)))

/-- Joint `HasLipschitzGrad` implies slice `HasLipschitzGrad` in the second argument. -/
theorem hasLipschitzGrad_snd_of_prodEval {L : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L (prodEval f) (gradient (prodEval f))) (x : H₁) :
    TauCeti.HasLipschitzGrad L (f x) (gradSnd f x) := by
  refine ⟨hf.nonneg, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · have hfd : HasFDerivAt (prodEval f)
        (innerSL ℝ (WithLp.toLp 2 (gradFst f x y, gradSnd f x y))) (WithLp.toLp 2 (x, y)) := by
      rw [← gradient_prodEval_eq (hf.differentiable (WithLp.toLp 2 (x, y)))]
      exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1
        (hf.differentiable (WithLp.toLp 2 (x, y))).hasGradientAt
    exact hasFDerivAt_snd_of_prodEval hfd
  · have h := norm_gradSnd_sub_le_of_hasLipschitzGrad hf x x y₁ y₂
    have hnorm : ‖WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂)‖ = ‖y₁ - y₂‖ := by
      have hsq : ‖WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂)‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    rwa [hnorm] at h

/-- Joint `HasLipschitzGrad` implies slice `HasLipschitzGrad` in the first argument. -/
theorem hasLipschitzGrad_fst_of_prodEval {L : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L (prodEval f) (gradient (prodEval f))) (y : H₂) :
    TauCeti.HasLipschitzGrad L (fun x ↦ f x y) (fun x ↦ gradFst f x y) := by
  refine ⟨hf.nonneg, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hfd : HasFDerivAt (prodEval f)
        (innerSL ℝ (WithLp.toLp 2 (gradFst f x y, gradSnd f x y))) (WithLp.toLp 2 (x, y)) := by
      rw [← gradient_prodEval_eq (hf.differentiable (WithLp.toLp 2 (x, y)))]
      exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1
        (hf.differentiable (WithLp.toLp 2 (x, y))).hasGradientAt
    exact hasFDerivAt_fst_of_prodEval hfd
  · have h := norm_gradFst_sub_le_of_hasLipschitzGrad hf x₁ x₂ y y
    have hnorm : ‖WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)‖ = ‖x₁ - x₂‖ := by
      have hsq : ‖WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    rwa [hnorm] at h

end Complete

end ProductCalculus

section BilevelDefinitions

section Assumptions

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- ScaleBiO regularity assumptions (Assumption 1 of Pan et al., arXiv:2406.19976v2):
`L₁` is `C²`, `ℓ₁₀`-Lipschitz in `w`, and `ℓ₁₁`-gradient Lipschitz; `L₂` is `ℓ₂₁`-gradient
Lipschitz, `ℓ₂₂`-Hessian Lipschitz, and `μ₂`-strongly convex in `w` (`μ₂ > 0`). -/
structure ScaleBiOAssumptions (L₁ L₂ : H₁ → H₂ → ℝ) (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) : Prop where
  /-- Nonnegativity of the `w`-Lipschitz constant of `L₁`. -/
  hℓ₁₀ : 0 ≤ ℓ₁₀
  /-- Nonnegativity of the gradient-Lipschitz constant of `L₁`. -/
  hℓ₁₁ : 0 ≤ ℓ₁₁
  /-- Nonnegativity of the gradient-Lipschitz constant of `L₂`. -/
  hℓ₂₁ : 0 ≤ ℓ₂₁
  /-- Nonnegativity of the Hessian-Lipschitz constant of `L₂`. -/
  hℓ₂₂ : 0 ≤ ℓ₂₂
  /-- Positivity of the inner strong-convexity modulus `μ₂`. -/
  hμ₂ : 0 < μ₂
  /-- `L₁` is twice continuously differentiable jointly in `(λ, w)`. -/
  L₁_contDiff : ContDiff ℝ 2 (prodEval L₁)
  /-- `L₁(λ, ·)` is `ℓ₁₀`-Lipschitz continuous in `w` uniformly in `λ`. -/
  L₁_lipschitz_w : ∀ (l : H₁) (w₁ w₂ : H₂), |L₁ l w₁ - L₁ l w₂| ≤ ℓ₁₀ * ‖w₁ - w₂‖
  /-- `L₁` has `ℓ₁₁`-Lipschitz joint gradient on `WithLp 2 (H₁ × H₂)`. -/
  L₁_lipGrad : TauCeti.HasLipschitzGrad ℓ₁₁ (prodEval L₁) (gradient (prodEval L₁))
  /-- `L₂` has `ℓ₂₁`-Lipschitz joint gradient on `WithLp 2 (H₁ × H₂)`. -/
  L₂_lipGrad : TauCeti.HasLipschitzGrad ℓ₂₁ (prodEval L₂) (gradient (prodEval L₂))
  /-- `L₂` has `ℓ₂₂`-Lipschitz Hessian operator on `WithLp 2 (H₁ × H₂)`. -/
  L₂_lipHess : TauCeti.HasLipschitzHessian ℓ₂₂ (prodEval L₂)
  /-- `L₂(λ, ·)` is `μ₂`-strongly convex on `Set.univ` for every `λ`. -/
  L₂_strongConvex : ∀ l : H₁, StrongConvexOn Set.univ μ₂ (L₂ l)

end Assumptions

section Constants

/-- Maximum Lipschitz/smoothness parameter `ℓ_max = max {ℓ₁₀, ℓ₁₁, ℓ₂₁, ℓ₂₂}`. -/
def lipMax (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ : ℝ) : ℝ :=
  max (max ℓ₁₀ ℓ₁₁) (max ℓ₂₁ ℓ₂₂)

/-- Defining formula for `lipMax`. -/
theorem lipMax_def (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ : ℝ) :
    lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ = max (max ℓ₁₀ ℓ₁₁) (max ℓ₂₁ ℓ₂₂) := by rfl

/-- Condition number `κ = max {ℓ₁₀, ℓ₁₁, ℓ₂₁, ℓ₂₂} / μ₂`. -/
def condNum (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) : ℝ :=
  lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ / μ₂

/-- Defining formula for `condNum`. -/
theorem condNum_def (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) :
    condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ = lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ / μ₂ := by rfl

/-- Each individual constant is bounded by `lipMax`. -/
theorem le_lipMax {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ : ℝ} :
    ℓ₁₀ ≤ lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ ∧
      ℓ₁₁ ≤ lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ ∧
      ℓ₂₁ ≤ lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ ∧
      ℓ₂₂ ≤ lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ := by
  rw [lipMax_def]
  refine ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

section CondNumProps

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Under `ScaleBiOAssumptions`, `0 ≤ lipMax`. -/
theorem lipMax_nonneg {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    0 ≤ lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ :=
  h.hℓ₁₀.trans le_lipMax.1

/-- Under `ScaleBiOAssumptions`, `0 ≤ condNum`. -/
theorem condNum_nonneg {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    0 ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
  rw [condNum_def]
  exact div_nonneg (lipMax_nonneg h) h.hμ₂.le

/-- When `H₂` is nontrivial, `μ₂ ≤ ℓ₂₁` and hence `1 ≤ condNum`. -/
theorem one_le_condNum [Nontrivial H₂] {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    1 ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
  have hμℓ : μ₂ ≤ ℓ₂₁ :=
    (h.L₂_strongConvex 0).le_of_hasLipschitzGrad (hasLipschitzGrad_snd_of_prodEval h.L₂_lipGrad 0)
  have hle : μ₂ ≤ lipMax ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ := hμℓ.trans le_lipMax.2.2.1
  rw [condNum_def, one_le_div h.hμ₂]
  exact hle

end CondNumProps

end Constants

section PenaltyFunctions

section MinimaxPenaltyDef

variable {H₁ H₂ : Type*}

/-- Minimax penalty objective `ℒ^α(λ, w, u) = L₁(λ, w) + α * (L₂(λ, w) - L₂(λ, u))`. -/
def minimaxPenalty (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) (w u : H₂) : ℝ :=
  L₁ l w + α * (L₂ l w - L₂ l u)

/-- Defining formula for `minimaxPenalty`. -/
theorem minimaxPenalty_def (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) (w u : H₂) :
    minimaxPenalty L₁ L₂ α l w u = L₁ l w + α * (L₂ l w - L₂ l u) := by rfl

end MinimaxPenaltyDef

section OptimalMaps

variable {H₁ H₂ : Type*} [Zero H₂]

/-- Canonical lower-level optimal solution `w_*(λ) = u_*(λ) = arg min_w L₂(λ, w)`.
Returns `0` outside the unique-minimizer regime. -/
def lowerOpt (L₂ : H₁ → H₂ → ℝ) (l : H₁) : H₂ := by
  classical
  exact if h : ∃! w : H₂, IsMinOn (L₂ l) Set.univ w then Classical.choose h.exists else 0

/-- Defining formula for `lowerOpt`. -/
theorem lowerOpt_def (L₂ : H₁ → H₂ → ℝ) (l : H₁) :
    lowerOpt L₂ l = by
      classical
      exact if h : ∃! w : H₂, IsMinOn (L₂ l) Set.univ w then Classical.choose h.exists else 0 := by
  rfl

/-- Correctness of `lowerOpt`: when `h : ∃! w, IsMinOn (L₂ l) univ w`, `lowerOpt L₂ l` minimizes
`L₂ l` globally. -/
theorem isMinOn_lowerOpt {L₂ : H₁ → H₂ → ℝ} {l : H₁}
    (h : ∃! w : H₂, IsMinOn (L₂ l) Set.univ w) :
    IsMinOn (L₂ l) Set.univ (lowerOpt L₂ l) := by
  classical
  have heq : lowerOpt L₂ l = Classical.choose h.exists := by
    rw [lowerOpt_def]
    split_ifs
    rfl
  rw [heq]
  exact Classical.choose_spec h.exists

/-- Uniqueness characterization of `lowerOpt L₂ l`. -/
theorem lowerOpt_eq_of_isMinOn {L₂ : H₁ → H₂ → ℝ} {l : H₁}
    (h : ∃! w : H₂, IsMinOn (L₂ l) Set.univ w) {w : H₂} (hw : IsMinOn (L₂ l) Set.univ w) :
    lowerOpt L₂ l = w :=
  h.unique (isMinOn_lowerOpt h) hw

/-- Bilevel outer objective `ℒ(λ) = L₁(λ, w_*(λ))`. -/
def bilevelObj (L₁ L₂ : H₁ → H₂ → ℝ) (l : H₁) : ℝ :=
  L₁ l (lowerOpt L₂ l)

/-- Defining formula for `bilevelObj`. -/
theorem bilevelObj_def (L₁ L₂ : H₁ → H₂ → ℝ) (l : H₁) :
    bilevelObj L₁ L₂ l = L₁ l (lowerOpt L₂ l) := by rfl

/-- Global lower-boundedness predicate for `ℒ(λ) = L₁(λ, w_*(λ))`. -/
def BilevelBoundedBelow (L₁ L₂ : H₁ → H₂ → ℝ) : Prop :=
  ∃ L_min : ℝ, ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l

/-- Unfolding characterization of `BilevelBoundedBelow`. -/
@[simp, grind =]
theorem bilevelBoundedBelow_iff (L₁ L₂ : H₁ → H₂ → ℝ) :
    BilevelBoundedBelow L₁ L₂ ↔ ∃ L_min : ℝ, ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l := by rfl

/-- Upper minimax envelope `Φ^α(λ, w) = L₁(λ, w) + α * (L₂(λ, w) - L₂(λ, w_*(λ)))`. -/
def upperEnvelope (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) (w : H₂) : ℝ :=
  minimaxPenalty L₁ L₂ α l w (lowerOpt L₂ l)

/-- Defining formula for `upperEnvelope`. -/
theorem upperEnvelope_def (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) (w : H₂) :
    upperEnvelope L₁ L₂ α l w = L₁ l w + α * (L₂ l w - L₂ l (lowerOpt L₂ l)) := by rfl

/-- Penalized inner optimal response `w_*^α(λ) = arg min_w (L₁(λ, w) + α * L₂(λ, w))`.
Returns `0` outside the unique-minimizer regime. -/
def penalizedOpt (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) : H₂ := by
  classical
  exact if h : ∃! w : H₂, IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ w then
    Classical.choose h.exists
  else 0

/-- Defining formula for `penalizedOpt`. -/
theorem penalizedOpt_def (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) :
    penalizedOpt L₁ L₂ α l = by
      classical
      exact if h : ∃! w : H₂, IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ w then
        Classical.choose h.exists
      else 0 := by
  rfl

/-- Minimality equivalence between `L₁ l · + α * L₂ l ·` and `upperEnvelope L₁ L₂ α l`. -/
theorem isMinOn_add_mul_iff_upperEnvelope (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) (w : H₂) :
    IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ w ↔
      IsMinOn (upperEnvelope L₁ L₂ α l) Set.univ w := by
  constructor
  · intro hw v _
    have hv : L₁ l w + α * L₂ l w ≤ L₁ l v + α * L₂ l v := hw (mem_univ v)
    change upperEnvelope L₁ L₂ α l w ≤ upperEnvelope L₁ L₂ α l v
    simp only [upperEnvelope_def]
    linarith
  · intro hw v _
    have hv : upperEnvelope L₁ L₂ α l w ≤ upperEnvelope L₁ L₂ α l v := hw (mem_univ v)
    simp only [upperEnvelope_def] at hv
    change L₁ l w + α * L₂ l w ≤ L₁ l v + α * L₂ l v
    linarith

/-- When `L₁ l · + α * L₂ l ·` has a unique global minimizer, `penalizedOpt L₁ L₂ α l` minimizes
`upperEnvelope L₁ L₂ α l`. -/
theorem isMinOn_penalizedOpt_of_existsUnique {L₁ L₂ : H₁ → H₂ → ℝ} {α : ℝ} {l : H₁}
    (h : ∃! w : H₂, IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ w) :
    IsMinOn (upperEnvelope L₁ L₂ α l) Set.univ (penalizedOpt L₁ L₂ α l) := by
  classical
  have heq : penalizedOpt L₁ L₂ α l = Classical.choose h.exists := by
    rw [penalizedOpt_def]
    split_ifs
    rfl
  rw [← isMinOn_add_mul_iff_upperEnvelope, heq]
  exact Classical.choose_spec h.exists

/-- Uniqueness characterization of `penalizedOpt L₁ L₂ α l`. -/
theorem penalizedOpt_eq_of_isMinOn {L₁ L₂ : H₁ → H₂ → ℝ} {α : ℝ} {l : H₁}
    (h : ∃! w : H₂, IsMinOn (fun v : H₂ ↦ L₁ l v + α * L₂ l v) Set.univ w)
    {w : H₂} (hw : IsMinOn (upperEnvelope L₁ L₂ α l) Set.univ w) :
    penalizedOpt L₁ L₂ α l = w := by
  classical
  have heq : penalizedOpt L₁ L₂ α l = Classical.choose h.exists := by
    rw [penalizedOpt_def]
    split_ifs
    rfl
  rw [heq]
  exact h.unique (Classical.choose_spec h.exists)
    ((isMinOn_add_mul_iff_upperEnvelope L₁ L₂ α l w).2 hw)

/-- Reduced minimax penalty objective `Γ^α(λ) = Φ^α(λ, w_*^α(λ))`. -/
def minimaxReducedObj (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) : ℝ :=
  upperEnvelope L₁ L₂ α l (penalizedOpt L₁ L₂ α l)

/-- Defining formula for `minimaxReducedObj`. -/
theorem minimaxReducedObj_def (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) :
    minimaxReducedObj L₁ L₂ α l = upperEnvelope L₁ L₂ α l (penalizedOpt L₁ L₂ α l) := by rfl

end OptimalMaps

end PenaltyFunctions

end BilevelDefinitions

section SoftmaxReweighting

/-- Reweighted lower-level training objective
`∑_{i=1}^m (p_i(λ) / n_i) ∑_{j=1}^{n_i} L_trn(w, a_j^i)` using canonical softmax weights
`p(λ) = InformationTheory.softmax lam.ofLp`. -/
def dataReweightInnerObj {H₂ : Type*} {m : ℕ} (n : Fin m → ℕ)
    (L_trn : ∀ i : Fin m, Fin (n i) → H₂ → ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (w : H₂) : ℝ :=
  ∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) * ∑ j : Fin (n i), L_trn i j w

/-- Defining formula for `dataReweightInnerObj`. -/
theorem dataReweightInnerObj_def {H₂ : Type*} {m : ℕ} (n : Fin m → ℕ)
    (L_trn : ∀ i : Fin m, Fin (n i) → H₂ → ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (w : H₂) :
    dataReweightInnerObj n L_trn lam w =
      ∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
        ∑ j : Fin (n i), L_trn i j w := by rfl

/-- If every per-sample training loss `L_trn i j` is `μ`-strongly convex and each data source is
nonempty (`0 < n i`), then `dataReweightInnerObj` is `μ`-strongly convex in `w` for every logit
vector `λ` when `0 < m`. -/
theorem strongConvexOn_dataReweightInnerObj {H₂ : Type*}
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {m : ℕ} (hm : 0 < m) {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {L_trn : ∀ i : Fin m, Fin (n i) → H₂ → ℝ} {μ : ℝ}
    (hconv : ∀ i : Fin m, ∀ j : Fin (n i), StrongConvexOn Set.univ μ (L_trn i j))
    (lam : EuclideanSpace ℝ (Fin m)) :
    StrongConvexOn Set.univ μ (dataReweightInnerObj n L_trn lam) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [dataReweightInnerObj_def, smul_eq_mul]
  have hterm : ∀ i : Fin m, ∀ j : Fin (n i),
      L_trn i j (a • x + b • y) ≤
        a * L_trn i j x + b * L_trn i j y - a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    intro i j
    simpa [smul_eq_mul] using (hconv i j).2 (mem_univ x) (mem_univ y) ha hb hab
  have hsum_i : ∀ i : Fin m,
      ∑ j : Fin (n i), L_trn i j (a • x + b • y) ≤
        a * (∑ j : Fin (n i), L_trn i j x) + b * (∑ j : Fin (n i), L_trn i j y) -
          (n i : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
    intro i
    calc ∑ j : Fin (n i), L_trn i j (a • x + b • y)
        ≤ ∑ j : Fin (n i),
            (a * L_trn i j x + b * L_trn i j y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = a * (∑ j : Fin (n i), L_trn i j x) + b * (∑ j : Fin (n i), L_trn i j y) -
            (n i : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have houter : ∀ i : Fin m,
      (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
          ∑ j : Fin (n i), L_trn i j (a • x + b • y) ≤
        a * ((InformationTheory.softmax lam.ofLp i / (n i : ℝ)) * ∑ j : Fin (n i), L_trn i j x) +
          b * ((InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
            ∑ j : Fin (n i), L_trn i j y) -
          InformationTheory.softmax lam.ofLp i * (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
    intro i
    have hw_nn : 0 ≤ InformationTheory.softmax lam.ofLp i / (n i : ℝ) :=
      div_nonneg (InformationTheory.softmax_nonneg lam.ofLp i) (Nat.cast_nonneg _)
    have hni : (n i : ℝ) ≠ 0 := (Nat.cast_pos.2 (hn i)).ne'
    have hmul := mul_le_mul_of_nonneg_left (hsum_i i) hw_nn
    refine hmul.trans_eq ?_
    have hcancel : InformationTheory.softmax lam.ofLp i / (n i : ℝ) * (n i : ℝ) =
        InformationTheory.softmax lam.ofLp i :=
      div_mul_cancel₀ _ hni
    calc InformationTheory.softmax lam.ofLp i / (n i : ℝ) *
          (a * ∑ j, L_trn i j x + b * ∑ j, L_trn i j y -
            (n i : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2)))
        = a * (InformationTheory.softmax lam.ofLp i / (n i : ℝ) * ∑ j, L_trn i j x) +
            b * (InformationTheory.softmax lam.ofLp i / (n i : ℝ) * ∑ j, L_trn i j y) -
            (InformationTheory.softmax lam.ofLp i / (n i : ℝ) * (n i : ℝ)) *
              (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by ring
      _ = _ := by rw [hcancel]
  calc ∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
          ∑ j : Fin (n i), L_trn i j (a • x + b • y)
      ≤ ∑ i : Fin m, (a * ((InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
            ∑ j : Fin (n i), L_trn i j x) +
          b * ((InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
            ∑ j : Fin (n i), L_trn i j y) -
          InformationTheory.softmax lam.ofLp i * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) :=
        Finset.sum_le_sum fun i _ ↦ houter i
    _ = a * (∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
            ∑ j : Fin (n i), L_trn i j x) +
          b * (∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
            ∑ j : Fin (n i), L_trn i j y) -
          (∑ i : Fin m, InformationTheory.softmax lam.ofLp i) *
            (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
    _ = a * (∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
            ∑ j : Fin (n i), L_trn i j x) +
          b * (∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
            ∑ j : Fin (n i), L_trn i j y) -
          a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
        rw [InformationTheory.sum_softmax, one_mul]

/-- If every per-sample training loss `L_trn i j` has `L`-Lipschitz gradient and each data source
is nonempty (`0 < n i`), then `dataReweightInnerObj` has `L`-Lipschitz gradient in `w` for every
logit vector `λ` when `0 < m`. -/
theorem hasLipschitzGrad_dataReweightInnerObj {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {m : ℕ} (hm : 0 < m) {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {L_trn : ∀ i : Fin m, Fin (n i) → H₂ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ i : Fin m, ∀ j : Fin (n i),
      TauCeti.HasLipschitzGrad L (L_trn i j) (gradient (L_trn i j)))
    (lam : EuclideanSpace ℝ (Fin m)) :
    TauCeti.HasLipschitzGrad L (dataReweightInnerObj n L_trn lam)
      (gradient (dataReweightInnerObj n L_trn lam)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [TauCeti.hasLipschitzGrad_gradient_iff]
  have hdiff : ∀ w : H₂, DifferentiableAt ℝ (dataReweightInnerObj n L_trn lam) w := fun w ↦ by
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    exact (DifferentiableAt.fun_sum fun j _ ↦ (hsmooth i j).differentiable w).const_mul _
  refine ⟨hL, hdiff, fun w₁ w₂ ↦ ?_⟩
  have hgrad : ∀ w : H₂, gradient (dataReweightInnerObj n L_trn lam) w =
      ∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) •
        ∑ j : Fin (n i), gradient (L_trn i j) w := fun w ↦ by
    have hfun : dataReweightInnerObj n L_trn lam = fun z ↦
        ∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
          ∑ j : Fin (n i), L_trn i j z := by
      ext z; exact dataReweightInnerObj_def n L_trn lam z
    rw [hfun]
    have hsum_d : ∀ i ∈ Finset.univ, DifferentiableAt ℝ
        (fun z ↦ (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
          ∑ j : Fin (n i), L_trn i j z) w :=
      fun i _ ↦ (DifferentiableAt.fun_sum fun j _ ↦ (hsmooth i j).differentiable w).const_mul _
    rw [TauCeti.gradient_sum Finset.univ _ hsum_d]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_f : DifferentiableAt ℝ (fun z ↦ ∑ j : Fin (n i), L_trn i j z) w :=
      DifferentiableAt.fun_sum fun j _ ↦ (hsmooth i j).differentiable w
    have hgrad_sum : HasGradientAt (fun z ↦ ∑ j : Fin (n i), L_trn i j z)
        (∑ j : Fin (n i), gradient (L_trn i j) w) w := by
      rw [← TauCeti.gradient_sum Finset.univ (fun j z ↦ L_trn i j z)
        (fun j _ ↦ (hsmooth i j).differentiable w)]
      exact hsum_f.hasGradientAt
    have hfd_mul : HasFDerivAt
        (fun z ↦ (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
          ∑ j : Fin (n i), L_trn i j z)
        (innerSL ℝ ((InformationTheory.softmax lam.ofLp i / (n i : ℝ)) •
          ∑ j : Fin (n i), gradient (L_trn i j) w)) w := by
      have h1 := (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1 hgrad_sum).const_mul
        (InformationTheory.softmax lam.ofLp i / (n i : ℝ))
      refine h1.congr_fderiv ?_
      ext v
      simp
    exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd_mul).gradient
  rw [hgrad w₁, hgrad w₂, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin m, ((InformationTheory.softmax lam.ofLp i / (n i : ℝ)) •
            ∑ j, gradient (L_trn i j) w₁ -
          (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) •
            ∑ j, gradient (L_trn i j) w₂)‖
      ≤ ∑ i : Fin m, ‖(InformationTheory.softmax lam.ofLp i / (n i : ℝ)) •
            ∑ j, gradient (L_trn i j) w₁ -
          (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) •
            ∑ j, gradient (L_trn i j) w₂‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
          ‖∑ j : Fin (n i), (gradient (L_trn i j) w₁ - gradient (L_trn i j) w₂)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
          Real.norm_of_nonneg (div_nonneg (InformationTheory.softmax_nonneg lam.ofLp i)
            (Nat.cast_nonneg _))]
    _ ≤ ∑ i : Fin m, (InformationTheory.softmax lam.ofLp i / (n i : ℝ)) *
          ∑ j : Fin (n i), (L * ‖w₁ - w₂‖) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
          (div_nonneg (InformationTheory.softmax_nonneg lam.ofLp i) (Nat.cast_nonneg _))
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (hsmooth i j).lipschitz w₁ w₂)
    _ = (∑ i : Fin m, InformationTheory.softmax lam.ofLp i) * (L * ‖w₁ - w₂‖) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hni : (n i : ℝ) ≠ 0 := (Nat.cast_pos.2 (hn i)).ne'
        rw [← mul_assoc, div_mul_cancel₀ _ hni]
    _ = L * ‖w₁ - w₂‖ := by rw [InformationTheory.sum_softmax, one_mul]

end SoftmaxReweighting

end Papers.arxiv_2406_19976
