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

public import Papers.arxiv_2406_19976.MinimaxProperties

import PaperLib.Optimization.Convex.WeightedInverse
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Block Hessian Operators, Implicit Differentiation, and Argmin Smoothness

Block decompositions of the joint Hessian operator on `WithLp 2 (H₁ × H₂)`, implicit Fréchet
differentiation of `w_*(λ)` and `w_*^α(λ)`, the bilevel hypergradient identity (eq. (2)),
Jacobian Lipschitzness of `lowerOpt L₂` (Lemma 6), and the `α`-cancellation bound on
`fderiv ℝ (penalizedOpt L₁ L₂ α) - fderiv ℝ (lowerOpt L₂)` without Hessian-Lipschitzness of `L₁`.

## Main declarations

* Product projections/injections and block Hessian bridges to canonical `Optimization.hessFstFst`,
  `Optimization.hessFstSnd`, `Optimization.hessSndFst`, and `Optimization.hessSndSnd`:
  `Papers.arxiv_2406_19976.fstLp`, `Papers.arxiv_2406_19976.sndLp`,
  `Papers.arxiv_2406_19976.inlLp`, `Papers.arxiv_2406_19976.inrLp`,
  `Papers.arxiv_2406_19976.hessFstSnd_eq_proj_hessianOperator`,
  `Papers.arxiv_2406_19976.hessSndSnd_eq_proj_hessianOperator`.
* Block Hessian regularity, symmetry, joint partial-gradient derivatives, and coercivity:
  `Papers.arxiv_2406_19976.differentiable_gradient_prodEval_L₁`,
  `Papers.arxiv_2406_19976.norm_hessFstFst_L₁_le`,
  `Papers.arxiv_2406_19976.norm_hessSndSnd_L₂_le`,
  `Papers.arxiv_2406_19976.norm_hessSndSnd_L₂_sub_le`,
  `Papers.arxiv_2406_19976.adjoint_hessSndFst_L₂`,
  `Papers.arxiv_2406_19976.adjoint_hessSndSnd_L₂`,
  `Papers.arxiv_2406_19976.hasFDerivAt_gradFst_L₁`,
  `Papers.arxiv_2406_19976.hasFDerivAt_gradSnd_L₂`,
  `Papers.arxiv_2406_19976.coercive_hessSndSnd_L₂`,
  `Papers.arxiv_2406_19976.coercive_hessSndSnd_penalized`.
* Implicit differentiation, hypergradient eq. (2), Lemma 6, and `α`-cancellation:
  `Papers.arxiv_2406_19976.hasFDerivAt_lowerOpt`,
  `Papers.arxiv_2406_19976.fderiv_lowerOpt_eq`,
  `Papers.arxiv_2406_19976.norm_fderiv_lowerOpt_le`,
  `Papers.arxiv_2406_19976.hasGradientAt_bilevelObj`,
  `Papers.arxiv_2406_19976.gradient_bilevelObj_eq`,
  `Papers.arxiv_2406_19976.norm_fderiv_lowerOpt_sub_le`,
  `Papers.arxiv_2406_19976.lipschitz_fderiv_lowerOpt_condNum`,
  `Papers.arxiv_2406_19976.hasFDerivAt_penalizedOpt`,
  `Papers.arxiv_2406_19976.fderiv_penalizedOpt_eq`,
  `Papers.arxiv_2406_19976.norm_fderiv_penalizedOpt_le`,
  `Papers.arxiv_2406_19976.norm_mul_fderiv_penalizedOpt_sub_lowerOpt_le`.

## Source correspondence

From `acl_latex.tex` (`arXiv:2406.19976v1`):

* Hypergradient formula `\eqref{equ:hyper:grad}` (`acl_latex.tex:199-205`):
  `hasFDerivAt_lowerOpt`, `fderiv_lowerOpt_eq`, `hasGradientAt_bilevelObj`,
  `gradient_bilevelObj_eq`.
* Lemma `\label{lem_aspt: smoothness:yz}` (`acl_latex.tex:771-779`):
  `norm_fderiv_lowerOpt_sub_le`, `lipschitz_fderiv_lowerOpt_condNum`.
* Penalized argmin derivative and `α`-cancellation for Lemma `\label{lem:gamma:smooth}`
  (`acl_latex.tex:740-742`): `hasFDerivAt_penalizedOpt`, `fderiv_penalizedOpt_eq`,
  `norm_fderiv_penalizedOpt_le`, `norm_mul_fderiv_penalizedOpt_sub_lowerOpt_le`.

## Formalization Notes

* Lemma `\label{lem_aspt: smoothness:yz}` states an unused condition `α > 2 ℓ_{f,1} / μ_g` (though
  `u_*(λ) = w_*(λ)` is independent of `α`) and writes the Jacobian Lipschitz constant as
  `O((κ² / μ₂) (ℓ₂₁ + 1))`; implicit differentiation yields
  `(ℓ₂₂ / μ₂) * (1 + ℓ₂₁ / μ₂) ^ 2 ≤ κ * (1 + κ) ^ 2` unconditionally
  (`norm_fderiv_lowerOpt_sub_le`, `lipschitz_fderiv_lowerOpt_condNum`).
-/

noncomputable section

public section

namespace Papers.arxiv_2406_19976

open Filter PaperLib.Optimization PaperLib.Optimization.FirstOrder Set Topology
open scoped RealInnerProductSpace

section ProdNorms

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]

/-- Distance along the second factor in `WithLp 2 (H₁ × H₂)` equals `‖w₁ - w₂‖`. -/
theorem norm_toLp_sub_toLp_snd (l : H₁) (w₁ w₂ : H₂) :
    ‖WithLp.toLp 2 (l, w₁) - WithLp.toLp 2 (l, w₂)‖ = ‖w₁ - w₂‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp)

/-- Triangle upper bound `‖(l₁, w₁) - (l₂, w₂)‖₂ ≤ ‖l₁ - l₂‖ + ‖w₁ - w₂‖`. -/
theorem norm_toLp_sub_toLp_le_add (l₁ l₂ : H₁) (w₁ w₂ : H₂) :
    ‖WithLp.toLp 2 (l₁, w₁) - WithLp.toLp 2 (l₂, w₂)‖ ≤ ‖l₁ - l₂‖ + ‖w₁ - w₂‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖l₁ - l₂‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 ≤ (‖l₁ - l₂‖ + ‖w₁ - w₂‖) ^ 2
  nlinarith [norm_nonneg (l₁ - l₂), norm_nonneg (w₁ - w₂)]

end ProdNorms

section LpMaps

variable (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Continuous linear first projection `WithLp 2 (H₁ × H₂) →L[ℝ] H₁`. -/
def fstLp : WithLp 2 (H₁ × H₂) →L[ℝ] H₁ :=
  (ContinuousLinearMap.fst ℝ H₁ H₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap

/-- Defining formula for `fstLp`. -/
theorem fstLp_def : fstLp H₁ H₂ = (ContinuousLinearMap.fst ℝ H₁ H₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap := by rfl

/-- Continuous linear second projection `WithLp 2 (H₁ × H₂) →L[ℝ] H₂`. -/
def sndLp : WithLp 2 (H₁ × H₂) →L[ℝ] H₂ :=
  (ContinuousLinearMap.snd ℝ H₁ H₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap

/-- Defining formula for `sndLp`. -/
theorem sndLp_def : sndLp H₁ H₂ = (ContinuousLinearMap.snd ℝ H₁ H₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap := by rfl

/-- Continuous linear first injection `H₁ →L[ℝ] WithLp 2 (H₁ × H₂)`. -/
def inlLp : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ H₁ H₂)

/-- Defining formula for `inlLp`. -/
theorem inlLp_def : inlLp H₁ H₂ =
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H₁ H₂) := by rfl

/-- Continuous linear second injection `H₂ →L[ℝ] WithLp 2 (H₁ × H₂)`. -/
def inrLp : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ H₁ H₂)

/-- Defining formula for `inrLp`. -/
theorem inrLp_def : inrLp H₁ H₂ =
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H₁ H₂) := by rfl

end LpMaps

section LpHelpers

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Evaluation of `fstLp` on `z : WithLp 2 (H₁ × H₂)`. -/
@[simp] theorem fstLp_apply (z : WithLp 2 (H₁ × H₂)) : fstLp H₁ H₂ z = (WithLp.ofLp z).1 := by rfl

/-- Evaluation of `sndLp` on `z : WithLp 2 (H₁ × H₂)`. -/
@[simp] theorem sndLp_apply (z : WithLp 2 (H₁ × H₂)) : sndLp H₁ H₂ z = (WithLp.ofLp z).2 := by rfl

/-- Evaluation of `inlLp` on `u : H₁`. -/
@[simp] theorem inlLp_apply (u : H₁) : inlLp H₁ H₂ u = WithLp.toLp 2 (u, (0 : H₂)) := by rfl

/-- Evaluation of `inrLp` on `v : H₂`. -/
@[simp] theorem inrLp_apply (v : H₂) : inrLp H₁ H₂ v = WithLp.toLp 2 ((0 : H₁), v) := by rfl

/-- Contraction bound `‖fstLp H₁ H₂ z‖ ≤ ‖z‖`. -/
theorem norm_fstLp_apply_le (z : WithLp 2 (H₁ × H₂)) : ‖fstLp H₁ H₂ z‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by rw [WithLp.prod_norm_sq_eq_of_L2, fstLp_apply]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Contraction bound `‖sndLp H₁ H₂ z‖ ≤ ‖z‖`. -/
theorem norm_sndLp_apply_le (z : WithLp 2 (H₁ × H₂)) : ‖sndLp H₁ H₂ z‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by rw [WithLp.prod_norm_sq_eq_of_L2, sndLp_apply]; exact le_add_of_nonneg_left (sq_nonneg _))

private lemma norm_inlLp_apply (u : H₁) : ‖inlLp H₁ H₂ u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by rw [inlLp_apply, WithLp.prod_norm_sq_eq_of_L2]; simp)

private lemma norm_inrLp_apply (v : H₂) : ‖inrLp H₁ H₂ v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by rw [inrLp_apply, WithLp.prod_norm_sq_eq_of_L2]; simp)

private lemma norm_hessBlock_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (π : WithLp 2 (H₁ × H₂) →L[ℝ] B) (ι : A →L[ℝ] WithLp 2 (H₁ × H₂))
    (hπ : ∀ z, ‖π z‖ ≤ ‖z‖) (hι : ∀ u, ‖ι u‖ = ‖u‖)
    {T : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)} {M : ℝ} (hM0 : 0 ≤ M) (hT : ‖T‖ ≤ M) :
    ‖π.comp (T.comp ι)‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM0 fun u ↦
    (hπ (T (ι u))).trans ((T.le_opNorm (ι u)).trans
      (by rw [hι]; exact mul_le_mul_of_nonneg_right hT (norm_nonneg u)))

private lemma norm_hessBlock_sub_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (π : WithLp 2 (H₁ × H₂) →L[ℝ] B) (ι : A →L[ℝ] WithLp 2 (H₁ × H₂))
    (hπ : ∀ z, ‖π z‖ ≤ ‖z‖) (hι : ∀ u, ‖ι u‖ = ‖u‖)
    {T₁ T₂ : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)} {M : ℝ}
    (hM0 : 0 ≤ M) (hT : ‖T₁ - T₂‖ ≤ M) : ‖π.comp (T₁.comp ι) - π.comp (T₂.comp ι)‖ ≤ M := by
  have heq : π.comp (T₁.comp ι) - π.comp (T₂.comp ι) = π.comp ((T₁ - T₂).comp ι) := by
    apply ContinuousLinearMap.ext; intro u; simp
  rw [heq]; exact norm_hessBlock_le π ι hπ hι hM0 hT

private lemma eProd_symm_eq_inlLp_add_inrLp :
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap =
      (inlLp H₁ H₂).comp (.fst ℝ H₁ H₂) + (inrLp H₁ H₂).comp (.snd ℝ H₁ H₂) := by
  apply ContinuousLinearMap.ext; intro p
  apply (WithLp.equiv 2 (H₁ × H₂)).injective; ext <;> simp [inlLp_def, inrLp_def]

end LpHelpers

section BlockHessianDefs

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}

/-- Bridge equating canonical `Optimization.hessFstFst` with the `(1, 1)` block of
`TauCeti.hessianOperator (prodEval f)`. -/
theorem hessFstFst_eq_proj_hessianOperator {f : H₁ → H₂ → ℝ} {l : H₁} {w : H₂}
    (hf : Differentiable ℝ (prodEval f))
    (hg : DifferentiableAt ℝ (gradient (prodEval f)) (WithLp.toLp 2 (l, w))) :
    hessFstFst f l w =
      (fstLp H₁ H₂).comp ((TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))).comp
        (inlLp H₁ H₂)) := by
  have hgrad_fd : HasFDerivAt (gradient (prodEval f))
      (TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))) (WithLp.toLp 2 (l, w)) := by
    rw [← TauCeti.fderiv_gradient]; exact hg.hasFDerivAt
  have hslice : HasFDerivAt (fun l' : H₁ ↦ WithLp.toLp 2 (l', w)) (inlLp H₁ H₂) l := by
    refine ((inlLp H₁ H₂).hasFDerivAt (x := l) |>.add_const
      (WithLp.toLp 2 ((0 : H₁), w))).congr_of_eventuallyEq (Eventually.of_forall fun l' ↦ ?_)
    apply (WithLp.equiv 2 (H₁ × H₂)).injective; ext <;> simp
  have hfd : HasFDerivAt (fun l' ↦ gradFst f l' w)
      ((fstLp H₁ H₂).comp ((TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))).comp
        (inlLp H₁ H₂))) l :=
    ((fstLp H₁ H₂).hasFDerivAt.comp l (hgrad_fd.comp l hslice)).congr_of_eventuallyEq
      (Eventually.of_forall fun l' ↦ by
        change gradFst f l' w = fstLp H₁ H₂ (gradient (prodEval f) (WithLp.toLp 2 (l', w)))
        rw [gradient_prodEval_eq (hf (WithLp.toLp 2 (l', w))), fstLp_apply])
  rw [hessFstFst_def, hfd.fderiv]

/-- Bridge equating canonical `Optimization.hessFstSnd` with the `(1, 2)` block of
`TauCeti.hessianOperator (prodEval f)`. -/
theorem hessFstSnd_eq_proj_hessianOperator {f : H₁ → H₂ → ℝ} {l : H₁} {w : H₂}
    (hf : Differentiable ℝ (prodEval f))
    (hg : DifferentiableAt ℝ (gradient (prodEval f)) (WithLp.toLp 2 (l, w))) :
    hessFstSnd f l w =
      (fstLp H₁ H₂).comp ((TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))).comp
        (inrLp H₁ H₂)) := by
  have hgrad_fd : HasFDerivAt (gradient (prodEval f))
      (TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))) (WithLp.toLp 2 (l, w)) := by
    rw [← TauCeti.fderiv_gradient]; exact hg.hasFDerivAt
  have hslice : HasFDerivAt (fun w' : H₂ ↦ WithLp.toLp 2 (l, w')) (inrLp H₁ H₂) w := by
    refine ((inrLp H₁ H₂).hasFDerivAt (x := w) |>.const_add
      (WithLp.toLp 2 (l, (0 : H₂)))).congr_of_eventuallyEq (Eventually.of_forall fun w' ↦ ?_)
    apply (WithLp.equiv 2 (H₁ × H₂)).injective; ext <;> simp
  have hfd : HasFDerivAt (fun w' ↦ gradFst f l w')
      ((fstLp H₁ H₂).comp ((TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))).comp
        (inrLp H₁ H₂))) w :=
    ((fstLp H₁ H₂).hasFDerivAt.comp w (hgrad_fd.comp w hslice)).congr_of_eventuallyEq
      (Eventually.of_forall fun w' ↦ by
        change gradFst f l w' = fstLp H₁ H₂ (gradient (prodEval f) (WithLp.toLp 2 (l, w')))
        rw [gradient_prodEval_eq (hf (WithLp.toLp 2 (l, w'))), fstLp_apply])
  rw [hessFstSnd_def, hfd.fderiv]

/-- Bridge equating canonical `Optimization.hessSndFst` with the `(2, 1)` block of
`TauCeti.hessianOperator (prodEval f)`. -/
theorem hessSndFst_eq_proj_hessianOperator {f : H₁ → H₂ → ℝ} {l : H₁} {w : H₂}
    (hf : Differentiable ℝ (prodEval f))
    (hg : DifferentiableAt ℝ (gradient (prodEval f)) (WithLp.toLp 2 (l, w))) :
    hessSndFst f l w =
      (sndLp H₁ H₂).comp ((TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))).comp
        (inlLp H₁ H₂)) := by
  have hgrad_fd : HasFDerivAt (gradient (prodEval f))
      (TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))) (WithLp.toLp 2 (l, w)) := by
    rw [← TauCeti.fderiv_gradient]; exact hg.hasFDerivAt
  have hslice : HasFDerivAt (fun l' : H₁ ↦ WithLp.toLp 2 (l', w)) (inlLp H₁ H₂) l := by
    refine ((inlLp H₁ H₂).hasFDerivAt (x := l) |>.add_const
      (WithLp.toLp 2 ((0 : H₁), w))).congr_of_eventuallyEq (Eventually.of_forall fun l' ↦ ?_)
    apply (WithLp.equiv 2 (H₁ × H₂)).injective; ext <;> simp
  have hfd : HasFDerivAt (fun l' ↦ gradSnd f l' w)
      ((sndLp H₁ H₂).comp ((TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))).comp
        (inlLp H₁ H₂))) l :=
    ((sndLp H₁ H₂).hasFDerivAt.comp l (hgrad_fd.comp l hslice)).congr_of_eventuallyEq
      (Eventually.of_forall fun l' ↦ by
        change gradSnd f l' w = sndLp H₁ H₂ (gradient (prodEval f) (WithLp.toLp 2 (l', w)))
        rw [gradient_prodEval_eq (hf (WithLp.toLp 2 (l', w))), sndLp_apply])
  rw [hessSndFst_def, hfd.fderiv]

/-- Bridge equating canonical `Optimization.hessSndSnd` with the `(2, 2)` block of
`TauCeti.hessianOperator (prodEval f)`. -/
theorem hessSndSnd_eq_proj_hessianOperator {f : H₁ → H₂ → ℝ} {l : H₁} {w : H₂}
    (hf : Differentiable ℝ (prodEval f))
    (hg : DifferentiableAt ℝ (gradient (prodEval f)) (WithLp.toLp 2 (l, w))) :
    hessSndSnd f l w =
      (sndLp H₁ H₂).comp ((TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))).comp
        (inrLp H₁ H₂)) := by
  have hgrad_fd : HasFDerivAt (gradient (prodEval f))
      (TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))) (WithLp.toLp 2 (l, w)) := by
    rw [← TauCeti.fderiv_gradient]; exact hg.hasFDerivAt
  have hslice : HasFDerivAt (fun w' : H₂ ↦ WithLp.toLp 2 (l, w')) (inrLp H₁ H₂) w := by
    refine ((inrLp H₁ H₂).hasFDerivAt (x := w) |>.const_add
      (WithLp.toLp 2 (l, (0 : H₂)))).congr_of_eventuallyEq (Eventually.of_forall fun w' ↦ ?_)
    apply (WithLp.equiv 2 (H₁ × H₂)).injective; ext <;> simp
  have hfd : HasFDerivAt (fun w' ↦ gradSnd f l w')
      ((sndLp H₁ H₂).comp ((TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))).comp
        (inrLp H₁ H₂))) w :=
    ((sndLp H₁ H₂).hasFDerivAt.comp w (hgrad_fd.comp w hslice)).congr_of_eventuallyEq
      (Eventually.of_forall fun w' ↦ by
        change gradSnd f l w' = sndLp H₁ H₂ (gradient (prodEval f) (WithLp.toLp 2 (l, w')))
        rw [gradient_prodEval_eq (hf (WithLp.toLp 2 (l, w'))), sndLp_apply])
  rw [hessSndSnd_def, hfd.fderiv]

private lemma adjoint_inlLp : (inlLp H₁ H₂).adjoint = fstLp H₁ H₂ := by
  apply ContinuousLinearMap.ext; intro z; apply ext_inner_left ℝ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right, inlLp_apply, fstLp_apply, WithLp.prod_inner_apply]
  simp

private lemma adjoint_inrLp : (inrLp H₁ H₂).adjoint = sndLp H₁ H₂ := by
  apply ContinuousLinearMap.ext; intro z; apply ext_inner_left ℝ; intro v
  rw [ContinuousLinearMap.adjoint_inner_right, inrLp_apply, sndLp_apply, WithLp.prod_inner_apply]
  simp

private lemma adjoint_eq_self_of_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) :
    T.adjoint = T := by
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left]; exact (hT x y).symm

private lemma adjoint_sndLp : (sndLp H₁ H₂).adjoint = inrLp H₁ H₂ := by
  rw [← adjoint_inrLp, ContinuousLinearMap.adjoint_adjoint]

private lemma adjoint_hessSndFst_of_isSymmetric {f : H₁ → H₂ → ℝ} {l : H₁} {w : H₂}
    (hf : Differentiable ℝ (prodEval f))
    (hg : DifferentiableAt ℝ (gradient (prodEval f)) (WithLp.toLp 2 (l, w)))
    (hsym : (TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w)) :
      WithLp 2 (H₁ × H₂) →ₗ[ℝ] WithLp 2 (H₁ × H₂)).IsSymmetric) :
    (hessSndFst f l w).adjoint = hessFstSnd f l w := by
  rw [hessSndFst_eq_proj_hessianOperator hf hg, hessFstSnd_eq_proj_hessianOperator hf hg,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_inlLp,
    adjoint_sndLp, adjoint_eq_self_of_isSymmetric hsym, ContinuousLinearMap.comp_assoc]

private lemma adjoint_hessSndSnd_of_isSymmetric {f : H₁ → H₂ → ℝ} {l : H₁} {w : H₂}
    (hf : Differentiable ℝ (prodEval f))
    (hg : DifferentiableAt ℝ (gradient (prodEval f)) (WithLp.toLp 2 (l, w)))
    (hsym : (TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w)) :
      WithLp 2 (H₁ × H₂) →ₗ[ℝ] WithLp 2 (H₁ × H₂)).IsSymmetric) :
    (hessSndSnd f l w).adjoint = hessSndSnd f l w := by
  rw [hessSndSnd_eq_proj_hessianOperator hf hg, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_inrLp, adjoint_sndLp,
    adjoint_eq_self_of_isSymmetric hsym, ContinuousLinearMap.comp_assoc]

/-- Under `ScaleBiOAssumptions`, `gradient (prodEval L₁)` is Fréchet differentiable everywhere. -/
theorem differentiable_gradient_prodEval_L₁ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    Differentiable ℝ (gradient (prodEval L₁)) :=
  (InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))).symm.differentiable.comp
    (((contDiff_succ_iff_fderiv (n := (1 : ℕ))).1 h.L₁_contDiff |>.2.2).differentiable one_ne_zero)

/-- Operator-norm bound `‖hessFstFst L₁ l w‖ ≤ ℓ₁₁`. -/
theorem norm_hessFstFst_L₁_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    ‖hessFstFst L₁ l w‖ ≤ ℓ₁₁ := by
  rw [hessFstFst_eq_proj_hessianOperator h.L₁_lipGrad.differentiable
    (differentiable_gradient_prodEval_L₁ h _)]
  exact norm_hessBlock_le _ _ norm_fstLp_apply_le norm_inlLp_apply h.hℓ₁₁
    (h.L₁_lipGrad.norm_hessianOperator_le _)

/-- Operator-norm bound `‖hessFstSnd L₁ l w‖ ≤ ℓ₁₁`. -/
theorem norm_hessFstSnd_L₁_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    ‖hessFstSnd L₁ l w‖ ≤ ℓ₁₁ := by
  rw [hessFstSnd_eq_proj_hessianOperator h.L₁_lipGrad.differentiable
    (differentiable_gradient_prodEval_L₁ h _)]
  exact norm_hessBlock_le _ _ norm_fstLp_apply_le norm_inrLp_apply h.hℓ₁₁
    (h.L₁_lipGrad.norm_hessianOperator_le _)

/-- Operator-norm bound `‖hessSndFst L₁ l w‖ ≤ ℓ₁₁`. -/
theorem norm_hessSndFst_L₁_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    ‖hessSndFst L₁ l w‖ ≤ ℓ₁₁ := by
  rw [hessSndFst_eq_proj_hessianOperator h.L₁_lipGrad.differentiable
    (differentiable_gradient_prodEval_L₁ h _)]
  exact norm_hessBlock_le _ _ norm_sndLp_apply_le norm_inlLp_apply h.hℓ₁₁
    (h.L₁_lipGrad.norm_hessianOperator_le _)

/-- Operator-norm bound `‖hessSndSnd L₁ l w‖ ≤ ℓ₁₁`. -/
theorem norm_hessSndSnd_L₁_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    ‖hessSndSnd L₁ l w‖ ≤ ℓ₁₁ := by
  rw [hessSndSnd_eq_proj_hessianOperator h.L₁_lipGrad.differentiable
    (differentiable_gradient_prodEval_L₁ h _)]
  exact norm_hessBlock_le _ _ norm_sndLp_apply_le norm_inrLp_apply h.hℓ₁₁
    (h.L₁_lipGrad.norm_hessianOperator_le _)

/-- Operator-norm bound `‖hessFstFst L₂ l w‖ ≤ ℓ₂₁`. -/
theorem norm_hessFstFst_L₂_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    ‖hessFstFst L₂ l w‖ ≤ ℓ₂₁ := by
  rw [hessFstFst_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)]
  exact norm_hessBlock_le _ _ norm_fstLp_apply_le norm_inlLp_apply h.hℓ₂₁
    (h.L₂_lipGrad.norm_hessianOperator_le _)

/-- Operator-norm bound `‖hessFstSnd L₂ l w‖ ≤ ℓ₂₁`. -/
theorem norm_hessFstSnd_L₂_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    ‖hessFstSnd L₂ l w‖ ≤ ℓ₂₁ := by
  rw [hessFstSnd_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)]
  exact norm_hessBlock_le _ _ norm_fstLp_apply_le norm_inrLp_apply h.hℓ₂₁
    (h.L₂_lipGrad.norm_hessianOperator_le _)

/-- Operator-norm bound `‖hessSndFst L₂ l w‖ ≤ ℓ₂₁`. -/
theorem norm_hessSndFst_L₂_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    ‖hessSndFst L₂ l w‖ ≤ ℓ₂₁ := by
  rw [hessSndFst_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)]
  exact norm_hessBlock_le _ _ norm_sndLp_apply_le norm_inlLp_apply h.hℓ₂₁
    (h.L₂_lipGrad.norm_hessianOperator_le _)

/-- Operator-norm bound `‖hessSndSnd L₂ l w‖ ≤ ℓ₂₁`. -/
theorem norm_hessSndSnd_L₂_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    ‖hessSndSnd L₂ l w‖ ≤ ℓ₂₁ := by
  rw [hessSndSnd_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)]
  exact norm_hessBlock_le _ _ norm_sndLp_apply_le norm_inrLp_apply h.hℓ₂₁
    (h.L₂_lipGrad.norm_hessianOperator_le _)

/-- Joint `ℓ₂₂`-Lipschitz bound for `hessFstFst L₂` on `WithLp 2 (H₁ × H₂)`. -/
theorem norm_hessFstFst_L₂_sub_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (l₁ l₂ : H₁) (w₁ w₂ : H₂) : ‖hessFstFst L₂ l₁ w₁ - hessFstFst L₂ l₂ w₂‖ ≤
      ℓ₂₂ * ‖WithLp.toLp 2 (l₁, w₁) - WithLp.toLp 2 (l₂, w₂)‖ := by
  rw [hessFstFst_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _),
    hessFstFst_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)]
  exact norm_hessBlock_sub_le _ _ norm_fstLp_apply_le norm_inlLp_apply
    (mul_nonneg h.hℓ₂₂ (norm_nonneg _)) (h.L₂_lipHess.lipschitz_hessian _ _)

/-- Joint `ℓ₂₂`-Lipschitz bound for `hessFstSnd L₂` on `WithLp 2 (H₁ × H₂)`. -/
theorem norm_hessFstSnd_L₂_sub_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (l₁ l₂ : H₁) (w₁ w₂ : H₂) : ‖hessFstSnd L₂ l₁ w₁ - hessFstSnd L₂ l₂ w₂‖ ≤
      ℓ₂₂ * ‖WithLp.toLp 2 (l₁, w₁) - WithLp.toLp 2 (l₂, w₂)‖ := by
  rw [hessFstSnd_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _),
    hessFstSnd_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)]
  exact norm_hessBlock_sub_le _ _ norm_fstLp_apply_le norm_inrLp_apply
    (mul_nonneg h.hℓ₂₂ (norm_nonneg _)) (h.L₂_lipHess.lipschitz_hessian _ _)

/-- Joint `ℓ₂₂`-Lipschitz bound for `hessSndFst L₂` on `WithLp 2 (H₁ × H₂)`. -/
theorem norm_hessSndFst_L₂_sub_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (l₁ l₂ : H₁) (w₁ w₂ : H₂) : ‖hessSndFst L₂ l₁ w₁ - hessSndFst L₂ l₂ w₂‖ ≤
      ℓ₂₂ * ‖WithLp.toLp 2 (l₁, w₁) - WithLp.toLp 2 (l₂, w₂)‖ := by
  rw [hessSndFst_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _),
    hessSndFst_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)]
  exact norm_hessBlock_sub_le _ _ norm_sndLp_apply_le norm_inlLp_apply
    (mul_nonneg h.hℓ₂₂ (norm_nonneg _)) (h.L₂_lipHess.lipschitz_hessian _ _)

/-- Joint `ℓ₂₂`-Lipschitz bound for `hessSndSnd L₂` on `WithLp 2 (H₁ × H₂)`. -/
theorem norm_hessSndSnd_L₂_sub_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (l₁ l₂ : H₁) (w₁ w₂ : H₂) : ‖hessSndSnd L₂ l₁ w₁ - hessSndSnd L₂ l₂ w₂‖ ≤
      ℓ₂₂ * ‖WithLp.toLp 2 (l₁, w₁) - WithLp.toLp 2 (l₂, w₂)‖ := by
  rw [hessSndSnd_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _),
    hessSndSnd_eq_proj_hessianOperator h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)]
  exact norm_hessBlock_sub_le _ _ norm_sndLp_apply_le norm_inrLp_apply
    (mul_nonneg h.hℓ₂₂ (norm_nonneg _)) (h.L₂_lipHess.lipschitz_hessian _ _)

/-- Cross-block adjoint identity `(hessSndFst L₁ l w).adjoint = hessFstSnd L₁ l w`. -/
theorem adjoint_hessSndFst_L₁ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    (hessSndFst L₁ l w).adjoint = hessFstSnd L₁ l w :=
  adjoint_hessSndFst_of_isSymmetric h.L₁_lipGrad.differentiable
    (differentiable_gradient_prodEval_L₁ h _)
    (isSymmetric_hessianOperator_of_differentiableAt
      (Eventually.of_forall h.L₁_lipGrad.differentiable) (differentiable_gradient_prodEval_L₁ h _))

/-- Self-adjointness `(hessSndSnd L₁ l w).adjoint = hessSndSnd L₁ l w`. -/
theorem adjoint_hessSndSnd_L₁ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    (hessSndSnd L₁ l w).adjoint = hessSndSnd L₁ l w :=
  adjoint_hessSndSnd_of_isSymmetric h.L₁_lipGrad.differentiable
    (differentiable_gradient_prodEval_L₁ h _)
    (isSymmetric_hessianOperator_of_differentiableAt
      (Eventually.of_forall h.L₁_lipGrad.differentiable) (differentiable_gradient_prodEval_L₁ h _))

/-- Cross-block adjoint identity `(hessSndFst L₂ l w).adjoint = hessFstSnd L₂ l w`. -/
theorem adjoint_hessSndFst_L₂ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    (hessSndFst L₂ l w).adjoint = hessFstSnd L₂ l w :=
  adjoint_hessSndFst_of_isSymmetric h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _) (h.L₂_lipHess.isSymmetric_hessian _)

/-- Self-adjointness `(hessSndSnd L₂ l w).adjoint = hessSndSnd L₂ l w`. -/
theorem adjoint_hessSndSnd_L₂ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (w : H₂) :
    (hessSndSnd L₂ l w).adjoint = hessSndSnd L₂ l w :=
  adjoint_hessSndSnd_of_isSymmetric h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _) (h.L₂_lipHess.isSymmetric_hessian _)

private lemma hasFDerivAt_gradFst_of_differentiable {f : H₁ → H₂ → ℝ} {l : H₁} {w : H₂}
    (hf : Differentiable ℝ (prodEval f))
    (hg : DifferentiableAt ℝ (gradient (prodEval f)) (WithLp.toLp 2 (l, w))) :
    HasFDerivAt (fun p : H₁ × H₂ ↦ gradFst f p.1 p.2)
      ((hessFstFst f l w).comp (.fst ℝ H₁ H₂) + (hessFstSnd f l w).comp (.snd ℝ H₁ H₂)) (l, w) := by
  have hgrad_fd : HasFDerivAt (gradient (prodEval f))
      (TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))) (WithLp.toLp 2 (l, w)) := by
    rw [← TauCeti.fderiv_gradient]; exact hg.hasFDerivAt
  refine (((fstLp H₁ H₂).hasFDerivAt.comp (l, w) (hgrad_fd.comp (l, w)
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.hasFDerivAt
      (x := (l, w))))).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · change gradFst f p.1 p.2 = fstLp H₁ H₂ (gradient (prodEval f) (WithLp.toLp 2 (p.1, p.2)))
    rw [gradient_prodEval_eq (hf (WithLp.toLp 2 (p.1, p.2))), fstLp_apply]
  · rw [eProd_symm_eq_inlLp_add_inrLp]
    apply ContinuousLinearMap.ext; intro p
    simp [hessFstFst_eq_proj_hessianOperator hf hg, hessFstSnd_eq_proj_hessianOperator hf hg]

private lemma hasFDerivAt_gradSnd_of_differentiable {f : H₁ → H₂ → ℝ} {l : H₁} {w : H₂}
    (hf : Differentiable ℝ (prodEval f))
    (hg : DifferentiableAt ℝ (gradient (prodEval f)) (WithLp.toLp 2 (l, w))) :
    HasFDerivAt (fun p : H₁ × H₂ ↦ gradSnd f p.1 p.2)
      ((hessSndFst f l w).comp (.fst ℝ H₁ H₂) + (hessSndSnd f l w).comp (.snd ℝ H₁ H₂)) (l, w) := by
  have hgrad_fd : HasFDerivAt (gradient (prodEval f))
      (TauCeti.hessianOperator (prodEval f) (WithLp.toLp 2 (l, w))) (WithLp.toLp 2 (l, w)) := by
    rw [← TauCeti.fderiv_gradient]; exact hg.hasFDerivAt
  refine (((sndLp H₁ H₂).hasFDerivAt.comp (l, w) (hgrad_fd.comp (l, w)
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.hasFDerivAt
      (x := (l, w))))).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · change gradSnd f p.1 p.2 = sndLp H₁ H₂ (gradient (prodEval f) (WithLp.toLp 2 (p.1, p.2)))
    rw [gradient_prodEval_eq (hf (WithLp.toLp 2 (p.1, p.2))), sndLp_apply]
  · rw [eProd_symm_eq_inlLp_add_inrLp]
    apply ContinuousLinearMap.ext; intro p
    simp [hessSndFst_eq_proj_hessianOperator hf hg, hessSndSnd_eq_proj_hessianOperator hf hg]

/-- Joint Fréchet derivative of `(λ, w) ↦ gradFst L₁ λ w`. -/
theorem hasFDerivAt_gradFst_L₁ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁)
    (w : H₂) : HasFDerivAt (fun p : H₁ × H₂ ↦ gradFst L₁ p.1 p.2)
      ((hessFstFst L₁ l w).comp (.fst ℝ H₁ H₂) + (hessFstSnd L₁ l w).comp (.snd ℝ H₁ H₂)) (l, w) :=
  hasFDerivAt_gradFst_of_differentiable h.L₁_lipGrad.differentiable
    (differentiable_gradient_prodEval_L₁ h _)

/-- Joint Fréchet derivative of `(λ, w) ↦ gradSnd L₁ λ w`. -/
theorem hasFDerivAt_gradSnd_L₁ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁)
    (w : H₂) : HasFDerivAt (fun p : H₁ × H₂ ↦ gradSnd L₁ p.1 p.2)
      ((hessSndFst L₁ l w).comp (.fst ℝ H₁ H₂) + (hessSndSnd L₁ l w).comp (.snd ℝ H₁ H₂)) (l, w) :=
  hasFDerivAt_gradSnd_of_differentiable h.L₁_lipGrad.differentiable
    (differentiable_gradient_prodEval_L₁ h _)

/-- Joint Fréchet derivative of `(λ, w) ↦ gradFst L₂ λ w`. -/
theorem hasFDerivAt_gradFst_L₂ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁)
    (w : H₂) : HasFDerivAt (fun p : H₁ × H₂ ↦ gradFst L₂ p.1 p.2)
      ((hessFstFst L₂ l w).comp (.fst ℝ H₁ H₂) + (hessFstSnd L₂ l w).comp (.snd ℝ H₁ H₂)) (l, w) :=
  hasFDerivAt_gradFst_of_differentiable h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)

/-- Joint Fréchet derivative of `(λ, w) ↦ gradSnd L₂ λ w`. -/
theorem hasFDerivAt_gradSnd_L₂ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁)
    (w : H₂) : HasFDerivAt (fun p : H₁ × H₂ ↦ gradSnd L₂ p.1 p.2)
      ((hessSndFst L₂ l w).comp (.fst ℝ H₁ H₂) + (hessSndSnd L₂ l w).comp (.snd ℝ H₁ H₂)) (l, w) :=
  hasFDerivAt_gradSnd_of_differentiable h.L₂_lipGrad.differentiable
    (h.L₂_lipHess.differentiable_gradient _)

/-- Joint Fréchet derivative of `(λ, w) ↦ f λ w` on `H₁ × H₂` from differentiability of
`prodEval f`. -/
theorem hasFDerivAt_joint_of_prodEval {f : H₁ → H₂ → ℝ} {l : H₁} {w : H₂}
    (hf : DifferentiableAt ℝ (prodEval f) (WithLp.toLp 2 (l, w))) :
    HasFDerivAt (fun p : H₁ × H₂ ↦ f p.1 p.2)
      ((innerSL ℝ (gradFst f l w)).comp (.fst ℝ H₁ H₂) +
        (innerSL ℝ (gradSnd f l w)).comp (.snd ℝ H₁ H₂)) (l, w) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  have hfd : HasFDerivAt (prodEval f)
      (innerSL ℝ (WithLp.toLp 2 (gradFst f l w, gradSnd f l w))) (WithLp.toLp 2 (l, w)) := by
    rw [← gradient_prodEval_eq hf]; exact hasGradientAt_iff_hasFDerivAt_innerSL.1 hf.hasGradientAt
  refine ((hfd.comp (l, w) (e.symm.toContinuousLinearMap.hasFDerivAt (x := (l, w)))
    ).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ (prodEval_toLp f p.1 p.2).symm)
    ).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro p
  change ⟪WithLp.toLp 2 (gradFst f l w, gradSnd f l w), WithLp.toLp 2 (p.1, p.2)⟫ =
    ⟪gradFst f l w, p.1⟫ + ⟪gradSnd f l w, p.2⟫
  rw [WithLp.prod_inner_apply]

/-- Uniform `μ₂`-coercivity of the inner Hessian block `hessSndSnd L₂ l w`. -/
theorem coercive_hessSndSnd_L₂ (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (l : H₁) (w v : H₂) : μ₂ * ‖v‖ ^ 2 ≤ ⟪hessSndSnd L₂ l w v, v⟫ := by
  have hs : HasFDerivAt (gradSnd L₂ l) (hessSndSnd L₂ l w) w :=
    ((hasFDerivAt_gradSnd_L₂ h l w).comp w
      ((hasFDerivAt_const (𝕜 := ℝ) l w).prodMk (hasFDerivAt_id w))).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro u; simp)
  have hslice : HasFDerivAt (gradSnd L₂ l) (hessSndSnd L₂ l w) (w + (0 : ℝ) • v) := by
    simpa using hs
  let φ : ℝ → ℝ := fun t ↦ ⟪v, gradSnd L₂ l (w + t • v) - gradSnd L₂ l w⟫
  have hray : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hcomp : HasDerivAt (fun t : ℝ ↦ gradSnd L₂ l (w + t • v) - gradSnd L₂ l w)
      (hessSndSnd L₂ l w v) 0 := (hslice.comp_hasDerivAt 0 hray).sub_const (gradSnd L₂ l w)
  have hφ_deriv : HasDerivAt φ ⟪hessSndSnd L₂ l w v, v⟫ 0 := by
    simpa only [inner_zero_left, add_zero, real_inner_comm v] using
      (hasDerivAt_const (0 : ℝ) v).inner ℝ hcomp
  have hmono_grad : ∀ y₁ y₂ : H₂,
      μ₂ * ‖y₂ - y₁‖ ^ 2 ≤ ⟪gradSnd L₂ l y₂ - gradSnd L₂ l y₁, y₂ - y₁⟫ := fun y₁ y₂ ↦
    (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.2
        ((hasLipschitzGrad_L₂_snd h l).hasFDerivAt z))).1
      (h.L₂_strongConvex l) y₁ (mem_univ y₁) y₂ (mem_univ y₂)
  refine ge_of_tendsto hφ_deriv.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hm := hmono_grad w (w + t • v)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
    real_inner_smul_right, real_inner_comm v] at hm
  change μ₂ * (t ^ 2 * ‖v‖ ^ 2) ≤ t * φ t at hm
  rw [zero_add, show φ 0 = 0 by simp [φ], sub_zero, smul_eq_mul]
  have heq : (t ^ 2) * (t⁻¹ * φ t) = t * φ t := by
    rw [show (t ^ 2) * (t⁻¹ * φ t) = t * (t * t⁻¹) * φ t by ring, mul_inv_cancel₀ ht.ne', mul_one]
  exact le_of_mul_le_mul_left (by linarith : (t ^ 2) * (μ₂ * ‖v‖ ^ 2) ≤ (t ^ 2) * (t⁻¹ * φ t))
    (sq_pos_of_pos ht)

/-- Uniform `(μ₂ * α / 2)`-coercivity of `hessSndSnd L₁ l w + α • hessSndSnd L₂ l w` for
`2 * ℓ₁₁ / μ₂ < α`. -/
theorem coercive_hessSndSnd_penalized (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) (w v : H₂) :
    (μ₂ * α / 2) * ‖v‖ ^ 2 ≤ ⟪(hessSndSnd L₁ l w + α • hessSndSnd L₂ l w) v, v⟫ := by
  have hα0 : 0 ≤ α := (div_nonneg (mul_nonneg zero_le_two h.hℓ₁₁) h.hμ₂.le).trans hα.le
  have h2 := mul_le_mul_of_nonneg_left (coercive_hessSndSnd_L₂ h l w v) hα0
  have h1_abs : |⟪hessSndSnd L₁ l w v, v⟫| ≤ ℓ₁₁ * ‖v‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      (((hessSndSnd L₁ l w).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (norm_hessSndSnd_L₁_le h l w) (norm_nonneg v))) (norm_nonneg v)).trans_eq (by ring))
  have hlt : 2 * ℓ₁₁ < μ₂ * α := by linarith [(div_lt_iff₀ h.hμ₂).1 hα]
  have hsq := mul_le_mul_of_nonneg_right (by linarith : μ₂ * α / 2 ≤ α * μ₂ - ℓ₁₁) (sq_nonneg ‖v‖)
  simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
  linarith [(abs_le.1 h1_abs).1]

end BlockHessianDefs

section RingInverseHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma comp_ringInverse_of_coercive {H : F →L[ℝ] F} {μ : ℝ} (hμ : 0 < μ)
    (hcoer : ∀ v : F, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) : H.comp (Ring.inverse H) = .id ℝ F := by
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
    Ring.mul_inverse_cancel H (ContinuousLinearMap.isUnit_of_coercive H hμ (by simpa using hcoer))

private lemma ringInverse_comp_of_coercive {H : F →L[ℝ] F} {μ : ℝ} (hμ : 0 < μ)
    (hcoer : ∀ v : F, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) : (Ring.inverse H).comp H = .id ℝ F := by
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
    Ring.inverse_mul_cancel H (ContinuousLinearMap.isUnit_of_coercive H hμ (by simpa using hcoer))

private lemma comp_neg_ringInverse_comp_of_coercive {H : F →L[ℝ] F} {K D : E →L[ℝ] F} {μ : ℝ}
    (hμ : 0 < μ) (hcoer : ∀ v : F, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) (hD : D = -((Ring.inverse H).comp K)) :
    H.comp D = -K := by
  rw [hD, ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc,
    comp_ringInverse_of_coercive hμ hcoer, ContinuousLinearMap.id_comp]

end RingInverseHelpers

section LowerAndPenalizedOpt

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}

/-- Implicit Fréchet derivative of the lower-level optimal response `lowerOpt L₂` at `l`. -/
theorem hasFDerivAt_lowerOpt (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    HasFDerivAt (lowerOpt L₂) (-((Ring.inverse (hessSndSnd L₂ l (lowerOpt L₂ l))).comp
      (hessSndFst L₂ l (lowerOpt L₂ l)))) l :=
  TauCeti.hasFDerivAt_implicit_of_coercive (gy := fun p : H₁ × H₂ ↦ gradSnd L₂ p.1 p.2)
    h.hμ₂ (coercive_hessSndSnd_L₂ h l (lowerOpt L₂ l))
    (Eventually.of_forall (gradSnd_L₂_lowerOpt_eq_zero h))
    ⟨ℓ₂₁ / μ₂, div_nonneg h.hℓ₂₁ h.hμ₂.le,
      Eventually.of_forall fun l' ↦ norm_lowerOpt_sub_le h l' l⟩
    (hasFDerivAt_gradSnd_L₂ h l (lowerOpt L₂ l))

/-- Explicit formula for `fderiv ℝ (lowerOpt L₂) l`. -/
theorem fderiv_lowerOpt_eq (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    fderiv ℝ (lowerOpt L₂) l = -((Ring.inverse (hessSndSnd L₂ l (lowerOpt L₂ l))).comp
      (hessSndFst L₂ l (lowerOpt L₂ l))) :=
  (hasFDerivAt_lowerOpt h l).fderiv

/-- Operator-norm bound `‖fderiv ℝ (lowerOpt L₂) l‖ ≤ ℓ₂₁ / μ₂`. -/
theorem norm_fderiv_lowerOpt_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    ‖fderiv ℝ (lowerOpt L₂) l‖ ≤ ℓ₂₁ / μ₂ :=
  norm_fderiv_le_of_lip' ℝ (div_nonneg h.hℓ₂₁ h.hμ₂.le)
    (Eventually.of_forall fun l' ↦ norm_lowerOpt_sub_le h l' l)

/-- Condition-number bound `‖fderiv ℝ (lowerOpt L₂) l‖ ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂`. -/
theorem norm_fderiv_lowerOpt_le_condNum (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (l : H₁) : ‖fderiv ℝ (lowerOpt L₂) l‖ ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ :=
  (norm_fderiv_lowerOpt_le h l).trans
    (by rw [condNum_def]; exact div_le_div_of_nonneg_right le_lipMax.2.2.1 h.hμ₂.le)

/-- **Bilevel hypergradient chain rule** (eq. `\eqref{equ:hyper:grad}`). -/
theorem hasGradientAt_bilevelObj (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    HasGradientAt (bilevelObj L₁ L₂)
      (gradFst L₁ l (lowerOpt L₂ l) - (hessFstSnd L₂ l (lowerOpt L₂ l))
        (Ring.inverse (hessSndSnd L₂ l (lowerOpt L₂ l)) (gradSnd L₁ l (lowerOpt L₂ l)))) l := by
  have hg := TauCeti.hasGradientAt_comp_implicit_of_coercive_selfAdjoint
    (gy := fun p : H₁ × H₂ ↦ gradSnd L₂ p.1 p.2) (f := fun p : H₁ × H₂ ↦ L₁ p.1 p.2)
    h.hμ₂ (coercive_hessSndSnd_L₂ h l (lowerOpt L₂ l))
    (adjoint_hessSndSnd_L₂ h l (lowerOpt L₂ l))
    (Eventually.of_forall (gradSnd_L₂_lowerOpt_eq_zero h))
    ⟨ℓ₂₁ / μ₂, div_nonneg h.hℓ₂₁ h.hμ₂.le,
      Eventually.of_forall fun l' ↦ norm_lowerOpt_sub_le h l' l⟩
    (hasFDerivAt_gradSnd_L₂ h l (lowerOpt L₂ l))
    (hasFDerivAt_joint_of_prodEval (h.L₁_lipGrad.differentiable _))
  rw [adjoint_hessSndFst_L₂ h l (lowerOpt L₂ l)] at hg
  exact hg.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ bilevelObj_def L₁ L₂ x)

/-- Explicit formula for `gradient (bilevelObj L₁ L₂) l` (eq. `\eqref{equ:hyper:grad}`). -/
theorem gradient_bilevelObj_eq (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    gradient (bilevelObj L₁ L₂) l = gradFst L₁ l (lowerOpt L₂ l) -
      (hessFstSnd L₂ l (lowerOpt L₂ l))
        (Ring.inverse (hessSndSnd L₂ l (lowerOpt L₂ l)) (gradSnd L₁ l (lowerOpt L₂ l))) :=
  (hasGradientAt_bilevelObj h l).gradient

/-- **Lemma 6**: sharp Jacobian Lipschitz continuity of the
lower-level optimal response `lowerOpt L₂`. -/
theorem norm_fderiv_lowerOpt_sub_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (l₁ l₂ : H₁) : ‖fderiv ℝ (lowerOpt L₂) l₁ - fderiv ℝ (lowerOpt L₂) l₂‖ ≤
      (ℓ₂₂ / μ₂) * (1 + ℓ₂₁ / μ₂) ^ 2 * ‖l₁ - l₂‖ := by
  set w₁ := lowerOpt L₂ l₁; set w₂ := lowerOpt L₂ l₂
  set H₁_op := hessSndSnd L₂ l₁ w₁; set H₂_op := hessSndSnd L₂ l₂ w₂
  set K₁_op := hessSndFst L₂ l₁ w₁; set K₂_op := hessSndFst L₂ l₂ w₂
  set D₁ := fderiv ℝ (lowerOpt L₂) l₁; set D₂ := fderiv ℝ (lowerOpt L₂) l₂
  have hHD₁ := comp_neg_ringInverse_comp_of_coercive h.hμ₂ (coercive_hessSndSnd_L₂ h l₁ w₁)
    (fderiv_lowerOpt_eq h l₁)
  have hHD₂ := comp_neg_ringInverse_comp_of_coercive h.hμ₂ (coercive_hessSndSnd_L₂ h l₂ w₂)
    (fderiv_lowerOpt_eq h l₂)
  have hrel : H₁_op.comp (D₁ - D₂) = -(K₁_op - K₂_op) - (H₁_op - H₂_op).comp D₂ := by
    apply ContinuousLinearMap.ext; intro u
    have h1 := DFunLike.congr_fun hHD₁ u; have h2 := DFunLike.congr_fun hHD₂ u
    simp only [ContinuousLinearMap.comp_apply, sub_apply, neg_apply] at h1 h2 ⊢
    rw [map_sub, h1, show H₁_op (D₂ u) = (H₁_op (D₂ u) - H₂_op (D₂ u)) + H₂_op (D₂ u) by abel, h2]
    abel
  have hdiff_eq : D₁ - D₂ =
      (Ring.inverse H₁_op).comp (-(K₁_op - K₂_op) - (H₁_op - H₂_op).comp D₂) := by
    rw [← hrel, ← ContinuousLinearMap.comp_assoc,
      ringInverse_comp_of_coercive h.hμ₂ (coercive_hessSndSnd_L₂ h l₁ w₁),
      ContinuousLinearMap.id_comp]
  have hdist : ‖WithLp.toLp 2 (l₁, w₁) - WithLp.toLp 2 (l₂, w₂)‖ ≤ (1 + ℓ₂₁ / μ₂) * ‖l₁ - l₂‖ :=
    (norm_toLp_sub_toLp_le_add l₁ l₂ w₁ w₂).trans (by linarith [norm_lowerOpt_sub_le h l₁ l₂])
  have hK_lip := (norm_hessSndFst_L₂_sub_le h l₁ l₂ w₁ w₂).trans
    (mul_le_mul_of_nonneg_left hdist h.hℓ₂₂)
  have hH_lip := (norm_hessSndSnd_L₂_sub_le h l₁ l₂ w₁ w₂).trans
    (mul_le_mul_of_nonneg_left hdist h.hℓ₂₂)
  have hrhs : ‖-(K₁_op - K₂_op) - (H₁_op - H₂_op).comp D₂‖ ≤
      ℓ₂₂ * (1 + ℓ₂₁ / μ₂) ^ 2 * ‖l₁ - l₂‖ := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
    refine (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_
    exact (add_le_add hK_lip (mul_le_mul hH_lip (norm_fderiv_lowerOpt_le h l₂) (norm_nonneg _)
      (mul_nonneg h.hℓ₂₂ (mul_nonneg (by positivity [h.hℓ₂₁, h.hμ₂.le])
        (norm_nonneg _))))).trans_eq (by ring)
  have hinv := TauCeti.norm_ringInverse_le_of_coercive H₁_op h.hμ₂
    (coercive_hessSndSnd_L₂ h l₁ w₁)
  rw [hdiff_eq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hinv hrhs (norm_nonneg _) (inv_nonneg.2 h.hμ₂.le)).trans_eq (by ring))

/-- Condition-number form of Lemma 6: `fderiv ℝ (lowerOpt L₂)`
is `κ * (1 + κ) ^ 2`-Lipschitz where `κ = condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂`. -/
theorem lipschitz_fderiv_lowerOpt_condNum (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (l₁ l₂ : H₁) : ‖fderiv ℝ (lowerOpt L₂) l₁ - fderiv ℝ (lowerOpt L₂) l₂‖ ≤
      condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ * (1 + condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 2 * ‖l₁ - l₂‖ := by
  refine (norm_fderiv_lowerOpt_sub_le h l₁ l₂).trans ?_
  have h22 : ℓ₂₂ / μ₂ ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
    rw [condNum_def]; exact div_le_div_of_nonneg_right le_lipMax.2.2.2 h.hμ₂.le
  have h21 : ℓ₂₁ / μ₂ ≤ condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
    rw [condNum_def]; exact div_le_div_of_nonneg_right le_lipMax.2.2.1 h.hμ₂.le
  have hsq : (1 + ℓ₂₁ / μ₂) ^ 2 ≤ (1 + condNum ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg h.hℓ₂₁ h.hμ₂.le)) (by linarith) 2
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h22 hsq (sq_nonneg _) (condNum_nonneg h)) (norm_nonneg _)

/-- Implicit Fréchet derivative of `penalizedOpt L₁ L₂ α` at `l` for `2 * ℓ₁₁ / μ₂ < α`. -/
theorem hasFDerivAt_penalizedOpt (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    HasFDerivAt (penalizedOpt L₁ L₂ α)
      (-((Ring.inverse (hessSndSnd L₁ l (penalizedOpt L₁ L₂ α l) +
            α • hessSndSnd L₂ l (penalizedOpt L₁ L₂ α l))).comp
          (hessSndFst L₁ l (penalizedOpt L₁ L₂ α l) +
            α • hessSndFst L₂ l (penalizedOpt L₁ L₂ α l)))) l := by
  have hα' : ℓ₁₁ / μ₂ < α :=
    (div_le_div_of_nonneg_right (by linarith [h.hℓ₁₁]) h.hμ₂.le).trans_lt hα
  have hαpos : 0 < α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt hα'
  set wα : H₂ := penalizedOpt L₁ L₂ α l
  have hgy : HasFDerivAt (fun p : H₁ × H₂ ↦ gradSnd L₁ p.1 p.2 + α • gradSnd L₂ p.1 p.2)
      ((hessSndFst L₁ l wα + α • hessSndFst L₂ l wα).comp (.fst ℝ H₁ H₂) +
        (hessSndSnd L₁ l wα + α • hessSndSnd L₂ l wα).comp (.snd ℝ H₁ H₂)) (l, wα) := by
    refine ((hasFDerivAt_gradSnd_L₁ h l wα).add
      ((hasFDerivAt_gradSnd_L₂ h l wα).const_smul α)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply]; module
  exact TauCeti.hasFDerivAt_implicit_of_coercive
    (gy := fun p : H₁ × H₂ ↦ gradSnd L₁ p.1 p.2 + α • gradSnd L₂ p.1 p.2)
    (half_pos (mul_pos h.hμ₂ hαpos)) (coercive_hessSndSnd_penalized h hα l wα)
    (Eventually.of_forall (gradSnd_penalizedOpt_eq_zero h hα'))
    ⟨1 + 2 * (ℓ₂₁ / μ₂), by positivity [h.hℓ₂₁, h.hμ₂.le],
      Eventually.of_forall fun l' ↦ norm_penalizedOpt_sub_le h hα l' l⟩ hgy

/-- Explicit formula for `fderiv ℝ (penalizedOpt L₁ L₂ α) l` when `2 * ℓ₁₁ / μ₂ < α`. -/
theorem fderiv_penalizedOpt_eq (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    fderiv ℝ (penalizedOpt L₁ L₂ α) l =
      -((Ring.inverse (hessSndSnd L₁ l (penalizedOpt L₁ L₂ α l) +
          α • hessSndSnd L₂ l (penalizedOpt L₁ L₂ α l))).comp
        (hessSndFst L₁ l (penalizedOpt L₁ L₂ α l) +
          α • hessSndFst L₂ l (penalizedOpt L₁ L₂ α l))) :=
  (hasFDerivAt_penalizedOpt h hα l).fderiv

/-- Operator-norm bound `‖fderiv ℝ (penalizedOpt L₁ L₂ α) l‖ ≤ 1 + 2 * (ℓ₂₁ / μ₂)` for
`2 * ℓ₁₁ / μ₂ < α`. -/
theorem norm_fderiv_penalizedOpt_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    ‖fderiv ℝ (penalizedOpt L₁ L₂ α) l‖ ≤ 1 + 2 * (ℓ₂₁ / μ₂) :=
  norm_fderiv_le_of_lip' ℝ (by positivity [h.hℓ₂₁, h.hμ₂.le])
    (Eventually.of_forall fun l' ↦ norm_penalizedOpt_sub_le h hα l' l)

/-- Crucial `α`-cancellation bound on `fderiv ℝ (penalizedOpt L₁ L₂ α) l - fderiv ℝ (lowerOpt L₂) l`
for `2 * ℓ₁₁ / μ₂ < α`, requiring zero Hessian-Lipschitzness of `L₁`. -/
theorem norm_mul_fderiv_penalizedOpt_sub_lowerOpt_le
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) :
    α * ‖fderiv ℝ (penalizedOpt L₁ L₂ α) l - fderiv ℝ (lowerOpt L₂) l‖ ≤
      (2 / μ₂) * (ℓ₁₁ + ℓ₂₂ * (ℓ₁₀ / μ₂)) * (1 + ℓ₂₁ / μ₂) := by
  have hα' : ℓ₁₁ / μ₂ < α :=
    (div_le_div_of_nonneg_right (by linarith [h.hℓ₁₁]) h.hμ₂.le).trans_lt hα
  have hαpos : 0 < α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt hα'
  have hμpos : 0 < μ₂ * α / 2 := half_pos (mul_pos h.hμ₂ hαpos)
  set wα := penalizedOpt L₁ L₂ α l; set wstar := lowerOpt L₂ l
  set Hα := hessSndSnd L₁ l wα + α • hessSndSnd L₂ l wα
  set Dα := fderiv ℝ (penalizedOpt L₁ L₂ α) l; set Dstar := fderiv ℝ (lowerOpt L₂) l
  have hHDα := comp_neg_ringInverse_comp_of_coercive hμpos
    (coercive_hessSndSnd_penalized h hα l wα) (fderiv_penalizedOpt_eq h hα l)
  have hHDstar := comp_neg_ringInverse_comp_of_coercive h.hμ₂
    (coercive_hessSndSnd_L₂ h l wstar) (fderiv_lowerOpt_eq h l)
  set R₁ : H₁ →L[ℝ] H₂ := hessSndFst L₁ l wα + (hessSndSnd L₁ l wα).comp Dstar
  set R₂ : H₁ →L[ℝ] H₂ := (hessSndFst L₂ l wα - hessSndFst L₂ l wstar) +
    (hessSndSnd L₂ l wα - hessSndSnd L₂ l wstar).comp Dstar
  have hrel : Hα.comp (Dα - Dstar) = -R₁ - α • R₂ := by
    apply ContinuousLinearMap.ext; intro u
    have h1 := DFunLike.congr_fun hHDα u; have h2 := DFunLike.congr_fun hHDstar u
    simp only [Hα, R₁, R₂, ContinuousLinearMap.comp_apply, sub_apply, add_apply, neg_apply,
      smul_apply] at h1 h2 ⊢
    rw [map_sub, map_sub, smul_sub, eq_sub_of_add_eq h1, h2]; module
  have hdiff_eq : Dα - Dstar = (Ring.inverse Hα).comp (-R₁ - α • R₂) := by
    rw [← hrel, ← ContinuousLinearMap.comp_assoc,
      ringInverse_comp_of_coercive hμpos (coercive_hessSndSnd_penalized h hα l wα),
      ContinuousLinearMap.id_comp]
  have hDstar_le : ‖Dstar‖ ≤ ℓ₂₁ / μ₂ := norm_fderiv_lowerOpt_le h l
  have hR₁_le : ‖R₁‖ ≤ ℓ₁₁ * (1 + ℓ₂₁ / μ₂) :=
    ((norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))).trans
      ((add_le_add (norm_hessSndFst_L₁_le h l wα)
        (mul_le_mul (norm_hessSndSnd_L₁_le h l wα) hDstar_le (norm_nonneg _) h.hℓ₁₁)).trans_eq
        (by ring))
  have hk : ‖hessSndFst L₂ l wα - hessSndFst L₂ l wstar‖ ≤ ℓ₂₂ * ‖wα - wstar‖ := by
    simpa only [norm_toLp_sub_toLp_snd] using norm_hessSndFst_L₂_sub_le h l l wα wstar
  have hh : ‖hessSndSnd L₂ l wα - hessSndSnd L₂ l wstar‖ ≤ ℓ₂₂ * ‖wα - wstar‖ := by
    simpa only [norm_toLp_sub_toLp_snd] using norm_hessSndSnd_L₂_sub_le h l l wα wstar
  have hR₂_le : ‖R₂‖ ≤ ℓ₂₂ * ‖wα - wstar‖ * (1 + ℓ₂₁ / μ₂) :=
    ((norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))).trans
      ((add_le_add hk (mul_le_mul hh hDstar_le (norm_nonneg _)
        (mul_nonneg h.hℓ₂₂ (norm_nonneg _)))).trans_eq (by ring))
  have hαw : α * ‖wα - wstar‖ ≤ ℓ₁₀ / μ₂ :=
    (mul_le_mul_of_nonneg_left (norm_penalizedOpt_sub_lowerOpt_le h hα l) hαpos.le).trans_eq
      (mul_div_cancel₀ _ hαpos.ne')
  have hαR₂_le : ‖α • R₂‖ ≤ ℓ₂₂ * (ℓ₁₀ / μ₂) * (1 + ℓ₂₁ / μ₂) := by
    rw [norm_smul, Real.norm_of_nonneg hαpos.le]
    exact (mul_le_mul_of_nonneg_left hR₂_le hαpos.le).trans
      ((by ring : α * (ℓ₂₂ * ‖wα - wstar‖ * (1 + ℓ₂₁ / μ₂)) =
        ℓ₂₂ * (α * ‖wα - wstar‖) * (1 + ℓ₂₁ / μ₂)).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαw h.hℓ₂₂)
          (by positivity [h.hℓ₂₁, h.hμ₂.le])))
  have hrhs_le : ‖-R₁ - α • R₂‖ ≤ (ℓ₁₁ + ℓ₂₂ * (ℓ₁₀ / μ₂)) * (1 + ℓ₂₁ / μ₂) := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
    exact (add_le_add hR₁_le hαR₂_le).trans_eq (by ring)
  have hinv := TauCeti.norm_ringInverse_le_of_coercive Hα hμpos
    (coercive_hessSndSnd_penalized h hα l wα)
  have hsub_le : ‖Dα - Dstar‖ ≤
      (μ₂ * α / 2)⁻¹ * ((ℓ₁₁ + ℓ₂₂ * (ℓ₁₀ / μ₂)) * (1 + ℓ₂₁ / μ₂)) := by
    rw [hdiff_eq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hinv hrhs_le (norm_nonneg _) (inv_nonneg.2 hμpos.le))
  have hcancel : α * (μ₂ * α / 2)⁻¹ = 2 / μ₂ := by field_simp [h.hμ₂.ne', hαpos.ne']
  exact (mul_le_mul_of_nonneg_left hsub_le hαpos.le).trans_eq
    (by rw [← mul_assoc, hcancel, mul_assoc])

end LowerAndPenalizedOpt

end Papers.arxiv_2406_19976
