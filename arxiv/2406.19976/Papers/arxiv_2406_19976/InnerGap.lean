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

public import Papers.arxiv_2406_19976.MinimaxProperties
public import Papers.arxiv_2406_19976.Algorithm

import PaperLib.Optimization.Convex.WeightedInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Inner Optimality Gaps, Danskin Smoothness, and One-Step Auxiliary Descent

Product-space smoothness and `L²` integrability utilities, Danskin smoothness of `min_u L₂(λ, u)`,
Polyak-Łojasiewicz and one-step conditional descent bounds for the auxiliary inner gap
`L₂(λ_k, u_k) - L₂(λ_k, u_*(λ_k))`, primal envelope gap bounds for `Φ^α(λ, w) - Γ^α(λ)`, outer
gradient mismatch bounds, and the initial reduced objective suboptimality bound.

## Main declarations

* `Papers.arxiv_2406_19976.hasLipschitzGrad_prodEval_fst_only`,
  `Papers.arxiv_2406_19976.integrable_comp_of_hasLipschitzGrad`,
  `Papers.arxiv_2406_19976.memLp_toLp_prod`: product smoothness and `L²` integrability helpers.
* `Papers.arxiv_2406_19976.minL₂Obj`, `Papers.arxiv_2406_19976.minL₂Obj_eq_iInf`,
  `Papers.arxiv_2406_19976.hasLipschitzGrad_minL₂Obj`: inner value function smoothness.
* `Papers.arxiv_2406_19976.auxGap`, `Papers.arxiv_2406_19976.auxGapSmoothConst`,
  `Papers.arxiv_2406_19976.two_mul_auxGap_le_norm_gradSnd_sq`,
  `Papers.arxiv_2406_19976.hasLipschitzGrad_prodEval_auxGap`,
  `Papers.arxiv_2406_19976.norm_gradFst_auxGap_le`,
  `Papers.arxiv_2406_19976.ScaleBiOIterate.auxGap_integrable`,
  `Papers.arxiv_2406_19976.ScaleBiOIterate.condExp_auxGap_step_ae_le`: auxiliary gap bounds.
* `Papers.arxiv_2406_19976.primalGap`, `Papers.arxiv_2406_19976.mul_primalGap_le_norm_wGrad_sq`,
  `Papers.arxiv_2406_19976.norm_outerGrad_mismatch_sq_le`,
  `Papers.arxiv_2406_19976.minimaxReducedObj_sub_ciInf_le`: primal gap, outer gradient mismatch,
  and initial reduced gap bounds.

## Source correspondence

From `acl_latex.tex` (`arXiv:2406.19976v2`), Appendix D
(`acl_latex.tex:880-1043`): inner auxiliary gap smoothness and conditional one-step descent, primal
envelope quadratic growth/PL bounds, outer gradient approximation error, and initial reduced gap.
-/

noncomputable section

public section

namespace Papers.arxiv_2406_19976

open MeasureTheory PaperLib.Optimization Set
open scoped ENNReal RealInnerProductSpace

section ProductSmoothnessAndIntegrability

private lemma norm_toLp_sub_fst {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] (l₁ l₂ : H₁) (u : H₂) :
    ‖WithLp.toLp 2 (l₁, u) - WithLp.toLp 2 (l₂, u)‖ = ‖l₁ - l₂‖ := by
  have hsq : ‖WithLp.toLp 2 (l₁, u) - WithLp.toLp 2 (l₂, u)‖ ^ 2 = ‖l₁ - l₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma norm_toLp_sub_snd {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] (l : H₁) (u₁ u₂ : H₂) :
    ‖WithLp.toLp 2 (l, u₁) - WithLp.toLp 2 (l, u₂)‖ = ‖u₁ - u₂‖ := by
  have hsq : ‖WithLp.toLp 2 (l, u₁) - WithLp.toLp 2 (l, u₂)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma norm_toLp_sub_le_add {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] (l₁ l₂ : H₁) (u₁ u₂ : H₂) :
    ‖WithLp.toLp 2 (l₁, u₁) - WithLp.toLp 2 (l₂, u₂)‖ ≤ ‖l₁ - l₂‖ + ‖u₁ - u₂‖ := by
  have hsq : ‖WithLp.toLp 2 (l₁, u₁) - WithLp.toLp 2 (l₂, u₂)‖ ^ 2 ≤
      (‖l₁ - l₂‖ + ‖u₁ - u₂‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [norm_nonneg (l₁ - l₂), norm_nonneg (u₁ - u₂)]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1 hsq

private lemma toLp_eq_inl_add_inr {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (x : H₁) (y : H₂) :
    WithLp.toLp 2 (x, y) =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ H₁ H₂)) x +
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ H₁ H₂)) y := by
  apply (WithLp.equiv 2 (H₁ × H₂)).injective; simp

/-- Lifting an `L`-smooth function `g : H₁ → ℝ` of the first coordinate alone to the `L²` product
space `WithLp 2 (H₁ × H₂)` preserves the gradient Lipschitz constant `L`. -/
theorem hasLipschitzGrad_prodEval_fst_only {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {L : ℝ} {g : H₁ → ℝ} {dg : H₁ → H₁}
    (hg : TauCeti.HasLipschitzGrad L g dg) :
    TauCeti.HasLipschitzGrad L (prodEval (fun l (_ : H₂) ↦ g l))
      (fun z ↦ WithLp.toLp 2 (dg z.fst, (0 : H₂))) := by
  let π₁ : WithLp 2 (H₁ × H₂) →L[ℝ] H₁ :=
    (ContinuousLinearMap.fst ℝ H₁ H₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap
  refine ⟨hg.nonneg, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · refine (((hg.hasFDerivAt z.fst).comp z π₁.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [prodEval_def])).congr_fderiv ?_
    ext v; simp [π₁]
  · rw [norm_toLp_sub_fst]
    have hsq : ‖z₁.fst - z₂.fst‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
    exact (hg.lipschitz z₁.fst z₂.fst).trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq) hg.nonneg)

/-- On a probability space, composing an `L`-smooth function `f : E → ℝ` with an `L²` random
vector `X : Ω → E` yields an integrable real random variable. -/
theorem integrable_comp_of_hasLipschitzGrad {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℝ} {f : E → ℝ} {g : E → E} {X : Ω → E}
    (hf : TauCeti.HasLipschitzGrad L f g) (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ f (X ω)) μ := by
  have hX_int : Integrable X μ := memLp_one_iff_integrable.1 (hX.mono_exponent one_le_two)
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX
  have hdom : Integrable (fun ω ↦ |f 0| + ‖g 0‖ * ‖X ω‖ + L / 2 * ‖X ω‖ ^ 2) μ :=
    ((integrable_const |f 0|).add (hX_int.norm.const_mul ‖g 0‖)).add (hX_sq.const_mul (L / 2))
  refine hdom.mono' (hf.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_
  filter_upwards with ω
  have hquad := hf.abs_sub_sub_inner_le 0 (X ω)
  rw [sub_zero] at hquad
  have htri : |f (X ω)| ≤ |f (X ω) - f 0 - ⟪g 0, X ω⟫| + |f 0| + |⟪g 0, X ω⟫| := by
    calc |f (X ω)|
        = |((f (X ω) - f 0 - ⟪g 0, X ω⟫) + f 0) + ⟪g 0, X ω⟫| := by ring_nf
      _ ≤ |(f (X ω) - f 0 - ⟪g 0, X ω⟫) + f 0| + |⟪g 0, X ω⟫| := abs_add_le _ _
      _ ≤ |f (X ω) - f 0 - ⟪g 0, X ω⟫| + |f 0| + |⟪g 0, X ω⟫| :=
          add_le_add (abs_add_le _ _) le_rfl
  rw [Real.norm_eq_abs]
  linarith [abs_real_inner_le_norm (g 0) (X ω)]

/-- Pairing two `L²` random vectors into `WithLp 2 (H₁ × H₂)` preserves `MemLp · 2 μ`. -/
theorem memLp_toLp_prod {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → H₁} {Y : Ω → H₂}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    MemLp (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) 2 μ := by
  let ι₁ : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H₁ H₂)
  let ι₂ : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H₁ H₂)
  rw [show (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) = (ι₁ ∘ X) + (ι₂ ∘ Y) from
    funext fun ω ↦ toLp_eq_inl_add_inr (X ω) (Y ω)]
  exact (ι₁.comp_memLp' hX).add (ι₂.comp_memLp' hY)

end ProductSmoothnessAndIntegrability

section DefinitionsAndConstants

/-- Lower-level optimal value function `min_u L₂(λ, u) = L₂(λ, u_*(λ))`. -/
def minL₂Obj {H₁ H₂ : Type*} [Zero H₂] (L₂ : H₁ → H₂ → ℝ) (l : H₁) : ℝ :=
  L₂ l (lowerOpt L₂ l)

/-- Defining formula for `minL₂Obj`. -/
theorem minL₂Obj_def {H₁ H₂ : Type*} [Zero H₂] (L₂ : H₁ → H₂ → ℝ) (l : H₁) :
    minL₂Obj L₂ l = L₂ l (lowerOpt L₂ l) := by rfl

/-- Auxiliary inner optimality gap `G(λ, u) = L₂(λ, u) - L₂(λ, u_*(λ))`. -/
def auxGap {H₁ H₂ : Type*} [Zero H₂] (L₂ : H₁ → H₂ → ℝ) (l : H₁) (u : H₂) : ℝ :=
  L₂ l u - L₂ l (lowerOpt L₂ l)

/-- Defining formula for `auxGap`. -/
theorem auxGap_def {H₁ H₂ : Type*} [Zero H₂] (L₂ : H₁ → H₂ → ℝ) (l : H₁) (u : H₂) :
    auxGap L₂ l u = L₂ l u - L₂ l (lowerOpt L₂ l) := by rfl

/-- Joint gradient Lipschitz constant `2 * ℓ₂₁ + ℓ₂₁ * ℓ₂₁ / μ₂` of `auxGap L₂`. -/
def auxGapSmoothConst (ℓ₂₁ μ₂ : ℝ) : ℝ :=
  2 * ℓ₂₁ + ℓ₂₁ * ℓ₂₁ / μ₂

/-- Defining formula for `auxGapSmoothConst`. -/
theorem auxGapSmoothConst_def (ℓ₂₁ μ₂ : ℝ) :
    auxGapSmoothConst ℓ₂₁ μ₂ = 2 * ℓ₂₁ + ℓ₂₁ * ℓ₂₁ / μ₂ := by rfl

/-- Nonnegativity of `auxGapSmoothConst` for nonnegative `ℓ₂₁, μ₂`. -/
theorem auxGapSmoothConst_nonneg {ℓ₂₁ μ₂ : ℝ} (hℓ₂₁ : 0 ≤ ℓ₂₁) (hμ₂ : 0 ≤ μ₂) :
    0 ≤ auxGapSmoothConst ℓ₂₁ μ₂ := by
  rw [auxGapSmoothConst_def]; positivity

/-- Primal envelope optimality gap `F(λ, w) = Φ^α(λ, w) - Γ^α(λ)`. -/
def primalGap {H₁ H₂ : Type*} [Zero H₂]
    (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) (w : H₂) : ℝ :=
  upperEnvelope L₁ L₂ α l w - minimaxReducedObj L₁ L₂ α l

/-- Defining formula for `primalGap`. -/
theorem primalGap_def {H₁ H₂ : Type*} [Zero H₂]
    (L₁ L₂ : H₁ → H₂ → ℝ) (α : ℝ) (l : H₁) (w : H₂) :
    primalGap L₁ L₂ α l w = upperEnvelope L₁ L₂ α l w - minimaxReducedObj L₁ L₂ α l := by rfl

end DefinitionsAndConstants

section DeterministicGapBounds

private lemma two_mul_sub_le_norm_grad_sq_of_strongConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {τ : ℝ} (hτ : 0 < τ) {f : E → ℝ} {g : E → E} {x xStar : E}
    (hf : StrongConvexOn Set.univ τ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    2 * τ * (f x - f xStar) ≤ ‖g x‖ ^ 2 := by
  have hlow := hf.add_inner_add_half_le_of_hasFDerivAt hd xStar
  have hcs : -⟪g x, xStar - x⟫ ≤ ‖g x‖ * ‖xStar - x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm (g x) (xStar - x))
  have hgap : f x - f xStar ≤ ‖g x‖ * ‖xStar - x‖ - τ / 2 * ‖xStar - x‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgap (mul_pos zero_lt_two hτ).le
  nlinarith [sq_nonneg (‖g x‖ - τ * ‖xStar - x‖)]

private lemma hasLipschitzGrad_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L₁ L₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x - f₂ x) (fun x ↦ g₁ x - g₂ x) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ((h₁.hasFDerivAt x).sub (h₂.hasFDerivAt x)).congr_fderiv ?_
    ext v; simp
  · rw [show (g₁ x - g₂ x) - (g₁ y - g₂ y) = (g₁ x - g₁ y) - (g₂ x - g₂ y) by abel]
    exact (norm_sub_le _ _).trans
      ((add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)).trans_eq (by ring))

private lemma div_lt_of_two_mul_div_lt_gap {ℓ₁₁ μ₂ α : ℝ} (hℓ₁₁ : 0 ≤ ℓ₁₁) (hμ₂ : 0 < μ₂)
    (hα : 2 * ℓ₁₁ / μ₂ < α) : ℓ₁₁ / μ₂ < α :=
  (div_le_div_of_nonneg_right (by linarith) hμ₂.le).trans_lt hα

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Under `ScaleBiOAssumptions`, `minL₂Obj L₂ l` equals the global infimum `⨅ u, L₂ l u`. -/
theorem minL₂Obj_eq_iInf {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) :
    minL₂Obj L₂ l = ⨅ u : H₂, L₂ l u :=
  (TauCeti.iInf_eq_of_isMinOn (isMinOn_lowerOpt_of_assumptions h l)).symm

/-- Danskin smoothness of the inner value function `minL₂Obj L₂` with Lipschitz constant
`ℓ₂₁ + ℓ₂₁ * ℓ₂₁ / μ₂` and gradient `l ↦ gradFst L₂ l (lowerOpt L₂ l)`. -/
theorem hasLipschitzGrad_minL₂Obj {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    TauCeti.HasLipschitzGrad (ℓ₂₁ + ℓ₂₁ * ℓ₂₁ / μ₂) (minL₂Obj L₂)
      (fun l ↦ gradFst L₂ l (lowerOpt L₂ l)) := by
  have hiInf : TauCeti.HasLipschitzGrad (ℓ₂₁ + ℓ₂₁ * ℓ₂₁ / μ₂)
      (fun l ↦ ⨅ u : H₂, L₂ l u) (fun l ↦ gradFst L₂ l (lowerOpt L₂ l)) := by
    refine TauCeti.hasLipschitzGrad_iInf_of_strongConvexOn
      h.hμ₂ h.hℓ₂₁ h.hℓ₂₁ h.hℓ₂₁ h.L₂_strongConvex
      (fun l u ↦
        gradSnd_def L₂ l u ▸ ((hasLipschitzGrad_L₂_snd h l).differentiable u).hasGradientAt)
      (fun l₁ l₂ u ↦ by
        simpa [norm_toLp_sub_fst] using
          norm_gradSnd_sub_le_of_hasLipschitzGrad h.L₂_lipGrad l₁ l₂ u u)
      (isMinOn_lowerOpt_of_assumptions h)
      (fun l u ↦ (hasLipschitzGrad_L₂_fst h u).hasFDerivAt l)
      (fun l₁ l₂ u₁ u₂ ↦ ?_)
    exact (norm_gradFst_sub_le_of_hasLipschitzGrad h.L₂_lipGrad l₁ l₂ u₁ u₂).trans
      ((mul_le_mul_of_nonneg_left (norm_toLp_sub_le_add l₁ l₂ u₁ u₂) h.hℓ₂₁).trans_eq (by ring))
  rwa [show (fun l ↦ ⨅ u : H₂, L₂ l u) = minL₂Obj L₂ from
    funext fun l ↦ (minL₂Obj_eq_iInf h l).symm] at hiInf

/-- Nonnegativity of `auxGap L₂ l u` under `ScaleBiOAssumptions`. -/
theorem auxGap_nonneg {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (u : H₂) :
    0 ≤ auxGap L₂ l u :=
  sub_nonneg.2 (isMinOn_lowerOpt_of_assumptions h l (Set.mem_univ u))

/-- Quadratic growth bound `μ₂ / 2 * ‖u - lowerOpt L₂ l‖ ^ 2 ≤ auxGap L₂ l u`. -/
theorem half_mul_norm_sub_sq_le_auxGap {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (u : H₂) :
    μ₂ / 2 * ‖u - lowerOpt L₂ l‖ ^ 2 ≤ auxGap L₂ l u :=
  (h.L₂_strongConvex l).half_mul_norm_sub_sq_le_of_isMin (isMinOn_lowerOpt_of_assumptions h l) u

/-- Smoothness upper bound `auxGap L₂ l u ≤ ℓ₂₁ / 2 * ‖u - lowerOpt L₂ l‖ ^ 2`. -/
theorem auxGap_le_half_smooth_norm_sq {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (u : H₂) :
    auxGap L₂ l u ≤ ℓ₂₁ / 2 * ‖u - lowerOpt L₂ l‖ ^ 2 :=
  (hasLipschitzGrad_L₂_snd h l).sub_le_half_mul_norm_sub_sq_of_isMin
    (isMinOn_lowerOpt_of_assumptions h l) u

/-- Polyak-Łojasiewicz inequality `2 * μ₂ * auxGap L₂ l u ≤ ‖gradSnd L₂ l u‖ ^ 2`. -/
theorem two_mul_auxGap_le_norm_gradSnd_sq {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (u : H₂) :
    2 * μ₂ * auxGap L₂ l u ≤ ‖gradSnd L₂ l u‖ ^ 2 :=
  two_mul_sub_le_norm_grad_sq_of_strongConvexOn h.hμ₂ (h.L₂_strongConvex l)
    ((hasLipschitzGrad_L₂_snd h l).hasFDerivAt u)

/-- Joint gradient Lipschitzness of `prodEval (auxGap L₂)` on `WithLp 2 (H₁ × H₂)` with constant
`auxGapSmoothConst ℓ₂₁ μ₂`. -/
theorem hasLipschitzGrad_prodEval_auxGap {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    TauCeti.HasLipschitzGrad (auxGapSmoothConst ℓ₂₁ μ₂) (prodEval (auxGap L₂))
      (fun z ↦ WithLp.toLp 2
        (gradFst L₂ z.fst z.snd - gradFst L₂ z.fst (lowerOpt L₂ z.fst),
         gradSnd L₂ z.fst z.snd)) := by
  have hL₂_grad : gradient (prodEval L₂) = fun z : WithLp 2 (H₁ × H₂) ↦
      WithLp.toLp 2 (gradFst L₂ z.fst z.snd, gradSnd L₂ z.fst z.snd) :=
    funext fun z ↦ gradient_prodEval_eq (h.L₂_lipGrad.differentiable z)
  have hdiff := hasLipschitzGrad_sub (hL₂_grad ▸ h.L₂_lipGrad)
    (hasLipschitzGrad_prodEval_fst_only (H₂ := H₂) (hasLipschitzGrad_minL₂Obj h))
  have hconst : ℓ₂₁ + (ℓ₂₁ + ℓ₂₁ * ℓ₂₁ / μ₂) = auxGapSmoothConst ℓ₂₁ μ₂ := by
    rw [auxGapSmoothConst_def]; ring
  have hfun : (fun z : WithLp 2 (H₁ × H₂) ↦
      prodEval L₂ z - prodEval (fun l (_ : H₂) ↦ minL₂Obj L₂ l) z) = prodEval (auxGap L₂) := by
    ext z; simp [prodEval_def, auxGap_def, minL₂Obj_def]
  have hgfun : (fun z : WithLp 2 (H₁ × H₂) ↦
      WithLp.toLp 2 (gradFst L₂ z.fst z.snd, gradSnd L₂ z.fst z.snd) -
        WithLp.toLp 2 (gradFst L₂ z.fst (lowerOpt L₂ z.fst), (0 : H₂))) =
      fun z ↦ WithLp.toLp 2
        (gradFst L₂ z.fst z.snd - gradFst L₂ z.fst (lowerOpt L₂ z.fst),
         gradSnd L₂ z.fst z.snd) := by
    ext z; apply (WithLp.equiv 2 (H₁ × H₂)).injective; simp
  rwa [hconst, hfun, hgfun] at hdiff

/-- Outer partial gradient bound for `auxGap`:
`‖gradFst L₂ l u - gradFst L₂ l (lowerOpt L₂ l)‖ ^ 2 ≤ (2 * ℓ₂₁ ^ 2 / μ₂) * auxGap L₂ l u`. -/
theorem norm_gradFst_auxGap_le {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (l : H₁) (u : H₂) :
    ‖gradFst L₂ l u - gradFst L₂ l (lowerOpt L₂ l)‖ ^ 2 ≤
      (2 * ℓ₂₁ ^ 2 / μ₂) * auxGap L₂ l u := by
  have hlip := norm_gradFst_sub_le_of_hasLipschitzGrad h.L₂_lipGrad l l u (lowerOpt L₂ l)
  rw [norm_toLp_sub_snd] at hlip
  have hsq_lip : ‖gradFst L₂ l u - gradFst L₂ l (lowerOpt L₂ l)‖ ^ 2 ≤
      ℓ₂₁ ^ 2 * ‖u - lowerOpt L₂ l‖ ^ 2 := by
    linarith [(sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.hℓ₂₁ (norm_nonneg _))).2 hlip,
      mul_pow ℓ₂₁ ‖u - lowerOpt L₂ l‖ 2]
  have hdist : ‖u - lowerOpt L₂ l‖ ^ 2 ≤ (2 / μ₂) * auxGap L₂ l u := by
    rw [div_mul_eq_mul_div, le_div_iff₀' h.hμ₂]
    linarith [half_mul_norm_sub_sq_le_auxGap h l u]
  exact hsq_lip.trans ((mul_le_mul_of_nonneg_left hdist (sq_nonneg _)).trans_eq (by ring))

private lemma hasLipschitzGrad_upperEnvelope_w {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 0 ≤ α) (l : H₁) :
    TauCeti.HasLipschitzGrad (ℓ₁₁ + α * ℓ₂₁) (upperEnvelope L₁ L₂ α l)
      (fun w ↦ gradSnd L₁ l w + α • gradSnd L₂ l w) :=
  ⟨(hasLipschitzGrad_add_mul_L₂ h hα l).nonneg, fun w ↦ hasFDerivAt_upperEnvelope_w h α l w,
    (hasLipschitzGrad_add_mul_L₂ h hα l).lipschitz⟩

/-- Nonnegativity of `primalGap L₁ L₂ α l w` for `α > 2 * ℓ₁₁ / μ₂`. -/
theorem primalGap_nonneg {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l : H₁) (w : H₂) :
    0 ≤ primalGap L₁ L₂ α l w := by
  rw [primalGap_def, minimaxReducedObj_def]
  exact sub_nonneg.2
    (isMinOn_penalizedOpt_of_assumptions h (div_lt_of_two_mul_div_lt_gap h.hℓ₁₁ h.hμ₂ hα) l
      (Set.mem_univ w))

/-- Quadratic growth bound
`(μ₂ * α / 4) * ‖w - penalizedOpt L₁ L₂ α l‖ ^ 2 ≤ primalGap L₁ L₂ α l w` for
`α > 2 * ℓ₁₁ / μ₂`. -/
theorem quarter_mul_norm_sub_sq_le_primalGap {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l : H₁) (w : H₂) :
    (μ₂ * α / 4) * ‖w - penalizedOpt L₁ L₂ α l‖ ^ 2 ≤ primalGap L₁ L₂ α l w := by
  have hα' := div_lt_of_two_mul_div_lt_gap h.hℓ₁₁ h.hμ₂ hα
  have hgrow := (strongConvexOn_upperEnvelope h hα l).half_mul_norm_sub_sq_le_of_isMin
    (isMinOn_penalizedOpt_of_assumptions h hα' l) w
  rw [primalGap_def, minimaxReducedObj_def]; linarith

/-- Smoothness upper bound
`primalGap L₁ L₂ α l w ≤ ((ℓ₁₁ + α * ℓ₂₁) / 2) * ‖w - penalizedOpt L₁ L₂ α l‖ ^ 2` for
`α > 2 * ℓ₁₁ / μ₂`. -/
theorem primalGap_le_half_smooth_norm_sq {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l : H₁) (w : H₂) :
    primalGap L₁ L₂ α l w ≤ ((ℓ₁₁ + α * ℓ₂₁) / 2) * ‖w - penalizedOpt L₁ L₂ α l‖ ^ 2 := by
  have hα' := div_lt_of_two_mul_div_lt_gap h.hℓ₁₁ h.hμ₂ hα
  have hα0 : 0 ≤ α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans hα'.le
  rw [primalGap_def, minimaxReducedObj_def]
  exact (hasLipschitzGrad_upperEnvelope_w h hα0 l).sub_le_half_mul_norm_sub_sq_of_isMin
    (isMinOn_penalizedOpt_of_assumptions h hα' l) w

/-- Polyak-Łojasiewicz inequality
`(μ₂ * α) * primalGap L₁ L₂ α l w ≤ ‖gradSnd L₁ l w + α • gradSnd L₂ l w‖ ^ 2` for
`α > 2 * ℓ₁₁ / μ₂`. -/
theorem mul_primalGap_le_norm_wGrad_sq {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l : H₁) (w : H₂) :
    (μ₂ * α) * primalGap L₁ L₂ α l w ≤ ‖gradSnd L₁ l w + α • gradSnd L₂ l w‖ ^ 2 := by
  have hα' := div_lt_of_two_mul_div_lt_gap h.hℓ₁₁ h.hμ₂ hα
  have hαpos : 0 < α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt hα'
  have hpl := two_mul_sub_le_norm_grad_sq_of_strongConvexOn
    (g := fun z ↦ gradSnd L₁ l z + α • gradSnd L₂ l z)
    (xStar := penalizedOpt L₁ L₂ α l)
    (half_pos (mul_pos h.hμ₂ hαpos)) (strongConvexOn_upperEnvelope h hα l)
    (hasFDerivAt_upperEnvelope_w h α l w)
  rw [primalGap_def, minimaxReducedObj_def]; linarith

/-- Squared norm bound on the outer minimax gradient approximation error in terms of `primalGap`
and `auxGap`. -/
theorem norm_outerGrad_mismatch_sq_le {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α)
    (l : H₁) (w u : H₂) :
    ‖(gradFst L₁ l w + α • (gradFst L₂ l w - gradFst L₂ l u)) -
        (gradFst L₁ l (penalizedOpt L₁ L₂ α l) +
          α • (gradFst L₂ l (penalizedOpt L₁ L₂ α l) - gradFst L₂ l (lowerOpt L₂ l)))‖ ^ 2 ≤
      (8 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) * primalGap L₁ L₂ α l w +
        (4 * α ^ 2 * ℓ₂₁ ^ 2 / μ₂) * auxGap L₂ l u := by
  have hα' := div_lt_of_two_mul_div_lt_gap h.hℓ₁₁ h.hμ₂ hα
  have hαpos : 0 < α := (div_nonneg h.hℓ₁₁ h.hμ₂.le).trans_lt hα'
  set wα : H₂ := penalizedOpt L₁ L₂ α l
  set ustar : H₂ := lowerOpt L₂ l
  let A : H₁ := (gradFst L₁ l w - gradFst L₁ l wα) + α • (gradFst L₂ l w - gradFst L₂ l wα)
  let B : H₁ := -(α • (gradFst L₂ l u - gradFst L₂ l ustar))
  have hsplit : (gradFst L₁ l w + α • (gradFst L₂ l w - gradFst L₂ l u)) -
      (gradFst L₁ l wα + α • (gradFst L₂ l wα - gradFst L₂ l ustar)) = A + B := by
    simp only [A, B, smul_sub]; abel
  have hA_le : ‖A‖ ≤ (ℓ₁₁ + α * ℓ₂₁) * ‖w - wα‖ := by
    have h1 := norm_gradFst_sub_le_of_hasLipschitzGrad h.L₁_lipGrad l l w wα
    have h2 := norm_gradFst_sub_le_of_hasLipschitzGrad h.L₂_lipGrad l l w wα
    rw [norm_toLp_sub_snd] at h1 h2
    have htri : ‖A‖ ≤ ‖gradFst L₁ l w - gradFst L₁ l wα‖ +
        ‖α • (gradFst L₂ l w - gradFst L₂ l wα)‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hαpos.le] at htri
    linarith [mul_le_mul_of_nonneg_left h2 hαpos.le]
  have hA_sq : 2 * ‖A‖ ^ 2 ≤ (8 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) * primalGap L₁ L₂ α l w := by
    have hnn : 0 ≤ (ℓ₁₁ + α * ℓ₂₁) * ‖w - wα‖ :=
      mul_nonneg (add_nonneg h.hℓ₁₁ (mul_nonneg hαpos.le h.hℓ₂₁)) (norm_nonneg _)
    have hsq1 : ‖A‖ ^ 2 ≤ (ℓ₁₁ + α * ℓ₂₁) ^ 2 * ‖w - wα‖ ^ 2 := by
      linarith [(sq_le_sq₀ (norm_nonneg _) hnn).2 hA_le, mul_pow (ℓ₁₁ + α * ℓ₂₁) ‖w - wα‖ 2]
    have hdist : ‖w - wα‖ ^ 2 ≤ (4 / (μ₂ * α)) * primalGap L₁ L₂ α l w := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos h.hμ₂ hαpos)]
      linarith [quarter_mul_norm_sub_sq_le_primalGap h hα l w]
    have hstep := mul_le_mul_of_nonneg_left hdist (sq_nonneg (ℓ₁₁ + α * ℓ₂₁))
    linarith [show 2 * ((ℓ₁₁ + α * ℓ₂₁) ^ 2 * ((4 / (μ₂ * α)) * primalGap L₁ L₂ α l w)) =
      (8 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) * primalGap L₁ L₂ α l w by ring]
  have hB_sq : 2 * ‖B‖ ^ 2 ≤ (4 * α ^ 2 * ℓ₂₁ ^ 2 / μ₂) * auxGap L₂ l u := by
    have hB_eq : ‖B‖ ^ 2 = α ^ 2 * ‖gradFst L₂ l u - gradFst L₂ l ustar‖ ^ 2 := by
      simp only [B, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hstep := mul_le_mul_of_nonneg_left (norm_gradFst_auxGap_le h l u)
      (mul_nonneg zero_le_two (sq_nonneg α))
    linarith [show 2 * ‖B‖ ^ 2 = (2 * α ^ 2) * ‖gradFst L₂ l u - gradFst L₂ l ustar‖ ^ 2 by
      rw [hB_eq]; ring,
      show (2 * α ^ 2) * ((2 * ℓ₂₁ ^ 2 / μ₂) * auxGap L₂ l u) =
        (4 * α ^ 2 * ℓ₂₁ ^ 2 / μ₂) * auxGap L₂ l u by ring]
  have hsum_sq : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
    have h1 := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (norm_add_le A B)
    nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
  rw [hsplit]; linarith

/-- Initial reduced objective suboptimality bound
`Γ^α(λ₀) - inf_λ Γ^α(λ) ≤ (ℒ(λ₀) - L_min) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α` for `α > 2 * ℓ₁₁ / μ₂`. -/
theorem minimaxReducedObj_sub_ciInf_le {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l₀ : H₁) :
    minimaxReducedObj L₁ L₂ α l₀ - (⨅ l : H₁, minimaxReducedObj L₁ L₂ α l) ≤
      (bilevelObj L₁ L₂ l₀ - L_min) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α := by
  have hα' := div_lt_of_two_mul_div_lt_gap h.hℓ₁₁ h.hμ₂ hα
  have hlow : L_min - (ℓ₁₀ ^ 2 / (2 * μ₂)) / α ≤ ⨅ l : H₁, minimaxReducedObj L₁ L₂ α l :=
    le_ciInf fun l ↦ by linarith [bilevelObj_sub_minimaxReducedObj_le h hα' l, hL_min l]
  linarith [minimaxReducedObj_le_bilevelObj h hα' l₀]

end DeterministicGapBounds

section StochasticOneStep

private lemma integrable_inner_of_memLp_two_gap {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → H}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ := by
  have hfsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hgsq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  refine (hfsq.add hgsq).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with ω
  simp only [Pi.add_apply]
  exact (norm_inner_le_norm (f ω) (g ω)).trans
    (by nlinarith [two_mul_le_add_sq ‖f ω‖ ‖g ω‖, norm_nonneg (f ω), norm_nonneg (g ω)])

private lemma stronglyMeasurable_toLp_prod {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {m : MeasurableSpace Ω} {X : Ω → H₁} {Y : Ω → H₂}
    (hX : StronglyMeasurable[m] X) (hY : StronglyMeasurable[m] Y) :
    StronglyMeasurable[m] (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) := by
  let ι₁ : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H₁ H₂)
  let ι₂ : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H₁ H₂)
  rw [show (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) = fun ω ↦ ι₁ (X ω) + ι₂ (Y ω) from
    funext fun ω ↦ toLp_eq_inl_add_inr (X ω) (Y ω)]
  exact (ι₁.continuous.comp_stronglyMeasurable hX).add (ι₂.continuous.comp_stronglyMeasurable hY)

private lemma memLp_comp_of_hasLipschitzGrad {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℝ} {f : E → ℝ} {g : E → E} {X : Ω → E}
    (hf : TauCeti.HasLipschitzGrad L f g) (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ g (X ω)) 2 μ := by
  have hdom : MemLp (fun ω ↦ ‖g 0‖ + L * ‖X ω‖) 2 μ :=
    (memLp_const ‖g 0‖).add (hX.norm.const_mul L)
  refine MemLp.mono' hdom (hf.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_
  filter_upwards with ω
  have htri : ‖g (X ω)‖ ≤ ‖g 0‖ + ‖g (X ω) - g 0‖ :=
    (congrArg norm (add_sub_cancel (g 0) (g (X ω))).symm).le.trans (norm_add_le _ _)
  have hlip := hf.lipschitz (X ω) 0
  rw [sub_zero] at hlip
  exact htri.trans (add_le_add le_rfl hlip)

namespace ScaleBiOIterate

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {L₁ L₂ : H₁ → H₂ → ℝ}
  {J B : ℕ} {Bu Bw : Fin J → Type*}
  [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
  [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)]
  (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)

/-- Integrability of the auxiliary inner gap `auxGap L₂ (alg.lam k ω) (alg.u k ω)` at step `k`. -/
theorem auxGap_integrable {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (k : ℕ) :
    Integrable (fun ω ↦ auxGap L₂ (alg.lam k ω) (alg.u k ω)) μ := by
  simpa only [prodEval_toLp] using
    integrable_comp_of_hasLipschitzGrad (hasLipschitzGrad_prodEval_auxGap h)
      (memLp_toLp_prod (alg.lam_memLp k) (alg.u_memLp k))

/-- One-step conditional expectation descent bound for the auxiliary inner gap `auxGap` along
`ScaleBiOIterate` when `alg.α * alg.ηu * auxGapSmoothConst ℓ₂₁ μ₂ ≤ 1` and `0 < β`. -/
theorem condExp_auxGap_step_ae_le {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (hstep_u : alg.α * alg.ηu * auxGapSmoothConst ℓ₂₁ μ₂ ≤ 1)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    μ[fun ω ↦ auxGap L₂ (alg.lam (k + 1) ω) (alg.u (k + 1) ω) | ℱ k] ≤ᵐ[μ]
      fun ω ↦
        (1 - alg.α * alg.ηu * μ₂ / (J : ℝ) +
            alg.ηLam * β * (ℓ₂₁ ^ 2 / μ₂)) * auxGap L₂ (alg.lam k ω) (alg.u k ω) +
          (alg.ηLam / (2 * β) + auxGapSmoothConst ℓ₂₁ μ₂ / 2 * alg.ηLam ^ 2) *
            ‖alg.lamTrueGrad k ω‖ ^ 2 +
          auxGapSmoothConst ℓ₂₁ μ₂ / 2 * alg.ηLam ^ 2 *
            ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) +
          auxGapSmoothConst ℓ₂₁ μ₂ / 2 * (alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) *
            (alg.σ₂ ^ 2 / (B : ℝ)) := by
  have hsm := hasLipschitzGrad_prodEval_auxGap h
  have hLG : 0 ≤ auxGapSmoothConst ℓ₂₁ μ₂ := hsm.nonneg
  let zk : Ω → WithLp 2 (H₁ × H₂) := fun ω ↦ WithLp.toLp 2 (alg.lam k ω, alg.u k ω)
  let π₁ : WithLp 2 (H₁ × H₂) →L[ℝ] H₁ :=
    (ContinuousLinearMap.fst ℝ H₁ H₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap
  let π₂ : WithLp 2 (H₁ × H₂) →L[ℝ] H₂ :=
    (ContinuousLinearMap.snd ℝ H₁ H₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap
  let gx : Ω → H₁ := fun ω ↦
    gradFst L₂ (alg.lam k ω) (alg.u k ω) -
      gradFst L₂ (alg.lam k ω) (lowerOpt L₂ (alg.lam k ω))
  let gu : Ω → H₂ := fun ω ↦ gradSnd L₂ (alg.lam k ω) (alg.u k ω)
  have hzk_meas : StronglyMeasurable[ℱ k] zk :=
    stronglyMeasurable_toLp_prod (alg.lam_adapted k) (alg.u_adapted k)
  have hgrad_lp := memLp_comp_of_hasLipschitzGrad hsm
    (memLp_toLp_prod (alg.lam_memLp k) (alg.u_memLp k))
  have hgrad_meas := hsm.continuous_grad.comp_stronglyMeasurable hzk_meas
  have hgx_lp : MemLp gx 2 μ := by
    have heq : gx = ⇑π₁ ∘ fun ω ↦ WithLp.toLp 2
        (gradFst L₂ (zk ω).fst (zk ω).snd - gradFst L₂ (zk ω).fst (lowerOpt L₂ (zk ω).fst),
          gradSnd L₂ (zk ω).fst (zk ω).snd) := by ext ω; simp [zk, gx, π₁]
    exact heq ▸ π₁.comp_memLp' hgrad_lp
  have hgu_lp : MemLp gu 2 μ := by
    have heq : gu = ⇑π₂ ∘ fun ω ↦ WithLp.toLp 2
        (gradFst L₂ (zk ω).fst (zk ω).snd - gradFst L₂ (zk ω).fst (lowerOpt L₂ (zk ω).fst),
          gradSnd L₂ (zk ω).fst (zk ω).snd) := by ext ω; simp [zk, gu, π₂]
    exact heq ▸ π₂.comp_memLp' hgrad_lp
  have hgx_meas : AEStronglyMeasurable[ℱ k] gx μ :=
    (π₁.continuous.comp_stronglyMeasurable hgrad_meas).aestronglyMeasurable
  have hgu_meas : AEStronglyMeasurable[ℱ k] gu μ :=
    (π₂.continuous.comp_stronglyMeasurable hgrad_meas).aestronglyMeasurable
  have hgap_meas : StronglyMeasurable[ℱ k] (fun ω ↦ auxGap L₂ (alg.lam k ω) (alg.u k ω)) := by
    simpa only [zk, prodEval_toLp] using hsm.continuous.comp_stronglyMeasurable hzk_meas
  have hls_lp : MemLp (alg.lamStochGrad k) 2 μ := by
    rw [funext (alg.lamStochGrad_def k)]
    exact (alg.g₁Fst_memLp k).add
      (((alg.g₂FstW_memLp k).sub (alg.g₂FstU_memLp k)).const_smul alg.α)
  have hls_int : Integrable (alg.lamStochGrad k) μ :=
    memLp_one_iff_integrable.1 (hls_lp.mono_exponent one_le_two)
  have hu_upd_lp : MemLp (fun ω ↦ alg.u (k + 1) ω - alg.u k ω) 2 μ :=
    (alg.u_memLp (k + 1)).sub (alg.u_memLp k)
  let t₀ : Ω → ℝ := fun ω ↦ auxGap L₂ (alg.lam k ω) (alg.u k ω)
  let t₁ : Ω → ℝ := (-alg.ηLam) • fun ω ↦ ⟪gx ω, alg.lamStochGrad k ω⟫
  let t₂ : Ω → ℝ := fun ω ↦ ⟪gu ω, alg.u (k + 1) ω - alg.u k ω⟫
  let t₃ : Ω → ℝ := (auxGapSmoothConst ℓ₂₁ μ₂ / 2 * alg.ηLam ^ 2) •
    fun ω ↦ ‖alg.lamStochGrad k ω‖ ^ 2
  let t₄ : Ω → ℝ := (auxGapSmoothConst ℓ₂₁ μ₂ / 2) •
    fun ω ↦ ‖alg.u (k + 1) ω - alg.u k ω‖ ^ 2
  have ht₀_int : Integrable t₀ μ := alg.auxGap_integrable h k
  have hinner_lam_int : Integrable (fun ω ↦ ⟪gx ω, alg.lamStochGrad k ω⟫) μ :=
    integrable_inner_of_memLp_two_gap hgx_lp hls_lp
  have ht₁_int : Integrable t₁ μ := hinner_lam_int.smul (-alg.ηLam)
  have ht₂_int : Integrable t₂ μ := integrable_inner_of_memLp_two_gap hgu_lp hu_upd_lp
  have ht₃_int : Integrable t₃ μ :=
    ((memLp_two_iff_integrable_sq_norm hls_lp.aestronglyMeasurable).1 hls_lp).smul _
  have ht₄_int : Integrable t₄ μ :=
    ((memLp_two_iff_integrable_sq_norm hu_upd_lp.aestronglyMeasurable).1 hu_upd_lp).smul _
  have hpw : ∀ ω, auxGap L₂ (alg.lam (k + 1) ω) (alg.u (k + 1) ω) ≤
      (((t₀ ω + t₁ ω) + t₂ ω) + t₃ ω) + t₄ ω := fun ω ↦ by
    have hub := hsm.apply_le_add_inner_add_div_norm_sq
      (WithLp.toLp 2 (alg.lam k ω, alg.u k ω))
      (WithLp.toLp 2 (alg.lam (k + 1) ω, alg.u (k + 1) ω))
    simp only [prodEval_toLp, WithLp.toLp_fst, WithLp.toLp_snd] at hub
    have hlam_diff : alg.lam (k + 1) ω - alg.lam k ω = -(alg.ηLam • alg.lamStochGrad k ω) := by
      rw [alg.lam_step k ω, ← alg.lamStochGrad_def]; abel
    have hinner_eq : ⟪WithLp.toLp 2 (gx ω, gu ω),
        WithLp.toLp 2 (alg.lam (k + 1) ω, alg.u (k + 1) ω) -
          WithLp.toLp 2 (alg.lam k ω, alg.u k ω)⟫ = t₁ ω + t₂ ω := by
      rw [WithLp.prod_inner_apply]
      change ⟪gx ω, alg.lam (k + 1) ω - alg.lam k ω⟫ + ⟪gu ω, alg.u (k + 1) ω - alg.u k ω⟫ =
        (-alg.ηLam) * ⟪gx ω, alg.lamStochGrad k ω⟫ + ⟪gu ω, alg.u (k + 1) ω - alg.u k ω⟫
      rw [hlam_diff, inner_neg_right, real_inner_smul_right]; ring
    have hnorm_eq : auxGapSmoothConst ℓ₂₁ μ₂ / 2 *
        ‖WithLp.toLp 2 (alg.lam (k + 1) ω, alg.u (k + 1) ω) -
          WithLp.toLp 2 (alg.lam k ω, alg.u k ω)‖ ^ 2 = t₃ ω + t₄ ω := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change auxGapSmoothConst ℓ₂₁ μ₂ / 2 *
        (‖alg.lam (k + 1) ω - alg.lam k ω‖ ^ 2 + ‖alg.u (k + 1) ω - alg.u k ω‖ ^ 2) =
        (auxGapSmoothConst ℓ₂₁ μ₂ / 2 * alg.ηLam ^ 2) * ‖alg.lamStochGrad k ω‖ ^ 2 +
          (auxGapSmoothConst ℓ₂₁ μ₂ / 2) * ‖alg.u (k + 1) ω - alg.u k ω‖ ^ 2
      rw [hlam_diff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    linarith
  have hmono := condExp_mono (m := ℱ k) (alg.auxGap_integrable h (k + 1))
    ((((ht₀_int.add ht₁_int).add ht₂_int).add ht₃_int).add ht₄_int)
    (Filter.Eventually.of_forall hpw)
  have hadd₄ := condExp_add (((ht₀_int.add ht₁_int).add ht₂_int).add ht₃_int) ht₄_int (ℱ k)
  have hadd₃ := condExp_add ((ht₀_int.add ht₁_int).add ht₂_int) ht₃_int (ℱ k)
  have hadd₂ := condExp_add (ht₀_int.add ht₁_int) ht₂_int (ℱ k)
  have hadd₁ := condExp_add ht₀_int ht₁_int (ℱ k)
  have hce₀ : μ[t₀ | ℱ k] =ᵐ[μ] t₀ :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k) hgap_meas ht₀_int)
  have hpull_lam := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hgx_meas
    hinner_lam_int hls_int
  have hsm₁ := condExp_smul (μ := μ) (-alg.ηLam) (fun ω ↦ ⟪gx ω, alg.lamStochGrad k ω⟫) (ℱ k)
  have hce₂ := alg.condExp_uUpdate_inner_ae_eq k hgu_meas hgu_lp
  have hsm₃ := condExp_smul (μ := μ) (auxGapSmoothConst ℓ₂₁ μ₂ / 2 * alg.ηLam ^ 2)
    (fun ω ↦ ‖alg.lamStochGrad k ω‖ ^ 2) (ℱ k)
  have hsm₄ := condExp_smul (μ := μ) (auxGapSmoothConst ℓ₂₁ μ₂ / 2)
    (fun ω ↦ ‖alg.u (k + 1) ω - alg.u k ω‖ ^ 2) (ℱ k)
  filter_upwards [hmono, hadd₄, hadd₃, hadd₂, hadd₁, hce₀, hsm₁, hpull_lam,
    alg.condExp_lamGrad_ae_eq k, hce₂, hsm₃, alg.condExp_norm_lamGrad_sq_ae_le k,
    hsm₄, alg.condExp_norm_uUpdate_sq_ae_le k] with ω hω_mono hω₄ hω₃ hω₂ hω₁ hω₀
    hω_sm₁ hω_pull hω_lce hω_uce hω_sm₃ hω_lvar hω_sm₄ hω_uvar
  have hsum_ce : μ[(((t₀ + t₁) + t₂) + t₃) + t₄ | ℱ k] ω =
      (((μ[t₀ | ℱ k] ω + μ[t₁ | ℱ k] ω) + μ[t₂ | ℱ k] ω) + μ[t₃ | ℱ k] ω) +
        μ[t₄ | ℱ k] ω := by
    rw [hω₄, Pi.add_apply, hω₃, Pi.add_apply, hω₂, Pi.add_apply, hω₁, Pi.add_apply]
  have ht₁_ce : μ[t₁ | ℱ k] ω = (-alg.ηLam) * ⟪gx ω, alg.lamTrueGrad k ω⟫ := by
    simp only [t₁, Pi.smul_apply, smul_eq_mul] at hω_sm₁ ⊢
    have hp : μ[fun ω' ↦ ⟪gx ω', alg.lamStochGrad k ω'⟫ | ℱ k] ω =
        ⟪gx ω, μ[alg.lamStochGrad k | ℱ k] ω⟫ := hω_pull
    rw [hω_sm₁, hp, hω_lce]
  have ht₂_ce : μ[t₂ | ℱ k] ω = -(alg.α * alg.ηu / (J : ℝ)) * ‖gu ω‖ ^ 2 := by
    have hu : μ[t₂ | ℱ k] ω = -(alg.α * alg.ηu / (J : ℝ)) * ⟪gu ω, gu ω⟫ := hω_uce
    rw [hu, real_inner_self_eq_norm_sq]
  have ht₃_ce : μ[t₃ | ℱ k] ω ≤
      (auxGapSmoothConst ℓ₂₁ μ₂ / 2 * alg.ηLam ^ 2) *
        ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) + ‖alg.lamTrueGrad k ω‖ ^ 2) := by
    simp only [t₃, Pi.smul_apply, smul_eq_mul] at hω_sm₃ ⊢
    exact hω_sm₃ ▸ mul_le_mul_of_nonneg_left hω_lvar (by positivity)
  have ht₄_ce : μ[t₄ | ℱ k] ω ≤
      (auxGapSmoothConst ℓ₂₁ μ₂ / 2) * ((alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) *
        (alg.σ₂ ^ 2 / (B : ℝ) + ‖gu ω‖ ^ 2)) := by
    simp only [t₄, Pi.smul_apply, smul_eq_mul] at hω_sm₄ ⊢
    exact hω_sm₄ ▸ mul_le_mul_of_nonneg_left hω_uvar (by positivity)
  have hyoung : (-alg.ηLam) * ⟪gx ω, alg.lamTrueGrad k ω⟫ ≤
      alg.ηLam * β * (ℓ₂₁ ^ 2 / μ₂) * t₀ ω +
        (alg.ηLam / (2 * β)) * ‖alg.lamTrueGrad k ω‖ ^ 2 := by
    have hcs : -⟪gx ω, alg.lamTrueGrad k ω⟫ ≤ ‖gx ω‖ * ‖alg.lamTrueGrad k ω‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm (gx ω) (alg.lamTrueGrad k ω))
    have hsq_amgm : ‖gx ω‖ * ‖alg.lamTrueGrad k ω‖ ≤
        (β / 2) * ‖gx ω‖ ^ 2 + (1 / (2 * β)) * ‖alg.lamTrueGrad k ω‖ ^ 2 := by
      have hident : ((β / 2) * ‖gx ω‖ ^ 2 + (1 / (2 * β)) * ‖alg.lamTrueGrad k ω‖ ^ 2) *
          (2 * β) = (β * ‖gx ω‖) ^ 2 + ‖alg.lamTrueGrad k ω‖ ^ 2 := by field_simp [hβ.ne']
      exact le_of_mul_le_mul_right
        (by nlinarith [sq_nonneg (β * ‖gx ω‖ - ‖alg.lamTrueGrad k ω‖)]) (mul_pos zero_lt_two hβ)
    have h1 := mul_le_mul_of_nonneg_left (hcs.trans hsq_amgm) alg.hηLam
    have h2 := mul_le_mul_of_nonneg_left (norm_gradFst_auxGap_le h (alg.lam k ω) (alg.u k ω))
      (mul_nonneg alg.hηLam (half_pos hβ).le)
    linarith [show (-alg.ηLam) * ⟪gx ω, alg.lamTrueGrad k ω⟫ =
      alg.ηLam * (-⟪gx ω, alg.lamTrueGrad k ω⟫) by ring,
      show alg.ηLam * (β / 2) * ((2 * ℓ₂₁ ^ 2 / μ₂) * t₀ ω) =
        alg.ηLam * β * (ℓ₂₁ ^ 2 / μ₂) * t₀ ω by ring,
      show alg.ηLam * ((1 / (2 * β)) * ‖alg.lamTrueGrad k ω‖ ^ 2) =
        (alg.ηLam / (2 * β)) * ‖alg.lamTrueGrad k ω‖ ^ 2 by ring]
  have hu_descent :
      -(alg.α * alg.ηu / (J : ℝ)) * ‖gu ω‖ ^ 2 +
        (auxGapSmoothConst ℓ₂₁ μ₂ / 2) * ((alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) * ‖gu ω‖ ^ 2) ≤
      -(alg.α * alg.ηu * μ₂ / (J : ℝ)) * t₀ ω := by
    have hcoef_le : -(alg.α * alg.ηu / (J : ℝ)) +
        (auxGapSmoothConst ℓ₂₁ μ₂ / 2) * (alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) ≤
        -(alg.α * alg.ηu / (2 * (J : ℝ))) := by
      have hstep := mul_le_mul_of_nonneg_left
        (show -1 + (alg.α * alg.ηu * auxGapSmoothConst ℓ₂₁ μ₂) / 2 ≤ -1 / 2 by linarith)
        (div_nonneg (mul_nonneg alg.hα alg.hηu) (Nat.cast_nonneg J))
      linarith [show (alg.α * alg.ηu / (J : ℝ)) *
          (-1 + (alg.α * alg.ηu * auxGapSmoothConst ℓ₂₁ μ₂) / 2) =
        -(alg.α * alg.ηu / (J : ℝ)) +
          (auxGapSmoothConst ℓ₂₁ μ₂ / 2) * (alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) by ring,
        show (alg.α * alg.ηu / (J : ℝ)) * (-1 / 2) = -(alg.α * alg.ηu / (2 * (J : ℝ))) by ring]
    have h1 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg ‖gu ω‖)
    have h2 := mul_le_mul_of_nonneg_left
      (two_mul_auxGap_le_norm_gradSnd_sq h (alg.lam k ω) (alg.u k ω))
      (div_nonneg (mul_nonneg alg.hα alg.hηu) (mul_nonneg zero_le_two (Nat.cast_nonneg J)))
    linarith [show (alg.α * alg.ηu / (2 * (J : ℝ))) * (2 * μ₂ * t₀ ω) =
      (alg.α * alg.ηu * μ₂ / (J : ℝ)) * t₀ ω by ring]
  have hmono' : μ[fun ω' ↦ auxGap L₂ (alg.lam (k + 1) ω') (alg.u (k + 1) ω') | ℱ k] ω ≤
      μ[(((t₀ + t₁) + t₂) + t₃) + t₄ | ℱ k] ω := hω_mono
  rw [hsum_ce, hω₀, ht₁_ce, ht₂_ce] at hmono'
  linarith

end ScaleBiOIterate

end StochasticOneStep

end Papers.arxiv_2406_19976
