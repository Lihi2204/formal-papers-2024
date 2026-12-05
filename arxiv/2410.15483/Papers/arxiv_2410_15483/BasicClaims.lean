module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heshan Fernando, Han Shen, Parikshit Ram,
   Yi Zhou, Horst Samulowitz, Nathalie Baracaldo, Tianyi Chen, "Understanding Forgetting in LLM
   Supervised Fine-Tuning and Preference Learning -- A Convex Optimization Perspective",
   arXiv:2410.15483 (v4), https://arxiv.org/abs/2410.15483. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Papers.arxiv_2410_15483.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Softmax Gradient Calculus, Bounded Stochastic Second Moments, and Convexity of Objectives

Establishes the softmax simplifications, unbiased empirical gradient identities, bounded stochastic
gradient second moments, positive-semidefinite Hessian quadratic forms, and convexity of the DPO,
SFT, and scalarized mixture objectives for `arXiv:2410.15483v4`.

## Main declarations

- **Softmax normalization and log-ratio calculus**: `softmaxPolicy_pos`,
  `sum_softmaxPolicy_eq_one`, `meanFeature_eq_sum_softmaxPolicy`, `dpoLogRatio_softmaxPolicy`,
  `dpoSampleLoss_softmaxPolicy`, `sftSampleLoss_softmaxPolicy`.
- **Closed-form and unbiased empirical gradients**: `softmaxDpoGrad_eq`,
  `hasGradientAt_dpoSampleLoss_softmaxPolicy`, `hasGradientAt_softmaxDpoObj`,
  `gradient_softmaxDpoObj`, `hasGradientAt_softmaxPolicy`, `softmaxSftGrad_eq`,
  `hasGradientAt_sftSampleLoss_softmaxPolicy`, `hasGradientAt_softmaxSftObj`,
  `gradient_softmaxSftObj`, `hasGradientAt_mixObj_softmax`, `gradient_mixObj_softmax`,
  `differentiable_mixGap`.
- **Bounded stochastic gradient second moments**: `norm_softmaxDpoGrad_sq_le`,
  `norm_meanFeature_le`, `norm_softmaxSftGrad_sq_le`, `integral_norm_softmaxDpoGrad_sq_le`,
  `integral_norm_softmaxSftGrad_sq_le`, `prop_bounded_stoch_grad`.
- **Hessian positive semidefiniteness and convexity**: `hasFDerivAt_softmaxDpoGrad`,
  `hessianQuadForm_softmaxDpo_nonneg`, `hasFDerivAt_softmaxSftGrad`,
  `hessianQuadForm_softmaxSft_eq_variance`, `hessianQuadForm_softmaxSft_nonneg`,
  `convexOn_softmaxDpoObj`, `convexOn_softmaxSftObj`, `convexOn_mixObj_softmax`, `prop_convex`.

## Source correspondence

- `main.tex` (`arXiv:2410.15483v4`):
  - Section 2: unbiased gradient identities (lines 327 and 338) and differentiability of
    `G_{Mix, λ}` (line 345).
  - Appendix A.1: Proposition A.1 and Proposition A.2.
-/

public section

open Set Finset BigOperators MeasureTheory PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2410_15483

/-! ### 1. Logistic log-derivative helper -/

private lemma neg_log_sigmoid (z : ℝ) :
    -Real.log (Real.sigmoid z) = Real.log (1 + Real.exp (-z)) := by
  rw [Real.sigmoid_def, Real.log_inv, neg_neg]

private lemma hasDerivAt_neg_log_sigmoid (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -Real.log (Real.sigmoid u)) (-(1 - Real.sigmoid z)) z := by
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (Real.sigmoid u))
      (Real.sigmoid z * (1 - Real.sigmoid z) / Real.sigmoid z) z :=
    (Real.hasDerivAt_sigmoid z).log (Real.sigmoid_pos z).ne'
  convert hlog.neg using 1
  have hne : Real.sigmoid z ≠ 0 := (Real.sigmoid_pos z).ne'
  field_simp [hne]

/-! ### 2. Softmax normalization and Fréchet/Hilbert gradient identities -/

section SoftmaxCalculus

variable {d N₁ N₂ : ℕ} {X Y : Type*} [Fintype Y] [Nonempty Y]

private lemma sum_exp_inner_pos (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    0 < ∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Every softmax probability `π_θ(y | x)` is strictly positive. -/
theorem softmaxPolicy_pos (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    0 < softmaxPolicy φ θ x y := by
  rw [softmaxPolicy_def]
  exact Finset.softmax_pos Finset.univ_nonempty _ y

omit [Nonempty Y] in
theorem softmaxPolicy_nonneg (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    0 ≤ softmaxPolicy φ θ x y := by
  rw [softmaxPolicy_def]
  exact Finset.softmax_nonneg _ _ y

/-- The softmax probabilities sum to `1` over `Y`. -/
theorem sum_softmaxPolicy_eq_one (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    (∑ y : Y, softmaxPolicy φ θ x y) = 1 := by
  simp_rw [softmaxPolicy_def]
  exact Finset.sum_softmax Finset.univ_nonempty _

omit [Nonempty Y] in
/-- Every softmax probability `π_θ(y | x)` is bounded above by `1`. -/
theorem softmaxPolicy_le_one (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    softmaxPolicy φ θ x y ≤ 1 := by
  rw [softmaxPolicy_def]
  exact Finset.softmax_le_one _ (Finset.mem_univ y)

omit [Nonempty Y] in
/-- Expected feature vector written as the `softmaxPolicy`-weighted sum of features. -/
theorem meanFeature_eq_sum_softmaxPolicy (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    meanFeature φ θ x = ∑ y' : Y, softmaxPolicy φ θ x y' • φ y' x := by
  rw [meanFeature_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [smul_smul, softmaxPolicy_eq_div, inv_mul_eq_div]

private lemma hasFDerivAt_inner_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v θ : E) : HasFDerivAt (fun u : E ↦ ⟪u, v⟫_ℝ) (innerSL ℝ v) θ := by
  have h : (fun u : E ↦ ⟪u, v⟫_ℝ) = fun u : E ↦ innerSL ℝ v u := by
    funext u; simp [real_inner_comm]
  rw [h]
  exact (innerSL ℝ v).hasFDerivAt

private lemma hasGradientAt_inner_const (v θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, v⟫_ℝ) v θ :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_inner_const v θ)

private lemma hasGradientAt_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {g : ι → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) θ) :
    HasGradientAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, g i) θ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_sum]
  have hfn : (fun u ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, f i := by funext u; simp
  rw [hfn]
  exact HasFDerivAt.sum fun i hi ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i hi)

private lemma hasGradientAt_const_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin d)} (c : ℝ)
    (hf : HasGradientAt f g θ) :
    HasGradientAt (fun u ↦ c * f u) (c • g) θ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_smul]
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp hf).const_mul c

private lemma hasGradientAt_neg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin d)}
    (hf : HasGradientAt f g θ) :
    HasGradientAt (fun u ↦ -f u) (-g) θ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_neg]
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp hf).neg

private lemma hasGradientAt_comp_real {h : ℝ → ℝ} {h' : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} (hh : HasDerivAt h h' (f θ)) (hf : HasGradientAt f g θ) :
    HasGradientAt (fun u ↦ h (f u)) (h' • g) θ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_smul]
  exact hh.comp_hasFDerivAt θ (hasGradientAt_iff_hasFDerivAt_innerSL.mp hf)

/-- Under softmax parameterization of `π_θ` and `π_ref = π_{θ_ref}`, the DPO log-ratio cancels the
partition functions and simplifies to `β ⟪θ - θ_ref, φ_{y_w, x} - φ_{y_l, x}⟫`. -/
theorem dpoLogRatio_softmaxPolicy (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    dpoLogRatio (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β x y_w y_l θ =
      β * ⟪θ - θ_ref, φ y_w x - φ y_l x⟫_ℝ := by
  rw [dpoLogRatio_def, softmaxPolicy_eq_div, softmaxPolicy_eq_div,
    softmaxPolicy_eq_div, softmaxPolicy_eq_div]
  have hZ : 0 < ∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ := sum_exp_inner_pos φ θ x
  have hZref : 0 < ∑ y' : Y, Real.exp ⟪θ_ref, φ y' x⟫_ℝ := sum_exp_inner_pos φ θ_ref x
  rw [Real.log_div (div_pos (Real.exp_pos _) hZ).ne' (div_pos (Real.exp_pos _) hZref).ne',
    Real.log_div (div_pos (Real.exp_pos _) hZ).ne' (div_pos (Real.exp_pos _) hZref).ne',
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_div (Real.exp_pos _).ne' hZref.ne',
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_div (Real.exp_pos _).ne' hZref.ne',
    Real.log_exp, Real.log_exp, Real.log_exp, Real.log_exp, inner_sub_left, inner_sub_right,
    inner_sub_right]
  ring

/-- Simplified single-sample DPO loss under softmax parameterization. -/
theorem dpoSampleLoss_softmaxPolicy (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    dpoSampleLoss (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β x y_w y_l θ =
      Real.log (1 + Real.exp (-(β * ⟪θ - θ_ref, φ y_w x - φ y_l x⟫_ℝ))) := by
  rw [dpoSampleLoss_def, dpoLogRatio_softmaxPolicy, neg_log_sigmoid]

/-- Gradient of `dpoLogRatio` under softmax parameterization. -/
theorem hasGradientAt_dpoLogRatio_softmaxPolicy (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (dpoLogRatio (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β x y_w y_l)
      (β • (φ y_w x - φ y_l x)) θ := by
  have heq : dpoLogRatio (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β x y_w y_l =
      fun u ↦ β * (⟪u, φ y_w x - φ y_l x⟫_ℝ - ⟪θ_ref, φ y_w x - φ y_l x⟫_ℝ) := by
    funext u; rw [dpoLogRatio_softmaxPolicy, inner_sub_left]
  rw [heq]
  have hsub : HasGradientAt
      (fun u ↦ ⟪u, φ y_w x - φ y_l x⟫_ℝ - ⟪θ_ref, φ y_w x - φ y_l x⟫_ℝ)
      (φ y_w x - φ y_l x) θ := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    exact (hasFDerivAt_inner_const (φ y_w x - φ y_l x) θ).sub_const ⟪θ_ref, φ y_w x - φ y_l x⟫_ℝ
  exact hasGradientAt_const_mul β hsub

/-- Closed-form expression for `softmaxDpoGrad`:
`g_DPO(θ; x, y_w, y_l) = -(β (1 - σ(β ⟪θ - θ_ref, Δφ⟫))) • Δφ`. -/
theorem softmaxDpoGrad_eq (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    softmaxDpoGrad φ θ_ref β x y_w y_l θ =
      -((β * (1 - Real.sigmoid (β * ⟪θ - θ_ref, φ y_w x - φ y_l x⟫_ℝ))) •
        (φ y_w x - φ y_l x)) := by
  rw [softmaxDpoGrad_def, dpoSampleGrad_def,
    (hasGradientAt_dpoLogRatio_softmaxPolicy φ θ_ref β x y_w y_l θ).gradient,
    dpoLogRatio_softmaxPolicy, smul_smul, mul_comm]

omit [Fintype Y] [Nonempty Y] in
/-- For any policy `π` whose log-ratio `dpoLogRatio` is differentiable at `θ`, `dpoSampleGrad` is
the exact gradient of `dpoSampleLoss`. -/
theorem hasGradientAt_dpoSampleLoss {π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ}
    {π_ref : X → Y → ℝ} {β : ℝ} {x : X} {y_w y_l : Y} {θ : EuclideanSpace ℝ (Fin d)}
    (hd : DifferentiableAt ℝ (dpoLogRatio π π_ref β x y_w y_l) θ) :
    HasGradientAt (dpoSampleLoss π π_ref β x y_w y_l)
      (dpoSampleGrad π π_ref β x y_w y_l θ) θ := by
  have hfn : dpoSampleLoss π π_ref β x y_w y_l =
      fun u ↦ -Real.log (Real.sigmoid (dpoLogRatio π π_ref β x y_w y_l u)) :=
    funext (dpoSampleLoss_def _ _ _ _ _ _)
  have hcomp := hasGradientAt_comp_real
    (hasDerivAt_neg_log_sigmoid (dpoLogRatio π π_ref β x y_w y_l θ)) hd.hasGradientAt
  rw [hfn, dpoSampleGrad_def, ← neg_smul]
  exact hcomp

omit [Fintype Y] [Nonempty Y] in
/-- Unbiased empirical gradient identity for general differentiable `dpoObj`. -/
theorem gradient_dpoObj {π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ} {π_ref : X → Y → ℝ}
    {β : ℝ} {D_DPO : Fin N₁ → X × Y × Y} {θ : EuclideanSpace ℝ (Fin d)}
    (hd : ∀ i : Fin N₁,
      DifferentiableAt ℝ (dpoLogRatio π π_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2) θ) :
    gradient (dpoObj π π_ref β D_DPO) θ =
      (1 / (N₁ : ℝ)) • ∑ i : Fin N₁,
        dpoSampleGrad π π_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ := by
  have heq : dpoObj π π_ref β D_DPO = fun u ↦ (1 / (N₁ : ℝ)) * ∑ i : Fin N₁,
      dpoSampleLoss π π_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 u :=
    funext (dpoObj_eq_avg_dpoSampleLoss _ _ _ _)
  refine (HasGradientAt.gradient ?_)
  rw [heq]
  exact hasGradientAt_const_mul (1 / (N₁ : ℝ))
    (hasGradientAt_sum Finset.univ fun i _ ↦ hasGradientAt_dpoSampleLoss (hd i))

omit [Fintype Y] [Nonempty Y] in
/-- For any policy `π` differentiable at `θ` with `π θ x y ≠ 0`, `sftSampleGrad` is the exact
gradient of `sftSampleLoss`. -/
theorem hasGradientAt_sftSampleLoss {π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ}
    {x : X} {y : Y} {θ : EuclideanSpace ℝ (Fin d)}
    (hd : DifferentiableAt ℝ (fun u ↦ π u x y) θ) (hne : π θ x y ≠ 0) :
    HasGradientAt (sftSampleLoss π x y) (sftSampleGrad π x y θ) θ := by
  have hfn : sftSampleLoss π x y = fun u ↦ -Real.log (π u x y) :=
    funext (sftSampleLoss_def _ _ _)
  have hlog : HasGradientAt (fun u ↦ Real.log (π u x y))
      ((π θ x y)⁻¹ • gradient (fun u ↦ π u x y) θ) θ :=
    hasGradientAt_comp_real (Real.hasDerivAt_log hne) hd.hasGradientAt
  rw [hfn, sftSampleGrad_def]
  exact hasGradientAt_neg hlog

omit [Fintype Y] [Nonempty Y] in
/-- Unbiased empirical gradient identity for general differentiable `sftObj`. -/
theorem gradient_sftObj {π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ}
    {D_SFT : Fin N₂ → X × Y} {θ : EuclideanSpace ℝ (Fin d)}
    (hd : ∀ i : Fin N₂, DifferentiableAt ℝ (fun u ↦ π u (D_SFT i).1 (D_SFT i).2) θ)
    (hne : ∀ i : Fin N₂, π θ (D_SFT i).1 (D_SFT i).2 ≠ 0) :
    gradient (sftObj π D_SFT) θ =
      (1 / (N₂ : ℝ)) • ∑ i : Fin N₂, sftSampleGrad π (D_SFT i).1 (D_SFT i).2 θ := by
  have heq : sftObj π D_SFT = fun u ↦ (1 / (N₂ : ℝ)) * ∑ i : Fin N₂,
      sftSampleLoss π (D_SFT i).1 (D_SFT i).2 u :=
    funext (sftObj_eq_avg_sftSampleLoss _ _)
  refine (HasGradientAt.gradient ?_)
  rw [heq]
  exact hasGradientAt_const_mul (1 / (N₂ : ℝ))
    (hasGradientAt_sum Finset.univ fun i _ ↦ hasGradientAt_sftSampleLoss (hd i) (hne i))

/-- `softmaxDpoGrad` is the exact gradient of the single-sample DPO loss `dpoSampleLoss`. -/
theorem hasGradientAt_dpoSampleLoss_softmaxPolicy (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (dpoSampleLoss (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β x y_w y_l)
      (softmaxDpoGrad φ θ_ref β x y_w y_l θ) θ := by
  rw [softmaxDpoGrad_def]
  exact hasGradientAt_dpoSampleLoss
    (hasGradientAt_dpoLogRatio_softmaxPolicy φ θ_ref β x y_w y_l θ).differentiableAt

/-- The empirical average of `softmaxDpoGrad` over `D_DPO` is the exact gradient of
`softmaxDpoObj`. -/
theorem hasGradientAt_softmaxDpoObj (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (softmaxDpoObj φ θ_ref β D_DPO)
      ((1 / (N₁ : ℝ)) • ∑ i : Fin N₁,
        softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ) θ := by
  have heq : softmaxDpoObj φ θ_ref β D_DPO = fun u ↦ (1 / (N₁ : ℝ)) * ∑ i : Fin N₁,
      dpoSampleLoss (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β
        (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 u := by
    funext u
    rw [softmaxDpoObj_def, dpoObj_eq_avg_dpoSampleLoss]
  rw [heq]
  exact hasGradientAt_const_mul (1 / (N₁ : ℝ))
    (hasGradientAt_sum Finset.univ fun i _ ↦
      hasGradientAt_dpoSampleLoss_softmaxPolicy φ θ_ref β
        (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ)

/-- Unbiased empirical gradient identity for `softmaxDpoObj`:
`∇ f_DPO(θ) = (1 / N₁) • ∑_{i} g_DPO(θ; x^{(i)}, y_w^{(i)}, y_l^{(i)})`. -/
theorem gradient_softmaxDpoObj (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (softmaxDpoObj φ θ_ref β D_DPO) θ =
      (1 / (N₁ : ℝ)) • ∑ i : Fin N₁,
        softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ :=
  (hasGradientAt_softmaxDpoObj φ θ_ref β D_DPO θ).gradient

/-- Gradient of the softmax probability `θ ↦ π_θ(y | x)`:
`∇_θ π_θ(y | x) = π_θ(y | x) • (φ_{y, x} - φ̄_x(θ))`. -/
theorem hasGradientAt_softmaxPolicy (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (x : X) (y : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun u ↦ softmaxPolicy φ u x y)
      (softmaxPolicy φ θ x y • (φ y x - meanFeature φ θ x)) θ := by
  have hexp : ∀ y' : Y, HasGradientAt (fun u ↦ Real.exp ⟪u, φ y' x⟫_ℝ)
      (Real.exp ⟪θ, φ y' x⟫_ℝ • φ y' x) θ := fun y' ↦
    hasGradientAt_comp_real (Real.hasDerivAt_exp _) (hasGradientAt_inner_const (φ y' x) θ)
  have hZ_grad : HasGradientAt (fun u ↦ ∑ y' : Y, Real.exp ⟪u, φ y' x⟫_ℝ)
      (∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ • φ y' x) θ :=
    hasGradientAt_sum Finset.univ fun y' _ ↦ hexp y'
  have hZ_pos : 0 < ∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ := sum_exp_inner_pos φ θ x
  have hZ_inv : HasGradientAt (fun u ↦ (∑ y' : Y, Real.exp ⟪u, φ y' x⟫_ℝ)⁻¹)
      ((-((∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ) ^ 2)⁻¹) •
        ∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ • φ y' x) θ :=
    hasGradientAt_comp_real (hasDerivAt_inv hZ_pos.ne') hZ_grad
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hf₁ := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hexp y)
  have hf₂ := hasGradientAt_iff_hasFDerivAt_innerSL.mp hZ_inv
  have hmul := hf₁.mul hf₂
  convert hmul using 1
  · funext u; simp [softmaxPolicy_eq_div, div_eq_mul_inv]
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, softmaxPolicy_eq_div,
      meanFeature_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    field_simp [hZ_pos.ne']
    ring

/-- Closed-form expression for `softmaxSftGrad`:
`g_SFT(θ; x, y) = -(φ_{y, x} - φ̄_x(θ))`. -/
theorem softmaxSftGrad_eq (φ : Y → X → EuclideanSpace ℝ (Fin d)) (x : X) (y : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    softmaxSftGrad φ x y θ = -(φ y x - meanFeature φ θ x) := by
  rw [softmaxSftGrad_def, sftSampleGrad_def, (hasGradientAt_softmaxPolicy φ x y θ).gradient,
    smul_smul, inv_mul_cancel₀ (softmaxPolicy_pos φ θ x y).ne', one_smul]

/-- Log-sum-exp representation of `sftSampleLoss` under `softmaxPolicy`. -/
theorem sftSampleLoss_softmaxPolicy (φ : Y → X → EuclideanSpace ℝ (Fin d)) (x : X) (y : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    sftSampleLoss (softmaxPolicy φ) x y θ =
      Real.log (∑ y' : Y, Real.exp ⟪θ, φ y' x⟫_ℝ) - ⟪θ, φ y x⟫_ℝ := by
  rw [sftSampleLoss_def, softmaxPolicy_def,
    Finset.log_softmax Finset.univ_nonempty (fun y' ↦ ⟪θ, φ y' x⟫_ℝ) y, Finset.logSumExp_def]
  ring

/-- `softmaxSftGrad` is the exact gradient of the single-sample SFT loss `sftSampleLoss`. -/
theorem hasGradientAt_sftSampleLoss_softmaxPolicy (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (x : X) (y : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (sftSampleLoss (softmaxPolicy φ) x y) (softmaxSftGrad φ x y θ) θ := by
  rw [softmaxSftGrad_def]
  exact hasGradientAt_sftSampleLoss
    (hasGradientAt_softmaxPolicy φ x y θ).differentiableAt (softmaxPolicy_pos φ θ x y).ne'

/-- The empirical average of `softmaxSftGrad` over `D_SFT` is the exact gradient of
`softmaxSftObj`. -/
theorem hasGradientAt_softmaxSftObj (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (D_SFT : Fin N₂ → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (softmaxSftObj φ D_SFT)
      ((1 / (N₂ : ℝ)) • ∑ i : Fin N₂, softmaxSftGrad φ (D_SFT i).1 (D_SFT i).2 θ) θ := by
  have heq : softmaxSftObj φ D_SFT = fun u ↦ (1 / (N₂ : ℝ)) * ∑ i : Fin N₂,
      sftSampleLoss (softmaxPolicy φ) (D_SFT i).1 (D_SFT i).2 u := by
    funext u
    rw [softmaxSftObj_def, sftObj_eq_avg_sftSampleLoss]
  rw [heq]
  exact hasGradientAt_const_mul (1 / (N₂ : ℝ))
    (hasGradientAt_sum Finset.univ fun i _ ↦
      hasGradientAt_sftSampleLoss_softmaxPolicy φ (D_SFT i).1 (D_SFT i).2 θ)

/-- Unbiased empirical gradient identity for `softmaxSftObj`:
`∇ f_SFT(θ) = (1 / N₂) • ∑_{i} g_SFT(θ; x^{(i)}, y^{(i)})`. -/
theorem gradient_softmaxSftObj (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (D_SFT : Fin N₂ → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (softmaxSftObj φ D_SFT) θ =
      (1 / (N₂ : ℝ)) • ∑ i : Fin N₂, softmaxSftGrad φ (D_SFT i).1 (D_SFT i).2 θ :=
  (hasGradientAt_softmaxSftObj φ D_SFT θ).gradient

/-- Gradient of the scalarized mixture objective `f_{Mix, λ}` under softmax parameterization. -/
theorem hasGradientAt_mixObj_softmax (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y)
    (D_SFT : Fin N₂ → X × Y) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam)
      (lam • gradient (softmaxDpoObj φ θ_ref β D_DPO) θ +
        (1 - lam) • gradient (softmaxSftObj φ D_SFT) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, gradient_softmaxDpoObj, gradient_softmaxSftObj,
    map_add]
  have heq : mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam =
      (fun u ↦ lam * softmaxDpoObj φ θ_ref β D_DPO u) +
        fun u ↦ (1 - lam) * softmaxSftObj φ D_SFT u := by
    funext u; simp
  rw [heq]
  have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_const_mul lam (hasGradientAt_softmaxDpoObj φ θ_ref β D_DPO θ))
  have h2 := hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_const_mul (1 - lam) (hasGradientAt_softmaxSftObj φ D_SFT θ))
  exact h1.add h2

/-- Closed-form `gradient` of `mixObj` under softmax parameterization. -/
theorem gradient_mixObj_softmax (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y)
    (D_SFT : Fin N₂ → X × Y) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam) θ =
      lam • gradient (softmaxDpoObj φ θ_ref β D_DPO) θ +
        (1 - lam) • gradient (softmaxSftObj φ D_SFT) θ :=
  (hasGradientAt_mixObj_softmax φ θ_ref β D_DPO D_SFT lam θ).gradient

omit [Fintype Y] [Nonempty Y] in
/-- `mixGap Θ f₁ f₂ lam` is differentiable whenever `f₁` and `f₂` are differentiable. -/
theorem differentiable_mixGap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : Set E) {f₁ f₂ : E → ℝ} (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (lam : ℝ) : Differentiable ℝ (mixGap Θ f₁ f₂ lam) := by
  have heq : mixGap Θ f₁ f₂ lam =
      fun θ ↦ (lam * f₁ θ + (1 - lam) * f₂ θ) - optVal Θ (mixObj f₁ f₂ lam) := by
    funext θ; rw [mixGap_def, mixObj_def]
  rw [heq]
  intro θ
  exact (((hf₁ θ).const_mul lam).add ((hf₂ θ).const_mul (1 - lam))).sub_const _

omit [Fintype Y] [Nonempty Y] in
/-- Every softmax DPO sample loss is strictly positive. -/
theorem dpoSampleLoss_pos (π : EuclideanSpace ℝ (Fin d) → X → Y → ℝ) (π_ref : X → Y → ℝ)
    (β : ℝ) (x : X) (y_w y_l : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    0 < dpoSampleLoss π π_ref β x y_w y_l θ := by
  rw [dpoSampleLoss_def, neg_log_sigmoid]
  exact Real.log_pos (by linarith [Real.exp_pos (-(dpoLogRatio π π_ref β x y_w y_l θ))])

omit [Nonempty Y] in
/-- `softmaxDpoObj` is nonnegative everywhere. -/
theorem softmaxDpoObj_nonneg (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ softmaxDpoObj φ θ_ref β D_DPO θ := by
  rw [softmaxDpoObj_def, dpoObj_eq_avg_dpoSampleLoss]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ (dpoSampleLoss_pos _ _ _ _ _ _ θ).le)

omit [Nonempty Y] in
/-- Every softmax SFT sample loss is nonnegative. -/
theorem sftSampleLoss_softmaxPolicy_nonneg (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (x : X) (y : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sftSampleLoss (softmaxPolicy φ) x y θ := by
  rw [sftSampleLoss_def, Right.nonneg_neg_iff]
  exact Real.log_nonpos (softmaxPolicy_nonneg φ θ x y) (softmaxPolicy_le_one φ θ x y)

omit [Nonempty Y] in
/-- `softmaxSftObj` is nonnegative everywhere. -/
theorem softmaxSftObj_nonneg (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (D_SFT : Fin N₂ → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ softmaxSftObj φ D_SFT θ := by
  rw [softmaxSftObj_def, sftObj_eq_avg_sftSampleLoss]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ sftSampleLoss_softmaxPolicy_nonneg φ _ _ θ)

omit [Nonempty Y] in
/-- For `λ ∈ [0, 1]`, `mixObj` on `softmaxDpoObj` and `softmaxSftObj` is nonnegative everywhere. -/
theorem mixObj_softmax_nonneg (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y)
    (D_SFT : Fin N₂ → X × Y) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam θ := by
  rw [mixObj_def]
  exact add_nonneg (mul_nonneg hlam₀ (softmaxDpoObj_nonneg φ θ_ref β D_DPO θ))
    (mul_nonneg (by linarith) (softmaxSftObj_nonneg φ D_SFT θ))

omit [Nonempty Y] in
/-- The image of `mixObj (softmaxDpoObj ...) (softmaxSftObj ...) lam` on any set `Θ` is bounded
below by `0` when `λ ∈ [0, 1]`. -/
theorem bddBelow_image_mixObj_softmax (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y) {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    BddBelow (mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam '' Θ) :=
  ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact mixObj_softmax_nonneg φ θ_ref β D_DPO D_SFT hlam₀ hlam₁ θ⟩

omit [Nonempty Y] in
/-- For `λ ∈ [0, 1]` and any `θ ∈ Θ`, the mixture optimality gap `mixGap` is nonnegative. -/
theorem mixGap_softmax_nonneg {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y) {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    0 ≤ mixGap Θ (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam θ := by
  rw [mixGap_def, optVal_def, sub_nonneg]
  exact csInf_le (bddBelow_image_mixObj_softmax Θ φ θ_ref β D_DPO D_SFT hlam₀ hlam₁)
    ⟨θ, hθ, rfl⟩

end SoftmaxCalculus

/-! ### 3. Bounded second moments of stochastic gradients -/

section SecondMoments

variable {d N₁ N₂ : ℕ} {X Y : Type*} [Fintype Y] [Nonempty Y]

/-- Pointwise squared-norm bound `‖g_DPO(θ; x, y_w, y_l)‖^2 ≤ 4 β^2 Φ^2` under
`BoundedFeatureWith φ Φ`. -/
theorem norm_softmaxDpoGrad_sq_le {φ : Y → X → EuclideanSpace ℝ (Fin d)} {Φ : ℝ}
    (hφ : BoundedFeatureWith φ Φ) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (x : X) (y_w y_l : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖softmaxDpoGrad φ θ_ref β x y_w y_l θ‖ ^ 2 ≤ 4 * β ^ 2 * Φ ^ 2 := by
  rw [boundedFeatureWith_iff] at hφ
  rw [softmaxDpoGrad_eq, norm_neg, norm_smul, mul_pow]
  set s := Real.sigmoid (β * ⟪θ - θ_ref, φ y_w x - φ y_l x⟫_ℝ)
  have hs0 : 0 ≤ 1 - s := by
    linarith [Real.sigmoid_le_one (β * ⟪θ - θ_ref, φ y_w x - φ y_l x⟫_ℝ)]
  have hs1 : 1 - s ≤ 1 := by
    linarith [Real.sigmoid_nonneg (β * ⟪θ - θ_ref, φ y_w x - φ y_l x⟫_ℝ)]
  have hcoeff : ‖β * (1 - s)‖ ^ 2 ≤ β ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    have hsq : (1 - s) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg β]
  have hdiff : ‖φ y_w x - φ y_l x‖ ≤ 2 * Φ := by
    calc ‖φ y_w x - φ y_l x‖ ≤ ‖φ y_w x‖ + ‖φ y_l x‖ := norm_sub_le _ _
      _ ≤ Φ + Φ := add_le_add (hφ.2 x y_w) (hφ.2 x y_l)
      _ = 2 * Φ := by ring
  have hdiff_sq : ‖φ y_w x - φ y_l x‖ ^ 2 ≤ 4 * Φ ^ 2 := by
    nlinarith [norm_nonneg (φ y_w x - φ y_l x), hφ.1]
  nlinarith [sq_nonneg ‖φ y_w x - φ y_l x‖, sq_nonneg Φ]

/-- Under `BoundedFeatureWith φ Φ`, the expected feature `φ̄_x(θ)` satisfies `‖φ̄_x(θ)‖ ≤ Φ`. -/
theorem norm_meanFeature_le {φ : Y → X → EuclideanSpace ℝ (Fin d)} {Φ : ℝ}
    (hφ : BoundedFeatureWith φ Φ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    ‖meanFeature φ θ x‖ ≤ Φ := by
  rw [boundedFeatureWith_iff] at hφ
  rw [meanFeature_eq_sum_softmaxPolicy]
  calc ‖∑ y' : Y, softmaxPolicy φ θ x y' • φ y' x‖
      ≤ ∑ y' : Y, ‖softmaxPolicy φ θ x y' • φ y' x‖ := norm_sum_le _ _
    _ = ∑ y' : Y, softmaxPolicy φ θ x y' * ‖φ y' x‖ := by
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (softmaxPolicy_nonneg φ θ x y')]
    _ ≤ ∑ y' : Y, softmaxPolicy φ θ x y' * Φ :=
        Finset.sum_le_sum fun y' _ ↦
          mul_le_mul_of_nonneg_left (hφ.2 x y') (softmaxPolicy_nonneg φ θ x y')
    _ = (∑ y' : Y, softmaxPolicy φ θ x y') * Φ := (Finset.sum_mul _ _ _).symm
    _ = Φ := by rw [sum_softmaxPolicy_eq_one, one_mul]

/-- Pointwise squared-norm bound `‖g_SFT(θ; x, y)‖^2 ≤ 4 Φ^2` under `BoundedFeatureWith φ Φ`. -/
theorem norm_softmaxSftGrad_sq_le {φ : Y → X → EuclideanSpace ℝ (Fin d)} {Φ : ℝ}
    (hφ : BoundedFeatureWith φ Φ) (x : X) (y : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖softmaxSftGrad φ x y θ‖ ^ 2 ≤ 4 * Φ ^ 2 := by
  have hφ' := hφ
  rw [boundedFeatureWith_iff] at hφ'
  rw [softmaxSftGrad_eq, norm_neg]
  have hdiff : ‖φ y x - meanFeature φ θ x‖ ≤ 2 * Φ := by
    calc ‖φ y x - meanFeature φ θ x‖ ≤ ‖φ y x‖ + ‖meanFeature φ θ x‖ := norm_sub_le _ _
      _ ≤ Φ + Φ := add_le_add (hφ'.2 x y) (norm_meanFeature_le hφ θ x)
      _ = 2 * Φ := by ring
  nlinarith [norm_nonneg (φ y x - meanFeature φ θ x), hφ'.1]

private lemma toReal_uniformFintype_fin (N : ℕ) [NeZero N] (i : Fin N) :
    (PMF.uniformFintype (Fin N) i).toReal = (N : ℝ)⁻¹ := by
  simp [PMF.uniformFintype_apply, ENNReal.toReal_inv]

/-- Dataset expectation second-moment bound for `softmaxDpoGrad` with explicit constant
`M₁ = 2 |β| Φ`. -/
theorem integral_norm_softmaxDpoGrad_sq_le [NeZero N₁]
    {φ : Y → X → EuclideanSpace ℝ (Fin d)} {Φ : ℝ} (hφ : BoundedFeatureWith φ Φ)
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (D_DPO : Fin N₁ → X × Y × Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ i, ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2
      ∂(PMF.uniformFintype (Fin N₁)).toMeasure ≤ (2 * |β| * Φ) ^ 2 := by
  rw [PMF.integral_eq_sum]
  have hN : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N₁))
  calc (∑ i : Fin N₁, (PMF.uniformFintype (Fin N₁) i).toReal •
          ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2)
      = ∑ i : Fin N₁, (N₁ : ℝ)⁻¹ *
          ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [toReal_uniformFintype_fin, smul_eq_mul]
    _ ≤ ∑ _i : Fin N₁, (N₁ : ℝ)⁻¹ * (4 * β ^ 2 * Φ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (norm_softmaxDpoGrad_sq_le hφ θ_ref β _ _ _ θ) (inv_nonneg.mpr hN.le)
    _ = (2 * |β| * Φ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
        have : |β| ^ 2 = β ^ 2 := sq_abs β
        nlinarith

/-- Dataset expectation second-moment bound for `softmaxSftGrad` with explicit constant
`M₂ = 2 Φ`. -/
theorem integral_norm_softmaxSftGrad_sq_le [NeZero N₂]
    {φ : Y → X → EuclideanSpace ℝ (Fin d)} {Φ : ℝ} (hφ : BoundedFeatureWith φ Φ)
    (D_SFT : Fin N₂ → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ i, ‖softmaxSftGrad φ (D_SFT i).1 (D_SFT i).2 θ‖ ^ 2
      ∂(PMF.uniformFintype (Fin N₂)).toMeasure ≤ (2 * Φ) ^ 2 := by
  rw [PMF.integral_eq_sum]
  have hN : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N₂))
  calc (∑ i : Fin N₂, (PMF.uniformFintype (Fin N₂) i).toReal •
          ‖softmaxSftGrad φ (D_SFT i).1 (D_SFT i).2 θ‖ ^ 2)
      = ∑ i : Fin N₂, (N₂ : ℝ)⁻¹ * ‖softmaxSftGrad φ (D_SFT i).1 (D_SFT i).2 θ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [toReal_uniformFintype_fin, smul_eq_mul]
    _ ≤ ∑ _i : Fin N₂, (N₂ : ℝ)⁻¹ * (4 * Φ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (norm_softmaxSftGrad_sq_le hφ _ _ θ) (inv_nonneg.mpr hN.le)
    _ = (2 * Φ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
        ring

/-- **Bounded second moment of stochastic gradients** under `BoundedFeature φ` and `0 < β`:
explicit uniform constants `M₁ = 2 β Φ > 0` and `M₂ = 2 Φ > 0`. -/
theorem prop_bounded_stoch_grad_of_boundedFeature [NeZero N₁] [NeZero N₂]
    (Θ : Set (EuclideanSpace ℝ (Fin d))) {φ : Y → X → EuclideanSpace ℝ (Fin d)}
    (hφ : BoundedFeature φ) (θ_ref : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y) :
    ∃ M₁ > 0, ∃ M₂ > 0, ∀ θ ∈ Θ,
      (∫ i, ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₁)).toMeasure ≤ M₁ ^ 2) ∧
      (∫ i, ‖softmaxSftGrad φ (D_SFT i).1 (D_SFT i).2 θ‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₂)).toMeasure ≤ M₂ ^ 2) := by
  have hφ' := hφ
  rw [boundedFeature_def] at hφ'
  obtain ⟨Φ, hΦ⟩ := hφ'
  have hΦ_pos : 0 < Φ := (boundedFeatureWith_iff.mp hΦ).1
  refine ⟨2 * β * Φ, by positivity, 2 * Φ, by positivity, fun θ _ ↦ ⟨?_, ?_⟩⟩
  · simpa [abs_of_pos hβ] using integral_norm_softmaxDpoGrad_sq_le hΦ θ_ref β D_DPO θ
  · exact integral_norm_softmaxSftGrad_sq_le hΦ D_SFT θ

/-- **Bounded second moment of stochastic gradients** for arbitrary finite datasets `D_DPO`,
`D_SFT` and finite output space `Y`, uniformly over `θ ∈ Θ`. -/
theorem prop_bounded_stoch_grad [NeZero N₁] [NeZero N₂]
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y) :
    ∃ M₁ > 0, ∃ M₂ > 0, ∀ θ ∈ Θ,
      (∫ i, ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₁)).toMeasure ≤ M₁ ^ 2) ∧
      (∫ i, ‖softmaxSftGrad φ (D_SFT i).1 (D_SFT i).2 θ‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₂)).toMeasure ≤ M₂ ^ 2) := by
  let Φ₁ : ℝ := ∑ i : Fin N₁,
    (‖φ (D_DPO i).2.1 (D_DPO i).1‖ + ‖φ (D_DPO i).2.2 (D_DPO i).1‖)
  let Φ₂ : ℝ := ∑ i : Fin N₂, ∑ y' : Y, ‖φ y' (D_SFT i).1‖
  let M₁ : ℝ := 1 + |β| * Φ₁
  let M₂ : ℝ := 1 + 2 * Φ₂
  have hΦ₁_nn : 0 ≤ Φ₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hΦ₂_nn : 0 ≤ Φ₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨M₁, by positivity, M₂, by positivity, fun θ _ ↦ ⟨?_, ?_⟩⟩
  · rw [PMF.integral_eq_sum]
    have hN₁ : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N₁))
    have hpt : ∀ i : Fin N₁,
        ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2 ≤ M₁ ^ 2 := by
      intro i
      rw [softmaxDpoGrad_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul]
      set s := Real.sigmoid (β * ⟪θ - θ_ref,
        φ (D_DPO i).2.1 (D_DPO i).1 - φ (D_DPO i).2.2 (D_DPO i).1⟫_ℝ)
      have hs0 : 0 ≤ 1 - s := by
        linarith [Real.sigmoid_le_one (β * ⟪θ - θ_ref,
          φ (D_DPO i).2.1 (D_DPO i).1 - φ (D_DPO i).2.2 (D_DPO i).1⟫_ℝ)]
      have hs1 : 1 - s ≤ 1 := by
        linarith [Real.sigmoid_nonneg (β * ⟪θ - θ_ref,
          φ (D_DPO i).2.1 (D_DPO i).1 - φ (D_DPO i).2.2 (D_DPO i).1⟫_ℝ)]
      have hle_sum : ‖φ (D_DPO i).2.1 (D_DPO i).1 - φ (D_DPO i).2.2 (D_DPO i).1‖ ≤ Φ₁ :=
        (norm_sub_le _ _).trans (Finset.single_le_sum
          (f := fun j : Fin N₁ ↦ ‖φ (D_DPO j).2.1 (D_DPO j).1‖ + ‖φ (D_DPO j).2.2 (D_DPO j).1‖)
          (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i))
      have hnorm_le :
          (|β| * |1 - s|) * ‖φ (D_DPO i).2.1 (D_DPO i).1 - φ (D_DPO i).2.2 (D_DPO i).1‖ ≤ M₁ := by
        rw [abs_of_nonneg hs0]
        have h1 : |β| * (1 - s) ≤ |β| := mul_le_of_le_one_right (abs_nonneg β) hs1
        have h2 : (|β| * (1 - s)) *
            ‖φ (D_DPO i).2.1 (D_DPO i).1 - φ (D_DPO i).2.2 (D_DPO i).1‖ ≤ |β| * Φ₁ :=
          mul_le_mul h1 hle_sum (norm_nonneg _) (abs_nonneg β)
        linarith
      exact pow_le_pow_left₀ (by positivity) hnorm_le 2
    calc (∑ i : Fin N₁, (PMF.uniformFintype (Fin N₁) i).toReal •
            ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2)
        ≤ ∑ _i : Fin N₁, (N₁ : ℝ)⁻¹ * M₁ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [toReal_uniformFintype_fin, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hpt i) (inv_nonneg.mpr hN₁.le)
      _ = M₁ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hN₁.ne', one_mul]
  · rw [PMF.integral_eq_sum]
    have hN₂ : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N₂))
    have hpt : ∀ i : Fin N₂,
        ‖softmaxSftGrad φ (D_SFT i).1 (D_SFT i).2 θ‖ ^ 2 ≤ M₂ ^ 2 := by
      intro i
      rw [softmaxSftGrad_eq, norm_neg]
      have hrow : ∑ y' : Y, ‖φ y' (D_SFT i).1‖ ≤ Φ₂ :=
        Finset.single_le_sum (f := fun j : Fin N₂ ↦ ∑ y' : Y, ‖φ y' (D_SFT j).1‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hy : ‖φ (D_SFT i).2 (D_SFT i).1‖ ≤ Φ₂ :=
        (Finset.single_le_sum (f := fun y' : Y ↦ ‖φ y' (D_SFT i).1‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)).trans hrow
      have hmean : ‖meanFeature φ θ (D_SFT i).1‖ ≤ Φ₂ := by
        rw [meanFeature_eq_sum_softmaxPolicy]
        calc ‖∑ y' : Y, softmaxPolicy φ θ (D_SFT i).1 y' • φ y' (D_SFT i).1‖
            ≤ ∑ y' : Y, ‖softmaxPolicy φ θ (D_SFT i).1 y' • φ y' (D_SFT i).1‖ := norm_sum_le _ _
          _ ≤ ∑ y' : Y, 1 * ‖φ y' (D_SFT i).1‖ := by
              refine Finset.sum_le_sum fun y' _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (softmaxPolicy_nonneg φ θ _ y')]
              exact mul_le_mul_of_nonneg_right (softmaxPolicy_le_one φ θ _ y') (norm_nonneg _)
          _ = ∑ y' : Y, ‖φ y' (D_SFT i).1‖ := by simp
          _ ≤ Φ₂ := hrow
      have hle : ‖φ (D_SFT i).2 (D_SFT i).1 - meanFeature φ θ (D_SFT i).1‖ ≤ M₂ := by
        have := norm_sub_le (φ (D_SFT i).2 (D_SFT i).1) (meanFeature φ θ (D_SFT i).1)
        linarith
      nlinarith [norm_nonneg (φ (D_SFT i).2 (D_SFT i).1 - meanFeature φ θ (D_SFT i).1)]
    calc (∑ i : Fin N₂, (PMF.uniformFintype (Fin N₂) i).toReal •
            ‖softmaxSftGrad φ (D_SFT i).1 (D_SFT i).2 θ‖ ^ 2)
        ≤ ∑ _i : Fin N₂, (N₂ : ℝ)⁻¹ * M₂ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [toReal_uniformFintype_fin, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hpt i) (inv_nonneg.mpr hN₂.le)
      _ = M₂ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hN₂.ne', one_mul]

end SecondMoments

/-! ### 4. Hessian positive semidefiniteness and convexity of DPO, SFT, and mixture objectives -/

section Convexity

variable {d N₁ N₂ : ℕ} {X Y : Type*} [Fintype Y] [Nonempty Y]

/-- Fréchet derivative (Hessian operator) of `softmaxDpoGrad` at `θ`:
`D_θ g_DPO(θ)[v] = (β^2 σ(h_β) (1 - σ(h_β)) ⟪Δφ, v⟫) • Δφ`. -/
theorem hasFDerivAt_softmaxDpoGrad (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    let Δφ := φ y_w x - φ y_l x
    let h := β * ⟪θ - θ_ref, Δφ⟫_ℝ
    HasFDerivAt (softmaxDpoGrad φ θ_ref β x y_w y_l)
      ((β ^ 2 * Real.sigmoid h * (1 - Real.sigmoid h)) • ((innerSL ℝ Δφ).smulRight Δφ)) θ := by
  intro Δφ h
  have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ β * ⟪u - θ_ref, Δφ⟫_ℝ)
      (β • innerSL ℝ Δφ) θ := by
    have h1 : (fun u : EuclideanSpace ℝ (Fin d) ↦ β * ⟪u - θ_ref, Δφ⟫_ℝ) =
        fun u ↦ β * (⟪u, Δφ⟫_ℝ - ⟪θ_ref, Δφ⟫_ℝ) := by
      funext u; rw [inner_sub_left]
    rw [h1]
    exact ((hasFDerivAt_inner_const Δφ θ).sub_const _).const_mul β
  have hsig : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.sigmoid (β * ⟪u - θ_ref, Δφ⟫_ℝ))
      ((Real.sigmoid h * (1 - Real.sigmoid h)) • (β • innerSL ℝ Δφ)) θ := by
    have hc := (Real.hasDerivAt_sigmoid h).comp_hasFDerivAt θ hlin
    convert hc using 1
    rfl
  have hcoef : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        -(β * (1 - Real.sigmoid (β * ⟪u - θ_ref, Δφ⟫_ℝ))))
      ((β ^ 2 * Real.sigmoid h * (1 - Real.sigmoid h)) • innerSL ℝ Δφ) θ := by
    have h1 : (fun u : EuclideanSpace ℝ (Fin d) ↦
        -(β * (1 - Real.sigmoid (β * ⟪u - θ_ref, Δφ⟫_ℝ)))) =
        fun u ↦ β * Real.sigmoid (β * ⟪u - θ_ref, Δφ⟫_ℝ) - β := by
      funext u; ring
    rw [h1]
    convert (hsig.const_mul β).sub_const β using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hsmul := hcoef.smul_const Δφ
  convert hsmul using 1
  · funext u
    rw [softmaxDpoGrad_eq, neg_smul]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_assoc]

/-- Positive semidefiniteness of the per-sample DPO Hessian quadratic form:
`0 ≤ ⟪v, D_θ g_DPO(θ)[v]⟫`. -/
theorem hessianQuadForm_softmaxDpo_nonneg (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y)
    (θ v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, fderiv ℝ (softmaxDpoGrad φ θ_ref β x y_w y_l) θ v⟫_ℝ := by
  rw [(hasFDerivAt_softmaxDpoGrad φ θ_ref β x y_w y_l θ).fderiv]
  set Δφ := φ y_w x - φ y_l x
  set h := β * ⟪θ - θ_ref, Δφ⟫_ℝ
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_smul_right]
  have h1 : 0 ≤ Real.sigmoid h := Real.sigmoid_nonneg h
  have h2 : 0 ≤ 1 - Real.sigmoid h := by linarith [Real.sigmoid_le_one h]
  have hinner : ⟪Δφ, v⟫_ℝ * ⟪v, Δφ⟫_ℝ = ⟪v, Δφ⟫_ℝ ^ 2 := by rw [real_inner_comm Δφ v, sq]
  rw [← mul_assoc, mul_assoc _ _ ⟪v, Δφ⟫_ℝ, hinner]
  positivity

/-- Fréchet derivative (Hessian operator) of `softmaxSftGrad` at `θ`:
`D_θ g_SFT(θ)[v] = ∑_{y'} π_θ(y' | x) ⟪φ_{y', x}, v⟫ φ_{y', x} - ⟪φ̄_x(θ), v⟫ φ̄_x(θ)`. -/
theorem hasFDerivAt_softmaxSftGrad (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (x : X) (y : Y) (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (softmaxSftGrad φ x y)
      ((∑ y' : Y, softmaxPolicy φ θ x y' • ((innerSL ℝ (φ y' x)).smulRight (φ y' x))) -
        (innerSL ℝ (meanFeature φ θ x)).smulRight (meanFeature φ θ x)) θ := by
  have hp : ∀ y' : Y, HasFDerivAt (fun u ↦ softmaxPolicy φ u x y')
      (innerSL ℝ (softmaxPolicy φ θ x y' • (φ y' x - meanFeature φ θ x))) θ := fun y' ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_softmaxPolicy φ x y' θ)
  have hterm : ∀ y' : Y, HasFDerivAt (fun u ↦ softmaxPolicy φ u x y' • φ y' x)
      ((innerSL ℝ (softmaxPolicy φ θ x y' • (φ y' x - meanFeature φ θ x))).smulRight
        (φ y' x)) θ := fun y' ↦ (hp y').smul_const (φ y' x)
  have hmean : HasFDerivAt (fun u ↦ meanFeature φ u x)
      (∑ y' : Y, (innerSL ℝ (softmaxPolicy φ θ x y' • (φ y' x - meanFeature φ θ x))).smulRight
        (φ y' x)) θ := by
    have heq : (fun u ↦ meanFeature φ u x) =
        ∑ y' ∈ (Finset.univ : Finset Y), fun u ↦ softmaxPolicy φ u x y' • φ y' x := by
      funext u
      rw [meanFeature_eq_sum_softmaxPolicy φ u x, Finset.sum_apply]
    rw [heq]
    exact HasFDerivAt.sum fun y' _ ↦ hterm y'
  have hsft : (softmaxSftGrad φ x y) = fun u ↦ meanFeature φ u x - φ y x := by
    funext u; rw [softmaxSftGrad_eq, neg_sub]
  rw [hsft]
  convert hmean.sub_const (φ y x) using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  have hbar : ⟪meanFeature φ θ x, v⟫_ℝ • meanFeature φ θ x =
      ∑ y' : Y, (softmaxPolicy φ θ x y' * ⟪meanFeature φ θ x, v⟫_ℝ) • φ y' x := by
    rw [meanFeature_eq_sum_softmaxPolicy φ θ x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [smul_smul, mul_comm]
  rw [hbar, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  ring

/-- The per-sample SFT Hessian quadratic form equals the softmax feature variance along `v`:
`⟪v, D_θ g_SFT(θ)[v]⟫ = ∑_{y'} p_{y'} ⟪v, φ_{y', x}⟫^2 - (∑_{y'} p_{y'} ⟪v, φ_{y', x}⟫)^2`. -/
theorem hessianQuadForm_softmaxSft_eq_variance (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (x : X) (y : Y) (θ v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, fderiv ℝ (softmaxSftGrad φ x y) θ v⟫_ℝ =
      (∑ y' : Y, softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ ^ 2) -
        (∑ y' : Y, softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ) ^ 2 := by
  rw [(hasFDerivAt_softmaxSftGrad φ x y θ).fderiv]
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sub_right, inner_sum, inner_smul_right]
  have h1 : (∑ y' : Y, softmaxPolicy φ θ x y' * (⟪φ y' x, v⟫_ℝ * ⟪v, φ y' x⟫_ℝ)) =
      ∑ y' : Y, softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [real_inner_comm (φ y' x) v, sq]
  have h2 : ⟪meanFeature φ θ x, v⟫_ℝ * ⟪v, meanFeature φ θ x⟫_ℝ =
      (∑ y' : Y, softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ) ^ 2 := by
    rw [real_inner_comm v (meanFeature φ θ x), ← sq, meanFeature_eq_sum_softmaxPolicy,
      inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [inner_smul_right]
  rw [h1, h2]

/-- Positive semidefiniteness of the per-sample SFT Hessian quadratic form via Jensen's
variance identity. -/
theorem hessianQuadForm_softmaxSft_nonneg (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (x : X) (y : Y) (θ v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, fderiv ℝ (softmaxSftGrad φ x y) θ v⟫_ℝ := by
  rw [hessianQuadForm_softmaxSft_eq_variance]
  set μ := ∑ y' : Y, softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ
  have hsum1 : ∑ y' : Y, softmaxPolicy φ θ x y' = 1 := sum_softmaxPolicy_eq_one φ θ x
  have hvar : (∑ y' : Y, softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ ^ 2) - μ ^ 2 =
      ∑ y' : Y, softmaxPolicy φ θ x y' * (⟪v, φ y' x⟫_ℝ - μ) ^ 2 := by
    have expand : (∑ y' : Y, softmaxPolicy φ θ x y' * (⟪v, φ y' x⟫_ℝ - μ) ^ 2) =
        (∑ y' : Y, softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ ^ 2) -
          2 * μ * (∑ y' : Y, softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ) +
          (∑ y' : Y, softmaxPolicy φ θ x y') * μ ^ 2 := by
      calc (∑ y' : Y, softmaxPolicy φ θ x y' * (⟪v, φ y' x⟫_ℝ - μ) ^ 2)
          = ∑ y' : Y, (softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ ^ 2 -
              2 * μ * (softmaxPolicy φ θ x y' * ⟪v, φ y' x⟫_ℝ) +
              softmaxPolicy φ θ x y' * μ ^ 2) := by
            refine Finset.sum_congr rfl fun y' _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul]
    rw [expand, hsum1]
    dsimp [μ]
    ring
  rw [hvar]
  exact Finset.sum_nonneg fun y' _ ↦
    mul_nonneg (softmaxPolicy_nonneg φ θ x y') (sq_nonneg _)

/-- Helper: positive-semidefinite Fréchet derivative of a gradient field implies gradient
monotonicity `0 ≤ ⟪g θ₂ - g θ₁, θ₂ - θ₁⟫_ℝ` by the 1D Mean Value Theorem along the segment. -/
private lemma inner_grad_sub_nonneg_of_fderiv_nonneg
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_diff : Differentiable ℝ g)
    (hpsd : ∀ θ v : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪v, fderiv ℝ g θ v⟫_ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪g θ₂ - g θ₁, θ₂ - θ₁⟫_ℝ := by
  let v := θ₂ - θ₁
  let ψ : ℝ → ℝ := fun t ↦ ⟪v, g (θ₁ + t • v)⟫_ℝ
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ⟪v, fderiv ℝ g (θ₁ + t • v) v⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ θ₁ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add θ₁
    have hg_at : HasDerivAt (fun s : ℝ ↦ g (θ₁ + s • v)) (fderiv ℝ g (θ₁ + t • v) v) t :=
      (hg_diff (θ₁ + t • v)).hasFDerivAt.comp_hasDerivAt t hline
    let hclm : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ v
    convert hclm.hasFDerivAt.comp_hasDerivAt t hg_at using 1
    · rfl
    · simp [hclm]
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t ↦ ⟪v, fderiv ℝ g (θ₁ + t • v) v⟫_ℝ) zero_lt_one
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hψ_deriv t)
  have hslope : ψ 1 - ψ 0 = ⟪v, fderiv ℝ g (θ₁ + c • v) v⟫_ℝ := by
    simpa [slope_def_field] using hc.symm
  have hdiff_eq : ⟪g θ₂ - g θ₁, θ₂ - θ₁⟫_ℝ = ψ 1 - ψ 0 := by
    dsimp [ψ, v]
    rw [one_smul, zero_smul, add_zero, add_sub_cancel, ← inner_sub_right, real_inner_comm]
  rw [hdiff_eq, hslope]
  exact hpsd (θ₁ + c • v) v

private lemma convexOn_sum_finset {ι : Type*} (s : Finset ι)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Convex ℝ Θ)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Θ (f i)) :
    ConvexOn ℝ Θ (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) hΘ
  | @insert a s ha ih =>
    have h1 : ConvexOn ℝ Θ (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : ConvexOn ℝ Θ (fun θ ↦ ∑ i ∈ s, f i θ) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun θ ↦ ∑ i ∈ insert a s, f i θ) = f a + fun θ ↦ ∑ i ∈ s, f i θ := by
      funext θ; simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

/-- Single-sample softmax DPO loss is convex on every convex set `Θ`. -/
theorem convexOn_dpoSampleLoss_softmaxPolicy {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ : Convex ℝ Θ) (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : X) (y_w y_l : Y) :
    ConvexOn ℝ Θ (dpoSampleLoss (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β x y_w y_l) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt hΘ
    (fun θ _ ↦ hasGradientAt_dpoSampleLoss_softmaxPolicy φ θ_ref β x y_w y_l θ)]
  intro θ₁ _ θ₂ _
  exact inner_grad_sub_nonneg_of_fderiv_nonneg
    (fun θ ↦ (hasFDerivAt_softmaxDpoGrad φ θ_ref β x y_w y_l θ).differentiableAt)
    (hessianQuadForm_softmaxDpo_nonneg φ θ_ref β x y_w y_l) θ₁ θ₂

/-- Single-sample softmax SFT loss is convex on every convex set `Θ`. -/
theorem convexOn_sftSampleLoss_softmaxPolicy {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ : Convex ℝ Θ) (φ : Y → X → EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    ConvexOn ℝ Θ (sftSampleLoss (softmaxPolicy φ) x y) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt hΘ
    (fun θ _ ↦ hasGradientAt_sftSampleLoss_softmaxPolicy φ x y θ)]
  intro θ₁ _ θ₂ _
  exact inner_grad_sub_nonneg_of_fderiv_nonneg
    (fun θ ↦ (hasFDerivAt_softmaxSftGrad φ x y θ).differentiableAt)
    (hessianQuadForm_softmaxSft_nonneg φ x y) θ₁ θ₂

/-- The empirical DPO objective `softmaxDpoObj` is convex on every convex set `Θ`. -/
theorem convexOn_softmaxDpoObj {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Convex ℝ Θ)
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) :
    ConvexOn ℝ Θ (softmaxDpoObj φ θ_ref β D_DPO) := by
  have heq : softmaxDpoObj φ θ_ref β D_DPO =
      (1 / (N₁ : ℝ)) • fun θ ↦ ∑ i : Fin N₁,
        dpoSampleLoss (softmaxPolicy φ) (softmaxPolicy φ θ_ref) β
          (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ := by
    funext θ; simp [softmaxDpoObj_def, dpoObj_eq_avg_dpoSampleLoss]
  rw [heq]
  exact (convexOn_sum_finset Finset.univ hΘ fun i _ ↦
    convexOn_dpoSampleLoss_softmaxPolicy hΘ φ θ_ref β _ _ _).smul (by positivity)

/-- The empirical SFT objective `softmaxSftObj` is convex on every convex set `Θ`. -/
theorem convexOn_softmaxSftObj {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Convex ℝ Θ)
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (D_SFT : Fin N₂ → X × Y) :
    ConvexOn ℝ Θ (softmaxSftObj φ D_SFT) := by
  have heq : softmaxSftObj φ D_SFT =
      (1 / (N₂ : ℝ)) • fun θ ↦ ∑ i : Fin N₂,
        sftSampleLoss (softmaxPolicy φ) (D_SFT i).1 (D_SFT i).2 θ := by
    funext θ; simp [softmaxSftObj_def, sftObj_eq_avg_sftSampleLoss]
  rw [heq]
  exact (convexOn_sum_finset Finset.univ hΘ fun i _ ↦
    convexOn_sftSampleLoss_softmaxPolicy hΘ φ _ _).smul (by positivity)

/-- For any `λ ∈ [0, 1]`, the scalarized mixture objective `f_{Mix, λ}` is convex on every
convex set `Θ`. -/
theorem convexOn_mixObj_softmax {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Convex ℝ Θ)
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y) {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    ConvexOn ℝ Θ (mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam) := by
  have h1 := (convexOn_softmaxDpoObj hΘ φ θ_ref β D_DPO).smul hlam₀
  have h2 := (convexOn_softmaxSftObj hΘ φ D_SFT).smul (show 0 ≤ 1 - lam by linarith)
  have heq : mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam =
      lam • softmaxDpoObj φ θ_ref β D_DPO + (1 - lam) • softmaxSftObj φ D_SFT := by
    funext θ; simp
  rw [heq]
  exact h1.add h2

/-- **Convexity of objectives**: for every feature map `φ` (in particular under `BoundedFeature φ`),
both `f_DPO` and `f_SFT` — as well as `f_{Mix, λ}` for every `λ ∈ [0, 1]` — are globally convex
on `ℝ^d`. -/
theorem prop_convex (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y) :
    ConvexOn ℝ Set.univ (softmaxDpoObj φ θ_ref β D_DPO) ∧
      ConvexOn ℝ Set.univ (softmaxSftObj φ D_SFT) ∧
      ∀ lam ∈ Icc (0 : ℝ) 1,
        ConvexOn ℝ Set.univ
          (mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam) :=
  ⟨convexOn_softmaxDpoObj convex_univ φ θ_ref β D_DPO,
    convexOn_softmaxSftObj convex_univ φ D_SFT,
    fun _ hlam ↦ convexOn_mixObj_softmax convex_univ φ θ_ref β D_DPO D_SFT hlam.1 hlam.2⟩

end Convexity

end Papers.arxiv_2410_15483
