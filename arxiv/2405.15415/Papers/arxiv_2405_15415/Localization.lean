module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v1), https://arxiv.org/abs/2405.15415v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2405_15415.Covariance

import Mathlib.Analysis.Convex.Mul

/-!
# Prediction-Powered RSSI Indoor Localization via Regularized ELM

This module formalizes the single-hidden-layer extreme learning machine (ELM) model, ridge-
regularized sample and population objectives, generalized linear convexity and strict convexity of
the ERM and tuned CPPI losses, positive-definite ridge normal equations, and closed-form ERM
minimizer characterization from Section VII of Sifaou and Simeone, *Semi-Supervised Learning via
Cross-Prediction-Powered Inference for Wireless Systems* (`arXiv:2405.15415v1`), in Lean under
standard Lean axioms.

## Main declarations

* `elmHidden`, `elmPredict`, `elmSampleLoss`, `elmSampleLoss_elmHidden_eq_norm_sq`,
  `elmPopulationLoss`, `populationLoss_elmSampleLoss_eq_elmPopulationLoss`,
  `isPopulationMinimizer_elmSampleLoss_iff`: ELM hidden feature map, 2D location predictor,
  ridge-regularized sample and population objectives, and population minimizer equivalence.
* `elmSampleLoss_convexOn`, `elmSampleLoss_strictConvexOn`, `ermLoss_elmSampleLoss_convexOn`,
  `ermLoss_elmSampleLoss_strictConvexOn`, `tunedCppiLoss_elmSampleLoss_convexOn`,
  `tunedCppiLoss_elmSampleLoss_strictConvexOn`, `IsTunedCppiMinimizer.eq_of_elmSampleLoss`:
  pointwise, ERM, and tuned CPPI convexity/strict convexity and unique tuned CPPI minimizer.
* `elmRidgeMatrix`, `elmRidgeRhs`, `elmRidgeSolution`, `elmRidgeMatrix_posSemidef`,
  `elmRidgeMatrix_posDef`, `isMinOn_ermLoss_elmSampleLoss_iff`,
  `isErmMinimizer_elmSampleLoss_iff`, `isMinOn_ermLoss_elmSampleLoss_iff_eq_elmRidgeSolution`,
  `isErmMinimizer_elmSampleLoss_iff_eq_elmRidgeSolution`, `elm_localization_witness`:
  ridge Gram matrix, normal-equation characterization, unique closed-form ridge solution, and
  concrete ReLU localization witness.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2405.15415v1`):

* Section VII (`\label{loc_application}`, eqs. (41)–(42), lines 1212–1216): `elmHidden`,
  `elmPredict`, `elmSampleLoss`, `elmSampleLoss_elmHidden_eq_norm_sq`, `elmPopulationLoss`,
  `populationLoss_elmSampleLoss_eq_elmPopulationLoss`,
  `isPopulationMinimizer_elmSampleLoss_iff`.
* Section VII-A–B: `elmSampleLoss_convexOn`,
  `elmSampleLoss_strictConvexOn`, `tunedCppiLoss_elmSampleLoss_convexOn`,
  `tunedCppiLoss_elmSampleLoss_strictConvexOn`, `IsTunedCppiMinimizer.eq_of_elmSampleLoss`,
  `elmRidgeMatrix`, `elmRidgeMatrix_posDef`, `elmRidgeSolution`,
  `isMinOn_ermLoss_elmSampleLoss_iff`, `isErmMinimizer_elmSampleLoss_iff`,
  `isMinOn_ermLoss_elmSampleLoss_iff_eq_elmRidgeSolution`,
  `isErmMinimizer_elmSampleLoss_iff_eq_elmRidgeSolution`, `elm_localization_witness`.

## Formalization notes

None (note that eq. (42) in `arxiv_version.tex:1216` places $\mathbb{E}[\cdot]$ inside
the per-sample loss $\ell_\theta(X, Y)$; `elmSampleLoss` separates the per-sample loss from its
expectation `elmPopulationLoss` in `populationLoss_elmSampleLoss_eq_elmPopulationLoss`).
-/

public section

namespace Papers.arxiv_2405_15415

open scoped InnerProductSpace Matrix
open MeasureTheory Set Finset WithLp

/-! ### Private Convexity Helpers -/

section Helpers

private lemma strictConvexOn_sq_univ : StrictConvexOn ℝ Set.univ (fun θ : ℝ ↦ θ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have h1 : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (a + b) - a ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have h2 : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (a + b) - b ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a - a ^ 2) * x ^ 2 + (b - b ^ 2) * y ^ 2 - 2 * a * b * x * y := by ring
      _ = a * b * (x - y) ^ 2 := by rw [h1, h2]; ring
  dsimp only; simp only [smul_eq_mul]; linarith

private lemma convexOn_sq_univ : ConvexOn ℝ Set.univ (fun θ : ℝ ↦ θ ^ 2) :=
  strictConvexOn_sq_univ.convexOn

private lemma strictConvexOn_norm_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))
  have h1 : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (a + b) - a ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have h2 : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (a + b) - b ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
          ((a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2)
        = (a - a ^ 2) * ‖x‖ ^ 2 + (b - b ^ 2) * ‖y‖ ^ 2 - 2 * a * b * ⟪x, y⟫_ℝ := by ring
      _ = a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by rw [h1, h2]; ring
  dsimp only; simp only [smul_eq_mul]; linarith

private lemma convexOn_norm_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) :=
  strictConvexOn_norm_sq_univ.convexOn

private lemma convexOn_sum_norm_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) :
    ConvexOn ℝ Set.univ (fun θ : Fin k → E ↦ ∑ j : Fin k, ‖θ j‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦
    convexOn_norm_sq_univ.2 (mem_univ (x j)) (mem_univ (y j)) ha hb hab

private lemma strictConvexOn_sum_norm_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) :
    StrictConvexOn ℝ Set.univ (fun θ : Fin k → E ↦ ∑ j : Fin k, ‖θ j‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : ∃ j₀ : Fin k, x j₀ ≠ y j₀ := by by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨j₀, hj₀⟩ := hne
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · exact convexOn_norm_sq_univ.2 (mem_univ (x j)) (mem_univ (y j)) ha.le hb.le hab
  · exact strictConvexOn_norm_sq_univ.2 (mem_univ (x j₀)) (mem_univ (y j₀)) hj₀ ha hb hab

private lemma convexOn_inner_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ ⟪x, θ⟫_ℝ ^ 2) :=
  convexOn_sq_univ.comp_linearMap (innerSL ℝ x).toLinearMap

end Helpers

/-! ### ELM Architecture, Losses, and Convexity -/

section ELMModel

/-- Single-hidden-layer ELM hidden feature map $h(x) = \sigma(W x + b) \in \mathbb{R}^p$. -/
def elmHidden {m p : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin p) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ act ((W *ᵥ x.ofLp) i + b i))

/-- Function-level expansion of `elmHidden`. -/
lemma elmHidden_def {m p : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin p) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) :
    elmHidden act W b = fun x ↦ WithLp.toLp 2 (fun i ↦ act ((W *ᵥ x.ofLp) i + b i)) := by rfl

/-- Coordinatewise evaluation of `elmHidden`. -/
@[simp, grind =] lemma elmHidden_apply {m p : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin p) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin m)) (i : Fin p) :
    elmHidden act W b x i = act ((W *ᵥ x.ofLp) i + b i) := by rfl

/-- ELM regression predictor $\hat{Y} = [\langle h(x), \theta_0 \rangle,
\langle h(x), \theta_1 \rangle]^T \in \mathbb{R}^2$. -/
noncomputable def elmPredict {m p : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin p) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (θ : Fin 2 → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j ↦ ⟪elmHidden act W b x, θ j⟫_ℝ)

/-- Function-level expansion of `elmPredict`. -/
lemma elmPredict_def {m p : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin p) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) :
    elmPredict act W b θ = fun x ↦ WithLp.toLp 2 (fun j ↦ ⟪elmHidden act W b x, θ j⟫_ℝ) := by rfl

/-- Coordinatewise evaluation of `elmPredict`. -/
@[simp, grind =] lemma elmPredict_apply {m p : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin p) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (θ : Fin 2 → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin m)) (j : Fin 2) :
    elmPredict act W b θ x j = ⟪elmHidden act W b x, θ j⟫_ℝ := by rfl

/-- Ridge-regularized per-sample squared-error loss for ELM regression:
$\sum_{j=0}^1 (y_j - \langle h(x), \theta_j \rangle)^2 + \gamma \sum_{j=0}^1 \|\theta_j\|_2^2$. -/
noncomputable def elmSampleLoss {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 2, (y j - ⟪h x, θ j⟫_ℝ) ^ 2 + γ * ∑ j : Fin 2, ‖θ j‖ ^ 2

/-- Function-level expansion of `elmSampleLoss`. -/
lemma elmSampleLoss_def {m p : ℕ} (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (γ : ℝ) : elmSampleLoss h γ = fun θ x y ↦
      ∑ j : Fin 2, (y j - ⟪h x, θ j⟫_ℝ) ^ 2 + γ * ∑ j : Fin 2, ‖θ j‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `elmSampleLoss`. -/
@[simp, grind =] lemma elmSampleLoss_apply {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin 2)) : elmSampleLoss h γ θ x y =
      ∑ j : Fin 2, (y j - ⟪h x, θ j⟫_ℝ) ^ 2 + γ * ∑ j : Fin 2, ‖θ j‖ ^ 2 := by rfl

/-- For `h = elmHidden act W b`, `elmSampleLoss` equals the squared Euclidean prediction error
$\|y - \hat{Y}(x)\|_2^2$ plus the ridge penalty $\gamma \sum_{j=0}^1 \|\theta_j\|_2^2$. -/
theorem elmSampleLoss_elmHidden_eq_norm_sq {m p : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin p) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (γ : ℝ) (θ : Fin 2 → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin 2)) :
    elmSampleLoss (elmHidden act W b) γ θ x y =
      ‖y - elmPredict act W b θ x‖ ^ 2 + γ * ∑ j : Fin 2, ‖θ j‖ ^ 2 := by
  rw [elmSampleLoss_apply, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, elmPredict_apply]

/-- Population ELM objective $\sum_{j=0}^1 \mathbb{E}[(Y_j - \langle h(X), \theta_j \rangle)^2] +
\gamma \sum_{j=0}^1 \|\theta_j\|_2^2$. -/
noncomputable def elmPopulationLoss {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (P_XY : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2)))
    (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∑ j : Fin 2, ∫ z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2),
    (z.2 j - ⟪h z.1, θ j⟫_ℝ) ^ 2 ∂P_XY) + γ * ∑ j : Fin 2, ‖θ j‖ ^ 2

/-- Function-level expansion of `elmPopulationLoss`. -/
lemma elmPopulationLoss_def {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (P_XY : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2))) :
    elmPopulationLoss h γ P_XY = fun θ ↦
      (∑ j : Fin 2, ∫ z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2),
        (z.2 j - ⟪h z.1, θ j⟫_ℝ) ^ 2 ∂P_XY) + γ * ∑ j : Fin 2, ‖θ j‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `elmPopulationLoss`. -/
@[simp, grind =] lemma elmPopulationLoss_apply {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (P_XY : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2)))
    (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) : elmPopulationLoss h γ P_XY θ =
      (∑ j : Fin 2, ∫ z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2),
        (z.2 j - ⟪h z.1, θ j⟫_ℝ) ^ 2 ∂P_XY) + γ * ∑ j : Fin 2, ‖θ j‖ ^ 2 := by rfl

/-- Under a probability measure `P_XY`, `populationLoss (elmSampleLoss h γ) P_XY θ` equals
`elmPopulationLoss h γ P_XY θ`. -/
theorem populationLoss_elmSampleLoss_eq_elmPopulationLoss {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    {P_XY : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure P_XY] {θ : Fin 2 → EuclideanSpace ℝ (Fin p)}
    (hInt : ∀ j : Fin 2, Integrable (fun z : EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin 2) ↦ (z.2 j - ⟪h z.1, θ j⟫_ℝ) ^ 2) P_XY) :
    populationLoss (elmSampleLoss h γ) P_XY θ = elmPopulationLoss h γ P_XY θ := by
  rw [populationLoss_apply, elmPopulationLoss_apply]
  simp_rw [elmSampleLoss_apply]
  rw [integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hInt j) (integrable_const _),
    integral_finsetSum Finset.univ fun j _ ↦ hInt j, integral_const]
  simp

/-- When all coordinate squared-error residuals are integrable under `P_XY`,
`IsPopulationMinimizer (elmSampleLoss h γ) P_XY θ` is equivalent to global minimization of
`elmPopulationLoss h γ P_XY`. -/
theorem isPopulationMinimizer_elmSampleLoss_iff {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    {P_XY : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure P_XY]
    (hInt : ∀ (ϑ : Fin 2 → EuclideanSpace ℝ (Fin p)) (j : Fin 2),
      Integrable (fun z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2) ↦
        (z.2 j - ⟪h z.1, ϑ j⟫_ℝ) ^ 2) P_XY)
    (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) :
    IsPopulationMinimizer (elmSampleLoss h γ) P_XY θ ↔
      IsMinOn (elmPopulationLoss h γ P_XY) Set.univ θ := by
  rw [isPopulationMinimizer_def]
  have hEq : populationLoss (elmSampleLoss h γ) P_XY = elmPopulationLoss h γ P_XY := by
    ext ϑ; exact populationLoss_elmSampleLoss_eq_elmPopulationLoss h γ (hInt ϑ)
  rw [hEq]

private noncomputable def elmBase {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j : Fin 2, ⟪h x, θ j⟫_ℝ ^ 2 + γ * ∑ j : Fin 2, ‖θ j‖ ^ 2

private noncomputable def elmLin {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin 2)) :
    (Fin 2 → EuclideanSpace ℝ (Fin p)) →ₗ[ℝ] ℝ where
  toFun θ := ∑ j : Fin 2, (-2 * y j) * ⟪h x, θ j⟫_ℝ
  map_add' θ₁ θ₂ := by simp only [Pi.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]
  map_smul' c θ := by
    simp only [Pi.smul_apply, real_inner_smul_right, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma elmSampleLoss_glm {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin 2)) :
    elmSampleLoss h γ θ x y = elmBase h γ x θ + elmLin h x y θ + ∑ j : Fin 2, y j ^ 2 := by
  simp only [elmSampleLoss_apply, elmBase, elmLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hs : ∑ j : Fin 2, (y j - ⟪h x, θ j⟫_ℝ) ^ 2 =
      ∑ j : Fin 2, (⟪h x, θ j⟫_ℝ ^ 2 + (-2 * y j) * ⟪h x, θ j⟫_ℝ + y j ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

private lemma elmBase_sum_convexOn {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (fun θ : Fin 2 → EuclideanSpace ℝ (Fin p) ↦
      ∑ j : Fin 2, ⟪h x, θ j⟫_ℝ ^ 2) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦
    (convexOn_inner_sq_univ (h x)).2 (mem_univ (θ₁ j)) (mem_univ (θ₂ j)) ha hb hab

private lemma elmBase_convexOn {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin m)) : ConvexOn ℝ Set.univ (elmBase h γ x) :=
  (elmBase_sum_convexOn h x).add ((convexOn_sum_norm_sq_univ 2).smul hγ)

private lemma elmBase_strictConvexOn {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin m)) : StrictConvexOn ℝ Set.univ (elmBase h γ x) := by
  have h2 : StrictConvexOn ℝ Set.univ (fun θ : Fin 2 → EuclideanSpace ℝ (Fin p) ↦
      γ * ∑ j : Fin 2, ‖θ j‖ ^ 2) := by
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
    have hlt := (strictConvexOn_sum_norm_sq_univ 2).2 (mem_univ θ₁) (mem_univ θ₂) hne ha hb hab
    simpa [smul_eq_mul, mul_add, mul_left_comm] using mul_lt_mul_of_pos_left hlt hγ
  exact (elmBase_sum_convexOn h x).add_strictConvexOn h2

/-- Pointwise convexity of `elmSampleLoss` when `0 ≤ γ`. -/
theorem elmSampleLoss_convexOn {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun θ ↦ elmSampleLoss h γ θ x y) := by
  have hEq : (fun θ ↦ elmSampleLoss h γ θ x y) =
      fun θ ↦ elmBase h γ x θ + (elmLin h x y θ + ∑ j : Fin 2, y j ^ 2) := by
    ext θ; rw [elmSampleLoss_glm]; ring
  rw [hEq]
  exact (elmBase_convexOn h hγ x).add (((elmLin h x y).convexOn convex_univ).add_const _)

/-- Pointwise strict convexity of `elmSampleLoss` when `0 < γ`. -/
theorem elmSampleLoss_strictConvexOn {m p : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin 2)) :
    StrictConvexOn ℝ Set.univ (fun θ ↦ elmSampleLoss h γ θ x y) := by
  have hEq : (fun θ ↦ elmSampleLoss h γ θ x y) =
      fun θ ↦ elmBase h γ x θ + (elmLin h x y θ + ∑ j : Fin 2, y j ^ 2) := by
    ext θ; rw [elmSampleLoss_glm]; ring
  rw [hEq]
  exact (elmBase_strictConvexOn h hγ x).add_convexOn
    (((elmLin h x y).convexOn convex_univ).add_const _)

/-- Convexity of `ermLoss` for ridge-regularized ELM regression when `0 ≤ γ`. -/
theorem ermLoss_elmSampleLoss_convexOn {m p n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ)
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (ermLoss (elmSampleLoss h γ) X Y) :=
  ermLoss_convexOn (elmSampleLoss_convexOn h hγ) X Y

/-- Strict convexity of `ermLoss` for ridge-regularized ELM regression when `0 < n` and
`0 < γ`. -/
theorem ermLoss_elmSampleLoss_strictConvexOn {m p n : ℕ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    StrictConvexOn ℝ Set.univ (ermLoss (elmSampleLoss h γ) X Y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [ermLoss_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, elmSampleLoss h γ (a • θ₁ + b • θ₂) (X i) (Y i) <
      ∑ i : Fin n,
        (a * elmSampleLoss h γ θ₁ (X i) (Y i) + b * elmSampleLoss h γ θ₂ (X i) (Y i)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
    · exact (elmSampleLoss_convexOn h hγ.le (X i) (Y i)).2
        (mem_univ θ₁) (mem_univ θ₂) ha.le hb.le hab
    · exact (elmSampleLoss_strictConvexOn h hγ (X ⟨0, hn⟩) (Y ⟨0, hn⟩)).2
        (mem_univ θ₁) (mem_univ θ₂) hne ha hb hab
  have hmul := mul_lt_mul_of_pos_left hsum hn_pos
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hmul
  linarith

/-- Convexity of `tunedCppiLoss` for ridge-regularized ELM regression when `0 ≤ γ` and
`lam ∈ [0, 1]`. -/
theorem tunedCppiLoss_elmSampleLoss_convexOn {m p n N K : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ)
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (Xtilde : Fin N → EuclideanSpace ℝ (Fin m)) (fold : Fin n → Fin K)
    (f : Fin K → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 2)) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (tunedCppiLoss (elmSampleLoss h γ) X Y Xtilde fold f lam) :=
  tunedCppiLoss_convexOn_of_glm (elmBase_convexOn h hγ) (elmLin h)
    (fun _ y ↦ ∑ j : Fin 2, y j ^ 2) (elmSampleLoss_glm h γ) X Y Xtilde fold f hlam

/-- Strict convexity of `tunedCppiLoss` for ridge-regularized ELM regression when `0 < n`,
`0 < N`, `0 < K`, `0 < γ`, and `lam ∈ (0, 1)`. -/
theorem tunedCppiLoss_elmSampleLoss_strictConvexOn {m p n N K : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hK : 0 < K) (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (Xtilde : Fin N → EuclideanSpace ℝ (Fin m)) (fold : Fin n → Fin K)
    (f : Fin K → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 2)) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ Set.univ (tunedCppiLoss (elmSampleLoss h γ) X Y Xtilde fold f lam) :=
  tunedCppiLoss_strictConvexOn_of_glm hn hN hK (elmBase_strictConvexOn h hγ) (elmLin h)
    (fun _ y ↦ ∑ j : Fin 2, y j ^ 2) (elmSampleLoss_glm h γ) X Y Xtilde fold f hlam

/-- Uniqueness of global tuned CPPI minimizers for ridge-regularized ELM regression when `0 < n`,
`0 < N`, `0 < K`, `0 < γ`, and `lam ∈ (0, 1)`. -/
theorem IsTunedCppiMinimizer.eq_of_elmSampleLoss {m p n N K : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hK : 0 < K) {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hγ : 0 < γ)
    {X : Fin n → EuclideanSpace ℝ (Fin m)} {Y : Fin n → EuclideanSpace ℝ (Fin 2)}
    {Xtilde : Fin N → EuclideanSpace ℝ (Fin m)} {fold : Fin n → Fin K}
    {f : Fin K → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {θ₁ θ₂ : Fin 2 → EuclideanSpace ℝ (Fin p)}
    (h₁ : IsTunedCppiMinimizer (elmSampleLoss h γ) X Y Xtilde fold f lam θ₁)
    (h₂ : IsTunedCppiMinimizer (elmSampleLoss h γ) X Y Xtilde fold f lam θ₂) :
    θ₁ = θ₂ := by
  by_contra hne
  have hsc := tunedCppiLoss_elmSampleLoss_strictConvexOn hn hN hK h hγ X Y Xtilde fold f hlam
  have hlt := @hsc.2 θ₁ (mem_univ θ₁) θ₂ (mem_univ θ₂) hne (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hle1 := (isTunedCppiMinimizer_iff _ _ _ _ _ _ _ _).mp h₁
    ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂)
  have hle2 := (isTunedCppiMinimizer_iff _ _ _ _ _ _ _ _).mp h₂ θ₁
  simp only [smul_eq_mul] at hlt
  linarith

end ELMModel

/-! ### Ridge Normal Equations and Closed-Form ERM Solution -/

section RidgeNormalEquations

/-- Regularized ELM Gram matrix $n^{-1} \sum_{i=1}^n h(X_i) h(X_i)^T + \gamma I_p$. -/
noncomputable def elmRidgeMatrix {m p n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (γ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • (∑ i : Fin n, Matrix.vecMulVec (h (X i)).ofLp (h (X i)).ofLp) +
    γ • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional expansion of `elmRidgeMatrix`. -/
lemma elmRidgeMatrix_def {m p n : ℕ} (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (γ : ℝ) : elmRidgeMatrix h X γ =
      (n : ℝ)⁻¹ • (∑ i : Fin n, Matrix.vecMulVec (h (X i)).ofLp (h (X i)).ofLp) +
        γ • (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

/-- Right-hand side vector $n^{-1} \sum_{i=1}^n Y_i[j] h(X_i) \in \mathbb{R}^p$ in the ELM
ridge normal equations. -/
noncomputable def elmRidgeRhs {m p n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) : Fin p → ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Y i j • (h (X i)).ofLp

/-- Definitional expansion of `elmRidgeRhs`. -/
lemma elmRidgeRhs_def {m p n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) : elmRidgeRhs h X Y j =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Y i j • (h (X i)).ofLp := by rfl

/-- Closed-form ELM ridge solution $\hat{\theta}_j = (n^{-1} \sum h(X_i) h(X_i)^T + \gamma I)^{-1}
(n^{-1} \sum Y_i[j] h(X_i))$. -/
noncomputable def elmRidgeSolution {m p n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ) (j : Fin 2) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((elmRidgeMatrix h X γ)⁻¹ *ᵥ elmRidgeRhs h X Y j)

/-- Definitional expansion of `elmRidgeSolution`. -/
lemma elmRidgeSolution_def {m p n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ) (j : Fin 2) : elmRidgeSolution h X Y γ j =
      WithLp.toLp 2 ((elmRidgeMatrix h X γ)⁻¹ *ᵥ elmRidgeRhs h X Y j) := by rfl

/-- `elmRidgeMatrix` is positive semidefinite whenever `0 ≤ γ`. -/
theorem elmRidgeMatrix_posSemidef {m p n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ) :
    (elmRidgeMatrix h X γ).PosSemidef := by
  rw [elmRidgeMatrix_def]
  have hSum : (∑ i : Fin n, Matrix.vecMulVec (h (X i)).ofLp (h (X i)).ofLp).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun i _ ↦ by
      simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (h (X i)).ofLp
  exact (hSum.smul (inv_nonneg.mpr (Nat.cast_nonneg n))).add (Matrix.PosSemidef.one.smul hγ)

/-- `elmRidgeMatrix` is positive definite whenever `0 < γ`. -/
theorem elmRidgeMatrix_posDef {m p n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ) :
    (elmRidgeMatrix h X γ).PosDef := by
  have h1 : ((n : ℝ)⁻¹ •
      ∑ i : Fin n, Matrix.vecMulVec (h (X i)).ofLp (h (X i)).ofLp).PosSemidef :=
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦ by
      simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (h (X i)).ofLp).smul
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have h2 : (γ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := Matrix.PosDef.one.smul hγ
  rw [elmRidgeMatrix_def, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨h1.isHermitian.add h2.isHermitian, fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (h1.dotProduct_mulVec_nonneg x)
    ((Matrix.posDef_iff_dotProduct_mulVec.mp h2).2 hx)

private lemma elmRidgeMatrix_mulVec {m p n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (γ : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    WithLp.toLp 2 (elmRidgeMatrix h X γ *ᵥ w.ofLp) =
      (n : ℝ)⁻¹ • (∑ i : Fin n, ⟪h (X i), w⟫_ℝ • h (X i)) + γ • w := by
  ext a
  rw [elmRidgeMatrix_def, WithLp.ofLp_toLp]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.one_mulVec,
    PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma elm_quad_diff {m p n : ℕ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (θ v : Fin 2 → EuclideanSpace ℝ (Fin p)) :
    ermLoss (elmSampleLoss h γ) X Y (θ + v) - ermLoss (elmSampleLoss h γ) X Y θ =
      2 * ∑ j : Fin 2, ⟪WithLp.toLp 2 (elmRidgeMatrix h X γ *ᵥ (θ j).ofLp -
          elmRidgeRhs h X Y j), v j⟫_ℝ +
        ∑ j : Fin 2, ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪h (X i), v j⟫_ℝ ^ 2 + γ * ‖v j‖ ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hHerm (w : Fin 2 → EuclideanSpace ℝ (Fin p)) :
      ermLoss (elmSampleLoss h γ) X Y w = ∑ j : Fin 2,
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (Y i j - ⟪h (X i), w j⟫_ℝ) ^ 2 + γ * ‖w j‖ ^ 2) := by
    rw [ermLoss_apply]
    simp_rw [elmSampleLoss_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hn0, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hHerm (θ + v), hHerm θ]
  have hTerm : ∀ j : Fin 2,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (Y i j - ⟪h (X i), θ j + v j⟫_ℝ) ^ 2 + γ * ‖θ j + v j‖ ^ 2) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (Y i j - ⟪h (X i), θ j⟫_ℝ) ^ 2 + γ * ‖θ j‖ ^ 2) =
      2 * ⟪WithLp.toLp 2 (elmRidgeMatrix h X γ *ᵥ (θ j).ofLp - elmRidgeRhs h X Y j), v j⟫_ℝ +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪h (X i), v j⟫_ℝ ^ 2 + γ * ‖v j‖ ^ 2) := fun j ↦ by
    have hToLp : WithLp.toLp 2 (elmRidgeMatrix h X γ *ᵥ (θ j).ofLp - elmRidgeRhs h X Y j) =
        WithLp.toLp 2 (elmRidgeMatrix h X γ *ᵥ (θ j).ofLp) -
          WithLp.toLp 2 (elmRidgeRhs h X Y j) := rfl
    have hRhs : WithLp.toLp 2 (elmRidgeRhs h X Y j) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, Y i j • h (X i) := by
      ext a; rw [elmRidgeRhs_def, WithLp.ofLp_toLp]
      simp [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rw [hToLp, elmRidgeMatrix_mulVec, hRhs, inner_sub_left, inner_add_left,
      real_inner_smul_left, sum_inner, real_inner_smul_left, real_inner_smul_left, sum_inner]
    have hSum1 : (∑ i : Fin n, ⟪⟪h (X i), θ j⟫_ℝ • h (X i), v j⟫_ℝ) =
        ∑ i : Fin n, ⟪h (X i), θ j⟫_ℝ * ⟪h (X i), v j⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
    have hSum2 : (∑ i : Fin n, ⟪Y i j • h (X i), v j⟫_ℝ) =
        ∑ i : Fin n, Y i j * ⟪h (X i), v j⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
    rw [hSum1, hSum2, norm_add_sq_real]
    simp only [inner_add_right]
    have hSq : ∑ i : Fin n, (Y i j - (⟪h (X i), θ j⟫_ℝ + ⟪h (X i), v j⟫_ℝ)) ^ 2 -
        ∑ i : Fin n, (Y i j - ⟪h (X i), θ j⟫_ℝ) ^ 2 =
        2 * ∑ i : Fin n, ⟪h (X i), θ j⟫_ℝ * ⟪h (X i), v j⟫_ℝ -
          2 * ∑ i : Fin n, Y i j * ⟪h (X i), v j⟫_ℝ +
          ∑ i : Fin n, ⟪h (X i), v j⟫_ℝ ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc ((n : ℝ)⁻¹ * ∑ i : Fin n, (Y i j - (⟪h (X i), θ j⟫_ℝ + ⟪h (X i), v j⟫_ℝ)) ^ 2 +
          γ * (‖θ j‖ ^ 2 + 2 * ⟪θ j, v j⟫_ℝ + ‖v j‖ ^ 2)) -
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (Y i j - ⟪h (X i), θ j⟫_ℝ) ^ 2 + γ * ‖θ j‖ ^ 2)
        = (n : ℝ)⁻¹ * (∑ i : Fin n, (Y i j - (⟪h (X i), θ j⟫_ℝ + ⟪h (X i), v j⟫_ℝ)) ^ 2 -
            ∑ i : Fin n, (Y i j - ⟪h (X i), θ j⟫_ℝ) ^ 2) +
            2 * γ * ⟪θ j, v j⟫_ℝ + γ * ‖v j‖ ^ 2 := by ring
      _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪h (X i), θ j⟫_ℝ * ⟪h (X i), v j⟫_ℝ +
            γ * ⟪θ j, v j⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, Y i j * ⟪h (X i), v j⟫_ℝ) +
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪h (X i), v j⟫_ℝ ^ 2 + γ * ‖v j‖ ^ 2) := by
          rw [hSq]; ring
  rw [← Finset.sum_sub_distrib]
  simp only [Pi.add_apply, hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Normal-equation characterization of global `IsMinOn` ERM minimizers for ridge-regularized ELM
regression when `0 < n` and `0 ≤ γ`. -/
theorem isMinOn_ermLoss_elmSampleLoss_iff {m p n : ℕ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    {γ : ℝ} (hγ : 0 ≤ γ) (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) :
    IsMinOn (ermLoss (elmSampleLoss h γ) X Y) Set.univ θ ↔
      ∀ j : Fin 2, elmRidgeMatrix h X γ *ᵥ (θ j).ofLp = elmRidgeRhs h X Y j := by
  let r : Fin 2 → EuclideanSpace ℝ (Fin p) :=
    fun j ↦ WithLp.toLp 2 (elmRidgeMatrix h X γ *ᵥ (θ j).ofLp - elmRidgeRhs h X Y j)
  constructor
  · intro hmin
    have hr0 : ∀ j : Fin 2, r j = 0 := by
      let q : ℝ := ∑ j : Fin 2, ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪h (X i), r j⟫_ℝ ^ 2 + γ * ‖r j‖ ^ 2)
      have hq_nonneg : 0 ≤ q := Finset.sum_nonneg fun j _ ↦
        add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) (mul_nonneg hγ (sq_nonneg _))
      have hR_sum_zero : ∑ j : Fin 2, ‖r j‖ ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < ∑ j : Fin 2, ‖r j‖ ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hne)
        let t : ℝ := (∑ j : Fin 2, ‖r j‖ ^ 2) / (q + 1)
        have ht_pos : 0 < t := div_pos hpos (by linarith)
        have hle := hmin (mem_univ (θ + (-t) • r))
        simp only [mem_ofPred_eq] at hle
        have hDiff := elm_quad_diff hn h X Y γ θ ((-t) • r)
        have hA : ∑ j : Fin 2, ⟪r j, ((-t) • r) j⟫_ℝ = -t * ∑ j : Fin 2, ‖r j‖ ^ 2 := by
          simp only [Pi.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
            ← Finset.mul_sum]
        have hB : ∑ j : Fin 2, ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪h (X i), ((-t) • r) j⟫_ℝ ^ 2 +
            γ * ‖((-t) • r) j‖ ^ 2) = t ^ 2 * q := by
          simp only [q, Pi.smul_apply, real_inner_smul_right, norm_smul, norm_neg,
            Real.norm_eq_abs, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_of_nonneg ht_pos.le]; simp only [mul_pow, ← Finset.mul_sum]; ring
        have hGe : 0 ≤ t * (-2 * ∑ j : Fin 2, ‖r j‖ ^ 2 + t * q) := by linarith
        have hBound : 2 * (∑ j : Fin 2, ‖r j‖ ^ 2) ≤ t * q := by
          rcases mul_nonneg_iff.mp hGe with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
        have htq : t * q < ∑ j : Fin 2, ‖r j‖ ^ 2 := by
          dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < q + 1)]; nlinarith
        linarith
      intro j
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
          hR_sum_zero j (Finset.mem_univ j)))
    intro j; ext a; exact sub_eq_zero.mp (congrFun (congrArg WithLp.ofLp (hr0 j)) a)
  · intro hNorm θ' _
    have hDiff := elm_quad_diff hn h X Y γ θ (θ' - θ)
    have hr0 : ∀ j : Fin 2,
        WithLp.toLp 2 (elmRidgeMatrix h X γ *ᵥ (θ j).ofLp - elmRidgeRhs h X Y j) = 0 :=
      fun j ↦ by ext a; simp [hNorm j]
    have hQuad : 0 ≤ ∑ j : Fin 2, ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪h (X i), (θ' - θ) j⟫_ℝ ^ 2 +
        γ * ‖(θ' - θ) j‖ ^ 2) :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) (mul_nonneg hγ (sq_nonneg _))
    simp only [hr0, inner_zero_left, Finset.sum_const_zero, mul_zero, zero_add,
      add_sub_cancel] at hDiff
    exact sub_nonneg.mp (hDiff ▸ hQuad)

/-- Normal-equation characterization of `IsErmMinimizer` for ridge-regularized ELM regression
when `0 < n` and `0 ≤ γ`. -/
theorem isErmMinimizer_elmSampleLoss_iff {m p n : ℕ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    {γ : ℝ} (hγ : 0 ≤ γ) (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) :
    IsErmMinimizer (elmSampleLoss h γ) X Y θ ↔
      ∀ j : Fin 2, elmRidgeMatrix h X γ *ᵥ (θ j).ofLp = elmRidgeRhs h X Y j := by
  rw [isErmMinimizer_def, isMinOn_ermLoss_elmSampleLoss_iff hn h X Y hγ]

/-- Unique closed-form `IsMinOn` minimizer characterization for ridge-regularized ELM regression
when `0 < n` and `0 < γ`. -/
theorem isMinOn_ermLoss_elmSampleLoss_iff_eq_elmRidgeSolution {m p n : ℕ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    {γ : ℝ} (hγ : 0 < γ) (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) :
    IsMinOn (ermLoss (elmSampleLoss h γ) X Y) Set.univ θ ↔
      θ = elmRidgeSolution h X Y γ := by
  have hDet : IsUnit (elmRidgeMatrix h X γ).det :=
    isUnit_iff_ne_zero.mpr (elmRidgeMatrix_posDef h X hγ).det_pos.ne'
  rw [isMinOn_ermLoss_elmSampleLoss_iff hn h X Y hγ.le]
  constructor
  · intro hNorm
    ext j a
    have hSol : (θ j).ofLp = (elmRidgeMatrix h X γ)⁻¹ *ᵥ elmRidgeRhs h X Y j := by
      have hMul := congrArg ((elmRidgeMatrix h X γ)⁻¹ *ᵥ ·) (hNorm j)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet] using hMul
    rw [elmRidgeSolution_def]
    exact congrFun hSol a
  · rintro rfl j
    rw [elmRidgeSolution_def]
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet]

/-- Unique closed-form `IsErmMinimizer` characterization for ridge-regularized ELM regression
when `0 < n` and `0 < γ`. -/
theorem isErmMinimizer_elmSampleLoss_iff_eq_elmRidgeSolution {m p n : ℕ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    {γ : ℝ} (hγ : 0 < γ) (θ : Fin 2 → EuclideanSpace ℝ (Fin p)) :
    IsErmMinimizer (elmSampleLoss h γ) X Y θ ↔ θ = elmRidgeSolution h X Y γ := by
  rw [isErmMinimizer_def, isMinOn_ermLoss_elmSampleLoss_iff_eq_elmRidgeSolution hn h X Y hγ]

/-- Concrete intended-domain witness (`m = 2, p = 2, n = 2, N = 1, K = 2, γ = 1`) with ReLU
activation, verifying exact closed-form ridge optimality and strict convexity of `tunedCppiLoss`. -/
theorem elm_localization_witness :
    let h := elmHidden (fun t : ℝ ↦ max t 0) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1]]
    let Y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[6, 0], !₂[0, 6]]
    let Xtilde : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1]]
    let fold : Fin 2 → Fin 2 := finProdFold 2 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
    IsErmMinimizer (elmSampleLoss h 1) X Y
      (fun j ↦ if j = 0 then !₂[2, 0] else !₂[0, 2]) ∧
      elmRidgeSolution h X Y 1 = (fun j ↦ if j = 0 then !₂[2, 0] else !₂[0, 2]) ∧
      StrictConvexOn ℝ Set.univ (tunedCppiLoss (elmSampleLoss h 1) X Y Xtilde fold f (1 / 2)) := by
  intro h X Y Xtilde fold f
  have hX0 : h (X 0) = !₂[1, 0] := by ext i; fin_cases i <;> simp [h, X, elmHidden_apply]
  have hX1 : h (X 1) = !₂[0, 1] := by ext i; fin_cases i <;> simp [h, X, elmHidden_apply]
  have hMat : elmRidgeMatrix h X 1 = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [elmRidgeMatrix_def, Fin.sum_univ_two, hX0, hX1] <;> norm_num
  have hMin : IsErmMinimizer (elmSampleLoss h 1) X Y
      (fun j ↦ if j = 0 then !₂[2, 0] else !₂[0, 2]) := by
    rw [isErmMinimizer_elmSampleLoss_iff (by decide) h X Y zero_le_one]
    intro j; rw [hMat]
    fin_cases j <;> ext i <;> fin_cases i <;>
      simp [elmRidgeRhs_def, Fin.sum_univ_two, hX0, hX1, Y, Matrix.smul_mulVec] <;> norm_num
  have hSol : elmRidgeSolution h X Y 1 = fun j ↦ if j = 0 then !₂[2, 0] else !₂[0, 2] :=
    ((isErmMinimizer_elmSampleLoss_iff_eq_elmRidgeSolution (by decide) h X Y zero_lt_one _).mp
      hMin).symm
  exact ⟨hMin, hSol, tunedCppiLoss_elmSampleLoss_strictConvexOn (by decide) (by decide) (by decide)
    h zero_lt_one X Y Xtilde fold f ⟨by norm_num, by norm_num⟩⟩

end RidgeNormalEquations

end Papers.arxiv_2405_15415
