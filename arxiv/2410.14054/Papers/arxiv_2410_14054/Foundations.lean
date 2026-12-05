module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yufeng Yang, Erin E. Tripp, Yifan Sun, Shaofeng Zou, and Yi Zhou, "Adaptive Gradient Normalization
and Independent Sampling for (Stochastic) Generalized-Smooth Optimization", arXiv:2410.14054 (TMLR
07/2025 camera-ready source), https://arxiv.org/abs/2410.14054. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Generalized Smoothness, Generalized PŁ Geometry, and Descent Foundations

Formalization of the foundational definitions, descent lemma, symmetric smoothness implication,
and Chen et al. (2023) Lemma 5 algebraic inequality from Yang, Tripp, Sun, Zou, and Zhou,
*Adaptive Gradient Normalization and Independent Sampling for (Stochastic) Generalized-Smooth
Optimization* (`arXiv:2410.14054`, TMLR 07/2025 camera-ready source).

## Main declarations

- `Optimization.IsAsymGenSmooth`: asymmetric `(L₀, L₁, α)`-generalized smoothness,
  with `_def`, `_iff`, gradient continuity, and global linear gradient growth.
- `Optimization.IsSymGenSmooth`: averaged symmetric `(L₀, L₁, α)`-generalized smoothness,
  with `Optimization.IsAsymGenSmooth.isSymGenSmooth`.
- `Optimization.IsAsymGenSmooth.descent`: quadratic descent inequality.
- `Optimization.IsAsymGenSmooth.abs_sub_sub_inner_le`,
  `Optimization.IsAsymGenSmooth.le_of_descent`: symmetric two-sided and reverse Taylor bounds.
- `Optimization.IsGenPL`: generalized Polyak–Łojasiewicz geometry, with `_def`,
  `_iff`, `Optimization.IsGenPL.mul_sub_iInf_le`, and
  `Optimization.IsGenPL.mul_rpow_le_norm_gradient_rpow`.
- `Optimization.mul_rpow_le_rpow_add_rpow`: technical power inequality (Chen et al. 2023).
- `Optimization.anGdStep`, `Optimization.anGdIterate`, `Optimization.gdStep`,
  `Optimization.gdIterate`: deterministic AN-GD and GD updates and iterates.

## Source correspondence

Read against `main.tex` (compiled section numbering):
- Section 4, Assumption 1 (, lines 199–212): `Optimization.IsAsymGenSmooth`.
- Section 4, Lemma 1 (, lines 215–223; Appendix B lines 869–887):
  `Optimization.IsAsymGenSmooth.descent`.
- Section 4, Remark 2 (, lines 234–242): `Optimization.IsSymGenSmooth`,
  `Optimization.IsAsymGenSmooth.isSymGenSmooth`.
- Section 5, Assumption 2 (, lines 267–273): `Optimization.IsGenPL`.
- Section 5, eq.  (lines 277–279): `Optimization.anGdStep`,
  `Optimization.anGdIterate`.
- Appendix D, Lemma 5 of Chen et al. (2023) (, lines 960–967):
  `Optimization.mul_rpow_le_rpow_add_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Gradient RealInnerProductSpace

namespace Optimization

/-! ### Asymmetric and symmetric generalized smoothness -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Asymmetric `(L₀, L₁, α)`-generalized smoothness: `f : E → ℝ` is differentiable,
bounded below, with `L₀ > 0`, `L₁ > 0`, `α ∈ [0, 1]`, and
`‖∇ f w - ∇ f w'‖ ≤ (L₀ + L₁ ‖∇ f w'‖ ^ α) ‖w - w'‖` for all `w, w' : E`. -/
def IsAsymGenSmooth (L₀ L₁ α : ℝ) (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ BddBelow (range f) ∧ 0 < L₀ ∧ 0 < L₁ ∧ 0 ≤ α ∧ α ≤ 1 ∧
    ∀ w w' : E, ‖∇ f w - ∇ f w'‖ ≤ (L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖

/-- Definitional unfolding of `Optimization.IsAsymGenSmooth`. -/
theorem isAsymGenSmooth_def (L₀ L₁ α : ℝ) (f : E → ℝ) :
    IsAsymGenSmooth L₀ L₁ α f =
      (Differentiable ℝ f ∧ BddBelow (range f) ∧ 0 < L₀ ∧ 0 < L₁ ∧ 0 ≤ α ∧ α ≤ 1 ∧
        ∀ w w' : E, ‖∇ f w - ∇ f w'‖ ≤ (L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖) := rfl

@[simp, grind =]
theorem isAsymGenSmooth_iff (L₀ L₁ α : ℝ) (f : E → ℝ) :
    IsAsymGenSmooth L₀ L₁ α f ↔
      Differentiable ℝ f ∧ BddBelow (range f) ∧ 0 < L₀ ∧ 0 < L₁ ∧ 0 ≤ α ∧ α ≤ 1 ∧
        ∀ w w' : E, ‖∇ f w - ∇ f w'‖ ≤ (L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ := Iff.rfl

/-- Averaged symmetric `(L₀, L₁, α)`-generalized smoothness: `f : E → ℝ` is differentiable,
with `0 ≤ L₀`, `0 ≤ L₁`, `α ∈ [0, 1]`, and
`‖∇ f w - ∇ f w'‖ ≤ (L₀ + L₁ * ((‖∇ f w‖ ^ α + ‖∇ f w'‖ ^ α) / 2)) * ‖w - w'‖`. -/
def IsSymGenSmooth (L₀ L₁ α : ℝ) (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ α ∧ α ≤ 1 ∧
    ∀ w w' : E,
      ‖∇ f w - ∇ f w'‖ ≤ (L₀ + L₁ * ((‖∇ f w‖ ^ α + ‖∇ f w'‖ ^ α) / 2)) * ‖w - w'‖

/-- Definitional unfolding of `Optimization.IsSymGenSmooth`. -/
theorem isSymGenSmooth_def (L₀ L₁ α : ℝ) (f : E → ℝ) :
    IsSymGenSmooth L₀ L₁ α f =
      (Differentiable ℝ f ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ α ∧ α ≤ 1 ∧
        ∀ w w' : E,
          ‖∇ f w - ∇ f w'‖ ≤ (L₀ + L₁ * ((‖∇ f w‖ ^ α + ‖∇ f w'‖ ^ α) / 2)) * ‖w - w'‖) := rfl

@[simp, grind =]
theorem isSymGenSmooth_iff (L₀ L₁ α : ℝ) (f : E → ℝ) :
    IsSymGenSmooth L₀ L₁ α f ↔
      Differentiable ℝ f ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ α ∧ α ≤ 1 ∧
        ∀ w w' : E,
          ‖∇ f w - ∇ f w'‖ ≤ (L₀ + L₁ * ((‖∇ f w‖ ^ α + ‖∇ f w'‖ ^ α) / 2)) * ‖w - w'‖ := Iff.rfl

namespace IsAsymGenSmooth

variable {L₀ L₁ α : ℝ} {f : E → ℝ}

/-- An asymmetric generalized-smooth function is everywhere Fréchet differentiable. -/
theorem differentiable (h : IsAsymGenSmooth L₀ L₁ α f) : Differentiable ℝ f := h.1

/-- An asymmetric generalized-smooth function is bounded below. -/
theorem bddBelow (h : IsAsymGenSmooth L₀ L₁ α f) : BddBelow (range f) := h.2.1

/-- Positivity of `L₀`. -/
theorem L₀_pos (h : IsAsymGenSmooth L₀ L₁ α f) : 0 < L₀ := h.2.2.1

/-- Positivity of `L₁`. -/
theorem L₁_pos (h : IsAsymGenSmooth L₀ L₁ α f) : 0 < L₁ := h.2.2.2.1

/-- Nonnegativity of `α`. -/
theorem alpha_nonneg (h : IsAsymGenSmooth L₀ L₁ α f) : 0 ≤ α := h.2.2.2.2.1

/-- Upper bound `α ≤ 1`. -/
theorem alpha_le_one (h : IsAsymGenSmooth L₀ L₁ α f) : α ≤ 1 := h.2.2.2.2.2.1

/-- Pointwise gradient-difference inequality of `IsAsymGenSmooth`. -/
theorem norm_gradient_sub_le (h : IsAsymGenSmooth L₀ L₁ α f) (w w' : E) :
    ‖∇ f w - ∇ f w'‖ ≤ (L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ := h.2.2.2.2.2.2 w w'

/-- Asymmetric `(L₀, L₁, α)`-generalized smoothness implies averaged symmetric
`(L₀, L₁, α)`-generalized smoothness. -/
theorem isSymGenSmooth (h : IsAsymGenSmooth L₀ L₁ α f) : IsSymGenSmooth L₀ L₁ α f := by
  refine ⟨h.differentiable, h.L₀_pos.le, h.L₁_pos.le, h.alpha_nonneg, h.alpha_le_one,
    fun w w' ↦ ?_⟩
  have h1 := h.norm_gradient_sub_le w w'
  have h2 := h.norm_gradient_sub_le w' w
  rw [norm_sub_rev (∇ f w') (∇ f w), norm_sub_rev w' w] at h2
  linarith

/-- Continuity of `∇ f` for any asymmetric generalized-smooth function. -/
theorem continuous_gradient (h : IsAsymGenSmooth L₀ L₁ α f) : Continuous (∇ f) := by
  rw [continuous_iff_continuousAt]
  intro w'
  rw [Metric.continuousAt_iff]
  intro ε hε
  set K : ℝ := L₀ + L₁ * ‖∇ f w'‖ ^ α
  have hK : 0 < K := by
    have : 0 ≤ L₁ * ‖∇ f w'‖ ^ α := mul_nonneg h.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
    linarith [h.L₀_pos]
  refine ⟨ε / K, div_pos hε hK, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  calc ‖∇ f w - ∇ f w'‖ ≤ K * ‖w - w'‖ := h.norm_gradient_sub_le w w'
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hw hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Global linear growth of `‖∇ f w‖` anchored at any point `w₀`. -/
theorem norm_gradient_le_add_mul (h : IsAsymGenSmooth L₀ L₁ α f) (w₀ w : E) :
    ‖∇ f w‖ ≤ ‖∇ f w₀‖ + (L₀ + L₁ * ‖∇ f w₀‖ ^ α) * ‖w - w₀‖ := by
  have htri : ‖∇ f w‖ ≤ ‖∇ f w - ∇ f w₀‖ + ‖∇ f w₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (∇ f w - ∇ f w₀) (∇ f w₀)
  linarith [h.norm_gradient_sub_le w w₀]

/-- Function-value gap `f w - ⨅ x, f x` is nonnegative. -/
theorem sub_iInf_nonneg (h : IsAsymGenSmooth L₀ L₁ α f) (w : E) :
    0 ≤ f w - ⨅ x, f x :=
  sub_nonneg.2 (ciInf_le h.bddBelow w)

/-- Two-sided quadratic Taylor error bound along a line segment:
`|f w - f w' - ⟪∇ f w', w - w'⟫| ≤ (1 / 2) * (L₀ + L₁ ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2`. -/
theorem abs_sub_sub_inner_le (h : IsAsymGenSmooth L₀ L₁ α f) (w w' : E) :
    |f w - f w' - ⟪∇ f w', w - w'⟫| ≤
      (1 / 2 : ℝ) * (L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2 := by
  let γ : ℝ → E := fun θ ↦ w' + θ • (w - w')
  let g : ℝ → ℝ := fun θ ↦ f (γ θ)
  let g' : ℝ → ℝ := fun θ ↦ ⟪∇ f (γ θ), w - w'⟫
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (w - w') θ := fun θ ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id θ).smul_const (w - w')).const_add w'
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := fun θ ↦ by
    have hf' : HasFDerivAt f (innerSL ℝ (∇ f (γ θ))) (γ θ) :=
      hasGradientAt_iff_hasFDerivAt.1 (h.differentiable (γ θ)).hasGradientAt
    exact hf'.comp_hasDerivAt θ (hγ_deriv θ)
  have hg'_cont : Continuous g' :=
    (h.continuous_gradient.comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hftc : ∫ θ in (0 : ℝ)..1, g' θ = f w - f w' := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hg_deriv θ)
      (hg'_cont.intervalIntegrable 0 1)
    simpa [g, γ] using this
  have hdiff_eq : f w - f w' - ⟪∇ f w', w - w'⟫ =
      ∫ θ in (0 : ℝ)..1, ⟪∇ f (γ θ) - ∇ f w', w - w'⟫ := by
    rw [← hftc, show ⟪∇ f w', w - w'⟫ = ∫ _ in (0 : ℝ)..1, ⟪∇ f w', w - w'⟫ by simp]
    rw [← intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 1) intervalIntegrable_const]
    congr 1; ext θ; exact (inner_sub_left _ _ _).symm
  have hcont_sub : Continuous (fun θ : ℝ ↦ ⟪∇ f (γ θ) - ∇ f w', w - w'⟫) :=
    ((h.continuous_gradient.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).inner
      continuous_const
  rw [hdiff_eq]
  have hnorm_int : ‖∫ θ in (0 : ℝ)..1, ⟪∇ f (γ θ) - ∇ f w', w - w'⟫‖ ≤
      ∫ θ in (0 : ℝ)..1, ‖⟪∇ f (γ θ) - ∇ f w', w - w'⟫‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  rw [Real.norm_eq_abs] at hnorm_int
  have hpt : ∀ θ ∈ uIoc (0 : ℝ) 1,
      ‖⟪∇ f (γ θ) - ∇ f w', w - w'⟫‖ ≤
        θ * ((L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2) := by
    intro θ hθ
    rw [uIoc_of_le zero_le_one] at hθ
    have hθ0 : 0 ≤ θ := hθ.1.le
    calc ‖⟪∇ f (γ θ) - ∇ f w', w - w'⟫‖
        ≤ ‖∇ f (γ θ) - ∇ f w'‖ * ‖w - w'‖ := norm_inner_le_norm _ _
      _ ≤ ((L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖γ θ - w'‖) * ‖w - w'‖ :=
          mul_le_mul_of_nonneg_right (h.norm_gradient_sub_le (γ θ) w') (norm_nonneg _)
      _ = θ * ((L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2) := by
          have hsub : γ θ - w' = θ • (w - w') := by simp [γ]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
          ring
  have hmono : ∫ θ in (0 : ℝ)..1, ‖⟪∇ f (γ θ) - ∇ f w', w - w'⟫‖ ≤
      ∫ θ in (0 : ℝ)..1, θ * ((L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_sub.norm.intervalIntegrable 0 1)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1) fun θ hθ ↦ by
        rcases eq_or_lt_of_le hθ.1 with rfl | hpos
        · simp [γ]
        · exact hpt θ (by rw [uIoc_of_le zero_le_one]; exact ⟨hpos, hθ.2⟩)
  have heval : ∫ θ in (0 : ℝ)..1, θ * ((L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2) =
      (1 / 2 : ℝ) * (L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    have hid : ∫ θ in (0 : ℝ)..1, θ = (1 / 2 : ℝ) := by
      rw [integral_id]; norm_num
    rw [hid]; ring
  linarith

/-- Quadratic descent inequality for asymmetric `(L₀, L₁, α)`-generalized-smooth functions:
for all `w, w' : E`,
`f w ≤ f w' + ⟪∇ f w', w - w'⟫ + (1 / 2) * (L₀ + L₁ ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2`. -/
theorem descent (h : IsAsymGenSmooth L₀ L₁ α f) (w w' : E) :
    f w ≤ f w' + ⟪∇ f w', w - w'⟫ +
      (1 / 2 : ℝ) * (L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2 := by
  have habs := (abs_le.1 (h.abs_sub_sub_inner_le w w')).2
  linarith

/-- Reverse descent bound (for lower-bounding `f w - f w'`):
`f w' + ⟪∇ f w', w - w'⟫ - (1 / 2) * (L₀ + L₁ ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2 ≤ f w`. -/
theorem le_of_descent (h : IsAsymGenSmooth L₀ L₁ α f) (w w' : E) :
    f w' + ⟪∇ f w', w - w'⟫ -
      (1 / 2 : ℝ) * (L₀ + L₁ * ‖∇ f w'‖ ^ α) * ‖w - w'‖ ^ 2 ≤ f w := by
  have habs := (abs_le.1 (h.abs_sub_sub_inner_le w w')).1
  linarith

/-- At a global minimum (`f w = ⨅ x, f x`), the gradient vanishes. -/
theorem gradient_eq_zero_of_eq_iInf (h : IsAsymGenSmooth L₀ L₁ α f) {w : E}
    (hw : f w = ⨅ x, f x) : ∇ f w = 0 := by
  by_contra hne
  have hgpos : 0 < ‖∇ f w‖ := norm_pos_iff.2 hne
  set M : ℝ := L₀ + L₁ * ‖∇ f w‖ ^ α
  have hM : 0 < M := by
    have : 0 ≤ L₁ * ‖∇ f w‖ ^ α := mul_nonneg h.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
    linarith [h.L₀_pos]
  have hstep := h.descent (w - M⁻¹ • ∇ f w) w
  have hsub : (w - M⁻¹ • ∇ f w) - w = -(M⁻¹ • ∇ f w) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hM)] at hstep
  have hlt : f (w - M⁻¹ • ∇ f w) < f w := by
    have hsq : 0 < M⁻¹ * ‖∇ f w‖ ^ 2 := by positivity
    have hcalc : -(M⁻¹ * ‖∇ f w‖ ^ 2) + (1 / 2 : ℝ) * M * (M⁻¹ * ‖∇ f w‖) ^ 2 =
        -(1 / 2 : ℝ) * (M⁻¹ * ‖∇ f w‖ ^ 2) := by
      field_simp [hM.ne']; ring
    linarith
  have hge : f w ≤ f (w - M⁻¹ • ∇ f w) := hw ▸ ciInf_le h.bddBelow _
  linarith

end IsAsymGenSmooth

end Smoothness

/-! ### Generalized Polyak–Łojasiewicz geometry (Assumption 2) -/

section GeneralizedPL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Generalized Polyak–Łojasiewicz geometry: `μ > 0`, `0 < ρ ≤ 2`, and
`‖∇ f w‖ ^ ρ ≥ 2 * μ * (f w - ⨅ x, f x)` for all `w : E`. -/
def IsGenPL (μ ρ : ℝ) (f : E → ℝ) : Prop :=
  0 < μ ∧ 0 < ρ ∧ ρ ≤ 2 ∧ ∀ w : E, 2 * μ * (f w - ⨅ x, f x) ≤ ‖∇ f w‖ ^ ρ

/-- Definitional unfolding of `Optimization.IsGenPL`. -/
theorem isGenPL_def (μ ρ : ℝ) (f : E → ℝ) :
    IsGenPL μ ρ f =
      (0 < μ ∧ 0 < ρ ∧ ρ ≤ 2 ∧ ∀ w : E, 2 * μ * (f w - ⨅ x, f x) ≤ ‖∇ f w‖ ^ ρ) := rfl

@[simp, grind =]
theorem isGenPL_iff (μ ρ : ℝ) (f : E → ℝ) :
    IsGenPL μ ρ f ↔
      0 < μ ∧ 0 < ρ ∧ ρ ≤ 2 ∧ ∀ w : E, 2 * μ * (f w - ⨅ x, f x) ≤ ‖∇ f w‖ ^ ρ := Iff.rfl

namespace IsGenPL

variable {μ ρ : ℝ} {f : E → ℝ}

/-- Positivity of the PŁ constant `μ`. -/
theorem mu_pos (h : IsGenPL μ ρ f) : 0 < μ := h.1

/-- Positivity of the PŁ exponent `ρ`. -/
theorem rho_pos (h : IsGenPL μ ρ f) : 0 < ρ := h.2.1

/-- Upper bound `ρ ≤ 2`. -/
theorem rho_le_two (h : IsGenPL μ ρ f) : ρ ≤ 2 := h.2.2.1

/-- Pointwise PŁ inequality `2 * μ * (f w - f*) ≤ ‖∇ f w‖ ^ ρ`. -/
theorem mul_sub_iInf_le (h : IsGenPL μ ρ f) (w : E) :
    2 * μ * (f w - ⨅ x, f x) ≤ ‖∇ f w‖ ^ ρ := h.2.2.2 w

/-- Power-transformed PŁ lower bound `(2 * μ * (f w - f*)) ^ (s / ρ) ≤ ‖∇ f w‖ ^ s` for `s ≥ 0`
when `f w - f* ≥ 0`. -/
theorem mul_rpow_le_norm_gradient_rpow (h : IsGenPL μ ρ f) {w : E}
    (hgap : 0 ≤ f w - ⨅ x, f x) {s : ℝ} (hs : 0 ≤ s) :
    (2 * μ * (f w - ⨅ x, f x)) ^ (s / ρ) ≤ ‖∇ f w‖ ^ s := by
  have h1 : 0 ≤ 2 * μ * (f w - ⨅ x, f x) := mul_nonneg (by linarith [h.mu_pos]) hgap
  have h2 := Real.rpow_le_rpow h1 (h.mul_sub_iInf_le w) (div_nonneg hs h.rho_pos.le)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ h.rho_pos.ne'] at h2

/-- When `∇ f w = 0` and `f w - f* ≥ 0`, the function-value gap vanishes. -/
theorem sub_iInf_eq_zero_of_gradient_eq_zero (h : IsGenPL μ ρ f) {w : E}
    (hgap : 0 ≤ f w - ⨅ x, f x) (hg : ∇ f w = 0) : f w - ⨅ x, f x = 0 := by
  have hle := h.mul_sub_iInf_le w
  rw [hg, norm_zero, Real.zero_rpow h.rho_pos.ne'] at hle
  have hμ : 0 < 2 * μ := by linarith [h.mu_pos]
  nlinarith

end IsGenPL

end GeneralizedPL

/-! ### Technical power inequality (Appendix D, Lemma 5 of Chen et al. 2023) -/

section TechnicalLemma

/-- Technical power inequality: for `x ≥ 0`, `C ∈ [0, 1]`, `Δ > 0`, and `0 ≤ w ≤ w'` with
`w' - w ≤ Δ`, `C * x ^ w ≤ x ^ w' + C ^ (w' / Δ)`. -/
theorem mul_rpow_le_rpow_add_rpow {x C Δ w w' : ℝ}
    (hx : 0 ≤ x) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hΔ : 0 < Δ)
    (hw : 0 ≤ w) (hww' : w ≤ w') (hgap : w' - w ≤ Δ) :
    C * x ^ w ≤ x ^ w' + C ^ (w' / Δ) := by
  rcases eq_or_lt_of_le hC0 with rfl | hCpos
  · simp only [zero_mul]
    exact add_nonneg (Real.rpow_nonneg hx w') (Real.rpow_nonneg le_rfl _)
  · by_cases hxle : x ≤ C ^ (1 / Δ)
    · have hpow_le : x ^ w ≤ (C ^ (1 / Δ)) ^ w := Real.rpow_le_rpow hx hxle hw
      have hmul : C * x ^ w ≤ C ^ (1 + w / Δ) := by
        calc C * x ^ w ≤ C * (C ^ (1 / Δ)) ^ w := mul_le_mul_of_nonneg_left hpow_le hCpos.le
          _ = C ^ (1 : ℝ) * C ^ (w / Δ) := by
              rw [Real.rpow_one, ← Real.rpow_mul hCpos.le, one_div_mul_eq_div]
          _ = C ^ (1 + w / Δ) := (Real.rpow_add hCpos 1 (w / Δ)).symm
      have hexp : w' / Δ ≤ 1 + w / Δ := by
        rw [div_le_iff₀ hΔ, add_mul, one_mul, div_mul_cancel₀ _ hΔ.ne']
        linarith
      have hCmono : C ^ (1 + w / Δ) ≤ C ^ (w' / Δ) :=
        Real.rpow_le_rpow_of_exponent_ge hCpos hC1 hexp
      linarith [Real.rpow_nonneg hx w']
    · push Not at hxle
      have hxpos : 0 < x := (Real.rpow_pos_of_pos hCpos _).trans hxle
      have hC_lt_xΔ : C < x ^ Δ := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hCpos _).le hxle hΔ
        rwa [← Real.rpow_mul hCpos.le, one_div_mul_cancel hΔ.ne', Real.rpow_one] at h1
      have hmain : C * x ^ w ≤ x ^ w' := by
        by_cases hx1 : 1 ≤ x
        · calc C * x ^ w ≤ 1 * x ^ w :=
                mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hx w)
            _ = x ^ w := one_mul _
            _ ≤ x ^ w' := Real.rpow_le_rpow_of_exponent_le hx1 hww'
        · push Not at hx1
          have hC_le_gap : C ≤ x ^ (w' - w) :=
            hC_lt_xΔ.le.trans (Real.rpow_le_rpow_of_exponent_ge hxpos hx1.le hgap)
          calc C * x ^ w ≤ x ^ (w' - w) * x ^ w :=
                mul_le_mul_of_nonneg_right hC_le_gap (Real.rpow_nonneg hx w)
            _ = x ^ ((w' - w) + w) := (Real.rpow_add hxpos _ _).symm
            _ = x ^ w' := by ring_nf
      linarith [Real.rpow_nonneg hCpos.le (w' / Δ)]

/-- Subadditivity of `a ↦ a ^ τ` for `τ ≥ 1` and `a, b ≥ 0`: `a ^ τ + b ^ τ ≤ (a + b) ^ τ`. -/
theorem rpow_add_rpow_le_add_rpow {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 1 ≤ τ) :
    a ^ τ + b ^ τ ≤ (a + b) ^ τ := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hzero | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, show τ ≠ 0 by linarith]
  · have h1 : (a / (a + b)) ^ τ ≤ a / (a + b) :=
      Real.rpow_le_self_of_le_one (div_nonneg ha hpos.le) ((div_le_one hpos).2 (by linarith)) hτ
    have h2 : (b / (a + b)) ^ τ ≤ b / (a + b) :=
      Real.rpow_le_self_of_le_one (div_nonneg hb hpos.le) ((div_le_one hpos).2 (by linarith)) hτ
    have hsum : (a / (a + b)) ^ τ + (b / (a + b)) ^ τ ≤ 1 := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div,
      div_le_one (Real.rpow_pos_of_pos hpos τ)] at hsum
    exact hsum

end TechnicalLemma

/-! ### Deterministic AN-GD and GD iterates -/

section DeterministicAlgorithms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Single adaptively normalized gradient descent (AN-GD) step:
`w ↦ w - (γ / ‖∇ f w‖ ^ β) • ∇ f w`. When `∇ f w = 0`, `0 • ∇ f w = 0` so `w` is fixed. -/
noncomputable def anGdStep (f : E → ℝ) (γ β : ℝ) (w : E) : E :=
  w - (γ / ‖∇ f w‖ ^ β) • ∇ f w

/-- Definitional unfolding of `Optimization.anGdStep`. -/
theorem anGdStep_def (f : E → ℝ) (γ β : ℝ) (w : E) :
    anGdStep f γ β w = w - (γ / ‖∇ f w‖ ^ β) • ∇ f w := rfl

@[simp, grind =]
theorem anGdStep_of_gradient_eq_zero {f : E → ℝ} {γ β : ℝ} {w : E} (hg : ∇ f w = 0) :
    anGdStep f γ β w = w := by
  simp [anGdStep, hg]

/-- The `t`-th iterate of AN-GD starting at `w₀`. -/
noncomputable def anGdIterate (f : E → ℝ) (γ β : ℝ) (w₀ : E) : ℕ → E
  | 0 => w₀
  | t + 1 => anGdStep f γ β (anGdIterate f γ β w₀ t)

/-- Definitional unfolding of `Optimization.anGdIterate` at `0`. -/
@[simp, grind =]
theorem anGdIterate_zero (f : E → ℝ) (γ β : ℝ) (w₀ : E) :
    anGdIterate f γ β w₀ 0 = w₀ := rfl

/-- Definitional unfolding of `Optimization.anGdIterate` at `t + 1`. -/
@[simp, grind =]
theorem anGdIterate_succ (f : E → ℝ) (γ β : ℝ) (w₀ : E) (t : ℕ) :
    anGdIterate f γ β w₀ (t + 1) = anGdStep f γ β (anGdIterate f γ β w₀ t) := rfl

/-- Single standard gradient descent (GD) step `w ↦ w - γ • ∇ f w`. -/
noncomputable def gdStep (f : E → ℝ) (γ : ℝ) (w : E) : E :=
  w - γ • ∇ f w

/-- Definitional unfolding of `Optimization.gdStep`. -/
theorem gdStep_def (f : E → ℝ) (γ : ℝ) (w : E) :
    gdStep f γ w = w - γ • ∇ f w := rfl

/-- GD coincides with AN-GD at `β = 0`. -/
@[simp, grind =]
theorem anGdStep_zero (f : E → ℝ) (γ : ℝ) (w : E) :
    anGdStep f γ 0 w = gdStep f γ w := by
  simp [anGdStep, gdStep]

/-- The `t`-th iterate of standard GD starting at `w₀`. -/
noncomputable def gdIterate (f : E → ℝ) (γ : ℝ) (w₀ : E) : ℕ → E
  | 0 => w₀
  | t + 1 => gdStep f γ (gdIterate f γ w₀ t)

@[simp, grind =]
theorem gdIterate_zero (f : E → ℝ) (γ : ℝ) (w₀ : E) :
    gdIterate f γ w₀ 0 = w₀ := rfl

@[simp, grind =]
theorem gdIterate_succ (f : E → ℝ) (γ : ℝ) (w₀ : E) (t : ℕ) :
    gdIterate f γ w₀ (t + 1) = gdStep f γ (gdIterate f γ w₀ t) := rfl

/-- GD iterates coincide with AN-GD iterates at `β = 0`. -/
theorem anGdIterate_zero_beta (f : E → ℝ) (γ : ℝ) (w₀ : E) (t : ℕ) :
    anGdIterate f γ 0 w₀ t = gdIterate f γ w₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [anGdIterate_succ, gdIterate_succ, ih]

end DeterministicAlgorithms

end Optimization
