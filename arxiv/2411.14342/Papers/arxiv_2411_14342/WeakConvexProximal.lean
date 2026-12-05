module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Yao, Qihang Lin, and Tianbao Yang,
   "A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional
   Optimization", arXiv:2411.14342 (v1), https://arxiv.org/abs/2411.14342. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Papers.arxiv_2411_14342.MoreauProximal

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weakly Convex Compositional Objectives, Nearly Critical Points, and DC Moreau Envelopes

This module formalizes the structural setup and smoothing construction of Section 5 in Yao, Lin,
and Yang (`arXiv:2411.14342v1`):

- Assumption `\ref{asm:dc}` (`IsDCCompositionalObj`) and Lemma `\ref{lemma:weak_con}`
  (`isWeaklyConvex_comp_of_convexOn_lipschitz`), showing that `x ↦ h (g x)` is `(L * β)`-weakly
  convex when `h` is convex and `L`-Lipschitz and `g` is `C¹`-smooth with `β`-Lipschitz Fréchet
  derivative.
- Definition `\ref{def2}` (`IsNearlyCritical`, `IsStochasticNearlyCritical`) and Remark 5.4
  (`infDist_realLimitingSubdiff_le_of_isNearlyCritical`), characterizing deterministic and
  stochastic nearly `ε`-critical points of `f₂ - f₁`.
- Lemma `\ref{lemma_prox}` (`weakProximalPoint`, `norm_weakProximalPoint_sub_le`) and the smooth
  difference-of-Moreau-envelopes approximation `\eqref{eqn:smooth_prob2}` (`dcMoreauEnvelope`,
  `hasGradientAt_dcMoreauEnvelope`, `lipschitz_gradient_dcMoreauEnvelope`,
  `dcMoreauEnvelope_sub_le_of_isWeaklyConvex`).

## Main declarations

- `Papers.arxiv_2411_14342.IsDCCompositionalObj`: structural assumptions (`\ref{asm:dc}`) on
  `(h₁, h₂, g₁, g₂)`.
- `Papers.arxiv_2411_14342.isWeaklyConvex_comp_of_convexOn_lipschitz`: `(L * β)`-weak convexity of
  `x ↦ h (g x)` (`\ref{lemma:weak_con}`).
- `Papers.arxiv_2411_14342.IsNearlyCritical` and
  `Papers.arxiv_2411_14342.IsStochasticNearlyCritical`: deterministic and stochastic nearly
  `ε`-critical points (`\ref{def2}`).
- `Papers.arxiv_2411_14342.weakProximalPoint` and
  `Papers.arxiv_2411_14342.norm_weakProximalPoint_sub_le`: single-valued proximal map `x_i^*(z)`
  and `(1 - μ * ρ)⁻¹`-Lipschitz continuity (`\ref{lemma_prox}`).
- `Papers.arxiv_2411_14342.dcMoreauEnvelope`,
  `Papers.arxiv_2411_14342.hasGradientAt_dcMoreauEnvelope`, and
  `Papers.arxiv_2411_14342.lipschitz_gradient_dcMoreauEnvelope`: smooth DC Moreau envelope
  `f_μ(z) = f_{2,μ}(z) - f_{1,μ}(z)` (`\eqref{eqn:smooth_prob2}`).

## Source correspondence

Anchored to Yao Yao, Qihang Lin, and Tianbao Yang, *A Note on Complexity for Two Classes of
Structured Non-Smooth Non-Convex Compositional Optimization*, `arXiv:2411.14342v1`, Section 5
(`Difference-of-Convex Outer Function`, lines 418–530):

- `\label{asm:dc}` (lines 427–435): `IsDCCompositionalObj`.
- `\label{lemma:weak_con}` (lines 436–442): `isWeaklyConvex_comp_of_convexOn_lipschitz`.
- `\label{def2}` and Remark 5.4 (lines 458–471): `IsNearlyCritical`,
  `IsStochasticNearlyCritical`, `infDist_realLimitingSubdiff_le_of_isNearlyCritical`.
- `\eqref{eq:envelopes12}`, `\eqref{eq:proximal12}`, and
  `\eqref{eqn:smooth_prob2}` (lines 473–530): `weakProximalPoint`,
  `weakProximalPoint_mem_realProximalSet`, `eq_weakProximalPoint_of_mem_realProximalSet`,
  `smul_sub_weakProximalPoint_mem_realLimitingSubdiff`, `norm_weakProximalPoint_sub_le`,
  `dcMoreauEnvelope`, `hasGradientAt_dcMoreauEnvelope`, `lipschitz_gradient_dcMoreauEnvelope`,
  `dcMoreauEnvelope_sub_le_of_isWeaklyConvex`.

## Formalization Notes

None in this module; see `Papers/arxiv_2411_14342/ProxLinearDC.lean` and
`README.md#formalization-notes` for Section 5 step-size errata in Theorem 5.8.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2411_14342

/-! ### 1. Compositional DC Objective and Weak Convexity (`\ref{asm:dc}`, `\ref{lemma:weak_con}`) -/

section CompositionalDC

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Structural regularity conditions (Assumption `\ref{asm:dc}`) for the compositional
difference-of-convex objective `h₂(g₂(x)) - h₁(g₁(x))`. -/
@[expose] def IsDCCompositionalObj (h₁ h₂ : F → ℝ) (g₁ g₂ : E → F) (L β C_g : ℝ) : Prop :=
  0 ≤ L ∧ ConvexOn ℝ Set.univ h₁ ∧ ConvexOn ℝ Set.univ h₂ ∧
    (∀ y₁ y₂, |h₁ y₁ - h₁ y₂| ≤ L * ‖y₁ - y₂‖) ∧
    (∀ y₁ y₂, |h₂ y₁ - h₂ y₂| ≤ L * ‖y₁ - y₂‖) ∧
    ContDiff ℝ 1 g₁ ∧ ContDiff ℝ 1 g₂ ∧
    0 ≤ β ∧
    (∀ x₁ x₂, ‖fderiv ℝ g₁ x₁ - fderiv ℝ g₁ x₂‖ ≤ β * ‖x₁ - x₂‖) ∧
    (∀ x₁ x₂, ‖fderiv ℝ g₂ x₁ - fderiv ℝ g₂ x₂‖ ≤ β * ‖x₁ - x₂‖) ∧
    0 ≤ C_g ∧ (∀ x, ‖g₁ x‖ ≤ C_g) ∧ (∀ x, ‖g₂ x‖ ≤ C_g)

/-- Definitional unfolding of `IsDCCompositionalObj`. -/
theorem isDCCompositionalObj_def (h₁ h₂ : F → ℝ) (g₁ g₂ : E → F) (L β C_g : ℝ) :
    IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g =
      (0 ≤ L ∧ ConvexOn ℝ Set.univ h₁ ∧ ConvexOn ℝ Set.univ h₂ ∧
        (∀ y₁ y₂, |h₁ y₁ - h₁ y₂| ≤ L * ‖y₁ - y₂‖) ∧
        (∀ y₁ y₂, |h₂ y₁ - h₂ y₂| ≤ L * ‖y₁ - y₂‖) ∧
        ContDiff ℝ 1 g₁ ∧ ContDiff ℝ 1 g₂ ∧
        0 ≤ β ∧
        (∀ x₁ x₂, ‖fderiv ℝ g₁ x₁ - fderiv ℝ g₁ x₂‖ ≤ β * ‖x₁ - x₂‖) ∧
        (∀ x₁ x₂, ‖fderiv ℝ g₂ x₁ - fderiv ℝ g₂ x₂‖ ≤ β * ‖x₁ - x₂‖) ∧
        0 ≤ C_g ∧ (∀ x, ‖g₁ x‖ ≤ C_g) ∧ (∀ x, ‖g₂ x‖ ≤ C_g)) := rfl

@[simp, grind =]
theorem isDCCompositionalObj_iff {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F} {L β C_g : ℝ} :
    IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g ↔
      0 ≤ L ∧ ConvexOn ℝ Set.univ h₁ ∧ ConvexOn ℝ Set.univ h₂ ∧
        (∀ y₁ y₂, |h₁ y₁ - h₁ y₂| ≤ L * ‖y₁ - y₂‖) ∧
        (∀ y₁ y₂, |h₂ y₁ - h₂ y₂| ≤ L * ‖y₁ - y₂‖) ∧
        ContDiff ℝ 1 g₁ ∧ ContDiff ℝ 1 g₂ ∧
        0 ≤ β ∧
        (∀ x₁ x₂, ‖fderiv ℝ g₁ x₁ - fderiv ℝ g₁ x₂‖ ≤ β * ‖x₁ - x₂‖) ∧
        (∀ x₁ x₂, ‖fderiv ℝ g₂ x₁ - fderiv ℝ g₂ x₂‖ ≤ β * ‖x₁ - x₂‖) ∧
        0 ≤ C_g ∧ (∀ x, ‖g₁ x‖ ≤ C_g) ∧ (∀ x, ‖g₂ x‖ ≤ C_g) := Iff.rfl

/-- **Weak convexity of convex-smooth compositions (`\ref{lemma:weak_con}`)**: `x ↦ h (g x)` is
globally `(L * β)`-weakly convex when `h` is convex and `L`-Lipschitz (`0 ≤ L`) and `g` is `C¹`
with `β`-Lipschitz Fréchet derivative (`0 ≤ β`). -/
theorem isWeaklyConvex_comp_of_convexOn_lipschitz {h : F → ℝ} {g : E → F} {L β : ℝ}
    (hL : 0 ≤ L) (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_lip : ∀ y₁ y₂, |h y₁ - h y₂| ≤ L * ‖y₁ - y₂‖)
    (hg_c1 : ContDiff ℝ 1 g) (hβ : 0 ≤ β)
    (hg_jac : ∀ x₁ x₂, ‖fderiv ℝ g x₁ - fderiv ℝ g x₂‖ ≤ β * ‖x₁ - x₂‖) :
    NonsmoothOptimization.IsWeaklyConvex (L * β) (fun x ↦ h (g x)) := by
  refine NonsmoothOptimization.isWeaklyConvex_iff_secant.2 fun x y a b ha hb hab ↦ ?_
  set w : E := a • x + b • y
  have hxw : x - w = b • (x - y) := by
    calc x - w = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  have hyw : y - w = (-a) • (x - y) := by
    calc y - w = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = (-a) • (x - y) := by module
  let r₁ : F := g x - g w - fderiv ℝ g w (x - w)
  let r₂ : F := g y - g w - fderiv ℝ g w (y - w)
  have hcombo : (a • g x + b • g y) - g w = a • r₁ + b • r₂ := by
    have h0 : a • (x - w) + b • (y - w) = 0 := by rw [hxw, hyw]; module
    have hgw : g w = a • g w + b • g w := by
      rw [← add_smul, hab, one_smul]
    calc (a • g x + b • g y) - g w
        = (a • g x + b • g y) - (a • g w + b • g w) := by rw [← hgw]
      _ = fderiv ℝ g w (a • (x - w) + b • (y - w)) + (a • r₁ + b • r₂) := by
          simp only [r₁, r₂, map_add, map_smul]; module
      _ = a • r₁ + b • r₂ := by rw [h0, map_zero, zero_add]
  have hr₁ : ‖r₁‖ ≤ (β / 2) * (b * ‖x - y‖) ^ 2 := by
    calc ‖r₁‖ = ‖g x - g w - fderiv ℝ g w (x - w)‖ := rfl
      _ ≤ (β / 2) * ‖x - w‖ ^ 2 := norm_sub_fderiv_le_half_mul_norm_sq hg_c1 hβ hg_jac x w
      _ = (β / 2) * (b * ‖x - y‖) ^ 2 := by rw [hxw, norm_smul, Real.norm_of_nonneg hb]
  have hr₂ : ‖r₂‖ ≤ (β / 2) * (a * ‖x - y‖) ^ 2 := by
    calc ‖r₂‖ = ‖g y - g w - fderiv ℝ g w (y - w)‖ := rfl
      _ ≤ (β / 2) * ‖y - w‖ ^ 2 := norm_sub_fderiv_le_half_mul_norm_sq hg_c1 hβ hg_jac y w
      _ = (β / 2) * (a * ‖x - y‖) ^ 2 := by rw [hyw, norm_smul, norm_neg, Real.norm_of_nonneg ha]
  have hnorm_combo : ‖g w - (a • g x + b • g y)‖ ≤ (β / 2) * a * b * ‖x - y‖ ^ 2 := by
    rw [norm_sub_rev, hcombo]
    calc ‖a • r₁ + b • r₂‖ ≤ ‖a • r₁‖ + ‖b • r₂‖ := norm_add_le _ _
      _ = a * ‖r₁‖ + b * ‖r₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ((β / 2) * (b * ‖x - y‖) ^ 2) + b * ((β / 2) * (a * ‖x - y‖) ^ 2) := by gcongr
      _ = (β / 2) * a * b * (a + b) * ‖x - y‖ ^ 2 := by ring
      _ = (β / 2) * a * b * ‖x - y‖ ^ 2 := by rw [hab, mul_one]
  have hlip_step : h (g w) - h (a • g x + b • g y) ≤ ((L * β) / 2) * a * b * ‖x - y‖ ^ 2 := by
    calc h (g w) - h (a • g x + b • g y) ≤ |h (g w) - h (a • g x + b • g y)| := le_abs_self _
      _ ≤ L * ‖g w - (a • g x + b • g y)‖ := hh_lip _ _
      _ ≤ L * ((β / 2) * a * b * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_combo hL
      _ = ((L * β) / 2) * a * b * ‖x - y‖ ^ 2 := by ring
  have hconv_step : h (a • g x + b • g y) ≤ a * h (g x) + b * h (g y) := by
    simpa [smul_eq_mul] using hh_conv.2 (Set.mem_univ (g x)) (Set.mem_univ (g y)) ha hb hab
  linarith only [hlip_step, hconv_step]

/-- Weak convexity of the first DC component `x ↦ h₁ (g₁ x)` under `IsDCCompositionalObj`. -/
theorem IsDCCompositionalObj.isWeaklyConvex_left {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F} {L β C_g : ℝ}
    (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g) :
    NonsmoothOptimization.IsWeaklyConvex (L * β) (fun x ↦ h₁ (g₁ x)) :=
  isWeaklyConvex_comp_of_convexOn_lipschitz hdc.1 hdc.2.1 hdc.2.2.2.1 hdc.2.2.2.2.2.1
    hdc.2.2.2.2.2.2.2.1 hdc.2.2.2.2.2.2.2.2.1

/-- Weak convexity of the second DC component `x ↦ h₂ (g₂ x)` under `IsDCCompositionalObj`. -/
theorem IsDCCompositionalObj.isWeaklyConvex_right {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F} {L β C_g : ℝ}
    (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g) :
    NonsmoothOptimization.IsWeaklyConvex (L * β) (fun x ↦ h₂ (g₂ x)) :=
  isWeaklyConvex_comp_of_convexOn_lipschitz hdc.1 hdc.2.2.1 hdc.2.2.2.2.1 hdc.2.2.2.2.2.2.1
    hdc.2.2.2.2.2.2.2.1 hdc.2.2.2.2.2.2.2.2.2.1

private lemma continuous_of_abs_sub_le {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y, |φ x - φ y| ≤ L * dist x y) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal L hL]
    exact hlip x y).continuous

/-- Continuity of the first DC component `x ↦ h₁ (g₁ x)` under `IsDCCompositionalObj`. -/
theorem IsDCCompositionalObj.continuous_left {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F} {L β C_g : ℝ}
    (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g) :
    Continuous (fun x ↦ h₁ (g₁ x)) :=
  (continuous_of_abs_sub_le hdc.1 fun x y ↦ by simpa [dist_eq_norm] using hdc.2.2.2.1 x y).comp
    hdc.2.2.2.2.2.1.continuous

/-- Continuity of the second DC component `x ↦ h₂ (g₂ x)` under `IsDCCompositionalObj`. -/
theorem IsDCCompositionalObj.continuous_right {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F} {L β C_g : ℝ}
    (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g) :
    Continuous (fun x ↦ h₂ (g₂ x)) :=
  (continuous_of_abs_sub_le hdc.1 fun x y ↦ by simpa [dist_eq_norm] using hdc.2.2.2.2.1 x y).comp
    hdc.2.2.2.2.2.2.1.continuous

end CompositionalDC

/-- Lower boundedness of `Set.range (fun x ↦ h (g x))` for `L`-Lipschitz `h` and bounded `g`. -/
theorem bddBelow_range_comp_of_lipschitz_bounded {E F : Type*} [NormedAddCommGroup F]
    {h : F → ℝ} {g : E → F} {L C_g : ℝ}
    (hL : 0 ≤ L) (hh_lip : ∀ y₁ y₂, |h y₁ - h y₂| ≤ L * ‖y₁ - y₂‖)
    (hg_bd : ∀ x, ‖g x‖ ≤ C_g) : BddBelow (Set.range fun x ↦ h (g x)) := by
  refine ⟨h 0 - L * C_g, Set.forall_mem_range.2 fun x ↦ ?_⟩
  have h1 : |h (g x) - h 0| ≤ L * C_g := by
    calc |h (g x) - h 0| ≤ L * ‖g x - 0‖ := hh_lip (g x) 0
      _ = L * ‖g x‖ := by rw [sub_zero]
      _ ≤ L * C_g := mul_le_mul_of_nonneg_left (hg_bd x) hL
  linarith only [(abs_le.1 h1).1]

/-- Quadratic growth of `x ↦ ψ x + (c / 2) * ‖x - x₀‖ ^ 2` around any global minimizer `p` when
`ψ : E → ℝ` is convex and `0 < c`. -/
theorem convexOn_add_half_norm_sq_growth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    {c : ℝ} (hc : 0 < c) {x₀ p : E}
    (hmin : ∀ y, ψ p + (c / 2) * ‖p - x₀‖ ^ 2 ≤ ψ y + (c / 2) * ‖y - x₀‖ ^ 2) (x : E) :
    ψ p + (c / 2) * ‖p - x₀‖ ^ 2 + (c / 2) * ‖x - p‖ ^ 2 ≤
      ψ x + (c / 2) * ‖x - x₀‖ ^ 2 := by
  let A : ℝ := ψ x - ψ p + c * ⟪p - x₀, x - p⟫_ℝ
  let B : ℝ := (c / 2) * ‖x - p‖ ^ 2
  have hB_nn : 0 ≤ B := mul_nonneg (half_pos hc).le (sq_nonneg _)
  have hA_nn : 0 ≤ A := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let s : ℝ := min (1 / 2) (ε / (B + 1))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hε (by linarith only [hB_nn]))
    have hs_lt_one : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsB : s * B ≤ ε := by
      have h3 : (ε / (B + 1)) * B ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hB_nn])]
        nlinarith only [hε, hB_nn]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hB_nn).trans h3
    set y : E := (1 - s) • p + s • x
    have hy_eq : y = p + s • (x - p) := by simp only [y]; module
    have hψ_y : ψ y ≤ (1 - s) * ψ p + s * ψ x := by
      simpa [y, smul_eq_mul] using hψ.2 (Set.mem_univ p) (Set.mem_univ x)
        (by linarith only [hs_lt_one]) hs_pos.le (by ring)
    have hny : ‖y - x₀‖ ^ 2 =
        ‖p - x₀‖ ^ 2 + 2 * s * ⟪p - x₀, x - p⟫_ℝ + s ^ 2 * ‖x - p‖ ^ 2 := by
      rw [show y - x₀ = (p - x₀) + s • (x - p) by rw [hy_eq]; module, norm_add_sq_real, norm_smul,
        Real.norm_of_nonneg hs_pos.le, real_inner_smul_right]; ring
    have hmy := hmin y
    rw [hny] at hmy
    have hprod : 0 ≤ s * (A + s * B) := by
      have hid : s * (A + s * B) = ((1 - s) * ψ p + s * ψ x - ψ y) +
          ((ψ y + (c / 2) * (‖p - x₀‖ ^ 2 + 2 * s * ⟪p - x₀, x - p⟫_ℝ + s ^ 2 * ‖x - p‖ ^ 2)) -
           (ψ p + (c / 2) * ‖p - x₀‖ ^ 2)) := by simp only [A, B]; ring
      linarith only [hψ_y, hmy, hid]
    linarith only [nonneg_of_mul_nonneg_right hprod hs_pos, hsB]
  have hnx : ‖x - x₀‖ ^ 2 = ‖p - x₀‖ ^ 2 + 2 * ⟪p - x₀, x - p⟫_ℝ + ‖x - p‖ ^ 2 := by
    rw [show x - x₀ = (p - x₀) + (x - p) by module, norm_add_sq_real]
  rw [hnx]
  have hid2 : (ψ x + (c / 2) * (‖p - x₀‖ ^ 2 + 2 * ⟪p - x₀, x - p⟫_ℝ + ‖x - p‖ ^ 2)) -
      (ψ p + (c / 2) * ‖p - x₀‖ ^ 2 + (c / 2) * ‖x - p‖ ^ 2) = A := by simp only [A]; ring
  linarith only [hA_nn, hid2]

/-! ### 2. Nearly Critical and Stochastic Nearly Critical Points (`\ref{def2}`) -/

section NearlyCritical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Deterministic nearly `ε`-critical point of `f₂ - f₁` (Definition `\ref{def2}`). -/
@[expose] def IsNearlyCritical (f₁ f₂ : E → ℝ) (ε : ℝ) (x : E) : Prop :=
  ∃ (ξ₁ ξ₂ x' x'' : E), ξ₁ ∈ realLimitingSubdiff f₁ x' ∧ ξ₂ ∈ realLimitingSubdiff f₂ x'' ∧
    max ‖ξ₁ - ξ₂‖ (max ‖x - x'‖ ‖x - x''‖) ≤ ε

/-- Definitional unfolding of `IsNearlyCritical`. -/
theorem isNearlyCritical_def (f₁ f₂ : E → ℝ) (ε : ℝ) (x : E) :
    IsNearlyCritical f₁ f₂ ε x =
      (∃ (ξ₁ ξ₂ x' x'' : E), ξ₁ ∈ realLimitingSubdiff f₁ x' ∧ ξ₂ ∈ realLimitingSubdiff f₂ x'' ∧
        max ‖ξ₁ - ξ₂‖ (max ‖x - x'‖ ‖x - x''‖) ≤ ε) := rfl

@[simp, grind =]
theorem isNearlyCritical_iff {f₁ f₂ : E → ℝ} {ε : ℝ} {x : E} :
    IsNearlyCritical f₁ f₂ ε x ↔
      ∃ (ξ₁ ξ₂ x' x'' : E), ξ₁ ∈ realLimitingSubdiff f₁ x' ∧ ξ₂ ∈ realLimitingSubdiff f₂ x'' ∧
        max ‖ξ₁ - ξ₂‖ (max ‖x - x'‖ ‖x - x''‖) ≤ ε := Iff.rfl

/-- Monotonicity of `IsNearlyCritical` in `ε`. -/
theorem IsNearlyCritical.mono {f₁ f₂ : E → ℝ} {ε₁ ε₂ : ℝ} {x : E} (hε : ε₁ ≤ ε₂)
    (h : IsNearlyCritical f₁ f₂ ε₁ x) : IsNearlyCritical f₁ f₂ ε₂ x := by
  obtain ⟨ξ₁, ξ₂, x', x'', h₁, h₂, hmax⟩ := h
  exact ⟨ξ₁, ξ₂, x', x'', h₁, h₂, hmax.trans hε⟩

/-- Approximate KKT separation property for nearly `ε`-critical points (Remark 5.4): if
`IsNearlyCritical f₁ f₂ ε x`, then there exist `x', x''` within distance `ε` of `x` (hence
`‖x' - x''‖ ≤ 2 * ε`) and `ξ₂ ∈ realLimitingSubdiff f₂ x''` with
`Metric.infDist ξ₂ (realLimitingSubdiff f₁ x') ≤ ε`. -/
theorem infDist_realLimitingSubdiff_le_of_isNearlyCritical {f₁ f₂ : E → ℝ} {ε : ℝ} {x : E}
    (h : IsNearlyCritical f₁ f₂ ε x) :
    ∃ (ξ₂ x' x'' : E), ξ₂ ∈ realLimitingSubdiff f₂ x'' ∧
      Metric.infDist ξ₂ (realLimitingSubdiff f₁ x') ≤ ε ∧
      ‖x - x'‖ ≤ ε ∧ ‖x - x''‖ ≤ ε ∧ ‖x' - x''‖ ≤ 2 * ε := by
  obtain ⟨ξ₁, ξ₂, x', x'', hξ₁, hξ₂, hmax⟩ := h
  have h1 : ‖ξ₁ - ξ₂‖ ≤ ε := (le_max_left _ _).trans hmax
  have h2 : ‖x - x'‖ ≤ ε := (le_max_left _ _).trans ((le_max_right _ _).trans hmax)
  have h3 : ‖x - x''‖ ≤ ε := (le_max_right _ _).trans ((le_max_right _ _).trans hmax)
  have hdist : Metric.infDist ξ₂ (realLimitingSubdiff f₁ x') ≤ ε := by
    calc Metric.infDist ξ₂ (realLimitingSubdiff f₁ x') ≤ dist ξ₂ ξ₁ :=
          Metric.infDist_le_dist_of_mem hξ₁
      _ = ‖ξ₁ - ξ₂‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ ε := h1
  have hxx : ‖x' - x''‖ ≤ 2 * ε := by
    calc ‖x' - x''‖ = ‖(x - x'') - (x - x')‖ := by congr 1; abel
      _ ≤ ‖x - x''‖ + ‖x - x'‖ := norm_sub_le _ _
      _ ≤ ε + ε := add_le_add h3 h2
      _ = 2 * ε := by ring
  exact ⟨ξ₂, x', x'', hξ₂, hdist, h2, h3, hxx⟩

/-- Stochastic nearly `ε`-critical point of `f₂ - f₁` (Definition `\ref{def2}`), with
Bochner integrability of all three error norms guaranteed. -/
@[expose] def IsStochasticNearlyCritical {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (f₁ f₂ : E → ℝ) (ε : ℝ) (X : Ω → E) : Prop :=
  ∃ (Ξ₁ Ξ₂ X' X'' : Ω → E),
    (∀ ω, Ξ₁ ω ∈ realLimitingSubdiff f₁ (X' ω)) ∧
    (∀ ω, Ξ₂ ω ∈ realLimitingSubdiff f₂ (X'' ω)) ∧
    Integrable (fun ω ↦ ‖Ξ₁ ω - Ξ₂ ω‖) ℙ ∧
    Integrable (fun ω ↦ ‖X ω - X' ω‖) ℙ ∧
    Integrable (fun ω ↦ ‖X ω - X'' ω‖) ℙ ∧
    (∫ ω, ‖Ξ₁ ω - Ξ₂ ω‖ ∂ℙ) ≤ ε ∧
    (∫ ω, ‖X ω - X' ω‖ ∂ℙ) ≤ ε ∧
    (∫ ω, ‖X ω - X'' ω‖ ∂ℙ) ≤ ε

/-- Definitional unfolding of `IsStochasticNearlyCritical`. -/
theorem isStochasticNearlyCritical_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (f₁ f₂ : E → ℝ) (ε : ℝ) (X : Ω → E) :
    IsStochasticNearlyCritical ℙ f₁ f₂ ε X =
      (∃ (Ξ₁ Ξ₂ X' X'' : Ω → E),
        (∀ ω, Ξ₁ ω ∈ realLimitingSubdiff f₁ (X' ω)) ∧
        (∀ ω, Ξ₂ ω ∈ realLimitingSubdiff f₂ (X'' ω)) ∧
        Integrable (fun ω ↦ ‖Ξ₁ ω - Ξ₂ ω‖) ℙ ∧
        Integrable (fun ω ↦ ‖X ω - X' ω‖) ℙ ∧
        Integrable (fun ω ↦ ‖X ω - X'' ω‖) ℙ ∧
        (∫ ω, ‖Ξ₁ ω - Ξ₂ ω‖ ∂ℙ) ≤ ε ∧
        (∫ ω, ‖X ω - X' ω‖ ∂ℙ) ≤ ε ∧
        (∫ ω, ‖X ω - X'' ω‖ ∂ℙ) ≤ ε) := rfl

@[simp, grind =]
theorem isStochasticNearlyCritical_iff {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {f₁ f₂ : E → ℝ} {ε : ℝ} {X : Ω → E} :
    IsStochasticNearlyCritical ℙ f₁ f₂ ε X ↔
      ∃ (Ξ₁ Ξ₂ X' X'' : Ω → E),
        (∀ ω, Ξ₁ ω ∈ realLimitingSubdiff f₁ (X' ω)) ∧
        (∀ ω, Ξ₂ ω ∈ realLimitingSubdiff f₂ (X'' ω)) ∧
        Integrable (fun ω ↦ ‖Ξ₁ ω - Ξ₂ ω‖) ℙ ∧
        Integrable (fun ω ↦ ‖X ω - X' ω‖) ℙ ∧
        Integrable (fun ω ↦ ‖X ω - X'' ω‖) ℙ ∧
        (∫ ω, ‖Ξ₁ ω - Ξ₂ ω‖ ∂ℙ) ≤ ε ∧
        (∫ ω, ‖X ω - X' ω‖ ∂ℙ) ≤ ε ∧
        (∫ ω, ‖X ω - X'' ω‖ ∂ℙ) ≤ ε := Iff.rfl

/-- Monotonicity of `IsStochasticNearlyCritical` in `ε`. -/
theorem IsStochasticNearlyCritical.mono {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {f₁ f₂ : E → ℝ} {ε₁ ε₂ : ℝ} {X : Ω → E} (hε : ε₁ ≤ ε₂)
    (h : IsStochasticNearlyCritical ℙ f₁ f₂ ε₁ X) :
    IsStochasticNearlyCritical ℙ f₁ f₂ ε₂ X := by
  obtain ⟨Ξ₁, Ξ₂, X', X'', h₁, h₂, hi₁, hi₂, hi₃, he₁, he₂, he₃⟩ := h
  exact ⟨Ξ₁, Ξ₂, X', X'', h₁, h₂, hi₁, hi₂, hi₃, he₁.trans hε, he₂.trans hε, he₃.trans hε⟩

end NearlyCritical

/-! ### 3. Weakly Convex Proximal Mapping and Smooth DC Moreau Envelope -/

section WeakProximalDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Single-valued proximal point `x_i^*(z)` defined via `TauCeti.proximalMap`. -/
@[expose] noncomputable def weakProximalPoint (f : E → ℝ) (μ : ℝ) (z : E) : E :=
  TauCeti.proximalMap (fun w ↦ (f w : EReal)) μ.toNNReal z

/-- Definitional unfolding of `weakProximalPoint`. -/
theorem weakProximalPoint_def (f : E → ℝ) (μ : ℝ) (z : E) :
    weakProximalPoint f μ z = TauCeti.proximalMap (fun w ↦ (f w : EReal)) μ.toNNReal z := rfl

@[simp, grind =]
theorem weakProximalPoint_apply (f : E → ℝ) (μ : ℝ) (z : E) :
    weakProximalPoint f μ z = TauCeti.proximalMap (fun w ↦ (f w : EReal)) μ.toNNReal z := rfl

/-- Smooth DC Moreau envelope `f_μ(z) = f_{2,μ}(z) - f_{1,μ}(z)` (`\eqref{eqn:smooth_prob2}`). -/
@[expose] noncomputable def dcMoreauEnvelope (f₁ f₂ : E → ℝ) (μ : ℝ) (z : E) : ℝ :=
  realMoreauEnvelope f₂ μ z - realMoreauEnvelope f₁ μ z

/-- Definitional unfolding of `dcMoreauEnvelope`. -/
theorem dcMoreauEnvelope_def (f₁ f₂ : E → ℝ) (μ : ℝ) (z : E) :
    dcMoreauEnvelope f₁ f₂ μ z = realMoreauEnvelope f₂ μ z - realMoreauEnvelope f₁ μ z := rfl

@[simp, grind =]
theorem dcMoreauEnvelope_apply (f₁ f₂ : E → ℝ) (μ : ℝ) (z : E) :
    dcMoreauEnvelope f₁ f₂ μ z = realMoreauEnvelope f₂ μ z - realMoreauEnvelope f₁ μ z := rfl

end WeakProximalDefs

section WeakProximalAndEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Membership of `weakProximalPoint f μ z` in `realProximalSet f μ z`. -/
theorem weakProximalPoint_mem_realProximalSet {ρ μ : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hμ : 0 < μ) (hμρ : μ * ρ < 1) (z : E) :
    weakProximalPoint f μ z ∈ realProximalSet f μ z := by
  have hργ : 0 < 1 - ρ * (μ.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal μ hμ.le]; linarith only [hμρ]
  exact NonsmoothOptimization.proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex
    hf hcont (Real.toNNReal_pos.2 hμ) hργ z

/-- Uniqueness of the proximal minimizer for continuous `ρ`-weakly convex `f`. -/
theorem eq_weakProximalPoint_of_mem_realProximalSet {ρ μ : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hμ : 0 < μ) (hμρ : μ * ρ < 1) {z v : E} (hv : v ∈ realProximalSet f μ z) :
    v = weakProximalPoint f μ z := by
  have hργ : 0 < 1 - ρ * (μ.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal μ hμ.le]; linarith only [hμρ]
  exact (NonsmoothOptimization.existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvex
    hf hcont (Real.toNNReal_pos.2 hμ) hργ z).unique hv
    (weakProximalPoint_mem_realProximalSet hf hcont hμ hμρ z)

/-- Proximal optimality inclusion `(1 / μ) • (z - x^*(z)) ∈ ∂ f(x^*(z))`. -/
theorem smul_sub_weakProximalPoint_mem_realLimitingSubdiff {ρ μ : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hμ : 0 < μ) (hμρ : μ * ρ < 1) (z : E) :
    (1 / μ) • (z - weakProximalPoint f μ z) ∈ realLimitingSubdiff f (weakProximalPoint f μ z) :=
  smul_sub_mem_realLimitingSubdiff_of_mem_realProximalSet hμ
    (weakProximalPoint_mem_realProximalSet hf hcont hμ hμρ z)

/-- `(1 / μ - ρ)`-strong-convexity quadratic growth around `weakProximalPoint f μ z`. -/
theorem strongConvex_growth_of_isWeaklyConvex {ρ μ : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hμ : 0 < μ) (hμρ : μ * ρ < 1) (z x : E) :
    f (weakProximalPoint f μ z) + (1 / (2 * μ)) * ‖weakProximalPoint f μ z - z‖ ^ 2 +
      ((1 / μ - ρ) / 2) * ‖x - weakProximalPoint f μ z‖ ^ 2 ≤
        f x + (1 / (2 * μ)) * ‖x - z‖ ^ 2 := by
  let ψ : E → ℝ := fun w ↦
    (f w + (ρ / 2) * ‖w‖ ^ 2) - (1 / μ) * ⟪z, w⟫_ℝ + (1 / (2 * μ)) * ‖z‖ ^ 2
  have hψ : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hc := (NonsmoothOptimization.isWeaklyConvex_iff.1 hf).2
      (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    have hz_split : (1 / (2 * μ)) * ‖z‖ ^ 2 =
        a * ((1 / (2 * μ)) * ‖z‖ ^ 2) + b * ((1 / (2 * μ)) * ‖z‖ ^ 2) := by
      calc (1 / (2 * μ)) * ‖z‖ ^ 2 = (a + b) * ((1 / (2 * μ)) * ‖z‖ ^ 2) := by rw [hab, one_mul]
        _ = _ := by ring
    simp only [ψ, smul_eq_mul, inner_add_right, real_inner_smul_right] at hc ⊢
    linarith only [hc, hz_split]
  have hid : ∀ w : E,
      f w + (1 / (2 * μ)) * ‖w - z‖ ^ 2 = ψ w + ((1 / μ - ρ) / 2) * ‖w - 0‖ ^ 2 := fun w ↦ by
    simp only [ψ, sub_zero, norm_sub_sq_real, real_inner_comm w z]
    field_simp [hμ.ne']
    ring
  have hc_pos : 0 < 1 / μ - ρ := by
    have h1 : ρ < 1 / μ := (lt_div_iff₀ hμ).2 (by linarith only [hμρ])
    linarith only [h1]
  have hmin := (mem_realProximalSet_iff hμ).1
    (weakProximalPoint_mem_realProximalSet hf hcont hμ hμρ z)
  have hg := convexOn_add_half_norm_sq_growth hψ hc_pos (x₀ := 0)
    (p := weakProximalPoint f μ z) (fun y ↦ by simpa only [hid] using hmin y) x
  simpa only [hid] using hg

/-- **Lipschitz continuity of the weakly convex proximal map (`\ref{lemma_prox}`)**:
`‖weakProximalPoint f μ z - weakProximalPoint f μ z'‖ ≤ (1 - μ * ρ)⁻¹ * ‖z - z'‖`. -/
theorem norm_weakProximalPoint_sub_le {ρ μ : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hμ : 0 < μ) (hμρ : μ * ρ < 1) (z z' : E) :
    ‖weakProximalPoint f μ z - weakProximalPoint f μ z'‖ ≤ (1 - μ * ρ)⁻¹ * ‖z - z'‖ := by
  set p : E := weakProximalPoint f μ z
  set p' : E := weakProximalPoint f μ z'
  have h1 := strongConvex_growth_of_isWeaklyConvex hf hcont hμ hμρ z p'
  have h2 := strongConvex_growth_of_isWeaklyConvex hf hcont hμ hμρ z' p
  rw [norm_sub_rev p' p] at h1
  have hquad : (1 / μ - ρ) * ‖p - p'‖ ^ 2 ≤ (1 / μ) * ⟪z - z', p - p'⟫_ℝ := by
    have ha : ‖p' - z‖ ^ 2 - ‖p' - z'‖ ^ 2 = 2 * ⟪p' - z', z' - z⟫_ℝ + ‖z - z'‖ ^ 2 := by
      rw [show p' - z = (p' - z') + (z' - z) by module, norm_add_sq_real, norm_sub_rev z' z]
      ring
    have hb : ‖p - z'‖ ^ 2 - ‖p - z‖ ^ 2 = 2 * ⟪p - z, z - z'⟫_ℝ + ‖z - z'‖ ^ 2 := by
      rw [show p - z' = (p - z) + (z - z') by module, norm_add_sq_real]
      ring
    have hin : ⟪p' - z', z' - z⟫_ℝ + ⟪p - z, z - z'⟫_ℝ =
        ⟪z - z', p - p'⟫_ℝ - ⟪z - z', z - z'⟫_ℝ := by
      rw [show z' - z = -(z - z') by module, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
        real_inner_comm, show (p - z) - (p' - z') = (p - p') - (z - z') by module, inner_sub_right]
    have hdiff : (1 / (2 * μ)) * (‖p' - z‖ ^ 2 - ‖p' - z'‖ ^ 2 + (‖p - z'‖ ^ 2 - ‖p - z‖ ^ 2)) =
        (1 / μ) * ⟪z - z', p - p'⟫_ℝ := by
      rw [ha, hb]
      have hsum : 2 * ⟪p' - z', z' - z⟫_ℝ + ‖z - z'‖ ^ 2 + (2 * ⟪p - z, z - z'⟫_ℝ + ‖z - z'‖ ^ 2) =
          2 * (⟪p' - z', z' - z⟫_ℝ + ⟪p - z, z - z'⟫_ℝ) + 2 * ‖z - z'‖ ^ 2 := by ring
      rw [hsum, hin, real_inner_self_eq_norm_sq]
      field_simp [hμ.ne']
      ring
    linarith only [h1, h2, hdiff]
  have hc_pos : 0 < 1 / μ - ρ := by
    have h1 : ρ < 1 / μ := (lt_div_iff₀ hμ).2 (by linarith only [hμρ])
    linarith only [h1]
  by_cases hp : p = p'
  · rw [hp, sub_self, norm_zero]; positivity
  · have hinner := mul_le_mul_of_nonneg_left (real_inner_le_norm (z - z') (p - p'))
      (show (0 : ℝ) ≤ 1 / μ by positivity)
    have hdiv : (1 / μ - ρ) * ‖p - p'‖ ≤ (1 / μ) * ‖z - z'‖ :=
      le_of_mul_le_mul_right (by linarith only [hquad, hinner, sq ‖p - p'‖])
        (norm_pos_iff.2 (sub_ne_zero.2 hp))
    have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.2 hc_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, ← mul_assoc] at hmul
    have hcoef : (1 / μ - ρ)⁻¹ * (1 / μ) = (1 - μ * ρ)⁻¹ := by
      have h1 : 1 - μ * ρ ≠ 0 := by linarith only [hμρ]
      field_simp [hμ.ne', hc_pos.ne', h1]
    rwa [hcoef] at hmul

/-- Gradient formula `∇ f_μ(z) = (1 / μ) • (x_1^*(z) - x_2^*(z))` for the DC Moreau envelope. -/
theorem hasGradientAt_dcMoreauEnvelope {ρ μ : ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : NonsmoothOptimization.IsWeaklyConvex ρ f₁) (hc₁ : Continuous f₁)
    (hf₂ : NonsmoothOptimization.IsWeaklyConvex ρ f₂) (hc₂ : Continuous f₂)
    (hμ : 0 < μ) (hμρ : μ * ρ < 1) (z : E) :
    HasGradientAt (dcMoreauEnvelope f₁ f₂ μ)
      ((1 / μ) • (weakProximalPoint f₁ μ z - weakProximalPoint f₂ μ z)) z := by
  have hγ : 0 < μ.toNNReal := Real.toNNReal_pos.2 hμ
  have hργ : 0 < 1 - ρ * (μ.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal μ hμ.le]; linarith only [hμρ]
  have hg₁ := NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isWeaklyConvex hf₁ hc₁ hγ hργ z
  have hg₂ := NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isWeaklyConvex hf₂ hc₂ hγ hργ z
  have hfun₁ : realMoreauEnvelope f₁ μ =
      TauCeti.moreauEnvelope (fun w ↦ (f₁ w : EReal)) μ.toNNReal :=
    funext fun w ↦ realMoreauEnvelope_eq_moreauEnvelope f₁ μ w
  have hfun₂ : realMoreauEnvelope f₂ μ =
      TauCeti.moreauEnvelope (fun w ↦ (f₂ w : EReal)) μ.toNNReal :=
    funext fun w ↦ realMoreauEnvelope_eq_moreauEnvelope f₂ μ w
  have hvec : (1 / μ) • (weakProximalPoint f₁ μ z - weakProximalPoint f₂ μ z) =
      (μ.toNNReal : ℝ)⁻¹ • (z - TauCeti.proximalMap (fun w ↦ (f₂ w : EReal)) μ.toNNReal z) -
        (μ.toNNReal : ℝ)⁻¹ • (z - TauCeti.proximalMap (fun w ↦ (f₁ w : EReal)) μ.toNNReal z) := by
    rw [weakProximalPoint_def, weakProximalPoint_def, Real.coe_toNNReal μ hμ.le, one_div]
    module
  rw [hvec]
  have hsub := (hfun₂ ▸ hg₂).sub (hfun₁ ▸ hg₁)
  rw [HasGradientAt, HasGradientAtFilter, map_sub]
  exact hsub

/-- Lipschitz continuity of `∇ f_μ` with constant `L_μ = 2 / (μ - μ ^ 2 * ρ)`. -/
theorem lipschitz_gradient_dcMoreauEnvelope {ρ μ : ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : NonsmoothOptimization.IsWeaklyConvex ρ f₁) (hc₁ : Continuous f₁)
    (hf₂ : NonsmoothOptimization.IsWeaklyConvex ρ f₂) (hc₂ : Continuous f₂)
    (hμ : 0 < μ) (hμρ : μ * ρ < 1) (z z' : E) :
    ‖((1 / μ) • (weakProximalPoint f₁ μ z - weakProximalPoint f₂ μ z)) -
      ((1 / μ) • (weakProximalPoint f₁ μ z' - weakProximalPoint f₂ μ z'))‖ ≤
        (2 / (μ - μ ^ 2 * ρ)) * ‖z - z'‖ := by
  have h1 := norm_weakProximalPoint_sub_le hf₁ hc₁ hμ hμρ z z'
  have h2 := norm_weakProximalPoint_sub_le hf₂ hc₂ hμ hμρ z z'
  rw [show ((1 / μ) • (weakProximalPoint f₁ μ z - weakProximalPoint f₂ μ z)) -
      ((1 / μ) • (weakProximalPoint f₁ μ z' - weakProximalPoint f₂ μ z')) =
        (1 / μ) • ((weakProximalPoint f₁ μ z - weakProximalPoint f₁ μ z') -
          (weakProximalPoint f₂ μ z - weakProximalPoint f₂ μ z')) by module,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / μ) * ‖(weakProximalPoint f₁ μ z - weakProximalPoint f₁ μ z') -
          (weakProximalPoint f₂ μ z - weakProximalPoint f₂ μ z')‖
      ≤ (1 / μ) * (‖weakProximalPoint f₁ μ z - weakProximalPoint f₁ μ z'‖ +
          ‖weakProximalPoint f₂ μ z - weakProximalPoint f₂ μ z'‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (1 / μ) * ((1 - μ * ρ)⁻¹ * ‖z - z'‖ + (1 - μ * ρ)⁻¹ * ‖z - z'‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = (2 / (μ - μ ^ 2 * ρ)) * ‖z - z'‖ := by
        have hne : 1 - μ * ρ ≠ 0 := by linarith only [hμρ]
        have hne2 : μ - μ ^ 2 * ρ ≠ 0 := by nlinarith only [hμ, hμρ]
        field_simp [hμ.ne', hne, hne2]
        ring

private lemma sub_le_add_inner_add_half_mul_norm_sq {φ : E → ℝ} {grad : E → E} {L : ℝ}
    (hgrad : ∀ x, HasGradientAt φ (grad x) x)
    (hlip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖) (x y : E) :
    φ y ≤ φ x + ⟪grad x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ φ (x + t • (y - x)) - φ x - t * ⟪grad x, y - x⟫_ℝ
  let ψ' : ℝ → ℝ := fun t ↦ ⟪grad (x + t • (y - x)) - grad x, y - x⟫_ℝ
  let B : ℝ → ℝ := fun t ↦ (L / 2) * ‖y - x‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ L * ‖y - x‖ ^ 2 * t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • (y - x))) ⟪grad (x + t • (y - x)), y - x⟫_ℝ t := by
      simpa only [Function.comp_def, ← InnerProductSpace.toDual_apply_apply] using
        (hgrad (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪grad x, y - x⟫_ℝ) ⟪grad x, y - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪grad x, y - x⟫_ℝ
    convert (h1.sub_const (φ x)).sub h2 using 1
    simp only [ψ', inner_sub_left]
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖y - x‖ ^ 2) using 1
    dsimp only [B']
    ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖ψ' t‖ ≤ B' t := fun t ht ↦ by
    by_cases hxy : y = x
    · subst y; simp [ψ', B']
    · rw [Real.norm_eq_abs]
      have htn : ‖(x + t • (y - x)) - x‖ ≤ t * ‖y - x‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      have hL : 0 ≤ L :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hlip y x))
          (norm_pos_iff.2 (sub_ne_zero.2 hxy))
      calc |⟪grad (x + t • (y - x)) - grad x, y - x⟫_ℝ|
          ≤ ‖grad (x + t • (y - x)) - grad x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
        _ ≤ (L * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg _)
        _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htn hL) (norm_nonneg _)
        _ = B' t := by dsimp only [B']; ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt)
    (by simp [ψ, B]) hB_deriv hbound (Set.right_mem_Icc.2 zero_le_one)
  simp only [ψ, B, one_smul, add_sub_cancel, one_mul, one_pow, mul_one, Real.norm_eq_abs] at h1
  linarith only [(abs_le.1 h1).2]

/-- Smooth quadratic descent inequality for `dcMoreauEnvelope f₁ f₂ μ`. -/
theorem dcMoreauEnvelope_sub_le_of_isWeaklyConvex {ρ μ : ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : NonsmoothOptimization.IsWeaklyConvex ρ f₁) (hc₁ : Continuous f₁)
    (hf₂ : NonsmoothOptimization.IsWeaklyConvex ρ f₂) (hc₂ : Continuous f₂)
    (hμ : 0 < μ) (hμρ : μ * ρ < 1) (z z' : E) :
    dcMoreauEnvelope f₁ f₂ μ z' ≤ dcMoreauEnvelope f₁ f₂ μ z +
      ⟪(1 / μ) • (weakProximalPoint f₁ μ z - weakProximalPoint f₂ μ z), z' - z⟫_ℝ +
      ((2 / (μ - μ ^ 2 * ρ)) / 2) * ‖z' - z‖ ^ 2 :=
  sub_le_add_inner_add_half_mul_norm_sq
    (hasGradientAt_dcMoreauEnvelope hf₁ hc₁ hf₂ hc₂ hμ hμρ)
    (lipschitz_gradient_dcMoreauEnvelope hf₁ hc₁ hf₂ hc₂ hμ hμρ) z z'

end WeakProximalAndEnvelope

end Papers.arxiv_2411_14342
