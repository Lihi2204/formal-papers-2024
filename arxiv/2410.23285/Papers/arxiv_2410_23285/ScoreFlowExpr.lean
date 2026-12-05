module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.ProbabilityFlowInvariance

import Mathlib.Analysis.Calculus.ParametricIntegral
import Papers.arxiv_2410_23285.ProbabilityFlowODE
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Score Flow Expressions and General Flow Calculus

Formalizes the rescaled score `u0Expr`, the first and second time derivative expressions
(`f1Expr`, `h0Expr`, `g1Expr`, `h1Expr`, `u1Expr`, `f2Expr`, `g2Expr`, `h2Expr`, `u2Expr`),
and general differentiation and continuity theorems for posterior expectations along `probFlow`
in `arXiv:2410.23285v3`.

## Main declarations

* `u0Expr`, `f1Expr`, `h0Expr`, `g1Expr`, `h1Expr`, `u1Expr`, `f2Expr`, `g2Expr`, `h2Expr`,
  `u2Expr`, `h0Expr_eq`, `u0Expr_eq_h0Expr`
* `continuousOn_probFlow_Ioo`, `continuousOn_div_sqrt_probFlow`, `continuousOn_tildeScore_prod`,
  `continuousOn_u0Flow`, `hasDerivAt_probFlow_div_sqrt_u0`, `hasDerivAt_postWeight_probFlow`,
  `hasDerivAt_integral_postWeight_probFlow`, `continuousOn_posterior_probFlow`,
  `hasDerivAt_posterior_probFlow`

## Formalization notes

In `eq:u2-expression` (`proof-lemma-score-derivative.tex`, line 150 of `arXiv:2410.23285v3`),
inverting `1 + g₁ δ + (1/2) g₂ δ² + o(δ²)` drops the `+ 2 g₁² h₀` term in the `δ²` coefficient
of `(h₂ - 2 g₁ h₁ - g₂ h₀ + 2 g₁² h₀)`. `u2Expr` uses the exact second derivative expression.
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 1. Rescaled score and derivative expressions -/

section Expressions

/-- Rescaled score `u₀(τ, x) = (1 - τ)^(-3/2) s̃⋆(x, τ)`. -/
def u0Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - τ) ^ (-(3 : ℝ) / 2) • tildeScore P₀ τ x

/-- Unfolding formula for `u0Expr`. -/
theorem u0Expr_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    u0Expr P₀ τ x = (1 - τ) ^ (-(3 : ℝ) / 2) • tildeScore P₀ τ x := by rw [u0Expr]

/-- First log-likelihood derivative kernel `f₁` (`eq:f1`). -/
def f1Expr {d : ℕ} (τ : ℝ) (x u x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * (τ⁻¹ ^ 2 * ‖(√(1 - τ))⁻¹ • x - x₀‖ ^ 2 +
    ((1 - τ) / τ) * ⟪(√(1 - τ))⁻¹ • x - x₀, u⟫)

/-- Unfolding formula for `f1Expr`. -/
theorem f1Expr_def {d : ℕ} (τ : ℝ) (x u x₀ : EuclideanSpace ℝ (Fin d)) :
    f1Expr τ x u x₀ = (1 / 2) * (τ⁻¹ ^ 2 * ‖(√(1 - τ))⁻¹ • x - x₀‖ ^ 2 +
      ((1 - τ) / τ) * ⟪(√(1 - τ))⁻¹ • x - x₀, u⟫) := by rw [f1Expr]

/-- Posterior residual mean `h₀(τ, x) = E[(1 - τ)^(-1/2) x - X₀ | X̃_τ = x]` (`eq:h0`). -/
def h0Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ x₀, ((√(1 - τ))⁻¹ • x - x₀) ∂(posterior P₀ τ x)

/-- Unfolding formula for `h0Expr`. -/
theorem h0Expr_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    h0Expr P₀ τ x = ∫ x₀, ((√(1 - τ))⁻¹ • x - x₀) ∂(posterior P₀ τ x) := by rw [h0Expr]

/-- Tweedie identity for `h0Expr`: `h₀(τ, x) = -(τ / √(1 - τ)) s̃⋆(x, τ)`. -/
theorem h0Expr_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    h0Expr P₀ τ x = -(τ / √(1 - τ)) • tildeScore P₀ τ x := by
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr (sub_pos.mpr hτ.2)
  rw [h0Expr_def]
  simp_rw [show ∀ x₀ : EuclideanSpace ℝ (Fin d),
      (√(1 - τ))⁻¹ • x - x₀ = (√(1 - τ))⁻¹ • (x - √(1 - τ) • x₀) from
    fun x₀ ↦ by rw [smul_sub, smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul], integral_smul]
  rw [tildeScore_eq_tweedie P₀ hτ x, smul_smul]
  congr 1; field_simp [hτ.1.ne', hs1τ.ne']

/-- Relation `u₀(τ, x) = -(τ (1 - τ))⁻¹ • h₀(τ, x)` (`eq:score-fn-expression`). -/
theorem u0Expr_eq_h0Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    u0Expr P₀ τ x = -(τ * (1 - τ))⁻¹ • h0Expr P₀ τ x := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [h0Expr_eq P₀ hτ x, u0Expr_def, smul_smul]; congr 1
  rw [Real.sqrt_eq_rpow, show -(3 : ℝ) / 2 = -1 + -(1 / 2 : ℝ) by norm_num,
    Real.rpow_add h1τ, Real.rpow_neg_one, Real.rpow_neg h1τ.le]
  field_simp [hτ.1.ne', h1τ.ne', (Real.rpow_pos_of_pos h1τ _).ne']

/-- Posterior expectation `g₁(τ, x) = E[f₁ | X̃_τ = x]` (`eq:g1`). -/
def g1Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x₀, f1Expr τ x (u0Expr P₀ τ x) x₀ ∂(posterior P₀ τ x)

/-- Unfolding formula for `g1Expr`. -/
theorem g1Expr_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    g1Expr P₀ τ x = ∫ x₀, f1Expr τ x (u0Expr P₀ τ x) x₀ ∂(posterior P₀ τ x) := by rw [g1Expr]

/-- First-order weighted posterior residual `h₁(τ, x)` (`eq:h1`). -/
def h1Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ x₀, f1Expr τ x (u0Expr P₀ τ x) x₀ • ((√(1 - τ))⁻¹ • x - x₀) ∂(posterior P₀ τ x)

/-- Unfolding formula for `h1Expr`. -/
theorem h1Expr_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    h1Expr P₀ τ x =
      ∫ x₀, f1Expr τ x (u0Expr P₀ τ x) x₀ • ((√(1 - τ))⁻¹ • x - x₀) ∂(posterior P₀ τ x) := by
  rw [h1Expr]

/-- First time derivative expression `u₁(τ, x)` (`eq:u1-expression`). -/
def u1Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * τ * (1 - τ))⁻¹ • u0Expr P₀ τ x -
    (τ * (1 - τ))⁻¹ • (h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x) -
    ((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • h0Expr P₀ τ x

/-- Unfolding formula for `u1Expr`. -/
theorem u1Expr_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    u1Expr P₀ τ x = (2 * τ * (1 - τ))⁻¹ • u0Expr P₀ τ x -
      (τ * (1 - τ))⁻¹ • (h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x) -
      ((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • h0Expr P₀ τ x := by rw [u1Expr]

/-- Second log-likelihood derivative kernel `f₂` (`eq:f2`). -/
def f2Expr {d : ℕ} (τ : ℝ) (x u0 u1 x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(τ⁻¹ ^ 3) * ‖(√(1 - τ))⁻¹ • x - x₀‖ ^ 2 -
    ⟪(√(1 - τ))⁻¹ • x - x₀, τ⁻¹ ^ 2 • u0 - ((1 - τ) / (2 * τ)) • u1⟫ -
    ((1 - τ) / (4 * τ)) * ‖u0‖ ^ 2

/-- Unfolding formula for `f2Expr`. -/
theorem f2Expr_def {d : ℕ} (τ : ℝ) (x u0 u1 x₀ : EuclideanSpace ℝ (Fin d)) :
    f2Expr τ x u0 u1 x₀ = -(τ⁻¹ ^ 3) * ‖(√(1 - τ))⁻¹ • x - x₀‖ ^ 2 -
      ⟪(√(1 - τ))⁻¹ • x - x₀, τ⁻¹ ^ 2 • u0 - ((1 - τ) / (2 * τ)) • u1⟫ -
      ((1 - τ) / (4 * τ)) * ‖u0‖ ^ 2 := by rw [f2Expr]

/-- Posterior expectation `g₂(τ, x) = E[f₂ + f₁² | X̃_τ = x]` (`eq:g2`). -/
def g2Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x₀, (f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ +
    f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2) ∂(posterior P₀ τ x)

/-- Unfolding formula for `g2Expr`. -/
theorem g2Expr_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    g2Expr P₀ τ x = ∫ x₀, (f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ +
      f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2) ∂(posterior P₀ τ x) := by rw [g2Expr]

/-- Second-order weighted posterior residual `h₂(τ, x)` (`eq:h2`). -/
def h2Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ x₀, (f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ +
    f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2) • ((√(1 - τ))⁻¹ • x - x₀) ∂(posterior P₀ τ x)

/-- Unfolding formula for `h2Expr`. -/
theorem h2Expr_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    h2Expr P₀ τ x = ∫ x₀, (f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ +
      f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2) • ((√(1 - τ))⁻¹ • x - x₀) ∂(posterior P₀ τ x) := by
  rw [h2Expr]

/-- Exact second time derivative expression `u₂(τ, x)` (with corrected `+ 2 g₁² h₀` term). -/
def u2Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * τ * (1 - τ))⁻¹ • u1Expr P₀ τ x +
    ((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • u0Expr P₀ τ x -
    (τ * (1 - τ))⁻¹ • (h2Expr P₀ τ x - (2 * g1Expr P₀ τ x) • h1Expr P₀ τ x -
      g2Expr P₀ τ x • h0Expr P₀ τ x + (2 * (g1Expr P₀ τ x) ^ 2) • h0Expr P₀ τ x) -
    (2 * (2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) •
      (h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x) -
    (2 * (3 * τ ^ 2 - 3 * τ + 1) / (τ ^ 3 * (1 - τ) ^ 3)) • h0Expr P₀ τ x

/-- Unfolding formula for `u2Expr`. -/
theorem u2Expr_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    u2Expr P₀ τ x = (2 * τ * (1 - τ))⁻¹ • u1Expr P₀ τ x +
      ((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • u0Expr P₀ τ x -
      (τ * (1 - τ))⁻¹ • (h2Expr P₀ τ x - (2 * g1Expr P₀ τ x) • h1Expr P₀ τ x -
        g2Expr P₀ τ x • h0Expr P₀ τ x + (2 * (g1Expr P₀ τ x) ^ 2) • h0Expr P₀ τ x) -
      (2 * (2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) •
        (h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x) -
      (2 * (3 * τ ^ 2 - 3 * τ + 1) / (τ ^ 3 * (1 - τ) ^ 3)) • h0Expr P₀ τ x := by rw [u2Expr]

/-- Equivalent form of `f1Expr` in terms of `x - √(1 - τ) • x₀` and `tildeScore`. -/
theorem f1Expr_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x x₀ : EuclideanSpace ℝ (Fin d)) :
    f1Expr τ x (u0Expr P₀ τ x) x₀ =
      (2 * τ ^ 2 * (1 - τ))⁻¹ * ‖x - √(1 - τ) • x₀‖ ^ 2 +
      (2 * τ * (1 - τ))⁻¹ * ⟪x - √(1 - τ) • x₀, tildeScore P₀ τ x⟫ := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2; have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  have hrp : (√(1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) = (1 - τ)⁻¹ ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1τ.le, ← Real.rpow_add h1τ,
      show -(1 / 2 : ℝ) + -(3 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1τ.le,
      Real.rpow_natCast, inv_pow]
  rw [f1Expr_def, u0Expr_def, show (√(1 - τ))⁻¹ • x - x₀ = (√(1 - τ))⁻¹ • (x - √(1 - τ) • x₀)
    by rw [smul_sub, smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul], norm_smul, norm_inv,
    Real.norm_of_nonneg hs1τ.le, mul_pow,
    show (√(1 - τ))⁻¹ ^ 2 = (1 - τ)⁻¹ by rw [sq, ← mul_inv, Real.mul_self_sqrt h1τ.le],
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    show ((1 - τ) / τ) * ((√(1 - τ))⁻¹ * ((1 - τ) ^ (-(3 : ℝ) / 2) *
      ⟪x - √(1 - τ) • x₀, tildeScore P₀ τ x⟫)) = ((1 - τ) / τ) *
      ((√(1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2)) * ⟪x - √(1 - τ) • x₀, tildeScore P₀ τ x⟫
    by ring, hrp]
  field_simp [hτ.1.ne', h1τ.ne']

/-- Equivalent form of `f2Expr` in terms of `x - √(1 - τ) • x₀`, `tildeScore`, and `u1Expr`. -/
theorem f2Expr_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x x₀ : EuclideanSpace ℝ (Fin d)) :
    f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ =
      -(τ ^ 3 * (1 - τ))⁻¹ * ‖x - √(1 - τ) • x₀‖ ^ 2 -
      (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ⟪x - √(1 - τ) • x₀, tildeScore P₀ τ x⟫ +
      (√(1 - τ) / (2 * τ)) * ⟪x - √(1 - τ) • x₀, u1Expr P₀ τ x⟫ -
      (4 * τ * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ ^ 2 := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2; have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  have hrp : (√(1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) = (1 - τ)⁻¹ ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1τ.le, ← Real.rpow_add h1τ,
      show -(1 / 2 : ℝ) + -(3 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1τ.le,
      Real.rpow_natCast, inv_pow]
  have hrp2 : ((1 - τ) ^ (-(3 : ℝ) / 2)) ^ 2 = (1 - τ)⁻¹ ^ 3 := by
    rw [sq, ← Real.rpow_add h1τ, show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg h1τ.le, Real.rpow_natCast, inv_pow]
  have hs_inv : (√(1 - τ))⁻¹ * ((1 - τ) / (2 * τ)) = √(1 - τ) / (2 * τ) := by
    calc (√(1 - τ))⁻¹ * ((1 - τ) / (2 * τ))
        = (√(1 - τ))⁻¹ * ((√(1 - τ) * √(1 - τ)) / (2 * τ)) := by rw [Real.mul_self_sqrt h1τ.le]
      _ = √(1 - τ) / (2 * τ) := by field_simp [hτ.1.ne', hs1τ.ne']
  rw [f2Expr_def, u0Expr_def, show (√(1 - τ))⁻¹ • x - x₀ = (√(1 - τ))⁻¹ • (x - √(1 - τ) • x₀)
    by rw [smul_sub, smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul], norm_smul, norm_inv,
    Real.norm_of_nonneg hs1τ.le, mul_pow,
    show (√(1 - τ))⁻¹ ^ 2 = (1 - τ)⁻¹ by rw [sq, ← mul_inv, Real.mul_self_sqrt h1τ.le],
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1τ.le _), mul_pow, hrp2,
    inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial,
    show (√(1 - τ))⁻¹ * (τ⁻¹ ^ 2 * ((1 - τ) ^ (-(3 : ℝ) / 2) *
      ⟪x - √(1 - τ) • x₀, tildeScore P₀ τ x⟫)) = τ⁻¹ ^ 2 *
      ((√(1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2)) * ⟪x - √(1 - τ) • x₀, tildeScore P₀ τ x⟫
      by ring, hrp, show (√(1 - τ))⁻¹ * ((1 - τ) / (2 * τ) *
      ⟪x - √(1 - τ) • x₀, u1Expr P₀ τ x⟫) = ((√(1 - τ))⁻¹ * ((1 - τ) / (2 * τ))) *
      ⟪x - √(1 - τ) • x₀, u1Expr P₀ τ x⟫ by ring, hs_inv]
  field_simp [hτ.1.ne', h1τ.ne']; ring

end Expressions

/-! ### 2. General differentiation and continuity along `probFlow` -/

section GeneralFlowCalculus

/-- Pointwise sum of integrable functions is integrable. -/
theorem integrable_fun_add {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν : Measure α} {f g : α → G} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun a ↦ f a + g a) ν := hf.add hg

/-- Elementary power bound `u^j ≤ 1 + u^m` for `0 ≤ u` and `j ≤ m`. -/
theorem pow_le_one_add_pow {u : ℝ} (hu : 0 ≤ u) {j m : ℕ} (hjm : j ≤ m) :
    u ^ j ≤ 1 + u ^ m := by
  rcases le_total u 1 with h | h
  · exact (pow_le_one₀ hu h).trans (le_add_of_nonneg_right (pow_nonneg hu m))
  · exact (pow_le_pow_right₀ h hjm).trans (le_add_of_nonneg_left zero_le_one)

/-- Product of polynomial growth envelopes is bounded by a single envelope. -/
theorem poly_prod_le {u C₁ C₂ : ℝ} (hu : 0 ≤ u) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hab : a + b ≤ m) :
    (C₁ * (1 + u ^ a)) * (C₂ * (1 + u ^ b)) ≤ 4 * C₁ * C₂ * (1 + u ^ m) := by
  have h1 := pow_le_one_add_pow hu ha; have h2 := pow_le_one_add_pow hu hb
  have h3 := pow_le_one_add_pow hu hab
  have hmul : (1 + u ^ a) * (1 + u ^ b) = 1 + u ^ a + u ^ b + u ^ (a + b) := by
    rw [pow_add]; ring
  nlinarith [pow_nonneg hu m, mul_nonneg hC₁ hC₂]

/-- Continuity of `r ↦ probFlow P₀ τ₀ r x` on `(0, 1)`. -/
theorem continuousOn_probFlow_Ioo {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ probFlow P₀ τ₀ r x) (Set.Ioo 0 1) :=
  fun _ hr ↦ (hasDerivAt_probFlow P₀ hτ₀ hr x).continuousAt.continuousWithinAt

/-- Continuity of `r ↦ (√(1 - r))⁻¹ • probFlow P₀ τ₀ r x` on `(0, 1)`. -/
theorem continuousOn_div_sqrt_probFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ (√(1 - r))⁻¹ • probFlow P₀ τ₀ r x) (Set.Ioo 0 1) :=
  fun _ hr ↦ (hasDerivAt_probFlow_div_sqrt P₀ hτ₀ hr x).continuousAt.continuousWithinAt

/-- Joint continuity of `(τ, x) ↦ tildeScore P₀ τ x` on `(0, 1) × E`. -/
theorem continuousOn_tildeScore_prod {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ tildeScore P₀ p.1 p.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
  let E := EuclideanSpace ℝ (Fin d); let e := continuousMultilinearCurryFin0 ℝ E E
  have hgrad : ContinuousOn (fun p : ℝ × E ↦ gradLogHeatConv P₀ p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (e.continuous.comp_continuousOn (continuousOn_iteratedFDeriv_gradLogHeatConv P₀ 0)).congr
      fun p _ ↦ by simp [e, iteratedFDeriv_zero_apply]
  have hs : ContinuousOn (fun p : ℝ × E ↦ (√(1 - p.1))⁻¹) (Set.Ioo 0 1 ×ˢ Set.univ) :=
    ((by fun_prop : Continuous fun p : ℝ × E ↦ √(1 - p.1)).continuousOn).inv₀
      fun p hp ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hp.1.2)).ne'
  have hht : ContinuousOn (fun p : ℝ × E ↦ heatTime p.1) (Set.Ioo 0 1 ×ˢ Set.univ) :=
    ((by fun_prop : Continuous fun p : ℝ × E ↦ p.1).continuousOn.div
      (by fun_prop : Continuous fun p : ℝ × E ↦ 2 * (1 - p.1)).continuousOn
      fun p hp ↦ by linarith [hp.1.2]).congr
      fun p _ ↦ by dsimp only [Pi.div_apply]; exact heatTime_def p.1
  exact (hs.smul (hgrad.comp (hht.prodMk (hs.smul continuousOn_snd))
    fun p hp ↦ ⟨heatTime_pos hp.1, Set.mem_univ _⟩)).congr
    fun p hp ↦ tildeScore_eq_gradLogHeatConv P₀ hp.1 p.2

/-- Continuity of `r ↦ u0Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem continuousOn_u0Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ u0Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  have hrpow : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 - p.1) ^ (-(3 : ℝ) / 2))
      (Set.Ioo 0 1 ×ˢ Set.univ) :=
    ((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ 1 - p.1).continuousOn
      ).rpow_const fun p hp ↦ Or.inl (sub_pos.mpr hp.1.2).ne'
  exact ((hrpow.smul (continuousOn_tildeScore_prod P₀)).congr
    fun p _ ↦ u0Expr_def P₀ p.1 p.2).comp
    (continuousOn_id.prodMk (continuousOn_probFlow_Ioo P₀ hτ₀ x))
    fun _ hr ↦ ⟨hr, Set.mem_univ _⟩

/-- Rescaled ODE velocity in terms of `u0Expr`. -/
theorem hasDerivAt_probFlow_div_sqrt_u0 {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ (√(1 - s))⁻¹ • probFlow P₀ τ₀ s x)
      (-(1 / 2 : ℝ) • u0Expr P₀ r (probFlow P₀ τ₀ r x)) r := by
  refine (hasDerivAt_probFlow_div_sqrt P₀ hτ₀ hr x).congr_deriv ?_
  rw [u0Expr_def, smul_smul]; congr 1
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (sub_pos.mpr hr.2).le]; ring

private lemma postWeight_eq_yStar {d : ℕ} {r : ℝ} (hr : r < 1)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    postWeight r x x₀ = Real.exp (-((1 - r) / (2 * r)) * ‖(√(1 - r))⁻¹ • x - x₀‖ ^ 2) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr; have hs1r : 0 < √(1 - r) := Real.sqrt_pos.mpr h1r
  rw [postWeight_def, show (√(1 - r))⁻¹ • x - x₀ = (√(1 - r))⁻¹ • (x - √(1 - r) • x₀) by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hs1r.ne', one_smul], norm_smul, norm_inv,
    Real.norm_of_nonneg hs1r.le, mul_pow,
    show (√(1 - r))⁻¹ ^ 2 = (1 - r)⁻¹ by rw [sq, ← mul_inv, Real.mul_self_sqrt h1r.le]]
  congr 1; field_simp [h1r.ne']

/-- Time derivative of `s ↦ postWeight s (probFlow P₀ τ₀ s x) x₀` along `probFlow`. -/
theorem hasDerivAt_postWeight_probFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ postWeight s (probFlow P₀ τ₀ s x) x₀)
      (postWeight r (probFlow P₀ τ₀ r x) x₀ *
        f1Expr r (probFlow P₀ τ₀ r x) (u0Expr P₀ r (probFlow P₀ τ₀ r x)) x₀) r := by
  let xStar : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ probFlow P₀ τ₀ s x
  let yStar : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (√(1 - s))⁻¹ • xStar s
  have hc : HasDerivAt (fun s ↦ -((1 - s) / (2 * s))) (2 * r ^ 2)⁻¹ r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(1 - s)) 1 r :=
      (((hasDerivAt_id' r).const_sub 1).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r :=
      (((hasDerivAt_id' r).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine ((h1.div h2 (mul_ne_zero two_ne_zero hr.1.ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [Pi.div_apply]; ring)).congr_deriv ?_
    field_simp [hr.1.ne']; ring
  have hy := (hasDerivAt_probFlow_div_sqrt_u0 P₀ hτ₀ hr x).sub_const x₀
  have hnorm : HasDerivAt (fun s ↦ ‖yStar s - x₀‖ ^ 2)
      (-⟪yStar r - x₀, u0Expr P₀ r (xStar r)⟫) r := by
    refine ((hy.inner ℝ hy).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq])).congr_deriv ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_comm (u0Expr P₀ r (xStar r))]; ring
  have hev : (fun s ↦ Real.exp (-((1 - s) / (2 * s)) * ‖yStar s - x₀‖ ^ 2)) =ᶠ[𝓝 r]
      fun s ↦ postWeight s (xStar s) x₀ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦
      (postWeight_eq_yStar hs.2 (xStar s) x₀).symm
  refine ((hc.mul hnorm).exp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [postWeight_eq_yStar hr.2, f1Expr_def]
  dsimp only [Pi.mul_apply, xStar, yStar]; ring

/-- Uniform bound on `postWeight` times a polynomial in the rescaled residual. -/
theorem postWeight_mul_one_add_pow_le {d : ℕ} {a b r C : ℝ} (ha : 0 < a) (hb : b < 1)
    (hr : r ∈ Set.Icc a b) (m : ℕ) (x x₀ : EuclideanSpace ℝ (Fin d)) :
    postWeight r x x₀ * (max C 0 * (1 + ‖(√(1 - r))⁻¹ • x - x₀‖ ^ m)) ≤
      max C 0 * (1 + (1 + (Nat.factorial m : ℝ) * (2 * (b / (1 - b))) ^ m)) := by
  have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have hb0 : 0 < b := lt_of_lt_of_le hr0 hr.2
  have hratio : (2 * (b / (1 - b)))⁻¹ ≤ (1 - r) / (2 * r) := by
    rw [show (2 * (b / (1 - b)))⁻¹ = (1 - b) / (2 * b) by field_simp [h1b.ne', hb0.ne'],
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hr.1, hr.2, sub_le_sub_left hr.2 1]
  have hexp : postWeight r x x₀ ≤
      Real.exp (-‖(√(1 - r))⁻¹ • x - x₀‖ ^ 2 / (2 * (b / (1 - b)))) := by
    rw [postWeight_eq_yStar (lt_of_le_of_lt hr.2 hb), Real.exp_le_exp, neg_div, neg_mul,
      neg_le_neg_iff, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hm : postWeight r x x₀ * ‖(√(1 - r))⁻¹ • x - x₀‖ ^ m ≤
      1 + (Nat.factorial m : ℝ) * (2 * (b / (1 - b))) ^ m := by
    refine (mul_le_mul_of_nonneg_right hexp (pow_nonneg (norm_nonneg _) m)).trans ?_
    rw [mul_comm]; exact norm_pow_mul_exp_neg_sq_le (div_pos hb0 h1b) m _
  rw [mul_left_comm, mul_add, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (postWeight_le_one hr0 _ _) hm) (le_max_right _ _)

/-- Polynomial growth bound on `|f1Expr r x u x₀|`. -/
theorem abs_f1Expr_le {d : ℕ} {a b r Cu : ℝ} (ha : 0 < a) (hb : b < 1)
    (hr : r ∈ Set.Icc a b) {x u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ Cu)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    |f1Expr r x u x₀| ≤ (1 / 2) * (a⁻¹ ^ 2 + max Cu 0 / a) *
      (1 + ‖(√(1 - r))⁻¹ • x - x₀‖ ^ 2) := by
  have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
  have h1r : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_lt hr.2 hb)
  have ht1 : |r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • x - x₀‖ ^ 2| ≤
      a⁻¹ ^ 2 * (1 + ‖(√(1 - r))⁻¹ • x - x₀‖ ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ ha hr.1) 2)
      (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)
  have ht2 : |(1 - r) / r * ⟪(√(1 - r))⁻¹ • x - x₀, u⟫| ≤
      (max Cu 0 / a) * (1 + ‖(√(1 - r))⁻¹ • x - x₀‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg h1r.le hr_pos.le)]
    calc (1 - r) / r * |⟪(√(1 - r))⁻¹ • x - x₀, u⟫|
        ≤ (1 / a) * (‖(√(1 - r))⁻¹ • x - x₀‖ * max Cu 0) :=
          mul_le_mul (div_le_div₀ (by positivity) (by linarith) ha hr.1)
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              (hu.trans (le_max_left _ _)) (norm_nonneg _))) (abs_nonneg _) (by positivity)
      _ = (max Cu 0 / a) * ‖(√(1 - r))⁻¹ • x - x₀‖ := by ring
      _ ≤ (max Cu 0 / a) * (1 + ‖(√(1 - r))⁻¹ • x - x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow (norm_nonneg ((√(1 - r))⁻¹ • x - x₀))
            (by omega : 1 ≤ 2) |>.trans_eq' (by rw [pow_one])) (by positivity)
  rw [f1Expr_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
    (by norm_num)).trans_eq (by ring)

/-- Integrability under the posterior for continuous functions with polynomial growth in
`y - x₀`. -/
theorem integrable_posterior_of_y_poly {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin d) → G} (hψ : Continuous ψ)
    {C : ℝ} {m : ℕ} (hbd : ∀ x₀, ‖ψ x₀‖ ≤ C * (1 + ‖(√(1 - r))⁻¹ • x - x₀‖ ^ m)) :
    Integrable ψ (posterior P₀ r x) := by
  have : IsProbabilityMeasure (posterior P₀ r x) := isProbabilityMeasure_posterior P₀ hr x
  have hs1r : 0 < √(1 - r) := Real.sqrt_pos.mpr (sub_pos.mpr hr.2)
  refine ((integrable_const C).add ((integrable_sub_smul_pow_posterior P₀ hr.1 x m).const_mul
    (C * (√(1 - r))⁻¹ ^ m))).mono' hψ.aestronglyMeasurable (ae_of_all _ fun x₀ ↦ ?_)
  have hsub : (√(1 - r))⁻¹ • x - x₀ = (√(1 - r))⁻¹ • (x - √(1 - r) • x₀) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hs1r.ne', one_smul]
  dsimp only [Pi.add_apply]
  refine (hbd x₀).trans_eq ?_; rw [hsub, norm_smul, norm_inv, Real.norm_of_nonneg hs1r.le, mul_pow]
  ring

private lemma hasDerivAt_postWeight_smul_integral {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ₀ r₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr₀ : r₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) {φ φ' : ℝ → EuclideanSpace ℝ (Fin d) → G}
    (hφ_cont : ∀ r ∈ Set.Ioo 0 1, Continuous (φ r))
    (hφ'_cont : ∀ r ∈ Set.Ioo 0 1, Continuous (φ' r))
    (hφ_diff : ∀ r ∈ Set.Ioo 0 1, ∀ x₀, HasDerivAt (fun s ↦ φ s x₀) (φ' r x₀) r)
    (hφ_bd : ∀ a b, 0 < a → a ≤ b → b < 1 → ∃ (C : ℝ) (m : ℕ),
      ∀ r ∈ Set.Icc a b, ∀ x₀,
        ‖φ r x₀‖ ≤ C * (1 + ‖(√(1 - r))⁻¹ • probFlow P₀ τ₀ r x - x₀‖ ^ m))
    (hφ'_bd : ∀ a b, 0 < a → a ≤ b → b < 1 → ∃ (C : ℝ) (m : ℕ),
      ∀ r ∈ Set.Icc a b, ∀ x₀,
        ‖φ' r x₀‖ ≤ C * (1 + ‖(√(1 - r))⁻¹ • probFlow P₀ τ₀ r x - x₀‖ ^ m)) :
    HasDerivAt (fun r ↦ ∫ x₀, postWeight r (probFlow P₀ τ₀ r x) x₀ • φ r x₀ ∂P₀)
      (∫ x₀, postWeight r₀ (probFlow P₀ τ₀ r₀ x) x₀ • (φ' r₀ x₀ +
        f1Expr r₀ (probFlow P₀ τ₀ r₀ x) (u0Expr P₀ r₀ (probFlow P₀ τ₀ r₀ x)) x₀ • φ r₀ x₀) ∂P₀)
      r₀ := by
  let xStar : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ probFlow P₀ τ₀ r x
  let yStar : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ (√(1 - r))⁻¹ • xStar r
  let u0 : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ u0Expr P₀ r (xStar r)
  set a := r₀ / 2; set b := (r₀ + 1) / 2
  have ha : 0 < a := half_pos hr₀.1
  have hb : b < 1 := by dsimp only [b]; linarith [hr₀.2]
  have hab : a ≤ b := by dsimp only [a, b]; linarith [hr₀.1, hr₀.2]
  have hr₀_ioo : r₀ ∈ Set.Ioo a b := ⟨by dsimp only [a]; linarith [hr₀.1],
    by dsimp only [b]; linarith [hr₀.2]⟩
  have hsub_ioo : Set.Icc a b ⊆ Set.Ioo 0 1 := fun r hr ↦
    ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hb⟩
  obtain ⟨C₀, m₀, hbd₀⟩ := hφ_bd a b ha hab hb
  obtain ⟨C₁, m₁, hbd₁⟩ := hφ'_bd a b ha hab hb
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_u0Flow P₀ hτ₀ x).mono hsub_ioo)
  set Cf1 : ℝ := (1 / 2) * (a⁻¹ ^ 2 + max Cu 0 / a)
  set M := max m₁ (m₀ + 2); set K₀ := max C₀ 0; set K₁ := max C₁ 0
  set Ctot : ℝ := 2 * K₁ + 4 * Cf1 * K₀; set τeff : ℝ := b / (1 - b)
  set B : ℝ := Ctot * (1 + (1 + (Nat.factorial M : ℝ) * (2 * τeff) ^ M))
  let F : ℝ → EuclideanSpace ℝ (Fin d) → G := fun r x₀ ↦ postWeight r (xStar r) x₀ • φ r x₀
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → G := fun r x₀ ↦ postWeight r (xStar r) x₀ •
    (φ' r x₀ + f1Expr r (xStar r) (u0 r) x₀ • φ r x₀)
  have hF_meas : ∀ r ∈ Set.Ioo a b, AEStronglyMeasurable (F r) P₀ := fun r hr ↦
    ((continuous_postWeight_snd r (xStar r)).smul
      (hφ_cont r (hsub_ioo (Set.Ioo_subset_Icc_self hr)))).aestronglyMeasurable
  have hF_int : Integrable (F r₀) P₀ := Integrable.of_bound (hF_meas r₀ hr₀_ioo)
    (K₀ * (1 + (1 + (Nat.factorial m₀ : ℝ) * (2 * τeff) ^ m₀))) (ae_of_all _ fun x₀ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (postWeight_pos r₀ (xStar r₀) x₀).le]
      exact (mul_le_mul_of_nonneg_left ((hbd₀ r₀ (Set.Ioo_subset_Icc_self hr₀_ioo) x₀).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        (postWeight_pos r₀ (xStar r₀) x₀).le).trans (postWeight_mul_one_add_pow_le ha hb
        (Set.Ioo_subset_Icc_self hr₀_ioo) m₀ (xStar r₀) x₀))
  have hF'_meas : AEStronglyMeasurable (F' r₀) P₀ :=
    ((continuous_postWeight_snd r₀ (xStar r₀)).smul ((hφ'_cont r₀ hr₀).add
      (((by simp only [f1Expr_def]; fun_prop : Continuous fun x₀ ↦
        f1Expr r₀ (xStar r₀) (u0 r₀) x₀).smul (hφ_cont r₀ hr₀))))).aestronglyMeasurable
  have hF'_bd : ∀ x₀, ∀ r ∈ Set.Ioo a b, ‖F' r x₀‖ ≤ B := fun x₀ r hr ↦ by
    have hr_icc := Set.Ioo_subset_Icc_self hr
    have hp1 : ‖φ' r x₀‖ ≤ 2 * K₁ * (1 + ‖yStar r - x₀‖ ^ M) :=
      ((hbd₁ r hr_icc x₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity))).trans (by
        have h1 : ‖yStar r - x₀‖ ^ m₁ ≤ 1 + ‖yStar r - x₀‖ ^ M :=
          pow_le_one_add_pow (norm_nonneg _) (le_max_left _ _)
        nlinarith [le_max_right C₁ 0, pow_nonneg (norm_nonneg (yStar r - x₀)) M])
    have hp2 : |f1Expr r (xStar r) (u0 r) x₀| * ‖φ r x₀‖ ≤
        (4 * Cf1 * K₀) * (1 + ‖yStar r - x₀‖ ^ M) :=
      (mul_le_mul (abs_f1Expr_le ha hb hr_icc (hCu r hr_icc) x₀)
        ((hbd₀ r hr_icc x₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        (norm_nonneg _) (by positivity)).trans
        ((poly_prod_le (norm_nonneg (yStar r - x₀)) (by positivity) (le_max_right _ _)
          (by omega : 2 ≤ M) (by omega : m₀ ≤ M) (by omega : 2 + m₀ ≤ M)).trans_eq (by ring))
    have hpt : ‖φ' r x₀ + f1Expr r (xStar r) (u0 r) x₀ • φ r x₀‖ ≤
        Ctot * (1 + ‖yStar r - x₀‖ ^ M) := by
      refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
      exact (add_le_add hp1 hp2).trans_eq (by simp only [Ctot]; ring)
    rw [norm_smul, Real.norm_of_nonneg (postWeight_pos r (xStar r) x₀).le]
    exact (mul_le_mul_of_nonneg_left hpt (postWeight_pos r (xStar r) x₀).le).trans (by
      simpa [max_eq_left (show 0 ≤ Ctot by positivity)] using
        postWeight_mul_one_add_pow_le (C := Ctot) ha hb hr_icc M (xStar r) x₀)
  have hF_diff : ∀ x₀, ∀ r ∈ Set.Ioo a b, HasDerivAt (fun s ↦ F s x₀) (F' r x₀) r := by
    intro x₀ r hr; have hr01 := hsub_ioo (Set.Ioo_subset_Icc_self hr)
    refine ((hasDerivAt_postWeight_probFlow P₀ hτ₀ hr01 x x₀).smul
      (hφ_diff r hr01 x₀)).congr_deriv ?_
    dsimp only [F']; rw [smul_add, smul_smul, add_comm]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hr₀_ioo)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr₀_ioo) hF_meas) hF_int hF'_meas
    (ae_of_all _ hF'_bd) (integrable_const B) (ae_of_all _ hF_diff)).2

/-- Time derivative of `r ↦ ∫ x₀, postWeight r (probFlow P₀ τ₀ r x) x₀ ∂P₀`. -/
theorem hasDerivAt_integral_postWeight_probFlow {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ₀ r₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr₀ : r₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ ∫ x₀, postWeight r (probFlow P₀ τ₀ r x) x₀ ∂P₀)
      ((∫ x₀, postWeight r₀ (probFlow P₀ τ₀ r₀ x) x₀ ∂P₀) *
        g1Expr P₀ r₀ (probFlow P₀ τ₀ r₀ x)) r₀ := by
  have hd := hasDerivAt_postWeight_smul_integral P₀ hτ₀ hr₀ x (φ := fun _ _ ↦ (1 : ℝ))
    (φ' := fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ continuous_const) (fun _ _ ↦ continuous_const)
    (fun _ _ _ ↦ hasDerivAt_const _ _) (fun _ _ _ _ _ ↦ ⟨1, 0, fun _ _ _ ↦ by norm_num⟩)
    (fun _ _ _ _ _ ↦ ⟨0, 0, fun _ _ _ ↦ by norm_num⟩)
  simp only [smul_eq_mul, mul_one, zero_add] at hd
  refine hd.congr_deriv ?_
  rw [g1Expr_def, integral_posterior_eq P₀ hr₀.1 (probFlow P₀ τ₀ r₀ x), smul_eq_mul]
  simp_rw [smul_eq_mul]
  rw [mul_inv_cancel_left₀ (integral_postWeight_pos P₀ hr₀.1 _).ne']

/-- Continuity on `(0, 1)` of a polynomially bounded posterior expectation along `probFlow`. -/
theorem continuousOn_posterior_probFlow {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d))
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → G}
    (hφ_cont : ∀ r ∈ Set.Ioo 0 1, Continuous (φ r))
    (hφ_r : ∀ x₀, ContinuousOn (fun r ↦ φ r x₀) (Set.Ioo 0 1))
    (hφ_bd : ∀ a b, 0 < a → a ≤ b → b < 1 → ∃ (C : ℝ) (m : ℕ),
      ∀ r ∈ Set.Icc a b, ∀ x₀,
        ‖φ r x₀‖ ≤ C * (1 + ‖(√(1 - r))⁻¹ • probFlow P₀ τ₀ r x - x₀‖ ^ m)) :
    ContinuousOn (fun r ↦ ∫ x₀, φ r x₀ ∂(posterior P₀ r (probFlow P₀ τ₀ r x))) (Set.Ioo 0 1) := by
  let xStar : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ probFlow P₀ τ₀ r x
  have hx_cont := continuousOn_probFlow_Ioo P₀ hτ₀ x
  have hZ_cont : ContinuousOn (fun r ↦ ∫ x₀, postWeight r (xStar r) x₀ ∂P₀) (Set.Ioo 0 1) :=
    fun _ hr ↦ (hasDerivAt_integral_postWeight_probFlow P₀ hτ₀ hr x).continuousAt.continuousWithinAt
  intro r₀ hr₀
  set a := r₀ / 2; set b := (r₀ + 1) / 2
  have ha : 0 < a := half_pos hr₀.1
  have hb : b < 1 := by dsimp only [b]; linarith [hr₀.2]
  have hab : a ≤ b := by dsimp only [a, b]; linarith [hr₀.1, hr₀.2]
  have hsub_ioo : Set.Icc a b ⊆ Set.Ioo 0 1 := fun r hr ↦
    ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hb⟩
  obtain ⟨C, m, hbd⟩ := hφ_bd a b ha hab hb
  set B : ℝ := max C 0 * (1 + (1 + (Nat.factorial m : ℝ) * (2 * (b / (1 - b))) ^ m))
  have hN_icc : ContinuousOn (fun r ↦ ∫ x₀, postWeight r (xStar r) x₀ • φ r x₀ ∂P₀)
      (Set.Icc a b) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ B) (fun r hr ↦
      ((continuous_postWeight_snd r (xStar r)).smul
        (hφ_cont r (hsub_ioo hr))).aestronglyMeasurable) (fun r hr ↦ ae_of_all _ fun x₀ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (postWeight_pos r (xStar r) x₀).le]
      exact (mul_le_mul_of_nonneg_left ((hbd r hr x₀).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity))) (postWeight_pos r (xStar r) x₀).le).trans
        (postWeight_mul_one_add_pow_le ha hb hr m (xStar r) x₀))
      (integrable_const B) (ae_of_all _ fun x₀ ↦ ?_)
    have hw : ContinuousOn (fun r ↦ postWeight r (xStar r) x₀) (Set.Icc a b) :=
      (Real.continuous_exp.comp_continuousOn ((((((hx_cont.mono hsub_ioo).sub
        (((by fun_prop : Continuous fun r : ℝ ↦ √(1 - r)).continuousOn).smul
          (by fun_prop : Continuous fun _ : ℝ ↦ x₀).continuousOn)).norm).pow 2).neg).div
        (by fun_prop : Continuous fun r : ℝ ↦ 2 * r).continuousOn fun r hr ↦
          by linarith [lt_of_lt_of_le ha hr.1])).congr
        fun r _ ↦ by dsimp only [Function.comp_def]; rw [postWeight_def]; rfl
    exact hw.smul ((hφ_r x₀).mono hsub_ioo)
  have hN_r₀ : ContinuousAt (fun r ↦ ∫ x₀, postWeight r (xStar r) x₀ • φ r x₀ ∂P₀) r₀ :=
    hN_icc.continuousAt (Icc_mem_nhds (by dsimp only [a]; linarith [hr₀.1])
      (by dsimp only [b]; linarith [hr₀.2]))
  exact (((hZ_cont r₀ hr₀).inv₀ (integral_postWeight_pos P₀ hr₀.1 (xStar r₀)).ne').smul
    hN_r₀.continuousWithinAt).congr (fun r hr ↦ integral_posterior_eq P₀ hr.1 (xStar r) (φ r))
    (integral_posterior_eq P₀ hr₀.1 (xStar r₀) (φ r₀))

/-- Differentiation of a polynomially bounded posterior expectation along `probFlow`. -/
theorem hasDerivAt_posterior_probFlow {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ₀ r₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr₀ : r₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) {φ φ' : ℝ → EuclideanSpace ℝ (Fin d) → G}
    (hφ_cont : ∀ r ∈ Set.Ioo 0 1, Continuous (φ r))
    (hφ'_cont : ∀ r ∈ Set.Ioo 0 1, Continuous (φ' r))
    (hφ_diff : ∀ r ∈ Set.Ioo 0 1, ∀ x₀, HasDerivAt (fun s ↦ φ s x₀) (φ' r x₀) r)
    (hφ_bd : ∀ a b, 0 < a → a ≤ b → b < 1 → ∃ (C : ℝ) (m : ℕ),
      ∀ r ∈ Set.Icc a b, ∀ x₀,
        ‖φ r x₀‖ ≤ C * (1 + ‖(√(1 - r))⁻¹ • probFlow P₀ τ₀ r x - x₀‖ ^ m))
    (hφ'_bd : ∀ a b, 0 < a → a ≤ b → b < 1 → ∃ (C : ℝ) (m : ℕ),
      ∀ r ∈ Set.Icc a b, ∀ x₀,
        ‖φ' r x₀‖ ≤ C * (1 + ‖(√(1 - r))⁻¹ • probFlow P₀ τ₀ r x - x₀‖ ^ m)) :
    HasDerivAt (fun r ↦ ∫ x₀, φ r x₀ ∂(posterior P₀ r (probFlow P₀ τ₀ r x)))
      (∫ x₀, (φ' r₀ x₀ + (f1Expr r₀ (probFlow P₀ τ₀ r₀ x)
        (u0Expr P₀ r₀ (probFlow P₀ τ₀ r₀ x)) x₀ - g1Expr P₀ r₀ (probFlow P₀ τ₀ r₀ x)) •
          φ r₀ x₀) ∂(posterior P₀ r₀ (probFlow P₀ τ₀ r₀ x))) r₀ := by
  let xStar : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ probFlow P₀ τ₀ r x
  let Z : ℝ → ℝ := fun r ↦ ∫ x₀, postWeight r (xStar r) x₀ ∂P₀
  let N : ℝ → G := fun r ↦ ∫ x₀, postWeight r (xStar r) x₀ • φ r x₀ ∂P₀
  have hZpos : 0 < Z r₀ := integral_postWeight_pos P₀ hr₀.1 (xStar r₀)
  have hprod := ((hasDerivAt_integral_postWeight_probFlow P₀ hτ₀ hr₀ x).inv hZpos.ne').smul
    (hasDerivAt_postWeight_smul_integral P₀ hτ₀ hr₀ x hφ_cont hφ'_cont hφ_diff hφ_bd hφ'_bd)
  have hev : (fun r ↦ ∫ x₀, φ r x₀ ∂(posterior P₀ r (xStar r))) =ᶠ[𝓝 r₀]
      fun r ↦ (Z r)⁻¹ • N r :=
    Filter.eventually_of_mem (Ioo_mem_nhds hr₀.1 hr₀.2) fun r hr ↦
      integral_posterior_eq P₀ hr.1 (xStar r) (φ r)
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  obtain ⟨C₀, m₀, hbd₀⟩ := hφ_bd r₀ r₀ hr₀.1 le_rfl hr₀.2
  obtain ⟨C₁, m₁, hbd₁⟩ := hφ'_bd r₀ r₀ hr₀.1 le_rfl hr₀.2
  have hφ_int := integrable_posterior_of_y_poly P₀ hr₀ (xStar r₀) (hφ_cont r₀ hr₀)
    (hbd₀ r₀ ⟨le_rfl, le_rfl⟩)
  have hφ'_int := integrable_posterior_of_y_poly P₀ hr₀ (xStar r₀) (hφ'_cont r₀ hr₀)
    (hbd₁ r₀ ⟨le_rfl, le_rfl⟩)
  set Cf1 : ℝ := (1 / 2) * (r₀⁻¹ ^ 2 + max ‖u0Expr P₀ r₀ (xStar r₀)‖ 0 / r₀)
  have hCf1 : 0 ≤ Cf1 := by dsimp only [Cf1]; have := hr₀.1; positivity
  have hf1φ_int : Integrable (fun x₀ ↦ f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ •
      φ r₀ x₀) (posterior P₀ r₀ (xStar r₀)) := by
    refine integrable_posterior_of_y_poly P₀ hr₀ (xStar r₀)
      ((by simp only [f1Expr_def]; fun_prop : Continuous fun x₀ ↦
        f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀).smul (hφ_cont r₀ hr₀))
      (C := 4 * Cf1 * max C₀ 0) (m := m₀ + 2) fun x₀ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_f1Expr_le hr₀.1 hr₀.2 ⟨le_rfl, le_rfl⟩ le_rfl x₀)
      ((hbd₀ r₀ ⟨le_rfl, le_rfl⟩ x₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity))) (norm_nonneg _) (by positivity)).trans
      (poly_prod_le (norm_nonneg _) hCf1 (le_max_right _ _) (by omega : 2 ≤ m₀ + 2)
        (by omega : m₀ ≤ m₀ + 2) (by omega : 2 + m₀ ≤ m₀ + 2))
  set g1 := g1Expr P₀ r₀ (xStar r₀)
  have hZ_eq : (Z r₀)⁻¹ • (∫ x₀, postWeight r₀ (xStar r₀) x₀ •
      (φ' r₀ x₀ + f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ • φ r₀ x₀) ∂P₀) +
      (-(Z r₀ * g1) / Z r₀ ^ 2) • N r₀ =
      (Z r₀)⁻¹ • (∫ x₀, postWeight r₀ (xStar r₀) x₀ •
        (φ' r₀ x₀ + f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ • φ r₀ x₀) ∂P₀) +
      (-g1) • ((Z r₀)⁻¹ • N r₀) := by
    congr 1; rw [smul_smul]; congr 1; field_simp [hZpos.ne']
  change (Z r₀)⁻¹ • (∫ x₀, postWeight r₀ (xStar r₀) x₀ •
      (φ' r₀ x₀ + f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ • φ r₀ x₀) ∂P₀) +
      (-(Z r₀ * g1) / Z r₀ ^ 2) • N r₀ = _
  have hneg : Integrable (fun x₀ ↦ (-g1) • φ r₀ x₀) (posterior P₀ r₀ (xStar r₀)) :=
    hφ_int.smul (-g1)
  have hrhs_int : (∫ x₀, (φ' r₀ x₀ + (f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ -
      g1Expr P₀ r₀ (xStar r₀)) • φ r₀ x₀) ∂(posterior P₀ r₀ (xStar r₀))) =
      (∫ x₀, φ' r₀ x₀ ∂(posterior P₀ r₀ (xStar r₀))) +
      (∫ x₀, f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ • φ r₀ x₀
        ∂(posterior P₀ r₀ (xStar r₀))) +
      (∫ x₀, (-g1) • φ r₀ x₀ ∂(posterior P₀ r₀ (xStar r₀))) := by
    change (∫ x₀, (φ' r₀ x₀ + (f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ - g1) •
      φ r₀ x₀) ∂(posterior P₀ r₀ (xStar r₀))) = _
    rw [show (fun x₀ ↦ φ' r₀ x₀ + (f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ - g1) •
        φ r₀ x₀) = fun x₀ ↦ (φ' r₀ x₀ + f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ •
        φ r₀ x₀) + (-g1) • φ r₀ x₀ from funext fun x₀ ↦ by rw [sub_eq_add_neg, add_smul]; abel,
      integral_add (integrable_fun_add hφ'_int hf1φ_int) hneg, integral_add hφ'_int hf1φ_int]
  change _ = ∫ x₀, (φ' r₀ x₀ + (f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ -
      g1Expr P₀ r₀ (xStar r₀)) • φ r₀ x₀) ∂(posterior P₀ r₀ (xStar r₀))
  have h1 := integral_posterior_eq P₀ hr₀.1 (xStar r₀) (φ r₀)
  have h2 := integral_posterior_eq P₀ hr₀.1 (xStar r₀)
    (fun x₀ ↦ φ' r₀ x₀ + f1Expr r₀ (xStar r₀) (u0Expr P₀ r₀ (xStar r₀)) x₀ • φ r₀ x₀)
  rw [hZ_eq, ← h1, ← h2, ← integral_smul, integral_add hφ'_int hf1φ_int, hrhs_int]

end GeneralFlowCalculus

end

end Papers.arxiv_2410_23285
