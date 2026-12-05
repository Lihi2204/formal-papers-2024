module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, Arjen Doelman, Peter van
   Heijster, Daniel Levy, Philip Maini, Erin Okey, Paige Yeung, "Deformations of acid-mediated
   invasive tumors in a model with Allee effect", arXiv:2408.16172,
   https://arxiv.org/abs/2408.16172. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.PDE.SingularReactionDiffusion.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified Gatenby-Gawlinski Reaction-Diffusion Model, Steady States, and Linear Stability

This module formalizes the modified Gatenby-Gawlinski reaction-diffusion system with Allee
effect, its homogeneous steady states, and the Fourier-linearized stability analysis of those
steady states.

## Main declarations

- `reactionF`, `reactionG`, `reactionH`: reaction terms of the three-component PDE.
- `SatisfiesGGPDE`: classical two-dimensional reaction-diffusion PDE system on `ℝ × ℝ × ℝ`.
- `steadyDisc`, `vEquilPlus`, `vEquilMinus`: discriminant and nontrivial tumor-density roots.
- `steadyStateP1`, `steadyStateP2`, `steadyStateP3Plus`, `steadyStateP3Minus`,
  `steadyStateP4Plus`, `steadyStateP4Minus`: homogeneous equilibria and full characterization.
- `steadyLinearMatrix`, `steadyReducedBlock`: Fourier-linearized stability matrices.
- `isHurwitzStable_P2`, `not_isHurwitzStable_P1`, `not_isHurwitzStable_P3Minus_zero`,
  `not_isHurwitzStable_P4Minus_zero`, `isHurwitzStable_P3Plus_of_benign`,
  `isHurwitzStable_P4Plus_of_malignant`: stability and instability results for steady states.

## Source correspondence

- `main.tex` (`arXiv:2408.16172`, Section 1, equations
  `\eqref{eq:GG}`--`\eqref{Vplusmin}`; Section 3.1, `\eqref{eq:FGHdef}`; Appendix
  `\ref{app:steadystates}`).

## Formalization Notes

- Appendix `\ref{app:steadystates}` and Section 1 assert stability of `P_3^+` (when
  `δ₁ V⁺ < 1`) and `P_4^+` (when `δ₁ V⁺ > 1`) without restricting `δ₂`. In fact `G_v < 0`
  holds at `V⁺` if and only if `δ₂ < ρ (1 - a)^2 / (2 (1 + a))`; we prove stability under the
  sharp condition `δ₂ ≤ ρ (1 - a)^2 / (2 (1 + a))`, and commit a concrete counterexample in
  `Errata.lean`.
-/

namespace Papers.arxiv_2408_16172

open Matrix Polynomial

@[expose] public section

/-! ### 1. Reaction Nonlinearities and Partial Derivatives -/

section ReactionTerms

/-- Normal-cell reaction term `F(U, W) = U (1 - U) - δ₁ U W`. -/
def reactionF (δ₁ U W : ℝ) : ℝ := U * (1 - U) - δ₁ * U * W

theorem reactionF_def (δ₁ : ℝ) : reactionF δ₁ = fun U W ↦ U * (1 - U) - δ₁ * U * W := rfl

@[simp, grind =]
theorem reactionF_apply (δ₁ U W : ℝ) : reactionF δ₁ U W = U * (1 - U) - δ₁ * U * W := rfl

/-- Partial derivative `∂_U F(U, W) = 1 - 2U - δ₁ W`. -/
def reactionFu (δ₁ U W : ℝ) : ℝ := 1 - 2 * U - δ₁ * W

theorem reactionFu_def (δ₁ : ℝ) : reactionFu δ₁ = fun U W ↦ 1 - 2 * U - δ₁ * W := rfl

@[simp, grind =]
theorem reactionFu_apply (δ₁ U W : ℝ) : reactionFu δ₁ U W = 1 - 2 * U - δ₁ * W := rfl

/-- Partial derivative `∂_W F(U, W) = -δ₁ U`. -/
def reactionFw (δ₁ U : ℝ) : ℝ := -(δ₁ * U)

theorem reactionFw_def (δ₁ : ℝ) : reactionFw δ₁ = fun U ↦ -(δ₁ * U) := rfl

@[simp, grind =]
theorem reactionFw_apply (δ₁ U : ℝ) : reactionFw δ₁ U = -(δ₁ * U) := rfl

theorem hasDerivAt_reactionF_left (δ₁ U W : ℝ) :
    HasDerivAt (fun u ↦ reactionF δ₁ u W) (reactionFu δ₁ U W) U := by
  have h : (fun u ↦ reactionF δ₁ u W) = fun u ↦ (1 - δ₁ * W) * u - u ^ 2 := by
    ext u; simp only [reactionF_apply]; ring
  rw [h]
  exact (((hasDerivAt_id U).const_mul (1 - δ₁ * W)).sub (hasDerivAt_pow 2 U)).congr_deriv
    (by simp only [reactionFu_apply]; ring)

theorem hasDerivAt_reactionF_right (δ₁ U W : ℝ) :
    HasDerivAt (fun w ↦ reactionF δ₁ U w) (reactionFw δ₁ U) W := by
  have h : (fun w ↦ reactionF δ₁ U w) = fun w ↦ U * (1 - U) - (δ₁ * U) * w := by
    ext w; simp only [reactionF_apply]
  rw [h]
  exact ((hasDerivAt_const W (U * (1 - U))).sub ((hasDerivAt_id W).const_mul (δ₁ * U))).congr_deriv
    (by simp only [reactionFw_apply]; ring)

/-- Tumor-cell Allee reaction term `G(V, W) = ρ V (1 - V) (V - a) - δ₂ V W`. -/
def reactionG (a δ₂ ρ V W : ℝ) : ℝ := ρ * V * (1 - V) * (V - a) - δ₂ * V * W

theorem reactionG_def (a δ₂ ρ : ℝ) :
    reactionG a δ₂ ρ = fun V W ↦ ρ * V * (1 - V) * (V - a) - δ₂ * V * W := rfl

@[simp, grind =]
theorem reactionG_apply (a δ₂ ρ V W : ℝ) :
    reactionG a δ₂ ρ V W = ρ * V * (1 - V) * (V - a) - δ₂ * V * W := rfl

theorem reactionG_zero_acid (a ρ V W : ℝ) :
    reactionG a 0 ρ V W = ρ * ODE.alleeCubic a V := by
  simp only [reactionG_apply, ODE.alleeCubic_apply]; ring

/-- Partial derivative `∂_V G(V, W) = ρ (-3 V² + 2 (1 + a) V - a) - δ₂ W`. -/
def reactionGv (a δ₂ ρ V W : ℝ) : ℝ := ρ * (-3 * V ^ 2 + 2 * (1 + a) * V - a) - δ₂ * W

theorem reactionGv_def (a δ₂ ρ : ℝ) :
    reactionGv a δ₂ ρ = fun V W ↦ ρ * (-3 * V ^ 2 + 2 * (1 + a) * V - a) - δ₂ * W := rfl

@[simp, grind =]
theorem reactionGv_apply (a δ₂ ρ V W : ℝ) :
    reactionGv a δ₂ ρ V W = ρ * (-3 * V ^ 2 + 2 * (1 + a) * V - a) - δ₂ * W := rfl

/-- Partial derivative `∂_W G(V, W) = -δ₂ V`. -/
def reactionGw (δ₂ V : ℝ) : ℝ := -(δ₂ * V)

theorem reactionGw_def (δ₂ : ℝ) : reactionGw δ₂ = fun V ↦ -(δ₂ * V) := rfl

@[simp, grind =]
theorem reactionGw_apply (δ₂ V : ℝ) : reactionGw δ₂ V = -(δ₂ * V) := rfl

theorem hasDerivAt_reactionG_left (a δ₂ ρ V W : ℝ) :
    HasDerivAt (fun v ↦ reactionG a δ₂ ρ v W) (reactionGv a δ₂ ρ V W) V := by
  have h : (fun v ↦ reactionG a δ₂ ρ v W) =
      fun v ↦ -ρ * v ^ 3 + ρ * (1 + a) * v ^ 2 - (ρ * a + δ₂ * W) * v := by
    ext v; simp only [reactionG_apply]; ring
  rw [h]
  have h1 := (hasDerivAt_pow 3 V).const_mul (-ρ)
  have h2 := (hasDerivAt_pow 2 V).const_mul (ρ * (1 + a))
  have h3 := (hasDerivAt_id V).const_mul (ρ * a + δ₂ * W)
  exact ((h1.add h2).sub h3).congr_deriv (by simp only [reactionGv_apply]; ring)

theorem hasDerivAt_reactionG_right (a δ₂ ρ V W : ℝ) :
    HasDerivAt (fun w ↦ reactionG a δ₂ ρ V w) (reactionGw δ₂ V) W := by
  have h : (fun w ↦ reactionG a δ₂ ρ V w) =
      fun w ↦ ρ * V * (1 - V) * (V - a) - (δ₂ * V) * w := by
    ext w; simp only [reactionG_apply]
  rw [h]
  exact ((hasDerivAt_const W _).sub ((hasDerivAt_id W).const_mul (δ₂ * V))).congr_deriv
    (by simp only [reactionGw_apply]; ring)

/-- Acid production/decay reaction term `H(V, W) = δ₃ (V - W)`. -/
def reactionH (δ₃ V W : ℝ) : ℝ := δ₃ * (V - W)

theorem reactionH_def (δ₃ : ℝ) : reactionH δ₃ = fun V W ↦ δ₃ * (V - W) := rfl

@[simp, grind =]
theorem reactionH_apply (δ₃ V W : ℝ) : reactionH δ₃ V W = δ₃ * (V - W) := rfl

end ReactionTerms

/-! ### 2. Modified Gatenby-Gawlinski Reaction-Diffusion PDE System -/

section PDE

/-- Classical two-dimensional reaction-diffusion system `(U, V, W)` in physical coordinates
`(x, y, τ) ∈ ℝ × ℝ × ℝ`. Spatial derivatives use `PaperLib.PDE.planarPartialX`,
`PaperLib.PDE.planarPartialY`, and `PaperLib.PDE.planarLaplacian`. -/
def SatisfiesGGPDE (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (U V W : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ τ : ℝ,
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 τ) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2 τ) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ W p.1 p.2 τ)) ∧
  (∀ x y : ℝ,
    Differentiable ℝ (fun τ ↦ U x y τ) ∧
    Differentiable ℝ (fun τ ↦ V x y τ) ∧
    Differentiable ℝ (fun τ ↦ W x y τ)) ∧
  (∀ x y τ : ℝ,
    deriv (fun t ↦ U x y t) τ = reactionF δ₁ (U x y τ) (W x y τ) ∧
    deriv (fun t ↦ V x y t) τ =
      reactionG a δ₂ ρ (V x y τ) (W x y τ) +
      (PaperLib.PDE.planarPartialX
        (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
          PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) x y +
       PaperLib.PDE.planarPartialY
        (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
          PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) x y) ∧
    deriv (fun t ↦ W x y t) τ =
      reactionH δ₃ (V x y τ) (W x y τ) +
      (1 / ε ^ 2) * PaperLib.PDE.planarLaplacian (fun p : ℝ × ℝ ↦ W p.1 p.2 τ) (x, y))

theorem satisfiesGGPDE_def (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (U V W : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesGGPDE a κ δ₁ δ₂ δ₃ ρ ε U V W =
      ((∀ τ : ℝ,
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 τ) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2 τ) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ W p.1 p.2 τ)) ∧
      (∀ x y : ℝ,
        Differentiable ℝ (fun τ ↦ U x y τ) ∧
        Differentiable ℝ (fun τ ↦ V x y τ) ∧
        Differentiable ℝ (fun τ ↦ W x y τ)) ∧
      (∀ x y τ : ℝ,
        deriv (fun t ↦ U x y t) τ = reactionF δ₁ (U x y τ) (W x y τ) ∧
        deriv (fun t ↦ V x y t) τ =
          reactionG a δ₂ ρ (V x y τ) (W x y τ) +
          (PaperLib.PDE.planarPartialX
            (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
              PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) x y +
           PaperLib.PDE.planarPartialY
            (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
              PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) x y) ∧
        deriv (fun t ↦ W x y t) τ =
          reactionH δ₃ (V x y τ) (W x y τ) +
          (1 / ε ^ 2) *
            PaperLib.PDE.planarLaplacian (fun p : ℝ × ℝ ↦ W p.1 p.2 τ) (x, y))) := rfl

theorem const_satisfiesGGPDE_iff (a κ δ₁ δ₂ δ₃ ρ ε U₀ V₀ W₀ : ℝ) :
    SatisfiesGGPDE a κ δ₁ δ₂ δ₃ ρ ε
        (fun _ _ _ ↦ U₀) (fun _ _ _ ↦ V₀) (fun _ _ _ ↦ W₀) ↔
      reactionF δ₁ U₀ W₀ = 0 ∧ reactionG a δ₂ ρ V₀ W₀ = 0 ∧ reactionH δ₃ V₀ W₀ = 0 := by
  rw [satisfiesGGPDE_def]
  simp only [contDiff_const, differentiable_const, and_self,
    PaperLib.PDE.planarPartialX_const, mul_zero, PaperLib.PDE.planarPartialY_const,
    PaperLib.PDE.planarLaplacian_const, deriv_const', add_zero]
  exact ⟨fun ⟨_, _, h⟩ ↦ ⟨(h 0 0 0).1.symm, (h 0 0 0).2.1.symm, (h 0 0 0).2.2.symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ trivial,
      fun _ _ _ ↦ ⟨h1.symm, h2.symm, h3.symm⟩⟩⟩

end PDE

/-! ### 3. Homogeneous Steady States `P₁`, `P₂`, `P₃^±`, `P₄^±` -/

section SteadyStates

/-- Quadratic discriminant `(ρ (1 + a) - δ₂)² - 4 ρ² a` governing existence of `V^±`. -/
def steadyDisc (a δ₂ ρ : ℝ) : ℝ := (ρ * (1 + a) - δ₂) ^ 2 - 4 * ρ ^ 2 * a

theorem steadyDisc_def (a δ₂ ρ : ℝ) :
    steadyDisc a δ₂ ρ = (ρ * (1 + a) - δ₂) ^ 2 - 4 * ρ ^ 2 * a := rfl

@[simp, grind =]
theorem steadyDisc_apply (a δ₂ ρ : ℝ) :
    steadyDisc a δ₂ ρ = (ρ * (1 + a) - δ₂) ^ 2 - 4 * ρ ^ 2 * a := rfl

/-- Upper nontrivial tumor equilibrium value `V⁺`. -/
noncomputable def vEquilPlus (a δ₂ ρ : ℝ) : ℝ :=
  (ρ * (1 + a) - δ₂ + Real.sqrt (steadyDisc a δ₂ ρ)) / (2 * ρ)

theorem vEquilPlus_def (a δ₂ ρ : ℝ) :
    vEquilPlus a δ₂ ρ = (ρ * (1 + a) - δ₂ + Real.sqrt (steadyDisc a δ₂ ρ)) / (2 * ρ) := rfl

@[simp, grind =]
theorem vEquilPlus_apply (a δ₂ ρ : ℝ) :
    vEquilPlus a δ₂ ρ = (ρ * (1 + a) - δ₂ + Real.sqrt (steadyDisc a δ₂ ρ)) / (2 * ρ) := rfl

/-- Lower nontrivial tumor equilibrium value `V⁻`. -/
noncomputable def vEquilMinus (a δ₂ ρ : ℝ) : ℝ :=
  (ρ * (1 + a) - δ₂ - Real.sqrt (steadyDisc a δ₂ ρ)) / (2 * ρ)

theorem vEquilMinus_def (a δ₂ ρ : ℝ) :
    vEquilMinus a δ₂ ρ = (ρ * (1 + a) - δ₂ - Real.sqrt (steadyDisc a δ₂ ρ)) / (2 * ρ) := rfl

@[simp, grind =]
theorem vEquilMinus_apply (a δ₂ ρ : ℝ) :
    vEquilMinus a δ₂ ρ = (ρ * (1 + a) - δ₂ - Real.sqrt (steadyDisc a δ₂ ρ)) / (2 * ρ) := rfl

/-- Factorization of `steadyDisc` showing positivity when `δ₂ < ρ (1 - √a)²`. -/
theorem steadyDisc_eq_mul (a δ₂ ρ : ℝ) (ha : 0 ≤ a) :
    steadyDisc a δ₂ ρ =
      (ρ * (1 - Real.sqrt a) ^ 2 - δ₂) * (ρ * (1 + Real.sqrt a) ^ 2 - δ₂) := by
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  simp only [steadyDisc_apply]
  calc
    (ρ * (1 + a) - δ₂) ^ 2 - 4 * ρ ^ 2 * a
      = ρ ^ 2 * ((1 + Real.sqrt a ^ 2) ^ 2 - 4 * Real.sqrt a ^ 2) -
          2 * ρ * δ₂ * (1 + Real.sqrt a ^ 2) + δ₂ ^ 2 := by rw [hsq]; ring
    _ = ρ ^ 2 * (1 - Real.sqrt a) ^ 2 * (1 + Real.sqrt a) ^ 2 -
          ρ * δ₂ * ((1 - Real.sqrt a) ^ 2 + (1 + Real.sqrt a) ^ 2) + δ₂ ^ 2 := by ring
    _ = (ρ * (1 - Real.sqrt a) ^ 2 - δ₂) * (ρ * (1 + Real.sqrt a) ^ 2 - δ₂) := by ring

theorem steadyDisc_pos_of_lt {a δ₂ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : δ₂ < ρ * (1 - Real.sqrt a) ^ 2) : 0 < steadyDisc a δ₂ ρ := by
  rw [steadyDisc_eq_mul a δ₂ ρ ha.le]
  have h1 : 0 < ρ * (1 - Real.sqrt a) ^ 2 - δ₂ := sub_pos.mpr hδ₂
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h2 : (1 - Real.sqrt a) ^ 2 < (1 + Real.sqrt a) ^ 2 := by nlinarith
  have h3 : 0 < ρ * (1 + Real.sqrt a) ^ 2 - δ₂ := by nlinarith
  exact mul_pos h1 h3

theorem steadyDisc_nonneg_of_le {a δ₂ ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ)
    (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) : 0 ≤ steadyDisc a δ₂ ρ := by
  rw [steadyDisc_eq_mul a δ₂ ρ ha]
  have h1 : 0 ≤ ρ * (1 - Real.sqrt a) ^ 2 - δ₂ := sub_nonneg.mpr hδ₂
  have hsq : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have h2 : (1 - Real.sqrt a) ^ 2 ≤ (1 + Real.sqrt a) ^ 2 := by nlinarith
  have h3 : 0 ≤ ρ * (1 + Real.sqrt a) ^ 2 - δ₂ := by nlinarith
  exact mul_nonneg h1 h3

theorem sub_pos_of_le_threshold {a δ₂ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) : 0 < ρ * (1 + a) - δ₂ := by
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hdiff : ρ * (1 + a) - δ₂ ≥ 2 * ρ * Real.sqrt a := by
    nlinarith [hsq, hδ₂]
  nlinarith

theorem vEquilPlus_add_vEquilMinus {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0) :
    vEquilPlus a δ₂ ρ + vEquilMinus a δ₂ ρ = 1 + a - δ₂ / ρ := by
  simp only [vEquilPlus_apply, vEquilMinus_apply]
  field_simp [hρ]; ring

theorem vEquilPlus_mul_vEquilMinus {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    vEquilPlus a δ₂ ρ * vEquilMinus a δ₂ ρ = a := by
  have hsq : Real.sqrt (steadyDisc a δ₂ ρ) ^ 2 = steadyDisc a δ₂ ρ := Real.sq_sqrt hdisc
  simp only [vEquilPlus_apply, vEquilMinus_apply]
  calc
    (ρ * (1 + a) - δ₂ + Real.sqrt (steadyDisc a δ₂ ρ)) / (2 * ρ) *
        ((ρ * (1 + a) - δ₂ - Real.sqrt (steadyDisc a δ₂ ρ)) / (2 * ρ))
      = ((ρ * (1 + a) - δ₂) ^ 2 - Real.sqrt (steadyDisc a δ₂ ρ) ^ 2) / (4 * ρ ^ 2) := by ring
    _ = ((ρ * (1 + a) - δ₂) ^ 2 - ((ρ * (1 + a) - δ₂) ^ 2 - 4 * ρ ^ 2 * a)) /
          (4 * ρ ^ 2) := by rw [hsq, steadyDisc_apply]
    _ = a := by field_simp [hρ]; ring

theorem vEquilPlus_sq_eq {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0) (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    vEquilPlus a δ₂ ρ ^ 2 - (1 + a - δ₂ / ρ) * vEquilPlus a δ₂ ρ + a = 0 := by
  have hadd := vEquilPlus_add_vEquilMinus (a := a) (δ₂ := δ₂) hρ
  have hmul := vEquilPlus_mul_vEquilMinus (a := a) (δ₂ := δ₂) hρ hdisc
  linear_combination vEquilPlus a δ₂ ρ * hadd - hmul

theorem vEquilMinus_sq_eq {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0) (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    vEquilMinus a δ₂ ρ ^ 2 - (1 + a - δ₂ / ρ) * vEquilMinus a δ₂ ρ + a = 0 := by
  have hadd := vEquilPlus_add_vEquilMinus (a := a) (δ₂ := δ₂) hρ
  have hmul := vEquilPlus_mul_vEquilMinus (a := a) (δ₂ := δ₂) hρ hdisc
  linear_combination vEquilMinus a δ₂ ρ * hadd - hmul

theorem reactionG_vEquilPlus_eq_zero {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    reactionG a δ₂ ρ (vEquilPlus a δ₂ ρ) (vEquilPlus a δ₂ ρ) = 0 := by
  have hq := vEquilPlus_sq_eq (a := a) (δ₂ := δ₂) hρ hdisc
  simp only [reactionG_apply]
  have hlin : ρ * vEquilPlus a δ₂ ρ * (1 - vEquilPlus a δ₂ ρ) * (vEquilPlus a δ₂ ρ - a) -
      δ₂ * vEquilPlus a δ₂ ρ * vEquilPlus a δ₂ ρ =
      -ρ * vEquilPlus a δ₂ ρ *
        (vEquilPlus a δ₂ ρ ^ 2 - (1 + a - δ₂ / ρ) * vEquilPlus a δ₂ ρ + a) := by
    field_simp [hρ]; ring
  rw [hlin, hq]; ring

theorem reactionG_vEquilMinus_eq_zero {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    reactionG a δ₂ ρ (vEquilMinus a δ₂ ρ) (vEquilMinus a δ₂ ρ) = 0 := by
  have hq := vEquilMinus_sq_eq (a := a) (δ₂ := δ₂) hρ hdisc
  simp only [reactionG_apply]
  have hlin : ρ * vEquilMinus a δ₂ ρ * (1 - vEquilMinus a δ₂ ρ) * (vEquilMinus a δ₂ ρ - a) -
      δ₂ * vEquilMinus a δ₂ ρ * vEquilMinus a δ₂ ρ =
      -ρ * vEquilMinus a δ₂ ρ *
        (vEquilMinus a δ₂ ρ ^ 2 - (1 + a - δ₂ / ρ) * vEquilMinus a δ₂ ρ + a) := by
    field_simp [hρ]; ring
  rw [hlin, hq]; ring

theorem vEquilMinus_pos {a δ₂ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) : 0 < vEquilMinus a δ₂ ρ := by
  have hdisc : 0 ≤ steadyDisc a δ₂ ρ := steadyDisc_nonneg_of_le ha.le hρ hδ₂
  have hlin : 0 < ρ * (1 + a) - δ₂ := sub_pos_of_le_threshold ha hρ hδ₂
  have hvp : 0 < vEquilPlus a δ₂ ρ := by
    simp only [vEquilPlus_apply]
    exact div_pos (add_pos_of_pos_of_nonneg hlin (Real.sqrt_nonneg _)) (by positivity)
  have hmul : vEquilPlus a δ₂ ρ * vEquilMinus a δ₂ ρ = a := vEquilPlus_mul_vEquilMinus hρ.ne' hdisc
  nlinarith

theorem vEquilPlus_pos {a δ₂ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) : 0 < vEquilPlus a δ₂ ρ := by
  have hlin : 0 < ρ * (1 + a) - δ₂ := sub_pos_of_le_threshold ha hρ hδ₂
  simp only [vEquilPlus_apply]
  exact div_pos (add_pos_of_pos_of_nonneg hlin (Real.sqrt_nonneg _)) (by positivity)

theorem vEquilMinus_lt_vEquilPlus {a δ₂ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : δ₂ < ρ * (1 - Real.sqrt a) ^ 2) : vEquilMinus a δ₂ ρ < vEquilPlus a δ₂ ρ := by
  have hdisc : 0 < steadyDisc a δ₂ ρ := steadyDisc_pos_of_lt ha hρ hδ₂
  have hsq : 0 < Real.sqrt (steadyDisc a δ₂ ρ) := Real.sqrt_pos.mpr hdisc
  simp only [vEquilMinus_apply, vEquilPlus_apply]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem vEquilPlus_le_one {a δ₂ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) : vEquilPlus a δ₂ ρ ≤ 1 := by
  have hdisc := steadyDisc_nonneg_of_le ha.le hρ hδ₂
  have hq := vEquilPlus_sq_eq hρ.ne' hdisc
  have hvp := vEquilPlus_pos ha hρ hδ₂
  have hfac : (1 - vEquilPlus a δ₂ ρ) * (vEquilPlus a δ₂ ρ - a) =
      (δ₂ / ρ) * vEquilPlus a δ₂ ρ := by
    linear_combination -hq
  have hpos : 0 ≤ (δ₂ / ρ) * vEquilPlus a δ₂ ρ := mul_nonneg (div_nonneg hδ₂0 hρ.le) hvp.le
  nlinarith

theorem vEquilPlus_lt_one_of_pos {a δ₂ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 < δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) : vEquilPlus a δ₂ ρ < 1 := by
  have hdisc := steadyDisc_nonneg_of_le ha.le hρ hδ₂
  have hq := vEquilPlus_sq_eq hρ.ne' hdisc
  have hvp := vEquilPlus_pos ha hρ hδ₂
  have hfac : (1 - vEquilPlus a δ₂ ρ) * (vEquilPlus a δ₂ ρ - a) =
      (δ₂ / ρ) * vEquilPlus a δ₂ ρ := by
    linear_combination -hq
  have hpos : 0 < (δ₂ / ρ) * vEquilPlus a δ₂ ρ := mul_pos (div_pos hδ₂0 hρ) hvp
  by_contra hge
  push Not at hge
  have h1 : 1 - vEquilPlus a δ₂ ρ ≤ 0 := by linarith
  have h2 : 0 < vEquilPlus a δ₂ ρ - a := by linarith
  nlinarith

theorem vEquilPlus_zero_acid {a ρ : ℝ} (ha : a ≤ 1) (hρ : 0 < ρ) :
    vEquilPlus a 0 ρ = 1 := by
  simp only [vEquilPlus_apply, steadyDisc_apply, sub_zero]
  have hsq : (ρ * (1 + a)) ^ 2 - 4 * ρ ^ 2 * a = (ρ * (1 - a)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (mul_nonneg hρ.le (sub_nonneg.mpr ha))]
  field_simp [hρ.ne']; ring

theorem vEquilMinus_zero_acid {a ρ : ℝ} (ha : a ≤ 1) (hρ : 0 < ρ) :
    vEquilMinus a 0 ρ = a := by
  simp only [vEquilMinus_apply, steadyDisc_apply, sub_zero]
  have hsq : (ρ * (1 + a)) ^ 2 - 4 * ρ ^ 2 * a = (ρ * (1 - a)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (mul_nonneg hρ.le (sub_nonneg.mpr ha))]
  field_simp [hρ.ne']; ring

/-- Homogeneous steady state `P₁ = (0, 0, 0)`. -/
def steadyStateP1 : ℝ × ℝ × ℝ := (0, 0, 0)

/-- Homogeneous steady state `P₂ = (1, 0, 0)`. -/
def steadyStateP2 : ℝ × ℝ × ℝ := (1, 0, 0)

/-- Homogeneous coexistence steady states `P₃^± = (1 - δ₁ V^±, V^±, V^±)`. -/
noncomputable def steadyStateP3Plus (a δ₁ δ₂ ρ : ℝ) : ℝ × ℝ × ℝ :=
  (1 - δ₁ * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ)

/-- Lower coexistence steady state `P₃⁻`. -/
noncomputable def steadyStateP3Minus (a δ₁ δ₂ ρ : ℝ) : ℝ × ℝ × ℝ :=
  (1 - δ₁ * vEquilMinus a δ₂ ρ, vEquilMinus a δ₂ ρ, vEquilMinus a δ₂ ρ)

/-- Homogeneous tumor-only steady state `P₄⁺ = (0, V⁺, V⁺)`. -/
noncomputable def steadyStateP4Plus (a δ₂ ρ : ℝ) : ℝ × ℝ × ℝ :=
  (0, vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ)

/-- Lower tumor-only steady state `P₄⁻ = (0, V⁻, V⁻)`. -/
noncomputable def steadyStateP4Minus (a δ₂ ρ : ℝ) : ℝ × ℝ × ℝ :=
  (0, vEquilMinus a δ₂ ρ, vEquilMinus a δ₂ ρ)

/-- Exhaustive algebraic classification of homogeneous steady states `(U, V, W)` satisfying
`F(U, W) = G(V, W) = H(V, W) = 0`. -/
theorem eq_steadyState_iff {a δ₁ δ₂ δ₃ ρ : ℝ} (hρ : ρ ≠ 0) (hδ₃ : δ₃ ≠ 0) (U V W : ℝ) :
    (reactionF δ₁ U W = 0 ∧ reactionG a δ₂ ρ V W = 0 ∧ reactionH δ₃ V W = 0) ↔
      (U, V, W) = steadyStateP1 ∨
      (U, V, W) = steadyStateP2 ∨
      (0 ≤ steadyDisc a δ₂ ρ ∧
        ((U, V, W) = steadyStateP3Plus a δ₁ δ₂ ρ ∨
         (U, V, W) = steadyStateP3Minus a δ₁ δ₂ ρ ∨
         (U, V, W) = steadyStateP4Plus a δ₂ ρ ∨
         (U, V, W) = steadyStateP4Minus a δ₂ ρ)) := by
  constructor
  · rintro ⟨hF, hG, hH⟩
    simp only [reactionH_apply, mul_eq_zero, sub_eq_zero] at hH
    rcases hH with rfl | hVW
    · contradiction
    subst hVW
    simp only [reactionG_apply] at hG
    have hG' : V * (ρ * (1 - V) * (V - a) - δ₂ * V) = 0 := by linear_combination hG
    rcases mul_eq_zero.mp hG' with rfl | hquad
    · simp only [reactionF_apply, mul_zero, sub_zero, mul_eq_zero, sub_eq_zero] at hF
      rcases hF with rfl | hU1
      · left; rfl
      · right; left; have : U = 1 := by linarith
        subst this; rfl
    · have hdisc_eq : (2 * ρ * V - (ρ * (1 + a) - δ₂)) ^ 2 = steadyDisc a δ₂ ρ := by
        simp only [steadyDisc_apply]; linear_combination -4 * ρ * hquad
      have hdisc_nonneg : 0 ≤ steadyDisc a δ₂ ρ := by rw [← hdisc_eq]; exact sq_nonneg _
      have hroot : V = vEquilPlus a δ₂ ρ ∨ V = vEquilMinus a δ₂ ρ := by
        have hsq : (2 * ρ * V - (ρ * (1 + a) - δ₂)) ^ 2 =
            Real.sqrt (steadyDisc a δ₂ ρ) ^ 2 := by
          rw [hdisc_eq, Real.sq_sqrt hdisc_nonneg]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · left; simp only [vEquilPlus_apply]
          have : 2 * ρ * V = ρ * (1 + a) - δ₂ + Real.sqrt (steadyDisc a δ₂ ρ) := by linarith
          field_simp [hρ]; linarith
        · right; simp only [vEquilMinus_apply]
          have : 2 * ρ * V = ρ * (1 + a) - δ₂ - Real.sqrt (steadyDisc a δ₂ ρ) := by linarith
          field_simp [hρ]; linarith
      simp only [reactionF_apply] at hF
      have hF' : U * (1 - U - δ₁ * V) = 0 := by linear_combination hF
      rcases mul_eq_zero.mp hF' with rfl | hU
      · rcases hroot with rfl | rfl
        · exact Or.inr (Or.inr ⟨hdisc_nonneg, Or.inr (Or.inr (Or.inl rfl))⟩)
        · exact Or.inr (Or.inr ⟨hdisc_nonneg, Or.inr (Or.inr (Or.inr rfl))⟩)
      · have hUeq : U = 1 - δ₁ * V := by linarith
        subst hUeq
        rcases hroot with rfl | rfl
        · exact Or.inr (Or.inr ⟨hdisc_nonneg, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨hdisc_nonneg, Or.inr (Or.inl rfl)⟩)
  · rintro (h1 | h2 | ⟨hdisc, h34⟩)
    · injection h1 with hU hV; injection hV with hV hW; subst hU hV hW
      simp [reactionF_apply, reactionG_apply, reactionH_apply]
    · injection h2 with hU hV; injection hV with hV hW; subst hU hV hW
      simp [reactionF_apply, reactionG_apply, reactionH_apply]
    · rcases h34 with h | h | h | h
      · injection h with hU hV; injection hV with hV hW; subst hU hV hW
        refine ⟨?_, reactionG_vEquilPlus_eq_zero hρ hdisc, by simp⟩
        simp only [reactionF_apply]; ring
      · injection h with hU hV; injection hV with hV hW; subst hU hV hW
        refine ⟨?_, reactionG_vEquilMinus_eq_zero hρ hdisc, by simp⟩
        simp only [reactionF_apply]; ring
      · injection h with hU hV; injection hV with hV hW; subst hU hV hW
        exact ⟨by simp, reactionG_vEquilPlus_eq_zero hρ hdisc, by simp⟩
      · injection h with hU hV; injection hV with hV hW; subst hU hV hW
        exact ⟨by simp, reactionG_vEquilMinus_eq_zero hρ hdisc, by simp⟩

/-- Benign parameter regime: `δ₁ V⁺ < 1` (normal cells coexist with tumor at `P₃⁺`). -/
noncomputable def IsBenignParams (a δ₁ δ₂ ρ : ℝ) : Prop := δ₁ * vEquilPlus a δ₂ ρ < 1

/-- Malignant parameter regime: `δ₁ V⁺ > 1` (normal cells are eradicated at `P₄⁺`). -/
noncomputable def IsMalignantParams (a δ₁ δ₂ ρ : ℝ) : Prop := 1 < δ₁ * vEquilPlus a δ₂ ρ

theorem isBenignParams_iff (a δ₁ δ₂ ρ : ℝ) :
    IsBenignParams a δ₁ δ₂ ρ ↔ δ₁ * vEquilPlus a δ₂ ρ < 1 := Iff.rfl

theorem isMalignantParams_iff (a δ₁ δ₂ ρ : ℝ) :
    IsMalignantParams a δ₁ δ₂ ρ ↔ 1 < δ₁ * vEquilPlus a δ₂ ρ := Iff.rfl

end SteadyStates

/-! ### 4. Appendix A: Fourier Linearized Stability of Steady States -/

section SteadyStateStability

/-- Full `3 × 3` Fourier-linearized stability matrix around a steady state `(U₀, V₀, W₀)`
at wavevector `(ℓ₁, ℓ₂)` (Appendix `\ref{app:steadystates}`). -/
noncomputable def steadyLinearMatrix (a κ δ₁ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => reactionFu δ₁ U₀ W₀
    | 0, 1 => 0
    | 0, 2 => reactionFw δ₁ U₀
    | 1, 0 => 0
    | 1, 1 => -(1 + κ - U₀) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) + reactionGv a δ₂ ρ V₀ W₀
    | 1, 2 => reactionGw δ₂ V₀
    | 2, 0 => 0
    | 2, 1 => δ₃
    | 2, 2 => -(1 / ε ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) - δ₃

/-- Lower-right `2 × 2` Fourier-linearized block in `(v, w)`. -/
noncomputable def steadyReducedBlock (a κ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(1 + κ - U₀) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) + reactionGv a δ₂ ρ V₀ W₀
    | 0, 1 => reactionGw δ₂ V₀
    | 1, 0 => δ₃
    | 1, 1 => -(1 / ε ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) - δ₃

private lemma steadyLinearMatrix_charpoly (a κ δ₁ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂ : ℝ) :
    (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂).charpoly =
      (X - C (reactionFu δ₁ U₀ W₀)) *
        (steadyReducedBlock a κ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂).charpoly := by
  let M := steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂
  let B := steadyReducedBlock a κ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂
  have hM : M.charpoly = X ^ 3 - C M.trace * X ^ 2 + C (M.principalMinorSum 2) * X - C M.det :=
    Matrix.charpoly_fin_three M
  have hB : B.charpoly = X ^ 2 - C B.trace * X + C B.det := by
    rw [Matrix.charpoly_fin_two B]
  have htrM : M.trace = reactionFu δ₁ U₀ W₀ + B.trace := by
    rw [Matrix.trace_fin_three, Matrix.trace_fin_two]; simp [M, B, steadyLinearMatrix,
      steadyReducedBlock]; ring
  have hm2M : M.principalMinorSum 2 = reactionFu δ₁ U₀ W₀ * B.trace + B.det := by
    rw [Matrix.principalMinorSum_two_fin_three, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [M, B, steadyLinearMatrix, steadyReducedBlock]; ring
  have hdetM : M.det = reactionFu δ₁ U₀ W₀ * B.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp [M, B, steadyLinearMatrix, steadyReducedBlock]; ring
  rw [hM, hB, htrM, hm2M, hdetM]
  simp only [map_add, map_mul]
  ring

/-- `steadyLinearMatrix` is Hurwitz stable if and only if `F_u < 0` and its lower-right
`2 × 2` block `steadyReducedBlock` is Hurwitz stable. -/
theorem steadyLinearMatrix_isHurwitzStable_iff
    (a κ δ₁ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂ : ℝ) :
    (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂).IsHurwitzStable ↔
      reactionFu δ₁ U₀ W₀ < 0 ∧
        (steadyReducedBlock a κ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff, steadyLinearMatrix_charpoly, map_mul, aeval_sub, aeval_X,
    aeval_C, mul_eq_zero, sub_eq_zero]
  constructor
  · intro h
    refine ⟨?_, fun z hz ↦ h z (Or.inr hz)⟩
    have h0 := h (reactionFu δ₁ U₀ W₀ : ℂ) (Or.inl rfl)
    simpa using h0
  · rintro ⟨hFu, hB⟩ z (rfl | hz)
    · simpa using hFu
    · exact hB z hz

/-- Explicit trace-determinant characterization of `steadyReducedBlock.IsHurwitzStable`. -/
theorem steadyReducedBlock_isHurwitzStable_iff
    (a κ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂ : ℝ) :
    (steadyReducedBlock a κ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂).IsHurwitzStable ↔
      (-(1 + κ - U₀) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) + reactionGv a δ₂ ρ V₀ W₀ -
        (1 / ε ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) - δ₃ < 0) ∧
      0 < ((-(1 + κ - U₀) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) + reactionGv a δ₂ ρ V₀ W₀) *
            (-(1 / ε ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) - δ₃) -
          reactionGw δ₂ V₀ * δ₃) := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [steadyReducedBlock, Matrix.of_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Uniform stability of the `2 × 2` block across all Fourier wavevectors `(ℓ₁, ℓ₂)` and all
`ε ≠ 0` when `1 + κ - U₀ > 0`, `G_v ≤ 0`, `G_v - δ₃ < 0`, and `-G_v δ₃ - G_w δ₃ > 0`. -/
theorem steadyReducedBlock_isHurwitzStable_of_conds
    {a κ δ₂ δ₃ ρ ε U₀ V₀ W₀ : ℝ} (hU : 0 < 1 + κ - U₀) (hδ₃ : 0 < δ₃) (hε : ε ≠ 0)
    (hGv : reactionGv a δ₂ ρ V₀ W₀ ≤ 0)
    (hdet0 : 0 < reactionGv a δ₂ ρ V₀ W₀ * (-δ₃) - reactionGw δ₂ V₀ * δ₃)
    (ℓ₁ ℓ₂ : ℝ) :
    (steadyReducedBlock a κ δ₂ δ₃ ρ ε U₀ V₀ W₀ ℓ₁ ℓ₂).IsHurwitzStable := by
  rw [steadyReducedBlock_isHurwitzStable_iff]
  have hk : 0 ≤ ℓ₁ ^ 2 + ℓ₂ ^ 2 := by positivity
  have heps : 0 < 1 / ε ^ 2 := by positivity
  refine ⟨by nlinarith, ?_⟩
  have h1 : 0 ≤ (1 + κ - U₀) * (1 / ε ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) ^ 2 := by positivity
  have h2 : 0 ≤ ((1 + κ - U₀) * δ₃ - (1 / ε ^ 2) * reactionGv a δ₂ ρ V₀ W₀) *
      (ℓ₁ ^ 2 + ℓ₂ ^ 2) := by
    apply mul_nonneg _ hk
    have : 0 < (1 + κ - U₀) * δ₃ := mul_pos hU hδ₃
    have : (1 / ε ^ 2) * reactionGv a δ₂ ρ V₀ W₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos heps.le hGv
    linarith
  nlinarith

/-- Steady state `P₁ = (0, 0, 0)` is always unstable (`F_u = 1 > 0`). -/
theorem not_isHurwitzStable_P1 (a κ δ₁ δ₂ δ₃ ρ ε ℓ₁ ℓ₂ : ℝ) :
    ¬ (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε 0 0 0 ℓ₁ ℓ₂).IsHurwitzStable := by
  rw [steadyLinearMatrix_isHurwitzStable_iff]
  simp [reactionFu_apply]

/-- Steady state `P₂ = (1, 0, 0)` is Hurwitz stable for all wavevectors `(ℓ₁, ℓ₂)` and `ε ≠ 0`. -/
theorem isHurwitzStable_P2 {a κ δ₁ δ₂ δ₃ ρ ε : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hδ₃ : 0 < δ₃) (hρ : 0 < ρ) (hε : ε ≠ 0) (ℓ₁ ℓ₂ : ℝ) :
    (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε 1 0 0 ℓ₁ ℓ₂).IsHurwitzStable := by
  rw [steadyLinearMatrix_isHurwitzStable_iff]
  refine ⟨by simp [reactionFu_apply], ?_⟩
  apply steadyReducedBlock_isHurwitzStable_of_conds (by linarith) hδ₃ hε
  · rw [reactionGv_apply]
    have h0 : -3 * (0 : ℝ) ^ 2 + 2 * (1 + a) * 0 - a = -a := by ring
    rw [h0]; nlinarith
  · simp only [reactionGv_apply, reactionGw_apply]; nlinarith [mul_pos hρ ha]

/-- At `V^±`, `G_v(V^±, V^±) = V^± (δ₂ ∓ √steadyDisc)`. -/
theorem reactionGv_at_vEquilPlus {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0) (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    reactionGv a δ₂ ρ (vEquilPlus a δ₂ ρ) (vEquilPlus a δ₂ ρ) =
      vEquilPlus a δ₂ ρ * (δ₂ - Real.sqrt (steadyDisc a δ₂ ρ)) := by
  have hq := vEquilPlus_sq_eq (a := a) (δ₂ := δ₂) hρ hdisc
  have hq' : ρ * vEquilPlus a δ₂ ρ ^ 2 - (ρ * (1 + a) - δ₂) * vEquilPlus a δ₂ ρ + ρ * a = 0 := by
    field_simp [hρ] at hq; linarith
  have h2v : 2 * ρ * vEquilPlus a δ₂ ρ -
      (ρ * (1 + a) - δ₂ + Real.sqrt (steadyDisc a δ₂ ρ)) = 0 := by
    simp only [vEquilPlus_apply]; field_simp [hρ]; ring
  simp only [reactionGv_apply]
  linear_combination -hq' - vEquilPlus a δ₂ ρ * h2v

theorem reactionGv_at_vEquilMinus {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0) (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    reactionGv a δ₂ ρ (vEquilMinus a δ₂ ρ) (vEquilMinus a δ₂ ρ) =
      vEquilMinus a δ₂ ρ * (δ₂ + Real.sqrt (steadyDisc a δ₂ ρ)) := by
  have hq := vEquilMinus_sq_eq (a := a) (δ₂ := δ₂) hρ hdisc
  have hq' : ρ * vEquilMinus a δ₂ ρ ^ 2 -
      (ρ * (1 + a) - δ₂) * vEquilMinus a δ₂ ρ + ρ * a = 0 := by
    field_simp [hρ] at hq; linarith
  have h2v : 2 * ρ * vEquilMinus a δ₂ ρ -
      (ρ * (1 + a) - δ₂ - Real.sqrt (steadyDisc a δ₂ ρ)) = 0 := by
    simp only [vEquilMinus_apply]; field_simp [hρ]; ring
  simp only [reactionGv_apply]
  linear_combination -hq' - vEquilMinus a δ₂ ρ * h2v

/-- At `V^±`, `G_v H_w - G_w H_v = ± δ₃ V^± √steadyDisc`. -/
theorem steadyDet0_at_vEquilPlus {a δ₂ δ₃ ρ : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    reactionGv a δ₂ ρ (vEquilPlus a δ₂ ρ) (vEquilPlus a δ₂ ρ) * (-δ₃) -
        reactionGw δ₂ (vEquilPlus a δ₂ ρ) * δ₃ =
      δ₃ * vEquilPlus a δ₂ ρ * Real.sqrt (steadyDisc a δ₂ ρ) := by
  rw [reactionGv_at_vEquilPlus hρ hdisc, reactionGw_apply]; ring

theorem steadyDet0_at_vEquilMinus {a δ₂ δ₃ ρ : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    reactionGv a δ₂ ρ (vEquilMinus a δ₂ ρ) (vEquilMinus a δ₂ ρ) * (-δ₃) -
        reactionGw δ₂ (vEquilMinus a δ₂ ρ) * δ₃ =
      -(δ₃ * vEquilMinus a δ₂ ρ * Real.sqrt (steadyDisc a δ₂ ρ)) := by
  rw [reactionGv_at_vEquilMinus hρ hdisc, reactionGw_apply]; ring

/-- Steady states `P₃⁻` and `P₄⁻` are unstable at `(ℓ₁, ℓ₂) = (0, 0)` whenever
`0 < V⁻` and `0 < steadyDisc`. -/
theorem not_isHurwitzStable_P3Minus_zero {a κ δ₁ δ₂ δ₃ ρ ε : ℝ}
    (ha : 0 < a) (hδ₃ : 0 < δ₃) (hρ : 0 < ρ) (hδ₂ : δ₂ < ρ * (1 - Real.sqrt a) ^ 2) :
    ¬ (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε
        (1 - δ₁ * vEquilMinus a δ₂ ρ) (vEquilMinus a δ₂ ρ)
        (vEquilMinus a δ₂ ρ) 0 0).IsHurwitzStable := by
  rw [steadyLinearMatrix_isHurwitzStable_iff, steadyReducedBlock_isHurwitzStable_iff]
  rintro ⟨_, _, hdet⟩
  have hdisc := steadyDisc_pos_of_lt ha hρ hδ₂
  have hvm := vEquilMinus_pos ha hρ hδ₂.le
  have hdet_eq := steadyDet0_at_vEquilMinus (a := a) (δ₂ := δ₂) (δ₃ := δ₃) hρ.ne' hdisc.le
  have hsqrt : 0 < Real.sqrt (steadyDisc a δ₂ ρ) := Real.sqrt_pos.mpr hdisc
  have hneg : δ₃ * vEquilMinus a δ₂ ρ * Real.sqrt (steadyDisc a δ₂ ρ) > 0 := by positivity
  simp only [sq, add_zero, mul_zero, zero_add] at hdet
  linarith

theorem not_isHurwitzStable_P4Minus_zero {a κ δ₁ δ₂ δ₃ ρ ε : ℝ}
    (ha : 0 < a) (hδ₃ : 0 < δ₃) (hρ : 0 < ρ) (hδ₂ : δ₂ < ρ * (1 - Real.sqrt a) ^ 2) :
    ¬ (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε
        0 (vEquilMinus a δ₂ ρ) (vEquilMinus a δ₂ ρ) 0 0).IsHurwitzStable := by
  rw [steadyLinearMatrix_isHurwitzStable_iff, steadyReducedBlock_isHurwitzStable_iff]
  rintro ⟨_, _, hdet⟩
  have hdisc := steadyDisc_pos_of_lt ha hρ hδ₂
  have hvm := vEquilMinus_pos ha hρ hδ₂.le
  have hdet_eq := steadyDet0_at_vEquilMinus (a := a) (δ₂ := δ₂) (δ₃ := δ₃) hρ.ne' hdisc.le
  have hsqrt : 0 < Real.sqrt (steadyDisc a δ₂ ρ) := Real.sqrt_pos.mpr hdisc
  have hneg : δ₃ * vEquilMinus a δ₂ ρ * Real.sqrt (steadyDisc a δ₂ ρ) > 0 := by positivity
  simp only [sq, add_zero, mul_zero, zero_add] at hdet
  linarith

/-- In the malignant regime `1 < δ₁ V⁺`, `P₃⁺` is unstable (`F_u > 0`). -/
theorem not_isHurwitzStable_P3Plus_of_malignant {a κ δ₁ δ₂ δ₃ ρ ε : ℝ}
    (hmal : IsMalignantParams a δ₁ δ₂ ρ) (ℓ₁ ℓ₂ : ℝ) :
    ¬ (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε
        (1 - δ₁ * vEquilPlus a δ₂ ρ) (vEquilPlus a δ₂ ρ)
        (vEquilPlus a δ₂ ρ) ℓ₁ ℓ₂).IsHurwitzStable := by
  rw [steadyLinearMatrix_isHurwitzStable_iff]
  rintro ⟨hFu, _⟩
  simp only [reactionFu_apply] at hFu
  rw [isMalignantParams_iff] at hmal
  linarith

/-- In the benign regime `δ₁ V⁺ < 1`, `P₄⁺` is unstable (`F_u > 0`). -/
theorem not_isHurwitzStable_P4Plus_of_benign {a κ δ₁ δ₂ δ₃ ρ ε : ℝ}
    (hben : IsBenignParams a δ₁ δ₂ ρ) (ℓ₁ ℓ₂ : ℝ) :
    ¬ (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε
        0 (vEquilPlus a δ₂ ρ) (vEquilPlus a δ₂ ρ) ℓ₁ ℓ₂).IsHurwitzStable := by
  rw [steadyLinearMatrix_isHurwitzStable_iff]
  rintro ⟨hFu, _⟩
  simp only [reactionFu_apply] at hFu
  rw [isBenignParams_iff] at hben
  linarith

/-- Sharp algebraic characterization of `δ₂ ≤ √steadyDisc` as
`δ₂ ≤ ρ (1 - a)² / (2 (1 + a))`. -/
theorem delta2_le_sqrt_steadyDisc_iff {a δ₂ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) :
    δ₂ ≤ Real.sqrt (steadyDisc a δ₂ ρ) ↔ δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a)) := by
  have hdisc := steadyDisc_nonneg_of_le ha.le hρ hδ₂
  have hsq : δ₂ ≤ Real.sqrt (steadyDisc a δ₂ ρ) ↔ δ₂ ^ 2 ≤ steadyDisc a δ₂ ρ := by
    constructor
    · intro h
      have h1 : δ₂ * δ₂ ≤ Real.sqrt (steadyDisc a δ₂ ρ) * Real.sqrt (steadyDisc a δ₂ ρ) :=
        mul_self_le_mul_self hδ₂0 h
      rw [← sq, ← sq, Real.sq_sqrt hdisc] at h1
      exact h1
    · intro h
      exact Real.le_sqrt_of_sq_le h
  rw [hsq, steadyDisc_apply]
  have hden : (0 : ℝ) < 2 * (1 + a) := by positivity
  constructor <;> intro h
  · rw [le_div_iff₀ hden]
    nlinarith
  · have hmul : δ₂ * (2 * (1 + a)) ≤ ρ * (1 - a) ^ 2 := (le_div_iff₀ hden).mp h
    nlinarith

theorem delta2_lt_sqrt_steadyDisc_iff {a δ₂ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) :
    δ₂ < Real.sqrt (steadyDisc a δ₂ ρ) ↔ δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a)) := by
  have hdisc := steadyDisc_nonneg_of_le ha.le hρ hδ₂
  have hsq : δ₂ < Real.sqrt (steadyDisc a δ₂ ρ) ↔ δ₂ ^ 2 < steadyDisc a δ₂ ρ := by
    constructor
    · intro h
      have h1 : δ₂ ^ 2 < Real.sqrt (steadyDisc a δ₂ ρ) ^ 2 := by nlinarith
      rw [Real.sq_sqrt hdisc] at h1
      exact h1
    · intro h
      exact Real.lt_sqrt_of_sq_lt h
  rw [hsq, steadyDisc_apply]
  have hden : (0 : ℝ) < 2 * (1 + a) := by positivity
  constructor <;> intro h
  · rw [lt_div_iff₀ hden]
    nlinarith
  · have hmul : δ₂ * (2 * (1 + a)) < ρ * (1 - a) ^ 2 := (lt_div_iff₀ hden).mp h
    nlinarith

/-- Sharp linear stability of `P₃⁺` in the benign regime under
`δ₂ ≤ ρ (1 - a)² / (2 (1 + a))`. -/
theorem isHurwitzStable_P3Plus_of_benign {a κ δ₁ δ₂ δ₃ ρ ε : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hδ₁ : 0 ≤ δ₁) (hδ₃ : 0 < δ₃) (hρ : 0 < ρ) (hε : ε ≠ 0)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - Real.sqrt a) ^ 2)
    (hδ₂_stab : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a)))
    (hben : IsBenignParams a δ₁ δ₂ ρ) (ℓ₁ ℓ₂ : ℝ) :
    (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε
      (1 - δ₁ * vEquilPlus a δ₂ ρ) (vEquilPlus a δ₂ ρ)
      (vEquilPlus a δ₂ ρ) ℓ₁ ℓ₂).IsHurwitzStable := by
  rw [steadyLinearMatrix_isHurwitzStable_iff]
  rw [isBenignParams_iff] at hben
  refine ⟨by simp only [reactionFu_apply]; linarith, ?_⟩
  have hdisc := steadyDisc_pos_of_lt ha hρ hδ₂
  have hvp := vEquilPlus_pos ha hρ hδ₂.le
  have hle := (delta2_le_sqrt_steadyDisc_iff ha hρ hδ₂0 hδ₂.le).mpr hδ₂_stab
  have hdiff_pos : 0 < 1 + κ - (1 - δ₁ * vEquilPlus a δ₂ ρ) := by
    have hprod : 0 ≤ δ₁ * vEquilPlus a δ₂ ρ := mul_nonneg hδ₁ hvp.le
    linarith
  apply steadyReducedBlock_isHurwitzStable_of_conds hdiff_pos hδ₃ hε
  · rw [reactionGv_at_vEquilPlus hρ.ne' hdisc.le]
    exact mul_nonpos_of_nonneg_of_nonpos hvp.le (sub_nonpos.mpr hle)
  · rw [steadyDet0_at_vEquilPlus hρ.ne' hdisc.le]
    have hsqrt : 0 < Real.sqrt (steadyDisc a δ₂ ρ) := Real.sqrt_pos.mpr hdisc
    positivity

/-- Sharp linear stability of `P₄⁺` in the malignant regime under
`δ₂ ≤ ρ (1 - a)² / (2 (1 + a))`. -/
theorem isHurwitzStable_P4Plus_of_malignant {a κ δ₁ δ₂ δ₃ ρ ε : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hδ₃ : 0 < δ₃) (hρ : 0 < ρ) (hε : ε ≠ 0)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - Real.sqrt a) ^ 2)
    (hδ₂_stab : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a)))
    (hmal : IsMalignantParams a δ₁ δ₂ ρ) (ℓ₁ ℓ₂ : ℝ) :
    (steadyLinearMatrix a κ δ₁ δ₂ δ₃ ρ ε
      0 (vEquilPlus a δ₂ ρ) (vEquilPlus a δ₂ ρ) ℓ₁ ℓ₂).IsHurwitzStable := by
  rw [steadyLinearMatrix_isHurwitzStable_iff]
  rw [isMalignantParams_iff] at hmal
  refine ⟨by simp only [reactionFu_apply]; linarith, ?_⟩
  have hdisc := steadyDisc_pos_of_lt ha hρ hδ₂
  have hvp := vEquilPlus_pos ha hρ hδ₂.le
  have hle := (delta2_le_sqrt_steadyDisc_iff ha hρ hδ₂0 hδ₂.le).mpr hδ₂_stab
  apply steadyReducedBlock_isHurwitzStable_of_conds (by linarith) hδ₃ hε
  · rw [reactionGv_at_vEquilPlus hρ.ne' hdisc.le]
    exact mul_nonpos_of_nonneg_of_nonpos hvp.le (sub_nonpos.mpr hle)
  · rw [steadyDet0_at_vEquilPlus hρ.ne' hdisc.le]
    have hsqrt : 0 < Real.sqrt (steadyDisc a δ₂ ρ) := Real.sqrt_pos.mpr hdisc
    positivity

end SteadyStateStability

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete parameter witnesses establishing joint satisfiability of the benign (`δ₁ = 1/2`)
and malignant (`δ₁ = 25/2`) steady-state stability regimes at `(a, κ, δ₂, δ₃, ρ, ε) =
(1/4, 1/10, 1/10, 70, 1, 1/100)`. -/
theorem steadyState_benign_malignant_witnesses :
    (IsBenignParams (1 / 4) (1 / 2) (1 / 10) 1 ∧
      ∀ ℓ₁ ℓ₂ : ℝ, (steadyLinearMatrix (1 / 4) (1 / 10) (1 / 2) (1 / 10) 70 1 (1 / 100)
        (1 - (1 / 2) * vEquilPlus (1 / 4) (1 / 10) 1)
        (vEquilPlus (1 / 4) (1 / 10) 1)
        (vEquilPlus (1 / 4) (1 / 10) 1) ℓ₁ ℓ₂).IsHurwitzStable) ∧
    (IsMalignantParams (1 / 4) (25 / 2) (1 / 10) 1 ∧
      ∀ ℓ₁ ℓ₂ : ℝ, (steadyLinearMatrix (1 / 4) (1 / 10) (25 / 2) (1 / 10) 70 1 (1 / 100)
        0 (vEquilPlus (1 / 4) (1 / 10) 1)
        (vEquilPlus (1 / 4) (1 / 10) 1) ℓ₁ ℓ₂).IsHurwitzStable) := by
  have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hthr : (1 / 10 : ℝ) < 1 * (1 - Real.sqrt (1 / 4)) ^ 2 := by rw [hsqrt4]; norm_num
  have hstab : (1 / 10 : ℝ) ≤ 1 * (1 - 1 / 4) ^ 2 / (2 * (1 + 1 / 4)) := by norm_num
  have hvp_le : vEquilPlus (1 / 4) (1 / 10) 1 ≤ 1 :=
    vEquilPlus_le_one (by norm_num) (by norm_num) one_pos (by norm_num) hthr.le
  have hdisc : (9 / 20 : ℝ) ^ 2 < steadyDisc (1 / 4) (1 / 10) 1 := by
    simp only [steadyDisc_apply]; norm_num
  have hvp_gt : (4 / 5 : ℝ) < vEquilPlus (1 / 4) (1 / 10) 1 := by
    have hs : (9 / 20 : ℝ) < Real.sqrt (steadyDisc (1 / 4) (1 / 10) 1) :=
      Real.lt_sqrt_of_sq_lt hdisc
    simp only [vEquilPlus_apply]; linarith
  have hben : IsBenignParams (1 / 4) (1 / 2) (1 / 10) 1 := by
    rw [isBenignParams_iff]; linarith
  have hmal : IsMalignantParams (1 / 4) (25 / 2) (1 / 10) 1 := by
    rw [isMalignantParams_iff]; linarith
  refine ⟨⟨hben, fun ℓ₁ ℓ₂ ↦ ?_⟩, ⟨hmal, fun ℓ₁ ℓ₂ ↦ ?_⟩⟩
  · exact isHurwitzStable_P3Plus_of_benign (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num) hthr hstab hben ℓ₁ ℓ₂
  · exact isHurwitzStable_P4Plus_of_malignant (by norm_num) (by norm_num) (by norm_num) one_pos
      (by norm_num) (by norm_num) hthr hstab hmal ℓ₁ ℓ₂

end NonVacuity

end

end Papers.arxiv_2408_16172
