module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somnath Roy, Mattia Coccolo, Miguel A. F.
   Sanjuán, "Parametric Autoresonance with Time-Delayed Control", arXiv:2411.10105 (v1),
   https://arxiv.org/abs/2411.10105v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multiple-Scales Perturbation Analysis, Slow-Flow Equations, and Quasi-Steady Amplitude

This module formalizes the multiple-scales perturbation derivation and quasi-steady fixed-point
analysis in Section II.A (`Slow-flow and amplitude equation`) of `arXiv:2411.10105v1`:

1. **Two-scale differential operators**: partial derivatives `twoScaleD0`,
   `twoScaleD1`, `twoScaleD00`, `twoScaleD01`, `twoScaleD11` and rigorous first- and second-order
   chain rules along `τ ↦ (τ, ε * τ)` (`hasDerivAt_twoScale_eval` and
   `hasDerivAt_twoScale_second_eval`).
2. **Detuning expansion and perturbation hierarchy**:
   exact algebraic detuning identity `ω₀ ^ 2 / ω ^ 2 = 1 - ε * σ - ε ^ 2 * σTilde ^ 2 / ω ^ 2`
   and exact `O(ε⁰) + ε * O(ε¹) + ε² * R₂` residual decomposition yielding the `O(ε⁰)` equation
   `D₀² x₀ + x₀ = 0` (`IsZerothOrderSol`) and `O(ε¹)` equation `D₀² x₁ + x₁ = firstOrderRHS`
   (`IsFirstOrderSol`).
3. **Zeroth-order ansatz, trigonometric harmonic expansion, and slow-flow system**: exact
trigonometric expansion
   of `firstOrderRHS` on `x₀(τ₀, τ₁) = A(τ₁) * cos(τ₀ + η(τ₁))` with phase difference
   `ψ = η + ζ * τ₀ ^ 2 / 2` into resonant `sin(τ₀ + η)`, `cos(τ₀ + η)` secular terms and
   non-resonant third harmonics, together with equivalence between secular-term cancellation and
   the slow-flow ODEs `D₁ A = slowFlowF1` and `D₁ ψ = slowFlowF2`.
4. **Quasi-steady fixed points, detuning, and amplitude**:
   Pythagorean elimination of `2 * ψhat` at `slowFlowF1 = slowFlowF2 = 0` (`Ahat ≠ 0`) yielding the
   exact detuning and squared-amplitude formulas both in fast-time `τ₀` and in physical time
   `τ₀ = ω * t`.

## Main declarations

* `twoScaleD0`, `twoScaleD1`, `twoScaleD00`, `twoScaleD01`, `twoScaleD11`,
  `hasDerivAt_twoScale_eval`, `hasDerivAt_twoScale_second_eval`.
* `detuningParam`, `detuning_ratio_identity`, `detuning_eq_of_first_order`,
  `firstOrderRHS`, `perturbation_order_decomposition`, `IsZerothOrderSol`, `IsFirstOrderSol`.
* `zerothOrderAnsatz`, `isZerothOrderSol_zerothOrderAnsatz`, `slowPhaseDiff`,
  `secularSinCoeff`, `secularCosCoeff`, `firstOrderRHS_zerothOrderAnsatz_eq`,
  `slowFlowF1`, `slowFlowF2`, `secular_vanish_iff_slowFlow`.
* `IsQuasiSteadyFixedPoint`, `IsQuasiSteadyFixedPoint.detuning_sq_eq`,
  `IsQuasiSteadyFixedPoint.detuning_physical_branches`,
  `IsQuasiSteadyFixedPoint.detuning_physical_branches_of_time`,
  `IsQuasiSteadyFixedPoint.amplitude_sq_physical_branches`,
  `IsQuasiSteadyFixedPoint.amplitude_sq_physical_branches_of_time`,
  `errata_eq12_missing_half_factor`, `errata_eq12_eq13_missing_omega_factor`.

## Source correspondence

- `SANJUAN_main_R1.tex`,
  Section II.A (`Slow-flow and amplitude equation`):
  - Eq.: `twoScaleD0`, `twoScaleD1`, `twoScaleD00`, `twoScaleD01`, `twoScaleD11`,
    `hasDerivAt_twoScale_eval`, `hasDerivAt_twoScale_second_eval`.
  - Eqs.,,: `firstOrderRHS`,
    `perturbation_order_decomposition`, `IsZerothOrderSol`, `IsFirstOrderSol`.
  - Eqs.,,: `zerothOrderAnsatz`,
    `isZerothOrderSol_zerothOrderAnsatz`, `slowPhaseDiff`, `firstOrderRHS_zerothOrderAnsatz_eq`.
  - Eqs.,: `slowFlowF1`, `slowFlowF2`,
    `secular_vanish_iff_slowFlow`.
  - Eqs.,:
    `IsQuasiSteadyFixedPoint.detuning_physical_branches`,
    `IsQuasiSteadyFixedPoint.detuning_physical_branches_of_time`,
    `IsQuasiSteadyFixedPoint.amplitude_sq_physical_branches`,
    `IsQuasiSteadyFixedPoint.amplitude_sq_physical_branches_of_time`.

## Formalization Notes

- Eqs. and omit a factor of `1 / 2` in front of the radical
  `√(ω⁴ h² - 4 (ω γ - k sin(ω βbar))²)` when solving `(h / 4)² = ((Γ - g sin β)/2)² + ...` for
  `σ` and `Â` (verified by `IsQuasiSteadyFixedPoint.detuning_physical_branches` and
  `errata_eq12_missing_half_factor`).
- Eqs. and also substitute `2 μ t` instead of
  `2 ω μ t = 2 μ τ₀` (`τ₀ = ω t`, `ζ = μ / ω²`) in the chirp term `(2 ζ τ₀) ω² = 2 μ τ₀ = 2 ω μ t`
  (verified by `IsQuasiSteadyFixedPoint.detuning_physical_branches_of_time`,
  `IsQuasiSteadyFixedPoint.amplitude_sq_physical_branches_of_time`, and
  `errata_eq12_eq13_missing_omega_factor`).
-/

@[expose] public section

namespace Papers.arxiv_2411_10105

open Filter Set Topology

/-! ### 1. Two-Scale Differential Operators -/

section TwoScaleCalculus

/-- Partial derivative `D₀ X = ∂X/∂τ₀` with respect to the fast time variable `τ₀`. -/
noncomputable def twoScaleD0 (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) : ℝ :=
  deriv (fun s ↦ X s τ₁) τ₀

/-- Partial derivative `D₁ X = ∂X/∂τ₁` with respect to the slow time variable `τ₁`. -/
noncomputable def twoScaleD1 (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) : ℝ :=
  deriv (fun s ↦ X τ₀ s) τ₁

/-- Second fast partial derivative `D₀² X = ∂²X/∂τ₀²`. -/
noncomputable def twoScaleD00 (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) : ℝ :=
  deriv (fun s ↦ twoScaleD0 X s τ₁) τ₀

/-- Mixed fast-slow partial derivative `D₀ D₁ X = ∂²X/(∂τ₀ ∂τ₁)`. -/
noncomputable def twoScaleD01 (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) : ℝ :=
  deriv (fun s ↦ twoScaleD1 X s τ₁) τ₀

/-- Second slow partial derivative `D₁² X = ∂²X/∂τ₁²`. -/
noncomputable def twoScaleD11 (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) : ℝ :=
  deriv (fun s ↦ twoScaleD1 X τ₀ s) τ₁

theorem twoScaleD0_def (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    twoScaleD0 X τ₀ τ₁ = deriv (fun s ↦ X s τ₁) τ₀ := rfl

theorem twoScaleD1_def (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    twoScaleD1 X τ₀ τ₁ = deriv (fun s ↦ X τ₀ s) τ₁ := rfl

theorem twoScaleD00_def (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    twoScaleD00 X τ₀ τ₁ = deriv (fun s ↦ twoScaleD0 X s τ₁) τ₀ := rfl

theorem twoScaleD01_def (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    twoScaleD01 X τ₀ τ₁ = deriv (fun s ↦ twoScaleD1 X s τ₁) τ₀ := rfl

theorem twoScaleD11_def (X : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    twoScaleD11 X τ₀ τ₁ = deriv (fun s ↦ twoScaleD1 X τ₀ s) τ₁ := rfl

/-- First-order two-scale chain rule: if `Function.uncurry X` has Fréchet derivative `f'` at
`(τ, ε * τ)`, then `d/dτ [X τ (ε * τ)] = f' (1, 0) + ε * f' (0, 1)`. -/
theorem hasDerivAt_twoScale_eval {X : ℝ → ℝ → ℝ} {f' : (ℝ × ℝ) →L[ℝ] ℝ} {ε τ : ℝ}
    (hf : HasFDerivAt (Function.uncurry X) f' (τ, ε * τ)) :
    HasDerivAt (fun s : ℝ ↦ X s (ε * s)) (f' (1, 0) + ε * f' (0, 1)) τ := by
  have hmul : HasDerivAt (fun s : ℝ ↦ ε * s) ε τ := by
    simpa using (hasDerivAt_id τ).const_mul ε
  have hcurve : HasDerivAt (fun s : ℝ ↦ (s, ε * s)) (1, ε) τ :=
    (hasDerivAt_id τ).prodMk hmul
  have hcomp :
      HasDerivAt (Function.uncurry X ∘ fun s : ℝ ↦ (s, ε * s)) (f' (1, ε)) τ :=
    hf.comp_hasDerivAt τ hcurve
  have hvec : (1, ε) = (1, 0) + ε • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, smul_eq_mul] at hcomp
  exact hcomp

/-- Second-order two-scale chain rule: if `X` is twice differentiable along `(τ, ε * τ)` with
partial derivatives `(d₀, d₁)` and mixed partial symmetry `f₁' (1, 0) = f₀' (0, 1)`, then
`d²/dτ² [X τ (ε * τ)] = f₀' (1, 0) + 2 * ε * f₀' (0, 1) + ε ^ 2 * f₁' (0, 1)`. -/
theorem hasDerivAt_twoScale_second_eval {X d₀ d₁ : ℝ → ℝ → ℝ}
    {f' : ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {f₀' f₁' : (ℝ × ℝ) →L[ℝ] ℝ} {ε τ : ℝ}
    (hX : ∀ s : ℝ, HasFDerivAt (Function.uncurry X) (f' s) (s, ε * s))
    (hd₀_eq : ∀ s : ℝ, (f' s) (1, 0) = d₀ s (ε * s))
    (hd₁_eq : ∀ s : ℝ, (f' s) (0, 1) = d₁ s (ε * s))
    (hd₀ : HasFDerivAt (Function.uncurry d₀) f₀' (τ, ε * τ))
    (hd₁ : HasFDerivAt (Function.uncurry d₁) f₁' (τ, ε * τ))
    (hmix : f₁' (1, 0) = f₀' (0, 1)) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun r ↦ X r (ε * r)) s)
      (f₀' (1, 0) + 2 * ε * f₀' (0, 1) + ε ^ 2 * f₁' (0, 1)) τ := by
  have heq : (fun s : ℝ ↦ deriv (fun r ↦ X r (ε * r)) s) =
      fun s : ℝ ↦ d₀ s (ε * s) + ε * d₁ s (ε * s) := by
    ext s
    rw [(hasDerivAt_twoScale_eval (hX s)).deriv, hd₀_eq s, hd₁_eq s]
  have h0_eval : HasDerivAt (fun s : ℝ ↦ d₀ s (ε * s)) (f₀' (1, 0) + ε * f₀' (0, 1)) τ :=
    hasDerivAt_twoScale_eval hd₀
  have h1_eval : HasDerivAt (fun s : ℝ ↦ d₁ s (ε * s)) (f₁' (1, 0) + ε * f₁' (0, 1)) τ :=
    hasDerivAt_twoScale_eval hd₁
  have hcomb :
      HasDerivAt (fun s : ℝ ↦ d₀ s (ε * s) + ε * d₁ s (ε * s))
        ((f₀' (1, 0) + ε * f₀' (0, 1)) + ε * (f₁' (1, 0) + ε * f₁' (0, 1))) τ :=
    h0_eval.add (h1_eval.const_mul ε)
  rw [heq]
  convert hcomb using 1
  rw [hmix]
  ring

end TwoScaleCalculus

/-! ### 2. Detuning Relation and Perturbation Hierarchy -/

section PerturbationHierarchy

/-- Normalized detuning parameter `σ = 2 * ω₀ * σTilde / ω ^ 2` for `ω = ω₀ + ε * σTilde`. -/
noncomputable def detuningParam (ω₀ ω σTilde : ℝ) : ℝ :=
  2 * ω₀ * σTilde / ω ^ 2

theorem detuningParam_def (ω₀ ω σTilde : ℝ) :
    detuningParam ω₀ ω σTilde = 2 * ω₀ * σTilde / ω ^ 2 := rfl

/-- Exact algebraic detuning expansion: for `ω = ω₀ + ε * σTilde` (`ω ≠ 0`),
`ω₀ ^ 2 / ω ^ 2 = 1 - ε * detuningParam ω₀ ω σTilde - ε ^ 2 * σTilde ^ 2 / ω ^ 2`. -/
theorem detuning_ratio_identity {ω₀ ω ε σTilde : ℝ} (hω : ω ≠ 0) (hrel : ω = ω₀ + ε * σTilde) :
    ω₀ ^ 2 / ω ^ 2 = 1 - ε * detuningParam ω₀ ω σTilde - ε ^ 2 * σTilde ^ 2 / ω ^ 2 := by
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hω₀ : ω₀ = ω - ε * σTilde := by linarith
  unfold detuningParam
  rw [hω₀]
  field_simp [hω2]
  ring

/-- First-order detuning recovery: if `ω₀ ^ 2 / ω ^ 2 = 1 - ε * σ` with `ε ≠ 0` and
`ω ≠ 0`, then `σ = (ω ^ 2 - ω₀ ^ 2) / (ε * ω ^ 2)`. -/
theorem detuning_eq_of_first_order {ω₀ ω ε σ : ℝ} (hε : ε ≠ 0) (hω : ω ≠ 0)
    (h1 : ω₀ ^ 2 / ω ^ 2 = 1 - ε * σ) :
    σ = (ω ^ 2 - ω₀ ^ 2) / (ε * ω ^ 2) := by
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have h3 : σ = (1 - ω₀ ^ 2 / ω ^ 2) / ε := eq_div_of_mul_eq hε (by linarith)
  rw [h3]
  field_simp [hε, hω2]

/-- Right-hand side of the first-order multiple-scales equation:
`-2 D₀ D₁ x₀ - Γ D₀ x₀ - h cos(2 τ₀ - ζ τ₀²) x₀ + Λ x₀³ - g x₀(τ₀ - β) + σ x₀`. -/
noncomputable def firstOrderRHS (Γ Λ h g β ζ σ : ℝ) (x₀ : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) : ℝ :=
  -2 * twoScaleD01 x₀ τ₀ τ₁ - Γ * twoScaleD0 x₀ τ₀ τ₁ -
    h * Real.cos (2 * τ₀ - ζ * τ₀ ^ 2) * x₀ τ₀ τ₁ +
    Λ * (x₀ τ₀ τ₁) ^ 3 - g * x₀ (τ₀ - β) τ₁ + σ * x₀ τ₀ τ₁

theorem firstOrderRHS_def (Γ Λ h g β ζ σ : ℝ) (x₀ : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    firstOrderRHS Γ Λ h g β ζ σ x₀ τ₀ τ₁ =
      -2 * twoScaleD01 x₀ τ₀ τ₁ - Γ * twoScaleD0 x₀ τ₀ τ₁ -
        h * Real.cos (2 * τ₀ - ζ * τ₀ ^ 2) * x₀ τ₀ τ₁ +
        Λ * (x₀ τ₀ τ₁) ^ 3 - g * x₀ (τ₀ - β) τ₁ + σ * x₀ τ₀ τ₁ := rfl

/-- Exact order-by-order perturbation decomposition of the dimensionless equation under
`x = x₀ + ε x₁` and `O(ε¹)` scaled parameters, separating the zeroth-order residual
`d00x₀ + x₀`, the first-order residual `d00x₁ + x₁ - rhs₁`, and the `O(ε²)` remainder. -/
theorem perturbation_order_decomposition
    (ε Γ₁ Λ₁ h₁ g₁ σ c x₀ x₀Del d0x₀ d1x₀ d00x₀ d01x₀ d11x₀
      x₁ x₁Del d0x₁ d1x₁ d00x₁ d01x₁ d11x₁ : ℝ) :
    let x := x₀ + ε * x₁
    let xDel := x₀Del + ε * x₁Del
    let dx := (d0x₀ + ε * d1x₀) + ε * (d0x₁ + ε * d1x₁)
    let ddx := (d00x₀ + 2 * ε * d01x₀ + ε ^ 2 * d11x₀) +
      ε * (d00x₁ + 2 * ε * d01x₁ + ε ^ 2 * d11x₁)
    let rhs₁ := -2 * d01x₀ - Γ₁ * d0x₀ - h₁ * c * x₀ + Λ₁ * x₀ ^ 3 - g₁ * x₀Del + σ * x₀
    let rem₂ := d11x₀ + 2 * d01x₁ + ε * d11x₁ + Γ₁ * (d1x₀ + d0x₁ + ε * d1x₁) +
      (h₁ * c - σ - ε * σ * h₁ * c) * x₁ - σ * h₁ * c * x₀ -
      Λ₁ * (3 * x₀ ^ 2 * x₁ + 3 * ε * x₀ * x₁ ^ 2 + ε ^ 2 * x₁ ^ 3) + g₁ * x₁Del
    ddx + (ε * Γ₁) * dx + (1 - ε * σ) * (1 + (ε * h₁) * c) * x -
      (ε * Λ₁) * x ^ 3 + (ε * g₁) * xDel =
      (d00x₀ + x₀) + ε * (d00x₁ + x₁ - rhs₁) + ε ^ 2 * rem₂ := by
  dsimp only
  ring

/-- Zeroth-order multiple-scales equation `D₀² x₀ + x₀ = 0`. -/
def IsZerothOrderSol (x₀ : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ₀ τ₁ : ℝ, twoScaleD00 x₀ τ₀ τ₁ + x₀ τ₀ τ₁ = 0

/-- First-order multiple-scales equation `D₀² x₁ + x₁ = firstOrderRHS`. -/
def IsFirstOrderSol (Γ Λ h g β ζ σ : ℝ) (x₀ x₁ : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ₀ τ₁ : ℝ, twoScaleD00 x₁ τ₀ τ₁ + x₁ τ₀ τ₁ = firstOrderRHS Γ Λ h g β ζ σ x₀ τ₀ τ₁

end PerturbationHierarchy

/-! ### 3. Zeroth-Order Ansatz and Slow-Flow System -/

section SlowFlowSystem

/-- Zeroth-order harmonic ansatz `x₀(τ₀, τ₁) = A(τ₁) * cos(τ₀ + η(τ₁))`. -/
noncomputable def zerothOrderAnsatz (A η : ℝ → ℝ) (τ₀ τ₁ : ℝ) : ℝ :=
  A τ₁ * Real.cos (τ₀ + η τ₁)

theorem zerothOrderAnsatz_def (A η : ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    zerothOrderAnsatz A η τ₀ τ₁ = A τ₁ * Real.cos (τ₀ + η τ₁) := rfl

@[simp, grind =]
theorem zerothOrderAnsatz_apply (A η : ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    zerothOrderAnsatz A η τ₀ τ₁ = A τ₁ * Real.cos (τ₀ + η τ₁) := rfl

/-- Fast first derivative of `zerothOrderAnsatz`:
`D₀ x₀(τ₀, τ₁) = -A(τ₁) * sin(τ₀ + η(τ₁))`. -/
theorem twoScaleD0_zerothOrderAnsatz (A η : ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    twoScaleD0 (zerothOrderAnsatz A η) τ₀ τ₁ = -A τ₁ * Real.sin (τ₀ + η τ₁) := by
  unfold twoScaleD0 zerothOrderAnsatz
  have h1 : HasDerivAt (fun s : ℝ ↦ s + η τ₁) 1 τ₀ := (hasDerivAt_id τ₀).add_const (η τ₁)
  have h2 : HasDerivAt (fun s : ℝ ↦ A τ₁ * Real.cos (s + η τ₁))
      (A τ₁ * (-Real.sin (τ₀ + η τ₁) * 1)) τ₀ := by
    convert ((Real.hasDerivAt_cos (τ₀ + η τ₁)).comp τ₀ h1).const_mul (A τ₁) using 1
    rfl
  rw [h2.deriv]
  ring

/-- The zeroth-order ansatz `x₀(τ₀, τ₁) = A(τ₁) * cos(τ₀ + η(τ₁))` solves `D₀² x₀ + x₀ = 0`
for every amplitude and phase profile `A, η : ℝ → ℝ`. -/
theorem isZerothOrderSol_zerothOrderAnsatz (A η : ℝ → ℝ) :
    IsZerothOrderSol (zerothOrderAnsatz A η) := by
  intro τ₀ τ₁
  unfold twoScaleD00
  have heq : (fun s : ℝ ↦ twoScaleD0 (zerothOrderAnsatz A η) s τ₁) =
      fun s : ℝ ↦ -A τ₁ * Real.sin (s + η τ₁) := by
    ext s
    exact twoScaleD0_zerothOrderAnsatz A η s τ₁
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ s + η τ₁) 1 τ₀ := (hasDerivAt_id τ₀).add_const (η τ₁)
  have h2 : HasDerivAt (fun s : ℝ ↦ -A τ₁ * Real.sin (s + η τ₁))
      (-A τ₁ * (Real.cos (τ₀ + η τ₁) * 1)) τ₀ := by
    convert ((Real.hasDerivAt_sin (τ₀ + η τ₁)).comp τ₀ h1).const_mul (-A τ₁) using 1
    rfl
  rw [h2.deriv, zerothOrderAnsatz_apply]
  ring

/-- Slow first derivative of `zerothOrderAnsatz`:
`D₁ x₀(τ₀, τ₁) = A'(τ₁) * cos(τ₀ + η(τ₁)) - A(τ₁) * η'(τ₁) * sin(τ₀ + η(τ₁))`. -/
theorem twoScaleD1_zerothOrderAnsatz {A η : ℝ → ℝ} {τ₁ : ℝ}
    (hA : HasDerivAt A (deriv A τ₁) τ₁) (hη : HasDerivAt η (deriv η τ₁) τ₁) (τ₀ : ℝ) :
    twoScaleD1 (zerothOrderAnsatz A η) τ₀ τ₁ =
      deriv A τ₁ * Real.cos (τ₀ + η τ₁) - A τ₁ * deriv η τ₁ * Real.sin (τ₀ + η τ₁) := by
  unfold twoScaleD1 zerothOrderAnsatz
  have h1 : HasDerivAt (fun s : ℝ ↦ τ₀ + η s) (deriv η τ₁) τ₁ := by
    simpa using hη.const_add τ₀
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (τ₀ + η s))
      (-Real.sin (τ₀ + η τ₁) * deriv η τ₁) τ₁ := by
    convert (Real.hasDerivAt_cos (τ₀ + η τ₁)).comp τ₁ h1 using 1
    rfl
  have hprod : HasDerivAt (fun s : ℝ ↦ A s * Real.cos (τ₀ + η s))
      (deriv A τ₁ * Real.cos (τ₀ + η τ₁) + A τ₁ * (-Real.sin (τ₀ + η τ₁) * deriv η τ₁)) τ₁ :=
    hA.mul hcos
  rw [hprod.deriv]
  ring

/-- Mixed fast-slow partial derivative of `zerothOrderAnsatz`:
`D₀ D₁ x₀(τ₀, τ₁) = -A'(τ₁) * sin(τ₀ + η(τ₁)) - A(τ₁) * η'(τ₁) * cos(τ₀ + η(τ₁))`. -/
theorem twoScaleD01_zerothOrderAnsatz {A η : ℝ → ℝ} {τ₁ : ℝ}
    (hA : HasDerivAt A (deriv A τ₁) τ₁) (hη : HasDerivAt η (deriv η τ₁) τ₁) (τ₀ : ℝ) :
    twoScaleD01 (zerothOrderAnsatz A η) τ₀ τ₁ =
      -deriv A τ₁ * Real.sin (τ₀ + η τ₁) - A τ₁ * deriv η τ₁ * Real.cos (τ₀ + η τ₁) := by
  unfold twoScaleD01
  have heq : (fun s : ℝ ↦ twoScaleD1 (zerothOrderAnsatz A η) s τ₁) =
      fun s : ℝ ↦ deriv A τ₁ * Real.cos (s + η τ₁) - A τ₁ * deriv η τ₁ * Real.sin (s + η τ₁) := by
    ext s
    exact twoScaleD1_zerothOrderAnsatz hA hη s
  rw [heq]
  have hs : HasDerivAt (fun s : ℝ ↦ s + η τ₁) 1 τ₀ := (hasDerivAt_id τ₀).add_const (η τ₁)
  have hd1 : HasDerivAt (fun s : ℝ ↦ deriv A τ₁ * Real.cos (s + η τ₁))
      (deriv A τ₁ * (-Real.sin (τ₀ + η τ₁) * 1)) τ₀ := by
    convert ((Real.hasDerivAt_cos (τ₀ + η τ₁)).comp τ₀ hs).const_mul (deriv A τ₁) using 1
    rfl
  have hd2 : HasDerivAt (fun s : ℝ ↦ A τ₁ * deriv η τ₁ * Real.sin (s + η τ₁))
      (A τ₁ * deriv η τ₁ * (Real.cos (τ₀ + η τ₁) * 1)) τ₀ := by
    convert ((Real.hasDerivAt_sin (τ₀ + η τ₁)).comp τ₀ hs).const_mul (A τ₁ * deriv η τ₁) using 1
    rfl
  have hsub :
      HasDerivAt (fun s : ℝ ↦ deriv A τ₁ * Real.cos (s + η τ₁) -
        A τ₁ * deriv η τ₁ * Real.sin (s + η τ₁))
        (deriv A τ₁ * (-Real.sin (τ₀ + η τ₁) * 1) -
          A τ₁ * deriv η τ₁ * (Real.cos (τ₀ + η τ₁) * 1)) τ₀ :=
    hd1.sub hd2
  rw [hsub.deriv]
  ring

/-- Time-varying phase difference `ψ = η(τ₁) + ζ * τ₀ ^ 2 / 2`. -/
noncomputable def slowPhaseDiff (η : ℝ → ℝ) (ζ τ₀ τ₁ : ℝ) : ℝ :=
  η τ₁ + ζ * τ₀ ^ 2 / 2

theorem slowPhaseDiff_def (η : ℝ → ℝ) (ζ τ₀ τ₁ : ℝ) :
    slowPhaseDiff η ζ τ₀ τ₁ = η τ₁ + ζ * τ₀ ^ 2 / 2 := rfl

/-- Secular coefficient of `sin(τ₀ + η)` in `firstOrderRHS`. -/
noncomputable def secularSinCoeff (Γ h g β A dA ψ : ℝ) : ℝ :=
  2 * dA + Γ * A - h * A / 2 * Real.sin (2 * ψ) - g * A * Real.sin β

/-- Secular coefficient of `cos(τ₀ + η)` in `firstOrderRHS`. -/
noncomputable def secularCosCoeff (Λ h g β σ A dη ψ : ℝ) : ℝ :=
  2 * A * dη - h * A / 2 * Real.cos (2 * ψ) + 3 * Λ * A ^ 3 / 4 - g * A * Real.cos β + σ * A

private lemma trig_parametric_product (θ ψ : ℝ) :
    Real.cos (2 * θ - 2 * ψ) * Real.cos θ =
      (1 / 2) * Real.cos (2 * ψ) * Real.cos θ +
      (1 / 2) * Real.sin (2 * ψ) * Real.sin θ +
      (1 / 2) * Real.cos (3 * θ - 2 * ψ) := by
  have hsub : Real.cos ((2 * θ - 2 * ψ) - θ) =
      Real.cos (2 * θ - 2 * ψ) * Real.cos θ + Real.sin (2 * θ - 2 * ψ) * Real.sin θ :=
    Real.cos_sub (2 * θ - 2 * ψ) θ
  have hadd : Real.cos ((2 * θ - 2 * ψ) + θ) =
      Real.cos (2 * θ - 2 * ψ) * Real.cos θ - Real.sin (2 * θ - 2 * ψ) * Real.sin θ :=
    Real.cos_add (2 * θ - 2 * ψ) θ
  have h2 : (2 * θ - 2 * ψ) - θ = θ - 2 * ψ := by ring
  have h3 : (2 * θ - 2 * ψ) + θ = 3 * θ - 2 * ψ := by ring
  rw [h2, Real.cos_sub] at hsub
  rw [h3] at hadd
  linarith

private lemma trig_cubic_cos (θ : ℝ) :
    Real.cos θ ^ 3 = (3 / 4) * Real.cos θ + (1 / 4) * Real.cos (3 * θ) := by
  have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  linarith

/-- Exact harmonic decomposition of the first-order forcing: substituting
`x₀(τ₀, τ₁) = A(τ₁) * cos(τ₀ + η(τ₁))` into `firstOrderRHS` yields the resonant
`sin(τ₀ + η)` and `cos(τ₀ + η)` secular terms plus the non-resonant third harmonics. -/
theorem firstOrderRHS_zerothOrderAnsatz_eq
    (Γ Λ h g β ζ σ : ℝ) {A η : ℝ → ℝ} {τ₁ : ℝ}
    (hA : HasDerivAt A (deriv A τ₁) τ₁) (hη : HasDerivAt η (deriv η τ₁) τ₁) (τ₀ : ℝ) :
    let θ := τ₀ + η τ₁
    let ψ := slowPhaseDiff η ζ τ₀ τ₁
    firstOrderRHS Γ Λ h g β ζ σ (zerothOrderAnsatz A η) τ₀ τ₁ =
      secularSinCoeff Γ h g β (A τ₁) (deriv A τ₁) ψ * Real.sin θ +
      secularCosCoeff Λ h g β σ (A τ₁) (deriv η τ₁) ψ * Real.cos θ -
      h * A τ₁ / 2 * Real.cos (3 * θ - 2 * ψ) +
      Λ * (A τ₁) ^ 3 / 4 * Real.cos (3 * θ) := by
  dsimp only
  unfold firstOrderRHS secularSinCoeff secularCosCoeff slowPhaseDiff
  rw [twoScaleD01_zerothOrderAnsatz hA hη τ₀, twoScaleD0_zerothOrderAnsatz A η τ₀ τ₁,
    zerothOrderAnsatz_apply, zerothOrderAnsatz_apply]
  have harg1 : 2 * τ₀ - ζ * τ₀ ^ 2 = 2 * (τ₀ + η τ₁) - 2 * (η τ₁ + ζ * τ₀ ^ 2 / 2) := by ring
  have harg2 : τ₀ - β + η τ₁ = (τ₀ + η τ₁) - β := by ring
  rw [harg1, harg2, Real.cos_sub (τ₀ + η τ₁) β, mul_pow, trig_cubic_cos (τ₀ + η τ₁)]
  have hprod := trig_parametric_product (τ₀ + η τ₁) (η τ₁ + ζ * τ₀ ^ 2 / 2)
  calc
    -2 * (-deriv A τ₁ * Real.sin (τ₀ + η τ₁) - A τ₁ * deriv η τ₁ * Real.cos (τ₀ + η τ₁)) -
      Γ * (-A τ₁ * Real.sin (τ₀ + η τ₁)) -
      h * Real.cos (2 * (τ₀ + η τ₁) - 2 * (η τ₁ + ζ * τ₀ ^ 2 / 2)) *
        (A τ₁ * Real.cos (τ₀ + η τ₁)) +
      Λ * (A τ₁ ^ 3 * ((3 / 4) * Real.cos (τ₀ + η τ₁) + (1 / 4) * Real.cos (3 * (τ₀ + η τ₁)))) -
      g * (A τ₁ * (Real.cos (τ₀ + η τ₁) * Real.cos β + Real.sin (τ₀ + η τ₁) * Real.sin β)) +
      σ * (A τ₁ * Real.cos (τ₀ + η τ₁))
      =
      -2 * (-deriv A τ₁ * Real.sin (τ₀ + η τ₁) - A τ₁ * deriv η τ₁ * Real.cos (τ₀ + η τ₁)) -
      Γ * (-A τ₁ * Real.sin (τ₀ + η τ₁)) -
      h * A τ₁ * (Real.cos (2 * (τ₀ + η τ₁) - 2 * (η τ₁ + ζ * τ₀ ^ 2 / 2)) *
        Real.cos (τ₀ + η τ₁)) +
      Λ * A τ₁ ^ 3 * ((3 / 4) * Real.cos (τ₀ + η τ₁) + (1 / 4) * Real.cos (3 * (τ₀ + η τ₁))) -
      g * (A τ₁ * (Real.cos (τ₀ + η τ₁) * Real.cos β + Real.sin (τ₀ + η τ₁) * Real.sin β)) +
      σ * (A τ₁ * Real.cos (τ₀ + η τ₁)) := by ring
    _ =
      (2 * deriv A τ₁ + Γ * A τ₁ - h * A τ₁ / 2 * Real.sin (2 * (η τ₁ + ζ * τ₀ ^ 2 / 2)) -
        g * A τ₁ * Real.sin β) * Real.sin (τ₀ + η τ₁) +
      (2 * A τ₁ * deriv η τ₁ - h * A τ₁ / 2 * Real.cos (2 * (η τ₁ + ζ * τ₀ ^ 2 / 2)) +
        3 * Λ * A τ₁ ^ 3 / 4 - g * A τ₁ * Real.cos β + σ * A τ₁) * Real.cos (τ₀ + η τ₁) -
      h * A τ₁ / 2 * Real.cos (3 * (τ₀ + η τ₁) - 2 * (η τ₁ + ζ * τ₀ ^ 2 / 2)) +
      Λ * A τ₁ ^ 3 / 4 * Real.cos (3 * (τ₀ + η τ₁)) := by
        rw [hprod]
        ring

/-- Slow-flow amplitude vector field `F₁(A, ψ)`:
`-Γ A / 2 + h A / 4 * sin(2 ψ) + g A / 2 * sin β`. -/
noncomputable def slowFlowF1 (Γ h g β A ψ : ℝ) : ℝ :=
  -Γ * A / 2 + h * A / 4 * Real.sin (2 * ψ) + g * A / 2 * Real.sin β

/-- Slow-flow phase vector field `F₂(A, ψ)`:
`ζ τ₀ - 3 Λ A² / 8 - σ / 2 + h / 4 * cos(2 ψ) + g / 2 * cos β`. -/
noncomputable def slowFlowF2 (Λ h g β ζ σ τ₀ A ψ : ℝ) : ℝ :=
  ζ * τ₀ - 3 * Λ * A ^ 2 / 8 - σ / 2 + h / 4 * Real.cos (2 * ψ) + g / 2 * Real.cos β

theorem slowFlowF1_def (Γ h g β A ψ : ℝ) :
    slowFlowF1 Γ h g β A ψ =
      -Γ * A / 2 + h * A / 4 * Real.sin (2 * ψ) + g * A / 2 * Real.sin β := rfl

theorem slowFlowF2_def (Λ h g β ζ σ τ₀ A ψ : ℝ) :
    slowFlowF2 Λ h g β ζ σ τ₀ A ψ =
      ζ * τ₀ - 3 * Λ * A ^ 2 / 8 - σ / 2 + h / 4 * Real.cos (2 * ψ) + g / 2 * Real.cos β := rfl

/-- Secular-term cancellation equivalence: for nonzero amplitude `A ≠ 0` and slow phase derivative
`dψ = dη + ζ * τ₀`, vanishing of both secular coefficients holds if and only if `(dA, dψ)`
satisfies the slow-flow system `dA = slowFlowF1 Γ h g β A ψ` and
`dψ = slowFlowF2 Λ h g β ζ σ τ₀ A ψ`. -/
theorem secular_vanish_iff_slowFlow
    {Γ Λ h g β ζ σ τ₀ A dA dη ψ : ℝ} (hA : A ≠ 0) :
    secularSinCoeff Γ h g β A dA ψ = 0 ∧ secularCosCoeff Λ h g β σ A dη ψ = 0 ↔
      dA = slowFlowF1 Γ h g β A ψ ∧ dη + ζ * τ₀ = slowFlowF2 Λ h g β ζ σ τ₀ A ψ := by
  unfold secularSinCoeff secularCosCoeff slowFlowF1 slowFlowF2
  constructor
  · rintro ⟨hsin, hcos⟩
    refine ⟨by linarith, ?_⟩
    have hcos' : A * (2 * dη - h / 2 * Real.cos (2 * ψ) + 3 * Λ * A ^ 2 / 4 -
        g * Real.cos β + σ) = 0 := by
      linarith
    rcases mul_eq_zero.mp hcos' with hA0 | hlin
    · exact absurd hA0 hA
    · linarith
  · rintro ⟨hdA, hdψ⟩
    refine ⟨by linarith, ?_⟩
    have hlin : 2 * dη - h / 2 * Real.cos (2 * ψ) + 3 * Λ * A ^ 2 / 4 -
        g * Real.cos β + σ = 0 := by
      linarith
    calc
      2 * A * dη - h * A / 2 * Real.cos (2 * ψ) + 3 * Λ * A ^ 3 / 4 -
          g * A * Real.cos β + σ * A
        = A * (2 * dη - h / 2 * Real.cos (2 * ψ) + 3 * Λ * A ^ 2 / 4 -
            g * Real.cos β + σ) := by ring
      _ = A * 0 := by rw [hlin]
      _ = 0 := mul_zero A

end SlowFlowSystem

/-! ### 4. Quasi-Steady Fixed Points, Detuning, and Amplitude -/

section QuasiSteadyFixedPoints

/-- `(Â, ψhat)` is a quasi-steady fixed point of the slow-flow system at fast time `τ₀` if
`slowFlowF1 Γ h g β Â ψhat = 0` and `slowFlowF2 Λ h g β ζ σ τ₀ Â ψhat = 0`. -/
def IsQuasiSteadyFixedPoint (Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ) : Prop :=
  slowFlowF1 Γ h g β Ahat ψhat = 0 ∧ slowFlowF2 Λ h g β ζ σ τ₀ Ahat ψhat = 0

theorem isQuasiSteadyFixedPoint_def (Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ) :
    IsQuasiSteadyFixedPoint Λ Γ h g β ζ σ τ₀ Ahat ψhat =
      (slowFlowF1 Γ h g β Ahat ψhat = 0 ∧ slowFlowF2 Λ h g β ζ σ τ₀ Ahat ψhat = 0) := rfl

@[simp, grind =]
theorem isQuasiSteadyFixedPoint_iff (Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ) :
    IsQuasiSteadyFixedPoint Λ Γ h g β ζ σ τ₀ Ahat ψhat ↔
      slowFlowF1 Γ h g β Ahat ψhat = 0 ∧ slowFlowF2 Λ h g β ζ σ τ₀ Ahat ψhat = 0 := Iff.rfl

/-- At a nontrivial (`Â ≠ 0`) quasi-steady fixed point,
`(h / 4) sin(2 ψhat) = (Γ - g sin β) / 2`. -/
theorem IsQuasiSteadyFixedPoint.quarter_h_mul_sin_eq
    {Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ}
    (hfp : IsQuasiSteadyFixedPoint Λ Γ h g β ζ σ τ₀ Ahat ψhat) (hA : Ahat ≠ 0) :
    h / 4 * Real.sin (2 * ψhat) = (Γ - g * Real.sin β) / 2 := by
  have h1 : Ahat * (-Γ / 2 + h / 4 * Real.sin (2 * ψhat) + g / 2 * Real.sin β) = 0 := by
    have := hfp.1
    unfold slowFlowF1 at this
    linarith
  rcases mul_eq_zero.mp h1 with hA0 | hlin
  · exact absurd hA0 hA
  · linarith

/-- At any quasi-steady fixed point,
`(h / 4) cos(2 ψhat) = (3 Λ Â² / 4 + σ - 2 ζ τ₀ - g cos β) / 2`. -/
theorem IsQuasiSteadyFixedPoint.quarter_h_mul_cos_eq
    {Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ}
    (hfp : IsQuasiSteadyFixedPoint Λ Γ h g β ζ σ τ₀ Ahat ψhat) :
    h / 4 * Real.cos (2 * ψhat) =
      (3 * Λ * Ahat ^ 2 / 4 + σ - 2 * ζ * τ₀ - g * Real.cos β) / 2 := by
  have := hfp.2
  unfold slowFlowF2 at this
  linarith

/-- Dimensionless Pythagorean detuning elimination: at a nontrivial (`Â ≠ 0`) quasi-steady
fixed point,
`(σ - (2 ζ τ₀ + g cos β - 3 Λ Â² / 4)) ^ 2 = (h ^ 2 - 4 * (Γ - g sin β) ^ 2) / 4`. -/
theorem IsQuasiSteadyFixedPoint.detuning_sq_eq
    {Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ}
    (hfp : IsQuasiSteadyFixedPoint Λ Γ h g β ζ σ τ₀ Ahat ψhat) (hA : Ahat ≠ 0) :
    (σ - (2 * ζ * τ₀ + g * Real.cos β - 3 * Λ * Ahat ^ 2 / 4)) ^ 2 =
      (h ^ 2 - 4 * (Γ - g * Real.sin β) ^ 2) / 4 := by
  have hsin := hfp.quarter_h_mul_sin_eq hA
  have hcos := hfp.quarter_h_mul_cos_eq
  have hpyth := Real.sin_sq_add_cos_sq (2 * ψhat)
  have hsum :
      (h / 4 * Real.sin (2 * ψhat)) ^ 2 + (h / 4 * Real.cos (2 * ψhat)) ^ 2 = (h / 4) ^ 2 := by
    calc
      (h / 4 * Real.sin (2 * ψhat)) ^ 2 + (h / 4 * Real.cos (2 * ψhat)) ^ 2
          = (h / 4) ^ 2 * (Real.sin (2 * ψhat) ^ 2 + Real.cos (2 * ψhat) ^ 2) := by ring
      _ = (h / 4) ^ 2 * 1 := by rw [hpyth]
      _ = (h / 4) ^ 2 := mul_one _
  rw [hsin, hcos] at hsum
  linarith

/-- Quasi-steady detuning relation in fast-time variable `τ₀`: substituting physical parameters
`Γ = γ / ω`, `Λ = α / ω²`, `g = k / ω²`, `β = ω βbar`, `ζ = μ / ω²` (`ω ≠ 0`) at a nontrivial
quasi-steady fixed point yields the two analytical detuning branches
`σ = (1 / ω²) * ((2 μ τ₀ + k cos(ω βbar) - 3 α Â² / 4) ±`
`(1 / 2) √(ω⁴ h² - 4 (ω γ - k sin(ω βbar))²))`. -/
theorem IsQuasiSteadyFixedPoint.detuning_physical_branches
    {γ ω α h k βbar μ σ τ₀ Ahat ψhat : ℝ} (hω : ω ≠ 0) (hA : Ahat ≠ 0)
    (hfp : IsQuasiSteadyFixedPoint (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar)
      (μ / ω ^ 2) σ τ₀ Ahat ψhat) :
    let rad := Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2)
    let center := 2 * μ * τ₀ + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4
    σ = (1 / ω ^ 2) * (center + (1 / 2) * rad) ∨
      σ = (1 / ω ^ 2) * (center - (1 / 2) * rad) := by
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hω4 : ω ^ 4 ≠ 0 := pow_ne_zero 4 hω
  have hsq := hfp.detuning_sq_eq hA
  have hphys :
      (ω ^ 2 * σ - (2 * μ * τ₀ + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4)) ^ 2 =
        ((1 / 2) * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2)) ^ 2 := by
    have hnonneg : 0 ≤ ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2 := by
      have hrhs :
          ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2 =
            4 * ω ^ 4 * ((h ^ 2 - 4 * (γ / ω - k / ω ^ 2 * Real.sin (ω * βbar)) ^ 2) / 4) := by
        field_simp [hω, hω2, hω4]
      rw [hrhs, ← hsq]
      positivity
    rw [mul_pow, Real.sq_sqrt hnonneg]
    have hlhs :
        (ω ^ 2 * σ - (2 * μ * τ₀ + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4)) ^ 2 =
          ω ^ 4 * (σ - (2 * (μ / ω ^ 2) * τ₀ + (k / ω ^ 2) * Real.cos (ω * βbar) -
            3 * (α / ω ^ 2) * Ahat ^ 2 / 4)) ^ 2 := by
      field_simp [hω2, hω4]
    rw [hlhs, hsq]
    field_simp [hω, hω2, hω4]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hphys with hpos | hneg
  · left
    have hmul : ω ^ 2 * σ =
        2 * μ * τ₀ + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4 +
          1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2) := by
      linarith
    calc
      σ = (ω ^ 2 * σ) / ω ^ 2 := by field_simp [hω2]
      _ = (1 / ω ^ 2) * (2 * μ * τ₀ + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4 +
            1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2)) := by
          rw [hmul]; ring
  · right
    have hmul : ω ^ 2 * σ =
        2 * μ * τ₀ + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4 -
          1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2) := by
      linarith
    calc
      σ = (ω ^ 2 * σ) / ω ^ 2 := by field_simp [hω2]
      _ = (1 / ω ^ 2) * (2 * μ * τ₀ + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4 -
            1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2)) := by
          rw [hmul]; ring

/-- Quasi-steady detuning relation in physical time `t` (`τ₀ = ω * t`):
`σ = (1 / ω²) * ((2 μ (ω t) + k cos(ω βbar) - 3 α Â² / 4) ±`
`(1 / 2) √(ω⁴ h² - 4 (ω γ - k sin(ω βbar))²))`. -/
theorem IsQuasiSteadyFixedPoint.detuning_physical_branches_of_time
    {γ ω α h k βbar μ σ t τ₀ Ahat ψhat : ℝ} (hω : ω ≠ 0) (hA : Ahat ≠ 0) (hτ : τ₀ = ω * t)
    (hfp : IsQuasiSteadyFixedPoint (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar)
      (μ / ω ^ 2) σ τ₀ Ahat ψhat) :
    let rad := Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2)
    let center := 2 * μ * (ω * t) + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4
    σ = (1 / ω ^ 2) * (center + (1 / 2) * rad) ∨
      σ = (1 / ω ^ 2) * (center - (1 / 2) * rad) := by
  simpa [hτ] using hfp.detuning_physical_branches hω hA

/-- Quasi-steady squared-amplitude formula in fast-time variable `τ₀`: combining the detuning
branches with `ω₀² / ω² = 1 - ε σ` (`ε ≠ 0`, `α ≠ 0`, `ω ≠ 0`) yields
`Â² = (4 / (3 α)) * (2 μ τ₀ + k cos(ω βbar) ± (1 / 2) √(ω⁴ h² - 4 (ω γ - k sin(ω βbar))²) -`
`(ω² - ω₀²) / ε)`. -/
theorem IsQuasiSteadyFixedPoint.amplitude_sq_physical_branches
    {γ ω₀ ω ε α h k βbar μ σ τ₀ Ahat ψhat : ℝ}
    (hω : ω ≠ 0) (hε : ε ≠ 0) (hα : α ≠ 0) (hA : Ahat ≠ 0)
    (hdet : ω₀ ^ 2 / ω ^ 2 = 1 - ε * σ)
    (hfp : IsQuasiSteadyFixedPoint (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar)
      (μ / ω ^ 2) σ τ₀ Ahat ψhat) :
    let rad := Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2)
    Ahat ^ 2 = (4 / (3 * α)) *
      (2 * μ * τ₀ + k * Real.cos (ω * βbar) + (1 / 2) * rad - (ω ^ 2 - ω₀ ^ 2) / ε) ∨
    Ahat ^ 2 = (4 / (3 * α)) *
      (2 * μ * τ₀ + k * Real.cos (ω * βbar) - (1 / 2) * rad - (ω ^ 2 - ω₀ ^ 2) / ε) := by
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hσ_eq : ω ^ 2 * σ = (ω ^ 2 - ω₀ ^ 2) / ε := by
    rw [detuning_eq_of_first_order hε hω hdet]
    field_simp [hε, hω2]
  rcases hfp.detuning_physical_branches hω hA with hplus | hminus
  · left
    have hmul : (ω ^ 2 - ω₀ ^ 2) / ε =
        2 * μ * τ₀ + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4 +
          1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2) := by
      rw [← hσ_eq, hplus]
      field_simp [hω2]
    have h3α : 3 * α * Ahat ^ 2 = 4 *
        (2 * μ * τ₀ + k * Real.cos (ω * βbar) +
          1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2) -
          (ω ^ 2 - ω₀ ^ 2) / ε) := by
      linarith
    calc
      Ahat ^ 2 = (3 * α * Ahat ^ 2) / (3 * α) := by field_simp [hα]
      _ = (4 / (3 * α)) *
            (2 * μ * τ₀ + k * Real.cos (ω * βbar) +
              1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2) -
              (ω ^ 2 - ω₀ ^ 2) / ε) := by
          rw [h3α]; ring
  · right
    have hmul : (ω ^ 2 - ω₀ ^ 2) / ε =
        2 * μ * τ₀ + k * Real.cos (ω * βbar) - 3 * α * Ahat ^ 2 / 4 -
          1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2) := by
      rw [← hσ_eq, hminus]
      field_simp [hω2]
    have h3α : 3 * α * Ahat ^ 2 = 4 *
        (2 * μ * τ₀ + k * Real.cos (ω * βbar) -
          1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2) -
          (ω ^ 2 - ω₀ ^ 2) / ε) := by
      linarith
    calc
      Ahat ^ 2 = (3 * α * Ahat ^ 2) / (3 * α) := by field_simp [hα]
      _ = (4 / (3 * α)) *
            (2 * μ * τ₀ + k * Real.cos (ω * βbar) -
              1 / 2 * Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2) -
              (ω ^ 2 - ω₀ ^ 2) / ε) := by
          rw [h3α]; ring

/-- Quasi-steady squared-amplitude formula in physical time `t` (`τ₀ = ω * t`):
`Â² = (4 / (3 α)) * (2 μ (ω t) + k cos(ω βbar) ± (1 / 2) √(ω⁴ h² - 4 (ω γ - k sin(ω βbar))²) -`
`(ω² - ω₀²) / ε)`. -/
theorem IsQuasiSteadyFixedPoint.amplitude_sq_physical_branches_of_time
    {γ ω₀ ω ε α h k βbar μ σ t τ₀ Ahat ψhat : ℝ}
    (hω : ω ≠ 0) (hε : ε ≠ 0) (hα : α ≠ 0) (hA : Ahat ≠ 0) (hτ : τ₀ = ω * t)
    (hdet : ω₀ ^ 2 / ω ^ 2 = 1 - ε * σ)
    (hfp : IsQuasiSteadyFixedPoint (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar)
      (μ / ω ^ 2) σ τ₀ Ahat ψhat) :
    let rad := Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2)
    Ahat ^ 2 = (4 / (3 * α)) *
      (2 * μ * (ω * t) + k * Real.cos (ω * βbar) + (1 / 2) * rad - (ω ^ 2 - ω₀ ^ 2) / ε) ∨
    Ahat ^ 2 = (4 / (3 * α)) *
      (2 * μ * (ω * t) + k * Real.cos (ω * βbar) - (1 / 2) * rad - (ω ^ 2 - ω₀ ^ 2) / ε) := by
  simpa [hτ] using hfp.amplitude_sq_physical_branches hω hε hα hA hdet

/-- Non-degenerate counterexample showing that the unscaled radical `± √(...)` (without the
factor `1 / 2`) fails both the detuning relation and the squared-amplitude relation on strictly
positive physical parameters (`ω = 1, ω₀ = 1/2, ε = 1/2, γ = 1, α = 1, h = 1/2, k = 1,`
`βbar = π / 2, μ = 1, τ₀ = 1, Ahat = 1, ψhat = 0, σ = 3 / 2`, satisfying
`ω₀ ^ 2 / ω ^ 2 = 1 - ε * σ` and `0 < h < 1`). -/
theorem errata_eq12_missing_half_factor :
    let rad := Real.sqrt
      (1 ^ 4 * (1 / 2 : ℝ) ^ 2 - 4 * (1 * 1 - 1 * Real.sin (1 * (Real.pi / 2))) ^ 2)
    let center := 2 * 1 * 1 + 1 * Real.cos (1 * (Real.pi / 2)) - 3 * 1 * 1 ^ 2 / 4
    let ampCenter :=
      2 * 1 * 1 + 1 * Real.cos (1 * (Real.pi / 2)) - (1 ^ 2 - (1 / 2 : ℝ) ^ 2) / (1 / 2)
    IsQuasiSteadyFixedPoint (1 / 1 ^ 2) (1 / 1) (1 / 2) (1 / 1 ^ 2) (1 * (Real.pi / 2))
        (1 / 1 ^ 2) (3 / 2) 1 1 0 ∧
      ((1 / 2 : ℝ) ^ 2 / 1 ^ 2 = 1 - (1 / 2) * (3 / 2)) ∧
      ((3 / 2 : ℝ) ≠ (1 / 1 ^ 2) * (center + rad)) ∧
      ((3 / 2 : ℝ) ≠ (1 / 1 ^ 2) * (center - rad)) ∧
      ((1 : ℝ) ^ 2 ≠ (4 / (3 * 1)) * (ampCenter + rad)) ∧
      ((1 : ℝ) ^ 2 ≠ (4 / (3 * 1)) * (ampCenter - rad)) := by
  dsimp only
  have hrad :
      Real.sqrt (1 ^ 4 * (1 / 2 : ℝ) ^ 2 -
          4 * (1 * 1 - 1 * Real.sin (1 * (Real.pi / 2))) ^ 2) = 1 / 2 := by
    simp only [one_mul, Real.sin_pi_div_two]
    have hsq : (1 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 2 - 4 * (1 - 1) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isQuasiSteadyFixedPoint_iff, slowFlowF1_def, slowFlowF2_def]
    simp only [one_mul, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · rw [hrad]
    simp only [one_mul, Real.cos_pi_div_two]
    norm_num
  · rw [hrad]
    simp only [one_mul, Real.cos_pi_div_two]
    norm_num
  · rw [hrad]
    simp only [one_mul, Real.cos_pi_div_two]
    norm_num
  · rw [hrad]
    simp only [one_mul, Real.cos_pi_div_two]
    norm_num

/-- Non-degenerate counterexample showing that replacing `2 * μ * τ₀ = 2 * μ * (ω * t)` by
`2 * μ * t` fails both the detuning relation and the squared-amplitude relation (even with the
correct `1 / 2` radical factor) whenever `ω ≠ 1`, `μ ≠ 0`, `t ≠ 0`, witnessed at
`ω = 1 / 2, ω₀ = 1 / 4, ε = 3 / 5, γ = 1 / 2, α = 1, h = 1 / 2, k = 1 / 4, βbar = π,`
`μ = 1, t = 1, τ₀ = ω * t = 1 / 2, Ahat = 1, ψhat = 0, σ = 5 / 4`. -/
theorem errata_eq12_eq13_missing_omega_factor :
    let ω : ℝ := 1 / 2
    let ω₀ : ℝ := 1 / 4
    let ε : ℝ := 3 / 5
    let γ : ℝ := 1 / 2
    let α : ℝ := 1
    let h : ℝ := 1 / 2
    let k : ℝ := 1 / 4
    let βbar : ℝ := Real.pi
    let μ : ℝ := 1
    let t : ℝ := 1
    let σ : ℝ := 5 / 4
    let rad := Real.sqrt (ω ^ 4 * h ^ 2 - 4 * (ω * γ - k * Real.sin (ω * βbar)) ^ 2)
    let litCenter := 2 * μ * t + k * Real.cos (ω * βbar) - 3 * α * 1 ^ 2 / 4
    let litAmpCenter := 2 * μ * t + k * Real.cos (ω * βbar) - (ω ^ 2 - ω₀ ^ 2) / ε
    IsQuasiSteadyFixedPoint (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar)
        (μ / ω ^ 2) σ (ω * t) 1 0 ∧
      (ω₀ ^ 2 / ω ^ 2 = 1 - ε * σ) ∧
      (σ ≠ (1 / ω ^ 2) * (litCenter + (1 / 2) * rad)) ∧
      (σ ≠ (1 / ω ^ 2) * (litCenter - (1 / 2) * rad)) ∧
      ((1 : ℝ) ^ 2 ≠ (4 / (3 * α)) * (litAmpCenter + (1 / 2) * rad)) ∧
      ((1 : ℝ) ^ 2 ≠ (4 / (3 * α)) * (litAmpCenter - (1 / 2) * rad)) := by
  dsimp only
  have harg : (1 / 2 : ℝ) * Real.pi = Real.pi / 2 := by ring
  have hrad :
      Real.sqrt ((1 / 2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 2 -
          4 * ((1 / 2 : ℝ) * (1 / 2) - (1 / 4) * Real.sin ((1 / 2 : ℝ) * Real.pi)) ^ 2) =
        1 / 8 := by
    rw [harg, Real.sin_pi_div_two]
    have hsq : (1 / 2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 2 -
        4 * ((1 / 2 : ℝ) * (1 / 2) - (1 / 4) * 1) ^ 2 = (1 / 8 : ℝ) ^ 2 := by
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isQuasiSteadyFixedPoint_iff, slowFlowF1_def, slowFlowF2_def]
    rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · rw [hrad, harg, Real.cos_pi_div_two]
    norm_num
  · rw [hrad, harg, Real.cos_pi_div_two]
    norm_num
  · rw [hrad, harg, Real.cos_pi_div_two]
    norm_num
  · rw [hrad, harg, Real.cos_pi_div_two]
    norm_num

end QuasiSteadyFixedPoints

end Papers.arxiv_2411_10105
