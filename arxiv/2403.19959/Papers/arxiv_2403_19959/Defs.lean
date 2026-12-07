module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2403_19959.DeterministicIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19959.ItoChainRule

/-!
# Spatial Differential Operators, SPDE Solution Predicates, and Interval Bridges

This module defines the variable-coefficient spatial KdV–Burgers and linear KdV differential
operators, global and `[t₀, T]`-localized classical Brownian Itô-process SPDE solution predicates
for equations `(1.1)`–`(1.3)` of Adjibi et al., *Exact Solutions of Stochastic Burgers-KdV Equation
with Variable Coefficients* (`arXiv:2403.19959v1`), and interval-restriction stochastic-calculus
bridges used across the advection, additive, and multiplicative noise reductions.

## Main declarations

* `Papers.arxiv_2403_19959.kdvBurgersSpatialOp`, `Papers.arxiv_2403_19959.linearKdVSpatialOp`
* `Papers.arxiv_2403_19959.restrictIcc`
* `Papers.arxiv_2403_19959.SolvesAdvectionKdVBurgersSPDE`,
  `Papers.arxiv_2403_19959.SolvesAdditiveKdVBurgersSPDE`,
  `Papers.arxiv_2403_19959.SolvesMultiplicativeLinearKdVSPDE`
* `Papers.arxiv_2403_19959.SolvesAdvectionKdVBurgersSPDEOn`,
  `Papers.arxiv_2403_19959.SolvesAdditiveKdVBurgersSPDEOn`,
  `Papers.arxiv_2403_19959.SolvesMultiplicativeLinearKdVSPDEOn`

## Source correspondence

* `main.tex` (`arXiv:2403.19959v1`, Section 1):
  equations Eq. (1.1) (lines 125–129), Eq. (1.2) (lines 130–136), and Eq. (1.3)
  (lines 137–143).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2403_19959

/-! ### 1. Spatial Differential Operators, Clamping Extension, and SPDE Predicates -/

section SpatialOperatorsAndPredicates

/-- Variable-coefficient KdV–Burgers spatial differential operator
`δ(t) ∂_{zzz} w + β(t) w ∂_z w + μ(t) ∂_{zz} w + α(t) ∂_z w + γ(t) w`. -/
@[nolint defsWithUnderscore]
def kdvBurgersSpatialOp (δ μ β α γ : ℝ → ℝ) (w : ℝ → ℝ) (t z : ℝ) : ℝ :=
  δ t * deriv (deriv (deriv w)) z + β t * w z * deriv w z +
    μ t * deriv (deriv w) z + α t * deriv w z + γ t * w z

/-- Unapplied definitional characterization of `kdvBurgersSpatialOp`. -/
theorem kdvBurgersSpatialOp_def :
    kdvBurgersSpatialOp = fun δ μ β α γ w t z ↦
      δ t * deriv (deriv (deriv w)) z + β t * w z * deriv w z +
        μ t * deriv (deriv w) z + α t * deriv w z + γ t * w z := by rfl

@[simp]
theorem kdvBurgersSpatialOp_apply (δ μ β α γ : ℝ → ℝ) (w : ℝ → ℝ) (t z : ℝ) :
    kdvBurgersSpatialOp δ μ β α γ w t z =
      δ t * deriv (deriv (deriv w)) z + β t * w z * deriv w z +
        μ t * deriv (deriv w) z + α t * deriv w z + γ t * w z := by rfl

/-- Variable-coefficient linear KdV spatial differential operator
`δ(t) ∂_{zzz} w + μ(t) ∂_{zz} w + α(t) ∂_z w + γ(t) w`. -/
@[nolint defsWithUnderscore]
def linearKdVSpatialOp (δ μ α γ : ℝ → ℝ) (w : ℝ → ℝ) (t z : ℝ) : ℝ :=
  δ t * deriv (deriv (deriv w)) z + μ t * deriv (deriv w) z + α t * deriv w z + γ t * w z

/-- Unapplied definitional characterization of `linearKdVSpatialOp`. -/
theorem linearKdVSpatialOp_def :
    linearKdVSpatialOp = fun δ μ α γ w t z ↦
      δ t * deriv (deriv (deriv w)) z + μ t * deriv (deriv w) z +
        α t * deriv w z + γ t * w z := by rfl

@[simp]
theorem linearKdVSpatialOp_apply (δ μ α γ : ℝ → ℝ) (w : ℝ → ℝ) (t z : ℝ) :
    linearKdVSpatialOp δ μ α γ w t z =
      δ t * deriv (deriv (deriv w)) z + μ t * deriv (deriv w) z +
        α t * deriv w z + γ t * w z := by rfl

/-- Setting `β = 0` reduces `kdvBurgersSpatialOp` to `linearKdVSpatialOp`. -/
theorem kdvBurgersSpatialOp_zero_beta (δ μ α γ : ℝ → ℝ) (w : ℝ → ℝ) (t z : ℝ) :
    kdvBurgersSpatialOp δ μ 0 α γ w t z = linearKdVSpatialOp δ μ α γ w t z := by
  simp [kdvBurgersSpatialOp_apply, linearKdVSpatialOp_apply]

/-- Clamping extension of `f : ℝ → ℝ` from `[a, b]` to `ℝ` via `max a (min t b)`. -/
@[nolint defsWithUnderscore]
def restrictIcc (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (max a (min t b))

/-- Unapplied definitional equality for `restrictIcc`. -/
theorem restrictIcc_def (a b : ℝ) (f : ℝ → ℝ) :
    restrictIcc a b f = fun t ↦ f (max a (min t b)) := by rfl

@[simp]
theorem restrictIcc_apply (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    restrictIcc a b f t = f (max a (min t b)) := by rfl

/-- On `[a, b]`, `restrictIcc a b f` agrees with `f`. -/
theorem restrictIcc_eq_self {a b : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc a b) :
    restrictIcc a b f t = f t := by
  simp [restrictIcc_apply, min_eq_left ht.2, max_eq_right ht.1]

/-- Any function continuous on `[a, b]` (`a ≤ b`) extends continuously to `ℝ` via
`restrictIcc a b`. -/
theorem continuous_restrictIcc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : Continuous (restrictIcc a b f) := by
  have hmap : Continuous (fun t : ℝ ↦ max a (min t b)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact hf.comp_continuous hmap fun t ↦ ⟨le_max_left a _, max_le hab (min_le_right t b)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Global classical Itô-process solution predicate for the variable-coefficient stochastic
KdV–Burgers equation with advection noise `σ(t) ∂_z u dW_t`. -/
@[nolint defsWithUnderscore]
def SolvesAdvectionKdVBurgersSPDE (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (δ μ β α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
    ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
      (fun t ω ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u t y ω) (t : ℝ) z)
      (fun t ω ↦ σ (t : ℝ) * deriv (fun y ↦ u t y ω) z)

/-- Unapplied definitional characterization of `SolvesAdvectionKdVBurgersSPDE`. -/
theorem solvesAdvectionKdVBurgersSPDE_def :
    SolvesAdvectionKdVBurgersSPDE (mΩ := mΩ) = fun ℱ W P δ μ β α γ σ u ↦
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
          (fun t ω ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u t y ω) (t : ℝ) z)
          (fun t ω ↦ σ (t : ℝ) * deriv (fun y ↦ u t y ω) z) := by rfl

@[simp]
theorem solvesAdvectionKdVBurgersSPDE_iff (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (δ μ β α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) :
    SolvesAdvectionKdVBurgersSPDE ℱ W P δ μ β α γ σ u ↔
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
          (fun t ω ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u t y ω) (t : ℝ) z)
          (fun t ω ↦ σ (t : ℝ) * deriv (fun y ↦ u t y ω) z) := by rfl

/-- Global classical Itô-process solution predicate for the variable-coefficient stochastic
KdV–Burgers equation with additive noise `σ(t) dW_t`. -/
@[nolint defsWithUnderscore]
def SolvesAdditiveKdVBurgersSPDE (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (δ μ β α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
    ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
      (fun t ω ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u t y ω) (t : ℝ) z)
      (fun t _ ↦ σ (t : ℝ))

/-- Unapplied definitional characterization of `SolvesAdditiveKdVBurgersSPDE`. -/
theorem solvesAdditiveKdVBurgersSPDE_def :
    SolvesAdditiveKdVBurgersSPDE (mΩ := mΩ) = fun ℱ W P δ μ β α γ σ u ↦
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
          (fun t ω ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u t y ω) (t : ℝ) z)
          (fun t _ ↦ σ (t : ℝ)) := by rfl

@[simp]
theorem solvesAdditiveKdVBurgersSPDE_iff (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (δ μ β α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) :
    SolvesAdditiveKdVBurgersSPDE ℱ W P δ μ β α γ σ u ↔
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
          (fun t ω ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u t y ω) (t : ℝ) z)
          (fun t _ ↦ σ (t : ℝ)) := by rfl

/-- Global classical Itô-process solution predicate for the variable-coefficient linear KdV
equation with multiplicative noise `σ(t) u dW_t`. -/
@[nolint defsWithUnderscore]
def SolvesMultiplicativeLinearKdVSPDE (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (δ μ α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
    ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
      (fun t ω ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ u t y ω) (t : ℝ) z)
      (fun t ω ↦ σ (t : ℝ) * u t z ω)

/-- Unapplied definitional characterization of `SolvesMultiplicativeLinearKdVSPDE`. -/
theorem solvesMultiplicativeLinearKdVSPDE_def :
    SolvesMultiplicativeLinearKdVSPDE (mΩ := mΩ) = fun ℱ W P δ μ α γ σ u ↦
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
          (fun t ω ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ u t y ω) (t : ℝ) z)
          (fun t ω ↦ σ (t : ℝ) * u t z ω) := by rfl

@[simp]
theorem solvesMultiplicativeLinearKdVSPDE_iff (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (δ μ α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) :
    SolvesMultiplicativeLinearKdVSPDE ℱ W P δ μ α γ σ u ↔
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
          (fun t ω ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ u t y ω) (t : ℝ) z)
          (fun t ω ↦ σ (t : ℝ) * u t z ω) := by rfl

/-- Classical integral SPDE solution predicate on `[t₀, T]` for the variable-coefficient
stochastic KdV–Burgers equation with advection noise `σ(t) ∂_z u dW_t`. -/
@[nolint defsWithUnderscore]
def SolvesAdvectionKdVBurgersSPDEOn (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (t₀ T : ℝ≥0) (δ μ β α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  ∃ hW : IsFilteredPreBrownianReal ℱ W P,
    (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
    ∀ z : ℝ,
      StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
      IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
      (∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ≥0 ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z)
        (Ioc t₀ T) nnvolume) ∧
      LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
        u t z ω - u t₀ z ω =
          (∫ s in (t₀ : ℝ)..(t : ℝ),
            kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s.toNNReal y ω) s z) +
          hW.localItoIntegral
            (fun s ω' ↦ if s ∈ Ioc t₀ T then
              σ (s : ℝ) * deriv (fun y ↦ u s y ω') z else 0) t ω

/-- Unapplied definitional characterization of `SolvesAdvectionKdVBurgersSPDEOn`. -/
theorem solvesAdvectionKdVBurgersSPDEOn_def :
    SolvesAdvectionKdVBurgersSPDEOn (mΩ := mΩ) = fun ℱ W P t₀ T δ μ β α γ σ u ↦
      ∃ hW : IsFilteredPreBrownianReal ℱ W P,
        (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ,
          StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
          IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
          (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
          (∀ᵐ ω ∂P, IntegrableOn
            (fun s : ℝ≥0 ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z)
            (Ioc t₀ T) nnvolume) ∧
          LocallyBrownianIntegrable ℱ P
            (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0) ∧
          ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
            u t z ω - u t₀ z ω =
              (∫ s in (t₀ : ℝ)..(t : ℝ),
                kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s.toNNReal y ω) s z) +
              hW.localItoIntegral
                (fun s ω' ↦ if s ∈ Ioc t₀ T then
                  σ (s : ℝ) * deriv (fun y ↦ u s y ω') z else 0) t ω := by rfl

@[simp]
theorem solvesAdvectionKdVBurgersSPDEOn_iff (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (t₀ T : ℝ≥0) (δ μ β α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) :
    SolvesAdvectionKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u ↔
      ∃ hW : IsFilteredPreBrownianReal ℱ W P,
        (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ,
          StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
          IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
          (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
          (∀ᵐ ω ∂P, IntegrableOn
            (fun s : ℝ≥0 ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z)
            (Ioc t₀ T) nnvolume) ∧
          LocallyBrownianIntegrable ℱ P
            (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0) ∧
          ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
            u t z ω - u t₀ z ω =
              (∫ s in (t₀ : ℝ)..(t : ℝ),
                kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s.toNNReal y ω) s z) +
              hW.localItoIntegral
                (fun s ω' ↦ if s ∈ Ioc t₀ T then
                  σ (s : ℝ) * deriv (fun y ↦ u s y ω') z else 0) t ω := by rfl

/-- Classical integral SPDE solution predicate on `[t₀, T]` for the variable-coefficient
stochastic KdV–Burgers equation with additive noise `σ(t) dW_t`. -/
@[nolint defsWithUnderscore]
def SolvesAdditiveKdVBurgersSPDEOn (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (t₀ T : ℝ≥0) (δ μ β α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  ∃ hW : IsFilteredPreBrownianReal ℱ W P,
    (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
    ∀ z : ℝ,
      StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
      IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
      (∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ≥0 ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z)
        (Ioc t₀ T) nnvolume) ∧
      LocallyBrownianIntegrable ℱ P
        (fun s _ ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
        u t z ω - u t₀ z ω =
          (∫ s in (t₀ : ℝ)..(t : ℝ),
            kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s.toNNReal y ω) s z) +
          hW.localItoIntegral
            (fun s _ ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0) t ω

/-- Unapplied definitional characterization of `SolvesAdditiveKdVBurgersSPDEOn`. -/
theorem solvesAdditiveKdVBurgersSPDEOn_def :
    SolvesAdditiveKdVBurgersSPDEOn (mΩ := mΩ) = fun ℱ W P t₀ T δ μ β α γ σ u ↦
      ∃ hW : IsFilteredPreBrownianReal ℱ W P,
        (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ,
          StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
          IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
          (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
          (∀ᵐ ω ∂P, IntegrableOn
            (fun s : ℝ≥0 ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z)
            (Ioc t₀ T) nnvolume) ∧
          LocallyBrownianIntegrable ℱ P
            (fun s _ ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0) ∧
          ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
            u t z ω - u t₀ z ω =
              (∫ s in (t₀ : ℝ)..(t : ℝ),
                kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s.toNNReal y ω) s z) +
              hW.localItoIntegral
                (fun s _ ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0) t ω := by rfl

@[simp]
theorem solvesAdditiveKdVBurgersSPDEOn_iff (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (t₀ T : ℝ≥0) (δ μ β α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) :
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u ↔
      ∃ hW : IsFilteredPreBrownianReal ℱ W P,
        (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ,
          StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
          IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
          (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
          (∀ᵐ ω ∂P, IntegrableOn
            (fun s : ℝ≥0 ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z)
            (Ioc t₀ T) nnvolume) ∧
          LocallyBrownianIntegrable ℱ P
            (fun s _ ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0) ∧
          ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
            u t z ω - u t₀ z ω =
              (∫ s in (t₀ : ℝ)..(t : ℝ),
                kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s.toNNReal y ω) s z) +
              hW.localItoIntegral
                (fun s _ ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0) t ω := by rfl

/-- Classical integral SPDE solution predicate on `[t₀, T]` for the variable-coefficient linear
KdV equation with multiplicative noise `σ(t) u dW_t`. -/
@[nolint defsWithUnderscore]
def SolvesMultiplicativeLinearKdVSPDEOn (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (t₀ T : ℝ≥0) (δ μ α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  ∃ hW : IsFilteredPreBrownianReal ℱ W P,
    (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
    ∀ z : ℝ,
      StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
      IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
      (∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ≥0 ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ u s y ω) (s : ℝ) z)
        (Ioc t₀ T) nnvolume) ∧
      LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω else 0) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
        u t z ω - u t₀ z ω =
          (∫ s in (t₀ : ℝ)..(t : ℝ),
            linearKdVSpatialOp δ μ α γ (fun y ↦ u s.toNNReal y ω) s z) +
          hW.localItoIntegral
            (fun s ω' ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω' else 0) t ω

/-- Unapplied definitional characterization of `SolvesMultiplicativeLinearKdVSPDEOn`. -/
theorem solvesMultiplicativeLinearKdVSPDEOn_def :
    SolvesMultiplicativeLinearKdVSPDEOn (mΩ := mΩ) = fun ℱ W P t₀ T δ μ α γ σ u ↦
      ∃ hW : IsFilteredPreBrownianReal ℱ W P,
        (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ,
          StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
          IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
          (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
          (∀ᵐ ω ∂P, IntegrableOn
            (fun s : ℝ≥0 ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ u s y ω) (s : ℝ) z)
            (Ioc t₀ T) nnvolume) ∧
          LocallyBrownianIntegrable ℱ P
            (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω else 0) ∧
          ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
            u t z ω - u t₀ z ω =
              (∫ s in (t₀ : ℝ)..(t : ℝ),
                linearKdVSpatialOp δ μ α γ (fun y ↦ u s.toNNReal y ω) s z) +
              hW.localItoIntegral
                (fun s ω' ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω' else 0) t ω := by rfl

@[simp]
theorem solvesMultiplicativeLinearKdVSPDEOn_iff (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (t₀ T : ℝ≥0) (δ μ α γ σ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) :
    SolvesMultiplicativeLinearKdVSPDEOn ℱ W P t₀ T δ μ α γ σ u ↔
      ∃ hW : IsFilteredPreBrownianReal ℱ W P,
        (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
        ∀ z : ℝ,
          StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
          IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
          (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
          (∀ᵐ ω ∂P, IntegrableOn
            (fun s : ℝ≥0 ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ u s y ω) (s : ℝ) z)
            (Ioc t₀ T) nnvolume) ∧
          LocallyBrownianIntegrable ℱ P
            (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω else 0) ∧
          ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
            u t z ω - u t₀ z ω =
              (∫ s in (t₀ : ℝ)..(t : ℝ),
                linearKdVSpatialOp δ μ α γ (fun y ↦ u s.toNNReal y ω) s z) +
              hW.localItoIntegral
                (fun s ω' ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω' else 0) t ω := by rfl

end SpatialOperatorsAndPredicates

/-! ### 2. Interval Restriction Bridges for Predictability and Local Itô Integrals -/

section IntervalBridges

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma map_coe_nnvolume_Ioc (a b : ℝ≥0) :
    (nnvolume.restrict (Ioc a b)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
  ext s hs
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    Measure.restrict_apply hs, Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
    nnvolume_def, Measure.comap_apply ((↑) : ℝ≥0 → ℝ) NNReal.isClosedEmbedding_coe.injective
      (fun u hu ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hu)
      _ ((NNReal.continuous_coe.measurable hs).inter measurableSet_Ioc)]
  congr 1; ext r; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
  exact ⟨fun ⟨x, ⟨hxs, hxa, hxb⟩, hx⟩ ↦ hx ▸ ⟨hxs, hxa, hxb⟩,
    fun ⟨hrs, hra, hrb⟩ ↦ ⟨⟨r, (NNReal.coe_nonneg a).trans hra.le⟩, ⟨hrs, hra, hrb⟩, rfl⟩⟩

/-- Conversion between `nnvolume` set integrals over `Ioc a b` and real interval integrals for
`a ≤ b`. -/
theorem setIntegral_Ioc_nnvolume_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ s in Ioc a b, g (s : ℝ) ∂nnvolume = ∫ s in (a : ℝ)..(b : ℝ), g s := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), ← map_coe_nnvolume_Ioc a b,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]

private lemma measurableSet_Ioc_prod_univ (t₀ T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] (Ioc t₀ T ×ˢ (univ : Set Ω)) :=
  ℱ.measurableSet_predictable_of_mem_elementarySets
    (ℱ.Ioc_prod_mem_elementarySets t₀ T MeasurableSet.univ)

/-- Truncating a strongly predictable process to `Ioc t₀ T` preserves `IsStronglyPredictable`. -/
theorem isStronglyPredictable_ite_mem_Ioc {t₀ T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyPredictable ℱ f) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then f s ω else 0) := by
  refine Measurable.stronglyMeasurable fun s hs ↦ ?_
  change MeasurableSet[ℱ.predictable]
    ((fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Ioc t₀ T then f p.1 p.2 else 0) ⁻¹' s)
  have h1 : MeasurableSet[ℱ.predictable] (Function.uncurry f ⁻¹' s) := hf.measurable hs
  have h0 : MeasurableSet[ℱ.predictable] (Ioc t₀ T ×ˢ (univ : Set Ω)) :=
    measurableSet_Ioc_prod_univ t₀ T
  by_cases h0s : (0 : ℝ) ∈ s
  · have hpre : (fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Ioc t₀ T then f p.1 p.2 else 0) ⁻¹' s =
        ((Ioc t₀ T ×ˢ (univ : Set Ω)) ∩ (Function.uncurry f ⁻¹' s)) ∪
          (Ioc t₀ T ×ˢ (univ : Set Ω))ᶜ := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true,
        mem_compl_iff, Function.uncurry_apply_pair]
      by_cases ht : t ∈ Ioc t₀ T <;> simp [ht, h0s]
    rw [hpre]; exact (h0.inter h1).union h0.compl
  · have hpre : (fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Ioc t₀ T then f p.1 p.2 else 0) ⁻¹' s =
        (Ioc t₀ T ×ˢ (univ : Set Ω)) ∩ (Function.uncurry f ⁻¹' s) := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true,
        Function.uncurry_apply_pair]
      by_cases ht : t ∈ Ioc t₀ T <;> simp [ht, h0s]
    rw [hpre]; exact h0.inter h1

/-- An `ℱ t₀`-strongly measurable random variable supported in time on `Ioc t₀ T` is strongly
predictable. -/
theorem isStronglyPredictable_ite_mem_Ioc_const {t₀ T : ℝ≥0} {g : Ω → ℝ}
    (hg : StronglyMeasurable[ℱ t₀] g) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then g ω else 0) := by
  refine Measurable.stronglyMeasurable fun s hs ↦ ?_
  change MeasurableSet[ℱ.predictable]
    ((fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Ioc t₀ T then g p.2 else 0) ⁻¹' s)
  have h1 : MeasurableSet[ℱ.predictable] (Ioc t₀ T ×ˢ (g ⁻¹' s)) :=
    ℱ.measurableSet_predictable_of_mem_elementarySets
      (ℱ.Ioc_prod_mem_elementarySets t₀ T (hg.measurable hs))
  have h0 : MeasurableSet[ℱ.predictable] (Ioc t₀ T ×ˢ (univ : Set Ω)) :=
    measurableSet_Ioc_prod_univ t₀ T
  by_cases h0s : (0 : ℝ) ∈ s
  · have hpre : (fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Ioc t₀ T then g p.2 else 0) ⁻¹' s =
        (Ioc t₀ T ×ˢ (g ⁻¹' s)) ∪ (Ioc t₀ T ×ˢ (univ : Set Ω))ᶜ := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_union, mem_prod, mem_univ, and_true, mem_compl_iff]
      by_cases ht : t ∈ Ioc t₀ T <;> simp [ht, h0s]
    rw [hpre]; exact h1.union h0.compl
  · have hpre : (fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Ioc t₀ T then g p.2 else 0) ⁻¹' s =
        Ioc t₀ T ×ˢ (g ⁻¹' s) := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_prod]
      by_cases ht : t ∈ Ioc t₀ T <;> simp [ht, h0s]
    rw [hpre]; exact h1

/-- Truncating a `LocallyBrownianIntegrable` integrand to `Ioc t₀ T` preserves
`LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_ite_mem_Ioc (t₀ T : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ∈ Ioc t₀ T then H s ω else 0) := by
  by_cases ht : t₀ ≤ T
  · have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then H s ω else 0) =
        (fun s ω ↦ if s ≤ T then H s ω else 0) -
          (fun s ω ↦ if s ≤ t₀ then H s ω else 0) := by
      ext s ω; simp only [Pi.sub_apply, mem_Ioc]
      by_cases h1 : t₀ < s <;> by_cases h2 : s ≤ T
      · simp [h1, h2, not_le_of_gt h1]
      · simp [h1, h2, not_le_of_gt h1]
      · have hle : s ≤ t₀ := le_of_not_gt h1; simp [h1, hle, hle.trans ht]
      · have hle : s ≤ t₀ := le_of_not_gt h1; simp [h1, hle, hle.trans ht]
    rw [heq]; exact (hH.ite_le_const T).sub (hH.ite_le_const t₀)
  · have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then H s ω else 0) = 0 := by
      ext s ω; have hT : T < t₀ := lt_of_not_ge ht
      simp only [Pi.zero_apply, ite_eq_right_iff, mem_Ioc, and_imp]
      intro h1 h2; exact absurd (h1.trans_le h2) hT.not_gt
    rw [heq]; exact (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const

/-- Pathwise equality on `[t₀, T]` almost surely from pointwise `=ᵐ[P]` equality for processes with
almost surely continuous sample paths on `[t₀, T]`. -/
theorem ae_forall_Icc_of_forall_ae_eq {t₀ T : ℝ≥0} (ht : t₀ ≤ T) {f g : ℝ≥0 → Ω → ℝ}
    (hf : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ f t ω) (Icc t₀ T))
    (hg : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ g t ω) (Icc t₀ T))
    (hfg : ∀ t ∈ Icc t₀ T, f t =ᵐ[P] g t) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, f t ω = g t ω := by
  let c : ℝ≥0 → ℝ≥0 := fun t ↦ max t₀ (min t T)
  have hc_cont : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hc_mem (t : ℝ≥0) : c t ∈ Icc t₀ T := ⟨le_max_left t₀ _, max_le ht (min_le_right t T)⟩
  have hc_self {t : ℝ≥0} (ht' : t ∈ Icc t₀ T) : c t = t := by
    simp [c, min_eq_left ht'.2, max_eq_right ht'.1]
  have hfc : ∀ᵐ ω ∂P, Continuous (fun t ↦ f (c t) ω) :=
    hf.mono fun _ hω ↦ hω.comp_continuous hc_cont hc_mem
  have hgc : ∀ᵐ ω ∂P, Continuous (fun t ↦ g (c t) ω) :=
    hg.mono fun _ hω ↦ hω.comp_continuous hc_cont hc_mem
  have hind : (fun t ω ↦ f (c t) ω) ≡ᵐ[P] fun t ω ↦ g (c t) ω :=
    (indist_iff_forall_ae_eq hfc hgc).mpr fun t ↦ hfg (c t) (hc_mem t)
  exact hind.mono fun ω hω t ht' ↦ by simpa only [hc_self ht'] using hω t

/-- Uniform-in-`t ∈ [t₀, T]` increment identity for `localItoIntegral` of an `Ioc t₀ T`-truncated
integrand. -/
theorem localItoIntegral_ite_mem_Ioc_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
      hW.localItoIntegral (fun s ω' ↦ if s ∈ Ioc t₀ T then H s ω' else 0) t ω =
        hW.localItoIntegral H t ω - hW.localItoIntegral H t₀ ω := by
  have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then H s ω else 0) =
      (fun s ω ↦ if s ≤ T then H s ω else 0) - (fun s ω ↦ if s ≤ t₀ then H s ω else 0) := by
    ext s ω; simp only [Pi.sub_apply, mem_Ioc]
    by_cases h1 : t₀ < s <;> by_cases h2 : s ≤ T
    · simp [h1, h2, not_le_of_gt h1]
    · simp [h1, h2, not_le_of_gt h1]
    · have hle : s ≤ t₀ := le_of_not_gt h1; simp [h1, hle, hle.trans ht]
    · have hle : s ≤ t₀ := le_of_not_gt h1; simp [h1, hle, hle.trans ht]
  have hsub := hW.localItoIntegral_sub_indist hc (hH.ite_le_const T) (hH.ite_le_const t₀)
  have hstopT := hW.localItoIntegral_ite_le_indist hc hH (isStoppingTime_const ℱ T)
  have hstopt₀ := hW.localItoIntegral_ite_le_indist hc hH (isStoppingTime_const ℱ t₀)
  filter_upwards [hsub, hstopT, hstopt₀] with ω hs hT ht0 t ht_mem
  have hs' := hs t; have hT' := hT t; have ht0' := ht0 t
  rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
    (WithTop.coe_le_coe.mpr ht_mem.2)] at hT'
  rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (t₀ : WithTop ℝ≥0))
    (WithTop.coe_le_coe.mpr ht_mem.1)] at ht0'
  have hut : ((t₀ : WithTop ℝ≥0)).untopA = t₀ := rfl
  simp only [WithTop.coe_le_coe, hut] at hT' ht0'
  rw [heq]; simpa only [Pi.sub_apply, hT', ht0'] using hs'

private lemma continuousOn_intervalIntegral_Icc {t₀ T : ℝ≥0} (ht : t₀ ≤ T) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc t₀ T) nnvolume) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in (t₀ : ℝ)..(t : ℝ), f s) (Icc t₀ T) := by
  have hint : IntervalIntegrable f volume (t₀ : ℝ) (T : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr ht),
      IntegrableOn, ← map_coe_nnvolume_Ioc t₀ T]
    exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr hf
  have hcont : ContinuousOn (fun u : ℝ ↦ ∫ s in (t₀ : ℝ)..u, f s) (Icc (t₀ : ℝ) (T : ℝ)) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    exact hprim.mono (by simp [Set.uIcc_of_le (NNReal.coe_le_coe.mpr ht)])
  exact hcont.comp NNReal.continuous_coe.continuousOn fun t ht' ↦
    ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩

/-- Restricting a global `IsItoProcess` to `[t₀, T]` (`t₀ ≤ T`) yields pathwise-uniform interval
drift and local Itô integral increments across all `t ∈ [t₀, T]`. -/
theorem isItoProcess_to_interval_eq {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) {t₀ T : ℝ≥0} (ht : t₀ ≤ T) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ s ω) (Ioc t₀ T) nnvolume) ∧
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ∈ Ioc t₀ T then σ s ω else 0) ∧
    ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
      X t ω - X t₀ ω =
        (∫ s in (t₀ : ℝ)..(t : ℝ), μ s.toNNReal ω) +
          hX.isFilteredPreBrownian.localItoIntegral
            (fun s ω' ↦ if s ∈ Ioc t₀ T then σ s ω' else 0) t ω := by
  have hW := hX.isFilteredPreBrownian
  have hloc_on := locallyBrownianIntegrable_ite_mem_Ioc t₀ T hX.locallyBrownianIntegrable_diff
  have hint_on : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ s ω) (Ioc t₀ T) nnvolume :=
    hX.ae_integrableOn_drift.mono fun _ hi ↦ (hi T).mono_set (Ioc_subset_Ioc_left zero_le)
  refine ⟨hint_on, hloc_on, ?_⟩
  have hLHS_c : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ X t ω - X t₀ ω) (Icc t₀ T) :=
    hX.ae_continuous_X.mono fun _ hc ↦ (hc.sub continuous_const).continuousOn
  have hRHS_c : ∀ᵐ ω ∂P, ContinuousOn
      (fun t : ℝ≥0 ↦ (∫ s in (t₀ : ℝ)..(t : ℝ), μ s.toNNReal ω) +
        hW.localItoIntegral (fun s ω' ↦ if s ∈ Ioc t₀ T then σ s ω' else 0) t ω)
      (Icc t₀ T) := by
    filter_upwards [hint_on, hW.ae_continuous_localItoIntegral hX.ae_continuous_W hloc_on] with
      ω hi hloc
    have hi' : IntegrableOn (fun s : ℝ≥0 ↦ μ ((s : ℝ)).toNNReal ω) (Ioc t₀ T) nnvolume := by
      simpa only [Real.toNNReal_coe] using hi
    exact (continuousOn_intervalIntegral_Icc ht hi').add hloc.continuousOn
  refine ae_forall_Icc_of_forall_ae_eq ht hLHS_c hRHS_c fun t ht' ↦ ?_
  filter_upwards [isItoProcess_increment_ae_eq hX ht'.1,
    localItoIntegral_ite_mem_Ioc_indist hW hX.ae_continuous_W ht hX.locallyBrownianIntegrable_diff]
    with ω hinc hloc
  rw [hinc, hloc t ht']

/-- Any deterministic function continuous on `[t₀, T]` (`t₀ ≤ T`) truncated to `Ioc t₀ T` is
`BrownianIntegrable` under a finite measure `P`. -/
theorem brownianIntegrable_ite_mem_Ioc [IsFiniteMeasure P] {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (t₀ : ℝ) (T : ℝ))) :
    BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Ioc t₀ T then f (s : ℝ) else 0) := by
  let f_ext := restrictIcc (t₀ : ℝ) (T : ℝ) f
  have hf_ext : Continuous f_ext := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hf
  have heq : (fun s (_ : Ω) ↦ if s ∈ Ioc t₀ T then f (s : ℝ) else 0) =
      (fun s _ ↦ if s ≤ T then f_ext (s : ℝ) else 0) -
        (fun s _ ↦ if s ≤ t₀ then f_ext (s : ℝ) else 0) := by
    ext s ω; simp only [Pi.sub_apply, mem_Ioc]
    by_cases h1 : t₀ < s <;> by_cases h2 : s ≤ T
    · simp only [h1, h2, and_self, ↓reduceIte, not_le_of_gt h1, sub_zero]
      exact (restrictIcc_eq_self ⟨NNReal.coe_le_coe.mpr h1.le, NNReal.coe_le_coe.mpr h2⟩).symm
    · simp [h1, h2, not_le_of_gt h1]
    · have hle : s ≤ t₀ := le_of_not_gt h1; simp [h1, hle, hle.trans ht]
    · have hle : s ≤ t₀ := le_of_not_gt h1; simp [h1, hle, hle.trans ht]
  rw [heq]
  have hbi := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) (hf_ext.comp NNReal.continuous_coe)
  exact (hbi.ite_le_const T).sub (hbi.ite_le_const t₀)

/-- Uniform-in-`t ∈ [t₀, T]` equality between `itoIntegral` of an `Ioc t₀ T`-truncated continuous
deterministic integrand `E` and `deterministicItoIntegral hW E t₀ t`. -/
theorem itoIntegral_ite_mem_Ioc_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {E : ℝ≥0 → ℝ} (hE : Continuous E) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
      hW.itoIntegral (fun s _ ↦ if s ∈ Ioc t₀ T then E s else 0) t ω =
        deterministicItoIntegral hW E t₀ t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hE_bi := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) hE
  have heq : (fun s (_ : Ω) ↦ if s ∈ Ioc t₀ T then E s else 0) =
      (fun s _ ↦ if s ≤ T then E s else 0) - (fun s _ ↦ if s ≤ t₀ then E s else 0) := by
    ext s ω; simp only [Pi.sub_apply, mem_Ioc]
    by_cases h1 : t₀ < s <;> by_cases h2 : s ≤ T
    · simp [h1, h2, not_le_of_gt h1]
    · simp [h1, h2, not_le_of_gt h1]
    · have hle : s ≤ t₀ := le_of_not_gt h1; simp [h1, hle, hle.trans ht]
    · have hle : s ≤ t₀ := le_of_not_gt h1; simp [h1, hle, hle.trans ht]
  have hsub := hW.itoIntegral_sub_indist hc (hE_bi.ite_le_const T) (hE_bi.ite_le_const t₀)
  have hstopT := hW.itoIntegral_indicator_Iic_indist hc hE_bi T
  have hstopt₀ := hW.itoIntegral_indicator_Iic_indist hc hE_bi t₀
  filter_upwards [hsub, hstopT, hstopt₀] with ω hs hT ht0 t ht_mem
  have hs' := hs t; have hT' := hT t; have ht0' := ht0 t
  rw [min_eq_left ht_mem.2] at hT'
  rw [min_eq_right ht_mem.1] at ht0'
  rw [heq]; simpa only [Pi.sub_apply, hT', ht0', deterministicItoIntegral_apply] using hs'

/-- Integrating an `Ioc t₀ T`-truncated `ContinuousOn` deterministic drift yields a global
zero-diffusion `IsItoProcess`. -/
theorem isItoProcess_det_ite_mem_Ioc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (t₀ : ℝ) (T : ℝ))) :
    let f_on : ℝ≥0 → ℝ := fun s ↦ if s ∈ Ioc t₀ T then f (s : ℝ) else 0
    IsItoProcess ℱ W P (fun t _ ↦ ∫ s in Ioc 0 t, f_on s ∂nnvolume) (fun t _ ↦ f_on t) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let f_on : ℝ≥0 → ℝ := fun s ↦ if s ∈ Ioc t₀ T then f (s : ℝ) else 0
  have hbi : BrownianIntegrable ℱ P (fun s _ ↦ f_on s) := brownianIntegrable_ite_mem_Ioc ht hf
  have hint_all : ∀ S : ℝ≥0, IntegrableOn f_on (Ioc 0 S) nnvolume := fun S ↦ by
    obtain ⟨ω, hω⟩ := hbi.locallyBrownianIntegrable.ae_integrableOn.exists
    exact hω S
  have hA_cont : Continuous (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, f_on s ∂nnvolume) :=
    continuous_integral_Ioc_of_forall_integrable hint_all
  refine ⟨hW, hc, (hA_cont.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    .of_forall fun _ ↦ hA_cont, hbi.isStronglyPredictable, .of_forall fun _ S ↦ hint_all S,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp [h0 t]

/-- Any `BrownianIntegrable` deterministic integrand yields a zero-drift `IsItoProcess` via
`itoIntegral`. -/
theorem isItoProcess_itoIntegral_det (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ}
    (hE : BrownianIntegrable ℱ P (fun s _ ↦ E s)) :
    IsItoProcess ℱ W P (hW.itoIntegral (fun s _ ↦ E s)) 0 (fun t _ ↦ E t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hc, hW.isStronglyPredictable_itoIntegral hc hE,
    hW.ae_continuous_itoIntegral hc hE, stronglyMeasurable_const,
    .of_forall fun _ _ ↦ integrableOn_zero, hE.locallyBrownianIntegrable, ?_⟩
  filter_upwards [hW.localItoIntegral_eq_itoIntegral_indist hc hE,
    hW.itoIntegral_zero_ae_eq hc hE] with ω hloc h0 t
  simp only [Pi.zero_apply, integral_zero, hloc t]
  rw [h0, Pi.zero_apply, zero_add, zero_add]

/-- On `[t₀, t]` with `t ∈ [t₀, T]`, integrating `restrictIcc t₀ T f` agrees with integrating
`f`. -/
theorem intervalIntegral_congr_restrictIcc {t₀ T : ℝ≥0} (f : ℝ → ℝ)
    {t : ℝ≥0} (ht' : t ∈ Icc t₀ T) :
    ∫ s in (t₀ : ℝ)..(t : ℝ), restrictIcc (t₀ : ℝ) (T : ℝ) f s =
      ∫ s in (t₀ : ℝ)..(t : ℝ), f s := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.mpr ht'.1)] at hs
  exact restrictIcc_eq_self ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr ht'.2)⟩

/-- Integrating an `Ioc t₀ T`-truncated function over `Ioc 0 t` (`t ∈ [t₀, T]`) equals its integral
over `Ioc t₀ t`. -/
theorem integral_Ioc_ite_mem_Ioc_eq {t₀ T : ℝ≥0} {t : ℝ≥0} (ht' : t ∈ Icc t₀ T) (f : ℝ≥0 → ℝ) :
    ∫ s in Ioc 0 t, (if s ∈ Ioc t₀ T then f s else 0) ∂nnvolume =
      ∫ s in Ioc t₀ t, f s ∂nnvolume := by
  have h1 : (fun s : ℝ≥0 ↦ if s ∈ Ioc t₀ T then f s else 0) = (Ioc t₀ T).indicator f := by
    ext s; simp [Set.indicator_apply]
  rw [h1, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_eq_right zero_le,
    min_eq_left ht'.2]

/-- Integrating an `Ioc t₀ T`-truncated real function over `Ioc 0 t` (`t ∈ [t₀, T]`) equals the
interval integral `∫ s in t₀..t, f s`. -/
theorem integral_Ioc_ite_mem_Ioc_eq_real {t₀ T : ℝ≥0} {t : ℝ≥0} (ht' : t ∈ Icc t₀ T) (f : ℝ → ℝ) :
    ∫ s in Ioc 0 t, (if s ∈ Ioc t₀ T then f (s : ℝ) else 0) ∂nnvolume =
      ∫ s in (t₀ : ℝ)..(t : ℝ), f s := by
  rw [integral_Ioc_ite_mem_Ioc_eq ht' (fun s ↦ f (s : ℝ)),
    setIntegral_Ioc_nnvolume_eq_intervalIntegral ht'.1 f]

/-- Congruence of interval integrals on `(t₀ : ℝ)..(t : ℝ)` (`t ∈ [t₀, T]`) from equality on
`Ioc t₀ T`. -/
theorem intervalIntegral_congr_Ioc {t₀ T : ℝ≥0} {t : ℝ≥0} (ht' : t ∈ Icc t₀ T)
    {f g : ℝ → ℝ} (hfg : ∀ s : ℝ≥0, s ∈ Ioc t₀ T → f (s : ℝ) = g (s : ℝ)) :
    ∫ s in (t₀ : ℝ)..(t : ℝ), f s = ∫ s in (t₀ : ℝ)..(t : ℝ), g s := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht'.1),
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht'.1)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs_nn : 0 ≤ s := (NNReal.coe_nonneg t₀).trans hs.1.le
  have hmem : s.toNNReal ∈ Ioc t₀ T :=
    ⟨Real.lt_toNNReal_iff_coe_lt.mpr hs.1,
      (Real.toNNReal_le_iff_le_coe).mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht'.2))⟩
  have heq := hfg s.toNNReal hmem
  simpa only [Real.coe_toNNReal s hs_nn] using heq

/-- Uniform-in-`t ∈ [t₀, T]` congruence of `localItoIntegral` for two integrands supported on
`Ioc t₀ T` that agree on `Ioc t₀ T` almost surely. -/
theorem localItoIntegral_eq_on_Icc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (hH₁ : LocallyBrownianIntegrable ℱ P H₁) (hH₂ : LocallyBrownianIntegrable ℱ P H₂)
    (heq : ∀ᵐ ω ∂P, ∀ s ∈ Ioc t₀ T, H₁ s ω = H₂ s ω)
    (h0₁ : ∀ s ∉ Ioc t₀ T, ∀ ω, H₁ s ω = 0) (h0₂ : ∀ s ∉ Ioc t₀ T, ∀ ω, H₂ s ω = 0) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, hW.localItoIntegral H₁ t ω = hW.localItoIntegral H₂ t ω := by
  have hsub := hW.localItoIntegral_sub_indist hc hH₁ hH₂
  have hc1 := hW.ae_continuous_localItoIntegral hc hH₁
  have hc2 := hW.ae_continuous_localItoIntegral hc hH₂
  refine ae_forall_Icc_of_forall_ae_eq ht (hc1.mono fun _ h ↦ h.continuousOn)
    (hc2.mono fun _ h ↦ h.continuousOn) fun t ht' ↦ ?_
  filter_upwards [hsub, heq,
    hW.localItoIntegral_eq_zero_on_event_ae hc (hH₁.sub hH₂) t] with ω hs hω hz
  have hz' : hW.localItoIntegral (H₁ - H₂) t ω = 0 := hz fun s _ ↦ by
    dsimp only [Pi.sub_apply]
    by_cases hmem : s ∈ Ioc t₀ T
    · rw [hω s hmem, sub_self]
    · rw [h0₁ s hmem ω, h0₂ s hmem ω, sub_self]
  have hs' := hs t; dsimp only [Pi.sub_apply] at hs'; linarith

private lemma solvesSPDEOn_of_global {L G : (ℝ → ℝ) → ℝ → ℝ → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    (hcd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω))
    (hito : ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
      (fun t ω ↦ L (fun y ↦ u t y ω) (t : ℝ) z)
      (fun t ω ↦ G (fun y ↦ u t y ω) (t : ℝ) z))
    {t₀ T : ℝ≥0} (ht : t₀ ≤ T) :
    ∃ hW : IsFilteredPreBrownianReal ℱ W P,
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 3 (fun z ↦ u t z ω)) ∧
      ∀ z : ℝ,
        StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
        IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ L (fun y ↦ u s y ω) (s : ℝ) z)
          (Ioc t₀ T) nnvolume) ∧
        LocallyBrownianIntegrable ℱ P
          (fun s ω ↦ if s ∈ Ioc t₀ T then G (fun y ↦ u s y ω) (s : ℝ) z else 0) ∧
        ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
          u t z ω - u t₀ z ω =
            (∫ s in (t₀ : ℝ)..(t : ℝ), L (fun y ↦ u s.toNNReal y ω) s z) +
            hW.localItoIntegral
              (fun s ω' ↦ if s ∈ Ioc t₀ T then G (fun y ↦ u s y ω') (s : ℝ) z else 0) t ω := by
  classical
  have hW := (hito 0).isFilteredPreBrownian
  have hc := (hito 0).ae_continuous_W
  refine ⟨hW, hc, hcd.mono fun _ hω t _ ↦ hω t, fun z ↦ ?_⟩
  have hz := hito z
  obtain ⟨hint, hloc, heq⟩ := isItoProcess_to_interval_eq hz ht
  refine ⟨hz.stronglyAdapted_X t₀, isStronglyPredictable_ite_mem_Ioc hz.isStronglyPredictable_X,
    hz.ae_continuous_X.mono fun _ h ↦ h.continuousOn, hint, hloc, heq.mono fun ω hω t ht' ↦ ?_⟩
  rw [hω t ht']
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.mpr ht'.1)] at hs
  rw [Real.coe_toNNReal s ((NNReal.coe_nonneg t₀).trans hs.1)]

/-- Every global advection-noise KdV–Burgers SPDE solution restricts to `[t₀, T]` (`t₀ ≤ T`). -/
theorem SolvesAdvectionKdVBurgersSPDE.solvesAdvectionKdVBurgersSPDEOn
    {δ μ β α γ σ : ℝ → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    (h : SolvesAdvectionKdVBurgersSPDE ℱ W P δ μ β α γ σ u) {t₀ T : ℝ≥0} (ht : t₀ ≤ T) :
    SolvesAdvectionKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u := by
  exact solvesSPDEOn_of_global
    (L := kdvBurgersSpatialOp δ μ β α γ) (G := fun w s z ↦ σ s * deriv w z) h.1 h.2 ht

/-- Every global advection-noise KdV–Burgers SPDE solution restricts to `[0, T]`. -/
theorem SolvesAdvectionKdVBurgersSPDE.solvesAdvectionKdVBurgersSPDEOn_zero
    {δ μ β α γ σ : ℝ → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    (h : SolvesAdvectionKdVBurgersSPDE ℱ W P δ μ β α γ σ u) (T : ℝ≥0) :
    SolvesAdvectionKdVBurgersSPDEOn ℱ W P 0 T δ μ β α γ σ u :=
  h.solvesAdvectionKdVBurgersSPDEOn zero_le

/-- Every global additive-noise KdV–Burgers SPDE solution restricts to `[t₀, T]` (`t₀ ≤ T`). -/
theorem SolvesAdditiveKdVBurgersSPDE.solvesAdditiveKdVBurgersSPDEOn
    {δ μ β α γ σ : ℝ → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    (h : SolvesAdditiveKdVBurgersSPDE ℱ W P δ μ β α γ σ u) {t₀ T : ℝ≥0} (ht : t₀ ≤ T) :
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u := by
  exact solvesSPDEOn_of_global
    (L := kdvBurgersSpatialOp δ μ β α γ) (G := fun _ s _ ↦ σ s) h.1 h.2 ht

/-- Every global additive-noise KdV–Burgers SPDE solution restricts to `[0, T]`. -/
theorem SolvesAdditiveKdVBurgersSPDE.solvesAdditiveKdVBurgersSPDEOn_zero
    {δ μ β α γ σ : ℝ → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    (h : SolvesAdditiveKdVBurgersSPDE ℱ W P δ μ β α γ σ u) (T : ℝ≥0) :
    SolvesAdditiveKdVBurgersSPDEOn ℱ W P 0 T δ μ β α γ σ u :=
  h.solvesAdditiveKdVBurgersSPDEOn zero_le

/-- Every global multiplicative-noise linear KdV SPDE solution restricts to `[t₀, T]`
(`t₀ ≤ T`). -/
theorem SolvesMultiplicativeLinearKdVSPDE.solvesMultiplicativeLinearKdVSPDEOn
    {δ μ α γ σ : ℝ → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    (h : SolvesMultiplicativeLinearKdVSPDE ℱ W P δ μ α γ σ u) {t₀ T : ℝ≥0} (ht : t₀ ≤ T) :
    SolvesMultiplicativeLinearKdVSPDEOn ℱ W P t₀ T δ μ α γ σ u := by
  exact solvesSPDEOn_of_global
    (L := linearKdVSpatialOp δ μ α γ) (G := fun w s z ↦ σ s * w z) h.1 h.2 ht

/-- Every global multiplicative-noise linear KdV SPDE solution restricts to `[0, T]`. -/
theorem SolvesMultiplicativeLinearKdVSPDE.solvesMultiplicativeLinearKdVSPDEOn_zero
    {δ μ α γ σ : ℝ → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    (h : SolvesMultiplicativeLinearKdVSPDE ℱ W P δ μ α γ σ u) (T : ℝ≥0) :
    SolvesMultiplicativeLinearKdVSPDEOn ℱ W P 0 T δ μ α γ σ u :=
  h.solvesMultiplicativeLinearKdVSPDEOn zero_le

end IntervalBridges

end Papers.arxiv_2403_19959

end
end
