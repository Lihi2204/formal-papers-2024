module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Baysazan, Tolga Birkandan, Ismail
   Eyuphan Unver, "Analysis of scalar fields with series convolution", arXiv:2405.16986 (v2),
   https://arxiv.org/abs/2405.16986, DOI: https://doi.org/10.1140/epjc/s10052-024-13312-5.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ComplexLinear.DiskContinuation
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerPolynomial
public import PaperLib.RingTheory.PowerSeries.OpenDiscCalculus
public import Papers.arxiv_2405_16986.DCHSeries

import PaperLib.Analysis.Calculus.AbsolutelyMonotone.Analytic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Deformed Double-Confluent Heun Equation: Cauchy-Product Operator, Series, and Convergence

Formalization of Section 4 ("Deformed double-confluent Heun equation") of Baysazan, Birkandan, and
Ünver (`arXiv:2405.16986v2`) under standard Lean axioms:

1. **DDCH ODE predicates (`defheund`)**: real normal-form predicate `IsDDCHODESolOn` and cleared
   form `IsClearedDDCHODESolOn` (and complex counterparts `IsDDCHComplexODESolOn`,
   `IsClearedDDCHComplexODESolOn` using `(PowerSeries.artanh ℂ).evalSeries`), equivalences away
   from `u = ±1`, and exact reductions to `IsDCHODESolOn 0 A₁ A₂ A₃` when `A₄ = A₅ = A₆ = 0`.
2. **Cauchy-product formal power series operator**: `ddchSeriesP0` and `ddchDiffOp` on `R⟦X⟧`,
   coefficient formulas for `(PowerSeries.artanh R) ^ 2` and `(PowerSeries.artanh R) ^ 3`, lower-
   order Cauchy-product operator `ddchLowerCoeff`, and `coeff_ddchDiffOp_eq`.
3. **Unique formal power series solution**: recursive coefficient sequence `ddchCoeff` and series
   `ddchSeries`, verification `ddchDiffOp_ddchSeries_eq_zero`, uniqueness
   `eq_ddchSeries_of_ddchDiffOp_eq_zero`, reduction `ddchSeries_of_A4_A5_A6_eq_zero` for
   `A₄ = A₅ = A₆ = 0`, and field homomorphism naturality `ddchCoeff_map` / `ddchSeries_map`.
4. **Analytic convergence on `|u| < 1` and genuine ODE solutions**: `ddchSeries_onOpenDisc_one`
   via holomorphic disk continuation (`DiskContinuation`) and Taylor extraction
   (`OpenDiscCalculus`), radius bounds `ddchSeries_one_le_radius` and
   `ddchSeries_one_le_radius_real`, complex/real ODE solutions
   `ddchSeries_evalSeries_isDDCHComplexODESolOn` and `ddchSeries_evalAt_isDDCHODESolOn`, partial-sum
   convergence `ddchSeries_partialSum_tendsto_and_cauchySeq`, and root-test formulas.
-/

public section

namespace Papers.arxiv_2405_16986

open Filter Metric PowerSeries Set
open scoped BigOperators ENNReal Matrix NNReal PowerSeries Topology

/-! ### 1. Deformed Double-Confluent Heun Differential Equation -/

section DDCHODE

/-- Real solution predicate for the deformed double-confluent Heun differential equation
(`defheund`) in normal form on `S ⊆ ℝ`:
$R'' + \frac{2u^5 - 4u^3 + 2u}{(u-1)^3 (u+1)^3} R'
  + \frac{(A_1 u^2 + A_2 u + A_3) + (A_4 (\mathrm{artanh}\,u)^3 + A_5 (\mathrm{artanh}\,u)^2
    + A_6 \mathrm{artanh}\,u) u}{(u-1)^3 (u+1)^3} R = 0$. -/
def IsDDCHODESolOn (A₁ A₂ A₃ A₄ A₅ A₆ : ℝ) (R : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun u ↦ (2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3))
    (fun u ↦ ((A₁ * u ^ 2 + A₂ * u + A₃) +
      (A₄ * (Real.artanh u) ^ 3 + A₅ * (Real.artanh u) ^ 2 + A₆ * Real.artanh u) * u) /
      ((u - 1) ^ 3 * (u + 1) ^ 3))
    R S

/-- Definitional unfolding of `IsDDCHODESolOn`. -/
theorem isDDCHODESolOn_def (A₁ A₂ A₃ A₄ A₅ A₆ : ℝ) (R : ℝ → ℝ) (S : Set ℝ) :
    IsDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun u ↦ (2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3))
        (fun u ↦ ((A₁ * u ^ 2 + A₂ * u + A₃) +
          (A₄ * (Real.artanh u) ^ 3 + A₅ * (Real.artanh u) ^ 2 + A₆ * Real.artanh u) * u) /
          ((u - 1) ^ 3 * (u + 1) ^ 3))
        R S := by
  rfl

/-- Pointwise characterization of `IsDDCHODESolOn`. -/
@[simp, grind =]
theorem isDDCHODESolOn_iff (A₁ A₂ A₃ A₄ A₅ A₆ : ℝ) (R : ℝ → ℝ) (S : Set ℝ) :
    IsDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S ↔
      ∀ u ∈ S, DifferentiableAt ℝ R u ∧ DifferentiableAt ℝ (deriv R) u ∧
        deriv (deriv R) u +
          ((2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3)) * deriv R u +
          (((A₁ * u ^ 2 + A₂ * u + A₃) +
            (A₄ * (Real.artanh u) ^ 3 + A₅ * (Real.artanh u) ^ 2 + A₆ * Real.artanh u) * u) /
            ((u - 1) ^ 3 * (u + 1) ^ 3)) * R u = 0 := by
  rw [isDDCHODESolOn_def, ODE.isSecondOrderLinearODESolOn_iff]
  simp only [one_mul]

/-- Domain monotonicity for `IsDDCHODESolOn`. -/
theorem IsDDCHODESolOn.mono {A₁ A₂ A₃ A₄ A₅ A₆ : ℝ} {R : ℝ → ℝ} {S T : Set ℝ}
    (hR : IsDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R T) (hST : S ⊆ T) :
    IsDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S :=
  ODE.IsSecondOrderLinearODESolOn.mono hR hST

/-- Cleared-denominator form of the real DDCH differential equation on `S ⊆ ℝ`. -/
def IsClearedDDCHODESolOn (A₁ A₂ A₃ A₄ A₅ A₆ : ℝ) (R : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun u ↦ (u - 1) ^ 3 * (u + 1) ^ 3)
    (fun u ↦ 2 * u ^ 5 - 4 * u ^ 3 + 2 * u)
    (fun u ↦ (A₁ * u ^ 2 + A₂ * u + A₃) +
      (A₄ * (Real.artanh u) ^ 3 + A₅ * (Real.artanh u) ^ 2 + A₆ * Real.artanh u) * u)
    R S

/-- Definitional unfolding of `IsClearedDDCHODESolOn`. -/
theorem isClearedDDCHODESolOn_def (A₁ A₂ A₃ A₄ A₅ A₆ : ℝ) (R : ℝ → ℝ) (S : Set ℝ) :
    IsClearedDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S =
      ODE.IsSecondOrderLinearODESolOn (fun u ↦ (u - 1) ^ 3 * (u + 1) ^ 3)
        (fun u ↦ 2 * u ^ 5 - 4 * u ^ 3 + 2 * u)
        (fun u ↦ (A₁ * u ^ 2 + A₂ * u + A₃) +
          (A₄ * (Real.artanh u) ^ 3 + A₅ * (Real.artanh u) ^ 2 + A₆ * Real.artanh u) * u)
        R S := by
  rfl

/-- Pointwise characterization of `IsClearedDDCHODESolOn`. -/
@[simp, grind =]
theorem isClearedDDCHODESolOn_iff (A₁ A₂ A₃ A₄ A₅ A₆ : ℝ) (R : ℝ → ℝ) (S : Set ℝ) :
    IsClearedDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S ↔
      ∀ u ∈ S, DifferentiableAt ℝ R u ∧ DifferentiableAt ℝ (deriv R) u ∧
        ((u - 1) ^ 3 * (u + 1) ^ 3) * deriv (deriv R) u +
          (2 * u ^ 5 - 4 * u ^ 3 + 2 * u) * deriv R u +
          ((A₁ * u ^ 2 + A₂ * u + A₃) +
            (A₄ * (Real.artanh u) ^ 3 + A₅ * (Real.artanh u) ^ 2 + A₆ * Real.artanh u) * u) *
            R u = 0 := by
  rw [isClearedDDCHODESolOn_def]
  exact ODE.isSecondOrderLinearODESolOn_iff _ _ _ R S

/-- Domain monotonicity for `IsClearedDDCHODESolOn`. -/
theorem IsClearedDDCHODESolOn.mono {A₁ A₂ A₃ A₄ A₅ A₆ : ℝ} {R : ℝ → ℝ} {S T : Set ℝ}
    (hR : IsClearedDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R T) (hST : S ⊆ T) :
    IsClearedDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S :=
  ODE.IsSecondOrderLinearODESolOn.mono hR hST

private lemma ddch_denom_ne_zero {𝕜 : Type*} [Field 𝕜] {u : 𝕜} (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    (u - 1) ^ 3 * (u + 1) ^ 3 ≠ 0 := by
  have h1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
  exact mul_ne_zero (pow_ne_zero 3 h1) (pow_ne_zero 3 h2)

/-- Away from the irregular singular points `u = ±1`, the normal-form real DDCH ODE is equivalent
to its cleared-denominator form. -/
theorem isDDCHODESolOn_iff_isClearedDDCHODESolOn {A₁ A₂ A₃ A₄ A₅ A₆ : ℝ} {R : ℝ → ℝ} {S : Set ℝ}
    (hS : ∀ u ∈ S, u ≠ 1 ∧ u ≠ -1) :
    IsDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S ↔ IsClearedDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S := by
  rw [isDDCHODESolOn_def, isClearedDDCHODESolOn_def]
  have hm : ∀ u ∈ S, (u - 1) ^ 3 * (u + 1) ^ 3 ≠ 0 := fun u hu ↦
    ddch_denom_ne_zero (hS u hu).1 (hS u hu).2
  have hiff := ODE.isSecondOrderLinearODESolOn_mul_left_iff
    (p₂ := fun _ ↦ (1 : ℝ))
    (p₁ := fun u ↦ (2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3))
    (p₀ := fun u ↦ ((A₁ * u ^ 2 + A₂ * u + A₃) +
      (A₄ * (Real.artanh u) ^ 3 + A₅ * (Real.artanh u) ^ 2 + A₆ * Real.artanh u) * u) /
      ((u - 1) ^ 3 * (u + 1) ^ 3))
    (m := fun u ↦ (u - 1) ^ 3 * (u + 1) ^ 3) (y := R) hm
  refine hiff.symm.trans ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩ <;>
  · obtain ⟨d1, d2, heq⟩ := h u hu
    refine ⟨d1, d2, ?_⟩
    have hnz := hm u hu
    simp only [mul_one, mul_div_cancel₀ _ hnz] at heq ⊢
    exact heq

/-- When `A₄ = A₅ = A₆ = 0`, `IsDDCHODESolOn` reduces to `IsDCHODESolOn 0 A₁ A₂ A₃`. -/
theorem isDDCHODESolOn_of_A4_A5_A6_eq_zero_iff (A₁ A₂ A₃ : ℝ) (R : ℝ → ℝ) (S : Set ℝ) :
    IsDDCHODESolOn A₁ A₂ A₃ 0 0 0 R S ↔ IsDCHODESolOn 0 A₁ A₂ A₃ R S := by
  simp [isDDCHODESolOn_iff, isDCHODESolOn_iff]

/-- When `A₄ = A₅ = A₆ = 0`, `IsClearedDDCHODESolOn` reduces to
`IsClearedDCHODESolOn 0 A₁ A₂ A₃`. -/
theorem isClearedDDCHODESolOn_of_A4_A5_A6_eq_zero_iff (A₁ A₂ A₃ : ℝ) (R : ℝ → ℝ) (S : Set ℝ) :
    IsClearedDDCHODESolOn A₁ A₂ A₃ 0 0 0 R S ↔ IsClearedDCHODESolOn 0 A₁ A₂ A₃ R S := by
  simp [isClearedDDCHODESolOn_iff, isClearedDCHODESolOn_iff]

/-- Complex solution predicate for the deformed double-confluent Heun differential equation on
`S ⊆ ℂ`, using `(PowerSeries.artanh ℂ).evalSeries` in place of `Real.artanh`. -/
def IsDDCHComplexODESolOn (A₁ A₂ A₃ A₄ A₅ A₆ : ℂ) (R : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ (2 * z ^ 5 - 4 * z ^ 3 + 2 * z) / ((z - 1) ^ 3 * (z + 1) ^ 3))
    (fun z ↦ ((A₁ * z ^ 2 + A₂ * z + A₃) +
      (A₄ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 3 +
        A₅ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 2 +
        A₆ * (PowerSeries.artanh ℂ).evalSeries z) * z) /
      ((z - 1) ^ 3 * (z + 1) ^ 3))
    R S

/-- Definitional unfolding of `IsDDCHComplexODESolOn`. -/
theorem isDDCHComplexODESolOn_def (A₁ A₂ A₃ A₄ A₅ A₆ : ℂ) (R : ℂ → ℂ) (S : Set ℂ) :
    IsDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ (2 * z ^ 5 - 4 * z ^ 3 + 2 * z) / ((z - 1) ^ 3 * (z + 1) ^ 3))
        (fun z ↦ ((A₁ * z ^ 2 + A₂ * z + A₃) +
          (A₄ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 3 +
            A₅ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 2 +
            A₆ * (PowerSeries.artanh ℂ).evalSeries z) * z) /
          ((z - 1) ^ 3 * (z + 1) ^ 3))
        R S := by
  rfl

/-- Pointwise characterization of `IsDDCHComplexODESolOn`. -/
@[simp, grind =]
theorem isDDCHComplexODESolOn_iff (A₁ A₂ A₃ A₄ A₅ A₆ : ℂ) (R : ℂ → ℂ) (S : Set ℂ) :
    IsDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S ↔
      ∀ z ∈ S, DifferentiableAt ℂ R z ∧ DifferentiableAt ℂ (deriv R) z ∧
        deriv (deriv R) z +
          ((2 * z ^ 5 - 4 * z ^ 3 + 2 * z) / ((z - 1) ^ 3 * (z + 1) ^ 3)) * deriv R z +
          (((A₁ * z ^ 2 + A₂ * z + A₃) +
            (A₄ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 3 +
              A₅ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 2 +
              A₆ * (PowerSeries.artanh ℂ).evalSeries z) * z) /
            ((z - 1) ^ 3 * (z + 1) ^ 3)) * R z = 0 := by
  rw [isDDCHComplexODESolOn_def, ODE.isSecondOrderLinearODESolOn_iff]
  simp only [one_mul]

/-- Domain monotonicity for `IsDDCHComplexODESolOn`. -/
theorem IsDDCHComplexODESolOn.mono {A₁ A₂ A₃ A₄ A₅ A₆ : ℂ} {R : ℂ → ℂ} {S T : Set ℂ}
    (hR : IsDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R T) (hST : S ⊆ T) :
    IsDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S :=
  ODE.IsSecondOrderLinearODESolOn.mono hR hST

/-- Cleared-denominator form of the complex DDCH differential equation on `S ⊆ ℂ`. -/
def IsClearedDDCHComplexODESolOn (A₁ A₂ A₃ A₄ A₅ A₆ : ℂ) (R : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun z ↦ (z - 1) ^ 3 * (z + 1) ^ 3)
    (fun z ↦ 2 * z ^ 5 - 4 * z ^ 3 + 2 * z)
    (fun z ↦ (A₁ * z ^ 2 + A₂ * z + A₃) +
      (A₄ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 3 +
        A₅ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 2 +
        A₆ * (PowerSeries.artanh ℂ).evalSeries z) * z)
    R S

/-- Definitional unfolding of `IsClearedDDCHComplexODESolOn`. -/
theorem isClearedDDCHComplexODESolOn_def (A₁ A₂ A₃ A₄ A₅ A₆ : ℂ) (R : ℂ → ℂ) (S : Set ℂ) :
    IsClearedDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S =
      ODE.IsSecondOrderLinearODESolOn (fun z ↦ (z - 1) ^ 3 * (z + 1) ^ 3)
        (fun z ↦ 2 * z ^ 5 - 4 * z ^ 3 + 2 * z)
        (fun z ↦ (A₁ * z ^ 2 + A₂ * z + A₃) +
          (A₄ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 3 +
            A₅ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 2 +
            A₆ * (PowerSeries.artanh ℂ).evalSeries z) * z)
        R S := by
  rfl

/-- Pointwise characterization of `IsClearedDDCHComplexODESolOn`. -/
@[simp, grind =]
theorem isClearedDDCHComplexODESolOn_iff (A₁ A₂ A₃ A₄ A₅ A₆ : ℂ) (R : ℂ → ℂ) (S : Set ℂ) :
    IsClearedDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S ↔
      ∀ z ∈ S, DifferentiableAt ℂ R z ∧ DifferentiableAt ℂ (deriv R) z ∧
        ((z - 1) ^ 3 * (z + 1) ^ 3) * deriv (deriv R) z +
          (2 * z ^ 5 - 4 * z ^ 3 + 2 * z) * deriv R z +
          ((A₁ * z ^ 2 + A₂ * z + A₃) +
            (A₄ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 3 +
              A₅ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 2 +
              A₆ * (PowerSeries.artanh ℂ).evalSeries z) * z) * R z = 0 := by
  rw [isClearedDDCHComplexODESolOn_def]
  exact ODE.isSecondOrderLinearODESolOn_iff _ _ _ R S

/-- Domain monotonicity for `IsClearedDDCHComplexODESolOn`. -/
theorem IsClearedDDCHComplexODESolOn.mono {A₁ A₂ A₃ A₄ A₅ A₆ : ℂ} {R : ℂ → ℂ} {S T : Set ℂ}
    (hR : IsClearedDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R T) (hST : S ⊆ T) :
    IsClearedDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S :=
  ODE.IsSecondOrderLinearODESolOn.mono hR hST

/-- Away from `z = ±1`, the normal-form complex DDCH ODE is equivalent to its cleared-denominator
form. -/
theorem isDDCHComplexODESolOn_iff_isClearedDDCHComplexODESolOn {A₁ A₂ A₃ A₄ A₅ A₆ : ℂ}
    {R : ℂ → ℂ} {S : Set ℂ} (hS : ∀ z ∈ S, z ≠ 1 ∧ z ≠ -1) :
    IsDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S ↔
      IsClearedDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ R S := by
  rw [isDDCHComplexODESolOn_def, isClearedDDCHComplexODESolOn_def]
  have hm : ∀ z ∈ S, (z - 1) ^ 3 * (z + 1) ^ 3 ≠ 0 := fun z hz ↦
    ddch_denom_ne_zero (hS z hz).1 (hS z hz).2
  have hiff := ODE.isSecondOrderLinearODESolOn_mul_left_iff
    (p₂ := fun _ ↦ (1 : ℂ))
    (p₁ := fun z ↦ (2 * z ^ 5 - 4 * z ^ 3 + 2 * z) / ((z - 1) ^ 3 * (z + 1) ^ 3))
    (p₀ := fun z ↦ ((A₁ * z ^ 2 + A₂ * z + A₃) +
      (A₄ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 3 +
        A₅ * ((PowerSeries.artanh ℂ).evalSeries z) ^ 2 +
        A₆ * (PowerSeries.artanh ℂ).evalSeries z) * z) /
      ((z - 1) ^ 3 * (z + 1) ^ 3))
    (m := fun z ↦ (z - 1) ^ 3 * (z + 1) ^ 3) (y := R) hm
  refine hiff.symm.trans ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩ <;>
  · obtain ⟨d1, d2, heq⟩ := h z hz
    refine ⟨d1, d2, ?_⟩
    have hnz := hm z hz
    simp only [mul_one, mul_div_cancel₀ _ hnz] at heq ⊢
    exact heq

/-- When `A₄ = A₅ = A₆ = 0`, `IsDDCHComplexODESolOn` reduces to `IsDCHODESolOn 0 A₁ A₂ A₃`. -/
theorem isDDCHComplexODESolOn_of_A4_A5_A6_eq_zero_iff (A₁ A₂ A₃ : ℂ) (R : ℂ → ℂ) (S : Set ℂ) :
    IsDDCHComplexODESolOn A₁ A₂ A₃ 0 0 0 R S ↔ IsDCHODESolOn 0 A₁ A₂ A₃ R S := by
  simp [isDDCHComplexODESolOn_iff, isDCHODESolOn_iff]

/-- When `A₄ = A₅ = A₆ = 0`, `IsClearedDDCHComplexODESolOn` reduces to
`IsClearedDCHODESolOn 0 A₁ A₂ A₃`. -/
theorem isClearedDDCHComplexODESolOn_of_A4_A5_A6_eq_zero_iff (A₁ A₂ A₃ : ℂ) (R : ℂ → ℂ)
    (S : Set ℂ) :
    IsClearedDDCHComplexODESolOn A₁ A₂ A₃ 0 0 0 R S ↔ IsClearedDCHODESolOn 0 A₁ A₂ A₃ R S := by
  simp [isClearedDDCHComplexODESolOn_iff, isClearedDCHODESolOn_iff]

end DDCHODE

/-! ### 2. Cauchy-Product Formal Power Series Operator and `artanh` Powers -/

section ArtanhPowersAndOperator

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), f m = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- Cauchy-product coefficient formula for `(PowerSeries.artanh R) ^ 2`. -/
theorem coeff_artanh_pow_two_eq (n : ℕ) :
    coeff n ((PowerSeries.artanh R) ^ 2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff p.1 (PowerSeries.artanh R) * coeff p.2 (PowerSeries.artanh R) := by
  rw [sq, coeff_mul]

/-- Odd-degree coefficients of `(PowerSeries.artanh R) ^ 2` vanish. -/
theorem coeff_two_mul_add_one_artanh_pow_two (k : ℕ) :
    coeff (2 * k + 1) ((PowerSeries.artanh R) ^ 2) = 0 := by
  rw [coeff_artanh_pow_two_eq]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases hp1 : Odd p.1
  · have hp2 : ¬ Odd p.2 := by
      rcases Nat.even_or_odd p.2 with h2 | h2
      · exact Nat.not_odd_iff_even.mpr h2
      · exfalso; obtain ⟨a, ha⟩ := hp1; obtain ⟨b, hb⟩ := h2; omega
    simp [coeff_artanh, hp2]
  · simp [coeff_artanh, hp1]

/-- Even-degree (`≥ 2`) coefficient formula for `(PowerSeries.artanh R) ^ 2`. -/
theorem coeff_two_mul_add_two_artanh_pow_two (k : ℕ) :
    coeff (2 * k + 2) ((PowerSeries.artanh R) ^ 2) =
      ∑ j ∈ Finset.range (k + 1),
        coeff (2 * j + 1) (PowerSeries.artanh R) *
          coeff (2 * (k - j) + 1) (PowerSeries.artanh R) := by
  rw [coeff_artanh_pow_two_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (PowerSeries.artanh R) * coeff j (PowerSeries.artanh R))]
  rw [Nat.succ_eq_add_one, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, Finset.sum_range_succ,
    coeff_two_mul_artanh (k + 1), zero_mul, add_zero, sum_range_two_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_two_mul_artanh j, zero_mul, zero_add,
    show 2 * k + 2 - (2 * j + 1) = 2 * (k - j) + 1 by omega]

/-- Degree-0 coefficient of `(PowerSeries.artanh R) ^ 2`. -/
theorem coeff_zero_artanh_pow_two : coeff 0 ((PowerSeries.artanh R) ^ 2) = 0 := by
  rw [coeff_artanh_pow_two_eq]; simp

/-- Degree-2 coefficient of `(PowerSeries.artanh R) ^ 2`. -/
theorem coeff_two_artanh_pow_two : coeff 2 ((PowerSeries.artanh R) ^ 2) = 1 := by
  simpa using coeff_two_mul_add_two_artanh_pow_two (R := R) 0

/-- Degree-4 coefficient of `(PowerSeries.artanh R) ^ 2`. -/
theorem coeff_four_artanh_pow_two :
    coeff 4 ((PowerSeries.artanh R) ^ 2) = algebraMap ℚ R (2 / 3 : ℚ) := by
  have h := coeff_two_mul_add_two_artanh_pow_two (R := R) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_two_mul_add_one_artanh] at h
  rw [h]; push_cast; simp only [← map_mul, ← map_add]; norm_num

/-- Degree-6 coefficient of `(PowerSeries.artanh R) ^ 2`. -/
theorem coeff_six_artanh_pow_two :
    coeff 6 ((PowerSeries.artanh R) ^ 2) = algebraMap ℚ R (23 / 45 : ℚ) := by
  have h := coeff_two_mul_add_two_artanh_pow_two (R := R) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_two_mul_add_one_artanh] at h
  rw [h]; push_cast; simp only [← map_mul, ← map_add]; norm_num

/-- Degree-8 coefficient of `(PowerSeries.artanh R) ^ 2`. -/
theorem coeff_eight_artanh_pow_two :
    coeff 8 ((PowerSeries.artanh R) ^ 2) = algebraMap ℚ R (44 / 105 : ℚ) := by
  have h := coeff_two_mul_add_two_artanh_pow_two (R := R) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_two_mul_add_one_artanh] at h
  rw [h]; push_cast; simp only [← map_mul, ← map_add]; norm_num

/-- Degree-10 coefficient of `(PowerSeries.artanh R) ^ 2`. -/
theorem coeff_ten_artanh_pow_two :
    coeff 10 ((PowerSeries.artanh R) ^ 2) = algebraMap ℚ R (563 / 1575 : ℚ) := by
  have h := coeff_two_mul_add_two_artanh_pow_two (R := R) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_two_mul_add_one_artanh] at h
  rw [h]; push_cast; simp only [← map_mul, ← map_add]; norm_num

/-- Cauchy-product coefficient formula for `(PowerSeries.artanh R) ^ 3`. -/
theorem coeff_artanh_pow_three_eq (n : ℕ) :
    coeff n ((PowerSeries.artanh R) ^ 3) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff p.1 ((PowerSeries.artanh R) ^ 2) * coeff p.2 (PowerSeries.artanh R) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, coeff_mul]

/-- Even-degree coefficients of `(PowerSeries.artanh R) ^ 3` vanish. -/
theorem coeff_two_mul_artanh_pow_three (k : ℕ) :
    coeff (2 * k) ((PowerSeries.artanh R) ^ 3) = 0 := by
  rw [coeff_artanh_pow_three_eq]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rcases Nat.even_or_odd p.2 with h2 | ⟨m, hm⟩
  · simp [coeff_artanh, Nat.not_odd_iff_even.mpr h2]
  · have hp1 : ∃ j, p.1 = 2 * j + 1 := ⟨p.1 / 2, by omega⟩
    rcases hp1 with ⟨j, hj⟩
    rw [hj, coeff_two_mul_add_one_artanh_pow_two, zero_mul]

/-- Odd-degree coefficient formula for `(PowerSeries.artanh R) ^ 3`. -/
theorem coeff_two_mul_add_one_artanh_pow_three (k : ℕ) :
    coeff (2 * k + 1) ((PowerSeries.artanh R) ^ 3) =
      ∑ j ∈ Finset.range (k + 1),
        coeff (2 * j) ((PowerSeries.artanh R) ^ 2) *
          coeff (2 * (k - j) + 1) (PowerSeries.artanh R) := by
  rw [coeff_artanh_pow_three_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i ((PowerSeries.artanh R) ^ 2) * coeff j (PowerSeries.artanh R))]
  rw [Nat.succ_eq_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, sum_range_two_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_two_mul_add_one_artanh_pow_two, zero_mul, add_zero,
    show 2 * k + 1 - 2 * j = 2 * (k - j) + 1 by omega]

/-- Degree-1 coefficient of `(PowerSeries.artanh R) ^ 3`. -/
theorem coeff_one_artanh_pow_three : coeff 1 ((PowerSeries.artanh R) ^ 3) = 0 := by
  simpa [coeff_zero_artanh_pow_two] using coeff_two_mul_add_one_artanh_pow_three (R := R) 0

/-- Degree-3 coefficient of `(PowerSeries.artanh R) ^ 3`. -/
theorem coeff_three_artanh_pow_three : coeff 3 ((PowerSeries.artanh R) ^ 3) = 1 := by
  have h := coeff_two_mul_add_one_artanh_pow_three (R := R) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero,
    coeff_zero_artanh_pow_two, Nat.mul_one, coeff_two_artanh_pow_two,
    coeff_two_mul_add_one_artanh] at h
  simpa using h

/-- Degree-5 coefficient of `(PowerSeries.artanh R) ^ 3`. -/
theorem coeff_five_artanh_pow_three : coeff 5 ((PowerSeries.artanh R) ^ 3) = 1 := by
  have h := coeff_two_mul_add_one_artanh_pow_three (R := R) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_two_mul_add_one_artanh] at h
  norm_num at h
  rw [h, coeff_two_artanh_pow_two, coeff_four_artanh_pow_two]
  simp only [one_mul, ← map_add]
  norm_num

/-- Degree-7 coefficient of `(PowerSeries.artanh R) ^ 3`. -/
theorem coeff_seven_artanh_pow_three :
    coeff 7 ((PowerSeries.artanh R) ^ 3) = algebraMap ℚ R (14 / 15 : ℚ) := by
  have h := coeff_two_mul_add_one_artanh_pow_three (R := R) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_two_mul_add_one_artanh] at h
  norm_num at h
  rw [h, coeff_two_artanh_pow_two, coeff_four_artanh_pow_two, coeff_six_artanh_pow_two]
  simp only [one_mul, ← map_mul, ← map_add]
  norm_num

/-- Degree-9 coefficient of `(PowerSeries.artanh R) ^ 3`. -/
theorem coeff_nine_artanh_pow_three :
    coeff 9 ((PowerSeries.artanh R) ^ 3) = algebraMap ℚ R (818 / 945 : ℚ) := by
  have h := coeff_two_mul_add_one_artanh_pow_three (R := R) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_two_mul_add_one_artanh] at h
  norm_num at h
  rw [h, coeff_two_artanh_pow_two, coeff_four_artanh_pow_two, coeff_six_artanh_pow_two,
    coeff_eight_artanh_pow_two]
  simp only [one_mul, ← map_mul, ← map_add]
  norm_num

/-- Degree-11 coefficient of `(PowerSeries.artanh R) ^ 3`. -/
theorem coeff_eleven_artanh_pow_three :
    coeff 11 ((PowerSeries.artanh R) ^ 3) = algebraMap ℚ R (141 / 175 : ℚ) := by
  have h := coeff_two_mul_add_one_artanh_pow_three (R := R) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_two_mul_add_one_artanh] at h
  norm_num at h
  rw [h, coeff_two_artanh_pow_two, coeff_four_artanh_pow_two, coeff_six_artanh_pow_two,
    coeff_eight_artanh_pow_two, coeff_ten_artanh_pow_two]
  simp only [one_mul, ← map_mul, ← map_add]
  norm_num

/-- Formal power series of the zero-order coefficient `F₁(X) + F₂(X)` in the cleared DDCH
operator. -/
noncomputable def ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) : R⟦X⟧ :=
  (C A₁ * X ^ 2 + C A₂ * X + C A₃) +
    (C A₄ * (PowerSeries.artanh R) ^ 3 + C A₅ * (PowerSeries.artanh R) ^ 2 +
      C A₆ * PowerSeries.artanh R) * X

/-- Definitional unfolding of `ddchSeriesP0`. -/
theorem ddchSeriesP0_def (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆ =
      (C A₁ * X ^ 2 + C A₂ * X + C A₃) +
        (C A₄ * (PowerSeries.artanh R) ^ 3 + C A₅ * (PowerSeries.artanh R) ^ 2 +
          C A₆ * PowerSeries.artanh R) * X := by
  rfl

/-- Reduction of `ddchSeriesP0` to `dchPolyP0 0 A₁ A₂ A₃` when `A₄ = A₅ = A₆ = 0`. -/
@[simp]
theorem ddchSeriesP0_of_A4_A5_A6_eq_zero (A₁ A₂ A₃ : R) :
    ddchSeriesP0 A₁ A₂ A₃ 0 0 0 = dchPolyP0 (0 : R) A₁ A₂ A₃ := by
  rw [ddchSeriesP0_def, dchPolyP0_def]
  simp

/-- Mapping `ddchSeriesP0` along a ring homomorphism `φ : R →+* S` between `ℚ`-algebras transforms
parameters componentwise. -/
theorem ddchSeriesP0_map {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆).map φ =
      ddchSeriesP0 (φ A₁) (φ A₂) (φ A₃) (φ A₄) (φ A₅) (φ A₆) := by
  rw [ddchSeriesP0_def, ddchSeriesP0_def]
  simp only [map_add, map_mul, map_pow, map_C, map_X, PowerSeries.map_artanh]

/-- Constant coefficient of `ddchSeriesP0`. -/
@[simp]
theorem constantCoeff_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    constantCoeff (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = A₃ := by
  rw [ddchSeriesP0_def]
  simp

/-- Degree-0 coefficient of `ddchSeriesP0`. -/
theorem coeff_zero_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 0 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = A₃ := by
  rw [coeff_zero_eq_constantCoeff, constantCoeff_ddchSeriesP0]

/-- Degree-1 coefficient of `ddchSeriesP0`. -/
theorem coeff_one_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = A₂ := by
  rw [ddchSeriesP0_def, map_add, map_add, map_add, coeff_C_mul, coeff_X_pow,
    coeff_C_mul, coeff_X, coeff_C, mul_comm _ (X : R⟦X⟧), coeff_succ_X_mul]
  simp

/-- Degree-2 coefficient of `ddchSeriesP0`. -/
theorem coeff_two_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 2 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = A₁ + A₆ := by
  rw [ddchSeriesP0_def, map_add, map_add, map_add, coeff_C_mul, coeff_X_pow,
    coeff_C_mul, coeff_X, coeff_C, mul_comm _ (X : R⟦X⟧), coeff_succ_X_mul]
  simp [coeff_one_artanh_pow_three, coeff_two_mul_add_one_artanh_pow_two 0]

/-- Degree-`(n + 3)` coefficient of `ddchSeriesP0`. -/
theorem coeff_add_three_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) (n : ℕ) :
    coeff (n + 3) (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) =
      A₄ * coeff (n + 2) ((PowerSeries.artanh R) ^ 3) +
        A₅ * coeff (n + 2) ((PowerSeries.artanh R) ^ 2) +
        A₆ * coeff (n + 2) (PowerSeries.artanh R) := by
  rw [ddchSeriesP0_def, map_add, map_add, map_add, coeff_C_mul, coeff_X_pow,
    coeff_C_mul, coeff_X, coeff_C, mul_comm _ (X : R⟦X⟧), coeff_succ_X_mul]
  simp [show n + 3 ≠ 2 by omega, show n + 3 ≠ 1 by omega]

/-- Formal linear differential operator on `R⟦X⟧` corresponding to the cleared deformed
double-confluent Heun equation (`defheund`). -/
noncomputable def ddchDiffOp (A₁ A₂ A₃ A₄ A₅ A₆ : R) : R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  LinearMap.mulLeft R (dchPolyP2 R) ∘ₗ
      (PowerSeries.derivative.toLinearMap ∘ₗ PowerSeries.derivative.toLinearMap) +
    LinearMap.mulLeft R (dchPolyP1 (0 : R)) ∘ₗ PowerSeries.derivative.toLinearMap +
    LinearMap.mulLeft R (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆)

/-- Definitional unfolding of `ddchDiffOp`. -/
theorem ddchDiffOp_def (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ =
      LinearMap.mulLeft R (dchPolyP2 R) ∘ₗ
          (PowerSeries.derivative.toLinearMap ∘ₗ PowerSeries.derivative.toLinearMap) +
        LinearMap.mulLeft R (dchPolyP1 (0 : R)) ∘ₗ PowerSeries.derivative.toLinearMap +
        LinearMap.mulLeft R (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) := by
  rfl

/-- Action of `ddchDiffOp` on a formal power series `φ : R⟦X⟧`. -/
@[simp]
theorem ddchDiffOp_apply (A₁ A₂ A₃ A₄ A₅ A₆ : R) (φ : R⟦X⟧) :
    ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ φ =
      dchPolyP2 R * d⁄dX (d⁄dX φ) + dchPolyP1 (0 : R) * d⁄dX φ +
        ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆ * φ := by
  rfl

/-- When `A₄ = A₅ = A₆ = 0`, `ddchDiffOp` reduces to `dchDiffOp 0 A₁ A₂ A₃`. -/
theorem ddchDiffOp_of_A4_A5_A6_eq_zero (A₁ A₂ A₃ : R) :
    ddchDiffOp A₁ A₂ A₃ 0 0 0 = dchDiffOp (0 : R) A₁ A₂ A₃ := by
  ext φ
  simp only [ddchDiffOp_apply, dchDiffOp_apply, ← dchPolyP2_def, ← dchPolyP1_def,
    ← dchPolyP0_def, ddchSeriesP0_of_A4_A5_A6_eq_zero]

/-- Lower-order Cauchy-product contribution in degree `k` of `ddchDiffOp A₁ ... A₆ φ`, depending
only on `b j` for `j ≤ k` (hence `j ≤ k + 1`). -/
noncomputable def ddchLowerCoeff (A₁ A₂ A₃ A₄ A₅ A₆ : R) (b : ℕ → R) : ℕ → R
  | 0 => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0,
      coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2
  | 1 => 2 * b 1 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1,
      coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2
  | 2 => 10 * b 2 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 2,
      coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2
  | 3 => -4 * b 1 + 24 * b 3 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 3,
      coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2
  | n + 4 =>
      (n : R) * (n + 1) * b n - ((n : R) + 2) * (3 * (n : R) + 7) * b (n + 2) +
        ((n : R) + 4) * (3 * (n : R) + 11) * b (n + 4) +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 4),
          coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2

/-- Degree-0 equation for `ddchLowerCoeff`. -/
theorem ddchLowerCoeff_zero (A₁ A₂ A₃ A₄ A₅ A₆ : R) (b : ℕ → R) :
    ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ b 0 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0,
        coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2 := by
  rfl

/-- Degree-1 equation for `ddchLowerCoeff`. -/
theorem ddchLowerCoeff_one (A₁ A₂ A₃ A₄ A₅ A₆ : R) (b : ℕ → R) :
    ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ b 1 =
      2 * b 1 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1,
        coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2 := by
  rfl

/-- Degree-2 equation for `ddchLowerCoeff`. -/
theorem ddchLowerCoeff_two (A₁ A₂ A₃ A₄ A₅ A₆ : R) (b : ℕ → R) :
    ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ b 2 =
      10 * b 2 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 2,
        coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2 := by
  rfl

/-- Degree-3 equation for `ddchLowerCoeff`. -/
theorem ddchLowerCoeff_three (A₁ A₂ A₃ A₄ A₅ A₆ : R) (b : ℕ → R) :
    ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ b 3 =
      -4 * b 1 + 24 * b 3 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 3,
        coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2 := by
  rfl

/-- Degree-`(n + 4)` equation for `ddchLowerCoeff`. -/
theorem ddchLowerCoeff_add_four (A₁ A₂ A₃ A₄ A₅ A₆ : R) (b : ℕ → R) (n : ℕ) :
    ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ b (n + 4) =
      (n : R) * (n + 1) * b n - ((n : R) + 2) * (3 * (n : R) + 7) * b (n + 2) +
        ((n : R) + 4) * (3 * (n : R) + 11) * b (n + 4) +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 4),
          coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2 := by
  rfl

/-- `ddchLowerCoeff ... b k` depends only on `b j` for `j ≤ k + 1`. -/
theorem ddchLowerCoeff_congr (A₁ A₂ A₃ A₄ A₅ A₆ : R) {b₁ b₂ : ℕ → R} {k : ℕ}
    (h : ∀ j ≤ k + 1, b₁ j = b₂ j) :
    ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₁ k = ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₂ k := by
  have hsum : ∀ m ≤ k,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b₁ p.2 =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b₂ p.2 := by
    intro m hm
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [h p.2 (by omega)]
  match k with
  | 0 => simp only [ddchLowerCoeff_zero]; exact hsum 0 le_rfl
  | 1 => simp only [ddchLowerCoeff_one, h 1 (by omega), hsum 1 le_rfl]
  | 2 => simp only [ddchLowerCoeff_two, h 2 (by omega), hsum 2 le_rfl]
  | 3 => simp only [ddchLowerCoeff_three, h 1 (by omega), h 3 (by omega), hsum 3 le_rfl]
  | n + 4 =>
    simp only [ddchLowerCoeff_add_four, h n (by omega), h (n + 2) (by omega),
      h (n + 4) (by omega), hsum (n + 4) le_rfl]

/-- Mapping `ddchLowerCoeff` along a ring homomorphism `φ : R →+* S` between `ℚ`-algebras. -/
theorem ddchLowerCoeff_map {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (A₁ A₂ A₃ A₄ A₅ A₆ : R) (b : ℕ → R) (k : ℕ) :
    φ (ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ b k) =
      ddchLowerCoeff (φ A₁) (φ A₂) (φ A₃) (φ A₄) (φ A₅) (φ A₆) (fun j ↦ φ (b j)) k := by
  have hsum : ∀ m : ℕ,
      φ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * b p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          coeff p.1 (ddchSeriesP0 (φ A₁) (φ A₂) (φ A₃) (φ A₄) (φ A₅) (φ A₆)) * φ (b p.2) := by
    intro m
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, ← coeff_map, ddchSeriesP0_map]
  match k with
  | 0 => rw [ddchLowerCoeff_zero, ddchLowerCoeff_zero, hsum]
  | 1 => rw [ddchLowerCoeff_one, ddchLowerCoeff_one, map_add, map_mul, map_ofNat, hsum]
  | 2 => rw [ddchLowerCoeff_two, ddchLowerCoeff_two, map_add, map_mul, map_ofNat, hsum]
  | 3 =>
    rw [ddchLowerCoeff_three, ddchLowerCoeff_three, map_add, map_add, map_mul, map_neg,
      map_ofNat, map_mul, map_ofNat, hsum]
  | n + 4 =>
    rw [ddchLowerCoeff_add_four, ddchLowerCoeff_add_four]
    simp only [map_add, map_sub, map_mul, map_one, map_natCast, map_ofNat, hsum]

private lemma ddchDiffOp_eq_dchDiffOp_add (A₁ A₂ A₃ A₄ A₅ A₆ : R) (φ : R⟦X⟧) :
    ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ φ =
      dchDiffOp (0 : R) 0 0 0 φ + ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆ * φ := by
  rw [ddchDiffOp_apply, dchDiffOp_apply, ← dchPolyP2_def, ← dchPolyP1_def, ← dchPolyP0_def]
  have hp0 : dchPolyP0 (0 : R) 0 0 0 = 0 := by
    rw [dchPolyP0_def]
    simp
  rw [hp0, zero_mul, add_zero]

/-- **Cauchy-product coefficient formula** for `ddchDiffOp`: for every `k : ℕ`, the `k`-th
coefficient decomposes into `-((k + 1)(k + 2)) * coeff (k + 2) φ` plus `ddchLowerCoeff`. -/
theorem coeff_ddchDiffOp_eq (A₁ A₂ A₃ A₄ A₅ A₆ : R) (φ : R⟦X⟧) (k : ℕ) :
    coeff k (ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ φ) =
      -(((k + 1 : ℕ) : R) * ((k + 2 : ℕ) : R)) * coeff (k + 2) φ +
        ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ (fun j ↦ coeff j φ) k := by
  rw [ddchDiffOp_eq_dchDiffOp_add, map_add, coeff_mul]
  match k with
  | 0 => rw [coeff_dchDiffOp_zero, ddchLowerCoeff_zero]; norm_num
  | 1 => rw [coeff_dchDiffOp_one, ddchLowerCoeff_one]; norm_num; ring
  | 2 => rw [coeff_dchDiffOp_two, ddchLowerCoeff_two]; norm_num; ring
  | 3 => rw [coeff_dchDiffOp_three, ddchLowerCoeff_three]; norm_num; ring
  | n + 4 => rw [coeff_dchDiffOp_add_four, ddchLowerCoeff_add_four]; push_cast; ring

/-- Equivalence between `ddchDiffOp ... φ = 0` and the Cauchy-product recurrence in all degrees
`k : ℕ`. -/
theorem ddchDiffOp_eq_zero_iff_recurrence (A₁ A₂ A₃ A₄ A₅ A₆ : R) (φ : R⟦X⟧) :
    ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ φ = 0 ↔
      ∀ k : ℕ,
        (((k + 1 : ℕ) : R) * ((k + 2 : ℕ) : R)) * coeff (k + 2) φ =
          ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ (fun j ↦ coeff j φ) k := by
  rw [PowerSeries.ext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [map_zero, coeff_ddchDiffOp_eq]
  constructor
  · intro hk; linear_combination -hk
  · intro hk; linear_combination -hk

end ArtanhPowersAndOperator

/-! ### 3. Unique Formal Power Series Solution -/

section FormalSeriesSolution

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- Coefficient sequence of the formal power series solution to the DDCH equation with initial
conditions `b₀, b₁ : 𝕜`, defined recursively via `ddchLowerCoeff`. -/
noncomputable def ddchCoeff (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) : ℕ → 𝕜
  | 0 => b₀
  | 1 => b₁
  | k + 2 => (((k + 1 : 𝕜) * (k + 2 : 𝕜))⁻¹) *
      ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆
        (fun j ↦ if _ : j < k + 2 then ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ j else 0) k

/-- Constant term of `ddchCoeff`. -/
@[simp]
theorem ddchCoeff_zero (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) :
    ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ 0 = b₀ := by
  simp [ddchCoeff]

/-- Linear term of `ddchCoeff`. -/
@[simp]
theorem ddchCoeff_one (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) :
    ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ 1 = b₁ := by
  simp [ddchCoeff]

/-- Recursive step for `ddchCoeff ... (k + 2)`. -/
theorem ddchCoeff_add_two (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) (k : ℕ) :
    ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ (k + 2) =
      (((k + 1 : 𝕜) * (k + 2 : 𝕜))⁻¹) *
        ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ (ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁) k := by
  rw [ddchCoeff]
  congr 1
  exact ddchLowerCoeff_congr A₁ A₂ A₃ A₄ A₅ A₆ fun j hj ↦
    dite_eq_left_iff.mpr fun h ↦ absurd (by omega : j < k + 2) h

/-- Formal power series solution `∑ bₙ Xⁿ` to the DDCH equation with initial conditions
`b₀, b₁ : 𝕜`. -/
noncomputable def ddchSeries (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) : 𝕜⟦X⟧ :=
  PowerSeries.mk (ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁)

/-- Definitional unfolding of `ddchSeries`. -/
theorem ddchSeries_def (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) :
    ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ = PowerSeries.mk (ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁) := by
  rfl

/-- Coefficients of `ddchSeries` are given by `ddchCoeff`. -/
@[simp]
theorem coeff_ddchSeries (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) (n : ℕ) :
    coeff n (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁) = ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n := by
  rw [ddchSeries_def, coeff_mk]

/-- `ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁` formally satisfies the cleared DDCH equation. -/
theorem ddchDiffOp_ddchSeries_eq_zero (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) :
    ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁) = 0 := by
  rw [ddchDiffOp_eq_zero_iff_recurrence]
  intro k
  simp only [coeff_ddchSeries, ddchCoeff_add_two]
  have hnz : (((k : 𝕜) + 1) * ((k : 𝕜) + 2)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show k + 1 ≠ 0 by omega))
      (by exact_mod_cast (show k + 2 ≠ 0 by omega))
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ hnz, one_mul]

/-- **Uniqueness of the formal DDCH power series solution**: any formal series `φ : 𝕜⟦X⟧`
annihilated by `ddchDiffOp A₁ ... A₆` with `coeff 0 φ = b₀` and `coeff 1 φ = b₁` equals
`ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁`. -/
theorem eq_ddchSeries_of_ddchDiffOp_eq_zero {A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜} {φ : 𝕜⟦X⟧}
    (hφ : ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ φ = 0) (hb₀ : coeff 0 φ = b₀) (hb₁ : coeff 1 φ = b₁) :
    φ = ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ := by
  have hrec := (ddchDiffOp_eq_zero_iff_recurrence A₁ A₂ A₃ A₄ A₅ A₆ φ).mp hφ
  ext k
  rw [coeff_ddchSeries]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [hb₀]
    | 1 => simp [hb₁]
    | m + 2 =>
      have hm := hrec m
      have hcongr :
          ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ (fun j ↦ coeff j φ) m =
            ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ (ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁) m :=
        ddchLowerCoeff_congr A₁ A₂ A₃ A₄ A₅ A₆ fun j hj ↦ ih j (by omega)
      rw [hcongr] at hm
      have hnz : (((m : 𝕜) + 1) * ((m : 𝕜) + 2)) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (show m + 1 ≠ 0 by omega))
          (by exact_mod_cast (show m + 2 ≠ 0 by omega))
      rw [ddchCoeff_add_two]
      have hinv := congrArg (fun x ↦ (((m + 1 : 𝕜) * (m + 2 : 𝕜))⁻¹) * x) hm
      push_cast at hinv
      rwa [← mul_assoc, inv_mul_cancel₀ hnz, one_mul] at hinv

/-- When `A₄ = A₅ = A₆ = 0`, `ddchSeries` reduces to `dchSeries 0 A₁ A₂ A₃ b₀ b₁`. -/
theorem ddchSeries_of_A4_A5_A6_eq_zero (A₁ A₂ A₃ b₀ b₁ : 𝕜) :
    ddchSeries A₁ A₂ A₃ 0 0 0 b₀ b₁ = dchSeries (0 : 𝕜) A₁ A₂ A₃ b₀ b₁ := by
  symm
  refine eq_ddchSeries_of_ddchDiffOp_eq_zero ?_ (by simp) (by simp)
  rw [ddchDiffOp_of_A4_A5_A6_eq_zero]
  exact dchDiffOp_dchSeries_eq_zero 0 A₁ A₂ A₃ b₀ b₁

/-- When `A₄ = A₅ = A₆ = 0`, `ddchCoeff` agrees with `dchCoeff 0 A₁ A₂ A₃ b₀ b₁`. -/
theorem ddchCoeff_of_A4_A5_A6_eq_zero (A₁ A₂ A₃ b₀ b₁ : 𝕜) (n : ℕ) :
    ddchCoeff A₁ A₂ A₃ 0 0 0 b₀ b₁ n = dchCoeff (0 : 𝕜) A₁ A₂ A₃ b₀ b₁ n := by
  rw [← coeff_ddchSeries, ddchSeries_of_A4_A5_A6_eq_zero, coeff_dchSeries]

/-- Mapping coefficients along a field homomorphism `φ : 𝕜 →+* 𝕃` commutes with `ddchCoeff`. -/
theorem ddchCoeff_map {𝕃 : Type*} [Field 𝕃] [CharZero 𝕃] (φ : 𝕜 →+* 𝕃)
    (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) (n : ℕ) :
    φ (ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n) =
      ddchCoeff (φ A₁) (φ A₂) (φ A₃) (φ A₄) (φ A₅) (φ A₆) (φ b₀) (φ b₁) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [ddchCoeff_add_two, ddchCoeff_add_two, map_mul, map_inv₀, map_mul, map_add, map_add,
        map_natCast, map_one, map_ofNat, ddchLowerCoeff_map]
      congr 1
      exact ddchLowerCoeff_congr (φ A₁) (φ A₂) (φ A₃) (φ A₄) (φ A₅) (φ A₆) fun j hj ↦
        ih j (by omega)

/-- Mapping `ddchSeries` along a field homomorphism `φ : 𝕜 →+* 𝕃` transforms parameters
componentwise. -/
theorem ddchSeries_map {𝕃 : Type*} [Field 𝕃] [CharZero 𝕃] (φ : 𝕜 →+* 𝕃)
    (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) :
    (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).map φ =
      ddchSeries (φ A₁) (φ A₂) (φ A₃) (φ A₄) (φ A₅) (φ A₆) (φ b₀) (φ b₁) := by
  ext n
  simp [ddchCoeff_map]

end FormalSeriesSolution

/-! ### 4. Analytic Convergence on `|u| < 1` and Classical ODE Solutions -/

section AnalyticConvergence

private lemma mem_ball_zero_one_ne_pm_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ≠ 1 ∧ z ≠ -1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  refine ⟨fun h ↦ by subst h; norm_num at hz, fun h ↦ by subst h; norm_num at hz⟩

private lemma onOpenDisc_dchPolyP2 (K : Type*) [NormedCommRing K] (R₀ : ℝ) :
    (dchPolyP2 K).OnOpenDisc R₀ := by
  rw [dchPolyP2_def]
  exact ((onOpenDisc_X.sub (onOpenDisc_C 1)).pow 3).mul ((onOpenDisc_X.add (onOpenDisc_C 1)).pow 3)

private lemma onOpenDisc_dchPolyP1_zero (K : Type*) [NormedCommRing K] (R₀ : ℝ) :
    (dchPolyP1 (0 : K)).OnOpenDisc R₀ := by
  rw [dchPolyP1_def]
  exact ((((onOpenDisc_C 2).mul (onOpenDisc_X.pow 5)).sub
    ((onOpenDisc_C 0).mul (onOpenDisc_X.pow 4))).sub
    ((onOpenDisc_C 4).mul (onOpenDisc_X.pow 3))).add
    ((onOpenDisc_C 2).mul onOpenDisc_X) |>.add (onOpenDisc_C 0)

private lemma onOpenDisc_ddchSeriesP0 {K : Type*} [RCLike K] [Algebra ℚ K]
    (A₁ A₂ A₃ A₄ A₅ A₆ : K) : (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆).OnOpenDisc 1 := by
  rw [ddchSeriesP0_def]
  have hart := PowerSeries.onOpenDisc_one_artanh K
  have hpoly : (C A₁ * X ^ 2 + C A₂ * X + C A₃ : K⟦X⟧).OnOpenDisc 1 :=
    (((onOpenDisc_C A₁).mul (onOpenDisc_X.pow 2)).add
      ((onOpenDisc_C A₂).mul onOpenDisc_X)).add (onOpenDisc_C A₃)
  have hdef : ((C A₄ * (PowerSeries.artanh K) ^ 3 + C A₅ * (PowerSeries.artanh K) ^ 2 +
      C A₆ * PowerSeries.artanh K) * X).OnOpenDisc 1 :=
    ((((onOpenDisc_C A₄).mul (hart.pow 3)).add ((onOpenDisc_C A₅).mul (hart.pow 2))).add
      ((onOpenDisc_C A₆).mul hart)).mul onOpenDisc_X
  exact hpoly.add hdef

private lemma evalAt_dchPolyP2 {K : Type*} [NormedField K] [CompleteSpace K] (x : K) :
    (dchPolyP2 K).evalAt x = (x - 1) ^ 3 * (x + 1) ^ 3 := by
  rw [dchPolyP2_def]
  have hx : ‖x‖ < ‖x‖ + 1 := lt_add_one _
  have h1 : ((X - C 1 : K⟦X⟧) ^ 3).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_X.sub (onOpenDisc_C 1)).pow 3
  have h2 : ((X + C 1 : K⟦X⟧) ^ 3).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_X.add (onOpenDisc_C 1)).pow 3
  rw [h1.evalAt_mul h2 hx, (onOpenDisc_X.sub (onOpenDisc_C 1)).evalAt_pow 3 hx,
    (onOpenDisc_X.add (onOpenDisc_C 1)).evalAt_pow 3 hx,
    onOpenDisc_X.evalAt_sub (onOpenDisc_C 1) hx,
    onOpenDisc_X.evalAt_add (onOpenDisc_C 1) hx]
  simp only [evalAt_X, evalAt_C, Algebra.algebraMap_self, RingHom.id_apply]

private lemma evalAt_dchPolyP1_zero {K : Type*} [NormedField K] [CompleteSpace K] (x : K) :
    (dchPolyP1 (0 : K)).evalAt x = 2 * x ^ 5 - 4 * x ^ 3 + 2 * x := by
  rw [dchPolyP1_def]
  have hx : ‖x‖ < ‖x‖ + 1 := lt_add_one _
  have h5 : (C 2 * X ^ 5 : K⟦X⟧).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_C 2).mul (onOpenDisc_X.pow 5)
  have h4 : (C (0 : K) * X ^ 4 : K⟦X⟧).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_C 0).mul (onOpenDisc_X.pow 4)
  have h3 : (C 4 * X ^ 3 : K⟦X⟧).OnOpenDisc (‖x‖ + 1) :=
    (onOpenDisc_C 4).mul (onOpenDisc_X.pow 3)
  have h1 : (C 2 * X : K⟦X⟧).OnOpenDisc (‖x‖ + 1) := (onOpenDisc_C 2).mul onOpenDisc_X
  have h0 : (C (0 : K) : K⟦X⟧).OnOpenDisc (‖x‖ + 1) := onOpenDisc_C 0
  rw [(((h5.sub h4).sub h3).add h1).evalAt_add h0 hx,
    ((h5.sub h4).sub h3).evalAt_add h1 hx, (h5.sub h4).evalAt_sub h3 hx,
    h5.evalAt_sub h4 hx, (onOpenDisc_C 2).evalAt_mul (onOpenDisc_X.pow 5) hx,
    (onOpenDisc_C 0).evalAt_mul (onOpenDisc_X.pow 4) hx,
    (onOpenDisc_C 4).evalAt_mul (onOpenDisc_X.pow 3) hx,
    (onOpenDisc_C 2).evalAt_mul onOpenDisc_X hx,
    onOpenDisc_X.evalAt_pow 5 hx, onOpenDisc_X.evalAt_pow 4 hx,
    onOpenDisc_X.evalAt_pow 3 hx]
  simp only [evalAt_X, evalAt_C, Algebra.algebraMap_self, RingHom.id_apply, zero_mul, sub_zero,
    add_zero]

private lemma evalAt_ddchSeriesP0 {K : Type*} [RCLike K] [Algebra ℚ K]
    (A₁ A₂ A₃ A₄ A₅ A₆ : K) {x : K} (hx : ‖x‖ < 1) :
    (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆).evalAt x =
      (A₁ * x ^ 2 + A₂ * x + A₃) +
        (A₄ * ((PowerSeries.artanh K).evalAt x) ^ 3 +
          A₅ * ((PowerSeries.artanh K).evalAt x) ^ 2 +
          A₆ * (PowerSeries.artanh K).evalAt x) * x := by
  rw [ddchSeriesP0_def]
  have hart := PowerSeries.onOpenDisc_one_artanh K
  have h2 : (C A₁ * X ^ 2 : K⟦X⟧).OnOpenDisc 1 := (onOpenDisc_C A₁).mul (onOpenDisc_X.pow 2)
  have h1 : (C A₂ * X : K⟦X⟧).OnOpenDisc 1 := (onOpenDisc_C A₂).mul onOpenDisc_X
  have h0 : (C A₃ : K⟦X⟧).OnOpenDisc 1 := onOpenDisc_C A₃
  have hpoly : (C A₁ * X ^ 2 + C A₂ * X + C A₃ : K⟦X⟧).OnOpenDisc 1 := (h2.add h1).add h0
  have ha3 : (C A₄ * (PowerSeries.artanh K) ^ 3 : K⟦X⟧).OnOpenDisc 1 :=
    (onOpenDisc_C A₄).mul (hart.pow 3)
  have ha2 : (C A₅ * (PowerSeries.artanh K) ^ 2 : K⟦X⟧).OnOpenDisc 1 :=
    (onOpenDisc_C A₅).mul (hart.pow 2)
  have ha1 : (C A₆ * PowerSeries.artanh K : K⟦X⟧).OnOpenDisc 1 := (onOpenDisc_C A₆).mul hart
  have hdef : ((C A₄ * (PowerSeries.artanh K) ^ 3 + C A₅ * (PowerSeries.artanh K) ^ 2 +
      C A₆ * PowerSeries.artanh K) * X).OnOpenDisc 1 := ((ha3.add ha2).add ha1).mul onOpenDisc_X
  rw [hpoly.evalAt_add hdef hx, (h2.add h1).evalAt_add h0 hx, h2.evalAt_add h1 hx,
    (onOpenDisc_C A₁).evalAt_mul (onOpenDisc_X.pow 2) hx,
    (onOpenDisc_C A₂).evalAt_mul onOpenDisc_X hx, onOpenDisc_X.evalAt_pow 2 hx,
    ((ha3.add ha2).add ha1).evalAt_mul onOpenDisc_X hx,
    (ha3.add ha2).evalAt_add ha1 hx, ha3.evalAt_add ha2 hx,
    (onOpenDisc_C A₄).evalAt_mul (hart.pow 3) hx,
    (onOpenDisc_C A₅).evalAt_mul (hart.pow 2) hx,
    (onOpenDisc_C A₆).evalAt_mul hart hx,
    hart.evalAt_pow 3 hx, hart.evalAt_pow 2 hx]
  simp only [evalAt_C, evalAt_X, Algebra.algebraMap_self, RingHom.id_apply]

/-- **Analytic convergence on the open unit disc**: for all complex parameters `A₁, ..., A₆` and
initial coefficients `b₀, b₁`, the formal DDCH power series `ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁`
converges on the open unit disc `|u| < 1`. -/
theorem ddchSeries_onOpenDisc_one (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℂ) :
    (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).OnOpenDisc 1 := by
  let a : Fin 2 → ℂ → ℂ := ![
    fun u ↦ (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆).evalSeries u / ((u - 1) ^ 3 * (u + 1) ^ 3),
    fun u ↦ (2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3)]
  have hp0_ana : AnalyticOnNhd ℂ (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆).evalSeries (Metric.ball 0 1) :=
    (onOpenDisc_ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆).analyticOnNhd_evalSeries
  have ha : ∀ j : Fin 2, AnalyticOnNhd ℂ (a j) (Metric.ball 0 1) := by
    intro j z hz
    have hne := mem_ball_zero_one_ne_pm_one hz
    have hden_nz : (z - 1) ^ 3 * (z + 1) ^ 3 ≠ 0 := ddch_denom_ne_zero hne.1 hne.2
    have hden_ana : AnalyticAt ℂ (fun u : ℂ ↦ (u - 1) ^ 3 * (u + 1) ^ 3) z :=
      ((analyticAt_id.sub analyticAt_const).pow 3).mul
        ((analyticAt_id.add analyticAt_const).pow 3)
    fin_cases j
    · exact (hp0_ana z hz).div hden_ana hden_nz
    · refine AnalyticAt.div ?_ hden_ana hden_nz
      exact (((analyticAt_const.mul (analyticAt_id.pow 5)).sub
        (analyticAt_const.mul (analyticAt_id.pow 3))).add
        (analyticAt_const.mul analyticAt_id))
  obtain ⟨ψ, hψ_ana, hψ_init, hψ_ode⟩ :=
    PaperLib.ODE.exists_analyticOnNhd_ball_scalar_linear_ode_of_ball (by decide : 1 ≤ 2)
      zero_lt_one ha ![b₀, b₁]
  have hψ_ode_eval :
      ODE.IsSecondOrderLinearODESolOn (dchPolyP2 ℂ).evalSeries (dchPolyP1 (0 : ℂ)).evalSeries
        (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆).evalSeries ψ (Metric.ball 0 1) := by
    rw [ODE.isSecondOrderLinearODESolOn_iff]
    intro z hz
    have hana_z := hψ_ana z hz
    refine ⟨hana_z.differentiableAt, hana_z.deriv.differentiableAt, ?_⟩
    have hne := mem_ball_zero_one_ne_pm_one hz
    have hden_nz : (z - 1) ^ 3 * (z + 1) ^ 3 ≠ 0 := ddch_denom_ne_zero hne.1 hne.2
    have hode := hψ_ode z hz
    rw [Fin.sum_univ_two, iteratedDeriv_succ, iteratedDeriv_one] at hode
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      iteratedDeriv_zero, iteratedDeriv_one] at hode
    rw [evalSeries_eq_evalAt, evalAt_dchPolyP2, evalSeries_eq_evalAt, evalAt_dchPolyP1_zero]
    have hmul := congrArg (fun x ↦ ((z - 1) ^ 3 * (z + 1) ^ 3) * x) hode
    rw [mul_zero, mul_add, mul_add, ← mul_assoc, mul_div_cancel₀ _ hden_nz,
      ← mul_assoc, mul_div_cancel₀ _ hden_nz] at hmul
    simpa only [add_assoc, add_comm ((ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆).evalSeries z * ψ z)]
      using hmul
  have hode_tay := (PowerSeries.isSecondOrderLinearODESolOn_taylorAtZero_iff zero_lt_one
    (onOpenDisc_dchPolyP2 ℂ 1) (onOpenDisc_dchPolyP1_zero ℂ 1)
    (onOpenDisc_ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) hψ_ana).mp hψ_ode_eval
  have hddch_tay : ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (PowerSeries.taylorAtZero ψ) = 0 := by
    rw [ddchDiffOp_apply]
    exact hode_tay
  have hb0 : coeff 0 (PowerSeries.taylorAtZero ψ) = b₀ := by
    simpa [coeff_taylorAtZero] using hψ_init 0
  have hb1 : coeff 1 (PowerSeries.taylorAtZero ψ) = b₁ := by
    simpa [coeff_taylorAtZero, iteratedDeriv_one] using hψ_init 1
  have htay_eq : PowerSeries.taylorAtZero ψ = ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ :=
    eq_ddchSeries_of_ddchDiffOp_eq_zero hddch_tay hb0 hb1
  rw [← htay_eq]
  exact PowerSeries.onOpenDisc_taylorAtZero_of_analyticOnNhd zero_lt_one hψ_ana

/-- Lower bound on the convergence radius of `ddchSeries` over `ℂ`: `1 ≤ radius`. -/
theorem ddchSeries_one_le_radius (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℂ) :
    (1 : ℝ≥0∞) ≤ (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).radius := by
  simpa using PaperLib.PowerSeries.ofReal_le_radius_iff_onOpenDisc.mpr
    (ddchSeries_onOpenDisc_one A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁)

/-- Over `ℝ`, `ddchSeries` has convergence radius at least `1`. -/
theorem ddchSeries_one_le_radius_real (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℝ) :
    (1 : ℝ≥0∞) ≤ (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).radius := by
  have hmap : ((ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).map Complex.ofRealHom).radius =
      (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).radius :=
    PowerSeries.radius_map Complex.ofRealHom fun x ↦ Complex.norm_real x
  rw [← hmap, ddchSeries_map]
  exact ddchSeries_one_le_radius _ _ _ _ _ _ _ _

/-- Over `ℝ`, `ddchSeries` lies on the open unit disc `1`. -/
theorem ddchSeries_onOpenDisc_one_real (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℝ) :
    (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).OnOpenDisc 1 :=
  PaperLib.PowerSeries.ofReal_le_radius_iff_onOpenDisc.mp
    (by simpa using ddchSeries_one_le_radius_real A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁)

/-- Complex power series evaluation `(ddchSeries A₁ ... A₆ b₀ b₁).evalSeries` solves the complex
DDCH ODE on `Metric.ball (0 : ℂ) 1`. -/
theorem ddchSeries_evalSeries_isDDCHComplexODESolOn (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℂ) :
    IsDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalSeries
      (Metric.ball 0 1) := by
  have hclr_eval := (onOpenDisc_dchPolyP2 ℂ 1).isSecondOrderLinearODESolOn_evalSeries
    (onOpenDisc_dchPolyP1_zero ℂ 1) (onOpenDisc_ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆)
    (ddchSeries_onOpenDisc_one A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁) (by
      have hode := ddchDiffOp_ddchSeries_eq_zero A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁
      rw [ddchDiffOp_apply] at hode
      exact hode)
  have hclr : IsClearedDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆
      (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalSeries (Metric.ball 0 1) := by
    rw [isClearedDDCHComplexODESolOn_iff]
    intro z hz
    have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    obtain ⟨hd1, hd2, heq⟩ := (ODE.isSecondOrderLinearODESolOn_iff _ _ _ _ _).mp hclr_eval z hz
    rw [evalSeries_eq_evalAt, evalAt_dchPolyP2, evalSeries_eq_evalAt, evalAt_dchPolyP1_zero,
      evalSeries_eq_evalAt, evalAt_ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆ hz_norm,
      ← evalSeries_eq_evalAt] at heq
    exact ⟨hd1, hd2, heq⟩
  exact (isDDCHComplexODESolOn_iff_isClearedDDCHComplexODESolOn
    fun _ hz ↦ mem_ball_zero_one_ne_pm_one hz).mpr hclr

/-- Real power series evaluation `(ddchSeries A₁ ... A₆ b₀ b₁).evalAt` solves the real DDCH ODE
on `Set.Ioo (-1 : ℝ) 1`, and agrees with the complexification via `Complex.ofRealHom`. -/
theorem ddchSeries_evalAt_isDDCHODESolOn (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℝ) :
    IsDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆ (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalAt
        (Set.Ioo (-1 : ℝ) 1) ∧
      ∀ x : ℝ, (ddchSeries (A₁ : ℂ) A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalSeries (x : ℂ) =
        (((ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalAt x : ℝ) : ℂ) := by
  have hreal_disc := ddchSeries_onOpenDisc_one_real A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁
  have hclr_eval := (onOpenDisc_dchPolyP2 ℝ 1).isSecondOrderLinearODESolOn_evalAt
    (onOpenDisc_dchPolyP1_zero ℝ 1) (onOpenDisc_ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) hreal_disc
    (by
      have hode := ddchDiffOp_ddchSeries_eq_zero A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁
      rw [ddchDiffOp_apply] at hode
      exact hode)
  have hclr : IsClearedDDCHODESolOn A₁ A₂ A₃ A₄ A₅ A₆
      (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalAt (Set.Ioo (-1 : ℝ) 1) := by
    rw [isClearedDDCHODESolOn_iff]
    intro x hx
    have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; exact hx
    obtain ⟨hd1, hd2, heq⟩ := (ODE.isSecondOrderLinearODESolOn_iff _ _ _ _ _).mp hclr_eval x hx
    rw [evalAt_dchPolyP2, evalAt_dchPolyP1_zero, evalAt_ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆ hx_norm,
      PowerSeries.evalAt_artanh_eq_real_artanh hx] at heq
    exact ⟨hd1, hd2, heq⟩
  have hIoo : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, x ≠ 1 ∧ x ≠ -1 := fun x hx ↦ ⟨hx.2.ne, hx.1.ne'⟩
  refine ⟨(isDDCHODESolOn_iff_isClearedDDCHODESolOn hIoo).mpr hclr, fun x ↦ ?_⟩
  rw [show ddchSeries (A₁ : ℂ) A₂ A₃ A₄ A₅ A₆ b₀ b₁ =
      (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).map Complex.ofRealHom by
      simp [ddchSeries_map, Complex.ofRealHom_eq_coe],
    PowerSeries.evalSeries_map_ofReal]

/-- **Partial sums, absolute convergence, and Cauchy criterion** for `ddchSeries`: for `‖z‖ < 1`,
the terms `ddchCoeff ... n * z ^ n` are absolutely summable and their partial sums form a
`CauchySeq` converging to `(ddchSeries ...).evalSeries z`. -/
theorem ddchSeries_partialSum_tendsto_and_cauchySeq (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (Summable fun n ↦ ‖ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n * z ^ n‖) ∧
      (Summable fun n ↦ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n * z ^ n) ∧
      Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n * z ^ n)
        atTop (𝓝 ((ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalSeries z)) ∧
      CauchySeq
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n * z ^ n) ∧
      (∀ a : ℕ → ℂ,
        (∃ S : ℂ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) atTop (𝓝 S)) ↔
          CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n)) := by
  have hdisc := ddchSeries_onOpenDisc_one A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁
  have hnorm : Summable fun n ↦ ‖ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n * z ^ n‖ := by
    simpa only [coeff_ddchSeries] using hdisc.summable_norm_coeff_mul_pow' hz
  have hsum : HasSum (fun n ↦ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n * z ^ n)
      ((ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalSeries z) := by
    simpa only [coeff_ddchSeries, evalSeries_eq_evalAt, smul_eq_mul] using hdisc.hasSum_evalAt hz
  have htend :
      Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n * z ^ n)
        atTop (𝓝 ((ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalSeries z)) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mp hsum
  refine ⟨hnorm, hsum.summable, htend, htend.cauchySeq, fun a ↦ ?_⟩
  exact ⟨fun ⟨S, hS⟩ ↦ hS.cauchySeq, fun hc ↦ cauchySeq_tendsto_of_complete hc⟩

/-- **Root-test formula** for `ddchSeries`: if `‖bₙ‖₊ ^ (1 / n)` converges in `ℝ≥0∞` to `L`,
then `(ddchSeries ...).radius = L⁻¹` and `L ≤ 1`. -/
theorem ddchSeries_radius_eq_of_tendsto_root (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℂ) {L : ℝ≥0∞}
    (hL : Tendsto
      (fun n : ℕ ↦ ((‖ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
      atTop (𝓝 L)) :
    (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).radius = L⁻¹ ∧ L ≤ 1 := by
  have hinv := PowerSeries.radius_inv_eq_limsup (f := ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁)
  simp only [coeff_ddchSeries] at hinv
  rw [hL.limsup_eq] at hinv
  have hrad : (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).radius = L⁻¹ := by
    simpa only [inv_inv] using congrArg Inv.inv hinv
  refine ⟨hrad, ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ L⁻¹ := by
    rw [← hrad]
    exact ddchSeries_one_le_radius A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁
  simpa only [inv_inv, inv_one] using ENNReal.inv_le_inv.mpr h1

/-- Cauchy–Hadamard `liminf` formula specialized to `ddchSeries`. -/
theorem ddchSeries_radius_eq_liminf (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℂ) :
    (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).radius =
      liminf
        (fun n : ℕ ↦ (1 / (‖ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) :
          ℝ≥0∞))
        atTop := by
  simpa only [coeff_ddchSeries] using
    PowerSeries.radius_eq_liminf (f := ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁)

end AnalyticConvergence

end Papers.arxiv_2405_16986
