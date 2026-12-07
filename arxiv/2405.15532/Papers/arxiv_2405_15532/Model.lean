module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Four-Compartment Cocaine-Heroin SCHR Model, Next-Generation Matrix, and Equilibria

This module formalizes the algebraic structures of Sections 2, 4, and 8 (Table 3) of
`arXiv:2405.15532v1`: the 4-compartment (`S, C, H, R`) reaction vector field, next-generation
decomposition `J = T + K`, basic reproduction number `R₀ = tr(-T(E_f) K⁻¹)`, drug-free and
drug-addiction equilibria `E_f` and `E*`, complete equilibrium classification on `ℝ≥0⁴`, and
Table 3 numerical parameter sets.

## Main declarations

- `Papers.«arxiv-2405.15532».EpidemicRates`: positive rate constants of the 4-compartment SCHR
  model (Table 1).
- `Papers.«arxiv-2405.15532».schrReaction`, `schrReducedReaction`: 4-compartment and reduced
  3-compartment reaction vector fields.
- `Papers.«arxiv-2405.15532».schrJacobian`, `schrTransmission`, `schrTransition`,
  `basicReproductionNumber`, `trace_neg_schrTransmission_mul_inv`: Jacobian decomposition
  `J = T + K` and next-generation trace identity `tr(-T(E_f) K⁻¹) = R₀`.
- `Papers.«arxiv-2405.15532».drugFreeEquilibrium`, `endemicEquilibrium`,
  `eq_drugFree_or_endemic_of_schrReaction_eq_zero`: equilibrium formulas and classification.
- `Papers.«arxiv-2405.15532».table3SubcriticalRates`, `table3EndemicRates`: concrete numerical
  parameter sets from Table 3.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 2 (Eq. (1), Table 1),
  Section 4 (Eq. (8)),
  Section 8 (Table 3).

## Formalization notes

None in Sections 2 and 4.
-/

public section

namespace Papers.arxiv_2405_15532

open Matrix

/-- Positive epidemiological rate constants for the 4-compartment `(S, C, H, R)` model. -/
@[ext]
structure EpidemicRates where
  /-- Constant recruitment rate `Λ > 0` into the susceptible population `S`. -/
  Λ : ℝ
  /-- Bilinear cocaine transmission rate `β > 0`. -/
  β : ℝ
  /-- Spatial diffusion coefficient `d > 0` shared across compartments. -/
  d : ℝ
  /-- Progression rate `σ > 0` from cocaine use `C` to heroin use `H`. -/
  σ : ℝ
  /-- Natural recovery rate `γ₁ > 0` from cocaine use `C` to `R`. -/
  γ₁ : ℝ
  /-- Natural recovery rate `γ₂ > 0` from heroin use `H` to `R`. -/
  γ₂ : ℝ
  /-- Natural death rate `η₁ > 0` of `S`. -/
  η₁ : ℝ
  /-- Death rate `η₂ > 0` of `C`. -/
  η₂ : ℝ
  /-- Death rate `η₃ > 0` of `H`. -/
  η₃ : ℝ
  /-- Natural death rate `η₄ > 0` of `R`. -/
  η₄ : ℝ
  /-- Positivity of recruitment rate `Λ`. -/
  Λ_pos : 0 < Λ
  /-- Positivity of transmission rate `β`. -/
  β_pos : 0 < β
  /-- Positivity of spatial diffusivity `d`. -/
  d_pos : 0 < d
  /-- Positivity of progression rate `σ`. -/
  σ_pos : 0 < σ
  /-- Positivity of cocaine recovery rate `γ₁`. -/
  γ₁_pos : 0 < γ₁
  /-- Positivity of heroin recovery rate `γ₂`. -/
  γ₂_pos : 0 < γ₂
  /-- Positivity of susceptible death rate `η₁`. -/
  η₁_pos : 0 < η₁
  /-- Positivity of cocaine death rate `η₂`. -/
  η₂_pos : 0 < η₂
  /-- Positivity of heroin death rate `η₃`. -/
  η₃_pos : 0 < η₃
  /-- Positivity of recovered death rate `η₄`. -/
  η₄_pos : 0 < η₄

/-- Death rate vector `(η₁, η₂, η₃, η₄)` of the 4-compartment SCHR model. -/
def schrDeathRate (r : EpidemicRates) : Fin 4 → ℝ :=
  ![r.η₁, r.η₂, r.η₃, r.η₄]

theorem schrDeathRate_def (r : EpidemicRates) :
    schrDeathRate r = ![r.η₁, r.η₂, r.η₃, r.η₄] := by rfl

@[simp] theorem schrDeathRate_zero (r : EpidemicRates) : schrDeathRate r 0 = r.η₁ := by rfl
@[simp] theorem schrDeathRate_one (r : EpidemicRates) : schrDeathRate r 1 = r.η₂ := by rfl
@[simp] theorem schrDeathRate_two (r : EpidemicRates) : schrDeathRate r 2 = r.η₃ := by rfl
@[simp] theorem schrDeathRate_three (r : EpidemicRates) : schrDeathRate r 3 = r.η₄ := by rfl

/-- All 4 compartment death rates are strictly positive. -/
theorem schrDeathRate_pos (r : EpidemicRates) (i : Fin 4) : 0 < schrDeathRate r i := by
  fin_cases i
  · exact r.η₁_pos
  · exact r.η₂_pos
  · exact r.η₃_pos
  · exact r.η₄_pos

/-- Reaction vector field `ξ(S, C, H, R)` of the 4-compartment SCHR PDE system. -/
def schrReaction (r : EpidemicRates) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0,
    r.β * y 0 * y 1 - (r.η₂ + r.σ + r.γ₁) * y 1,
    -(r.η₃ + r.γ₂) * y 2 + r.σ * y 1,
    r.γ₁ * y 1 + r.γ₂ * y 2 - r.η₄ * y 3]

theorem schrReaction_def (r : EpidemicRates) (y : Fin 4 → ℝ) :
    schrReaction r y =
      ![r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0,
        r.β * y 0 * y 1 - (r.η₂ + r.σ + r.γ₁) * y 1,
        -(r.η₃ + r.γ₂) * y 2 + r.σ * y 1,
        r.γ₁ * y 1 + r.γ₂ * y 2 - r.η₄ * y 3] := by rfl

@[simp]
theorem schrReaction_zero (r : EpidemicRates) (y : Fin 4 → ℝ) :
    schrReaction r y 0 = r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0 := by rfl
@[simp]
theorem schrReaction_one (r : EpidemicRates) (y : Fin 4 → ℝ) :
    schrReaction r y 1 = r.β * y 0 * y 1 - (r.η₂ + r.σ + r.γ₁) * y 1 := by rfl
@[simp]
theorem schrReaction_two (r : EpidemicRates) (y : Fin 4 → ℝ) :
    schrReaction r y 2 = -(r.η₃ + r.γ₂) * y 2 + r.σ * y 1 := by rfl
@[simp]
theorem schrReaction_three (r : EpidemicRates) (y : Fin 4 → ℝ) :
    schrReaction r y 3 = r.γ₁ * y 1 + r.γ₂ * y 2 - r.η₄ * y 3 := by rfl

/-- Reduced 3-compartment `(S, C, H)` reaction vector field decoupling `R`. -/
def schrReducedReaction (r : EpidemicRates) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0,
    r.β * y 0 * y 1 - (r.η₂ + r.σ + r.γ₁) * y 1,
    -(r.η₃ + r.γ₂) * y 2 + r.σ * y 1]

theorem schrReducedReaction_def (r : EpidemicRates) (y : Fin 3 → ℝ) :
    schrReducedReaction r y =
      ![r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0,
        r.β * y 0 * y 1 - (r.η₂ + r.σ + r.γ₁) * y 1,
        -(r.η₃ + r.γ₂) * y 2 + r.σ * y 1] := by rfl

@[simp]
theorem schrReducedReaction_zero (r : EpidemicRates) (y : Fin 3 → ℝ) :
    schrReducedReaction r y 0 = r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0 := by rfl
@[simp]
theorem schrReducedReaction_one (r : EpidemicRates) (y : Fin 3 → ℝ) :
    schrReducedReaction r y 1 = r.β * y 0 * y 1 - (r.η₂ + r.σ + r.γ₁) * y 1 := by rfl
@[simp]
theorem schrReducedReaction_two (r : EpidemicRates) (y : Fin 3 → ℝ) :
    schrReducedReaction r y 2 = -(r.η₃ + r.γ₂) * y 2 + r.σ * y 1 := by rfl

/-- Total-population balance for `schrReaction`: internal infection and progression transfers
cancel identically, leaving `Λ - ∑ i, η_i y_i`. -/
theorem sum_schrReaction (r : EpidemicRates) (y : Fin 4 → ℝ) :
    ∑ i : Fin 4, schrReaction r y i = r.Λ - ∑ i : Fin 4, schrDeathRate r i * y i := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, schrReaction_zero r, schrReaction_one r,
    schrReaction_two r, schrReaction_three r, schrDeathRate_zero r, schrDeathRate_one r,
    schrDeathRate_two r, schrDeathRate_three r]
  ring

/-- Reaction Jacobian matrix `J` of the 4-compartment SCHR model at `y = (S, C, H, R)`. -/
def schrJacobian (r : EpidemicRates) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![-r.η₁ - r.β * y 1, -r.β * y 0, 0, 0],
    ![r.β * y 1, r.β * y 0 - (r.η₂ + r.σ + r.γ₁), 0, 0],
    ![0, r.σ, -(r.η₃ + r.γ₂), 0],
    ![0, r.γ₁, r.γ₂, -r.η₄]]

theorem schrJacobian_def (r : EpidemicRates) (y : Fin 4 → ℝ) :
    schrJacobian r y = Matrix.of ![
      ![-r.η₁ - r.β * y 1, -r.β * y 0, 0, 0],
      ![r.β * y 1, r.β * y 0 - (r.η₂ + r.σ + r.γ₁), 0, 0],
      ![0, r.σ, -(r.η₃ + r.γ₂), 0],
      ![0, r.γ₁, r.γ₂, -r.η₄]] := by rfl

/-- Transmission matrix `T` of the 4-compartment SCHR model at `y = (S, C, H, R)`. -/
def schrTransmission (r : EpidemicRates) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![-r.β * y 1, -r.β * y 0, 0, 0],
    ![r.β * y 1, r.β * y 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0]]

theorem schrTransmission_def (r : EpidemicRates) (y : Fin 4 → ℝ) :
    schrTransmission r y = Matrix.of ![
      ![-r.β * y 1, -r.β * y 0, 0, 0],
      ![r.β * y 1, r.β * y 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]] := by rfl

/-- Transition matrix `K` of the 4-compartment SCHR model. -/
def schrTransition (r : EpidemicRates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![-r.η₁, 0, 0, 0],
    ![0, -(r.η₂ + r.σ + r.γ₁), 0, 0],
    ![0, r.σ, -(r.η₃ + r.γ₂), 0],
    ![0, r.γ₁, r.γ₂, -r.η₄]]

theorem schrTransition_def (r : EpidemicRates) :
    schrTransition r = Matrix.of ![
      ![-r.η₁, 0, 0, 0],
      ![0, -(r.η₂ + r.σ + r.γ₁), 0, 0],
      ![0, r.σ, -(r.η₃ + r.γ₂), 0],
      ![0, r.γ₁, r.γ₂, -r.η₄]] := by rfl

/-- Reduced `3 × 3` reaction Jacobian matrix of the `(S, C, H)` subsystem. -/
def schrReducedJacobian (r : EpidemicRates) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![-r.η₁ - r.β * y 1, -r.β * y 0, 0],
    ![r.β * y 1, r.β * y 0 - (r.η₂ + r.σ + r.γ₁), 0],
    ![0, r.σ, -(r.η₃ + r.γ₂)]]

theorem schrReducedJacobian_def (r : EpidemicRates) (y : Fin 3 → ℝ) :
    schrReducedJacobian r y = Matrix.of ![
      ![-r.η₁ - r.β * y 1, -r.β * y 0, 0],
      ![r.β * y 1, r.β * y 0 - (r.η₂ + r.σ + r.γ₁), 0],
      ![0, r.σ, -(r.η₃ + r.γ₂)]] := by rfl

/-- Exact additive decomposition `J = T + K` of the 4-compartment Jacobian. -/
theorem schrTransmission_add_schrTransition (r : EpidemicRates) (y : Fin 4 → ℝ) :
    schrTransmission r y + schrTransition r = schrJacobian r y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schrTransmission_def r, schrTransition_def r, schrJacobian_def r] <;> ring

/-- Basic reproduction number `R₀ = β Λ / (η₁ (η₂ + σ + γ₁))` of the 4-compartment SCHR model. -/
noncomputable def basicReproductionNumber (r : EpidemicRates) : ℝ :=
  r.β * r.Λ / (r.η₁ * (r.η₂ + r.σ + r.γ₁))

theorem basicReproductionNumber_def (r : EpidemicRates) :
    basicReproductionNumber r = r.β * r.Λ / (r.η₁ * (r.η₂ + r.σ + r.γ₁)) := by rfl

/-- Positivity of the basic reproduction number `R₀`. -/
theorem basicReproductionNumber_pos (r : EpidemicRates) : 0 < basicReproductionNumber r := by
  rw [basicReproductionNumber_def]
  have h1 := r.Λ_pos; have h2 := r.β_pos; have h3 := r.η₁_pos
  have h4 := r.η₂_pos; have h5 := r.σ_pos; have h6 := r.γ₁_pos
  positivity

/-- Drug-free equilibrium `E_f = (Λ / η₁, 0, 0, 0)` of the 4-compartment SCHR model. -/
noncomputable def drugFreeEquilibrium (r : EpidemicRates) : Fin 4 → ℝ :=
  ![r.Λ / r.η₁, 0, 0, 0]

theorem drugFreeEquilibrium_def (r : EpidemicRates) :
    drugFreeEquilibrium r = ![r.Λ / r.η₁, 0, 0, 0] := by rfl

@[simp]
theorem drugFreeEquilibrium_zero (r : EpidemicRates) :
    drugFreeEquilibrium r 0 = r.Λ / r.η₁ := by rfl
@[simp]
theorem drugFreeEquilibrium_one (r : EpidemicRates) : drugFreeEquilibrium r 1 = 0 := by rfl
@[simp]
theorem drugFreeEquilibrium_two (r : EpidemicRates) : drugFreeEquilibrium r 2 = 0 := by rfl
@[simp]
theorem drugFreeEquilibrium_three (r : EpidemicRates) : drugFreeEquilibrium r 3 = 0 := by rfl

/-- Drug-addiction (endemic) equilibrium `E* = (S*, C*, H*, R*)` of the 4-compartment model. -/
noncomputable def endemicEquilibrium (r : EpidemicRates) : Fin 4 → ℝ :=
  ![r.Λ / (r.η₁ * basicReproductionNumber r),
    r.η₁ / r.β * (basicReproductionNumber r - 1),
    r.η₁ * r.σ / (r.β * (r.η₃ + r.γ₂)) * (basicReproductionNumber r - 1),
    r.η₁ / (r.β * r.η₄) * (r.γ₁ + r.σ * r.γ₂ / (r.η₃ + r.γ₂)) * (basicReproductionNumber r - 1)]

theorem endemicEquilibrium_def (r : EpidemicRates) :
    endemicEquilibrium r =
      ![r.Λ / (r.η₁ * basicReproductionNumber r),
        r.η₁ / r.β * (basicReproductionNumber r - 1),
        r.η₁ * r.σ / (r.β * (r.η₃ + r.γ₂)) * (basicReproductionNumber r - 1),
        r.η₁ / (r.β * r.η₄) * (r.γ₁ + r.σ * r.γ₂ / (r.η₃ + r.γ₂)) *
          (basicReproductionNumber r - 1)] := by rfl

@[simp]
theorem endemicEquilibrium_zero (r : EpidemicRates) :
    endemicEquilibrium r 0 = r.Λ / (r.η₁ * basicReproductionNumber r) := by rfl
@[simp]
theorem endemicEquilibrium_one (r : EpidemicRates) :
    endemicEquilibrium r 1 = r.η₁ / r.β * (basicReproductionNumber r - 1) := by rfl
@[simp]
theorem endemicEquilibrium_two (r : EpidemicRates) :
    endemicEquilibrium r 2 =
      r.η₁ * r.σ / (r.β * (r.η₃ + r.γ₂)) * (basicReproductionNumber r - 1) := by rfl
@[simp]
theorem endemicEquilibrium_three (r : EpidemicRates) :
    endemicEquilibrium r 3 =
      r.η₁ / (r.β * r.η₄) * (r.γ₁ + r.σ * r.γ₂ / (r.η₃ + r.γ₂)) *
        (basicReproductionNumber r - 1) := by rfl

/-- Endemic susceptible equilibrium identity `β S* = η₂ + σ + γ₁`. -/
theorem mul_endemicEquilibrium_zero (r : EpidemicRates) :
    r.β * endemicEquilibrium r 0 = r.η₂ + r.σ + r.γ₁ := by
  rw [endemicEquilibrium_zero, basicReproductionNumber_def]
  have hΛ : r.Λ ≠ 0 := r.Λ_pos.ne'
  have hβ : r.β ≠ 0 := r.β_pos.ne'
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  have hsum : r.η₂ + r.σ + r.γ₁ ≠ 0 := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  field_simp

/-- Endemic recruitment balance `Λ = β S* C* + η₁ S*`. -/
theorem recruitment_eq_endemicEquilibrium (r : EpidemicRates) :
    r.Λ = r.β * endemicEquilibrium r 0 * endemicEquilibrium r 1 +
      r.η₁ * endemicEquilibrium r 0 := by
  have hS := mul_endemicEquilibrium_zero r
  rw [endemicEquilibrium_one, basicReproductionNumber_def]
  have hβ : r.β ≠ 0 := r.β_pos.ne'
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  have hsum : r.η₂ + r.σ + r.γ₁ ≠ 0 := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  have hS' : endemicEquilibrium r 0 = (r.η₂ + r.σ + r.γ₁) / r.β := by
    rw [eq_div_iff hβ]
    linarith
  rw [hS']
  field_simp
  ring

/-- `E_f` is an exact equilibrium point of `schrReaction`. -/
@[simp]
theorem schrReaction_drugFreeEquilibrium (r : EpidemicRates) :
    schrReaction r (drugFreeEquilibrium r) = 0 := by
  ext i
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  fin_cases i
  · simp only [Fin.zero_eta, schrReaction_zero, drugFreeEquilibrium_zero,
      drugFreeEquilibrium_one, mul_zero, sub_zero, Pi.zero_apply]
    rw [mul_div_cancel₀ _ hη₁, sub_self]
  · simp [drugFreeEquilibrium]
  · simp [drugFreeEquilibrium]
  · simp [drugFreeEquilibrium]

/-- `E*` is an exact equilibrium point of `schrReaction`. -/
@[simp]
theorem schrReaction_endemicEquilibrium (r : EpidemicRates) :
    schrReaction r (endemicEquilibrium r) = 0 := by
  ext i
  have hΛ := recruitment_eq_endemicEquilibrium r
  have hS := mul_endemicEquilibrium_zero r
  have hβ : r.β ≠ 0 := r.β_pos.ne'
  have hη₄ : r.η₄ ≠ 0 := r.η₄_pos.ne'
  have h32 : r.η₃ + r.γ₂ ≠ 0 := by linarith [r.η₃_pos, r.γ₂_pos]
  fin_cases i
  · simp only [Fin.zero_eta, schrReaction_zero, Pi.zero_apply]
    linarith
  · simp only [Fin.mk_one, schrReaction_one, Pi.zero_apply]
    rw [hS]
    ring
  · simp only [Fin.reduceFinMk, schrReaction_two, endemicEquilibrium_two, endemicEquilibrium_one,
      Pi.zero_apply]
    field_simp
    ring
  · simp only [Fin.reduceFinMk, schrReaction_three, endemicEquilibrium_three,
      endemicEquilibrium_two, endemicEquilibrium_one, Pi.zero_apply]
    field_simp
    ring

/-- Every component of `E*` is strictly positive if and only if `1 < R₀`. -/
theorem endemicEquilibrium_pos_iff (r : EpidemicRates) :
    (∀ i : Fin 4, 0 < endemicEquilibrium r i) ↔ 1 < basicReproductionNumber r := by
  constructor
  · intro h
    have h1 := h 1
    rw [endemicEquilibrium_one] at h1
    have hdiv : 0 < r.η₁ / r.β := div_pos r.η₁_pos r.β_pos
    nlinarith
  · intro hR0 i
    have hsub : 0 < basicReproductionNumber r - 1 := sub_pos.mpr hR0
    have hRpos := basicReproductionNumber_pos r
    have h1 := r.Λ_pos; have h2 := r.β_pos; have h3 := r.η₁_pos
    have h4 := r.σ_pos; have h5 := r.γ₁_pos; have h6 := r.γ₂_pos
    have h7 := r.η₃_pos; have h8 := r.η₄_pos
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      endemicEquilibrium_zero, endemicEquilibrium_one, endemicEquilibrium_two,
      endemicEquilibrium_three] <;> positivity

/-- Complete classification of non-negative equilibria of `schrReaction`: any `y ≥ 0` with
`schrReaction r y = 0` equals either `E_f` or `E*` (and when `R₀ ≤ 1`, uniquely `E_f`). -/
theorem eq_drugFree_or_endemic_of_schrReaction_eq_zero (r : EpidemicRates) {y : Fin 4 → ℝ}
    (hy_nn : ∀ i, 0 ≤ y i) (hy_eq : schrReaction r y = 0) :
    y = drugFreeEquilibrium r ∨ (1 < basicReproductionNumber r ∧ y = endemicEquilibrium r) := by
  have h0 : r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0 = 0 := congrFun hy_eq 0
  have h1 : (r.β * y 0 - (r.η₂ + r.σ + r.γ₁)) * y 1 = 0 := by
    have := congrFun hy_eq 1; simp only [schrReaction_one, Pi.zero_apply] at this; linarith
  have h2 : -(r.η₃ + r.γ₂) * y 2 + r.σ * y 1 = 0 := congrFun hy_eq 2
  have h3 : r.γ₁ * y 1 + r.γ₂ * y 2 - r.η₄ * y 3 = 0 := congrFun hy_eq 3
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  have hβ : r.β ≠ 0 := r.β_pos.ne'
  have hη₄ : r.η₄ ≠ 0 := r.η₄_pos.ne'
  have h32 : r.η₃ + r.γ₂ ≠ 0 := by linarith [r.η₃_pos, r.γ₂_pos]
  rcases mul_eq_zero.mp h1 with hy0 | hy1
  · by_cases hy1_zero : y 1 = 0
    · left
      ext i
      have hy0_val : y 0 = r.Λ / r.η₁ := by rw [hy1_zero] at h0; field_simp; linarith
      have hy2_val : y 2 = 0 := by rw [hy1_zero] at h2; nlinarith [r.η₃_pos, r.γ₂_pos]
      have hy3_val : y 3 = 0 := by rw [hy1_zero, hy2_val] at h3; nlinarith [r.η₄_pos]
      fin_cases i <;> simp [hy0_val, hy1_zero, hy2_val, hy3_val]
    · have hy1_pos : 0 < y 1 := lt_of_le_of_ne (hy_nn 1) (Ne.symm hy1_zero)
      have hy0_eq : y 0 = endemicEquilibrium r 0 := by
        have hS := mul_endemicEquilibrium_zero r
        have : r.β * y 0 = r.β * endemicEquilibrium r 0 := by linarith
        exact mul_left_cancel₀ hβ this
      have hy1_eq : y 1 = endemicEquilibrium r 1 := by
        have hΛ := recruitment_eq_endemicEquilibrium r
        rw [hy0_eq] at h0
        have hS_pos : 0 < r.β * endemicEquilibrium r 0 := by
          rw [mul_endemicEquilibrium_zero]; linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
        nlinarith
      have hR0 : 1 < basicReproductionNumber r := by
        rw [hy1_eq, endemicEquilibrium_one] at hy1_pos
        have : 0 < r.η₁ / r.β := div_pos r.η₁_pos r.β_pos
        nlinarith
      right
      refine ⟨hR0, ?_⟩
      ext i
      have hy2_eq : y 2 = endemicEquilibrium r 2 := by
        rw [hy1_eq, endemicEquilibrium_one] at h2
        rw [endemicEquilibrium_two]
        field_simp at h2 ⊢
        linarith
      have hy3_eq : y 3 = endemicEquilibrium r 3 := by
        rw [hy1_eq, hy2_eq, endemicEquilibrium_one, endemicEquilibrium_two] at h3
        rw [endemicEquilibrium_three]
        field_simp at h3 ⊢
        linarith
      fin_cases i <;> simp [hy0_eq, hy1_eq, hy2_eq, hy3_eq]
  · left
    ext i
    have hy0_val : y 0 = r.Λ / r.η₁ := by rw [hy1] at h0; field_simp; linarith
    have hy2_val : y 2 = 0 := by rw [hy1] at h2; nlinarith [r.η₃_pos, r.γ₂_pos]
    have hy3_val : y 3 = 0 := by rw [hy1, hy2_val] at h3; nlinarith [r.η₄_pos]
    fin_cases i <;> simp [hy0_val, hy1, hy2_val, hy3_val]

private noncomputable def schrTransitionExplicitInv (r : EpidemicRates) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let a1 := r.η₂ + r.σ + r.γ₁
  let a2 := r.η₃ + r.γ₂
  Matrix.of ![
    ![-r.η₁⁻¹, 0, 0, 0],
    ![0, -a1⁻¹, 0, 0],
    ![0, -r.σ * a1⁻¹ * a2⁻¹, -a2⁻¹, 0],
    ![0, -(r.γ₁ * a2 + r.γ₂ * r.σ) * a1⁻¹ * a2⁻¹ * r.η₄⁻¹, -r.γ₂ * a2⁻¹ * r.η₄⁻¹, -r.η₄⁻¹]]

private theorem schrTransition_mul_explicitInv (r : EpidemicRates) :
    schrTransition r * schrTransitionExplicitInv r = 1 := by
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  have ha1 : r.η₂ + r.σ + r.γ₁ ≠ 0 := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  have ha2 : r.η₃ + r.γ₂ ≠ 0 := by linarith [r.η₃_pos, r.γ₂_pos]
  have hη₄ : r.η₄ ≠ 0 := r.η₄_pos.ne'
  ext i j
  fin_cases i
  · fin_cases j <;> simp [schrTransition, schrTransitionExplicitInv, Matrix.mul_apply,
      Fin.sum_univ_four]; field_simp
  · fin_cases j <;> simp [schrTransition, schrTransitionExplicitInv, Matrix.mul_apply,
      Fin.sum_univ_four]; field_simp; ring
  · fin_cases j <;> simp [schrTransition, schrTransitionExplicitInv, Matrix.mul_apply,
      Fin.sum_univ_four] <;> field_simp <;> ring
  · fin_cases j <;> simp [schrTransition, schrTransitionExplicitInv, Matrix.mul_apply,
      Fin.sum_univ_four] <;> field_simp <;> ring

/-- Invertibility of the 4-compartment transition matrix `K`. -/
theorem isUnit_schrTransition (r : EpidemicRates) : IsUnit (schrTransition r) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (schrTransition r * schrTransitionExplicitInv r).det = 1 := by
    rw [schrTransition_mul_explicitInv, Matrix.det_one]
  rw [Matrix.det_mul] at hdet
  exact IsUnit.of_mul_eq_one _ hdet

/-- Next-generation trace formula `tr(-T(E_f) K⁻¹) = R₀` for the 4-compartment SCHR model. -/
theorem trace_neg_schrTransmission_mul_inv (r : EpidemicRates) :
    Matrix.trace (-schrTransmission r (drugFreeEquilibrium r) * (schrTransition r)⁻¹) =
      basicReproductionNumber r := by
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  have ha1 : r.η₂ + r.σ + r.γ₁ ≠ 0 := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  have hinv : (schrTransition r)⁻¹ = schrTransitionExplicitInv r :=
    Matrix.inv_eq_right_inv (schrTransition_mul_explicitInv r)
  rw [hinv, basicReproductionNumber_def]
  simp [Matrix.trace, Matrix.diag, schrTransmission, schrTransitionExplicitInv,
    drugFreeEquilibrium, Matrix.mul_apply, Fin.sum_univ_four]
  field_simp

/-! ### Numerical benchmark parameter sets (Table 3, Section 8) -/

/-- Subcritical (`R₀ < 1`) numerical parameter set for the 4-compartment SCHR model (Table 3). -/
def table3SubcriticalRates : EpidemicRates where
  Λ := 2.15
  β := 0.001
  d := 0.1
  σ := 0.001
  γ₁ := 0.05
  γ₂ := 0.05
  η₁ := 0.03
  η₂ := 0.03
  η₃ := 0.03
  η₄ := 0.03
  Λ_pos := by norm_num
  β_pos := by norm_num
  d_pos := by norm_num
  σ_pos := by norm_num
  γ₁_pos := by norm_num
  γ₂_pos := by norm_num
  η₁_pos := by norm_num
  η₂_pos := by norm_num
  η₃_pos := by norm_num
  η₄_pos := by norm_num

/-- Endemic (`R₀ > 1`) numerical parameter set for the 4-compartment SCHR model (Table 3). -/
def table3EndemicRates : EpidemicRates where
  Λ := 2.15
  β := 0.002
  d := 0.1
  σ := 0.2
  γ₁ := 0.05
  γ₂ := 0.05
  η₁ := 0.01
  η₂ := 0.01
  η₃ := 0.01
  η₄ := 0.01
  Λ_pos := by norm_num
  β_pos := by norm_num
  d_pos := by norm_num
  σ_pos := by norm_num
  γ₁_pos := by norm_num
  γ₂_pos := by norm_num
  η₁_pos := by norm_num
  η₂_pos := by norm_num
  η₃_pos := by norm_num
  η₄_pos := by norm_num

@[simp] theorem table3SubcriticalRates_Λ : table3SubcriticalRates.Λ = 2.15 := by rfl
@[simp] theorem table3SubcriticalRates_β : table3SubcriticalRates.β = 0.001 := by rfl
@[simp] theorem table3SubcriticalRates_d : table3SubcriticalRates.d = 0.1 := by rfl
@[simp] theorem table3SubcriticalRates_σ : table3SubcriticalRates.σ = 0.001 := by rfl
@[simp] theorem table3SubcriticalRates_γ₁ : table3SubcriticalRates.γ₁ = 0.05 := by rfl
@[simp] theorem table3SubcriticalRates_γ₂ : table3SubcriticalRates.γ₂ = 0.05 := by rfl
@[simp] theorem table3SubcriticalRates_η₁ : table3SubcriticalRates.η₁ = 0.03 := by rfl
@[simp] theorem table3SubcriticalRates_η₂ : table3SubcriticalRates.η₂ = 0.03 := by rfl
@[simp] theorem table3SubcriticalRates_η₃ : table3SubcriticalRates.η₃ = 0.03 := by rfl
@[simp] theorem table3SubcriticalRates_η₄ : table3SubcriticalRates.η₄ = 0.03 := by rfl

@[simp] theorem table3EndemicRates_Λ : table3EndemicRates.Λ = 2.15 := by rfl
@[simp] theorem table3EndemicRates_β : table3EndemicRates.β = 0.002 := by rfl
@[simp] theorem table3EndemicRates_d : table3EndemicRates.d = 0.1 := by rfl
@[simp] theorem table3EndemicRates_σ : table3EndemicRates.σ = 0.2 := by rfl
@[simp] theorem table3EndemicRates_γ₁ : table3EndemicRates.γ₁ = 0.05 := by rfl
@[simp] theorem table3EndemicRates_γ₂ : table3EndemicRates.γ₂ = 0.05 := by rfl
@[simp] theorem table3EndemicRates_η₁ : table3EndemicRates.η₁ = 0.01 := by rfl
@[simp] theorem table3EndemicRates_η₂ : table3EndemicRates.η₂ = 0.01 := by rfl
@[simp] theorem table3EndemicRates_η₃ : table3EndemicRates.η₃ = 0.01 := by rfl
@[simp] theorem table3EndemicRates_η₄ : table3EndemicRates.η₄ = 0.01 := by rfl

/-- Exact value `R₀ = 215 / 243 < 1` on Table 3's subcritical parameters. -/
theorem basicReproductionNumber_table3Subcritical :
    basicReproductionNumber table3SubcriticalRates = 215 / 243 ∧
      basicReproductionNumber table3SubcriticalRates < 1 := by
  rw [basicReproductionNumber_def]; simp; norm_num

/-- Exact value `R₀ = 43 / 26 > 1` on Table 3's endemic parameters. -/
theorem basicReproductionNumber_table3Endemic :
    basicReproductionNumber table3EndemicRates = 43 / 26 ∧
      1 < basicReproductionNumber table3EndemicRates := by
  rw [basicReproductionNumber_def]; simp; norm_num

end Papers.arxiv_2405_15532
