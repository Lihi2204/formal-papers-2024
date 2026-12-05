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

public import Papers.arxiv_2405_15532.Trajectory
import Mathlib.Tactic

/-!
# Extended Six-Compartment Cocaine-Heroin SCHR Model with Treatment

This module formalizes Section 7 (`\label{S7}`) and Table 4 (`\label{Tab4}`) of
`arXiv:2405.15532v1`: the 6-compartment reaction-diffusion model `(S, C, U_c, H, U_h, R)`
incorporating cocaine and heroin treatment compartments `U_c, U_h`, its next-generation matrices
`T̃` and `K̃`, exact basic reproduction number `tr(-T̃ K̃⁻¹)`, equilibria `E_f` and `E*`,
finite-horizon and global strong solution predicates, and numerical parameter sets.

## Main declarations

- `Papers.arxiv_2405_15532.ExtEpidemicRates`: positive rate constants of the extended
  6-compartment treatment model (Tables 1 and 2).
- `Papers.arxiv_2405_15532.extSchrReaction`, `extSchrTransmission`, `extSchrTransition`,
  `extPaperR0`, `extBasicReproductionNumber`, `extDrugFreeEquilibrium`, `extEndemicEquilibrium`:
  extended reaction vector field, next-generation trace formula, and equilibria.
- `Papers.arxiv_2405_15532.IsStrongExtSCHRSolution`, `IsGlobalStrongExtSCHRSolution`:
  finite-horizon and global-in-time strong solution predicates for `(7.1)`–`(7.3)`.
- `Papers.arxiv_2405_15532.table4SubcriticalRates`, `table4EndemicRates`,
  `extGapCounterexampleRates`: Table 4 numerical parameter sets and a concrete relapse-feedback
  gap witness with `extPaperR0 < 1 < extBasicReproductionNumber`.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 7 (`\label{S7}`, `\label{E7.1}`–`\label{E7.4}`, Table 2, Section 7.2),
  Section 8 (`\label{S8}`, Table 4).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Set TopologicalSpace Topology Matrix TauCeti TauCeti.PDE
open scoped ENNReal Topology

/-- Positive rate constants for the extended 6-compartment `(S, C, U_c, H, U_h, R)` model. -/
@[ext]
structure ExtEpidemicRates extends EpidemicRates where
  /-- Death rate `η₅ > 0` of treated cocaine users `U_c`. -/
  η₅ : ℝ
  /-- Death rate `η₆ > 0` of treated heroin users `U_h`. -/
  η₆ : ℝ
  /-- Recovery rate `γ₃ > 0` of `U_c` to `R`. -/
  γ₃ : ℝ
  /-- Recovery rate `γ₄ > 0` of `U_h` to `R`. -/
  γ₄ : ℝ
  /-- Treatment entry rate `μ₁ > 0` from `C` to `U_c`. -/
  μ₁ : ℝ
  /-- Relapse/progression rate `μ₂ > 0` from `U_c` to `C`. -/
  μ₂ : ℝ
  /-- Treatment entry rate `κ₁ > 0` from `H` to `U_h`. -/
  κ₁ : ℝ
  /-- Relapse/progression rate `κ₂ > 0` from `U_h` to `H`. -/
  κ₂ : ℝ
  /-- Positivity of `η₅`. -/
  η₅_pos : 0 < η₅
  /-- Positivity of `η₆`. -/
  η₆_pos : 0 < η₆
  /-- Positivity of `γ₃`. -/
  γ₃_pos : 0 < γ₃
  /-- Positivity of `γ₄`. -/
  γ₄_pos : 0 < γ₄
  /-- Positivity of `μ₁`. -/
  μ₁_pos : 0 < μ₁
  /-- Positivity of `μ₂`. -/
  μ₂_pos : 0 < μ₂
  /-- Positivity of `κ₁`. -/
  κ₁_pos : 0 < κ₁
  /-- Positivity of `κ₂`. -/
  κ₂_pos : 0 < κ₂

/-- Death rate vector `(η₁, η₂, η₅, η₃, η₆, η₄)` of `(S, C, U_c, H, U_h, R)`. -/
def extSchrDeathRate (r : ExtEpidemicRates) : Fin 6 → ℝ :=
  ![r.η₁, r.η₂, r.η₅, r.η₃, r.η₆, r.η₄]

theorem extSchrDeathRate_def (r : ExtEpidemicRates) :
    extSchrDeathRate r = ![r.η₁, r.η₂, r.η₅, r.η₃, r.η₆, r.η₄] := by rfl

@[simp] theorem extSchrDeathRate_zero (r : ExtEpidemicRates) : extSchrDeathRate r 0 = r.η₁ := by rfl
@[simp] theorem extSchrDeathRate_one (r : ExtEpidemicRates) : extSchrDeathRate r 1 = r.η₂ := by rfl
@[simp] theorem extSchrDeathRate_two (r : ExtEpidemicRates) : extSchrDeathRate r 2 = r.η₅ := by rfl
@[simp]
theorem extSchrDeathRate_three (r : ExtEpidemicRates) : extSchrDeathRate r 3 = r.η₃ := by rfl
@[simp]
theorem extSchrDeathRate_four (r : ExtEpidemicRates) : extSchrDeathRate r 4 = r.η₆ := by rfl
@[simp]
theorem extSchrDeathRate_five (r : ExtEpidemicRates) : extSchrDeathRate r 5 = r.η₄ := by rfl

/-- All 6 extended compartment death rates are strictly positive. -/
theorem extSchrDeathRate_pos (r : ExtEpidemicRates) (i : Fin 6) : 0 < extSchrDeathRate r i := by
  fin_cases i
  · exact r.η₁_pos
  · exact r.η₂_pos
  · exact r.η₅_pos
  · exact r.η₃_pos
  · exact r.η₆_pos
  · exact r.η₄_pos

/-- Reaction vector field `ξ̃(S, C, U_c, H, U_h, R)` of the extended 6-compartment PDE system. -/
def extSchrReaction (r : ExtEpidemicRates) (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0,
    r.β * y 0 * y 1 + r.μ₂ * y 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1,
    r.μ₁ * y 1 - (r.η₅ + r.γ₃ + r.μ₂) * y 2,
    r.σ * y 1 + r.κ₂ * y 4 - (r.η₃ + r.γ₂ + r.κ₁) * y 3,
    r.κ₁ * y 3 - (r.η₆ + r.γ₄ + r.κ₂) * y 4,
    r.γ₁ * y 1 + r.γ₂ * y 3 + r.γ₃ * y 2 + r.γ₄ * y 4 - r.η₄ * y 5]

theorem extSchrReaction_def (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extSchrReaction r y =
      ![r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0,
        r.β * y 0 * y 1 + r.μ₂ * y 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1,
        r.μ₁ * y 1 - (r.η₅ + r.γ₃ + r.μ₂) * y 2,
        r.σ * y 1 + r.κ₂ * y 4 - (r.η₃ + r.γ₂ + r.κ₁) * y 3,
        r.κ₁ * y 3 - (r.η₆ + r.γ₄ + r.κ₂) * y 4,
        r.γ₁ * y 1 + r.γ₂ * y 3 + r.γ₃ * y 2 + r.γ₄ * y 4 - r.η₄ * y 5] := by rfl

@[simp]
theorem extSchrReaction_zero (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extSchrReaction r y 0 = r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0 := by rfl
@[simp]
theorem extSchrReaction_one (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extSchrReaction r y 1 =
      r.β * y 0 * y 1 + r.μ₂ * y 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1 := by rfl
@[simp]
theorem extSchrReaction_two (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extSchrReaction r y 2 = r.μ₁ * y 1 - (r.η₅ + r.γ₃ + r.μ₂) * y 2 := by rfl
@[simp]
theorem extSchrReaction_three (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extSchrReaction r y 3 =
      r.σ * y 1 + r.κ₂ * y 4 - (r.η₃ + r.γ₂ + r.κ₁) * y 3 := by rfl
@[simp]
theorem extSchrReaction_four (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extSchrReaction r y 4 = r.κ₁ * y 3 - (r.η₆ + r.γ₄ + r.κ₂) * y 4 := by rfl
@[simp]
theorem extSchrReaction_five (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extSchrReaction r y 5 =
      r.γ₁ * y 1 + r.γ₂ * y 3 + r.γ₃ * y 2 + r.γ₄ * y 4 - r.η₄ * y 5 := by rfl

/-- Reduced 5-compartment `(S, C, U_c, H, U_h)` reaction vector field decoupling `R`. -/
def extSchrReducedReaction (r : ExtEpidemicRates) (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0,
    r.β * y 0 * y 1 + r.μ₂ * y 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1,
    r.μ₁ * y 1 - (r.η₅ + r.γ₃ + r.μ₂) * y 2,
    r.σ * y 1 + r.κ₂ * y 4 - (r.η₃ + r.γ₂ + r.κ₁) * y 3,
    r.κ₁ * y 3 - (r.η₆ + r.γ₄ + r.κ₂) * y 4]

theorem extSchrReducedReaction_def (r : ExtEpidemicRates) (y : Fin 5 → ℝ) :
    extSchrReducedReaction r y =
      ![r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0,
        r.β * y 0 * y 1 + r.μ₂ * y 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1,
        r.μ₁ * y 1 - (r.η₅ + r.γ₃ + r.μ₂) * y 2,
        r.σ * y 1 + r.κ₂ * y 4 - (r.η₃ + r.γ₂ + r.κ₁) * y 3,
        r.κ₁ * y 3 - (r.η₆ + r.γ₄ + r.κ₂) * y 4] := by rfl

@[simp]
theorem extSchrReducedReaction_zero (r : ExtEpidemicRates) (y : Fin 5 → ℝ) :
    extSchrReducedReaction r y 0 = r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0 := by rfl
@[simp]
theorem extSchrReducedReaction_one (r : ExtEpidemicRates) (y : Fin 5 → ℝ) :
    extSchrReducedReaction r y 1 =
      r.β * y 0 * y 1 + r.μ₂ * y 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1 := by rfl
@[simp]
theorem extSchrReducedReaction_two (r : ExtEpidemicRates) (y : Fin 5 → ℝ) :
    extSchrReducedReaction r y 2 = r.μ₁ * y 1 - (r.η₅ + r.γ₃ + r.μ₂) * y 2 := by rfl
@[simp]
theorem extSchrReducedReaction_three (r : ExtEpidemicRates) (y : Fin 5 → ℝ) :
    extSchrReducedReaction r y 3 =
      r.σ * y 1 + r.κ₂ * y 4 - (r.η₃ + r.γ₂ + r.κ₁) * y 3 := by rfl
@[simp]
theorem extSchrReducedReaction_four (r : ExtEpidemicRates) (y : Fin 5 → ℝ) :
    extSchrReducedReaction r y 4 = r.κ₁ * y 3 - (r.η₆ + r.γ₄ + r.κ₂) * y 4 := by rfl

/-- Total-population balance for `extSchrReaction`: all internal infection, treatment, and
recovery transfers cancel identically. -/
theorem sum_extSchrReaction (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    ∑ i : Fin 6, extSchrReaction r y i = r.Λ - ∑ i : Fin 6, extSchrDeathRate r i * y i := by
  simp [Fin.sum_univ_six]
  ring

/-- Transmission matrix `T̃` of the extended 6-compartment model at `y`. -/
def extSchrTransmission (r : ExtEpidemicRates) (y : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![-r.β * y 1, -r.β * y 0, 0, 0, 0, 0],
    ![r.β * y 1, r.β * y 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0]]

theorem extSchrTransmission_def (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extSchrTransmission r y = Matrix.of ![
      ![-r.β * y 1, -r.β * y 0, 0, 0, 0, 0],
      ![r.β * y 1, r.β * y 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0]] := by rfl

/-- Transition matrix `K̃` of the extended 6-compartment model. -/
def extSchrTransition (r : ExtEpidemicRates) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![-r.η₁, 0, 0, 0, 0, 0],
    ![0, -(r.η₂ + r.σ + r.γ₁ + r.μ₁), r.μ₂, 0, 0, 0],
    ![0, r.μ₁, -(r.μ₂ + r.η₅ + r.γ₃), 0, 0, 0],
    ![0, r.σ, 0, -(r.η₃ + r.γ₂ + r.κ₁), r.κ₂, 0],
    ![0, 0, 0, r.κ₁, -(r.κ₂ + r.η₆ + r.γ₄), 0],
    ![0, r.γ₁, r.γ₃, r.γ₂, r.γ₄, -r.η₄]]

theorem extSchrTransition_def (r : ExtEpidemicRates) :
    extSchrTransition r = Matrix.of ![
      ![-r.η₁, 0, 0, 0, 0, 0],
      ![0, -(r.η₂ + r.σ + r.γ₁ + r.μ₁), r.μ₂, 0, 0, 0],
      ![0, r.μ₁, -(r.μ₂ + r.η₅ + r.γ₃), 0, 0, 0],
      ![0, r.σ, 0, -(r.η₃ + r.γ₂ + r.κ₁), r.κ₂, 0],
      ![0, 0, 0, r.κ₁, -(r.κ₂ + r.η₆ + r.γ₄), 0],
      ![0, r.γ₁, r.γ₃, r.γ₂, r.γ₄, -r.η₄]] := by rfl

/-- Drug-free equilibrium `E_f = (Λ / η₁, 0, 0, 0, 0, 0)` of the extended 6-compartment model. -/
noncomputable def extDrugFreeEquilibrium (r : ExtEpidemicRates) : Fin 6 → ℝ :=
  ![r.Λ / r.η₁, 0, 0, 0, 0, 0]

theorem extDrugFreeEquilibrium_def (r : ExtEpidemicRates) :
    extDrugFreeEquilibrium r = ![r.Λ / r.η₁, 0, 0, 0, 0, 0] := by rfl

@[simp]
theorem extDrugFreeEquilibrium_zero (r : ExtEpidemicRates) :
    extDrugFreeEquilibrium r 0 = r.Λ / r.η₁ := by rfl
@[simp]
theorem extDrugFreeEquilibrium_one (r : ExtEpidemicRates) : extDrugFreeEquilibrium r 1 = 0 := by rfl
@[simp]
theorem extDrugFreeEquilibrium_two (r : ExtEpidemicRates) : extDrugFreeEquilibrium r 2 = 0 := by rfl
@[simp]
theorem extDrugFreeEquilibrium_three (r : ExtEpidemicRates) :
    extDrugFreeEquilibrium r 3 = 0 := by rfl
@[simp]
theorem extDrugFreeEquilibrium_four (r : ExtEpidemicRates) :
    extDrugFreeEquilibrium r 4 = 0 := by rfl
@[simp]
theorem extDrugFreeEquilibrium_five (r : ExtEpidemicRates) :
    extDrugFreeEquilibrium r 5 = 0 := by rfl

/-- `extDrugFreeEquilibrium` is an exact equilibrium of `extSchrReaction`. -/
@[simp]
theorem extSchrReaction_extDrugFreeEquilibrium (r : ExtEpidemicRates) :
    extSchrReaction r (extDrugFreeEquilibrium r) = 0 := by
  ext i
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  fin_cases i
  · simp only [Fin.zero_eta, extSchrReaction_zero, extDrugFreeEquilibrium_zero,
      extDrugFreeEquilibrium_one, mul_zero, sub_zero, Pi.zero_apply]
    rw [mul_div_cancel₀ _ hη₁, sub_self]
  · simp [extDrugFreeEquilibrium]
  · simp [extDrugFreeEquilibrium]
  · simp [extDrugFreeEquilibrium]
  · simp [extDrugFreeEquilibrium]
  · simp [extDrugFreeEquilibrium]

/-- Display expression `β Λ / (η₁ (η₂ + σ + γ₁ + μ₁))` written in Section 7.2 of the paper. -/
noncomputable def extPaperR0 (r : ExtEpidemicRates) : ℝ :=
  r.β * r.Λ / (r.η₁ * (r.η₂ + r.σ + r.γ₁ + r.μ₁))

theorem extPaperR0_def (r : ExtEpidemicRates) :
    extPaperR0 r = r.β * r.Λ / (r.η₁ * (r.η₂ + r.σ + r.γ₁ + r.μ₁)) := by rfl

/-- Exact next-generation basic reproduction number `tr(-T̃(E_f) K̃⁻¹)` of the extended model. -/
noncomputable def extBasicReproductionNumber (r : ExtEpidemicRates) : ℝ :=
  r.β * r.Λ * (r.μ₂ + r.η₅ + r.γ₃) /
    (r.η₁ * ((r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂))

theorem extBasicReproductionNumber_def (r : ExtEpidemicRates) :
    extBasicReproductionNumber r =
      r.β * r.Λ * (r.μ₂ + r.η₅ + r.γ₃) /
        (r.η₁ * ((r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂)) := by rfl

/-- Positivity of the `(C, U_c)` transition block determinant. -/
theorem extCocaineDet_pos (r : ExtEpidemicRates) :
    0 < (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂ := by
  have : (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂ =
      (r.η₂ + r.σ + r.γ₁) * (r.μ₂ + r.η₅ + r.γ₃) + r.μ₁ * (r.η₅ + r.γ₃) := by ring
  rw [this]
  have h1 := r.η₂_pos; have h2 := r.σ_pos; have h3 := r.γ₁_pos
  have h4 := r.μ₁_pos; have h5 := r.μ₂_pos; have h6 := r.η₅_pos; have h7 := r.γ₃_pos
  positivity

/-- Positivity of the `(H, U_h)` transition block determinant. -/
theorem extHeroinDet_pos (r : ExtEpidemicRates) :
    0 < (r.κ₁ + r.η₃ + r.γ₂) * (r.κ₂ + r.η₆ + r.γ₄) - r.κ₁ * r.κ₂ := by
  have : (r.κ₁ + r.η₃ + r.γ₂) * (r.κ₂ + r.η₆ + r.γ₄) - r.κ₁ * r.κ₂ =
      (r.η₃ + r.γ₂) * (r.κ₂ + r.η₆ + r.γ₄) + r.κ₁ * (r.η₆ + r.γ₄) := by ring
  rw [this]
  have h1 := r.η₃_pos; have h2 := r.γ₂_pos; have h3 := r.κ₁_pos
  have h4 := r.κ₂_pos; have h5 := r.η₆_pos; have h6 := r.γ₄_pos
  positivity

/-- Positivity of `extBasicReproductionNumber`. -/
theorem extBasicReproductionNumber_pos (r : ExtEpidemicRates) :
    0 < extBasicReproductionNumber r := by
  rw [extBasicReproductionNumber_def]
  have hdet := extCocaineDet_pos r
  have h1 := r.Λ_pos; have h2 := r.β_pos; have h3 := r.η₁_pos
  have h4 := r.μ₂_pos; have h5 := r.η₅_pos; have h6 := r.γ₃_pos
  positivity

/-- Because `μ₁, μ₂ > 0`, `extPaperR0 r < extBasicReproductionNumber r` strictly holds for all
`ExtEpidemicRates`. -/
theorem extPaperR0_lt_extBasicReproductionNumber (r : ExtEpidemicRates) :
    extPaperR0 r < extBasicReproductionNumber r := by
  rw [extPaperR0_def, extBasicReproductionNumber_def]
  have hdet := extCocaineDet_pos r
  have hA : 0 < r.η₂ + r.σ + r.γ₁ + r.μ₁ := by
    linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos, r.μ₁_pos]
  have hB : 0 < r.μ₂ + r.η₅ + r.γ₃ := by linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  have hη₁ := r.η₁_pos; have hβ := r.β_pos; have hΛ := r.Λ_pos
  have hμ : 0 < r.μ₁ * r.μ₂ := mul_pos r.μ₁_pos r.μ₂_pos
  rw [div_lt_div_iff₀ (mul_pos hη₁ hA) (mul_pos hη₁ hdet)]
  have hnum : 0 < r.β * r.Λ * r.η₁ := by positivity
  nlinarith

/-- Invertibility of the extended transition matrix `K̃` via block-lower-triangular kernel
elimination. -/
theorem isUnit_extSchrTransition (r : ExtEpidemicRates) : IsUnit (extSchrTransition r) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  let w : Fin 6 → ℝ := u - v
  have hw : (extSchrTransition r).mulVec w = 0 := by
    dsimp only [w]; rw [Matrix.mulVec_sub, huv, sub_self]
  have h0 : r.η₁ = 0 ∨ w 0 = 0 := by
    simpa [extSchrTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hw 0
  have h1 : (-r.μ₁ + (-r.γ₁ + (-r.σ + -r.η₂))) * w 1 + r.μ₂ * w 2 = 0 := by
    simpa [extSchrTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hw 1
  have h2 : r.μ₁ * w 1 + (-r.γ₃ + (-r.η₅ + -r.μ₂)) * w 2 = 0 := by
    simpa [extSchrTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hw 2
  have h3 : r.σ * w 1 + (-r.κ₁ + (-r.γ₂ + -r.η₃)) * w 3 + r.κ₂ * w 4 = 0 := by
    simpa [extSchrTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hw 3
  have h4 : r.κ₁ * w 3 + (-r.γ₄ + (-r.η₆ + -r.κ₂)) * w 4 = 0 := by
    simpa [extSchrTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hw 4
  have h5 : r.γ₁ * w 1 + r.γ₃ * w 2 + r.γ₂ * w 3 + r.γ₄ * w 4 + -(r.η₄ * w 5) = 0 := by
    simpa [extSchrTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hw 5
  have hw0 : w 0 = 0 := h0.resolve_left r.η₁_pos.ne'
  have hw1 : w 1 = 0 := by
    have hdet := extCocaineDet_pos r
    have hcomb : ((r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂) * w 1 = 0 := by
      nlinarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
    exact (mul_eq_zero.mp hcomb).resolve_left hdet.ne'
  have hw2 : w 2 = 0 := by rw [hw1] at h1; nlinarith [r.μ₂_pos]
  have hw3 : w 3 = 0 := by
    rw [hw1] at h3
    have hdet := extHeroinDet_pos r
    have hcomb : ((r.κ₁ + r.η₃ + r.γ₂) * (r.κ₂ + r.η₆ + r.γ₄) - r.κ₁ * r.κ₂) * w 3 = 0 := by
      nlinarith [r.κ₂_pos, r.η₆_pos, r.γ₄_pos]
    exact (mul_eq_zero.mp hcomb).resolve_left hdet.ne'
  have hw4 : w 4 = 0 := by rw [hw1, hw3] at h3; nlinarith [r.κ₂_pos]
  have hw5 : w 5 = 0 := by rw [hw1, hw2, hw3, hw4] at h5; nlinarith [r.η₄_pos]
  ext i
  have hwi : w i = 0 := by fin_cases i <;> assumption
  exact sub_eq_zero.mp hwi

/-- Exact next-generation trace identity `tr(-T̃(E_f) K̃⁻¹) = extBasicReproductionNumber r` for
the extended 6-compartment model. -/
theorem trace_neg_extSchrTransmission_mul_inv (r : ExtEpidemicRates) :
    Matrix.trace (-extSchrTransmission r (extDrugFreeEquilibrium r) * (extSchrTransition r)⁻¹) =
      extBasicReproductionNumber r := by
  let M := (extSchrTransition r)⁻¹
  have hKM : extSchrTransition r * M = 1 :=
    (extSchrTransition r).mul_nonsing_inv
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_extSchrTransition r))
  have htr : Matrix.trace (-extSchrTransmission r (extDrugFreeEquilibrium r) * M) =
      r.β * (r.Λ / r.η₁) * (M 1 0 - M 1 1) := by
    simp [Matrix.trace, Matrix.diag, extSchrTransmission, extDrugFreeEquilibrium,
      Matrix.mul_apply, Fin.sum_univ_six]
    ring
  have h10 : (-r.μ₁ + (-r.γ₁ + (-r.σ + -r.η₂))) * M 1 0 + r.μ₂ * M 2 0 = 0 := by
    simpa [extSchrTransition, Matrix.mul_apply, Fin.sum_univ_six] using
      congr_arg (fun A ↦ A 1 0) hKM
  have h20 : r.μ₁ * M 1 0 + (-r.γ₃ + (-r.η₅ + -r.μ₂)) * M 2 0 = 0 := by
    simpa [extSchrTransition, Matrix.mul_apply, Fin.sum_univ_six] using
      congr_arg (fun A ↦ A 2 0) hKM
  have h11 : (-r.μ₁ + (-r.γ₁ + (-r.σ + -r.η₂))) * M 1 1 + r.μ₂ * M 2 1 = 1 := by
    simpa [extSchrTransition, Matrix.mul_apply, Fin.sum_univ_six] using
      congr_arg (fun A ↦ A 1 1) hKM
  have h21 : r.μ₁ * M 1 1 + (-r.γ₃ + (-r.η₅ + -r.μ₂)) * M 2 1 = 0 := by
    simpa [extSchrTransition, Matrix.mul_apply, Fin.sum_univ_six] using
      congr_arg (fun A ↦ A 2 1) hKM
  have hdC_pos := extCocaineDet_pos r
  have hM10 : M 1 0 = 0 := by
    have hcomb : ((r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂) * M 1 0 = 0 := by
      nlinarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
    exact (mul_eq_zero.mp hcomb).resolve_left hdC_pos.ne'
  have hM11_eq : ((r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂) * (-M 1 1) =
      r.μ₂ + r.η₅ + r.γ₃ := by
    nlinarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  have hM11 : -M 1 1 =
      (r.μ₂ + r.η₅ + r.γ₃) / ((r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂) :=
    eq_div_of_mul_eq hdC_pos.ne' (by linarith)
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  have hdC : (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂ ≠ 0 := hdC_pos.ne'
  change Matrix.trace (-extSchrTransmission r (extDrugFreeEquilibrium r) * M) =
    extBasicReproductionNumber r
  rw [htr, hM10, zero_sub, hM11, extBasicReproductionNumber_def]
  field_simp [hη₁, hdC]

/-- For every `ExtEpidemicRates`, `tr(-T̃(E_f) K̃⁻¹)` strictly differs from `extPaperR0 r`. -/
theorem trace_neg_extSchrTransmission_mul_inv_ne_extPaperR0 (r : ExtEpidemicRates) :
    Matrix.trace (-extSchrTransmission r (extDrugFreeEquilibrium r) * (extSchrTransition r)⁻¹) ≠
      extPaperR0 r := by
  rw [trace_neg_extSchrTransmission_mul_inv]
  exact (extPaperR0_lt_extBasicReproductionNumber r).ne'

/-- Drug-addiction (endemic) equilibrium `E* = (S*, C*, U_c*, H*, U_h*, R*)` of the extended
6-compartment model, defined by the exact component formulas of Section 7.2. -/
noncomputable def extEndemicEquilibrium (r : ExtEpidemicRates) : Fin 6 → ℝ :=
  let sStar := r.Λ / (r.η₁ * extPaperR0 r) - r.μ₁ * r.μ₂ / (r.β * (r.μ₂ + r.η₅ + r.γ₃))
  let cStar := (r.Λ - r.η₁ * sStar) / (r.β * sStar)
  let ucStar := r.μ₁ * cStar / (r.μ₂ + r.η₅ + r.γ₃)
  let hStar := r.σ * (r.κ₂ + r.η₆ + r.γ₄) * cStar /
    ((r.κ₁ + r.η₃ + r.γ₂) * (r.κ₂ + r.η₆ + r.γ₄) - r.κ₁ * r.κ₂)
  let uhStar := r.κ₁ * hStar / (r.κ₂ + r.η₆ + r.γ₄)
  let rStar := (r.γ₁ * cStar + r.γ₂ * hStar + r.γ₃ * ucStar + r.γ₄ * uhStar) / r.η₄
  ![sStar, cStar, ucStar, hStar, uhStar, rStar]

theorem extEndemicEquilibrium_zero_def (r : ExtEpidemicRates) :
    extEndemicEquilibrium r 0 =
      r.Λ / (r.η₁ * extPaperR0 r) - r.μ₁ * r.μ₂ / (r.β * (r.μ₂ + r.η₅ + r.γ₃)) := by rfl

theorem extEndemicEquilibrium_one_def (r : ExtEpidemicRates) :
    extEndemicEquilibrium r 1 =
      (r.Λ - r.η₁ * extEndemicEquilibrium r 0) / (r.β * extEndemicEquilibrium r 0) := by rfl

theorem extEndemicEquilibrium_two_def (r : ExtEpidemicRates) :
    extEndemicEquilibrium r 2 =
      r.μ₁ * extEndemicEquilibrium r 1 / (r.μ₂ + r.η₅ + r.γ₃) := by rfl

theorem extEndemicEquilibrium_three_def (r : ExtEpidemicRates) :
    extEndemicEquilibrium r 3 =
      r.σ * (r.κ₂ + r.η₆ + r.γ₄) * extEndemicEquilibrium r 1 /
        ((r.κ₁ + r.η₃ + r.γ₂) * (r.κ₂ + r.η₆ + r.γ₄) - r.κ₁ * r.κ₂) := by rfl

theorem extEndemicEquilibrium_four_def (r : ExtEpidemicRates) :
    extEndemicEquilibrium r 4 =
      r.κ₁ * extEndemicEquilibrium r 3 / (r.κ₂ + r.η₆ + r.γ₄) := by rfl

theorem extEndemicEquilibrium_five_def (r : ExtEpidemicRates) :
    extEndemicEquilibrium r 5 =
      (r.γ₁ * extEndemicEquilibrium r 1 + r.γ₂ * extEndemicEquilibrium r 3 +
        r.γ₃ * extEndemicEquilibrium r 2 + r.γ₄ * extEndemicEquilibrium r 4) / r.η₄ := by rfl

/-- The paper's formula for `S*` in Section 7.2 equals `Λ / (η₁ * extBasicReproductionNumber r)`. -/
theorem extEndemicEquilibrium_zero_eq (r : ExtEpidemicRates) :
    extEndemicEquilibrium r 0 = r.Λ / (r.η₁ * extBasicReproductionNumber r) := by
  rw [extEndemicEquilibrium_zero_def, extPaperR0_def, extBasicReproductionNumber_def]
  have hΛ := r.Λ_pos.ne'; have hβ := r.β_pos.ne'; have hη₁ := r.η₁_pos.ne'
  have hA : r.η₂ + r.σ + r.γ₁ + r.μ₁ ≠ 0 := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos, r.μ₁_pos]
  have hB : r.μ₂ + r.η₅ + r.γ₃ ≠ 0 := by linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  have hdC := (extCocaineDet_pos r).ne'
  field_simp

/-- `S*` in the extended model is always strictly positive. -/
theorem extEndemicEquilibrium_zero_pos (r : ExtEpidemicRates) :
    0 < extEndemicEquilibrium r 0 := by
  rw [extEndemicEquilibrium_zero_eq]
  exact div_pos r.Λ_pos (mul_pos r.η₁_pos (extBasicReproductionNumber_pos r))

/-- `extEndemicEquilibrium` is an exact root of `extSchrReaction`. -/
@[simp]
theorem extSchrReaction_extEndemicEquilibrium (r : ExtEpidemicRates) :
    extSchrReaction r (extEndemicEquilibrium r) = 0 := by
  have hs_pos : extEndemicEquilibrium r 0 ≠ 0 := (extEndemicEquilibrium_zero_pos r).ne'
  have hs_eq := extEndemicEquilibrium_zero_eq r
  rw [extBasicReproductionNumber_def] at hs_eq
  have hΛ := r.Λ_pos.ne'; have hβ := r.β_pos.ne'; have hη₁ := r.η₁_pos.ne'
  have hη₄ := r.η₄_pos.ne'
  have hB : r.μ₂ + r.η₅ + r.γ₃ ≠ 0 := by linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  have hUh : r.κ₂ + r.η₆ + r.γ₄ ≠ 0 := by linarith [r.κ₂_pos, r.η₆_pos, r.γ₄_pos]
  have hdC := (extCocaineDet_pos r).ne'
  have hdH := (extHeroinDet_pos r).ne'
  have hs_explicit : extEndemicEquilibrium r 0 =
      ((r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂) /
        (r.β * (r.μ₂ + r.η₅ + r.γ₃)) := by
    field_simp at hs_eq ⊢; linarith
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, extSchrReaction_zero, extEndemicEquilibrium_one_def, Pi.zero_apply]
    field_simp; ring
  · simp only [Fin.mk_one, extSchrReaction_one, extEndemicEquilibrium_two_def, Pi.zero_apply]
    rw [hs_explicit]; field_simp; ring
  · simp only [Fin.reduceFinMk, extSchrReaction_two, extEndemicEquilibrium_two_def, Pi.zero_apply]
    field_simp; ring
  · simp only [Fin.reduceFinMk, extSchrReaction_three, extEndemicEquilibrium_four_def,
      extEndemicEquilibrium_three_def, Pi.zero_apply]
    set dH := (r.κ₁ + r.η₃ + r.γ₂) * (r.κ₂ + r.η₆ + r.γ₄) - r.κ₁ * r.κ₂
    have hdH_ne : dH ≠ 0 := hdH
    field_simp [hUh, hdH_ne]
    ring
  · simp only [Fin.reduceFinMk, extSchrReaction_four, extEndemicEquilibrium_four_def,
      Pi.zero_apply]
    field_simp; ring
  · simp only [Fin.reduceFinMk, extSchrReaction_five, extEndemicEquilibrium_five_def,
      Pi.zero_apply]
    field_simp; ring

/-- Every component of `extEndemicEquilibrium` is strictly positive if and only if
`1 < extBasicReproductionNumber r`. -/
theorem extEndemicEquilibrium_pos_iff (r : ExtEpidemicRates) :
    (∀ i : Fin 6, 0 < extEndemicEquilibrium r i) ↔ 1 < extBasicReproductionNumber r := by
  have hs_pos := extEndemicEquilibrium_zero_pos r
  have hs_eq := extEndemicEquilibrium_zero_eq r
  have hR := extBasicReproductionNumber_pos r
  have hη₁ := r.η₁_pos
  have hmul : r.η₁ * extEndemicEquilibrium r 0 = r.Λ / extBasicReproductionNumber r := by
    rw [hs_eq]; have := hη₁.ne'; have := hR.ne'; field_simp
  have hc_iff : 0 < extEndemicEquilibrium r 1 ↔ 1 < extBasicReproductionNumber r := by
    rw [extEndemicEquilibrium_one_def, div_pos_iff_of_pos_right (mul_pos r.β_pos hs_pos),
      sub_pos, hmul, div_lt_iff₀ hR]
    constructor <;> intro h <;> nlinarith [r.Λ_pos]
  constructor
  · exact fun h ↦ hc_iff.mp (h 1)
  · intro hR1 i
    have hc_pos : 0 < extEndemicEquilibrium r 1 := hc_iff.mpr hR1
    have huc_pos : 0 < extEndemicEquilibrium r 2 := by
      rw [extEndemicEquilibrium_two_def]
      exact div_pos (mul_pos r.μ₁_pos hc_pos) (by linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos])
    have hh_pos : 0 < extEndemicEquilibrium r 3 := by
      rw [extEndemicEquilibrium_three_def]
      exact div_pos (mul_pos (mul_pos r.σ_pos (by linarith [r.κ₂_pos, r.η₆_pos, r.γ₄_pos])) hc_pos)
        (extHeroinDet_pos r)
    have huh_pos : 0 < extEndemicEquilibrium r 4 := by
      rw [extEndemicEquilibrium_four_def]
      exact div_pos (mul_pos r.κ₁_pos hh_pos) (by linarith [r.κ₂_pos, r.η₆_pos, r.γ₄_pos])
    have hr_pos : 0 < extEndemicEquilibrium r 5 := by
      rw [extEndemicEquilibrium_five_def]
      have h1 := r.γ₁_pos; have h2 := r.γ₂_pos; have h3 := r.γ₃_pos
      have h4 := r.γ₄_pos; have h5 := r.η₄_pos
      positivity
    fin_cases i
    · exact hs_pos
    · exact hc_pos
    · exact huc_pos
    · exact hh_pos
    · exact huh_pos
    · exact hr_pos

/-- Strong solution predicate for the extended 6-compartment SCHR PDE system on `[0, b] × 𝒰`
with initial datum `ϑ₀ ∈ (H²(𝒰))^6`. -/
def IsStrongExtSCHRSolution (r : ExtEpidemicRates)
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (b : ℝ)
    (ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2)
    (U_sp : Fin 6 → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
    (U_tm : Fin 6 → BochnerW1p b 2 (SpatialL2 𝒰))
    (u : Fin 6 → ℝ → W1p volume 𝒰 2)
    (u_cyl v_dt : Fin 6 → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)) : Prop :=
  IsStrongReactionDiffusionSolution 𝒰 b 6 r.d (extSchrReaction r)
    (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) U_sp U_tm u u_cyl v_dt

@[simp]
theorem isStrongExtSCHRSolution_iff {r : ExtEpidemicRates}
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b : ℝ}
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2}
    {U_sp : Fin 6 → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm : Fin 6 → BochnerW1p b 2 (SpatialL2 𝒰)}
    {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    {u_cyl v_dt : Fin 6 → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)} :
    IsStrongExtSCHRSolution r 𝒰 b ϑ₀ U_sp U_tm u u_cyl v_dt ↔
      IsStrongReactionDiffusionSolution 𝒰 b 6 r.d (extSchrReaction r)
        (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) U_sp U_tm u u_cyl v_dt := by
  exact Iff.rfl

/-- Global-in-time strong trajectory on `[0, ∞)` for the extended 6-compartment PDE system. -/
def IsGlobalStrongExtSCHRSolution (r : ExtEpidemicRates)
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2)
    (u : Fin 6 → ℝ → W1p volume 𝒰 2) : Prop :=
  IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
    (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u

@[simp]
theorem isGlobalStrongExtSCHRSolution_iff {r : ExtEpidemicRates}
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2}
    {u : Fin 6 → ℝ → W1p volume 𝒰 2} :
    IsGlobalStrongExtSCHRSolution r 𝒰 ϑ₀ u ↔
      IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
        (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u := by
  exact Iff.rfl

/-! ### Numerical benchmark parameter sets (Table 4, Section 8) -/

/-- Subcritical (`R₀ < 1`) numerical parameter set for the extended 6-compartment model
(Tables 3 and 4). -/
def table4SubcriticalRates : ExtEpidemicRates where
  toEpidemicRates := table3SubcriticalRates
  η₅ := 0.01
  η₆ := 0.01
  γ₃ := 0.03
  γ₄ := 0.03
  μ₁ := 0.05
  μ₂ := 0.05
  κ₁ := 0.01
  κ₂ := 0.01
  η₅_pos := by norm_num
  η₆_pos := by norm_num
  γ₃_pos := by norm_num
  γ₄_pos := by norm_num
  μ₁_pos := by norm_num
  μ₂_pos := by norm_num
  κ₁_pos := by norm_num
  κ₂_pos := by norm_num

/-- Endemic (`R₀ > 1`) numerical parameter set for the extended 6-compartment model
(Tables 3 and 4). -/
def table4EndemicRates : ExtEpidemicRates where
  toEpidemicRates := table3EndemicRates
  η₅ := 0.01
  η₆ := 0.01
  γ₃ := 0.03
  γ₄ := 0.03
  μ₁ := 0.01
  μ₂ := 0.01
  κ₁ := 0.01
  κ₂ := 0.01
  η₅_pos := by norm_num
  η₆_pos := by norm_num
  γ₃_pos := by norm_num
  γ₄_pos := by norm_num
  μ₁_pos := by norm_num
  μ₂_pos := by norm_num
  κ₁_pos := by norm_num
  κ₂_pos := by norm_num

/-- Concrete extended parameter set lying in the relapse-feedback gap
`extPaperR0 < 1 < extBasicReproductionNumber`. -/
def extGapCounterexampleRates : ExtEpidemicRates where
  Λ := 2.15
  β := 0.002
  d := 0.1
  σ := 0.01
  γ₁ := 0.01
  γ₂ := 0.01
  η₁ := 0.04
  η₂ := 0.01
  η₃ := 0.01
  η₄ := 0.01
  η₅ := 0.01
  η₆ := 0.01
  γ₃ := 0.01
  γ₄ := 0.01
  μ₁ := 0.1
  μ₂ := 0.1
  κ₁ := 0.01
  κ₂ := 0.01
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
  η₅_pos := by norm_num
  η₆_pos := by norm_num
  γ₃_pos := by norm_num
  γ₄_pos := by norm_num
  μ₁_pos := by norm_num
  μ₂_pos := by norm_num
  κ₁_pos := by norm_num
  κ₂_pos := by norm_num

@[simp]
theorem table4SubcriticalRates_toEpidemicRates :
    table4SubcriticalRates.toEpidemicRates = table3SubcriticalRates := by rfl
@[simp] theorem table4SubcriticalRates_η₅ : table4SubcriticalRates.η₅ = 0.01 := by rfl
@[simp] theorem table4SubcriticalRates_η₆ : table4SubcriticalRates.η₆ = 0.01 := by rfl
@[simp] theorem table4SubcriticalRates_γ₃ : table4SubcriticalRates.γ₃ = 0.03 := by rfl
@[simp] theorem table4SubcriticalRates_γ₄ : table4SubcriticalRates.γ₄ = 0.03 := by rfl
@[simp] theorem table4SubcriticalRates_μ₁ : table4SubcriticalRates.μ₁ = 0.05 := by rfl
@[simp] theorem table4SubcriticalRates_μ₂ : table4SubcriticalRates.μ₂ = 0.05 := by rfl
@[simp] theorem table4SubcriticalRates_κ₁ : table4SubcriticalRates.κ₁ = 0.01 := by rfl
@[simp] theorem table4SubcriticalRates_κ₂ : table4SubcriticalRates.κ₂ = 0.01 := by rfl

@[simp]
theorem table4EndemicRates_toEpidemicRates :
    table4EndemicRates.toEpidemicRates = table3EndemicRates := by rfl
@[simp] theorem table4EndemicRates_η₅ : table4EndemicRates.η₅ = 0.01 := by rfl
@[simp] theorem table4EndemicRates_η₆ : table4EndemicRates.η₆ = 0.01 := by rfl
@[simp] theorem table4EndemicRates_γ₃ : table4EndemicRates.γ₃ = 0.03 := by rfl
@[simp] theorem table4EndemicRates_γ₄ : table4EndemicRates.γ₄ = 0.03 := by rfl
@[simp] theorem table4EndemicRates_μ₁ : table4EndemicRates.μ₁ = 0.01 := by rfl
@[simp] theorem table4EndemicRates_μ₂ : table4EndemicRates.μ₂ = 0.01 := by rfl
@[simp] theorem table4EndemicRates_κ₁ : table4EndemicRates.κ₁ = 0.01 := by rfl
@[simp] theorem table4EndemicRates_κ₂ : table4EndemicRates.κ₂ = 0.01 := by rfl

@[simp] theorem extGapCounterexampleRates_Λ : extGapCounterexampleRates.Λ = 2.15 := by rfl
@[simp] theorem extGapCounterexampleRates_β : extGapCounterexampleRates.β = 0.002 := by rfl
@[simp] theorem extGapCounterexampleRates_d : extGapCounterexampleRates.d = 0.1 := by rfl
@[simp] theorem extGapCounterexampleRates_σ : extGapCounterexampleRates.σ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_γ₁ : extGapCounterexampleRates.γ₁ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_γ₂ : extGapCounterexampleRates.γ₂ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_η₁ : extGapCounterexampleRates.η₁ = 0.04 := by rfl
@[simp] theorem extGapCounterexampleRates_η₂ : extGapCounterexampleRates.η₂ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_η₃ : extGapCounterexampleRates.η₃ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_η₄ : extGapCounterexampleRates.η₄ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_η₅ : extGapCounterexampleRates.η₅ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_η₆ : extGapCounterexampleRates.η₆ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_γ₃ : extGapCounterexampleRates.γ₃ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_γ₄ : extGapCounterexampleRates.γ₄ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_μ₁ : extGapCounterexampleRates.μ₁ = 0.1 := by rfl
@[simp] theorem extGapCounterexampleRates_μ₂ : extGapCounterexampleRates.μ₂ = 0.1 := by rfl
@[simp] theorem extGapCounterexampleRates_κ₁ : extGapCounterexampleRates.κ₁ = 0.01 := by rfl
@[simp] theorem extGapCounterexampleRates_κ₂ : extGapCounterexampleRates.κ₂ = 0.01 := by rfl

/-- Both `extPaperR0` and `extBasicReproductionNumber` lie strictly below `1` on Table 4's
subcritical parameters. -/
theorem extBasicReproductionNumber_table4Subcritical :
    extPaperR0 table4SubcriticalRates < 1 ∧
      extBasicReproductionNumber table4SubcriticalRates < 1 := by
  rw [extPaperR0_def, extBasicReproductionNumber_def]
  simp [table4SubcriticalRates]
  norm_num

/-- Both `extPaperR0` and `extBasicReproductionNumber` strictly exceed `1` on Table 4's
endemic parameters. -/
theorem extBasicReproductionNumber_table4Endemic :
    1 < extPaperR0 table4EndemicRates ∧
      1 < extBasicReproductionNumber table4EndemicRates := by
  rw [extPaperR0_def, extBasicReproductionNumber_def]
  simp [table4EndemicRates]
  norm_num

/-- Exact values `extPaperR0 = 43 / 52 < 1 < 129 / 56 = extBasicReproductionNumber` on
`extGapCounterexampleRates`. -/
theorem extGapCounterexampleRates_values :
    extPaperR0 extGapCounterexampleRates = 43 / 52 ∧
      extPaperR0 extGapCounterexampleRates < 1 ∧
      extBasicReproductionNumber extGapCounterexampleRates = 129 / 56 ∧
      1 < extBasicReproductionNumber extGapCounterexampleRates := by
  rw [extPaperR0_def, extBasicReproductionNumber_def]
  simp [extGapCounterexampleRates]
  norm_num

end Papers.arxiv_2405_15532
