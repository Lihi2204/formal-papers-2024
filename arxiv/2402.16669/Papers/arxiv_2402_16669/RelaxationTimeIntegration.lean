module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Lampert, Hendrik Ranocha,
   "Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave
   Equations", arXiv:2402.16669, https://arxiv.org/abs/2402.16669, DOI:
   https://doi.org/10.1007/s44207-025-00006-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RelaxationRungeKutta
public import Papers.arxiv_2402_16669.BbmBbmSemidiscrete
public import Papers.arxiv_2402_16669.SvaerdKalischSemidiscrete

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relaxation Runge-Kutta Time Integration and Well-Balanced Benchmarks

Formalization of Subsection 3.4 (`\label{sect:time-integration}`, lines 891–912) and the
discontinuous-bathymetry well-balanced verification in Subsection 4.3 (lines 1065–1081) of
Joshua Lampert and Hendrik Ranocha, *Structure-Preserving Numerical Methods for Two Nonlinear
Systems of Dispersive Wave Equations* (`arXiv:2402.16669`, DOI `10.1007/s44207-025-00006-3`),
together with a concrete $N = 3$ periodic SBP joint non-vacuity witness, under standard Lean
axioms.

## Main declarations

- **Semidiscrete ODE vector fields and linear invariant functionals**:
  `bbmBbmPeriodicField`, `bbmBbmReflectingField`, `skPrimitivePeriodicField`,
  `skUpwindEllipticMatrix`, `skPrimitiveUpwindPeriodicRhsMomentum`,
  `skPrimitiveUpwindPeriodicField`, `discreteMassLinearMap`, `discreteVelocityLinearMap`,
  `bbmBbmEnergyProd`, `skModifiedEntropyProd`.
- **Fully-discrete RRK structure-preservation theorems**:
  `bbmBbmPeriodic_rrkRollout_conserves_mass_and_velocity`,
  `bbmBbmPeriodic_rrkRollout_well_balanced`, `bbmBbmPeriodic_rkEntropyChange_eq_zero`,
  `bbmBbmPeriodic_rrkRollout_conserves_energy`,
  `bbmBbmReflecting_rrkRollout_conserves_mass_and_energy`,
  `skPrimitivePeriodic_rrkRollout_conserves_mass_and_well_balanced`,
  `skPrimitivePeriodic_rkEntropyChange_eq_zero`,
  `skPrimitivePeriodic_rrkRollout_conserves_modified_entropy`,
  `skPrimitiveUpwindPeriodic_rkEntropyChange_nonpos`,
  `skPrimitivePeriodic_rrkRollout_dissipates_modified_entropy`.
- **Well-balanced benchmark (Subsection 4.3)**:
  `lakeAtRestTestBathymetry`, `lakeAtRestTestBathymetry_jump_and_bound`,
  `well_balanced_discontinuous_bathymetry_exact`.
- **Concrete $N = 3$ periodic SBP non-vacuity witness**:
  `n3_periodic_sbp_joint_witness`.

## Source correspondence

- `dispersive_SWE.tex`: Subsection 3.4
  (`\label{sect:time-integration}`, lines 891–912) and Subsection 4.3 (lines 1065–1081).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_16669

open NumericalAnalysis NumericalAnalysis.SummationByParts
open scoped Matrix

noncomputable section

/-! ### Semidiscrete ODE Vector Fields and Linear Invariant Functionals -/

section VectorFields

/-- Semidiscrete ODE vector field `(η_t, v_t)` on `(Fin N → ℝ) × (Fin N → ℝ)` for the central
periodic BBM-BBM semidiscretization `\eqref{eq:semi-BBM-BBM1}`--`\eqref{eq:semi-BBM-BBM2}`. -/
@[expose] def bbmBbmPeriodicField {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (D : Fin N → ℝ) (u : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (bbmBbmPeriodicRhsEta D₁ D u.1 u.2, bbmBbmPeriodicRhsV g D₁ D₂ D u.1 u.2)

theorem bbmBbmPeriodicField_def {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (D : Fin N → ℝ) :
    bbmBbmPeriodicField g D₁ D₂ D =
      fun u ↦ (bbmBbmPeriodicRhsEta D₁ D u.1 u.2, bbmBbmPeriodicRhsV g D₁ D₂ D u.1 u.2) := rfl

@[simp, grind =]
theorem bbmBbmPeriodicField_apply {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (D : Fin N → ℝ) (u : (Fin N → ℝ) × (Fin N → ℝ)) :
    bbmBbmPeriodicField g D₁ D₂ D u =
      (bbmBbmPeriodicRhsEta D₁ D u.1 u.2, bbmBbmPeriodicRhsV g D₁ D₂ D u.1 u.2) := rfl

/-- Semidiscrete ODE vector field `(η_t, v_t)` on `(Fin N → ℝ) × (Fin N → ℝ)` for the reflecting
boundary BBM-BBM semidiscretization `\eqref{eq:semi-BBM-BBM-reflecting1}`--
`\eqref{eq:semi-BBM-BBM-reflecting2}`. -/
@[expose] def bbmBbmReflectingField {N : ℕ} (g : ℝ) (D₁ D₂D : Matrix (Fin N) (Fin N) ℝ)
    (D : Fin N → ℝ) (u : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (bbmBbmReflectingRhsEta D₁ D u.1 u.2, bbmBbmReflectingRhsV g D₁ D₂D D u.1 u.2)

theorem bbmBbmReflectingField_def {N : ℕ} (g : ℝ) (D₁ D₂D : Matrix (Fin N) (Fin N) ℝ)
    (D : Fin N → ℝ) :
    bbmBbmReflectingField g D₁ D₂D D =
      fun u ↦ (bbmBbmReflectingRhsEta D₁ D u.1 u.2, bbmBbmReflectingRhsV g D₁ D₂D D u.1 u.2) := rfl

@[simp, grind =]
theorem bbmBbmReflectingField_apply {N : ℕ} (g : ℝ) (D₁ D₂D : Matrix (Fin N) (Fin N) ℝ)
    (D : Fin N → ℝ) (u : (Fin N → ℝ) × (Fin N → ℝ)) :
    bbmBbmReflectingField g D₁ D₂D D u =
      (bbmBbmReflectingRhsEta D₁ D u.1 u.2, bbmBbmReflectingRhsV g D₁ D₂D D u.1 u.2) := rfl

/-- Primitive-variable semidiscrete ODE vector field `(h_t, v_t)` on `(Fin N → ℝ) × (Fin N → ℝ)`
for the central periodic Svärd-Kalisch semidiscretization. -/
@[expose] def skPrimitivePeriodicField {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat : Fin N → ℝ) (u : (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  (skPeriodicRhsH D₁ b αhat u.1 u.2,
    (skEllipticMatrix D₁ u.1 βhat)⁻¹ *ᵥ
      skPrimitivePeriodicRhsMomentum g D₁ D₂ b αhat γhat u.1 u.2)

theorem skPrimitivePeriodicField_def {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat : Fin N → ℝ) :
    skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat = fun u ↦
      (skPeriodicRhsH D₁ b αhat u.1 u.2,
        (skEllipticMatrix D₁ u.1 βhat)⁻¹ *ᵥ
          skPrimitivePeriodicRhsMomentum g D₁ D₂ b αhat γhat u.1 u.2) := rfl

@[simp, grind =]
theorem skPrimitivePeriodicField_apply {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat : Fin N → ℝ) (u : (Fin N → ℝ) × (Fin N → ℝ)) :
    skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat u =
      (skPeriodicRhsH D₁ b αhat u.1 u.2,
        (skEllipticMatrix D₁ u.1 βhat)⁻¹ *ᵥ
          skPrimitivePeriodicRhsMomentum g D₁ D₂ b αhat γhat u.1 u.2) := rfl

/-- Elliptic operator $E_{\mathrm{up}} = \mathrm{diag}(\mathbf{h}) -
D_{1,+} \mathrm{diag}(\hat{\boldsymbol{\beta}}) D_{1,-}$ for the upwind periodic
Svärd-Kalisch primitive-variable system. -/
@[expose] def skUpwindEllipticMatrix {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (h βhat : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal h - D₁p * Matrix.diagonal βhat * D₁m

theorem skUpwindEllipticMatrix_def {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (h βhat : Fin N → ℝ) :
    skUpwindEllipticMatrix D₁p D₁m h βhat =
      Matrix.diagonal h - D₁p * Matrix.diagonal βhat * D₁m := rfl

@[simp, grind =]
theorem skUpwindEllipticMatrix_apply {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (h βhat : Fin N → ℝ) (i j : Fin N) :
    skUpwindEllipticMatrix D₁p D₁m h βhat i j =
      Matrix.diagonal h i j - (D₁p * Matrix.diagonal βhat * D₁m) i j := rfl

theorem skUpwindEllipticMatrix_mulVec {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (h βhat u : Fin N → ℝ) :
    skUpwindEllipticMatrix D₁p D₁m h βhat *ᵥ u =
      hadamardMul h u - D₁p *ᵥ hadamardMul βhat (D₁m *ᵥ u) := by
  rw [skUpwindEllipticMatrix_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  · ext i; simp [Matrix.mulVec_diagonal, hadamardMul_apply]
  · congr 1; ext i; simp [Matrix.mulVec_diagonal, hadamardMul_apply]

/-- Upwind primitive-variable velocity right-hand side prior to applying $E_{\mathrm{up}}^{-1}$. -/
@[expose] def skPrimitiveUpwindPeriodicRhsMomentum {N : ℕ} (g : ℝ)
    (D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (b αhat γhat h v : Fin N → ℝ) : Fin N → ℝ :=
  let y := skAlphaAuxUpwind D₁p D₁m b αhat h;
  -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
      hadamardMul (hadamardMul h v) (D₁ *ᵥ v) - hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
    g • hadamardMul h (D₁ *ᵥ (h + b)) +
    (1 / 2 : ℝ) • (D₁m *ᵥ hadamardMul v y - hadamardMul v (D₁m *ᵥ y) + hadamardMul y (D₁p *ᵥ v)) +
    (1 / 2 : ℝ) • (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) +
    (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v))

theorem skPrimitiveUpwindPeriodicRhsMomentum_def {N : ℕ} (g : ℝ)
    (D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (b αhat γhat h v : Fin N → ℝ) :
    skPrimitiveUpwindPeriodicRhsMomentum g D₁ D₂ D₁p D₁m b αhat γhat h v =
      let y := skAlphaAuxUpwind D₁p D₁m b αhat h;
      -((1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul h (hadamardSq v) +
          hadamardMul (hadamardMul h v) (D₁ *ᵥ v) - hadamardMul v (D₁ *ᵥ hadamardMul h v))) -
        g • hadamardMul h (D₁ *ᵥ (h + b)) +
        (1 / 2 : ℝ) •
          (D₁m *ᵥ hadamardMul v y - hadamardMul v (D₁m *ᵥ y) + hadamardMul y (D₁p *ᵥ v)) +
        (1 / 2 : ℝ) • (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) +
        (1 / 2 : ℝ) • (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v)) := rfl

@[simp, grind =]
theorem skPrimitiveUpwindPeriodicRhsMomentum_apply {N : ℕ} (g : ℝ)
    (D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (b αhat γhat h v : Fin N → ℝ) (i : Fin N) :
    skPrimitiveUpwindPeriodicRhsMomentum g D₁ D₂ D₁p D₁m b αhat γhat h v i =
      -((1 / 2 : ℝ) * ((D₁ *ᵥ hadamardMul h (hadamardSq v)) i +
          h i * v i * (D₁ *ᵥ v) i - v i * (D₁ *ᵥ hadamardMul h v) i)) -
        g * (h i * (D₁ *ᵥ (h + b)) i) +
        (1 / 2 : ℝ) * ((D₁m *ᵥ hadamardMul v (skAlphaAuxUpwind D₁p D₁m b αhat h)) i -
          v i * (D₁m *ᵥ skAlphaAuxUpwind D₁p D₁m b αhat h) i +
          skAlphaAuxUpwind D₁p D₁m b αhat h i * (D₁p *ᵥ v) i) +
        (1 / 2 : ℝ) * (D₂ *ᵥ hadamardMul γhat (D₁ *ᵥ v)) i +
        (1 / 2 : ℝ) * (D₁ *ᵥ hadamardMul γhat (D₂ *ᵥ v)) i := rfl

/-- Primitive-variable semidiscrete ODE vector field `(h_t, v_t)` on `(Fin N → ℝ) × (Fin N → ℝ)`
for the upwind periodic Svärd-Kalisch semidiscretization
`\eqref{eq:semi-up-SK1}`--`\eqref{eq:semi-up-SK2}`. -/
@[expose] def skPrimitiveUpwindPeriodicField {N : ℕ} (g : ℝ)
    (D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (b αhat βhat γhat : Fin N → ℝ)
    (u : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (skUpwindRhsH D₁ D₁p D₁m b αhat u.1 u.2,
    (skUpwindEllipticMatrix D₁p D₁m u.1 βhat)⁻¹ *ᵥ
      skPrimitiveUpwindPeriodicRhsMomentum g D₁ D₂ D₁p D₁m b αhat γhat u.1 u.2)

theorem skPrimitiveUpwindPeriodicField_def {N : ℕ} (g : ℝ)
    (D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (b αhat βhat γhat : Fin N → ℝ) :
    skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat = fun u ↦
      (skUpwindRhsH D₁ D₁p D₁m b αhat u.1 u.2,
        (skUpwindEllipticMatrix D₁p D₁m u.1 βhat)⁻¹ *ᵥ
          skPrimitiveUpwindPeriodicRhsMomentum g D₁ D₂ D₁p D₁m b αhat γhat u.1 u.2) := rfl

@[simp, grind =]
theorem skPrimitiveUpwindPeriodicField_apply {N : ℕ} (g : ℝ)
    (D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (b αhat βhat γhat : Fin N → ℝ)
    (u : (Fin N → ℝ) × (Fin N → ℝ)) :
    skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat u =
      (skUpwindRhsH D₁ D₁p D₁m b αhat u.1 u.2,
        (skUpwindEllipticMatrix D₁p D₁m u.1 βhat)⁻¹ *ᵥ
          skPrimitiveUpwindPeriodicRhsMomentum g D₁ D₂ D₁p D₁m b αhat γhat u.1 u.2) := rfl

/-- `ℝ`-linear functional `(η, v) ↦ discreteTotalMass M η` on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
@[expose] def discreteMassLinearMap {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] ℝ where
  toFun u := discreteTotalMass M u.1
  map_add' u₁ u₂ := by
    simp only [Prod.fst_add, discreteTotalMass_apply, massInner_add_right]
  map_smul' c u := by
    simp only [Prod.smul_fst, discreteTotalMass_apply, massInner_smul_right, RingHom.id_apply,
      smul_eq_mul]

theorem discreteMassLinearMap_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (discreteMassLinearMap M : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ) =
      fun u ↦ discreteTotalMass M u.1 := rfl

@[simp, grind =]
theorem discreteMassLinearMap_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : (Fin N → ℝ) × (Fin N → ℝ)) :
    discreteMassLinearMap M u = discreteTotalMass M u.1 := rfl

/-- `ℝ`-linear functional `(η, v) ↦ discreteTotalVelocity M v` on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
@[expose] def discreteVelocityLinearMap {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] ℝ where
  toFun u := discreteTotalVelocity M u.2
  map_add' u₁ u₂ := by
    simp only [Prod.snd_add, discreteTotalVelocity_apply, massInner_add_right]
  map_smul' c u := by
    simp only [Prod.smul_snd, discreteTotalVelocity_apply, massInner_smul_right, RingHom.id_apply,
      smul_eq_mul]

theorem discreteVelocityLinearMap_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (discreteVelocityLinearMap M : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ) =
      fun u ↦ discreteTotalVelocity M u.2 := rfl

@[simp, grind =]
theorem discreteVelocityLinearMap_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : (Fin N → ℝ) × (Fin N → ℝ)) :
    discreteVelocityLinearMap M u = discreteTotalVelocity M u.2 := rfl

/-- Fréchet directional derivative $d\mathcal{E}(\mathbf{u})[\mathbf{du}]$ of the discrete
shallow-water total energy at $\mathbf{u} = (\bm{\eta}, \mathbf{v})$. -/
@[expose] def bbmBbmEnergyProd {N : ℕ} (g : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (D : Fin N → ℝ)
    (u du : (Fin N → ℝ) × (Fin N → ℝ)) : ℝ :=
  massInner M du.1 (fun i ↦ g * u.1 i + (1 / 2 : ℝ) * (u.2 i) ^ 2) +
    massInner M du.2 (hadamardMul (u.1 + D) u.2)

theorem bbmBbmEnergyProd_def {N : ℕ} (g : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (D : Fin N → ℝ) :
    bbmBbmEnergyProd g M D = fun u du ↦
      massInner M du.1 (fun i ↦ g * u.1 i + (1 / 2 : ℝ) * (u.2 i) ^ 2) +
        massInner M du.2 (hadamardMul (u.1 + D) u.2) := rfl

@[simp, grind =]
theorem bbmBbmEnergyProd_apply {N : ℕ} (g : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (D : Fin N → ℝ)
    (u du : (Fin N → ℝ) × (Fin N → ℝ)) :
    bbmBbmEnergyProd g M D u du =
      massInner M du.1 (fun i ↦ g * u.1 i + (1 / 2 : ℝ) * (u.2 i) ^ 2) +
        massInner M du.2 (hadamardMul (u.1 + D) u.2) := rfl

/-- Fréchet directional derivative $d\hat{\mathcal{E}}(\mathbf{u})[\mathbf{du}]$ of the discrete
total modified entropy at $\mathbf{u} = (\mathbf{h}, \mathbf{v})$. -/
@[expose] def skModifiedEntropyProd {N : ℕ} (g : ℝ) (M D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat : Fin N → ℝ) (u du : (Fin N → ℝ) × (Fin N → ℝ)) : ℝ :=
  massInner M du.1 (fun i ↦ g * (u.1 i + b i) - (1 / 2 : ℝ) * (u.2 i) ^ 2) +
    massInner M (hadamardMul du.1 u.2 + hadamardMul u.1 du.2) u.2 +
    massInner M (hadamardMul βhat (D₁ *ᵥ u.2)) (D₁ *ᵥ du.2)

theorem skModifiedEntropyProd_def {N : ℕ} (g : ℝ) (M D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat : Fin N → ℝ) :
    skModifiedEntropyProd g M D₁ b βhat = fun u du ↦
      massInner M du.1 (fun i ↦ g * (u.1 i + b i) - (1 / 2 : ℝ) * (u.2 i) ^ 2) +
        massInner M (hadamardMul du.1 u.2 + hadamardMul u.1 du.2) u.2 +
        massInner M (hadamardMul βhat (D₁ *ᵥ u.2)) (D₁ *ᵥ du.2) := rfl

@[simp, grind =]
theorem skModifiedEntropyProd_apply {N : ℕ} (g : ℝ) (M D₁ : Matrix (Fin N) (Fin N) ℝ)
    (b βhat : Fin N → ℝ) (u du : (Fin N → ℝ) × (Fin N → ℝ)) :
    skModifiedEntropyProd g M D₁ b βhat u du =
      massInner M du.1 (fun i ↦ g * (u.1 i + b i) - (1 / 2 : ℝ) * (u.2 i) ^ 2) +
        massInner M (hadamardMul du.1 u.2 + hadamardMul u.1 du.2) u.2 +
        massInner M (hadamardMul βhat (D₁ *ᵥ u.2)) (D₁ *ᵥ du.2) := rfl

end VectorFields

/-! ### Private Helpers for Reflecting Subspace Invariance and Upwind Primitive Equivalence -/

section Helpers

private theorem rrkRollout_conserves_general {N s : ℕ} (T : ButcherTableau s)
    (J : (Fin N → ℝ) × (Fin N → ℝ) → ℝ)
    (f : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ))
    (dt γ : ℕ → ℝ) (u₀ : (Fin N → ℝ) × (Fin N → ℝ))
    (hcons : ∀ k, IsConservativeRelaxation J (rrkRollout T f dt γ u₀ k)
      (T.explicitStep f (dt k) (rrkRollout T f dt γ u₀ k)) (γ k)) (n : ℕ) :
    J (rrkRollout T f dt γ u₀ n) = J u₀ :=
  invariant_rrkRollout_eq T J hcons n

private theorem rkEntropyChange_eq_zero_general {N s : ℕ} (T : ButcherTableau s)
    (dJ : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ) → ℝ)
    (f : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ))
    (hdJ : ∀ y : (Fin N → ℝ) × (Fin N → ℝ), dJ y (f y) = 0)
    (h : ℝ) (y₀ : (Fin N → ℝ) × (Fin N → ℝ)) :
    T.rkEntropyChange dJ f h y₀ = 0 :=
  T.rkEntropyChange_eq_zero hdJ h y₀

private theorem explicitStages_snd_interiorProj {N s : ℕ} (T : ButcherTableau s)
    {f : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ)}
    (hf : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      interiorProjMat N *ᵥ u.2 = u.2 → interiorProjMat N *ᵥ (f u).2 = (f u).2)
    (dt : ℝ) {u₀ : (Fin N → ℝ) × (Fin N → ℝ)} (hu₀ : interiorProjMat N *ᵥ u₀.2 = u₀.2)
    (i : Fin s) :
    interiorProjMat N *ᵥ (T.explicitStages f dt u₀ i).2 = (T.explicitStages f dt u₀ i).2 := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      interiorProjMat N *ᵥ (T.explicitStages f dt u₀ m).2 = (T.explicitStages f dt u₀ m).2 from
    hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [ButcherTableau.explicitStages_apply]
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Matrix.mulVec_add, hu₀,
      Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < m.1
    · simp only [hj, ↓reduceIte, Prod.smul_snd, Matrix.mulVec_smul]
      rw [hf _ (ih j.1 (hm ▸ hj) j rfl)]
    · simp only [hj, ↓reduceIte, Prod.snd_zero, Matrix.mulVec_zero]

private theorem explicitStep_snd_interiorProj {N s : ℕ} (T : ButcherTableau s)
    {f : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ)}
    (hf : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      interiorProjMat N *ᵥ u.2 = u.2 → interiorProjMat N *ᵥ (f u).2 = (f u).2)
    (dt : ℝ) {u₀ : (Fin N → ℝ) × (Fin N → ℝ)} (hu₀ : interiorProjMat N *ᵥ u₀.2 = u₀.2) :
    interiorProjMat N *ᵥ (T.explicitStep f dt u₀).2 = (T.explicitStep f dt u₀).2 := by
  rw [ButcherTableau.explicitStep_apply, ButcherTableau.stageOut_apply]
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Matrix.mulVec_add, hu₀,
    Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf _ (explicitStages_snd_interiorProj T hf dt hu₀ i)]

private theorem rrkRollout_snd_interiorProj {N s : ℕ} (T : ButcherTableau s)
    {f : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ)}
    (hf : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      interiorProjMat N *ᵥ u.2 = u.2 → interiorProjMat N *ᵥ (f u).2 = (f u).2)
    (dt γ : ℕ → ℝ) {u₀ : (Fin N → ℝ) × (Fin N → ℝ)} (hu₀ : interiorProjMat N *ᵥ u₀.2 = u₀.2)
    (n : ℕ) :
    interiorProjMat N *ᵥ (rrkRollout T f dt γ u₀ n).2 = (rrkRollout T f dt γ u₀ n).2 := by
  induction n with
  | zero => exact hu₀
  | succ m ih =>
    rw [rrkRollout_succ, rrkStep_apply, relaxationStep_apply]
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_sub, ih]
    rw [explicitStep_snd_interiorProj T hf (dt m) ih]

private theorem rrkRollout_conserves_linear_on_interiorProj {N s : ℕ} (T : ButcherTableau s)
    (L : ((Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] ℝ)
    {f : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ)}
    (hf_bnd : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      interiorProjMat N *ᵥ u.2 = u.2 → interiorProjMat N *ᵥ (f u).2 = (f u).2)
    (hfL : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      interiorProjMat N *ᵥ u.2 = u.2 → L (f u) = 0)
    (dt γ : ℕ → ℝ) {u₀ : (Fin N → ℝ) × (Fin N → ℝ)} (hu₀ : interiorProjMat N *ᵥ u₀.2 = u₀.2)
    (n : ℕ) :
    L (rrkRollout T f dt γ u₀ n) = L u₀ := by
  induction n with
  | zero => rw [rrkRollout_zero]
  | succ m ih =>
    have hm_bnd := rrkRollout_snd_interiorProj T hf_bnd dt γ hu₀ m
    have hstep : L (T.explicitStep f (dt m) (rrkRollout T f dt γ u₀ m)) =
        L (rrkRollout T f dt γ u₀ m) := by
      rw [ButcherTableau.explicitStep_apply]
      exact T.stageOut_preserves_linear L f (dt m) _ _ fun i ↦
        hfL _ (explicitStages_snd_interiorProj T hf_bnd (dt m) hm_bnd i)
    rw [rrkRollout_succ, rrkStep_apply, linear_relaxationStep L hstep (γ m), ih]

private theorem isSpdMatrix_mass_mul_skUpwindEllipticMatrix {N : ℕ}
    {m h βhat : Fin N → ℝ} {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hm : IsDiagPosWeights m)
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m))
    (hh : ∀ i, 0 < h i) (hβ : ∀ i, 0 ≤ βhat i) :
    IsSpdMatrix (Matrix.diagonal m * skUpwindEllipticMatrix D₁p D₁m h βhat) := by
  set M := Matrix.diagonal m
  have hM_symm : M.IsSymm := Matrix.isSymm_diagonal m
  have hDmT : D₁mᵀ * M = -(M * D₁p) := eq_neg_of_add_eq_zero_right hu.2.2.2.1
  have hDpT : D₁pᵀ * M = -(M * D₁m) := by
    have hT := congrArg Matrix.transpose hu.2.2.2.1
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM_symm.eq, Matrix.transpose_zero] at hT
    exact eq_neg_of_add_eq_zero_left hT
  have hsymm : (M * skUpwindEllipticMatrix D₁p D₁m h βhat).IsSymm := by
    rw [Matrix.IsSymm, skUpwindEllipticMatrix_def, Matrix.mul_sub, Matrix.transpose_sub,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
    congr 1
    calc (M * (D₁p * Matrix.diagonal βhat * D₁m))ᵀ
        = ((M * D₁p) * (Matrix.diagonal βhat * D₁m))ᵀ := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal βhat * D₁m)ᵀ * (M * D₁p)ᵀ := Matrix.transpose_mul _ _
      _ = (D₁mᵀ * Matrix.diagonal βhat) * (D₁pᵀ * M) := by
            rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_mul, hM_symm.eq]
      _ = (D₁mᵀ * Matrix.diagonal βhat) * (-(M * D₁m)) := by rw [hDpT]
      _ = -(D₁mᵀ * (Matrix.diagonal βhat * M) * D₁m) := by
            rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = -((D₁mᵀ * M) * Matrix.diagonal βhat * D₁m) := by
            have hcomm : Matrix.diagonal βhat * M = M * Matrix.diagonal βhat := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 1; ext i; exact mul_comm _ _
            rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = -((-(M * D₁p)) * Matrix.diagonal βhat * D₁m) := by rw [hDmT]
      _ = M * (D₁p * Matrix.diagonal βhat * D₁m) := by
            rw [Matrix.neg_mul, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
  refine ⟨hsymm, fun u hu_ne ↦ ?_⟩
  have hquad : massInner (M * skUpwindEllipticMatrix D₁p D₁m h βhat) u u =
      (∑ i : Fin N, m i * h i * (u i) ^ 2) +
        ∑ i : Fin N, m i * βhat i * ((D₁m *ᵥ u) i) ^ 2 := by
    rw [massInner_apply, ← Matrix.mulVec_mulVec, skUpwindEllipticMatrix_mulVec, Matrix.mulVec_sub,
      dotProduct_sub, ← massInner_def, ← massInner_def,
      massInner_symm hM_symm u (D₁p *ᵥ hadamardMul βhat (D₁m *ᵥ u)),
      hu.massInner_adjoint (hadamardMul βhat (D₁m *ᵥ u)) u, sub_neg_eq_add]
    dsimp only [M]
    simp only [massInner_apply, dotProduct, Matrix.mulVec_diagonal, hadamardMul_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, u i₀ ≠ 0 := Function.ne_iff.mp hu_ne
  have h1 : 0 < ∑ i : Fin N, m i * h i * (u i) ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have := hm i; have := hh i; positivity
    · have := hm i₀; have := hh i₀; positivity
  have h2 : 0 ≤ ∑ i : Fin N, m i * βhat i * ((D₁m *ᵥ u) i) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have := hm i; have := hβ i; positivity
  linarith

private theorem isUnit_skUpwindEllipticMatrix {N : ℕ}
    {m h βhat : Fin N → ℝ} {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hm : IsDiagPosWeights m)
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m))
    (hh : ∀ i, 0 < h i) (hβ : ∀ i, 0 ≤ βhat i) :
    IsUnit (skUpwindEllipticMatrix D₁p D₁m h βhat) := by
  have hME : IsUnit (Matrix.diagonal m * skUpwindEllipticMatrix D₁p D₁m h βhat) :=
    (isSpdMatrix_mass_mul_skUpwindEllipticMatrix hm hu hh hβ).isUnit
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, isUnit_iff_ne_zero, mul_ne_zero_iff] at hME
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hME.2)

private theorem sk_upwind_primitive_equivalence {N : ℕ} {g : ℝ}
    {b αhat βhat γhat h v ht Pt vt : Fin N → ℝ}
    {D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hE : IsUnit (skUpwindEllipticMatrix D₁p D₁m h βhat))
    (hht : ht = skUpwindRhsH D₁ D₁p D₁m b αhat h v)
    (hprod : Pt = hadamardMul ht v + hadamardMul h vt) :
    Pt = skUpwindRhsMomentum g D₁ D₂ D₁p D₁m b αhat βhat γhat h v vt ↔
      vt = (skUpwindEllipticMatrix D₁p D₁m h βhat)⁻¹ *ᵥ
        skPrimitiveUpwindPeriodicRhsMomentum g D₁ D₂ D₁p D₁m b αhat γhat h v := by
  have hlin : skUpwindEllipticMatrix D₁p D₁m h βhat *ᵥ vt =
      skPrimitiveUpwindPeriodicRhsMomentum g D₁ D₂ D₁p D₁m b αhat γhat h v ↔
        Pt = skUpwindRhsMomentum g D₁ D₂ D₁p D₁m b αhat βhat γhat h v vt := by
    constructor <;> intro h <;> ext i <;> have hi := congrFun h i
    · simp only [skUpwindEllipticMatrix_mulVec, Pi.sub_apply, hadamardMul_apply,
        skPrimitiveUpwindPeriodicRhsMomentum_apply] at hi
      rw [hprod, hht]; simp only [Pi.add_apply, hadamardMul_apply, skUpwindRhsH_apply,
        skUpwindRhsMomentum_apply]; linarith
    · rw [hprod, hht] at hi; simp only [Pi.add_apply, hadamardMul_apply, skUpwindRhsH_apply,
        skUpwindRhsMomentum_apply] at hi
      simp only [skUpwindEllipticMatrix_mulVec, Pi.sub_apply, hadamardMul_apply,
        skPrimitiveUpwindPeriodicRhsMomentum_apply]; linarith
  rw [← hlin]
  have hdet : IsUnit (skUpwindEllipticMatrix D₁p D₁m h βhat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hE
  constructor
  · intro h; rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro h; rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end Helpers

/-! ### Relaxation Runge-Kutta Time Integration -/

section RelaxationTimeIntegration

/-- Unconditional conservation of discrete total mass $\mathcal{M}$ and discrete total velocity
$\mathcal{V}$ along any explicit RRK rollout of the central periodic BBM-BBM system. -/
theorem bbmBbmPeriodic_rrkRollout_conserves_mass_and_velocity {N s : ℕ} (T : ButcherTableau s)
    (g : ℝ) {m : Fin N → ℝ} (hm : IsDiagPosWeights m) {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (h₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m)) (D : Fin N → ℝ)
    (hUv : IsUnit (1 - (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag D)))
    (dt γ : ℕ → ℝ) (u₀ : (Fin N → ℝ) × (Fin N → ℝ)) (n : ℕ) :
    let u := rrkRollout T (bbmBbmPeriodicField g D₁ D₂ D) dt γ u₀ n
    discreteTotalMass (Matrix.diagonal m) u.1 = discreteTotalMass (Matrix.diagonal m) u₀.1 ∧
      discreteTotalVelocity (Matrix.diagonal m) u.2 =
        discreteTotalVelocity (Matrix.diagonal m) u₀.2 := by
  have hM : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      discreteMassLinearMap (Matrix.diagonal m) (bbmBbmPeriodicField g D₁ D₂ D u) = 0 :=
    fun u ↦ (semi_props_bbm_bbm_periodic g 0 hm h₁ h₂ D u.1 u.2 hUv).1.1
  have hV : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      discreteVelocityLinearMap (Matrix.diagonal m) (bbmBbmPeriodicField g D₁ D₂ D u) = 0 :=
    fun u ↦ (semi_props_bbm_bbm_periodic g 0 hm h₁ h₂ D u.1 u.2 hUv).1.2
  exact ⟨linear_rrkRollout_eq T (discreteMassLinearMap (Matrix.diagonal m)) _ hM dt γ u₀ n,
    linear_rrkRollout_eq T (discreteVelocityLinearMap (Matrix.diagonal m)) _ hV dt γ u₀ n⟩

/-- Exact preservation of any lake-at-rest equilibrium `(c • onesVec N, 0)` along any explicit RRK
rollout of the central periodic BBM-BBM system. -/
theorem bbmBbmPeriodic_rrkRollout_well_balanced {N s : ℕ} (T : ButcherTableau s) (g c : ℝ)
    {m : Fin N → ℝ} (hm : IsDiagPosWeights m) {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (h₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m)) (D : Fin N → ℝ)
    (hUv : IsUnit (1 - (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag D)))
    (dt γ : ℕ → ℝ) (n : ℕ) :
    rrkRollout T (bbmBbmPeriodicField g D₁ D₂ D) dt γ (c • onesVec N, 0) n =
      (c • onesVec N, 0) := by
  have h0 := (semi_props_bbm_bbm_periodic g c hm h₁ h₂ D 0 0 hUv).2.2
  have hfp : bbmBbmPeriodicField g D₁ D₂ D (c • onesVec N, 0) = (0, 0) := by
    rw [bbmBbmPeriodicField_apply, h0.1, h0.2]
  exact rrkRollout_eq_self_of_eq_zero T dt γ hfp n

/-- Vanishing of the stage-weighted Runge-Kutta energy production estimate for the wide-stencil
($D_2 = D_1^2$) central periodic BBM-BBM semidiscretization. -/
theorem bbmBbmPeriodic_rkEntropyChange_eq_zero {N s : ℕ} (T : ButcherTableau s) (g : ℝ)
    {m : Fin N → ℝ} (hm : IsDiagPosWeights m) {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (h₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m)) (hD₂ : D₂ = D₁ * D₁)
    (D : Fin N → ℝ) (hUv : IsUnit (1 - (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag D)))
    (h : ℝ) (u₀ : (Fin N → ℝ) × (Fin N → ℝ)) :
    T.rkEntropyChange (bbmBbmEnergyProd g (Matrix.diagonal m) D)
      (bbmBbmPeriodicField g D₁ D₂ D) h u₀ = 0 := by
  have hdJ : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      bbmBbmEnergyProd g (Matrix.diagonal m) D u (bbmBbmPeriodicField g D₁ D₂ D u) = 0 := by
    intro u
    rw [bbmBbmEnergyProd_apply, bbmBbmPeriodicField_apply]
    have hsemi := (semi_props_bbm_bbm_periodic g 0 hm h₁ h₂ D u.1 u.2 hUv).2.1 hD₂
    exact hsemi
  exact rkEntropyChange_eq_zero_general T (bbmBbmEnergyProd g (Matrix.diagonal m) D)
    (bbmBbmPeriodicField g D₁ D₂ D) hdJ h u₀

/-- Exact conservation of discrete total energy $\mathcal{E}$ along any conservatively relaxed
explicit RRK rollout of the central periodic BBM-BBM system. -/
theorem bbmBbmPeriodic_rrkRollout_conserves_energy {N s : ℕ} (T : ButcherTableau s) (g : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ) (D : Fin N → ℝ)
    (dt γ : ℕ → ℝ) (u₀ : (Fin N → ℝ) × (Fin N → ℝ))
    (hcons : ∀ k, IsConservativeRelaxation (fun u ↦ discreteTotalEnergy g M D u.1 u.2)
      (rrkRollout T (bbmBbmPeriodicField g D₁ D₂ D) dt γ u₀ k)
      (T.explicitStep (bbmBbmPeriodicField g D₁ D₂ D) (dt k)
        (rrkRollout T (bbmBbmPeriodicField g D₁ D₂ D) dt γ u₀ k)) (γ k))
    (n : ℕ) :
    let u := rrkRollout T (bbmBbmPeriodicField g D₁ D₂ D) dt γ u₀ n
    discreteTotalEnergy g M D u.1 u.2 = discreteTotalEnergy g M D u₀.1 u₀.2 := by
  intro u
  dsimp only [u]
  exact rrkRollout_conserves_general T (fun w ↦ discreteTotalEnergy g M D w.1 w.2)
    (bbmBbmPeriodicField g D₁ D₂ D) dt γ u₀ hcons n

/-- Structure-preserving properties of explicit RRK rollouts for the reflecting-boundary central
BBM-BBM system: preservation of homogeneous Dirichlet boundary conditions on $\mathbf{v}$,
unconditional conservation of discrete total mass $\mathcal{M}$, exact preservation of lake-at-rest
states `(c • onesVec N, 0)`, and exact conservation of discrete total energy $\mathcal{E}$ under
conservative relaxation. -/
theorem bbmBbmReflecting_rrkRollout_conserves_mass_and_energy {N s : ℕ} (hN : 2 ≤ N)
    (T : ButcherTableau s) (g c : ℝ) {m : Fin N → ℝ} (hm : IsDiagPosWeights m)
    {D₁ D₂D : Matrix (Fin N) (Fin N) ℝ} (hSBP : IsFirstDerivSBP D₁ (Matrix.diagonal m))
    (hDir : IsDirichletSecondDerivOp D₁ D₂D) (D : Fin N → ℝ) (dt γ : ℕ → ℝ)
    (u₀ : (Fin N → ℝ) × (Fin N → ℝ)) (hu₀ : interiorProjMat N *ᵥ u₀.2 = u₀.2)
    (hcons : ∀ k, IsConservativeRelaxation
      (fun u ↦ discreteTotalEnergy g (Matrix.diagonal m) D u.1 u.2)
      (rrkRollout T (bbmBbmReflectingField g D₁ D₂D D) dt γ u₀ k)
      (T.explicitStep (bbmBbmReflectingField g D₁ D₂D D) (dt k)
        (rrkRollout T (bbmBbmReflectingField g D₁ D₂D D) dt γ u₀ k)) (γ k)) :
    (∀ n, interiorProjMat N *ᵥ (rrkRollout T (bbmBbmReflectingField g D₁ D₂D D) dt γ u₀ n).2 =
      (rrkRollout T (bbmBbmReflectingField g D₁ D₂D D) dt γ u₀ n).2) ∧
    (∀ n, discreteTotalMass (Matrix.diagonal m)
        (rrkRollout T (bbmBbmReflectingField g D₁ D₂D D) dt γ u₀ n).1 =
      discreteTotalMass (Matrix.diagonal m) u₀.1) ∧
    (∀ n, rrkRollout T (bbmBbmReflectingField g D₁ D₂D D) dt γ (c • onesVec N, 0) n =
      (c • onesVec N, 0)) ∧
    (∀ n, discreteTotalEnergy g (Matrix.diagonal m) D
        (rrkRollout T (bbmBbmReflectingField g D₁ D₂D D) dt γ u₀ n).1
        (rrkRollout T (bbmBbmReflectingField g D₁ D₂D D) dt γ u₀ n).2 =
      discreteTotalEnergy g (Matrix.diagonal m) D u₀.1 u₀.2) := by
  have hf_bnd : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      interiorProjMat N *ᵥ u.2 = u.2 →
      interiorProjMat N *ᵥ (bbmBbmReflectingField g D₁ D₂D D u).2 =
        (bbmBbmReflectingField g D₁ D₂D D u).2 := by
    intro u hu
    have h0 := (semi_props_bbm_bbm_reflecting hN g c hm hSBP hDir (D := D) (η := u.1) hu).1
    rw [bbmBbmReflectingField_apply]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
    exact h0.symm
  have hfM : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      interiorProjMat N *ᵥ u.2 = u.2 →
      discreteMassLinearMap (Matrix.diagonal m) (bbmBbmReflectingField g D₁ D₂D D u) = 0 :=
    fun u hu ↦
      (semi_props_bbm_bbm_reflecting hN g c hm hSBP hDir (D := D) (η := u.1) hu).2.1
  have hwb := (semi_props_bbm_bbm_reflecting hN g c hm hSBP hDir
    (D := D) (η := c • onesVec N) (Matrix.mulVec_zero _)).2.2.2
  have hfp : bbmBbmReflectingField g D₁ D₂D D (c • onesVec N, 0) = (0, 0) := by
    rw [bbmBbmReflectingField_apply, hwb.1, hwb.2]
  refine ⟨fun n ↦ rrkRollout_snd_interiorProj T hf_bnd dt γ hu₀ n,
    fun n ↦ rrkRollout_conserves_linear_on_interiorProj T
      (discreteMassLinearMap (Matrix.diagonal m)) hf_bnd hfM dt γ hu₀ n,
    fun n ↦ rrkRollout_eq_self_of_eq_zero T dt γ hfp n,
    fun n ↦ rrkRollout_conserves_general T
      (fun w ↦ discreteTotalEnergy g (Matrix.diagonal m) D w.1 w.2)
      (bbmBbmReflectingField g D₁ D₂D D) dt γ u₀ hcons n⟩

/-- Unconditional conservation of discrete total mass $\mathcal{M}$ and exact preservation of
lake-at-rest equilibria `D₁ *ᵥ (h + b) = 0` along any explicit RRK rollout of the primitive-variable
central periodic Svärd-Kalisch system. -/
theorem skPrimitivePeriodic_rrkRollout_conserves_mass_and_well_balanced {N s : ℕ}
    (T : ButcherTableau s) (g : ℝ) {m : Fin N → ℝ}
    {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hD₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m))
    (b αhat βhat γhat : Fin N → ℝ) (dt γ : ℕ → ℝ) :
    (∀ u₀ n, discreteTotalMass (Matrix.diagonal m)
        (rrkRollout T (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) dt γ u₀ n).1 =
      discreteTotalMass (Matrix.diagonal m) u₀.1) ∧
    (∀ h, D₁ *ᵥ (h + b) = 0 → ∀ n,
      rrkRollout T (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) dt γ (h, 0) n = (h, 0)) := by
  have hM : ∀ u : (Fin N → ℝ) × (Fin N → ℝ),
      discreteMassLinearMap (Matrix.diagonal m)
        (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat u) = 0 :=
    fun u ↦ (semi_props_svaerd_kalisch_periodic (g := g) (b := b) (αhat := αhat)
      (βhat := βhat) (γhat := γhat) (h := u.1) (v := u.2) (vt := 0) hD₁ hD₂ rfl rfl).1
  refine ⟨fun u₀ n ↦
      linear_rrkRollout_eq T (discreteMassLinearMap (Matrix.diagonal m)) _ hM dt γ u₀ n,
    fun h hη n ↦ ?_⟩
  have hsq0 : hadamardSq (0 : Fin N → ℝ) = 0 := by ext i; simp
  have h0 : skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat (h, 0) = (0, 0) := by
    have hy0 : skAlphaAuxPeriodic D₁ b αhat h = 0 := by simp [skAlphaAuxPeriodic_def, hη]
    ext1
    · simp [skPeriodicRhsH_def, hy0]
    · simp [skPrimitivePeriodicRhsMomentum_def, hη, hsq0]
  exact rrkRollout_eq_self_of_eq_zero T dt γ h0 n

/-- Vanishing of the stage-weighted Runge-Kutta modified-entropy production estimate for the
central periodic Svärd-Kalisch semidiscretization whenever every explicit stage has positive water
depth $h_j > 0$ and $\hat{\beta}_j \ge 0$. -/
theorem skPrimitivePeriodic_rkEntropyChange_eq_zero {N s : ℕ} (T : ButcherTableau s) (g : ℝ)
    {m : Fin N → ℝ} (hm : IsDiagPosWeights m) {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hD₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m))
    (b αhat βhat γhat : Fin N → ℝ) (hβ : ∀ j, 0 ≤ βhat j) (h : ℝ)
    (u₀ : (Fin N → ℝ) × (Fin N → ℝ))
    (hpos : ∀ (i : Fin s) (j : Fin N),
      0 < (T.explicitStages (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) h u₀ i).1 j) :
    T.rkEntropyChange (skModifiedEntropyProd g (Matrix.diagonal m) D₁ b βhat)
      (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) h u₀ = 0 := by
  rw [ButcherTableau.rkEntropyChange_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ ?_)
  set Y := T.explicitStages (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) h u₀ i
  have hYi : ∀ j, 0 < Y.1 j := hpos i
  have hE : IsUnit (skEllipticMatrix D₁ Y.1 βhat) :=
    isUnit_skEllipticMatrix hm hD₁ hYi hβ
  have hPt : hadamardMul (skPeriodicRhsH D₁ b αhat Y.1 Y.2) Y.2 +
      hadamardMul Y.1 ((skEllipticMatrix D₁ Y.1 βhat)⁻¹ *ᵥ
        skPrimitivePeriodicRhsMomentum g D₁ D₂ b αhat γhat Y.1 Y.2) =
      skPeriodicRhsMomentum g D₁ D₂ b αhat βhat γhat Y.1 Y.2
        ((skEllipticMatrix D₁ Y.1 βhat)⁻¹ *ᵥ
          skPrimitivePeriodicRhsMomentum g D₁ D₂ b αhat γhat Y.1 Y.2) :=
    (sk_primitive_equivalence hE rfl rfl).mpr rfl
  exact (semi_props_svaerd_kalisch_periodic hD₁ hD₂ rfl hPt).2.2.1

/-- Exact conservation of discrete total modified entropy $\hat{\mathcal{E}}$ along any
conservatively relaxed explicit RRK rollout of the central periodic Svärd-Kalisch system. -/
theorem skPrimitivePeriodic_rrkRollout_conserves_modified_entropy {N s : ℕ}
    (T : ButcherTableau s) (g : ℝ) (M D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (b αhat βhat γhat : Fin N → ℝ) (dt γ : ℕ → ℝ) (u₀ : (Fin N → ℝ) × (Fin N → ℝ))
    (hcons : ∀ k, IsConservativeRelaxation
      (fun u ↦ discreteTotalModifiedEntropy g M D₁ b βhat u.1 u.2)
      (rrkRollout T (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) dt γ u₀ k)
      (T.explicitStep (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) (dt k)
        (rrkRollout T (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) dt γ u₀ k)) (γ k))
    (n : ℕ) :
    let u := rrkRollout T (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) dt γ u₀ n
    discreteTotalModifiedEntropy g M D₁ b βhat u.1 u.2 =
      discreteTotalModifiedEntropy g M D₁ b βhat u₀.1 u₀.2 := by
  intro u
  dsimp only [u]
  exact rrkRollout_conserves_general T
    (fun w ↦ discreteTotalModifiedEntropy g M D₁ b βhat w.1 w.2)
    (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) dt γ u₀ hcons n

/-- Non-positivity of the stage-weighted Runge-Kutta modified-entropy production estimate for the
upwind periodic Svärd-Kalisch semidiscretization when $g \ge 0$, $\Delta t \ge 0$,
$b_i \ge 0$, $\hat{\beta}_j \ge 0$, and every explicit stage has positive depth $h_j > 0$. -/
theorem skPrimitiveUpwindPeriodic_rkEntropyChange_nonpos {N s : ℕ} (T : ButcherTableau s)
    {g : ℝ} (hg : 0 ≤ g) {m : Fin N → ℝ} (hm : IsDiagPosWeights m)
    {D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hD₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m))
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m))
    (b αhat βhat γhat : Fin N → ℝ) (hβ : ∀ j, 0 ≤ βhat j)
    {h : ℝ} (hh_step : 0 ≤ h) (hb : ∀ i : Fin s, 0 ≤ T.weights i)
    (u₀ : (Fin N → ℝ) × (Fin N → ℝ))
    (hpos : ∀ (i : Fin s) (j : Fin N),
      0 < (T.explicitStages (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat)
        h u₀ i).1 j) :
    T.rkEntropyChange (skModifiedEntropyProd g (Matrix.diagonal m) D₁m b βhat)
      (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat) h u₀ ≤ 0 := by
  have hdJ : ∀ u : (Fin N → ℝ) × (Fin N → ℝ), (∀ j, 0 < u.1 j) →
      skModifiedEntropyProd g (Matrix.diagonal m) D₁m b βhat u
        (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat u) ≤ 0 := by
    intro u hu_pos
    have hE : IsUnit (skUpwindEllipticMatrix D₁p D₁m u.1 βhat) :=
      isUnit_skUpwindEllipticMatrix hm hu hu_pos hβ
    set vt := (skUpwindEllipticMatrix D₁p D₁m u.1 βhat)⁻¹ *ᵥ
      skPrimitiveUpwindPeriodicRhsMomentum g D₁ D₂ D₁p D₁m b αhat γhat u.1 u.2
    have hPt : hadamardMul (skUpwindRhsH D₁ D₁p D₁m b αhat u.1 u.2) u.2 +
        hadamardMul u.1 vt =
        skUpwindRhsMomentum g D₁ D₂ D₁p D₁m b αhat βhat γhat u.1 u.2 vt :=
      (sk_upwind_primitive_equivalence (D₁ := D₁) (D₂ := D₂) (D₁p := D₁p) (D₁m := D₁m)
        hE rfl rfl).mpr rfl
    rw [skModifiedEntropyProd_apply, skPrimitiveUpwindPeriodicField_apply]
    exact (semi_props_svaerd_kalisch_upwind hD₁ hD₂ hu rfl hPt).2.2.1.2 hg
  rw [ButcherTableau.rkEntropyChange_apply]
  exact mul_nonpos_of_nonneg_of_nonpos hh_step
    (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb i) (hdJ _ (hpos i)))

/-- Monotone dissipation (`Antitone` and bounded above by the initial modified entropy) of
discrete total modified entropy $\hat{\mathcal{E}}$ along any secularly relaxed explicit RRK
rollout of the upwind periodic Svärd-Kalisch system with $g \ge 0$, $\Delta t_k \ge 0$,
$b_i \ge 0$, and $\gamma_k \ge 0$. -/
theorem skPrimitivePeriodic_rrkRollout_dissipates_modified_entropy {N s : ℕ}
    (T : ButcherTableau s) {g : ℝ} (hg : 0 ≤ g) {m : Fin N → ℝ} (hm : IsDiagPosWeights m)
    {D₁ D₂ D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (hD₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m))
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m))
    (b αhat βhat γhat : Fin N → ℝ) (hβ : ∀ j, 0 ≤ βhat j)
    {dt γ : ℕ → ℝ} (hdt : ∀ k, 0 ≤ dt k) (hb : ∀ i : Fin s, 0 ≤ T.weights i)
    (hγ : ∀ k, 0 ≤ γ k) (u₀ : (Fin N → ℝ) × (Fin N → ℝ))
    (hpos : ∀ k (i : Fin s) (j : Fin N),
      0 < (T.explicitStages (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat)
        (dt k) (rrkRollout T (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat)
          dt γ u₀ k) i).1 j)
    (hsec : ∀ k, IsSecularRelaxation
      (fun u ↦ discreteTotalModifiedEntropy g (Matrix.diagonal m) D₁m b βhat u.1 u.2)
      (rrkRollout T (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat) dt γ u₀ k)
      (T.explicitStep (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat) (dt k)
        (rrkRollout T (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat) dt γ u₀ k))
      (T.rkEntropyChange (skModifiedEntropyProd g (Matrix.diagonal m) D₁m b βhat)
        (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat) (dt k)
        (rrkRollout T (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat) dt γ u₀ k))
      (γ k)) :
    let f := skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat
    Antitone (fun n ↦ discreteTotalModifiedEntropy g (Matrix.diagonal m) D₁m b βhat
      (rrkRollout T f dt γ u₀ n).1 (rrkRollout T f dt γ u₀ n).2) ∧
    ∀ n, discreteTotalModifiedEntropy g (Matrix.diagonal m) D₁m b βhat
      (rrkRollout T f dt γ u₀ n).1 (rrkRollout T f dt γ u₀ n).2 ≤
      discreteTotalModifiedEntropy g (Matrix.diagonal m) D₁m b βhat u₀.1 u₀.2 := by
  have hδ : ∀ k, T.rkEntropyChange (skModifiedEntropyProd g (Matrix.diagonal m) D₁m b βhat)
      (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat) (dt k)
      (rrkRollout T (skPrimitiveUpwindPeriodicField g D₁ D₂ D₁p D₁m b αhat βhat γhat)
        dt γ u₀ k) ≤ 0 :=
    fun k ↦ skPrimitiveUpwindPeriodic_rkEntropyChange_nonpos T hg hm hD₁ hD₂ hu b αhat βhat γhat
      hβ (hdt k) hb _ (hpos k)
  exact ⟨antitone_invariant_rrkRollout T _ hsec hγ hδ,
    fun n ↦ invariant_rrkRollout_le_init T _ hsec hγ hδ n⟩

end RelaxationTimeIntegration

/-! ### Well-Balanced Discontinuous-Bathymetry Benchmark (Subsection 4.3) -/

section WellBalancedBenchmark

/-- Discontinuous bathymetry profile $b(x)$ from Subsection 4.3 (`dispersive_SWE.tex`,
lines 1068–1072), having a jump of height $0.5$ at $x = 0.5$. -/
@[expose] def lakeAtRestTestBathymetry (x : ℝ) : ℝ :=
  if 0.5 ≤ x ∧ x ≤ 0.75 then 1.5 + 0.5 * Real.sin (2 * Real.pi * x) else 1.0

theorem lakeAtRestTestBathymetry_def :
    lakeAtRestTestBathymetry =
      fun x ↦ if 0.5 ≤ x ∧ x ≤ 0.75 then 1.5 + 0.5 * Real.sin (2 * Real.pi * x) else 1.0 := rfl

@[simp, grind =]
theorem lakeAtRestTestBathymetry_apply (x : ℝ) :
    lakeAtRestTestBathymetry x =
      if 0.5 ≤ x ∧ x ≤ 0.75 then 1.5 + 0.5 * Real.sin (2 * Real.pi * x) else 1.0 := rfl

/-- Exact jump value `b(0.5) = 1.5`, left-side constant value `1.0`, and global upper bound
`b(x) ≤ 2.0` ensuring positive water depth `h(x) = 2 - b(x) ≥ 0` across `[-1, 1]`. -/
theorem lakeAtRestTestBathymetry_jump_and_bound :
    lakeAtRestTestBathymetry 0.5 = 1.5 ∧
    (∀ x : ℝ, x < 0.5 → lakeAtRestTestBathymetry x = 1.0) ∧
    (∀ x : ℝ, lakeAtRestTestBathymetry x ≤ 2.0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hpi : 2 * Real.pi * (0.5 : ℝ) = Real.pi := by ring
    rw [lakeAtRestTestBathymetry_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, hpi, Real.sin_pi]
    norm_num
  · intro x hx
    simp [lakeAtRestTestBathymetry_apply, not_le.mpr hx]
  · intro x
    rw [lakeAtRestTestBathymetry_apply]
    split_ifs
    · linarith [Real.sin_le_one (2 * Real.pi * x)]
    · norm_num

/-- **Subsection 4.3 well-balanced verification (`dispersive_SWE.tex`, lines 1065–1081)**:
for any spatial grid `x : Fin N → ℝ`, any consistent derivative operator `D₁`, and the
lake-at-rest initial state `η = 2 · 1`, `v = 0` (`h = η - b(x)`), the discrete water surface
`h + b(x)` is annihilated by `D₁`, both `bbmBbmPeriodicField` and `skPrimitivePeriodicField`
vanish identically, and their RRK rollouts remain exact at every step `n : ℕ`. -/
theorem well_balanced_discontinuous_bathymetry_exact {N s : ℕ} (T : ButcherTableau s) (g : ℝ)
    (x : Fin N → ℝ) {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ} (hD₁ : IsConsistentDerivMatrix D₁)
    (D αhat βhat γhat : Fin N → ℝ) (dt γ : ℕ → ℝ) :
    let b := nodalEval x lakeAtRestTestBathymetry
    let η := (2 : ℝ) • onesVec N
    let h := η - b
    D₁ *ᵥ (h + b) = 0 ∧
    bbmBbmPeriodicField g D₁ D₂ D (η, 0) = (0, 0) ∧
    skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat (h, 0) = (0, 0) ∧
    (∀ n, rrkRollout T (bbmBbmPeriodicField g D₁ D₂ D) dt γ (η, 0) n = (η, 0)) ∧
    (∀ n, rrkRollout T (skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat) dt γ (h, 0) n =
      (h, 0)) := by
  intro b η h
  have h1 : D₁ *ᵥ onesVec N = 0 := hD₁
  have hsurf : h + b = (2 : ℝ) • onesVec N := sub_add_cancel η b
  have hD1_surf : D₁ *ᵥ (h + b) = 0 := by
    rw [hsurf, Matrix.mulVec_smul, h1, smul_zero]
  have hsq0 : hadamardSq (0 : Fin N → ℝ) = 0 := by ext i; simp
  have hbbm0 : bbmBbmPeriodicField g D₁ D₂ D (η, 0) = (0, 0) := by
    ext1
    · simp
    · simp [η, hsq0, Matrix.mulVec_smul, h1]
  have hsk0 : skPrimitivePeriodicField g D₁ D₂ b αhat βhat γhat (h, 0) = (0, 0) := by
    have hy0 : skAlphaAuxPeriodic D₁ b αhat h = 0 := by simp [skAlphaAuxPeriodic_def, hD1_surf]
    ext1
    · simp [skPeriodicRhsH_def, hy0]
    · simp [skPrimitivePeriodicRhsMomentum_def, hD1_surf, hsq0]
  exact ⟨hD1_surf, hbbm0, hsk0,
    fun n ↦ rrkRollout_eq_self_of_eq_zero T dt γ hbbm0 n,
    fun n ↦ rrkRollout_eq_self_of_eq_zero T dt γ hsk0 n⟩

end WellBalancedBenchmark

/-! ### Concrete $N = 3$ Periodic SBP Joint Non-Vacuity Witness -/

section ConcreteWitness

private theorem IsPeriodicFirstDerivSBP.isPeriodicSecondDerivSBP_mul_self {N : ℕ}
    {D₁ M : Matrix (Fin N) (Fin N) ℝ} (h₁ : IsPeriodicFirstDerivSBP D₁ M) :
    IsPeriodicSecondDerivSBP (D₁ * D₁) M := by
  refine ⟨?_, h₁.2.1, ?_⟩
  · rw [isConsistentDerivMatrix_iff, ← Matrix.mulVec_mulVec, h₁.1, Matrix.mulVec_zero]
  · have hDT : D₁ᵀ * M = -(M * D₁) := eq_neg_of_add_eq_zero_right h₁.2.2
    calc M * (D₁ * D₁) = -((-(M * D₁)) * D₁) := by rw [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -((D₁ᵀ * M) * D₁) := by rw [hDT]
      _ = D₁ᵀ * (-(M * D₁)) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      _ = D₁ᵀ * (D₁ᵀ * M) := by rw [hDT]
      _ = (D₁ * D₁)ᵀ * M := by rw [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Concrete $N = 3$ periodic SBP joint non-vacuity witness with `dx > 0`, `g = 9.81`,
`D = ![2, 3, 2]`, `b = ![-2, -3, -2]`, `h = ![3, 4, 3]`, `η = ![1, 1, 1]`,
`M = uniformPeriodicMassMat 3 dx`, and `D₁ = uniformPeriodicFirstDiffMat 3 dx`. -/
theorem n3_periodic_sbp_joint_witness {dx : ℝ} (hdx : 0 < dx)
    (αhat βhat γhat v : Fin 3 → ℝ) (hβ : ∀ i, 0 ≤ βhat i) :
    let D : Fin 3 → ℝ := ![2, 3, 2]
    let b : Fin 3 → ℝ := ![-2, -3, -2]
    let h : Fin 3 → ℝ := ![3, 4, 3]
    let η : Fin 3 → ℝ := ![1, 1, 1]
    let M := uniformPeriodicMassMat 3 dx
    let D₁ := uniformPeriodicFirstDiffMat 3 dx
    let D₂ := D₁ * D₁
    let ηt_bbm := bbmBbmPeriodicRhsEta D₁ D η v
    let vt_bbm := bbmBbmPeriodicRhsV 9.81 D₁ D₂ D η v
    let ht_sk := skPeriodicRhsH D₁ b αhat h v
    let vt_sk := (skEllipticMatrix D₁ h βhat)⁻¹ *ᵥ
      skPrimitivePeriodicRhsMomentum 9.81 D₁ D₂ b αhat γhat h v
    let Pt_sk := hadamardMul ht_sk v + hadamardMul h vt_sk
    IsPeriodicFirstDerivSBP D₁ M ∧
    IsPeriodicSecondDerivSBP D₂ M ∧
    IsDiagPosWeights (fun _ : Fin 3 ↦ dx) ∧
    (∀ i : Fin 3, 0 < h i) ∧
    ((discreteTotalMass M ηt_bbm = 0 ∧ discreteTotalVelocity M vt_bbm = 0) ∧
      (massInner M ηt_bbm (fun i ↦ 9.81 * η i + (1 / 2 : ℝ) * (v i) ^ 2) +
        massInner M vt_bbm (hadamardMul (η + D) v) = 0) ∧
      (bbmBbmPeriodicRhsEta D₁ D ((1 : ℝ) • onesVec 3) 0 = 0 ∧
        bbmBbmPeriodicRhsV 9.81 D₁ D₂ D ((1 : ℝ) • onesVec 3) 0 = 0)) ∧
    (massInner M (onesVec 3) ht_sk = 0 ∧
      (D₁ *ᵥ b = 0 → massInner M (onesVec 3) Pt_sk = 0) ∧
      (massInner M ht_sk (fun i ↦ 9.81 * (h i + b i) - (1 / 2 : ℝ) * (v i) ^ 2) +
        massInner M Pt_sk v +
        massInner M (hadamardMul βhat (D₁ *ᵥ v)) (D₁ *ᵥ vt_sk) = 0) ∧
      (v = 0 → D₁ *ᵥ (h + b) = 0 → vt_sk = 0 → ht_sk = 0 ∧ Pt_sk = 0)) := by
  intro D b h η M D₁ D₂ ηt_bbm vt_bbm ht_sk vt_sk Pt_sk
  have hm : IsDiagPosWeights (fun _ : Fin 3 ↦ dx) := fun _ ↦ hdx
  have h₁ : IsPeriodicFirstDerivSBP D₁ M := isPeriodicFirstDerivSBP_uniform (by omega) hdx
  have h₂ : IsPeriodicSecondDerivSBP D₂ M := h₁.isPeriodicSecondDerivSBP_mul_self
  have hh : ∀ i : Fin 3, 0 < h i := by intro i; dsimp only [h]; fin_cases i <;> norm_num
  have hUv : IsUnit (1 - (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag D)) :=
    isUnit_elliptic_bbmBbm_v hm h₁ D
  have hbbm := semi_props_bbm_bbm_periodic 9.81 1 hm h₁ h₂ D η v hUv
  have hE : IsUnit (skEllipticMatrix D₁ h βhat) := isUnit_skEllipticMatrix hm h₁ hh hβ
  have hPt_eq : Pt_sk = skPeriodicRhsMomentum 9.81 D₁ D₂ b αhat βhat γhat h v vt_sk :=
    (sk_primitive_equivalence hE rfl rfl).mpr rfl
  have hsk := semi_props_svaerd_kalisch_periodic h₁ h₂ rfl hPt_eq
  exact ⟨h₁, h₂, hm, hh, ⟨hbbm.1, hbbm.2.1 rfl, hbbm.2.2⟩, hsk⟩

end ConcreteWitness

end

end Papers.arxiv_2402_16669
