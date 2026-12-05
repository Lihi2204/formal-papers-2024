/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Bonavia, S. Chockalingam, T. Cohen,
   "On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit",
   arXiv:2411.04948 (v1), https://arxiv.org/abs/2411.04948. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.IncompressibleKinematics
public import PaperLib.Analysis.Elasticity.TensorInvariants
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nonlinear Eshelby Inclusion Problem: Core Definitions

Core geometric, kinematic, constitutive, and asymptotic definitions for the finite-elasticity
ellipsoidal inclusion problem in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`), built on canonical carriers
`Matrix.deformationMatrix`, `Elasticity.deviatoric`, `Elasticity.tensorInvariant1`,
`Elasticity.tensorInvariant2`, `Elasticity.IsVolumePreserving`, and `Elasticity.neoHookeanEnergy`.
Indices `0, 1, 2 : Fin 3` correspond to the principal Cartesian directions `(e₁, e₂, e₃)`.

## Main declarations

* `Papers.arxiv_2411_04948.ellipsoidQuad`, `inclusionRegion`, `matrixRegion`, `interfaceSurface`:
  reference ellipsoidal quadratic form, inclusion `𝒟⁰_I`, matrix `𝒟⁰_M`, and interface `∂𝒟⁰_I`.
* `Papers.arxiv_2411_04948.inclusionVolume`, `grownVolume`, `growthDelta`: reference volume `V⁰`,
  grown volume `V*`, and normalized volume change `Δ`.
* `Papers.arxiv_2411_04948.aspectVec`, `implicitEllipsoidLHS`, `ellipsoidalDeform`,
  `deformationMatrix_apply_eq`: kinematic ansatz and deformation gradient matrix bridge.
* `Papers.arxiv_2411_04948.leftCauchyGreen`, `neoHookeanEnergy`, `neoHookeanCauchyStress`,
  `feaStrainEnergy`: neo-Hookean hyperelastic energy, Cauchy stress, and FEA comparison energy.
* `Papers.arxiv_2411_04948.generalizedAspect`, `confocalAspect`, `aspectLogDeriv`,
  `deformedAspectLogDeriv`, `gammaFormula`, `gammaCapital`, `gammaCapitalUnnorm`:
  confocal and generalized ellipsoidal foliation aspect ratios.
* `Papers.arxiv_2411_04948.isoPsiMatrix`, `isoPsiInclusion`, `isoPsiTotal`,
  `isoPressureRatio`, `isoSpheroidPsiMatrix`, `isoSpheroidPsiTotal`,
  `isoSpheroidPressureRatio`, `isoSpheroidPoly`, `isoSpheroidPolyDeriv`:
  isomorphic growth limit energies, pressures, and critical-point polynomial.

## Source correspondence

Corresponds to `arXiv:2411.04948v1`:
* Section 2: Eq. (1) (`Matrix.deformationMatrix`, `deformationMatrix_apply_eq`), body
  decomposition `inclusionRegion ∪ matrixRegion = univ`, `∩ = interfaceSurface`.
* Section 3: Eq. (5) (`implicitEllipsoidLHS`), Eq. (6) (`inclusionRegion`, `matrixRegion`,
  `interfaceSurface`), Eq. (7) (`inclusionVolume`), Eq. (10) (`confocalAspect`),
  Eqs. (13) and (15) (`ellipsoidalDeform`), Eq. (14) (`grownVolume`), Eq. (17) (`gammaCapital`,
  `gammaCapitalUnnorm`), Eq. (27) (`generalizedAspect`), Eq. (28) (`gammaFormula`), Eq. (30)
  (`neoHookeanEnergy`), Eq. (34) (`neoHookeanCauchyStress`), and Eq. (39) (`feaStrainEnergy`).
* Section 4: Eq. (42) (`isoPsiMatrix`, `isoPsiInclusion`, `isoPsiTotal`), Eq. (43)
  (`isoPressureRatio`), Eq. (44) (`isoSpheroidPsiMatrix`, `isoSpheroidPsiTotal`), Eq. (45)
  (`isoSpheroidPressureRatio`), Eq. (46) (`isoSpheroidPoly`), and Eq. (47)
  (`isoSpheroidPolyDeriv`).

## Formalization Notes

* Section 3.2, Eq. (17) omits the normalizing factor `A₁² Λ²` in the denominator of
  `X_n² / Φ_N²`; `gammaCapital` encodes the corrected dimensionless definition while
  `gammaCapitalUnnorm` preserves the unnormalized expression for counterexample verification.
-/

public section

namespace Papers.arxiv_2411_04948

noncomputable section

open Matrix

/-- Quadratic defining function `(X₀ / A₁)² + (X₁ / A₂)² + (X₂ / A₃)²` of an axis-aligned
ellipsoid in `ℝ³`. -/
def ellipsoidQuad (A₁ A₂ A₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (X 0 / A₁) ^ 2 + (X 1 / A₂) ^ 2 + (X 2 / A₃) ^ 2

/-- Definitional unfolding of `ellipsoidQuad`. -/
theorem ellipsoidQuad_def (A₁ A₂ A₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidQuad A₁ A₂ A₃ X = (X 0 / A₁) ^ 2 + (X 1 / A₂) ^ 2 + (X 2 / A₃) ^ 2 := by
  rfl

/-- Reference inclusion domain `𝒟⁰_I = {X ∈ ℝ³ | ellipsoidQuad A₁ (A₁ Φ₀₂) (A₁ Φ₀₃) X ≤ 1}`. -/
def inclusionRegion (A₁ Φ₀₂ Φ₀₃ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | ellipsoidQuad A₁ (A₁ * Φ₀₂) (A₁ * Φ₀₃) X ≤ 1}

@[simp]
theorem mem_inclusionRegion_iff {A₁ Φ₀₂ Φ₀₃ : ℝ} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ inclusionRegion A₁ Φ₀₂ Φ₀₃ ↔ ellipsoidQuad A₁ (A₁ * Φ₀₂) (A₁ * Φ₀₃) X ≤ 1 := by
  exact Iff.rfl

/-- Reference matrix domain `𝒟⁰_M = {X ∈ ℝ³ | 1 ≤ ellipsoidQuad A₁ (A₁ Φ₀₂) (A₁ Φ₀₃) X}`. -/
def matrixRegion (A₁ Φ₀₂ Φ₀₃ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | 1 ≤ ellipsoidQuad A₁ (A₁ * Φ₀₂) (A₁ * Φ₀₃) X}

@[simp]
theorem mem_matrixRegion_iff {A₁ Φ₀₂ Φ₀₃ : ℝ} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ matrixRegion A₁ Φ₀₂ Φ₀₃ ↔ 1 ≤ ellipsoidQuad A₁ (A₁ * Φ₀₂) (A₁ * Φ₀₃) X := by
  exact Iff.rfl

/-- Reference inclusion-matrix interface `∂𝒟⁰_I`. -/
def interfaceSurface (A₁ Φ₀₂ Φ₀₃ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | ellipsoidQuad A₁ (A₁ * Φ₀₂) (A₁ * Φ₀₃) X = 1}

@[simp]
theorem mem_interfaceSurface_iff {A₁ Φ₀₂ Φ₀₃ : ℝ} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ interfaceSurface A₁ Φ₀₂ Φ₀₃ ↔ ellipsoidQuad A₁ (A₁ * Φ₀₂) (A₁ * Φ₀₃) X = 1 := by
  exact Iff.rfl

/-- The inclusion and matrix cover the body `ℝ³` (Section 2). -/
theorem inclusionRegion_union_matrixRegion (A₁ Φ₀₂ Φ₀₃ : ℝ) :
    inclusionRegion A₁ Φ₀₂ Φ₀₃ ∪ matrixRegion A₁ Φ₀₂ Φ₀₃ = Set.univ := by
  ext X; simp [le_total]

/-- The inclusion and matrix intersect along the interface `∂𝒟⁰_I` (Section 2). -/
theorem inclusionRegion_inter_matrixRegion (A₁ Φ₀₂ Φ₀₃ : ℝ) :
    inclusionRegion A₁ Φ₀₂ Φ₀₃ ∩ matrixRegion A₁ Φ₀₂ Φ₀₃ = interfaceSurface A₁ Φ₀₂ Φ₀₃ := by
  ext X; simp [le_antisymm_iff]

/-- Reference volume `V⁰ = (4π / 3) A₁³ Φ₀₂ Φ₀₃` of the ellipsoidal inclusion. -/
def inclusionVolume (A₁ Φ₀₂ Φ₀₃ : ℝ) : ℝ :=
  (4 * Real.pi / 3) * A₁ ^ 3 * Φ₀₂ * Φ₀₃

/-- Definitional unfolding of `inclusionVolume`. -/
theorem inclusionVolume_def (A₁ Φ₀₂ Φ₀₃ : ℝ) :
    inclusionVolume A₁ Φ₀₂ Φ₀₃ = (4 * Real.pi / 3) * A₁ ^ 3 * Φ₀₂ * Φ₀₃ := by
  rfl

/-- Grown inclusion volume `V* = J*_I V⁰`. -/
def grownVolume (A₁ Φ₀₂ Φ₀₃ JStarI : ℝ) : ℝ :=
  JStarI * inclusionVolume A₁ Φ₀₂ Φ₀₃

/-- Definitional unfolding of `grownVolume`. -/
theorem grownVolume_def (A₁ Φ₀₂ Φ₀₃ JStarI : ℝ) :
    grownVolume A₁ Φ₀₂ Φ₀₃ JStarI = JStarI * inclusionVolume A₁ Φ₀₂ Φ₀₃ := by
  rfl

/-- Dimensionless volume change `Δ = (3 / (4π A₁³)) (V* - V⁰) = Φ₀₂ Φ₀₃ (J*_I - 1)`. -/
def growthDelta (Φ₀₂ Φ₀₃ JStarI : ℝ) : ℝ :=
  Φ₀₂ * Φ₀₃ * (JStarI - 1)

/-- Definitional unfolding of `growthDelta`. -/
theorem growthDelta_def (Φ₀₂ Φ₀₃ JStarI : ℝ) :
    growthDelta Φ₀₂ Φ₀₃ JStarI = Φ₀₂ * Φ₀₃ * (JStarI - 1) := by
  rfl

/-- Three-component aspect-ratio vector `![1, c₂, c₃]` reflecting `Φ₁ ≡ 1, φ₁ ≡ 1`. -/
def aspectVec (c₂ c₃ : ℝ) : Fin 3 → ℝ :=
  ![1, c₂, c₃]

@[simp]
theorem aspectVec_zero (c₂ c₃ : ℝ) : aspectVec c₂ c₃ 0 = 1 := by rfl

@[simp]
theorem aspectVec_one (c₂ c₃ : ℝ) : aspectVec c₂ c₃ 1 = c₂ := by rfl

@[simp]
theorem aspectVec_two (c₂ c₃ : ℝ) : aspectVec c₂ c₃ 2 = c₃ := by rfl

/-- Implicit ellipsoidal foliation function
`X₁² + X₂² / Φ₂(Λ)² + X₃² / Φ₃(Λ)² - A₁² Λ²`. -/
def implicitEllipsoidLHS (A₁ : ℝ) (Φ₂ Φ₃ : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 3))
    (Λ : ℝ) : ℝ :=
  X 0 ^ 2 + (X 1 / Φ₂ Λ) ^ 2 + (X 2 / Φ₃ Λ) ^ 2 - A₁ ^ 2 * Λ ^ 2

/-- Definitional unfolding of `implicitEllipsoidLHS`. -/
theorem implicitEllipsoidLHS_def (A₁ : ℝ) (Φ₂ Φ₃ : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 3))
    (Λ : ℝ) :
    implicitEllipsoidLHS A₁ Φ₂ Φ₃ X Λ =
      X 0 ^ 2 + (X 1 / Φ₂ Λ) ^ 2 + (X 2 / Φ₃ Λ) ^ 2 - A₁ ^ 2 * Λ ^ 2 := by
  rfl

/-- Ellipsoids-to-ellipsoids kinematic deformation map `χ(X)` with coordinate components
`(φ_J(Λ(X)) / Φ_J(Λ(X))) (α(Λ(X)) / Λ(X)) X_J`. -/
def ellipsoidalDeform (α φ₂ φ₃ Φ₂ Φ₃ : ℝ → ℝ) (Λ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    (aspectVec (φ₂ (Λ X)) (φ₃ (Λ X)) j / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) j) *
      (α (Λ X) / Λ X) * X j

@[simp]
theorem ellipsoidalDeform_apply (α φ₂ φ₃ Φ₂ Φ₃ : ℝ → ℝ) (Λ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ X j =
      (aspectVec (φ₂ (Λ X)) (φ₃ (Λ X)) j / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) j) *
        (α (Λ X) / Λ X) * X j := by
  rfl

/-- Entrywise characterization `F_{jk} = ∂χ_j / ∂X_k` of `Matrix.deformationMatrix χ X` in the
standard orthonormal basis of `ℝ³`. -/
theorem deformationMatrix_apply_eq
    (χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) :
    Matrix.deformationMatrix χ X j k = fderiv ℝ χ X (EuclideanSpace.basisFun (Fin 3) ℝ k) j := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j)
    (Matrix.deformationMatrix_mulVec χ X (EuclideanSpace.basisFun (Fin 3) ℝ k))
  rw [← h]
  change _ = ((Matrix.toLpLin 2 2 (Matrix.deformationMatrix χ X))
    (EuclideanSpace.basisFun (Fin 3) ℝ k)) j
  rw [Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Left Cauchy–Green deformation tensor `B = F^e (F^e)^T`. -/
def leftCauchyGreen (Fe : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Fe * Feᵀ

/-- Definitional unfolding of `leftCauchyGreen`. -/
theorem leftCauchyGreen_def (Fe : Matrix (Fin 3) (Fin 3) ℝ) :
    leftCauchyGreen Fe = Fe * Feᵀ := by
  rfl

/-- Relation `B(F^e) = rightCauchyGreen ((F^e)ᵀ)`. -/
theorem leftCauchyGreen_eq_rightCauchyGreen_transpose (Fe : Matrix (Fin 3) (Fin 3) ℝ) :
    leftCauchyGreen Fe = Matrix.rightCauchyGreen Feᵀ := by
  simp only [leftCauchyGreen_def, Matrix.rightCauchyGreen_def, Matrix.transpose_transpose]

/-- Explicit 3D deviatoric projection matching `Elasticity.deviatoric A = A - (tr A / 3) I`. -/
theorem deviatoric_fin3_eq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.deviatoric A = A - (A.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp only [Elasticity.deviatoric_def, Fintype.card_fin, Nat.cast_ofNat, smul_smul]
  rw [div_eq_inv_mul]

/-- Incompressible neo-Hookean elastic free energy density `ψ*(F^e) = (μ / 2)(I₁ - 3)` per
unit transformed volume (Section 3.4, Eq. (30)). -/
def neoHookeanEnergy (μ : ℝ) (Fe : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (μ / 2) * (Elasticity.tensorInvariant1 (leftCauchyGreen Fe) - 3)

/-- Definitional unfolding of `neoHookeanEnergy`. -/
theorem neoHookeanEnergy_def (μ : ℝ) (Fe : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeanEnergy μ Fe = (μ / 2) * (Elasticity.tensorInvariant1 (leftCauchyGreen Fe) - 3) := by
  rfl

/-- Link between `neoHookeanEnergy μ Fe` and canonical `Elasticity.neoHookeanEnergy Fe`. -/
theorem neoHookeanEnergy_eq_elasticity (μ : ℝ) (Fe : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeanEnergy μ Fe = μ * (Elasticity.neoHookeanEnergy Fe - 3 / 2) := by
  rw [neoHookeanEnergy_def, Elasticity.neoHookeanEnergy_eq_half_trace_rightCauchyGreen,
    Elasticity.tensorInvariant1_def, leftCauchyGreen_def, Matrix.rightCauchyGreen_def,
    Matrix.trace_mul_comm Fe Feᵀ]
  ring

/-- Nearly incompressible neo-Hookean free energy density used in FEA validation
(Section 3.6, Eq. (39)). -/
def feaStrainEnergy (μ κ I₁ Je : ℝ) : ℝ :=
  (μ / 2) * (I₁ - 3 - 2 * Real.log Je) + (κ / 2) * Real.log Je ^ 2

/-- Definitional unfolding of `feaStrainEnergy`. -/
theorem feaStrainEnergy_def (μ κ I₁ Je : ℝ) :
    feaStrainEnergy μ κ I₁ Je =
      (μ / 2) * (I₁ - 3 - 2 * Real.log Je) + (κ / 2) * Real.log Je ^ 2 := by
  rfl

/-- At `J^e = 1`, `feaStrainEnergy` coincides with `(μ / 2)(I₁ - 3)` (Section 3.6, Eq. (39)). -/
@[simp]
theorem feaStrainEnergy_one (μ κ I₁ : ℝ) :
    feaStrainEnergy μ κ I₁ 1 = (μ / 2) * (I₁ - 3) := by
  simp [feaStrainEnergy_def]

/-- Incompressible neo-Hookean Cauchy stress tensor `T = μ B^d - p I` (Section 3.5, Eq. (34)). -/
def neoHookeanCauchyStress (μ p : ℝ) (Fe : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  μ • Elasticity.deviatoric (leftCauchyGreen Fe) - p • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional unfolding of `neoHookeanCauchyStress`. -/
theorem neoHookeanCauchyStress_def (μ p : ℝ) (Fe : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeanCauchyStress μ p Fe =
      μ • Elasticity.deviatoric (leftCauchyGreen Fe) - p • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl


/-- Generalized aspect ratio function `Φ̂^G_J(Λ) = √(Φ₀² + Φ_∞² (Λ² - 1)) / Λ`. -/
def generalizedAspect (Φ₀ Φinf Λ : ℝ) : ℝ :=
  Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) / Λ

/-- Definitional unfolding of `generalizedAspect`. -/
theorem generalizedAspect_def (Φ₀ Φinf Λ : ℝ) :
    generalizedAspect Φ₀ Φinf Λ = Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) / Λ := by
  rfl

/-- Confocal ellipsoid aspect ratio function `Φ̂^C_J(Λ) = √(Φ₀² + (Λ² - 1)) / Λ`. -/
def confocalAspect (Φ₀ Λ : ℝ) : ℝ :=
  generalizedAspect Φ₀ 1 Λ

/-- Definitional unfolding of `confocalAspect`. -/
theorem confocalAspect_def (Φ₀ Λ : ℝ) :
    confocalAspect Φ₀ Λ = generalizedAspect Φ₀ 1 Λ := by
  rfl

/-- Logarithmic aspect-ratio derivative `γ_J = Φ_J' Λ / Φ_J`. -/
def aspectLogDeriv (Φ : ℝ → ℝ) (Λ : ℝ) : ℝ :=
  deriv Φ Λ * Λ / Φ Λ

/-- Definitional unfolding of `aspectLogDeriv`. -/
theorem aspectLogDeriv_def (Φ : ℝ → ℝ) (Λ : ℝ) :
    aspectLogDeriv Φ Λ = deriv Φ Λ * Λ / Φ Λ := by
  rfl

/-- Deformed aspect-ratio log-derivative term `β_J = φ_J' α / φ_J`. -/
def deformedAspectLogDeriv (φ α : ℝ → ℝ) (Λ : ℝ) : ℝ :=
  deriv φ Λ * α Λ / φ Λ

/-- Definitional unfolding of `deformedAspectLogDeriv`. -/
theorem deformedAspectLogDeriv_def (φ α : ℝ → ℝ) (Λ : ℝ) :
    deformedAspectLogDeriv φ α Λ = deriv φ Λ * α Λ / φ Λ := by
  rfl

/-- Closed-form expression `Φ_∞² / Φ² - 1` for `γ_J` on generalized ellipsoids. -/
def gammaFormula (Φ Φinf : ℝ) : ℝ :=
  Φinf ^ 2 / Φ ^ 2 - 1

/-- Definitional unfolding of `gammaFormula`. -/
theorem gammaFormula_def (Φ Φinf : ℝ) :
    gammaFormula Φ Φinf = Φinf ^ 2 / Φ ^ 2 - 1 := by
  rfl

/-- Corrected dimensionless normalizing denominator
`Γ = 1 + γ₂ (X 1)² / (A₁² Λ² Φ₂²) + γ₃ (X 2)² / (A₁² Λ² Φ₃²)` (1-based `X₂², X₃²`, repairing
Section 3.2, Eq. (17)). -/
def gammaCapital (γ₂ γ₃ Φ₂ Φ₃ A₁ Λ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + γ₂ * (X 1 ^ 2 / (A₁ ^ 2 * Λ ^ 2 * Φ₂ ^ 2)) +
    γ₃ * (X 2 ^ 2 / (A₁ ^ 2 * Λ ^ 2 * Φ₃ ^ 2))

/-- Definitional unfolding of `gammaCapital`. -/
theorem gammaCapital_def (γ₂ γ₃ Φ₂ Φ₃ A₁ Λ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    gammaCapital γ₂ γ₃ Φ₂ Φ₃ A₁ Λ X =
      1 + γ₂ * (X 1 ^ 2 / (A₁ ^ 2 * Λ ^ 2 * Φ₂ ^ 2)) +
        γ₃ * (X 2 ^ 2 / (A₁ ^ 2 * Λ ^ 2 * Φ₃ ^ 2)) := by
  rfl

/-- Unnormalized expression `1 + γ₂ (X 1)² / Φ₂² + γ₃ (X 2)² / Φ₃²` printed in Section 3.2,
Eq. (17). -/
def gammaCapitalUnnorm (γ₂ γ₃ Φ₂ Φ₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + γ₂ * (X 1 ^ 2 / Φ₂ ^ 2) + γ₃ * (X 2 ^ 2 / Φ₃ ^ 2)

/-- Definitional unfolding of `gammaCapitalUnnorm`. -/
theorem gammaCapitalUnnorm_def (γ₂ γ₃ Φ₂ Φ₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    gammaCapitalUnnorm γ₂ γ₃ Φ₂ Φ₃ X =
      1 + γ₂ * (X 1 ^ 2 / Φ₂ ^ 2) + γ₃ * (X 2 ^ 2 / Φ₃ ^ 2) := by
  rfl

/-- Non-dimensional isomorphic matrix free energy `Ψ̃_M` for a general ellipsoid. -/
def isoPsiMatrix (φ₂ φ₃ : ℝ) : ℝ :=
  (1 / 5 : ℝ) * ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 + (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 +
    (φ₂ / φ₃ - φ₃ / φ₂) ^ 2) + 5

/-- Definitional unfolding of `isoPsiMatrix`. -/
theorem isoPsiMatrix_def (φ₂ φ₃ : ℝ) :
    isoPsiMatrix φ₂ φ₃ =
      (1 / 5 : ℝ) * ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 + (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 +
        (φ₂ / φ₃ - φ₃ / φ₂) ^ 2) + 5 := by
  rfl

/-- Non-dimensional isomorphic inclusion free energy `Ψ̃_I` for a general ellipsoid. -/
def isoPsiInclusion (Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ) : ℝ :=
  (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ) + (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ) +
    (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ) - 3

/-- Definitional unfolding of `isoPsiInclusion`. -/
theorem isoPsiInclusion_def (Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ) :
    isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃ =
      (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ) + (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ) +
        (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ) - 3 := by
  rfl

/-- Total non-dimensional isomorphic free energy `Ψ̃ = Ψ̃_M + Ψ̃_I` for a general ellipsoid. -/
def isoPsiTotal (Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ) : ℝ :=
  isoPsiMatrix φ₂ φ₃ + isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃

/-- Definitional unfolding of `isoPsiTotal`. -/
theorem isoPsiTotal_def (Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ) :
    isoPsiTotal Φ₀₂ Φ₀₃ φ₂ φ₃ = isoPsiMatrix φ₂ φ₃ + isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃ := by
  rfl

/-- Normalized isomorphic inclusion pressure `p_∞ / μ = Ψ̃_M / 2` for a general ellipsoid. -/
def isoPressureRatio (φ₂ φ₃ : ℝ) : ℝ :=
  isoPsiMatrix φ₂ φ₃ / 2

/-- Definitional unfolding of `isoPressureRatio`. -/
theorem isoPressureRatio_def (φ₂ φ₃ : ℝ) :
    isoPressureRatio φ₂ φ₃ = isoPsiMatrix φ₂ φ₃ / 2 := by
  rfl

/-- Non-dimensional isomorphic matrix free energy `Ψ̃_M` for a spheroid. -/
def isoSpheroidPsiMatrix (φ : ℝ) : ℝ :=
  (2 / 5 : ℝ) * (φ ^ 2 - 1) ^ 2 / φ ^ 2 + 5

/-- Definitional unfolding of `isoSpheroidPsiMatrix`. -/
theorem isoSpheroidPsiMatrix_def (φ : ℝ) :
    isoSpheroidPsiMatrix φ = (2 / 5 : ℝ) * (φ ^ 2 - 1) ^ 2 / φ ^ 2 + 5 := by
  rfl

/-- Total non-dimensional isomorphic free energy `Ψ̃` for a spheroid. -/
def isoSpheroidPsiTotal (Φ₀ φ : ℝ) : ℝ :=
  isoSpheroidPsiMatrix φ + 2 * (Φ₀ / φ) ^ (2 / 3 : ℝ) + (φ / Φ₀) ^ (4 / 3 : ℝ) - 3

/-- Definitional unfolding of `isoSpheroidPsiTotal`. -/
theorem isoSpheroidPsiTotal_def (Φ₀ φ : ℝ) :
    isoSpheroidPsiTotal Φ₀ φ =
      isoSpheroidPsiMatrix φ + 2 * (Φ₀ / φ) ^ (2 / 3 : ℝ) + (φ / Φ₀) ^ (4 / 3 : ℝ) - 3 := by
  rfl

/-- Normalized isomorphic inclusion pressure `p_∞ / μ` for a spheroid. -/
def isoSpheroidPressureRatio (φ : ℝ) : ℝ :=
  5 / 2 + (1 / 5 : ℝ) * (φ ^ 2 - 1) ^ 2 / φ ^ 2

/-- Definitional unfolding of `isoSpheroidPressureRatio`. -/
theorem isoSpheroidPressureRatio_def (φ : ℝ) :
    isoSpheroidPressureRatio φ = 5 / 2 + (1 / 5 : ℝ) * (φ ^ 2 - 1) ^ 2 / φ ^ 2 := by
  rfl

/-- Critical-point polynomial `P(φ) = 27 Φ₀⁴ (φ⁴ - 1)³ + 125 φ⁴ (φ² - Φ₀²)³` of the spheroidal
isomorphic limit. -/
def isoSpheroidPoly (Φ₀ φ : ℝ) : ℝ :=
  27 * Φ₀ ^ 4 * (φ ^ 4 - 1) ^ 3 + 125 * φ ^ 4 * (φ ^ 2 - Φ₀ ^ 2) ^ 3

/-- Definitional unfolding of `isoSpheroidPoly`. -/
theorem isoSpheroidPoly_def (Φ₀ φ : ℝ) :
    isoSpheroidPoly Φ₀ φ =
      27 * Φ₀ ^ 4 * (φ ^ 4 - 1) ^ 3 + 125 * φ ^ 4 * (φ ^ 2 - Φ₀ ^ 2) ^ 3 := by
  rfl

/-- Derivative `P'(φ)` of the spheroidal isomorphic polynomial `isoSpheroidPoly`. -/
def isoSpheroidPolyDeriv (Φ₀ φ : ℝ) : ℝ :=
  324 * Φ₀ ^ 4 * φ ^ 3 * (φ ^ 4 - 1) ^ 2 +
    500 * φ ^ 3 * (φ ^ 2 - Φ₀ ^ 2) ^ 3 +
    750 * φ ^ 5 * (φ ^ 2 - Φ₀ ^ 2) ^ 2

/-- Definitional unfolding of `isoSpheroidPolyDeriv`. -/
theorem isoSpheroidPolyDeriv_def (Φ₀ φ : ℝ) :
    isoSpheroidPolyDeriv Φ₀ φ =
      324 * Φ₀ ^ 4 * φ ^ 3 * (φ ^ 4 - 1) ^ 2 +
        500 * φ ^ 3 * (φ ^ 2 - Φ₀ ^ 2) ^ 3 +
        750 * φ ^ 5 * (φ ^ 2 - Φ₀ ^ 2) ^ 2 := by
  rfl

@[simp]
theorem tensorInvariant1_leftCauchyGreen (Fe : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.tensorInvariant1 (leftCauchyGreen Fe) = ∑ j : Fin 3, ∑ k : Fin 3, Fe j k ^ 2 := by
  simp only [Elasticity.tensorInvariant1_def, leftCauchyGreen_def, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, sq]

@[simp]
theorem neoHookeanEnergy_one (μ : ℝ) :
    neoHookeanEnergy μ (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  simp only [neoHookeanEnergy_def, tensorInvariant1_leftCauchyGreen, Matrix.one_apply]
  norm_num

end

end Papers.arxiv_2411_04948
