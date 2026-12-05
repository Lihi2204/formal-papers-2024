module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ho, Uri Shumlak, "Hybridizable
   discontinuous Galerkin methods for solving the two-fluid plasma model", arXiv:2405.02182,
   https://arxiv.org/abs/2405.02182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Two-Fluid Plasma Parameters, Ideal Field Vector, Source Map, and Jacobians

Defines the dimensionless physical parameters, constitutive relations, ideal 16-component field
vector, Lorentz/current source map $\vec{S}(\vec{q})$, exact $9 \times 9$ and $16 \times 16$
source Jacobians $\mat{J}_S$, and plasma/cyclotron frequency squares for the two-fluid plasma
model of Ho and Shumlak (`arXiv:2405.02182`).

## Main declarations

* `Papers.arxiv_2405_02182.TwoFluidParameters`,
  `Papers.arxiv_2405_02182.TwoFluidParameters.IsPhysical`,
  `Papers.arxiv_2405_02182.TwoFluidParameters.IsQuasiNeutralSign`,
  `Papers.arxiv_2405_02182.stabilityBenchmarkParameters`,
  `Papers.arxiv_2405_02182.brioWuBenchmarkParameters`,
  `Papers.arxiv_2405_02182.dispersionBenchmarkParameters`.
* `Papers.arxiv_2405_02182.IdealPlasmaFields`,
  `Papers.arxiv_2405_02182.idealPlasmaFieldsEquivFin16`.
* `Papers.arxiv_2405_02182.idealSourceFields`, `Papers.arxiv_2405_02182.idealSourceVec`,
  `Papers.arxiv_2405_02182.idealSourceLinDeriv`, `Papers.arxiv_2405_02182.sourceJacobian9`,
  `Papers.arxiv_2405_02182.sourceJacobian16`,
  `Papers.arxiv_2405_02182.hasFDerivAt_idealSourceVec`.
* `Papers.arxiv_2405_02182.plasmaFreqSqI`, `Papers.arxiv_2405_02182.plasmaFreqSqE`,
  `Papers.arxiv_2405_02182.cyclotronFreqI`, `Papers.arxiv_2405_02182.cyclotronFreqE`,
  `Papers.arxiv_2405_02182.omegaPTau`.

## Source correspondence

* `siam_tf_hdg_paper.tex`, Section 2 (`sec:tf_model`),
  lines 85–177, 220–241, 271–276, and Section 5 (`sec:plasma_tests`), lines 780–784, 847–850.

## Formalization Notes

* None in this file; Section 2 source-cubic and discriminant discrepancies are documented in
  `SourceCharpoly.lean` and `SourceSpectrum.lean`.
-/

namespace Papers.arxiv_2405_02182

open Matrix

/-! ### Physical Parameters and Constitutive Quantities -/

/-- Dimensionless physical and plasma parameters for the two-fluid plasma model:
species masses `mI`, `mE`, charge states `zI`, `zE`, heat capacity ratio `gamma`, normalized
skin-depth reciprocal `invSkinDepth = L / δ_p`, normalized speed of light
`lightSpeedRatio = c₀ / V_A`, and transport/cleaning parameters `muC`, `kappaC`, `rC`, `qC`,
`ch`, `cp`. -/
@[ext]
public structure TwoFluidParameters where
  /-- Ion mass `m_i`. -/
  mI : ℝ
  /-- Electron mass `m_e`. -/
  mE : ℝ
  /-- Ion charge state `Z_i`. -/
  zI : ℝ
  /-- Electron charge state `Z_e`. -/
  zE : ℝ
  /-- Heat capacity ratio `γ`. -/
  gamma : ℝ
  /-- Normalized inverse skin depth `L / δ_p`. -/
  invSkinDepth : ℝ
  /-- Normalized speed of light `c₀ / V_A`. -/
  lightSpeedRatio : ℝ
  /-- Viscosity coefficient `μ_c`. -/
  muC : ℝ := 0
  /-- Thermal diffusivity coefficient `κ_c`. -/
  kappaC : ℝ := 0
  /-- Interspecies momentum transfer coefficient `R_c`. -/
  rC : ℝ := 0
  /-- Interspecies heat transfer coefficient `Q_c`. -/
  qC : ℝ := 0
  /-- Hyperbolic divergence cleaning speed `c_h`. -/
  ch : ℝ := 0
  /-- Parabolic divergence cleaning parameter `c_p`. -/
  cp : ℝ := 0

public section

noncomputable section

/-- Standard physical positivity conditions for two-fluid plasma parameters: positive masses,
nonzero charges, positive `L / δ_p`, and positive `c₀ / V_A`. -/
def TwoFluidParameters.IsPhysical (P : TwoFluidParameters) : Prop :=
  0 < P.mI ∧ 0 < P.mE ∧ P.zI ≠ 0 ∧ P.zE ≠ 0 ∧ 0 < P.invSkinDepth ∧ 0 < P.lightSpeedRatio

/-- Definitional unfolding of `TwoFluidParameters.IsPhysical`. -/
theorem TwoFluidParameters.isPhysical_def (P : TwoFluidParameters) :
    P.IsPhysical =
      (0 < P.mI ∧ 0 < P.mE ∧ P.zI ≠ 0 ∧ P.zE ≠ 0 ∧
        0 < P.invSkinDepth ∧ 0 < P.lightSpeedRatio) := by
  rfl

/-- Opposite-charge quasi-neutrality sign condition `Z_i * Z_e < 0`. -/
def TwoFluidParameters.IsQuasiNeutralSign (P : TwoFluidParameters) : Prop :=
  P.zI * P.zE < 0

/-- Definitional unfolding of `TwoFluidParameters.IsQuasiNeutralSign`. -/
theorem TwoFluidParameters.isQuasiNeutralSign_def (P : TwoFluidParameters) :
    P.IsQuasiNeutralSign = (P.zI * P.zE < 0) := by
  rfl

/-- Ion charge-to-mass ratio `Z_i / m_i`. -/
def TwoFluidParameters.alphaI (P : TwoFluidParameters) : ℝ :=
  P.zI / P.mI

/-- Definitional unfolding of `TwoFluidParameters.alphaI`. -/
theorem TwoFluidParameters.alphaI_def (P : TwoFluidParameters) :
    P.alphaI = P.zI / P.mI := by
  rfl

/-- Electron charge-to-mass ratio `Z_e / m_e`. -/
def TwoFluidParameters.alphaE (P : TwoFluidParameters) : ℝ :=
  P.zE / P.mE

/-- Definitional unfolding of `TwoFluidParameters.alphaE`. -/
theorem TwoFluidParameters.alphaE_def (P : TwoFluidParameters) :
    P.alphaE = P.zE / P.mE := by
  rfl

/-- Section 2 linear-stability benchmark parameters (`δ_p/L = 1`, `γ = 5/3`, `m_i = 1`,
`m_e = 1/1836`, `c₀/V_A = 1`, `Z_i = -Z_e = 1`). -/
def stabilityBenchmarkParameters : TwoFluidParameters where
  mI := 1
  mE := 1 / 1836
  zI := 1
  zE := -1
  gamma := 5 / 3
  invSkinDepth := 1
  lightSpeedRatio := 1

/-- Section 5 two-fluid Brio-Wu shocktube benchmark parameters (`Z_i = -Z_e = 10`). -/
def brioWuBenchmarkParameters : TwoFluidParameters where
  mI := 1
  mE := 1 / 1836
  zI := 10
  zE := -10
  gamma := 5 / 3
  invSkinDepth := 1
  lightSpeedRatio := 1
  muC := 1e-5
  kappaC := 1e-5
  rC := 1e-5
  qC := 1e-5
  ch := 1
  cp := 1

/-- Section 5 circularly polarized wave dispersion benchmark parameters (`Z_i = -Z_e = 1`). -/
def dispersionBenchmarkParameters : TwoFluidParameters where
  mI := 1
  mE := 1 / 1836
  zI := 1
  zE := -1
  gamma := 5 / 3
  invSkinDepth := 1
  lightSpeedRatio := 1
  muC := 1e-5
  kappaC := 1e-5
  rC := 1e-5
  qC := 1e-5
  ch := 1
  cp := 1

/-- The Section 2 benchmark parameters satisfy physical positivity and opposite-charge
quasi-neutrality. -/
theorem stabilityBenchmarkParameters_valid :
    stabilityBenchmarkParameters.IsPhysical ∧
      stabilityBenchmarkParameters.IsQuasiNeutralSign := by
  refine ⟨⟨by norm_num [stabilityBenchmarkParameters], by norm_num [stabilityBenchmarkParameters],
    by norm_num [stabilityBenchmarkParameters], by norm_num [stabilityBenchmarkParameters],
    by norm_num [stabilityBenchmarkParameters], by norm_num [stabilityBenchmarkParameters]⟩,
    by norm_num [TwoFluidParameters.IsQuasiNeutralSign, stabilityBenchmarkParameters]⟩

/-- The Section 5 dispersion benchmark parameters satisfy physical positivity and
opposite-charge quasi-neutrality. -/
theorem dispersionBenchmarkParameters_valid :
    dispersionBenchmarkParameters.IsPhysical ∧
      dispersionBenchmarkParameters.IsQuasiNeutralSign := by
  refine ⟨⟨by norm_num [dispersionBenchmarkParameters], by norm_num [dispersionBenchmarkParameters],
    by norm_num [dispersionBenchmarkParameters], by norm_num [dispersionBenchmarkParameters],
    by norm_num [dispersionBenchmarkParameters], by norm_num [dispersionBenchmarkParameters]⟩,
    by norm_num [TwoFluidParameters.IsQuasiNeutralSign, dispersionBenchmarkParameters]⟩

/-- Sixteen-component field vector `q = (ρ_i, p_i, e_i, ρ_e, p_e, e_e, E, B)` of the ideal
two-fluid plasma model. -/
@[ext]
structure IdealPlasmaFields (R : Type*) where
  /-- Ion mass density `ρ_i`. -/
  rhoI : R
  /-- Ion momentum density `p_i`. -/
  pI : Fin 3 → R
  /-- Ion total energy density `e_i`. -/
  eI : R
  /-- Electron mass density `ρ_e`. -/
  rhoE : R
  /-- Electron momentum density `p_e`. -/
  pE : Fin 3 → R
  /-- Electron total energy density `e_e`. -/
  eE : R
  /-- Electric field `E`. -/
  E : Fin 3 → R
  /-- Magnetic field `B`. -/
  B : Fin 3 → R

/-- Fluid velocity `u_α = p_α / ρ_α`. -/
def fluidVelocity (rho : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  rho⁻¹ • p

/-- Definitional unfolding of `fluidVelocity`. -/
theorem fluidVelocity_def (rho : ℝ) (p : Fin 3 → ℝ) : fluidVelocity rho p = rho⁻¹ • p := by rfl

/-- Fluid scalar pressure `P_α = U_α * (γ - 1)`. -/
def fluidPressure (gamma U : ℝ) : ℝ :=
  U * (gamma - 1)

/-- Definitional unfolding of `fluidPressure`. -/
theorem fluidPressure_def (gamma U : ℝ) : fluidPressure gamma U = U * (gamma - 1) := by rfl

/-- Fluid temperature `T_α = m_α * P_α / ρ_α`. -/
def fluidTemperature (m P rho : ℝ) : ℝ :=
  m * P / rho

/-- Definitional unfolding of `fluidTemperature`. -/
theorem fluidTemperature_def (m P rho : ℝ) : fluidTemperature m P rho = m * P / rho := by rfl

/-- Fluid total energy density `e_α = U_α + (1/2) * (p_α · u_α)`. -/
def totalEnergyDensity (U rho : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  U + (1 / 2 : ℝ) * (p ⬝ᵥ fluidVelocity rho p)

/-- Definitional unfolding of `totalEnergyDensity`. -/
theorem totalEnergyDensity_def (U rho : ℝ) (p : Fin 3 → ℝ) :
    totalEnergyDensity U rho p = U + (1 / 2 : ℝ) * (p ⬝ᵥ fluidVelocity rho p) := by
  rfl

/-- Charge density `ρ_c = (Z_i / m_i) * ρ_i + (Z_e / m_e) * ρ_e`. -/
def chargeDensity (P : TwoFluidParameters) (rhoI rhoE : ℝ) : ℝ :=
  P.alphaI * rhoI + P.alphaE * rhoE

/-- Definitional unfolding of `chargeDensity`. -/
theorem chargeDensity_def (P : TwoFluidParameters) (rhoI rhoE : ℝ) :
    chargeDensity P rhoI rhoE = P.alphaI * rhoI + P.alphaE * rhoE := by
  rfl

/-- Current density `j = (Z_i / m_i) * p_i + (Z_e / m_e) * p_e`. -/
def currentDensity (P : TwoFluidParameters) (pI pE : Fin 3 → ℝ) : Fin 3 → ℝ :=
  P.alphaI • pI + P.alphaE • pE

/-- Definitional unfolding of `currentDensity`. -/
theorem currentDensity_def (P : TwoFluidParameters) (pI pE : Fin 3 → ℝ) :
    currentDensity P pI pE = P.alphaI • pI + P.alphaE • pE := by
  rfl

/-- Viscous stress tensor `W(∇u) = ∇u + (∇u)^T - (2/3) * (tr ∇u) * I` (Section 2, line 98). -/
def viscousStressTensor (gradU : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  gradU + gradUᵀ - ((2 / 3 : ℝ) * gradU.trace) • 1

/-- Symmetry and tracelessness of `viscousStressTensor`. -/
theorem isSymm_and_trace_viscousStressTensor (gradU : Matrix (Fin 3) (Fin 3) ℝ) :
    (viscousStressTensor gradU).IsSymm ∧ (viscousStressTensor gradU).trace = 0 := by
  constructor
  · ext i j
    simp [viscousStressTensor, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
    ring
  · simp [viscousStressTensor, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_transpose,
      Matrix.trace_smul, Matrix.trace_one]
    ring

/-- Lorentz power identity: magnetic Lorentz force `(p × B)` does zero work against `u = p / ρ`. -/
theorem dotProduct_fluidVelocity_lorentz {rho : ℝ} (hrho : rho ≠ 0) (p E B : Fin 3 → ℝ) :
    fluidVelocity rho p ⬝ᵥ (rho • E + p ⨯₃ B) = p ⬝ᵥ E := by
  have horth : p ⬝ᵥ (p ⨯₃ B) = 0 := dot_self_cross p B
  simp only [fluidVelocity, smul_dotProduct, dotProduct_add, dotProduct_smul, horth, smul_eq_mul,
    mul_zero, add_zero]
  exact mul_inv_cancel_left₀ hrho (p ⬝ᵥ E)

/-- Pack an `IdealPlasmaFields R` into `Fin 16 → R` in block order
`[ρ_i, p_{i,0..2}, e_i, ρ_e, p_{e,0..2}, e_e, E_{0..2}, B_{0..2}]`. -/
def idealPlasmaFieldsToFin16 {R : Type*} (s : IdealPlasmaFields R) (i : Fin 16) : R :=
  match i.1 with
  | 0 => s.rhoI
  | 1 => s.pI 0
  | 2 => s.pI 1
  | 3 => s.pI 2
  | 4 => s.eI
  | 5 => s.rhoE
  | 6 => s.pE 0
  | 7 => s.pE 1
  | 8 => s.pE 2
  | 9 => s.eE
  | 10 => s.E 0
  | 11 => s.E 1
  | 12 => s.E 2
  | 13 => s.B 0
  | 14 => s.B 1
  | _ => s.B 2

/-- Definitional unfolding of `idealPlasmaFieldsToFin16`. -/
theorem idealPlasmaFieldsToFin16_def {R : Type*} (s : IdealPlasmaFields R) (i : Fin 16) :
    idealPlasmaFieldsToFin16 s i =
      match i.1 with
      | 0 => s.rhoI
      | 1 => s.pI 0
      | 2 => s.pI 1
      | 3 => s.pI 2
      | 4 => s.eI
      | 5 => s.rhoE
      | 6 => s.pE 0
      | 7 => s.pE 1
      | 8 => s.pE 2
      | 9 => s.eE
      | 10 => s.E 0
      | 11 => s.E 1
      | 12 => s.E 2
      | 13 => s.B 0
      | 14 => s.B 1
      | _ => s.B 2 := by
  rfl

/-- Unpack `Fin 16 → R` into an `IdealPlasmaFields R` with definitionally reduced projections. -/
def idealPlasmaFieldsOfFin16 {R : Type*} (q : Fin 16 → R) : IdealPlasmaFields R where
  rhoI := q 0
  pI := fun k ↦ match k.1 with | 0 => q 1 | 1 => q 2 | _ => q 3
  eI := q 4
  rhoE := q 5
  pE := fun k ↦ match k.1 with | 0 => q 6 | 1 => q 7 | _ => q 8
  eE := q 9
  E := fun k ↦ match k.1 with | 0 => q 10 | 1 => q 11 | _ => q 12
  B := fun k ↦ match k.1 with | 0 => q 13 | 1 => q 14 | _ => q 15

/-- Definitional unfolding of `idealPlasmaFieldsOfFin16`. -/
theorem idealPlasmaFieldsOfFin16_def {R : Type*} (q : Fin 16 → R) :
    idealPlasmaFieldsOfFin16 q =
      { rhoI := q 0
        pI := fun k ↦ match k.1 with | 0 => q 1 | 1 => q 2 | _ => q 3
        eI := q 4
        rhoE := q 5
        pE := fun k ↦ match k.1 with | 0 => q 6 | 1 => q 7 | _ => q 8
        eE := q 9
        E := fun k ↦ match k.1 with | 0 => q 10 | 1 => q 11 | _ => q 12
        B := fun k ↦ match k.1 with | 0 => q 13 | 1 => q 14 | _ => q 15 } := by
  rfl

@[simp]
theorem idealPlasmaFieldsOfFin16_toFin16 {R : Type*} (s : IdealPlasmaFields R) :
    idealPlasmaFieldsOfFin16 (idealPlasmaFieldsToFin16 s) = s := by
  ext k <;> try rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl

@[simp]
theorem idealPlasmaFieldsToFin16_ofFin16 {R : Type*} (q : Fin 16 → R) :
    idealPlasmaFieldsToFin16 (idealPlasmaFieldsOfFin16 q) = q := by
  ext i
  fin_cases i <;> rfl

/-- Equivalence `IdealPlasmaFields R ≃ (Fin 16 → R)`. -/
def idealPlasmaFieldsEquivFin16 (R : Type*) : IdealPlasmaFields R ≃ (Fin 16 → R) where
  toFun := idealPlasmaFieldsToFin16
  invFun := idealPlasmaFieldsOfFin16
  left_inv := idealPlasmaFieldsOfFin16_toFin16
  right_inv := idealPlasmaFieldsToFin16_ofFin16

@[simp]
theorem idealPlasmaFieldsEquivFin16_apply {R : Type*} (s : IdealPlasmaFields R) :
    idealPlasmaFieldsEquivFin16 R s = idealPlasmaFieldsToFin16 s := by
  rfl

@[simp]
theorem idealPlasmaFieldsEquivFin16_symm_apply {R : Type*} (q : Fin 16 → R) :
    (idealPlasmaFieldsEquivFin16 R).symm q = idealPlasmaFieldsOfFin16 q := by
  rfl

/-! ### Ideal Two-Fluid Source Vector and Exact Jacobians -/

/-- Source term `S(q)` of the ideal two-fluid plasma PDE system evaluated on
`IdealPlasmaFields ℝ`. -/
def idealSourceFields (P : TwoFluidParameters) (s : IdealPlasmaFields ℝ) :
    IdealPlasmaFields ℝ where
  rhoI := 0
  pI := (P.alphaI * P.invSkinDepth) • (s.rhoI • s.E + s.pI ⨯₃ s.B)
  eI := (P.alphaI * P.invSkinDepth) * (s.pI ⬝ᵥ s.E)
  rhoE := 0
  pE := (P.alphaE * P.invSkinDepth) • (s.rhoE • s.E + s.pE ⨯₃ s.B)
  eE := (P.alphaE * P.invSkinDepth) * (s.pE ⬝ᵥ s.E)
  E := -((P.lightSpeedRatio ^ 2 * P.invSkinDepth) • currentDensity P s.pI s.pE)
  B := 0

/-- Definitional unfolding of `idealSourceFields`. -/
theorem idealSourceFields_def (P : TwoFluidParameters) (s : IdealPlasmaFields ℝ) :
    idealSourceFields P s =
      { rhoI := 0
        pI := (P.alphaI * P.invSkinDepth) • (s.rhoI • s.E + s.pI ⨯₃ s.B)
        eI := (P.alphaI * P.invSkinDepth) * (s.pI ⬝ᵥ s.E)
        rhoE := 0
        pE := (P.alphaE * P.invSkinDepth) • (s.rhoE • s.E + s.pE ⨯₃ s.B)
        eE := (P.alphaE * P.invSkinDepth) * (s.pE ⬝ᵥ s.E)
        E := -((P.lightSpeedRatio ^ 2 * P.invSkinDepth) • currentDensity P s.pI s.pE)
        B := 0 } := by
  rfl

/-- Ideal two-fluid source map `S : (Fin 16 → ℝ) → (Fin 16 → ℝ)`. -/
def idealSourceVec (P : TwoFluidParameters) (q : Fin 16 → ℝ) : Fin 16 → ℝ :=
  idealPlasmaFieldsToFin16 (idealSourceFields P (idealPlasmaFieldsOfFin16 q))

/-- Definitional unfolding of `idealSourceVec`. -/
theorem idealSourceVec_def (P : TwoFluidParameters) (q : Fin 16 → ℝ) :
    idealSourceVec P q =
      idealPlasmaFieldsToFin16 (idealSourceFields P (idealPlasmaFieldsOfFin16 q)) := by
  rfl

/-- The `9 × 9` coupled `(p_i, p_e, E)` Jacobian block of the ideal two-fluid plasma source term
on `((Fin 3 ⊕ Fin 3) ⊕ Fin 3)`. Notice `p ⨯₃ B = -(B ⨯₃ p) = -(crossProductMatrix ℝ B) *ᵥ p`. -/
def sourceJacobian9 (P : TwoFluidParameters) (rhoI rhoE : ℝ) (B : Fin 3 → ℝ) :
    Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ℝ :=
  let cI := P.alphaI * P.invSkinDepth
  let cE := P.alphaE * P.invSkinDepth
  let cEM := -(P.lightSpeedRatio ^ 2 * P.invSkinDepth)
  fromBlocks3
    (-(cI • TauCeti.crossProductMatrix ℝ B)) 0 ((cI * rhoI) • 1)
    0 (-(cE • TauCeti.crossProductMatrix ℝ B)) ((cE * rhoE) • 1)
    ((cEM * P.alphaI) • 1) ((cEM * P.alphaE) • 1) 0

/-- Definitional unfolding of `sourceJacobian9`. -/
theorem sourceJacobian9_def (P : TwoFluidParameters) (rhoI rhoE : ℝ) (B : Fin 3 → ℝ) :
    sourceJacobian9 P rhoI rhoE B =
      fromBlocks3
        (-((P.alphaI * P.invSkinDepth) • TauCeti.crossProductMatrix ℝ B))
        0
        ((P.alphaI * P.invSkinDepth * rhoI) • 1)
        0
        (-((P.alphaE * P.invSkinDepth) • TauCeti.crossProductMatrix ℝ B))
        ((P.alphaE * P.invSkinDepth * rhoE) • 1)
        ((-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaI) • 1)
        ((-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaE) • 1)
        0 := by
  rfl

/-- Map active `((Fin 3 ⊕ Fin 3) ⊕ Fin 3)` indices of `sourceJacobian9` into `Fin 16`. -/
def activeIdxToFin16 : (Fin 3 ⊕ Fin 3) ⊕ Fin 3 → Fin 16
  | Sum.inl (Sum.inl k) => match k.1 with | 0 => 1 | 1 => 2 | _ => 3
  | Sum.inl (Sum.inr k) => match k.1 with | 0 => 6 | 1 => 7 | _ => 8
  | Sum.inr k => match k.1 with | 0 => 10 | 1 => 11 | _ => 12

/-- Definitional unfolding of `activeIdxToFin16`. -/
theorem activeIdxToFin16_def (a : (Fin 3 ⊕ Fin 3) ⊕ Fin 3) :
    activeIdxToFin16 a =
      match a with
      | Sum.inl (Sum.inl k) => match k.1 with | 0 => 1 | 1 => 2 | _ => 3
      | Sum.inl (Sum.inr k) => match k.1 with | 0 => 6 | 1 => 7 | _ => 8
      | Sum.inr k => match k.1 with | 0 => 10 | 1 => 11 | _ => 12 := by
  cases a with
  | inl a => cases a <;> rfl
  | inr k => rfl

/-- Explicit continuous linear map representing the Fréchet derivative of `idealSourceVec P` at
`q : Fin 16 → ℝ`. -/
def idealSourceLinDeriv (P : TwoFluidParameters) (q : Fin 16 → ℝ) :
    (Fin 16 → ℝ) →L[ℝ] (Fin 16 → ℝ) :=
  let s := idealPlasmaFieldsOfFin16 q
  let cI := P.alphaI * P.invSkinDepth
  let cE := P.alphaE * P.invSkinDepth
  let cEM := -(P.lightSpeedRatio ^ 2 * P.invSkinDepth)
  let fn : (Fin 16 → ℝ) → (Fin 16 → ℝ) := fun v ↦
    let dv := idealPlasmaFieldsOfFin16 v
    idealPlasmaFieldsToFin16
      { rhoI := 0
        pI := cI • (dv.rhoI • s.E + s.rhoI • dv.E + dv.pI ⨯₃ s.B + s.pI ⨯₃ dv.B)
        eI := cI * (dv.pI ⬝ᵥ s.E + s.pI ⬝ᵥ dv.E)
        rhoE := 0
        pE := cE • (dv.rhoE • s.E + s.rhoE • dv.E + dv.pE ⨯₃ s.B + s.pE ⨯₃ dv.B)
        eE := cE * (dv.pE ⬝ᵥ s.E + s.pE ⬝ᵥ dv.E)
        E := cEM • currentDensity P dv.pI dv.pE
        B := 0 }
  let L : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) :=
    { toFun := fn
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;>
          simp only [fn, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16, currentDensity,
            Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dotProduct,
            Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one] <;>
          ring
      map_smul' := fun r v ↦ by
        ext i
        fin_cases i <;>
          simp only [fn, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16, currentDensity,
            Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dotProduct,
            Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one] <;>
          ring }
  L.toContinuousLinearMap

/-- Evaluation of `idealSourceLinDeriv` on a perturbation vector `v`. -/
theorem idealSourceLinDeriv_apply (P : TwoFluidParameters) (q v : Fin 16 → ℝ) :
    idealSourceLinDeriv P q v =
      let s := idealPlasmaFieldsOfFin16 q
      let dv := idealPlasmaFieldsOfFin16 v
      let cI := P.alphaI * P.invSkinDepth
      let cE := P.alphaE * P.invSkinDepth
      let cEM := -(P.lightSpeedRatio ^ 2 * P.invSkinDepth)
      idealPlasmaFieldsToFin16
        { rhoI := 0
          pI := cI • (dv.rhoI • s.E + s.rhoI • dv.E + dv.pI ⨯₃ s.B + s.pI ⨯₃ dv.B)
          eI := cI * (dv.pI ⬝ᵥ s.E + s.pI ⬝ᵥ dv.E)
          rhoE := 0
          pE := cE • (dv.rhoE • s.E + s.rhoE • dv.E + dv.pE ⨯₃ s.B + s.pE ⨯₃ dv.B)
          eE := cE * (dv.pE ⬝ᵥ s.E + s.pE ⬝ᵥ dv.E)
          E := cEM • currentDensity P dv.pI dv.pE
          B := 0 } := by
  rfl

/-- Exact `16 × 16` Jacobian `J_S(q) = ∂S/∂q` of `idealSourceVec P` at state `q`. -/
def sourceJacobian16 (P : TwoFluidParameters) (q : Fin 16 → ℝ) :
    Matrix (Fin 16) (Fin 16) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin 16)) (Pi.basisFun ℝ (Fin 16))
    (fderiv ℝ (idealSourceVec P) q)

/-- Definitional unfolding of `sourceJacobian16`. -/
theorem sourceJacobian16_def (P : TwoFluidParameters) (q : Fin 16 → ℝ) :
    sourceJacobian16 P q =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 16)) (Pi.basisFun ℝ (Fin 16))
        (fderiv ℝ (idealSourceVec P) q) := by
  rfl

private lemma hasFDerivAt_lorentzComp (q : Fin 16 → ℝ) (c : ℝ) (r e a b d f : Fin 16) :
    HasFDerivAt (fun x : Fin 16 → ℝ ↦ c * (x r * x e + (x a * x b - x d * x f)))
      (c • (q r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) e +
            q e • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) r +
            (q a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) b +
             q b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) a -
             (q d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) f +
              q f • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) d)))) q := by
  let hp (k : Fin 16) : HasFDerivAt (fun x : Fin 16 → ℝ ↦ x k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) k) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) k).hasFDerivAt
  exact ((((hp r).mul (hp e)).add (((hp a).mul (hp b)).sub ((hp d).mul (hp f)))).const_smul
    c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul])

private lemma hasFDerivAt_energyComp (q : Fin 16 → ℝ) (c : ℝ) (p0 p1 p2 e0 e1 e2 : Fin 16) :
    HasFDerivAt (fun x : Fin 16 → ℝ ↦ c * (x p0 * x e0 + x p1 * x e1 + x p2 * x e2))
      (c • (q p0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) e0 +
            q e0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) p0 +
            (q p1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) e1 +
             q e1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) p1) +
            (q p2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) e2 +
             q e2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) p2))) q := by
  let hp (k : Fin 16) : HasFDerivAt (fun x : Fin 16 → ℝ ↦ x k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) k) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) k).hasFDerivAt
  exact (((((hp p0).mul (hp e0)).add ((hp p1).mul (hp e1))).add
    ((hp p2).mul (hp e2))).const_smul c).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul])

private lemma hasFDerivAt_currentComp (q : Fin 16 → ℝ) (c aI aE : ℝ) (iI iE : Fin 16) :
    HasFDerivAt (fun x : Fin 16 → ℝ ↦ c * (aI * x iI + aE * x iE))
      (c • (aI • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) iI +
            aE • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) iE)) q := by
  let hp (k : Fin 16) : HasFDerivAt (fun x : Fin 16 → ℝ ↦ x k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) k) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) k).hasFDerivAt
  exact ((((hp iI).const_smul aI).add ((hp iE).const_smul aE)).const_smul
    c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul])

/-- `idealSourceVec P` is Fréchet differentiable at every `q : Fin 16 → ℝ` with explicit Jacobian
derivative `idealSourceLinDeriv P q`. -/
theorem hasFDerivAt_idealSourceVec (P : TwoFluidParameters) (q : Fin 16 → ℝ) :
    HasFDerivAt (idealSourceVec P) (idealSourceLinDeriv P q) q := by
  have hcomp : ∀ i : Fin 16, HasFDerivAt (fun x ↦ idealSourceVec P x i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) i).comp
        (idealSourceLinDeriv P q)) q := by
    intro i
    fin_cases i
    · exact (hasFDerivAt_const (0 : ℝ) q).congr_fderiv (by
        ext v; simp [idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16]) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16])
    · refine ((hasFDerivAt_lorentzComp q (P.alphaI * P.invSkinDepth) 0 10 2 15 3 14).congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          smul_apply, add_apply, sub_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
          cross_apply, Matrix.cons_val_zero, Fin.isValue, Fin.val_zero, Fin.val_one]
        ring
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
          Matrix.cons_val_zero, Fin.isValue, Fin.val_zero, Fin.val_one]
    · refine ((hasFDerivAt_lorentzComp q (P.alphaI * P.invSkinDepth) 0 11 3 13 1 15).congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          smul_apply, add_apply, sub_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
          cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, Fin.val_zero,
          Fin.val_one]
        ring
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, Fin.val_zero, Fin.val_one]
    · refine ((hasFDerivAt_lorentzComp q (P.alphaI * P.invSkinDepth) 0 12 1 14 2 13).congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          smul_apply, add_apply, sub_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
          cross_apply, Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one]
        ring
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
          Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one]
    · refine ((hasFDerivAt_energyComp q (P.alphaI * P.invSkinDepth) 1 2 3 10 11 12).congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          smul_apply, add_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three, Fin.isValue,
          Fin.val_zero, Fin.val_one]
        ring
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.val_zero,
          Fin.val_one]
    · exact (hasFDerivAt_const (0 : ℝ) q).congr_fderiv (by
        ext v; simp [idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16]) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16])
    · refine ((hasFDerivAt_lorentzComp q (P.alphaE * P.invSkinDepth) 5 10 7 15 8 14).congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          smul_apply, add_apply, sub_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
          cross_apply, Matrix.cons_val_zero, Fin.isValue, Fin.val_zero, Fin.val_one]
        ring
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
          Matrix.cons_val_zero, Fin.isValue, Fin.val_zero, Fin.val_one]
    · refine ((hasFDerivAt_lorentzComp q (P.alphaE * P.invSkinDepth) 5 11 8 13 6 15).congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          smul_apply, add_apply, sub_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
          cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, Fin.val_zero,
          Fin.val_one]
        ring
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, Fin.val_zero, Fin.val_one]
    · refine ((hasFDerivAt_lorentzComp q (P.alphaE * P.invSkinDepth) 5 12 6 14 7 13).congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          smul_apply, add_apply, sub_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
          cross_apply, Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one]
        ring
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
          Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one]
    · refine ((hasFDerivAt_energyComp q (P.alphaE * P.invSkinDepth) 6 7 8 10 11 12).congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          smul_apply, add_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three, Fin.isValue,
          Fin.val_zero, Fin.val_one]
        ring
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.val_zero,
          Fin.val_one]
    · refine ((hasFDerivAt_currentComp q (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth))
        P.alphaI P.alphaE 1 6).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          currentDensity, smul_apply, add_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
          Fin.isValue, Fin.val_zero]
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, currentDensity, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, Fin.isValue, Fin.val_zero]
        ring
    · refine ((hasFDerivAt_currentComp q (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth))
        P.alphaI P.alphaE 2 7).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          currentDensity, smul_apply, add_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
          Fin.isValue, Fin.val_one]
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, currentDensity, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, Fin.isValue, Fin.val_one]
        ring
    · refine ((hasFDerivAt_currentComp q (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth))
        P.alphaI P.alphaE 3 8).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16, idealPlasmaFieldsOfFin16,
          currentDensity, smul_apply, add_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
          Fin.isValue]
      · simp only [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16,
          idealPlasmaFieldsOfFin16, currentDensity, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, Fin.isValue]
        ring
    · exact (hasFDerivAt_const (0 : ℝ) q).congr_fderiv (by
        ext v; simp [idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16]) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16])
    · exact (hasFDerivAt_const (0 : ℝ) q).congr_fderiv (by
        ext v; simp [idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16]) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16])
    · exact (hasFDerivAt_const (0 : ℝ) q).congr_fderiv (by
        ext v; simp [idealSourceLinDeriv_apply, idealPlasmaFieldsToFin16]) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [idealSourceVec_def, idealSourceFields_def, idealPlasmaFieldsToFin16])
  have hpi := hasFDerivAt_pi.mpr hcomp
  refine hpi.congr_fderiv ?_
  ext v i
  simp

/-- Exact `mulVec` action of `sourceJacobian16 P q` on a perturbation vector `v`. -/
@[simp]
theorem sourceJacobian16_mulVec (P : TwoFluidParameters) (q v : Fin 16 → ℝ) :
    sourceJacobian16 P q *ᵥ v = idealSourceLinDeriv P q v := by
  rw [sourceJacobian16_def, (hasFDerivAt_idealSourceVec P q).fderiv]
  simp

/-- Entries of `sourceJacobian16 P q` equal `(idealSourceLinDeriv P q (Pi.single j 1)) i`. -/
@[simp]
theorem sourceJacobian16_apply (P : TwoFluidParameters) (q : Fin 16 → ℝ) (i j : Fin 16) :
    sourceJacobian16 P q i j = idealSourceLinDeriv P q (Pi.single j 1) i := by
  have h := congr_fun (sourceJacobian16_mulVec P q (Pi.single j 1)) i
  simpa [mulVec_single, mul_one] using h

private lemma idealPlasmaFieldsOfFin16_single_inl_inl (l : Fin 3) :
    idealPlasmaFieldsOfFin16 (Pi.single (activeIdxToFin16 (Sum.inl (Sum.inl l))) (1 : ℝ)) =
      { rhoI := 0, pI := Pi.single l 1, eI := 0,
        rhoE := 0, pE := 0, eE := 0, E := 0, B := 0 } := by
  ext k <;> fin_cases l <;> try (fin_cases k <;> simp [activeIdxToFin16, idealPlasmaFieldsOfFin16])
  all_goals simp [activeIdxToFin16, idealPlasmaFieldsOfFin16]

private lemma idealPlasmaFieldsOfFin16_single_inl_inr (l : Fin 3) :
    idealPlasmaFieldsOfFin16 (Pi.single (activeIdxToFin16 (Sum.inl (Sum.inr l))) (1 : ℝ)) =
      { rhoI := 0, pI := 0, eI := 0,
        rhoE := 0, pE := Pi.single l 1, eE := 0, E := 0, B := 0 } := by
  ext k <;> fin_cases l <;> try (fin_cases k <;> simp [activeIdxToFin16, idealPlasmaFieldsOfFin16])
  all_goals simp [activeIdxToFin16, idealPlasmaFieldsOfFin16]

private lemma idealPlasmaFieldsOfFin16_single_inr (l : Fin 3) :
    idealPlasmaFieldsOfFin16 (Pi.single (activeIdxToFin16 (Sum.inr l)) (1 : ℝ)) =
      { rhoI := 0, pI := 0, eI := 0,
        rhoE := 0, pE := 0, eE := 0, E := Pi.single l 1, B := 0 } := by
  ext k <;> fin_cases l <;> try (fin_cases k <;> simp [activeIdxToFin16, idealPlasmaFieldsOfFin16])
  all_goals simp [activeIdxToFin16, idealPlasmaFieldsOfFin16]

private lemma idealPlasmaFieldsToFin16_active_inl_inl (s : IdealPlasmaFields ℝ) (k : Fin 3) :
    idealPlasmaFieldsToFin16 s (activeIdxToFin16 (Sum.inl (Sum.inl k))) = s.pI k := by
  fin_cases k <;> rfl

private lemma idealPlasmaFieldsToFin16_active_inl_inr (s : IdealPlasmaFields ℝ) (k : Fin 3) :
    idealPlasmaFieldsToFin16 s (activeIdxToFin16 (Sum.inl (Sum.inr k))) = s.pE k := by
  fin_cases k <;> rfl

private lemma idealPlasmaFieldsToFin16_active_inr (s : IdealPlasmaFields ℝ) (k : Fin 3) :
    idealPlasmaFieldsToFin16 s (activeIdxToFin16 (Sum.inr k)) = s.E k := by
  fin_cases k <;> rfl

/-- Active `(p_i, p_e, E)` subblock of `sourceJacobian16 P q` equals `sourceJacobian9`. -/
theorem sourceJacobian16_active_eq (P : TwoFluidParameters) (q : Fin 16 → ℝ)
    (a b : (Fin 3 ⊕ Fin 3) ⊕ Fin 3) :
    sourceJacobian16 P q (activeIdxToFin16 a) (activeIdxToFin16 b) =
      sourceJacobian9 P (idealPlasmaFieldsOfFin16 q).rhoI (idealPlasmaFieldsOfFin16 q).rhoE
        (idealPlasmaFieldsOfFin16 q).B a b := by
  rw [sourceJacobian16_apply, idealSourceLinDeriv_apply, sourceJacobian9_def]
  rcases a with (k | k) | k <;> rcases b with (l | l) | l
  · rw [idealPlasmaFieldsOfFin16_single_inl_inl, idealPlasmaFieldsToFin16_active_inl_inl]
    simp only [fromBlocks3_apply₁₁, zero_smul, zero_add, map_zero, add_zero, Pi.smul_apply,
      smul_eq_mul, Matrix.neg_apply, Matrix.smul_apply, smul_zero]
    fin_cases k <;> fin_cases l <;>
      simp [TauCeti.crossProductMatrix_apply, cross_apply]
  · rw [idealPlasmaFieldsOfFin16_single_inl_inr, idealPlasmaFieldsToFin16_active_inl_inl]
    simp
  · rw [idealPlasmaFieldsOfFin16_single_inr, idealPlasmaFieldsToFin16_active_inl_inl]
    simp [Matrix.one_apply, Pi.single_apply]
  · rw [idealPlasmaFieldsOfFin16_single_inl_inl, idealPlasmaFieldsToFin16_active_inl_inr]
    simp
  · rw [idealPlasmaFieldsOfFin16_single_inl_inr, idealPlasmaFieldsToFin16_active_inl_inr]
    simp only [fromBlocks3_apply₂₂, zero_smul, zero_add, map_zero, add_zero, Pi.smul_apply,
      smul_eq_mul, Matrix.neg_apply, Matrix.smul_apply, smul_zero]
    fin_cases k <;> fin_cases l <;>
      simp [TauCeti.crossProductMatrix_apply, cross_apply]
  · rw [idealPlasmaFieldsOfFin16_single_inr, idealPlasmaFieldsToFin16_active_inl_inr]
    simp [Matrix.one_apply, Pi.single_apply]
  · rw [idealPlasmaFieldsOfFin16_single_inl_inl, idealPlasmaFieldsToFin16_active_inr]
    simp [currentDensity, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> ring
  · rw [idealPlasmaFieldsOfFin16_single_inl_inr, idealPlasmaFieldsToFin16_active_inr]
    simp [currentDensity, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> ring
  · rw [idealPlasmaFieldsOfFin16_single_inr, idealPlasmaFieldsToFin16_active_inr]
    simp [currentDensity]

/-- Rows of `sourceJacobian16 P q` for `ρ_i, ρ_e, B` vanish identically. -/
theorem sourceJacobian16_conserved_row_zero (P : TwoFluidParameters) (q : Fin 16 → ℝ)
    {i : Fin 16} (hi : i = 0 ∨ i = 5 ∨ i = 13 ∨ i = 14 ∨ i = 15) (j : Fin 16) :
    sourceJacobian16 P q i j = 0 := by
  rw [sourceJacobian16_apply, idealSourceLinDeriv_apply]
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Columns of `sourceJacobian16 P q` for `e_i, e_e` vanish identically. -/
theorem sourceJacobian16_energy_col_zero (P : TwoFluidParameters) (q : Fin 16 → ℝ)
    (i : Fin 16) {j : Fin 16} (hj : j = 4 ∨ j = 9) :
    sourceJacobian16 P q i j = 0 := by
  have h4 : idealPlasmaFieldsOfFin16 (Pi.single (4 : Fin 16) (1 : ℝ)) =
      { rhoI := 0, pI := 0, eI := 1, rhoE := 0, pE := 0, eE := 0, E := 0, B := 0 } := by
    ext k <;> try rfl
    all_goals fin_cases k <;> rfl
  have h9 : idealPlasmaFieldsOfFin16 (Pi.single (9 : Fin 16) (1 : ℝ)) =
      { rhoI := 0, pI := 0, eI := 0, rhoE := 0, pE := 0, eE := 1, E := 0, B := 0 } := by
    ext k <;> try rfl
    all_goals fin_cases k <;> rfl
  rw [sourceJacobian16_apply, idealSourceLinDeriv_apply]
  rcases hj with rfl | rfl
  · rw [h4]
    simp only [zero_smul, map_zero, LinearMap.zero_apply, add_zero, zero_dotProduct,
      dotProduct_zero, mul_zero, smul_zero, currentDensity]
    fin_cases i <;> simp [idealPlasmaFieldsToFin16]
  · rw [h9]
    simp only [zero_smul, map_zero, LinearMap.zero_apply, add_zero, zero_dotProduct,
      dotProduct_zero, mul_zero, smul_zero, currentDensity]
    fin_cases i <;> simp [idealPlasmaFieldsToFin16]

/-! ### Plasma/Cyclotron Frequencies, `Γ_a`, `Γ_b`, and Characteristic Cubics -/

/-- Ion plasma frequency squared `ω_{p,i}^2 = ρ_i * (Z_i / m_i)^2` (since `ρ_i = n_i * m_i`). -/
def plasmaFreqSqI (P : TwoFluidParameters) (rhoI : ℝ) : ℝ :=
  rhoI * P.alphaI ^ 2

/-- Definitional unfolding of `plasmaFreqSqI`. -/
theorem plasmaFreqSqI_def (P : TwoFluidParameters) (rhoI : ℝ) :
    plasmaFreqSqI P rhoI = rhoI * P.alphaI ^ 2 := by
  rfl

/-- Electron plasma frequency squared `ω_{p,e}^2 = ρ_e * (Z_e / m_e)^2`. -/
def plasmaFreqSqE (P : TwoFluidParameters) (rhoE : ℝ) : ℝ :=
  rhoE * P.alphaE ^ 2

/-- Definitional unfolding of `plasmaFreqSqE`. -/
theorem plasmaFreqSqE_def (P : TwoFluidParameters) (rhoE : ℝ) :
    plasmaFreqSqE P rhoE = rhoE * P.alphaE ^ 2 := by
  rfl

/-- Ion cyclotron frequency magnitude `ω_{c,i} = |Z_i / m_i| * ‖B‖_2`. -/
def cyclotronFreqI (P : TwoFluidParameters) (B : Fin 3 → ℝ) : ℝ :=
  |P.alphaI| * Real.sqrt (B ⬝ᵥ B)

/-- Definitional unfolding of `cyclotronFreqI`. -/
theorem cyclotronFreqI_def (P : TwoFluidParameters) (B : Fin 3 → ℝ) :
    cyclotronFreqI P B = |P.alphaI| * Real.sqrt (B ⬝ᵥ B) := by
  rfl

/-- Electron cyclotron frequency magnitude `ω_{c,e} = |Z_e / m_e| * ‖B‖_2`. -/
def cyclotronFreqE (P : TwoFluidParameters) (B : Fin 3 → ℝ) : ℝ :=
  |P.alphaE| * Real.sqrt (B ⬝ᵥ B)

/-- Definitional unfolding of `cyclotronFreqE`. -/
theorem cyclotronFreqE_def (P : TwoFluidParameters) (B : Fin 3 → ℝ) :
    cyclotronFreqE P B = |P.alphaE| * Real.sqrt (B ⬝ᵥ B) := by
  rfl

/-- Combined parameter `ω_p τ = (c₀ / V_A) * (L / δ_p)`. -/
def omegaPTau (P : TwoFluidParameters) : ℝ :=
  P.lightSpeedRatio * P.invSkinDepth

/-- Definitional unfolding of `omegaPTau`. -/
theorem omegaPTau_def (P : TwoFluidParameters) :
    omegaPTau P = P.lightSpeedRatio * P.invSkinDepth := by
  rfl

end

end

end Papers.arxiv_2405_02182
