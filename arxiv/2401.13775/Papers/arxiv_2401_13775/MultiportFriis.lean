module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl F. Warnick, Frederic Broyde, Lukas
   Jelinek, Miloslav Capek, Evelyne Clavelier, "Generalized Friis Transmission Formula Using
   Active Antenna Available Power and Unnamed Power Gain", arXiv:2401.13775 (v1),
   https://arxiv.org/abs/2401.13775, DOI: https://doi.org/10.1109/TAP.2024.3427400. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.13775/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2401_13775.OpenCircuitFriis

/-!
# Generalized Friis Transmission Formulas for Multiport Communication Systems

Formalization of the generalized Friis transmission formulas for multiport antenna systems
terminated with arbitrary source and load impedance networks `Z_s1` and `Z_s2`:

1. **Loaded array input impedances (`inputImpedance₁`, `inputImpedance₂`)**: coupled input
   impedance matrices looking into arrays 1 and 2, together with symmetry preservation under
   reciprocity (`isSymm_inputImpedance₁`, `isSymm_inputImpedance₂`).
2. **Transfer matrices and loaded receiver chain (`transferMatrixA`, `transferMatrixB`,
   `sourceCurrentA`, `sourceCurrentB`, `openCircuitVoltageA`, `openCircuitVoltageB`,
   `loadedVoltage₂`, `receiverGainMatrix`, `equivalentOpenCircuitWeights`)**: KVL source-to-port
   relations, equivalence of beamformed loaded output voltage with equivalent open-circuit
   beamformer weights (`beamOutputVoltage_loaded_eq_openCircuit`), and the reciprocity transpose
   identity `M_Aᵀ = M_B` (`transferMatrixA_transpose_eq_transferMatrixB`).
3. **Multiport active available power, active antenna unnamed power gain, and link-direction
   symmetry (`weightedInner`, `activeAvailablePowerMultiport`,
   `activeUnnamedPowerGainFromVoltagesA`, `activeUnnamedPowerGainFromVoltagesB`,
   `activeUnnamedPowerGainFromCurrents`)**: bivariate Rayleigh quotient representation, unit
   input-power normalization, and link-direction symmetry `G_AU^a = G_BU^a` under conjugate
   transmit-receive pattern matching (`activeUnnamedPowerGain_reciprocity_currents`,
   `activeUnnamedPowerGain_reciprocity_sources`).

## Main declarations

- `Papers.«arxiv-2401.13775».inputImpedance₁` (`inputImpedance₁_def`),
  `Papers.«arxiv-2401.13775».inputImpedance₂` (`inputImpedance₂_def`)
- `Papers.«arxiv-2401.13775».isSymm_inputImpedance₁`,
  `Papers.«arxiv-2401.13775».isSymm_inputImpedance₂`
- `Papers.«arxiv-2401.13775».transferMatrixA`, `Papers.«arxiv-2401.13775».transferMatrixB`
- `Papers.«arxiv-2401.13775».transferMatrixA_transpose_eq_transferMatrixB`
- `Papers.«arxiv-2401.13775».loadedVoltage₂` (`loadedVoltage₂_def`),
  `Papers.«arxiv-2401.13775».beamOutputVoltage_loaded_eq_openCircuit`
- `Papers.«arxiv-2401.13775».activeAvailablePowerMultiport`,
  `Papers.«arxiv-2401.13775».activeUnnamedPowerGainFromVoltagesA`,
  `Papers.«arxiv-2401.13775».activeUnnamedPowerGainFromCurrents`
- `Papers.«arxiv-2401.13775».activeUnnamedPowerGain_reciprocity_currents`,
  `Papers.«arxiv-2401.13775».activeUnnamedPowerGain_reciprocity_sources`
-/

public section

namespace Papers.arxiv_2401_13775

open scoped Matrix

section InputImpedances

/-- Input impedance matrix `Z_in,1 = Z₁₁ - Z₁₂ (Z_s2 + Z₂₂)⁻¹ Z₂₁` looking into array 1 when
array 2 is terminated by load impedance matrix `Z_s2`. -/
noncomputable def inputImpedance₁ {n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) : Matrix n₁ n₁ ℂ :=
  Z₁₁ - Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * Z₂₁

/-- Unfolding lemma for `inputImpedance₁`. -/
theorem inputImpedance₁_def {n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) :
    inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2 = Z₁₁ - Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * Z₂₁ := by
  rfl

/-- Input impedance matrix `Z_in,2 = Z₂₂ - Z₂₁ (Z_s1 + Z₁₁)⁻¹ Z₁₂` looking into array 2 when
array 1 is terminated by source or load impedance matrix `Z_s1`. -/
noncomputable def inputImpedance₂ {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) : Matrix n₂ n₂ ℂ :=
  Z₂₂ - Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * Z₁₂

/-- Unfolding lemma for `inputImpedance₂`. -/
theorem inputImpedance₂_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) :
    inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ = Z₂₂ - Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * Z₁₂ := by
  rfl

/-- Under reciprocity (`Z₁₁`, `Z₂₂`, and `Z_s2` complex symmetric and `Z₂₁ = Z₁₂ᵀ`), the input
impedance matrix `inputImpedance₁` looking into array 1 is complex symmetric. -/
theorem isSymm_inputImpedance₁ {n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (h₁₁ : Z₁₁.IsSymm) (h₂₂ : Z₂₂.IsSymm) (h₂₁ : Z₂₁ = Z₁₂ᵀ) (hs₂ : Z_s2.IsSymm) :
    (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).IsSymm := by
  rw [Matrix.IsSymm, inputImpedance₁_def, Matrix.transpose_sub, h₁₁.eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_add, hs₂.eq, h₂₂.eq, h₂₁, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Under reciprocity (`Z₁₁`, `Z₂₂`, and `Z_s1` complex symmetric and `Z₂₁ = Z₁₂ᵀ`), the input
impedance matrix `inputImpedance₂` looking into array 2 is complex symmetric. -/
theorem isSymm_inputImpedance₂ {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ : Matrix n₂ n₂ ℂ}
    (h₁₁ : Z₁₁.IsSymm) (h₂₂ : Z₂₂.IsSymm) (h₂₁ : Z₂₁ = Z₁₂ᵀ) (hs₁ : Z_s1.IsSymm) :
    (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂).IsSymm := by
  rw [Matrix.IsSymm, inputImpedance₂_def, Matrix.transpose_sub, h₂₂.eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_add, hs₁.eq, h₁₁.eq, h₂₁, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Block-matrix corollary: if `Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂` and `Z_s2` are symmetric,
then `inputImpedance₁` is symmetric. -/
theorem isSymm_inputImpedance₁_of_fromBlocks {n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm) (hs₂ : Z_s2.IsSymm) :
    (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).IsSymm := by
  obtain ⟨h₁₁, h₂₂, h₂₁⟩ := (fromBlocks_isSymm_iff Z₁₁ Z₁₂ Z₂₁ Z₂₂).mp hZ
  exact isSymm_inputImpedance₁ h₁₁ h₂₂ h₂₁ hs₂

/-- Block-matrix corollary: if `Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂` and `Z_s1` are symmetric,
then `inputImpedance₂` is symmetric. -/
theorem isSymm_inputImpedance₂_of_fromBlocks {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm) (hs₁ : Z_s1.IsSymm) :
    (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂).IsSymm := by
  obtain ⟨h₁₁, h₂₂, h₂₁⟩ := (fromBlocks_isSymm_iff Z₁₁ Z₁₂ Z₂₁ Z₂₂).mp hZ
  exact isSymm_inputImpedance₂ h₁₁ h₂₂ h₂₁ hs₁

end InputImpedances

section TransferAndBeamformer

/-- Forward current-to-open-circuit-voltage transfer matrix
`M_A = Z₂₁ (Z_s1 + Z₁₁)⁻¹ (Z_s1 + Z_in,1)`. -/
noncomputable def transferMatrixA {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) : Matrix n₂ n₁ ℂ :=
  Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)

/-- Unfolding lemma for `transferMatrixA`. -/
theorem transferMatrixA_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) :
    transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) := by rfl

/-- Reverse current-to-open-circuit-voltage transfer matrix
`M_B = Z₁₂ (Z_s2 + Z₂₂)⁻¹ (Z_s2 + Z_in,2)`. -/
noncomputable def transferMatrixB {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) : Matrix n₁ n₂ ℂ :=
  Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)

/-- Unfolding lemma for `transferMatrixB`. -/
theorem transferMatrixB_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) :
    transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) := by rfl

/-- Array 1 port currents `i₁ = (Z_in,1 + Z_s1)⁻¹ v_s1` induced by source open-circuit voltages
`v_s1` in forward transmission (case A). -/
noncomputable def sourceCurrentA {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s1 : n₁ → ℂ) : n₁ → ℂ :=
  (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2 + Z_s1)⁻¹ *ᵥ v_s1

/-- Unfolding lemma for `sourceCurrentA`. -/
theorem sourceCurrentA_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s1 : n₁ → ℂ) :
    sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 =
      (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2 + Z_s1)⁻¹ *ᵥ v_s1 := by rfl

/-- Array 2 port currents `i₂ = (Z_in,2 + Z_s2)⁻¹ v_s2` induced by source open-circuit voltages
`v_s2` in reverse transmission (case B). -/
noncomputable def sourceCurrentB {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s2 : n₂ → ℂ) : n₂ → ℂ :=
  (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ + Z_s2)⁻¹ *ᵥ v_s2

/-- Unfolding lemma for `sourceCurrentB`. -/
theorem sourceCurrentB_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s2 : n₂ → ℂ) :
    sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 =
      (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ + Z_s2)⁻¹ *ᵥ v_s2 := by rfl

/-- Open-circuit voltages `v_2,oc = Z₂₁ (Z_s1 + Z₁₁)⁻¹ v_s1` induced at array 2 by source
open-circuit voltages `v_s1` at array 1. -/
noncomputable def openCircuitVoltageA {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₂₁ : Matrix n₂ n₁ ℂ) (v_s1 : n₁ → ℂ) : n₂ → ℂ :=
  (Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1

/-- Unfolding lemma for `openCircuitVoltageA`. -/
theorem openCircuitVoltageA_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₂₁ : Matrix n₂ n₁ ℂ) (v_s1 : n₁ → ℂ) :
    openCircuitVoltageA Z₁₁ Z_s1 Z₂₁ v_s1 = (Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1 := by rfl

/-- Open-circuit voltages `v_1,oc = Z₁₂ (Z_s2 + Z₂₂)⁻¹ v_s2` induced at array 1 by source
open-circuit voltages `v_s2` at array 2. -/
noncomputable def openCircuitVoltageB {n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (Z₁₂ : Matrix n₁ n₂ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s2 : n₂ → ℂ) : n₁ → ℂ :=
  (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2

/-- Unfolding lemma for `openCircuitVoltageB`. -/
theorem openCircuitVoltageB_def {n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (Z₁₂ : Matrix n₁ n₂ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s2 : n₂ → ℂ) :
    openCircuitVoltageB Z₁₂ Z₂₂ Z_s2 v_s2 = (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2 := by rfl

/-- Forward KVL relation `v_2,oc = M_A *ᵥ i₁` expressing the induced open-circuit voltages at
array 2 in terms of the transfer matrix `M_A` and array 1 port currents `i₁`, whenever
`Z_s1 + Z_in,1` is invertible. -/
theorem openCircuitVoltageA_eq_transferMatrixA_mulVec {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hu : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) (v_s1 : n₁ → ℂ) :
    openCircuitVoltageA Z₁₁ Z_s1 Z₂₁ v_s1 =
      transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
        sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 := by
  have hudet : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  calc openCircuitVoltageA Z₁₁ Z_s1 Z₂₁ v_s1
      = (Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * (1 : Matrix n₁ n₁ ℂ)) *ᵥ v_s1 := by
        rw [openCircuitVoltageA_def, Matrix.mul_one]
    _ = (Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) *
          (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹)) *ᵥ v_s1 := by
        rw [Matrix.mul_nonsing_inv _ hudet]
    _ = transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
          sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 := by
        rw [transferMatrixA_def, sourceCurrentA_def,
          add_comm (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) Z_s1,
          ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]

/-- Reverse KVL relation `v_1,oc = M_B *ᵥ i₂` expressing the induced open-circuit voltages at
array 1 in terms of the transfer matrix `M_B` and array 2 port currents `i₂`, whenever
`Z_s2 + Z_in,2` is invertible. -/
theorem openCircuitVoltageB_eq_transferMatrixB_mulVec {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hu : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) (v_s2 : n₂ → ℂ) :
    openCircuitVoltageB Z₁₂ Z₂₂ Z_s2 v_s2 =
      transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
        sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 := by
  have hudet : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  calc openCircuitVoltageB Z₁₂ Z₂₂ Z_s2 v_s2
      = (Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * (1 : Matrix n₂ n₂ ℂ)) *ᵥ v_s2 := by
        rw [openCircuitVoltageB_def, Matrix.mul_one]
    _ = (Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) *
          (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹)) *ᵥ v_s2 := by
        rw [Matrix.mul_nonsing_inv _ hudet]
    _ = transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
          sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 := by
        rw [transferMatrixB_def, sourceCurrentB_def,
          add_comm (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) Z_s2,
          ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]

/-- Reciprocity transpose identity `M_Aᵀ = M_B` relating the forward and reverse transfer
matrices when the block impedance matrix `Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂` and the source/load
networks `Z_s1`, `Z_s2` are complex symmetric and `Z_s1 + Z₁₁`, `Z_s2 + Z₂₂` are invertible. -/
theorem transferMatrixA_transpose_eq_transferMatrixB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (hs₁ : Z_s1.IsSymm) (hs₂ : Z_s2.IsSymm)
    (hu₁ : IsUnit (Z_s1 + Z₁₁)) (hu₂ : IsUnit (Z_s2 + Z₂₂)) :
    (transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2)ᵀ =
      transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  obtain ⟨h₁₁, h₂₂, h₂₁⟩ := (fromBlocks_isSymm_iff Z₁₁ Z₁₂ Z₂₁ Z₂₂).mp hZ
  have hsym1 : (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).IsSymm :=
    hs₁.add (isSymm_inputImpedance₁ h₁₁ h₂₂ h₂₁ hs₂)
  have hsym_s11 : (Z_s1 + Z₁₁).IsSymm := hs₁.add h₁₁
  have hu₁_det : IsUnit (Z_s1 + Z₁₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hu₁
  have hu₂_det : IsUnit (Z_s2 + Z₂₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hu₂
  have hA : (transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2)ᵀ =
      Z₁₂ - Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * Z₁₂ := by
    calc (transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2)ᵀ
        = (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) *
            ((Z_s1 + Z₁₁)⁻¹ * Z₁₂) := by
          rw [transferMatrixA_def, Matrix.transpose_mul, Matrix.transpose_mul,
            hsym1.eq, Matrix.transpose_nonsing_inv, hsym_s11.eq, h₂₁, Matrix.transpose_transpose]
      _ = ((Z_s1 + Z₁₁) - Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * Z₂₁) *
            ((Z_s1 + Z₁₁)⁻¹ * Z₁₂) := by
          rw [inputImpedance₁_def, ← add_sub_assoc]
      _ = (Z_s1 + Z₁₁) * ((Z_s1 + Z₁₁)⁻¹ * Z₁₂) -
            (Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * Z₂₁) * ((Z_s1 + Z₁₁)⁻¹ * Z₁₂) := by
          rw [Matrix.sub_mul]
      _ = Z₁₂ - Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * Z₁₂ := by
          rw [← Matrix.mul_assoc (Z_s1 + Z₁₁) (Z_s1 + Z₁₁)⁻¹ Z₁₂,
            Matrix.mul_nonsing_inv _ hu₁_det, Matrix.one_mul,
            ← Matrix.mul_assoc (Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * Z₂₁) (Z_s1 + Z₁₁)⁻¹ Z₁₂]
  have hB : transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      Z₁₂ - Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * Z₁₂ := by
    calc transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2
        = (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *
            ((Z_s2 + Z₂₂) - Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * Z₁₂) := by
          rw [transferMatrixB_def, inputImpedance₂_def, ← add_sub_assoc]
      _ = (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) * (Z_s2 + Z₂₂) -
            (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) * (Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * Z₁₂) := by
          rw [Matrix.mul_sub]
      _ = Z₁₂ - Z₁₂ * (Z_s2 + Z₂₂)⁻¹ * Z₂₁ * (Z_s1 + Z₁₁)⁻¹ * Z₁₂ := by
          rw [Matrix.mul_assoc Z₁₂ (Z_s2 + Z₂₂)⁻¹ (Z_s2 + Z₂₂),
            Matrix.nonsing_inv_mul _ hu₂_det, Matrix.mul_one,
            ← Matrix.mul_assoc (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) (Z₂₁ * (Z_s1 + Z₁₁)⁻¹) Z₁₂,
            ← Matrix.mul_assoc (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) Z₂₁ (Z_s1 + Z₁₁)⁻¹]
  rw [hA, hB]

/-- Loaded voltages `v₂ = Z_s2 (Z_in,2 + Z_s2)⁻¹ v_2,oc` at the ports of array 2 terminated by
load impedance matrix `Z_s2`. -/
noncomputable def loadedVoltage₂ {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (Z_in2 Z_s2 : Matrix n₂ n₂ ℂ) (v_oc2 : n₂ → ℂ) : n₂ → ℂ :=
  (Z_s2 * (Z_in2 + Z_s2)⁻¹) *ᵥ v_oc2

/-- Unfolding lemma for `loadedVoltage₂`. -/
theorem loadedVoltage₂_def {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (Z_in2 Z_s2 : Matrix n₂ n₂ ℂ) (v_oc2 : n₂ → ℂ) :
    loadedVoltage₂ Z_in2 Z_s2 v_oc2 = (Z_s2 * (Z_in2 + Z_s2)⁻¹) *ᵥ v_oc2 := by
  rfl

/-- Receiver chain voltage-transfer matrix `Q = g • (Z_s (Z_in + Z_s)⁻¹)` mapping open-circuit
port voltages to amplified loaded port voltages. -/
noncomputable def receiverGainMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (g : ℂ) (Z_in Z_s : Matrix n n ℂ) : Matrix n n ℂ :=
  g • (Z_s * (Z_in + Z_s)⁻¹)

/-- Unfolding lemma for `receiverGainMatrix`. -/
theorem receiverGainMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (g : ℂ) (Z_in Z_s : Matrix n n ℂ) :
    receiverGainMatrix g Z_in Z_s = g • (Z_s * (Z_in + Z_s)⁻¹) := by rfl

/-- Equivalent open-circuit voltage beamformer weights `w_oc = Qᴴ w`. -/
noncomputable def equivalentOpenCircuitWeights {n : Type*} [Fintype n]
    (Q : Matrix n n ℂ) (w : n → ℂ) : n → ℂ :=
  Qᴴ *ᵥ w

/-- Unfolding lemma for `equivalentOpenCircuitWeights`. -/
theorem equivalentOpenCircuitWeights_def {n : Type*} [Fintype n]
    (Q : Matrix n n ℂ) (w : n → ℂ) :
    equivalentOpenCircuitWeights Q w = Qᴴ *ᵥ w := by rfl

/-- Adjoint identity `(Qᴴ *ᵥ w)ᴴ v = wᴴ (Q *ᵥ v)` for complex dot products. -/
theorem star_conjTranspose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n ℂ) (w : m → ℂ) (v : n → ℂ) :
    star (Qᴴ *ᵥ w) ⬝ᵥ v = star w ⬝ᵥ (Q *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Beamformer output voltage formed by combining amplified loaded port voltages
`g • loadedVoltage₂ Z_in2 Z_s2 v_oc2` with weights `w₂` equals the beamformer output formed by
applying the equivalent open-circuit weights `Q₂ᴴ w₂` directly to `v_oc2`. -/
theorem beamOutputVoltage_loaded_eq_openCircuit {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (g : ℂ) (Z_in2 Z_s2 : Matrix n₂ n₂ ℂ) (w₂ v_oc2 : n₂ → ℂ) :
    beamOutputVoltage w₂ (g • loadedVoltage₂ Z_in2 Z_s2 v_oc2) =
      beamOutputVoltage
        (equivalentOpenCircuitWeights (receiverGainMatrix g Z_in2 Z_s2) w₂) v_oc2 := by
  rw [beamOutputVoltage_def, beamOutputVoltage_def, loadedVoltage₂_def,
    equivalentOpenCircuitWeights_def, receiverGainMatrix_def,
    ← Matrix.smul_mulVec, star_conjTranspose_mulVec_dotProduct]

end TransferAndBeamformer

section MultiportGainAndReciprocity

/-- Formal weighted inner product `⟨x, y⟩_M = xᴴ M y` associated with a complex matrix `M`. -/
def weightedInner {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : m → ℂ) (y : n → ℂ) : ℂ :=
  star x ⬝ᵥ (M *ᵥ y)

/-- Unfolding lemma for `weightedInner`. -/
theorem weightedInner_def {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : m → ℂ) (y : n → ℂ) :
    weightedInner M x y = star x ⬝ᵥ (M *ᵥ y) := by rfl

/-- The real part of the diagonal weighted inner product `⟨x, x⟩_B` equals `weightedQuadForm B x`.
-/
theorem weightedInner_self_re {n : Type*} [Fintype n] (B : Matrix n n ℂ) (x : n → ℂ) :
    (weightedInner B x x).re = weightedQuadForm B x := by
  rw [weightedInner_def, weightedQuadForm_def]

/-- Active antenna available power at array 2 in a multiport system with generic source and load
networks: `P_A,2 = |w_2,ocᴴ v_2,oc|² / (8 * w_2,ocᴴ Re{Z_in,2} w_2,oc)`. -/
noncomputable def activeAvailablePowerMultiport {n₂ : Type*} [Fintype n₂]
    (Z_in2 : Matrix n₂ n₂ ℂ) (w_2oc v_2oc : n₂ → ℂ) : ℝ :=
  Complex.normSq (star w_2oc ⬝ᵥ v_2oc) / (8 * weightedQuadForm (ofRealPart Z_in2) w_2oc)

/-- Unfolding lemma for `activeAvailablePowerMultiport`. -/
theorem activeAvailablePowerMultiport_def {n₂ : Type*} [Fintype n₂]
    (Z_in2 : Matrix n₂ n₂ ℂ) (w_2oc v_2oc : n₂ → ℂ) :
    activeAvailablePowerMultiport Z_in2 w_2oc v_2oc =
      Complex.normSq (star w_2oc ⬝ᵥ v_2oc) /
        (8 * weightedQuadForm (ofRealPart Z_in2) w_2oc) := by rfl

/-- `activeAvailablePowerMultiport` has the same functional form as `activeAvailablePowerOC`
with the loaded array 2 input impedance `Z_in,2` replacing `Z₂₂`. -/
theorem activeAvailablePowerMultiport_eq_activeAvailablePowerOC {n₂ : Type*} [Fintype n₂]
    (Z_in2 : Matrix n₂ n₂ ℂ) (w_2oc v_2oc : n₂ → ℂ) :
    activeAvailablePowerMultiport Z_in2 w_2oc v_2oc =
      activeAvailablePowerOC Z_in2 w_2oc v_2oc := by
  rw [activeAvailablePowerMultiport_def, activeAvailablePowerOC_def]

/-- Invariance of `activeAvailablePowerMultiport` under nonzero scalar scaling of the
equivalent open-circuit beamformer weights `w_2oc`. -/
theorem activeAvailablePowerMultiport_smul_weights {n₂ : Type*} [Fintype n₂]
    (Z_in2 : Matrix n₂ n₂ ℂ) {c : ℂ} (hc : c ≠ 0) (w_2oc v_2oc : n₂ → ℂ)
    (hQ₂ : weightedQuadForm (ofRealPart Z_in2) w_2oc ≠ 0) :
    activeAvailablePowerMultiport Z_in2 (c • w_2oc) v_2oc =
      activeAvailablePowerMultiport Z_in2 w_2oc v_2oc := by
  rw [activeAvailablePowerMultiport_eq_activeAvailablePowerOC,
    activeAvailablePowerMultiport_eq_activeAvailablePowerOC,
    activeAvailablePowerOC_smul_weights Z_in2 hc w_2oc v_2oc hQ₂]

/-- Forward (case A) active antenna unnamed power gain expressed in terms of source open-circuit
voltages `v_s1` and equivalent open-circuit beamformer weights `w_2oc`:
`|w_2,ocᴴ v_2,oc|² / (4 * (w_2,ocᴴ Re{Z_in,2} w_2,oc) * (i_1Aᴴ Re{Z_in,1} i_1A))`. -/
noncomputable def activeUnnamedPowerGainFromVoltagesA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s1 : n₁ → ℂ) (w_2oc : n₂ → ℂ) : ℝ :=
  Complex.normSq (star w_2oc ⬝ᵥ openCircuitVoltageA Z₁₁ Z_s1 Z₂₁ v_s1) /
    (4 * weightedQuadForm (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) w_2oc *
      weightedQuadForm (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
        (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1))

/-- Unfolding lemma for `activeUnnamedPowerGainFromVoltagesA`. -/
theorem activeUnnamedPowerGainFromVoltagesA_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s1 : n₁ → ℂ) (w_2oc : n₂ → ℂ) :
    activeUnnamedPowerGainFromVoltagesA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc =
      Complex.normSq (star w_2oc ⬝ᵥ openCircuitVoltageA Z₁₁ Z_s1 Z₂₁ v_s1) /
        (4 * weightedQuadForm (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) w_2oc *
          weightedQuadForm (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
            (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1)) := by rfl

/-- Reverse (case B) active antenna unnamed power gain expressed in terms of source open-circuit
voltages `v_s2` and equivalent open-circuit beamformer weights `w_1oc`:
`|w_1,ocᴴ v_1,oc|² / (4 * (w_1,ocᴴ Re{Z_in,1} w_1,oc) * (i_2Bᴴ Re{Z_in,2} i_2B))`. -/
noncomputable def activeUnnamedPowerGainFromVoltagesB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s2 : n₂ → ℂ) (w_1oc : n₁ → ℂ) : ℝ :=
  Complex.normSq (star w_1oc ⬝ᵥ openCircuitVoltageB Z₁₂ Z₂₂ Z_s2 v_s2) /
    (4 * weightedQuadForm (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) w_1oc *
      weightedQuadForm (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
        (sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2))

/-- Unfolding lemma for `activeUnnamedPowerGainFromVoltagesB`. -/
theorem activeUnnamedPowerGainFromVoltagesB_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s2 : n₂ → ℂ) (w_1oc : n₁ → ℂ) :
    activeUnnamedPowerGainFromVoltagesB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc =
      Complex.normSq (star w_1oc ⬝ᵥ openCircuitVoltageB Z₁₂ Z₂₂ Z_s2 v_s2) /
        (4 * weightedQuadForm (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) w_1oc *
          weightedQuadForm (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
            (sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2)) := by rfl

/-- Ratio of `activeAvailablePowerMultiport` at array 2 to `acceptedPowerRealPart` at array 1
equals `activeUnnamedPowerGainFromVoltagesA`. -/
theorem activeAvailablePowerMultiport_div_acceptedPowerRealPart_eq {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s1 : n₁ → ℂ) (w_2oc : n₂ → ℂ)
    (hQ₁ : weightedQuadForm (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
      (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1) ≠ 0)
    (hQ₂ : weightedQuadForm
      (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) w_2oc ≠ 0) :
    activeAvailablePowerMultiport (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) w_2oc
        (openCircuitVoltageA Z₁₁ Z_s1 Z₂₁ v_s1) /
      acceptedPowerRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)
        (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1) =
    activeUnnamedPowerGainFromVoltagesA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc := by
  rw [activeAvailablePowerMultiport_def, acceptedPowerRealPart_def,
    activeUnnamedPowerGainFromVoltagesA_def]
  field_simp [hQ₁, hQ₂]
  ring

/-- When `Z_in,1` is symmetric (for example under reciprocity), the ratio of
`activeAvailablePowerMultiport` at array 2 to `acceptedPower` at array 1 equals
`activeUnnamedPowerGainFromVoltagesA`. -/
theorem activeAvailablePowerMultiport_div_acceptedPower_eq_of_isSymm {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (hZin1 : (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).IsSymm)
    (v_s1 : n₁ → ℂ) (w_2oc : n₂ → ℂ)
    (hQ₁ : weightedQuadForm (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
      (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1) ≠ 0)
    (hQ₂ : weightedQuadForm
      (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) w_2oc ≠ 0) :
    activeAvailablePowerMultiport (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) w_2oc
        (openCircuitVoltageA Z₁₁ Z_s1 Z₂₁ v_s1) /
      acceptedPower (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)
        (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1) =
    activeUnnamedPowerGainFromVoltagesA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc := by
  rw [acceptedPower_eq_realPart_of_isSymm hZin1,
    activeAvailablePowerMultiport_div_acceptedPowerRealPart_eq
      Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc hQ₁ hQ₂]

/-- Active antenna unnamed power gain expressed in terms of transmit port currents `i`,
equivalent open-circuit receive beamformer weights `w`, real-part input impedances `R₁, R₂`,
and transfer matrix `M`: `|wᴴ (M *ᵥ i)|² / (4 * (wᴴ R₂ w) * (iᴴ R₁ i))`. -/
noncomputable def activeUnnamedPowerGainFromCurrents {m n : Type*} [Fintype m] [Fintype n]
    (R₁ : Matrix n n ℂ) (R₂ : Matrix m m ℂ) (M : Matrix m n ℂ)
    (i : n → ℂ) (w : m → ℂ) : ℝ :=
  Complex.normSq (star w ⬝ᵥ (M *ᵥ i)) / (4 * weightedQuadForm R₂ w * weightedQuadForm R₁ i)

/-- Unfolding lemma for `activeUnnamedPowerGainFromCurrents`. -/
theorem activeUnnamedPowerGainFromCurrents_def {m n : Type*} [Fintype m] [Fintype n]
    (R₁ : Matrix n n ℂ) (R₂ : Matrix m m ℂ) (M : Matrix m n ℂ)
    (i : n → ℂ) (w : m → ℂ) :
    activeUnnamedPowerGainFromCurrents R₁ R₂ M i w =
      Complex.normSq (star w ⬝ᵥ (M *ᵥ i)) /
        (4 * weightedQuadForm R₂ w * weightedQuadForm R₁ i) := by rfl

/-- Current-form representation of the forward active antenna unnamed power gain via the
transfer matrix `M_A` when `Z_s1 + Z_in,1` is invertible. -/
theorem activeUnnamedPowerGainFromVoltagesA_eq_fromCurrents {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hu : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    (v_s1 : n₁ → ℂ) (w_2oc : n₂ → ℂ) :
    activeUnnamedPowerGainFromVoltagesA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc =
      activeUnnamedPowerGainFromCurrents
        (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
        (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
        (transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2)
        (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1) w_2oc := by
  rw [activeUnnamedPowerGainFromVoltagesA_def, activeUnnamedPowerGainFromCurrents_def,
    openCircuitVoltageA_eq_transferMatrixA_mulVec hu]

/-- Current-form representation of the reverse active antenna unnamed power gain via the
transfer matrix `M_B` when `Z_s2 + Z_in,2` is invertible. -/
theorem activeUnnamedPowerGainFromVoltagesB_eq_fromCurrents {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hu : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    (v_s2 : n₂ → ℂ) (w_1oc : n₁ → ℂ) :
    activeUnnamedPowerGainFromVoltagesB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc =
      activeUnnamedPowerGainFromCurrents
        (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
        (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
        (transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2)
        (sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2) w_1oc := by
  rw [activeUnnamedPowerGainFromVoltagesB_def, activeUnnamedPowerGainFromCurrents_def,
    openCircuitVoltageB_eq_transferMatrixB_mulVec hu]

/-- Bivariate Rayleigh quotient form of `activeUnnamedPowerGainFromCurrents` in terms of the
formal weighted inner products `⟨w, i⟩_M`, `⟨w, w⟩_{R₂}`, and `⟨i, i⟩_{R₁}`. -/
theorem activeUnnamedPowerGainFromCurrents_eq_weightedInner {m n : Type*}
    [Fintype m] [Fintype n]
    (R₁ : Matrix n n ℂ) (R₂ : Matrix m m ℂ) (M : Matrix m n ℂ)
    (i : n → ℂ) (w : m → ℂ) :
    activeUnnamedPowerGainFromCurrents R₁ R₂ M i w =
      Complex.normSq (weightedInner M w i) /
        (4 * (weightedInner R₂ w w).re * (weightedInner R₁ i i).re) := by
  rw [activeUnnamedPowerGainFromCurrents_def, weightedInner_def,
    weightedInner_self_re, weightedInner_self_re]

/-- When both the excitation currents `i₁` and the receiving beamformer weights `w_2oc` are
normalized to unit real-part accepted power (`acceptedPowerRealPart Z_in1 i₁ = 1` and
`acceptedPowerRealPart Z_in2 w_2oc = 1`), the active antenna unnamed power gain equals
`|⟨w_2oc, i₁⟩_{M_A}|² / 16`. -/
theorem activeUnnamedPowerGainFromCurrents_unitInputPower {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂]
    (Z_in1 : Matrix n₁ n₁ ℂ) (Z_in2 : Matrix n₂ n₂ ℂ) (M_A : Matrix n₂ n₁ ℂ)
    (i₁ : n₁ → ℂ) (w_2oc : n₂ → ℂ)
    (hi : acceptedPowerRealPart Z_in1 i₁ = 1)
    (hw : acceptedPowerRealPart Z_in2 w_2oc = 1) :
    activeUnnamedPowerGainFromCurrents (ofRealPart Z_in1) (ofRealPart Z_in2) M_A i₁ w_2oc =
      Complex.normSq (weightedInner M_A w_2oc i₁) / 16 := by
  have hi_quad : weightedQuadForm (ofRealPart Z_in1) i₁ = 2 := by
    rw [acceptedPowerRealPart_def] at hi
    linarith
  have hw_quad : weightedQuadForm (ofRealPart Z_in2) w_2oc = 2 := by
    rw [acceptedPowerRealPart_def] at hw
    linarith
  rw [activeUnnamedPowerGainFromCurrents_def, weightedInner_def, hi_quad, hw_quad]
  norm_num

/-- Invariance of `activeUnnamedPowerGainFromCurrents` under nonzero scalar scaling of the
receiving beamformer weights `w`. -/
theorem activeUnnamedPowerGainFromCurrents_smul_weights {m n : Type*} [Fintype m] [Fintype n]
    (R₁ : Matrix n n ℂ) (R₂ : Matrix m m ℂ) (M : Matrix m n ℂ)
    (i : n → ℂ) {c : ℂ} (hc : c ≠ 0) (w : m → ℂ)
    (hQ₂ : weightedQuadForm R₂ w ≠ 0) :
    activeUnnamedPowerGainFromCurrents R₁ R₂ M i (c • w) =
      activeUnnamedPowerGainFromCurrents R₁ R₂ M i w := by
  have hc_norm : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hdot : star (c • w) ⬝ᵥ (M *ᵥ i) = star c * (star w ⬝ᵥ (M *ᵥ i)) := by
    rw [← beamOutputVoltage_def, beamOutputVoltage_smul_left, beamOutputVoltage_def]
  rw [activeUnnamedPowerGainFromCurrents_def, activeUnnamedPowerGainFromCurrents_def,
    hdot, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, weightedQuadForm_smul]
  by_cases hQ₁ : weightedQuadForm R₁ i = 0
  · simp [hQ₁]
  · field_simp [hc_norm, hQ₁, hQ₂]

/-- Invariance of `activeUnnamedPowerGainFromCurrents` under nonzero scalar scaling of the
transmitting excitation currents `i`. -/
theorem activeUnnamedPowerGainFromCurrents_smul_currents {m n : Type*} [Fintype m] [Fintype n]
    (R₁ : Matrix n n ℂ) (R₂ : Matrix m m ℂ) (M : Matrix m n ℂ)
    {c : ℂ} (hc : c ≠ 0) (i : n → ℂ) (w : m → ℂ)
    (hQ₁ : weightedQuadForm R₁ i ≠ 0) :
    activeUnnamedPowerGainFromCurrents R₁ R₂ M (c • i) w =
      activeUnnamedPowerGainFromCurrents R₁ R₂ M i w := by
  have hc_norm : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hdot : star w ⬝ᵥ (M *ᵥ (c • i)) = c * (star w ⬝ᵥ (M *ᵥ i)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [activeUnnamedPowerGainFromCurrents_def, activeUnnamedPowerGainFromCurrents_def,
    hdot, Complex.normSq_mul, weightedQuadForm_smul]
  by_cases hQ₂ : weightedQuadForm R₂ w = 0
  · simp [hQ₂]
  · field_simp [hc_norm, hQ₁, hQ₂]

/-- Link-direction symmetry (reciprocity) of the multiport active antenna unnamed power gain
in current form: when the full antenna impedance matrix `Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂`
and the source/load impedance matrices `Z_s1`, `Z_s2` are complex symmetric, `Z_s1 + Z₁₁` and
`Z_s2 + Z₂₂` are invertible, and the open-circuit-referenced beamformer weights satisfy the
conjugate transmit-receive pattern-matching constraints `w_2oc = c₂ • star i_2B` and
`w_1oc = c₁ • star i_1A` (`c₁, c₂ ≠ 0`), the forward and reverse gains are equal
(`G_AU^a = G_BU^a`). -/
theorem activeUnnamedPowerGain_reciprocity_currents {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (hs₁ : Z_s1.IsSymm) (hs₂ : Z_s2.IsSymm)
    (hu₁ : IsUnit (Z_s1 + Z₁₁)) (hu₂ : IsUnit (Z_s2 + Z₂₂))
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (i₁A : n₁ → ℂ) (i₂B : n₂ → ℂ)
    (hQ₁ : weightedQuadForm
      (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) i₁A ≠ 0)
    (hQ₂ : weightedQuadForm
      (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) i₂B ≠ 0) :
    activeUnnamedPowerGainFromCurrents
        (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
        (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
        (transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2) i₁A (c₂ • star i₂B) =
      activeUnnamedPowerGainFromCurrents
        (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
        (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
        (transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2) i₂B (c₁ • star i₁A) := by
  have hQ₁_star : weightedQuadForm
      (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) (star i₁A) ≠ 0 := by
    rwa [weightedQuadForm_ofRealPart_star]
  have hQ₂_star : weightedQuadForm
      (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) (star i₂B) ≠ 0 := by
    rwa [weightedQuadForm_ofRealPart_star]
  rw [activeUnnamedPowerGainFromCurrents_smul_weights _ _ _ i₁A hc₂ (star i₂B) hQ₂_star,
    activeUnnamedPowerGainFromCurrents_smul_weights _ _ _ i₂B hc₁ (star i₁A) hQ₁_star,
    activeUnnamedPowerGainFromCurrents_def, activeUnnamedPowerGainFromCurrents_def,
    star_star, star_star, weightedQuadForm_ofRealPart_star, weightedQuadForm_ofRealPart_star,
    ← transferMatrixA_transpose_eq_transferMatrixB hZ hs₁ hs₂ hu₁ hu₂]
  have hnum : i₁A ⬝ᵥ ((transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2)ᵀ *ᵥ i₂B) =
      i₂B ⬝ᵥ (transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ i₁A) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnum]
  field_simp [hQ₁, hQ₂]

/-- Source-voltage formulation of link-direction symmetry (reciprocity) for the multiport
active antenna unnamed power gain: when `i_1A` and `i_2B` are produced by source open-circuit
voltages `v_s1` and `v_s2` with `Z_s1 + Z_in,1` and `Z_s2 + Z_in,2` invertible, and
`w_2oc = c₂ • star i_2B`, `w_1oc = c₁ • star i_1A` (`c₁, c₂ ≠ 0`), then `G_AU^a = G_BU^a`. -/
theorem activeUnnamedPowerGain_reciprocity_sources {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (hs₁ : Z_s1.IsSymm) (hs₂ : Z_s2.IsSymm)
    (hu₁ : IsUnit (Z_s1 + Z₁₁)) (hu₂ : IsUnit (Z_s2 + Z₂₂))
    (hu_in1 : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    (hu_in2 : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (v_s1 : n₁ → ℂ) (v_s2 : n₂ → ℂ)
    (hQ₁ : weightedQuadForm (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
      (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1) ≠ 0)
    (hQ₂ : weightedQuadForm (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
      (sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2) ≠ 0) :
    activeUnnamedPowerGainFromVoltagesA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1
        (c₂ • star (sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2)) =
      activeUnnamedPowerGainFromVoltagesB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2
        (c₁ • star (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1)) := by
  rw [activeUnnamedPowerGainFromVoltagesA_eq_fromCurrents hu_in1,
    activeUnnamedPowerGainFromVoltagesB_eq_fromCurrents hu_in2]
  exact activeUnnamedPowerGain_reciprocity_currents hZ hs₁ hs₂ hu₁ hu₂ hc₁ hc₂ _ _ hQ₁ hQ₂

end MultiportGainAndReciprocity

end Papers.arxiv_2401_13775
