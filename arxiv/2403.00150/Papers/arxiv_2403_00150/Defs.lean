module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Concepción Torres-Guzmán, Alfredo
   Díaz-de-Anda, Jesús Arriaga, "Exact closed forms for the transmittance of electromagnetic
   waves in one-dimensional anisotropic periodic media", arXiv:2403.00150 (v1),
   https://arxiv.org/abs/2403.00150v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for 1D Anisotropic Periodic Optical Media

This module provides the foundational definitions and basic API for the Berreman
`4 × 4`-matrix formulation of electromagnetic wave propagation in stratified anisotropic media,
layer and unit-cell transfer matrices, `2 × 2` block decompositions with Type I / II symmetry
classes, and the reflection/transmission matrix formulas.

## Main declarations

* `Papers.arxiv_2403_00150.OpticalMatrix`: the `6 × 6` optical matrix partitioned into
  permittivity, optical rotation, and permeability `3 × 3` blocks.
* `Papers.arxiv_2403_00150.quadrivector`: the tangential electromagnetic quadrivector
  `(E_x, H_y, E_y, -H_x)^T`.
* `Papers.arxiv_2403_00150.berremanDelta`: Berreman's `4 × 4` differential propagation matrix
  derived from `OpticalMatrix`, frequency `ω`, and tangential wavenumber `k_x`.
* `Papers.arxiv_2403_00150.layerTransfer`, `Papers.arxiv_2403_00150.unitCellTransfer`:
  exponential layer and binary unit-cell transfer matrices.
* `Papers.arxiv_2403_00150.block11`, `Papers.arxiv_2403_00150.block12`,
  `Papers.arxiv_2403_00150.block21`, `Papers.arxiv_2403_00150.block22`,
  `Papers.arxiv_2403_00150.from2x2Blocks`, `Papers.arxiv_2403_00150.pauliZ`,
  `Papers.arxiv_2403_00150.LayerSymmType`, `Papers.arxiv_2403_00150.IsLayerType`:
  `2 × 2` block decomposition, Pauli `σ_z`, and Type I / II layer symmetry predicates.
* `Papers.arxiv_2403_00150.incidentField`, `Papers.arxiv_2403_00150.reflectedField`,
  `Papers.arxiv_2403_00150.transmittedField`, `Papers.arxiv_2403_00150.reflectionMatrix`,
  `Papers.arxiv_2403_00150.transmissionMatrix`, `Papers.arxiv_2403_00150.reflectance`,
  `Papers.arxiv_2403_00150.transmittance`: incident, reflected, and transmitted field
  quadrivectors, `2 × 2` amplitude matrices, and energy reflectance/transmittance.

## Source correspondence

* Eqs. (1)-(2): `OpticalMatrix`, `OpticalMatrix.toMatrix6`
* Eq. (5): `quadrivector`
* Eq. (6), Eq. (9), Eq. (29): `layerTransfer`, `unitCellTransfer`
* Eqs. (38)-(48): `incidentField`, `reflectedField`, `transmittedField`,
  `paperTransmittedFieldLiteral`, `auxPp`, `auxPs`, `auxQp`, `auxQs`, `reflectionMatrix`,
  `reflectance`, `transmissionMatrix`, `paperTransmissionMatrixLiteral`, `transmittance`
* Appendices A-B: `block11`, `block12`, `block21`, `block22`, `from2x2Blocks`, `pauliZ`,
  `LayerSymmType`, `IsLayerType`, `blockSymmJ`
* Appendix C Eqs. (90)-(91): `berremanDenom`, `berremanF1`..`berremanF8`, `berremanDeltaOfRatio`,
  `berremanDelta`

## Formalization Notes

* Eq. (39): the fourth component of `\Psi_t` in the source reads
  `(E_{ts}/Z_2) \cos\theta_0`; the transmission angle `\theta_2` is captured in
  `transmittedField`, while `paperTransmittedFieldLiteral` preserves the source expression.
* Eq. (47): the source formula for `t_{pp}` uses `(1 - r_{pp})` on
  both `T_{21}\cos\theta_0` and `T_{22}/Z_0`; `transmissionMatrix` uses the repaired
  `T_{21}\cos\theta_0 (1 - r_{pp}) + (T_{22}/Z_0)(1 + r_{pp})` while
  `paperTransmissionMatrixLiteral` preserves the literal source formula.
-/

public section

namespace Papers.arxiv_2403_00150

open Matrix

/-! ### Optical Matrix and Quadrivector -/

/-- The `6 × 6` optical constitutive matrix partitioned into `3 × 3` permittivity `ε`,
optical rotation `ρ, ρ'`, and permeability `μ` tensors. -/
@[ext]
structure OpticalMatrix where
  /-- Permittivity tensor `ε`. -/
  eps : Matrix (Fin 3) (Fin 3) ℂ
  /-- Magneto-electric optical rotation tensor `ρ`. -/
  rho : Matrix (Fin 3) (Fin 3) ℂ
  /-- Electro-magnetic optical rotation tensor `ρ'`. -/
  rhop : Matrix (Fin 3) (Fin 3) ℂ
  /-- Permeability tensor `μ`. -/
  mu : Matrix (Fin 3) (Fin 3) ℂ

/-- View an `OpticalMatrix` as a `6 × 6` block matrix on `Fin 3 ⊕ Fin 3`. -/
def OpticalMatrix.toMatrix6 (M : OpticalMatrix) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks M.eps M.rho M.rhop M.mu

/-- Definitional expansion of `OpticalMatrix.toMatrix6`. -/
theorem OpticalMatrix.toMatrix6_def (M : OpticalMatrix) :
    M.toMatrix6 = Matrix.fromBlocks M.eps M.rho M.rhop M.mu := by
  rfl

/-- Construct the tangential electromagnetic quadrivector `Ψ = (E_x, H_y, E_y, -H_x)^T`. -/
def quadrivector (Ex Hy Ey mHx : ℂ) : Fin 4 → ℂ :=
  ![Ex, Hy, Ey, mHx]

/-- Definitional formula for `quadrivector`. -/
theorem quadrivector_def (Ex Hy Ey mHx : ℂ) :
    quadrivector Ex Hy Ey mHx = ![Ex, Hy, Ey, mHx] := by
  rfl

@[simp]
theorem quadrivector_zero (Ex Hy Ey mHx : ℂ) : quadrivector Ex Hy Ey mHx 0 = Ex := by rfl

@[simp]
theorem quadrivector_one (Ex Hy Ey mHx : ℂ) : quadrivector Ex Hy Ey mHx 1 = Hy := by rfl

@[simp]
theorem quadrivector_two (Ex Hy Ey mHx : ℂ) : quadrivector Ex Hy Ey mHx 2 = Ey := by rfl

@[simp]
theorem quadrivector_three (Ex Hy Ey mHx : ℂ) : quadrivector Ex Hy Ey mHx 3 = mHx := by rfl

/-! ### Berreman 4×4 Differential Propagation Matrix -/

/-- The Berreman denominator `G = ε₃₃ μ₃₃ - ρ'₃₃ ρ₃₃` used in eliminating `E_z` and `H_z`. -/
def berremanDenom (M : OpticalMatrix) : ℂ :=
  M.eps 2 2 * M.mu 2 2 - M.rhop 2 2 * M.rho 2 2

/-- Definitional formula for `berremanDenom`. -/
theorem berremanDenom_def (M : OpticalMatrix) :
    berremanDenom M = M.eps 2 2 * M.mu 2 2 - M.rhop 2 2 * M.rho 2 2 := by
  rfl

/-- Berreman auxiliary coefficient `F₁(q)` with `q = k_x / ω`. -/
noncomputable def berremanF1 (M : OpticalMatrix) (_q : ℂ) : ℂ :=
  (M.rhop 2 0 * M.rho 2 2 - M.eps 2 0 * M.mu 2 2) / berremanDenom M

/-- Berreman auxiliary coefficient `F₂(q)` with `q = k_x / ω`. -/
noncomputable def berremanF2 (M : OpticalMatrix) (q : ℂ) : ℂ :=
  ((M.rhop 2 1 - q) * M.rho 2 2 - M.eps 2 1 * M.mu 2 2) / berremanDenom M

/-- Berreman auxiliary coefficient `F₃(q)` with `q = k_x / ω`. -/
noncomputable def berremanF3 (M : OpticalMatrix) (_q : ℂ) : ℂ :=
  (M.mu 2 0 * M.rho 2 2 - M.rho 2 0 * M.mu 2 2) / berremanDenom M

/-- Berreman auxiliary coefficient `F₄(q)` with `q = k_x / ω`. -/
noncomputable def berremanF4 (M : OpticalMatrix) (q : ℂ) : ℂ :=
  (M.mu 2 1 * M.rho 2 2 - (M.rho 2 1 + q) * M.mu 2 2) / berremanDenom M

/-- Berreman auxiliary coefficient `F₅(q)` with `q = k_x / ω`. -/
noncomputable def berremanF5 (M : OpticalMatrix) (_q : ℂ) : ℂ :=
  (M.rhop 2 2 * M.eps 2 0 - M.eps 2 2 * M.rhop 2 0) / berremanDenom M

/-- Berreman auxiliary coefficient `F₆(q)` with `q = k_x / ω`. -/
noncomputable def berremanF6 (M : OpticalMatrix) (q : ℂ) : ℂ :=
  (M.rhop 2 2 * M.eps 2 1 - M.eps 2 2 * (M.rhop 2 1 - q)) / berremanDenom M

/-- Berreman auxiliary coefficient `F₇(q)` with `q = k_x / ω`. -/
noncomputable def berremanF7 (M : OpticalMatrix) (_q : ℂ) : ℂ :=
  (M.rhop 2 2 * M.rho 2 0 - M.eps 2 2 * M.mu 2 0) / berremanDenom M

/-- Berreman auxiliary coefficient `F₈(q)` with `q = k_x / ω`. -/
noncomputable def berremanF8 (M : OpticalMatrix) (q : ℂ) : ℂ :=
  (M.rhop 2 2 * (M.rho 2 1 + q) - M.eps 2 2 * M.mu 2 1) / berremanDenom M

/-- Definitional formula for `berremanF1`. -/
theorem berremanF1_def (M : OpticalMatrix) (q : ℂ) :
    berremanF1 M q = (M.rhop 2 0 * M.rho 2 2 - M.eps 2 0 * M.mu 2 2) / berremanDenom M := by
  rfl

/-- Definitional formula for `berremanF2`. -/
theorem berremanF2_def (M : OpticalMatrix) (q : ℂ) :
    berremanF2 M q =
      ((M.rhop 2 1 - q) * M.rho 2 2 - M.eps 2 1 * M.mu 2 2) / berremanDenom M := by
  rfl

/-- Definitional formula for `berremanF3`. -/
theorem berremanF3_def (M : OpticalMatrix) (q : ℂ) :
    berremanF3 M q = (M.mu 2 0 * M.rho 2 2 - M.rho 2 0 * M.mu 2 2) / berremanDenom M := by
  rfl

/-- Definitional formula for `berremanF4`. -/
theorem berremanF4_def (M : OpticalMatrix) (q : ℂ) :
    berremanF4 M q =
      (M.mu 2 1 * M.rho 2 2 - (M.rho 2 1 + q) * M.mu 2 2) / berremanDenom M := by
  rfl

/-- Definitional formula for `berremanF5`. -/
theorem berremanF5_def (M : OpticalMatrix) (q : ℂ) :
    berremanF5 M q = (M.rhop 2 2 * M.eps 2 0 - M.eps 2 2 * M.rhop 2 0) / berremanDenom M := by
  rfl

/-- Definitional formula for `berremanF6`. -/
theorem berremanF6_def (M : OpticalMatrix) (q : ℂ) :
    berremanF6 M q =
      (M.rhop 2 2 * M.eps 2 1 - M.eps 2 2 * (M.rhop 2 1 - q)) / berremanDenom M := by
  rfl

/-- Definitional formula for `berremanF7`. -/
theorem berremanF7_def (M : OpticalMatrix) (q : ℂ) :
    berremanF7 M q = (M.rhop 2 2 * M.rho 2 0 - M.eps 2 2 * M.mu 2 0) / berremanDenom M := by
  rfl

/-- Definitional formula for `berremanF8`. -/
theorem berremanF8_def (M : OpticalMatrix) (q : ℂ) :
    berremanF8 M q =
      (M.rhop 2 2 * (M.rho 2 1 + q) - M.eps 2 2 * M.mu 2 1) / berremanDenom M := by
  rfl

/-- The `4 × 4` Berreman differential propagation matrix `Δ` expressed in terms of the optical
matrix `M` and normalized tangential wavenumber `q = k_x / ω`. -/
noncomputable def berremanDeltaOfRatio (M : OpticalMatrix) (q : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let F1 := berremanF1 M q
  let F2 := berremanF2 M q
  let F3 := berremanF3 M q
  let F4 := berremanF4 M q
  let F5 := berremanF5 M q
  let F6 := berremanF6 M q
  let F7 := berremanF7 M q
  let F8 := berremanF8 M q
  Matrix.of ![
    ![M.rhop 1 0 + (q + M.rhop 1 2) * F1 + M.mu 1 2 * F5,
      M.mu 1 1 + (q + M.rhop 1 2) * F4 + M.mu 1 2 * F8,
      M.rhop 1 1 + (q + M.rhop 1 2) * F2 + M.mu 1 2 * F6,
      -M.mu 1 0 - (q + M.rhop 1 2) * F3 - M.mu 1 2 * F7],
    ![M.eps 0 0 + M.eps 0 2 * F1 + M.rho 0 2 * F5,
      M.rho 0 1 + M.eps 0 2 * F4 + M.rho 0 2 * F8,
      M.eps 0 1 + M.eps 0 2 * F2 + M.rho 0 2 * F6,
      -M.rho 0 0 - M.eps 0 2 * F3 - M.rho 0 2 * F7],
    ![-M.rhop 0 0 - M.rhop 0 2 * F1 - M.mu 0 2 * F5,
      -M.mu 0 1 - M.rhop 0 2 * F4 - M.mu 0 2 * F8,
      -M.rhop 0 1 - M.rhop 0 2 * F2 - M.mu 0 2 * F6,
      M.mu 0 0 + M.rhop 0 2 * F3 + M.mu 0 2 * F7],
    ![M.eps 1 0 + M.eps 1 2 * F1 + (M.rho 1 2 - q) * F5,
      M.rho 1 1 + M.eps 1 2 * F4 + (M.rho 1 2 - q) * F8,
      M.eps 1 1 + M.eps 1 2 * F2 + (M.rho 1 2 - q) * F6,
      -M.rho 1 0 - M.eps 1 2 * F3 + (q - M.rho 1 2) * F7]]

/-- Definitional formula for `berremanDeltaOfRatio`. -/
theorem berremanDeltaOfRatio_def (M : OpticalMatrix) (q : ℂ) :
    berremanDeltaOfRatio M q =
      let F1 := berremanF1 M q
      let F2 := berremanF2 M q
      let F3 := berremanF3 M q
      let F4 := berremanF4 M q
      let F5 := berremanF5 M q
      let F6 := berremanF6 M q
      let F7 := berremanF7 M q
      let F8 := berremanF8 M q
      Matrix.of ![
        ![M.rhop 1 0 + (q + M.rhop 1 2) * F1 + M.mu 1 2 * F5,
          M.mu 1 1 + (q + M.rhop 1 2) * F4 + M.mu 1 2 * F8,
          M.rhop 1 1 + (q + M.rhop 1 2) * F2 + M.mu 1 2 * F6,
          -M.mu 1 0 - (q + M.rhop 1 2) * F3 - M.mu 1 2 * F7],
        ![M.eps 0 0 + M.eps 0 2 * F1 + M.rho 0 2 * F5,
          M.rho 0 1 + M.eps 0 2 * F4 + M.rho 0 2 * F8,
          M.eps 0 1 + M.eps 0 2 * F2 + M.rho 0 2 * F6,
          -M.rho 0 0 - M.eps 0 2 * F3 - M.rho 0 2 * F7],
        ![-M.rhop 0 0 - M.rhop 0 2 * F1 - M.mu 0 2 * F5,
          -M.mu 0 1 - M.rhop 0 2 * F4 - M.mu 0 2 * F8,
          -M.rhop 0 1 - M.rhop 0 2 * F2 - M.mu 0 2 * F6,
          M.mu 0 0 + M.rhop 0 2 * F3 + M.mu 0 2 * F7],
        ![M.eps 1 0 + M.eps 1 2 * F1 + (M.rho 1 2 - q) * F5,
          M.rho 1 1 + M.eps 1 2 * F4 + (M.rho 1 2 - q) * F8,
          M.eps 1 1 + M.eps 1 2 * F2 + (M.rho 1 2 - q) * F6,
          -M.rho 1 0 - M.eps 1 2 * F3 + (q - M.rho 1 2) * F7]] := by
  rfl

/-- The `4 × 4` Berreman differential propagation matrix `Δ(M, k_x, ω)` for angular frequency `ω`
and tangential wavenumber `k_x`. -/
noncomputable def berremanDelta (M : OpticalMatrix) (kx ω : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  berremanDeltaOfRatio M (kx / ω)

/-- Definitional formula for `berremanDelta`. -/
theorem berremanDelta_def (M : OpticalMatrix) (kx ω : ℂ) :
    berremanDelta M kx ω = berremanDeltaOfRatio M (kx / ω) := by
  rfl

/-! ### Layer and Unit-Cell Transfer Matrices -/

/-- Transfer matrix `T(ℓ) = exp(i ω ℓ Δ)` of a homogeneous anisotropic layer of thickness `ℓ`. -/
noncomputable def layerTransfer (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  NormedSpace.exp ((Complex.I * ω * ℓ) • Δ)

/-- Definitional formula for `layerTransfer`. -/
theorem layerTransfer_def (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ : ℂ) :
    layerTransfer ω Δ ℓ = NormedSpace.exp ((Complex.I * ω * ℓ) • Δ) := by
  rfl

@[simp]
theorem layerTransfer_zero (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    layerTransfer ω Δ 0 = 1 := by
  simp [layerTransfer_def]

theorem layerTransfer_add (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ₁ ℓ₂ : ℂ) :
    layerTransfer ω Δ (ℓ₁ + ℓ₂) = layerTransfer ω Δ ℓ₁ * layerTransfer ω Δ ℓ₂ := by
  have hcomm : Commute ((Complex.I * ω * ℓ₁) • Δ) ((Complex.I * ω * ℓ₂) • Δ) :=
    ((Commute.refl Δ).smul_left _).smul_right _
  rw [layerTransfer_def, mul_add, add_smul, Matrix.exp_add_of_commute _ _ hcomm,
    ← layerTransfer_def, ← layerTransfer_def]

theorem layerTransfer_neg (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ : ℂ) :
    layerTransfer ω Δ (-ℓ) = (layerTransfer ω Δ ℓ)⁻¹ := by
  rw [layerTransfer_def, mul_neg, neg_smul, Matrix.exp_neg, ← layerTransfer_def]

theorem det_layerTransfer_eq_one (ω : ℂ) {Δ : Matrix (Fin 4) (Fin 4) ℂ} (htr : Δ.trace = 0)
    (ℓ : ℂ) : (layerTransfer ω Δ ℓ).det = 1 := by
  rw [layerTransfer_def, Matrix.det_exp, trace_smul, htr, smul_zero, NormedSpace.exp_zero]

/-- Transfer matrix `T_c = T₂(ℓ₂) T₁(ℓ₁)` of a binary unit cell. -/
noncomputable def unitCellTransfer (ω : ℂ) (Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ₁ ℓ₂ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  layerTransfer ω Δ₂ ℓ₂ * layerTransfer ω Δ₁ ℓ₁

/-- Definitional formula for `unitCellTransfer`. -/
theorem unitCellTransfer_def (ω : ℂ) (Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ₁ ℓ₂ : ℂ) :
    unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂ = layerTransfer ω Δ₂ ℓ₂ * layerTransfer ω Δ₁ ℓ₁ := by
  rfl

theorem det_unitCellTransfer_eq_one (ω : ℂ) {Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (h₁ : Δ₁.trace = 0) (h₂ : Δ₂.trace = 0) (ℓ₁ ℓ₂ : ℂ) :
    (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂).det = 1 := by
  rw [unitCellTransfer_def, det_mul, det_layerTransfer_eq_one ω h₂ ℓ₂,
    det_layerTransfer_eq_one ω h₁ ℓ₁, mul_one]

/-! ### 2×2 Block Decomposition and Type I / Type II Symmetry -/

section Blocks

variable {R : Type*}

/-- Top-left `2 × 2` block of a `4 × 4` matrix. -/
def block11 (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  M.submatrix (fun i : Fin 2 ↦ i.castAdd 2) (fun j : Fin 2 ↦ j.castAdd 2)

/-- Top-right `2 × 2` block of a `4 × 4` matrix. -/
def block12 (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  M.submatrix (fun i : Fin 2 ↦ i.castAdd 2) (fun j : Fin 2 ↦ j.natAdd 2)

/-- Bottom-left `2 × 2` block of a `4 × 4` matrix. -/
def block21 (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  M.submatrix (fun i : Fin 2 ↦ i.natAdd 2) (fun j : Fin 2 ↦ j.castAdd 2)

/-- Bottom-right `2 × 2` block of a `4 × 4` matrix. -/
def block22 (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  M.submatrix (fun i : Fin 2 ↦ i.natAdd 2) (fun j : Fin 2 ↦ j.natAdd 2)

@[simp]
theorem block11_apply (M : Matrix (Fin 4) (Fin 4) R) (i j : Fin 2) :
    block11 M i j = M (i.castAdd 2) (j.castAdd 2) := by rfl

@[simp]
theorem block12_apply (M : Matrix (Fin 4) (Fin 4) R) (i j : Fin 2) :
    block12 M i j = M (i.castAdd 2) (j.natAdd 2) := by rfl

@[simp]
theorem block21_apply (M : Matrix (Fin 4) (Fin 4) R) (i j : Fin 2) :
    block21 M i j = M (i.natAdd 2) (j.castAdd 2) := by rfl

@[simp]
theorem block22_apply (M : Matrix (Fin 4) (Fin 4) R) (i j : Fin 2) :
    block22 M i j = M (i.natAdd 2) (j.natAdd 2) := by rfl

/-- Assemble four `2 × 2` blocks into a `4 × 4` matrix. -/
def from2x2Blocks (A B C D : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![
    ![A 0 0, A 0 1, B 0 0, B 0 1],
    ![A 1 0, A 1 1, B 1 0, B 1 1],
    ![C 0 0, C 0 1, D 0 0, D 0 1],
    ![C 1 0, C 1 1, D 1 0, D 1 1]]

/-- Definitional formula for `from2x2Blocks`. -/
theorem from2x2Blocks_def (A B C D : Matrix (Fin 2) (Fin 2) R) :
    from2x2Blocks A B C D =
      Matrix.of ![
        ![A 0 0, A 0 1, B 0 0, B 0 1],
        ![A 1 0, A 1 1, B 1 0, B 1 1],
        ![C 0 0, C 0 1, D 0 0, D 0 1],
        ![C 1 0, C 1 1, D 1 0, D 1 1]] := by
  rfl

@[simp]
theorem block11_from2x2Blocks (A B C D : Matrix (Fin 2) (Fin 2) R) :
    block11 (from2x2Blocks A B C D) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem block12_from2x2Blocks (A B C D : Matrix (Fin 2) (Fin 2) R) :
    block12 (from2x2Blocks A B C D) = B := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem block21_from2x2Blocks (A B C D : Matrix (Fin 2) (Fin 2) R) :
    block21 (from2x2Blocks A B C D) = C := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem block22_from2x2Blocks (A B C D : Matrix (Fin 2) (Fin 2) R) :
    block22 (from2x2Blocks A B C D) = D := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem eq_from2x2Blocks (M : Matrix (Fin 4) (Fin 4) R) :
    M = from2x2Blocks (block11 M) (block12 M) (block21 M) (block22 M) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem from2x2Blocks_ext_iff {M₁ M₂ : Matrix (Fin 4) (Fin 4) R} :
    M₁ = M₂ ↔
      block11 M₁ = block11 M₂ ∧ block12 M₁ = block12 M₂ ∧
      block21 M₁ = block21 M₂ ∧ block22 M₁ = block22 M₂ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h11, h12, h21, h22⟩
    rw [eq_from2x2Blocks M₁, eq_from2x2Blocks M₂, h11, h12, h21, h22]

theorem from2x2Blocks_add [Add R] (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    from2x2Blocks A₁ B₁ C₁ D₁ + from2x2Blocks A₂ B₂ C₂ D₂ =
      from2x2Blocks (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem from2x2Blocks_smul [SMul R R] (c : R) (A B C D : Matrix (Fin 2) (Fin 2) R) :
    c • from2x2Blocks A B C D = from2x2Blocks (c • A) (c • B) (c • C) (c • D) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem from2x2Blocks_one [Zero R] [One R] :
    (1 : Matrix (Fin 4) (Fin 4) R) = from2x2Blocks 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem from2x2Blocks_mul [CommSemiring R]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    from2x2Blocks A₁ B₁ C₁ D₁ * from2x2Blocks A₂ B₂ C₂ D₂ =
      from2x2Blocks (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [from2x2Blocks_def, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

theorem from2x2Blocks_trace [AddCommMonoid R] (A B C D : Matrix (Fin 2) (Fin 2) R) :
    (from2x2Blocks A B C D).trace = A.trace + D.trace := by
  simp [from2x2Blocks_def, Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fin.sum_univ_two]
  ac_rfl

theorem trace_eq_trace_block11_add_block22 [AddCommMonoid R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.trace = (block11 M).trace + (block22 M).trace := by
  conv_lhs => rw [eq_from2x2Blocks M]
  exact from2x2Blocks_trace _ _ _ _

/-- The `2 × 2` Pauli matrix `σ_z = diag(1, -1)` over a ring `R`. -/
def pauliZ (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, -1]

/-- Definitional formula for `pauliZ`. -/
theorem pauliZ_def (R : Type*) [Ring R] : pauliZ R = !![1, 0; 0, -1] := by rfl

@[simp]
theorem pauliZ_apply_zero_zero (R : Type*) [Ring R] : pauliZ R 0 0 = 1 := by rfl

@[simp]
theorem pauliZ_apply_zero_one (R : Type*) [Ring R] : pauliZ R 0 1 = 0 := by rfl

@[simp]
theorem pauliZ_apply_one_zero (R : Type*) [Ring R] : pauliZ R 1 0 = 0 := by rfl

@[simp]
theorem pauliZ_apply_one_one (R : Type*) [Ring R] : pauliZ R 1 1 = -1 := by rfl

@[simp]
theorem pauliZ_sq (R : Type*) [Ring R] : pauliZ R * pauliZ R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_complex_eq_tauCeti :
    pauliZ ℂ = TauCeti.pauli ![0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Predicate that a `2 × 2` matrix has zero diagonal entries. -/
def HasZeroDiag [Zero R] (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  A 0 0 = 0 ∧ A 1 1 = 0

/-- Definitional equivalence for `HasZeroDiag`. -/
@[simp]
theorem hasZeroDiag_iff [Zero R] (A : Matrix (Fin 2) (Fin 2) R) :
    HasZeroDiag A ↔ A 0 0 = 0 ∧ A 1 1 = 0 := Iff.rfl

/-- Predicate that a `2 × 2` matrix has zero off-diagonal entries. -/
def HasZeroOffDiag [Zero R] (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  A 0 1 = 0 ∧ A 1 0 = 0

/-- Definitional equivalence for `HasZeroOffDiag`. -/
@[simp]
theorem hasZeroOffDiag_iff [Zero R] (A : Matrix (Fin 2) (Fin 2) R) :
    HasZeroOffDiag A ↔ A 0 1 = 0 ∧ A 1 0 = 0 := Iff.rfl

/-- The two block-symmetry classes (`Type I` and `Type II`) for `4 × 4` differential propagation
matrices in Appendix A. -/
inductive LayerSymmType : Type
  | typeI : LayerSymmType
  | typeII : LayerSymmType
  deriving DecidableEq, Repr

/-- The sign `ι ∈ {1, -1}` associated with a `LayerSymmType` (`+1` for Type I, `-1` for
Type II). -/
def LayerSymmType.sign (R : Type*) [Ring R] : LayerSymmType → R
  | .typeI => 1
  | .typeII => -1

@[simp]
theorem LayerSymmType.sign_typeI (R : Type*) [Ring R] :
    LayerSymmType.typeI.sign R = 1 := by rfl

@[simp]
theorem LayerSymmType.sign_typeII (R : Type*) [Ring R] :
    LayerSymmType.typeII.sign R = -1 := by rfl

@[simp]
theorem LayerSymmType.sign_sq (R : Type*) [Ring R] (t : LayerSymmType) :
    t.sign R * t.sign R = 1 := by
  cases t <;> simp

/-- A `4 × 4` matrix `Δ` has Type I (resp. Type II) block symmetry when its diagonal `2 × 2`
blocks have zero diagonal and its off-diagonal `2 × 2` blocks have zero diagonal (resp. zero
off-diagonal entries). -/
def IsLayerType [Zero R] (Δ : Matrix (Fin 4) (Fin 4) R) (t : LayerSymmType) : Prop :=
  HasZeroDiag (block11 Δ) ∧ HasZeroDiag (block22 Δ) ∧
    match t with
    | .typeI => HasZeroDiag (block12 Δ) ∧ HasZeroDiag (block21 Δ)
    | .typeII => HasZeroOffDiag (block12 Δ) ∧ HasZeroOffDiag (block21 Δ)

/-- Definitional equivalence for `IsLayerType` of Type I. -/
@[simp]
theorem isLayerType_typeI_iff [Zero R] (Δ : Matrix (Fin 4) (Fin 4) R) :
    IsLayerType Δ .typeI ↔
      HasZeroDiag (block11 Δ) ∧ HasZeroDiag (block22 Δ) ∧
      HasZeroDiag (block12 Δ) ∧ HasZeroDiag (block21 Δ) := Iff.rfl

/-- Definitional equivalence for `IsLayerType` of Type II. -/
@[simp]
theorem isLayerType_typeII_iff [Zero R] (Δ : Matrix (Fin 4) (Fin 4) R) :
    IsLayerType Δ .typeII ↔
      HasZeroDiag (block11 Δ) ∧ HasZeroDiag (block22 Δ) ∧
      HasZeroOffDiag (block12 Δ) ∧ HasZeroOffDiag (block21 Δ) := Iff.rfl

/-- The `4 × 4` block involution `J_ι = diag(σ_z, ι σ_z)` satisfying `J_ι Δ J_ι = -Δ` for
matrices of type `ι`. -/
def blockSymmJ (R : Type*) [Ring R] (t : LayerSymmType) : Matrix (Fin 4) (Fin 4) R :=
  from2x2Blocks (pauliZ R) 0 0 (t.sign R • pauliZ R)

/-- Definitional formula for `blockSymmJ`. -/
theorem blockSymmJ_def (R : Type*) [Ring R] (t : LayerSymmType) :
    blockSymmJ R t = from2x2Blocks (pauliZ R) 0 0 (t.sign R • pauliZ R) := by rfl

@[simp]
theorem blockSymmJ_sq (R : Type*) [CommRing R] (t : LayerSymmType) :
    blockSymmJ R t * blockSymmJ R t = 1 := by
  rw [blockSymmJ_def, from2x2Blocks_mul, from2x2Blocks_one]
  simp only [mul_zero, zero_mul, add_zero, zero_add, pauliZ_sq,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, LayerSymmType.sign_sq, one_smul]

end Blocks

/-! ### Incident, Reflected, and Transmitted Quadrivectors, Reflection & Transmission -/

/-- Incident electromagnetic quadrivector `Ψ_i` in Eq. (39). -/
noncomputable def incidentField (Eip Eis Z₀ cosθ₀ : ℂ) : Fin 4 → ℂ :=
  quadrivector (Eip * cosθ₀) (Eip / Z₀) Eis (Eis / Z₀ * cosθ₀)

/-- Definitional formula for `incidentField`. -/
theorem incidentField_def (Eip Eis Z₀ cosθ₀ : ℂ) :
    incidentField Eip Eis Z₀ cosθ₀ =
      quadrivector (Eip * cosθ₀) (Eip / Z₀) Eis (Eis / Z₀ * cosθ₀) := by rfl

@[simp]
theorem incidentField_zero (Eip Eis Z₀ cosθ₀ : ℂ) :
    incidentField Eip Eis Z₀ cosθ₀ 0 = Eip * cosθ₀ := by rfl

@[simp]
theorem incidentField_one (Eip Eis Z₀ cosθ₀ : ℂ) :
    incidentField Eip Eis Z₀ cosθ₀ 1 = Eip / Z₀ := by rfl

@[simp]
theorem incidentField_two (Eip Eis Z₀ cosθ₀ : ℂ) :
    incidentField Eip Eis Z₀ cosθ₀ 2 = Eis := by rfl

@[simp]
theorem incidentField_three (Eip Eis Z₀ cosθ₀ : ℂ) :
    incidentField Eip Eis Z₀ cosθ₀ 3 = Eis / Z₀ * cosθ₀ := by rfl

/-- Reflected electromagnetic quadrivector `Ψ_r` in Eq. (39). -/
noncomputable def reflectedField (Erp Ers Z₀ cosθ₀ : ℂ) : Fin 4 → ℂ :=
  quadrivector (-Erp * cosθ₀) (Erp / Z₀) Ers (-Ers / Z₀ * cosθ₀)

/-- Definitional formula for `reflectedField`. -/
theorem reflectedField_def (Erp Ers Z₀ cosθ₀ : ℂ) :
    reflectedField Erp Ers Z₀ cosθ₀ =
      quadrivector (-Erp * cosθ₀) (Erp / Z₀) Ers (-Ers / Z₀ * cosθ₀) := by rfl

@[simp]
theorem reflectedField_zero (Erp Ers Z₀ cosθ₀ : ℂ) :
    reflectedField Erp Ers Z₀ cosθ₀ 0 = -Erp * cosθ₀ := by rfl

@[simp]
theorem reflectedField_one (Erp Ers Z₀ cosθ₀ : ℂ) :
    reflectedField Erp Ers Z₀ cosθ₀ 1 = Erp / Z₀ := by rfl

@[simp]
theorem reflectedField_two (Erp Ers Z₀ cosθ₀ : ℂ) :
    reflectedField Erp Ers Z₀ cosθ₀ 2 = Ers := by rfl

@[simp]
theorem reflectedField_three (Erp Ers Z₀ cosθ₀ : ℂ) :
    reflectedField Erp Ers Z₀ cosθ₀ 3 = -Ers / Z₀ * cosθ₀ := by rfl

/-- Transmitted electromagnetic quadrivector `Ψ_t` using the substrate transmission angle
`cosθ₂` in the fourth component (repaired Eq. (39), consistent with Eq. (43)). -/
noncomputable def transmittedField (Etp Ets Z₂ cosθ₂ : ℂ) : Fin 4 → ℂ :=
  quadrivector (Etp * cosθ₂) (Etp / Z₂) Ets (Ets / Z₂ * cosθ₂)

/-- Definitional formula for `transmittedField`. -/
theorem transmittedField_def (Etp Ets Z₂ cosθ₂ : ℂ) :
    transmittedField Etp Ets Z₂ cosθ₂ =
      quadrivector (Etp * cosθ₂) (Etp / Z₂) Ets (Ets / Z₂ * cosθ₂) := by rfl

@[simp]
theorem transmittedField_zero (Etp Ets Z₂ cosθ₂ : ℂ) :
    transmittedField Etp Ets Z₂ cosθ₂ 0 = Etp * cosθ₂ := by rfl

@[simp]
theorem transmittedField_one (Etp Ets Z₂ cosθ₂ : ℂ) :
    transmittedField Etp Ets Z₂ cosθ₂ 1 = Etp / Z₂ := by rfl

@[simp]
theorem transmittedField_two (Etp Ets Z₂ cosθ₂ : ℂ) :
    transmittedField Etp Ets Z₂ cosθ₂ 2 = Ets := by rfl

@[simp]
theorem transmittedField_three (Etp Ets Z₂ cosθ₂ : ℂ) :
    transmittedField Etp Ets Z₂ cosθ₂ 3 = Ets / Z₂ * cosθ₂ := by rfl

/-- Literal source expression for `Ψ_t` in Eq. (39), which writes `\cos\theta_0`
instead of `\cos\theta_2` in the fourth entry. -/
noncomputable def paperTransmittedFieldLiteral (Etp Ets Z₂ cosθ₂ cosθ₀ : ℂ) : Fin 4 → ℂ :=
  quadrivector (Etp * cosθ₂) (Etp / Z₂) Ets (Ets / Z₂ * cosθ₀)

/-- Definitional formula for `paperTransmittedFieldLiteral`. -/
theorem paperTransmittedFieldLiteral_def (Etp Ets Z₂ cosθ₂ cosθ₀ : ℂ) :
    paperTransmittedFieldLiteral Etp Ets Z₂ cosθ₂ cosθ₀ =
      quadrivector (Etp * cosθ₂) (Etp / Z₂) Ets (Ets / Z₂ * cosθ₀) := by rfl

/-- Auxiliary boundary-elimination coefficient `P_μ^p` in Eq. (43), parameterized by `sgn = +1`
(`μ = i`) or `sgn = -1` (`μ = r`). -/
noncomputable def auxPp (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ sgn : ℂ) : ℂ :=
  sgn * cosθ₀ * (T 0 0 - T 1 0 * Z₂ * cosθ₂) + (T 0 1 - T 1 1 * Z₂ * cosθ₂) / Z₀

/-- Auxiliary boundary-elimination coefficient `P_μ^s` in Eq. (43). -/
noncomputable def auxPs (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ sgn : ℂ) : ℂ :=
  sgn * (cosθ₀ / Z₀) * (T 0 3 - T 1 3 * Z₂ * cosθ₂) + (T 0 2 - T 1 2 * Z₂ * cosθ₂)

/-- Auxiliary boundary-elimination coefficient `Q_μ^p` in Eq. (43). -/
noncomputable def auxQp (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ sgn : ℂ) : ℂ :=
  sgn * cosθ₀ * (T 2 0 * (cosθ₂ / Z₂) - T 3 0) +
    (T 2 1 * (cosθ₂ / Z₂) - T 3 1) / Z₀

/-- Auxiliary boundary-elimination coefficient `Q_μ^s` in Eq. (43). -/
noncomputable def auxQs (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ sgn : ℂ) : ℂ :=
  sgn * (cosθ₀ / Z₀) * (T 2 3 * (cosθ₂ / Z₂) - T 3 3) +
    (T 2 2 * (cosθ₂ / Z₂) - T 3 2)

/-- Definitional formula for `auxPp`. -/
theorem auxPp_def (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ sgn : ℂ) :
    auxPp T Z₀ Z₂ cosθ₀ cosθ₂ sgn =
      sgn * cosθ₀ * (T 0 0 - T 1 0 * Z₂ * cosθ₂) + (T 0 1 - T 1 1 * Z₂ * cosθ₂) / Z₀ := by
  rfl

/-- Definitional formula for `auxPs`. -/
theorem auxPs_def (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ sgn : ℂ) :
    auxPs T Z₀ Z₂ cosθ₀ cosθ₂ sgn =
      sgn * (cosθ₀ / Z₀) * (T 0 3 - T 1 3 * Z₂ * cosθ₂) +
        (T 0 2 - T 1 2 * Z₂ * cosθ₂) := by
  rfl

/-- Definitional formula for `auxQp`. -/
theorem auxQp_def (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ sgn : ℂ) :
    auxQp T Z₀ Z₂ cosθ₀ cosθ₂ sgn =
      sgn * cosθ₀ * (T 2 0 * (cosθ₂ / Z₂) - T 3 0) +
        (T 2 1 * (cosθ₂ / Z₂) - T 3 1) / Z₀ := by
  rfl

/-- Definitional formula for `auxQs`. -/
theorem auxQs_def (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ sgn : ℂ) :
    auxQs T Z₀ Z₂ cosθ₀ cosθ₂ sgn =
      sgn * (cosθ₀ / Z₀) * (T 2 3 * (cosθ₂ / Z₂) - T 3 3) +
        (T 2 2 * (cosθ₂ / Z₂) - T 3 2) := by
  rfl

/-- Denominator `P_r^s Q_r^p - P_r^p Q_r^s` of the `2 × 2` reflection matrix in Eq. (42). -/
noncomputable def reflectionDenom (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ : ℂ) : ℂ :=
  auxPs T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * auxQp T Z₀ Z₂ cosθ₀ cosθ₂ (-1) -
    auxPp T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * auxQs T Z₀ Z₂ cosθ₀ cosθ₂ (-1)

/-- Definitional formula for `reflectionDenom`. -/
theorem reflectionDenom_def (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ : ℂ) :
    reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ =
      auxPs T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * auxQp T Z₀ Z₂ cosθ₀ cosθ₂ (-1) -
        auxPp T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * auxQs T Z₀ Z₂ cosθ₀ cosθ₂ (-1) := by
  rfl

/-- The `2 × 2` complex-amplitude reflection matrix `r` in Eq. (42). -/
noncomputable def reflectionMatrix (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let Pip := auxPp T Z₀ Z₂ cosθ₀ cosθ₂ 1
  let Prp := auxPp T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  let Pis := auxPs T Z₀ Z₂ cosθ₀ cosθ₂ 1
  let Prs := auxPs T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  let Qip := auxQp T Z₀ Z₂ cosθ₀ cosθ₂ 1
  let Qrp := auxQp T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  let Qis := auxQs T Z₀ Z₂ cosθ₀ cosθ₂ 1
  let Qrs := auxQs T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  (reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂)⁻¹ •
    !![Pip * Qrs - Prs * Qip, Pis * Qrs - Prs * Qis;
       Prp * Qip - Pip * Qrp, Prp * Qis - Pis * Qrp]

/-- Definitional formula for `reflectionMatrix`. -/
theorem reflectionMatrix_def (T : Matrix (Fin 4) (Fin 4) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ : ℂ) :
    reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂ =
      let Pip := auxPp T Z₀ Z₂ cosθ₀ cosθ₂ 1
      let Prp := auxPp T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
      let Pis := auxPs T Z₀ Z₂ cosθ₀ cosθ₂ 1
      let Prs := auxPs T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
      let Qip := auxQp T Z₀ Z₂ cosθ₀ cosθ₂ 1
      let Qrp := auxQp T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
      let Qis := auxQs T Z₀ Z₂ cosθ₀ cosθ₂ 1
      let Qrs := auxQs T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
      (reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂)⁻¹ •
        !![Pip * Qrs - Prs * Qip, Pis * Qrs - Prs * Qis;
           Prp * Qip - Pip * Qrp, Prp * Qis - Pis * Qrp] := by
  rfl

/-- Reflectance `R_μ = |r_{pμ}|^2 + |r_{sμ}|^2` for `μ ∈ {0 (p), 1 (s)}` in Eq. (44). -/
noncomputable def reflectance (r : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 2) : ℝ :=
  ‖r 0 μ‖ ^ 2 + ‖r 1 μ‖ ^ 2

/-- Definitional formula for `reflectance`. -/
theorem reflectance_def (r : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 2) :
    reflectance r μ = ‖r 0 μ‖ ^ 2 + ‖r 1 μ‖ ^ 2 := by rfl

/-- Repaired `2 × 2` complex-amplitude transmission matrix `t` (Eq. (47) with the corrected
sign on `r_{pp} T_{22} / Z_0` in `t_{pp}`). -/
noncomputable def transmissionMatrix (T : Matrix (Fin 4) (Fin 4) ℂ) (r : Matrix (Fin 2) (Fin 2) ℂ)
    (Z₀ Z₂ cosθ₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let rpp := r 0 0
  let rps := r 0 1
  let rsp := r 1 0
  let rss := r 1 1
  !![Z₂ * (T 1 0 * cosθ₀ * (1 - rpp) + (T 1 1 / Z₀) * (1 + rpp) +
        rsp * (T 1 2 - T 1 3 * (cosθ₀ / Z₀))),
     Z₂ * (T 1 2 + T 1 3 * (cosθ₀ / Z₀) + rss * (T 1 2 - T 1 3 * (cosθ₀ / Z₀)) +
        rps * (T 1 1 / Z₀ - T 1 0 * cosθ₀));
     T 2 0 * cosθ₀ + T 2 1 / Z₀ + rpp * (-T 2 0 * cosθ₀ + T 2 1 / Z₀) +
        rsp * (T 2 2 - T 2 3 * (cosθ₀ / Z₀)),
     T 2 2 + T 2 3 * (cosθ₀ / Z₀) + rss * (T 2 2 - T 2 3 * (cosθ₀ / Z₀)) +
        rps * (T 2 1 / Z₀ - T 2 0 * cosθ₀)]

/-- Definitional formula for `transmissionMatrix`. -/
theorem transmissionMatrix_def (T : Matrix (Fin 4) (Fin 4) ℂ) (r : Matrix (Fin 2) (Fin 2) ℂ)
    (Z₀ Z₂ cosθ₀ : ℂ) :
    transmissionMatrix T r Z₀ Z₂ cosθ₀ =
      let rpp := r 0 0
      let rps := r 0 1
      let rsp := r 1 0
      let rss := r 1 1
      !![Z₂ * (T 1 0 * cosθ₀ * (1 - rpp) + (T 1 1 / Z₀) * (1 + rpp) +
            rsp * (T 1 2 - T 1 3 * (cosθ₀ / Z₀))),
         Z₂ * (T 1 2 + T 1 3 * (cosθ₀ / Z₀) + rss * (T 1 2 - T 1 3 * (cosθ₀ / Z₀)) +
            rps * (T 1 1 / Z₀ - T 1 0 * cosθ₀));
         T 2 0 * cosθ₀ + T 2 1 / Z₀ + rpp * (-T 2 0 * cosθ₀ + T 2 1 / Z₀) +
            rsp * (T 2 2 - T 2 3 * (cosθ₀ / Z₀)),
         T 2 2 + T 2 3 * (cosθ₀ / Z₀) + rss * (T 2 2 - T 2 3 * (cosθ₀ / Z₀)) +
            rps * (T 2 1 / Z₀ - T 2 0 * cosθ₀)] := by
  rfl

/-- Literal source expression for the `2 × 2` transmission matrix in Eq. (47), where the
`(0, 0)` entry `t_{pp}` uses `(T_{21}\cos\theta_0 + T_{22}/Z_0)(1 - r_{pp})`. -/
noncomputable def paperTransmissionMatrixLiteral (T : Matrix (Fin 4) (Fin 4) ℂ)
    (r : Matrix (Fin 2) (Fin 2) ℂ) (Z₀ Z₂ cosθ₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let rpp := r 0 0
  let rps := r 0 1
  let rsp := r 1 0
  let rss := r 1 1
  !![Z₂ * ((T 1 0 * cosθ₀ + T 1 1 / Z₀) * (1 - rpp) +
        rsp * (T 1 2 - T 1 3 * (cosθ₀ / Z₀))),
     Z₂ * (T 1 2 + T 1 3 * (cosθ₀ / Z₀) + rss * (T 1 2 - T 1 3 * (cosθ₀ / Z₀)) +
        rps * (T 1 1 / Z₀ - T 1 0 * cosθ₀));
     T 2 0 * cosθ₀ + T 2 1 / Z₀ + rpp * (-T 2 0 * cosθ₀ + T 2 1 / Z₀) +
        rsp * (T 2 2 - T 2 3 * (cosθ₀ / Z₀)),
     T 2 2 + T 2 3 * (cosθ₀ / Z₀) + rss * (T 2 2 - T 2 3 * (cosθ₀ / Z₀)) +
        rps * (T 2 1 / Z₀ - T 2 0 * cosθ₀)]

/-- Definitional formula for `paperTransmissionMatrixLiteral`. -/
theorem paperTransmissionMatrixLiteral_def (T : Matrix (Fin 4) (Fin 4) ℂ)
    (r : Matrix (Fin 2) (Fin 2) ℂ) (Z₀ Z₂ cosθ₀ : ℂ) :
    paperTransmissionMatrixLiteral T r Z₀ Z₂ cosθ₀ =
      let rpp := r 0 0
      let rps := r 0 1
      let rsp := r 1 0
      let rss := r 1 1
      !![Z₂ * ((T 1 0 * cosθ₀ + T 1 1 / Z₀) * (1 - rpp) +
            rsp * (T 1 2 - T 1 3 * (cosθ₀ / Z₀))),
         Z₂ * (T 1 2 + T 1 3 * (cosθ₀ / Z₀) + rss * (T 1 2 - T 1 3 * (cosθ₀ / Z₀)) +
            rps * (T 1 1 / Z₀ - T 1 0 * cosθ₀));
         T 2 0 * cosθ₀ + T 2 1 / Z₀ + rpp * (-T 2 0 * cosθ₀ + T 2 1 / Z₀) +
            rsp * (T 2 2 - T 2 3 * (cosθ₀ / Z₀)),
         T 2 2 + T 2 3 * (cosθ₀ / Z₀) + rss * (T 2 2 - T 2 3 * (cosθ₀ / Z₀)) +
            rps * (T 2 1 / Z₀ - T 2 0 * cosθ₀)] := by
  rfl

/-- Transmittance `T_μ = (Z₀ cos θ₂)/(Z₂ cos θ₀) (|t_{pμ}|^2 + |t_{sμ}|^2)` for
`μ ∈ {0 (p), 1 (s)}` in Eq. (48). -/
noncomputable def transmittance (t : Matrix (Fin 2) (Fin 2) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ : ℝ)
    (μ : Fin 2) : ℝ :=
  (Z₀ * cosθ₂) / (Z₂ * cosθ₀) * (‖t 0 μ‖ ^ 2 + ‖t 1 μ‖ ^ 2)

/-- Definitional formula for `transmittance`. -/
theorem transmittance_def (t : Matrix (Fin 2) (Fin 2) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ : ℝ)
    (μ : Fin 2) :
    transmittance t Z₀ Z₂ cosθ₀ cosθ₂ μ =
      (Z₀ * cosθ₂) / (Z₂ * cosθ₀) * (‖t 0 μ‖ ^ 2 + ‖t 1 μ‖ ^ 2) := by
  rfl

end Papers.arxiv_2403_00150
