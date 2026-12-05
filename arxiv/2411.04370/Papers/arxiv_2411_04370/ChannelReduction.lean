module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Bruno Clerckx, "Non-Reciprocal
   Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in Full-Duplex
   Systems", arXiv:2411.04370 (v1), https://arxiv.org/abs/2411.04370v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04370.MultiportModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Channel Reduction, Structural Scattering, and Case-Study Rate Model (`arXiv:2411.04370v1`)

This module formalizes Sections III.B and IV.A (and the Section IV.B power upper-bound definitions)
of Hongyu Li and Bruno Clerckx, *Non-Reciprocal Beyond Diagonal RIS: Multiport Network Models and
Performance Benefits in Full-Duplex Systems* (`arXiv:2411.04370v1`):

1. **Assumptions 1–3 & Result 1**: matched-port zero reflection (`matchedImpedance_scattering`),
   unilateral/no-mutual-coupling full-duplex impedance (`fullDuplexZTR`, `simplifiedImpedance`),
   transfer-matrix reduction with `Γ_T = 0, Γ_R = 0` (`generalChannel_zero_gamma`), and the
   repaired explicit scattering blocks (`result1STT`..`result1SRI`, `result1B`, `result1A*`).
2. **Assumption 4, Result 2 & Remark 2**: elimination of `Z_TR = 0` reducing `generalChannel` to
   `ssChannel H_RT H_RI Θ H_IT = H_RT + H_RI * (Θ - 1) * H_IT`, the partitioned $2 \times 2$
   channel form (`ssChannel_fromBlocks`), and comparison with the no-structural-scattering model
   `noSSChannel` (`ssChannel_eq_noSSChannel_sub`).
3. **Section IV.A Case Study & Normalized Channel Quantities**: Assumptions 5–6 and Result 3
   (`caseChannelSS`, `caseChannelNoSS`), channel-strength quadratics (`strengthSS_D`,
   `strengthSS_U`, `strengthNoSS_D`, `strengthNoSS_U`), achievable rates (`rateSS_D`, `rateSS_U`,
   `rateNoSS_D`, `rateNoSS_U`), normalized vectors (`normalizeVec`), phases (`phaseFactor`,
   `alphaD`, `alphaU`), and theoretical upper-bound expressions (`maxStrengthSS_D`,
   `maxStrengthSS_U`, `maxStrengthNoSS_D`, `maxStrengthNoSS_U`).

## Source correspondence

- `FINAL_VERSION.tex` Sec. III.B, Assumption 1: `matchedImpedance_scattering`,
  `isUnit_det_matchedImpedance_add`.
- `FINAL_VERSION.tex` Sec. III.B, Assumptions 2–3, Eq. (11): `fullDuplexZTR`, `simplifiedImpedance`.
- `FINAL_VERSION.tex` Sec. III.B, Result 1, Eqs. (12)–(14b): `result1B`, `result1AII`,
  `result1AIR`, `result1ARI`, `result1ARR`, `result1STT`, `result1STI`, `result1SIT`, `result1SII`,
  `result1SRT`, `result1SRI`, `generalChannel_zero_gamma`, `isUnit_det_simplifiedImpedance_add`,
  `scatteringOfImpedance_simplifiedImpedance_blocks`, `result1_generalChannel`.
- `FINAL_VERSION.tex` Sec. III.B, Assumption 4, Result 2, Remark 2, Eqs. (15)–(22):
  `ssChannel`, `noSSChannel`, `result2_generalChannel_zero_ZTR`, `ssChannel_eq_noSSChannel_sub`,
  `ssChannel_zero`, `ssChannel_fromBlocks`.
- `FINAL_VERSION.tex` Sec. IV.A, Assumptions 5–6, Result 3, Eqs. (23)–(29b): `caseChannelSS`,
  `caseChannelNoSS`, `result3_ssChannel`, `result3_noSSChannel`, `strengthSS_D`, `strengthSS_U`,
  `strengthNoSS_D`, `strengthNoSS_U`, `rateSS_D`, `rateSS_U`, `rateNoSS_D`, `rateNoSS_U`.
- `FINAL_VERSION.tex` Sec. IV.B, Eqs. (30)–(37): `normalizeVec`, `phaseFactor`, `alphaD`,
  `alphaU`, `maxStrengthSS_D`, `maxStrengthSS_U`, `maxStrengthNoSS_D`, `maxStrengthNoSS_U`.

## Formalization Notes

- In `FINAL_VERSION.tex` lines 293–294 (Result 1, Eq. (13a)), the paper writes
  `S_TT = -(1/(2Z₀)) Z_TR A Z_RT` and `S_TI = -(1/(2Z₀)) Z_TR A Z_RI`, which is non-conformable
  when `N_I > 0` and omits the `A_RI * Z_IT` term in `S_TT`. The exact formulas are
  `result1STT = -(1/(2Z₀)) • (Z_TR * (A_RI * Z_IT + A_RR * Z_RT))` and
  `result1STI = -(1/(2Z₀)) • (Z_TR * A_RR * Z_RI)` (counterexample in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2411_04370

open Matrix

/-! ### 1. Assumptions 1–3 and Result 1 (Section III.B) -/

section Result1

/-- Assumption 1: a port network matched to the reference impedance `Z₀ • 1` has zero scattering
matrix (`Γ = 0`). -/
@[simp]
theorem matchedImpedance_scattering {n : Type*} [Fintype n] [DecidableEq n] (Z₀ : ℝ) :
    scatteringOfImpedance Z₀ (Z₀ • (1 : Matrix n n ℂ)) = 0 := by
  rw [← Complex.coe_smul, scatteringOfImpedance_def, sub_self, mul_zero]

/-- Invertibility of `Z₀ • 1 + Z₀ • 1` for nonzero reference impedance `Z₀`. -/
theorem isUnit_det_matchedImpedance_add {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) :
    IsUnit (((Z₀ : ℂ) • (1 : Matrix n n ℂ) + (Z₀ : ℂ) • 1).det) := by
  have h2Z₀ : (2 * (Z₀ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hZ₀)
  have hsum : (Z₀ : ℂ) • (1 : Matrix n n ℂ) + (Z₀ : ℂ) • 1 = (2 * (Z₀ : ℂ)) • 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsum, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (pow_ne_zero _ h2Z₀).isUnit

/-- Assumption 2: full-duplex cross-impedance block `Z_TR = blkdiag(Z_TBRB, 0)` over
`(T_B ⊕ T_U) × (R_B ⊕ R_D)`, keeping only BS self-interference `Z_TBRB`. -/
noncomputable def fullDuplexZTR {T_B T_U R_B R_D : Type*}
    (Z_TBRB : Matrix T_B R_B ℂ) : Matrix (T_B ⊕ T_U) (R_B ⊕ R_D) ℂ :=
  Matrix.fromBlocks Z_TBRB 0 0 0

/-- Definitional unfolding of `fullDuplexZTR`. -/
theorem fullDuplexZTR_def {T_B T_U R_B R_D : Type*} (Z_TBRB : Matrix T_B R_B ℂ) :
    fullDuplexZTR (T_U := T_U) (R_D := R_D) Z_TBRB = Matrix.fromBlocks Z_TBRB 0 0 0 := by
  rfl

/-- Top-left block of `fullDuplexZTR` equals `Z_TBRB`. -/
@[simp, grind =]
theorem fullDuplexZTR_apply_inl_inl {T_B T_U R_B R_D : Type*}
    (Z_TBRB : Matrix T_B R_B ℂ) (t : T_B) (r : R_B) :
    fullDuplexZTR (T_U := T_U) (R_D := R_D) Z_TBRB (Sum.inl t) (Sum.inl r) = Z_TBRB t r := by
  rfl

/-- When BS self-interference `Z_TBRB = 0`, `fullDuplexZTR` vanishes (Assumption 4). -/
@[simp]
theorem fullDuplexZTR_eq_zero_of_TBRB_zero {T_B T_U R_B R_D : Type*} :
    fullDuplexZTR (T_B := T_B) (T_U := T_U) (R_B := R_B) (R_D := R_D) 0 = 0 := by
  rw [fullDuplexZTR_def, Matrix.fromBlocks_zero]

/-- Assumptions 2 and 3: simplified $N$-port impedance matrix with matched uncoupled blocks
`Z_TT = Z₀ • 1`, `Z_II = Z₀ • 1`, `Z_RR = Z₀ • 1` and unilateral zeros `Z_TI = 0`, `Z_IR = 0`. -/
noncomputable def simplifiedImpedance {T I R : Type*}
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ :=
  blockMatrix3 ((Z₀ : ℂ) • 1) 0 Z_TR Z_IT ((Z₀ : ℂ) • 1) 0 Z_RT Z_RI ((Z₀ : ℂ) • 1)

/-- Definitional unfolding of `simplifiedImpedance`. -/
theorem simplifiedImpedance_def {T I R : Type*} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI =
      blockMatrix3 ((Z₀ : ℂ) • 1) 0 Z_TR Z_IT ((Z₀ : ℂ) • 1) 0 Z_RT Z_RI ((Z₀ : ℂ) • 1) := by
  rfl

/-- Auxiliary Schur matrix $\mathbf{B}$ from Result 1, Eq. (14b). -/
noncomputable def result1B {T I R : Type*} [Fintype T] [Fintype I]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix R R ℂ :=
  (2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR) +
    ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_RI * Z_IT * Z_TR)

/-- Definitional unfolding of `result1B`. -/
theorem result1B_def {T I R : Type*} [Fintype T] [Fintype I]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1B Z₀ Z_TR Z_IT Z_RT Z_RI =
      (2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR) +
        ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_RI * Z_IT * Z_TR) := by
  rfl

/-- Top-left block $\mathbf{A}_{II}$ of $\mathbf{A}$ in Result 1, Eq. (14a). -/
noncomputable def result1AII {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq I] [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix I I ℂ :=
  (2 * (Z₀ : ℂ))⁻¹ • 1 -
    ((8 * (Z₀ : ℂ) ^ 3)⁻¹) • (Z_IT * Z_TR * (result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹ * Z_RI)

/-- Top-right block $\mathbf{A}_{IR}$ of $\mathbf{A}$ in Result 1, Eq. (14a). -/
noncomputable def result1AIR {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix I R ℂ :=
  ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_IT * Z_TR * (result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹)

/-- Bottom-left block $\mathbf{A}_{RI}$ of $\mathbf{A}$ in Result 1, Eq. (14a). -/
noncomputable def result1ARI {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix R I ℂ :=
  -((2 * (Z₀ : ℂ))⁻¹) • ((result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹ * Z_RI)

/-- Bottom-right block $\mathbf{A}_{RR}$ of $\mathbf{A}$ in Result 1, Eq. (14a). -/
noncomputable def result1ARR {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix R R ℂ :=
  (result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹

/-- Definitional unfolding of `result1AII`. -/
theorem result1AII_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq I] [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1AII Z₀ Z_TR Z_IT Z_RT Z_RI =
      (2 * (Z₀ : ℂ))⁻¹ • 1 -
        ((8 * (Z₀ : ℂ) ^ 3)⁻¹) •
          (Z_IT * Z_TR * (result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹ * Z_RI) := by
  rfl

/-- Definitional unfolding of `result1AIR`. -/
theorem result1AIR_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI =
      ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_IT * Z_TR * (result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹) := by
  rfl

/-- Definitional unfolding of `result1ARI`. -/
theorem result1ARI_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1ARI Z₀ Z_TR Z_IT Z_RT Z_RI =
      -((2 * (Z₀ : ℂ))⁻¹) • ((result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹ * Z_RI) := by
  rfl

/-- Definitional unfolding of `result1ARR`. -/
theorem result1ARR_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI = (result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹ := by
  rfl

/-- Repaired block $\mathbf{S}_{TT} = -\frac{1}{2Z_0}\mathbf{Z}_{TR}(\mathbf{A}_{RI}\mathbf{Z}_{IT}
+ \mathbf{A}_{RR}\mathbf{Z}_{RT})$ from Result 1, Eq. (13a). -/
noncomputable def result1STT {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix T T ℂ :=
  -((2 * (Z₀ : ℂ))⁻¹) •
    (Z_TR * (result1ARI Z₀ Z_TR Z_IT Z_RT Z_RI * Z_IT +
      result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RT))

/-- Repaired block $\mathbf{S}_{TI} = -\frac{1}{2Z_0}\mathbf{Z}_{TR}\mathbf{A}_{RR}\mathbf{Z}_{RI}$
from Result 1, Eq. (13a). -/
noncomputable def result1STI {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix T I ℂ :=
  -((2 * (Z₀ : ℂ))⁻¹) • (Z_TR * result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RI)

/-- Block $\mathbf{S}_{IT} = \mathbf{A}_{II}\mathbf{Z}_{IT} + \mathbf{A}_{IR}\mathbf{Z}_{RT}$
from Result 1, Eq. (13b). -/
noncomputable def result1SIT {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq I] [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix I T ℂ :=
  result1AII Z₀ Z_TR Z_IT Z_RT Z_RI * Z_IT + result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RT

/-- Block $\mathbf{S}_{II} = \mathbf{A}_{IR}\mathbf{Z}_{RI}$ from Result 1, Eq. (13b). -/
noncomputable def result1SII {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix I I ℂ :=
  result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RI

/-- Block $\mathbf{S}_{RT} = \mathbf{A}_{RI}\mathbf{Z}_{IT} + \mathbf{A}_{RR}\mathbf{Z}_{RT}$
from Result 1, Eq. (13c). -/
noncomputable def result1SRT {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix R T ℂ :=
  result1ARI Z₀ Z_TR Z_IT Z_RT Z_RI * Z_IT + result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RT

/-- Block $\mathbf{S}_{RI} = \mathbf{A}_{RR}\mathbf{Z}_{RI}$ from Result 1, Eq. (13c). -/
noncomputable def result1SRI {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) : Matrix R I ℂ :=
  result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RI

/-- Definitional unfolding of `result1STT`. -/
theorem result1STT_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1STT Z₀ Z_TR Z_IT Z_RT Z_RI =
      -((2 * (Z₀ : ℂ))⁻¹) •
        (Z_TR * (result1ARI Z₀ Z_TR Z_IT Z_RT Z_RI * Z_IT +
          result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RT)) := by
  rfl

/-- Definitional unfolding of `result1STI`. -/
theorem result1STI_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1STI Z₀ Z_TR Z_IT Z_RT Z_RI =
      -((2 * (Z₀ : ℂ))⁻¹) • (Z_TR * result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RI) := by
  rfl

/-- Definitional unfolding of `result1SIT`. -/
theorem result1SIT_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq I] [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI =
      result1AII Z₀ Z_TR Z_IT Z_RT Z_RI * Z_IT + result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RT := by
  rfl

/-- Definitional unfolding of `result1SII`. -/
theorem result1SII_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1SII Z₀ Z_TR Z_IT Z_RT Z_RI = result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RI := by
  rfl

/-- Definitional unfolding of `result1SRT`. -/
theorem result1SRT_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI =
      result1ARI Z₀ Z_TR Z_IT Z_RT Z_RI * Z_IT + result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RT := by
  rfl

/-- Definitional unfolding of `result1SRI`. -/
theorem result1SRI_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq R] (Z₀ : ℝ) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI = result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI * Z_RI := by
  rfl

private lemma isUnit_det_one_sub_gammaBlock_zero {T I R : Type*} [Fintype T] [Fintype I]
    [Fintype R] [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Θ : Matrix I I ℂ)
    (S_TT : Matrix T T ℂ) (S_TI : Matrix T I ℂ) (S_TR : Matrix T R ℂ)
    (S_IT : Matrix I T ℂ) (S_II : Matrix I I ℂ) (S_IR : Matrix I R ℂ)
    (S_RT : Matrix R T ℂ) (S_RI : Matrix R I ℂ) (S_RR : Matrix R R ℂ)
    (hLoop : IsUnit (1 - Θ * S_II).det) :
    IsUnit (1 - gammaBlock (0 : Matrix T T ℂ) Θ (0 : Matrix R R ℂ) *
      blockMatrix3 S_TT S_TI S_TR S_IT S_II S_IR S_RT S_RI S_RR).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v_T : T → ℂ := fun t ↦ v (Sum.inl t)
  let v_I : I → ℂ := fun i ↦ v (Sum.inr (Sum.inl i))
  let v_R : R → ℂ := fun r ↦ v (Sum.inr (Sum.inr r))
  have hv_elim : v = Sum.elim v_T (Sum.elim v_I v_R) := by
    ext p; rcases p with t | (i | r) <;> rfl
  rw [hv_elim, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    blockMatrix3_mulVec, gammaBlock_mulVec] at hv
  have hvT : v_T = 0 := by
    ext t
    simpa [sub_eq_zero] using congrFun hv (Sum.inl t)
  have hvR : v_R = 0 := by
    ext r
    simpa [sub_eq_zero] using congrFun hv (Sum.inr (Sum.inr r))
  have hvI : v_I = 0 := by
    have hlin : (1 - Θ * S_II) *ᵥ v_I = 0 := by
      ext i
      have hi := congrFun hv (Sum.inr (Sum.inl i))
      simp only [Pi.sub_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, hvT, hvR,
        Matrix.mulVec_zero, zero_add, add_zero, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec] at hi ⊢
      exact hi
    have hmul := congrArg ((1 - Θ * S_II)⁻¹ *ᵥ ·) hlin
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLoop, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  apply hv_ne
  rw [hv_elim, hvT, hvI, hvR]
  ext p
  rcases p with t | (i | r) <;> rfl

/-- Exact transfer-block formulas when `Γ_T = 0` and `Γ_R = 0` (Assumption 1), giving Eq. (12). -/
theorem generalChannel_zero_gamma {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Θ : Matrix I I ℂ)
    (S_TT : Matrix T T ℂ) (S_TI : Matrix T I ℂ) (S_TR : Matrix T R ℂ)
    (S_IT : Matrix I T ℂ) (S_II : Matrix I I ℂ) (S_IR : Matrix I R ℂ)
    (S_RT : Matrix R T ℂ) (S_RI : Matrix R I ℂ) (S_RR : Matrix R R ℂ)
    (hLoop : IsUnit (1 - Θ * S_II).det) :
    let S := blockMatrix3 S_TT S_TI S_TR S_IT S_II S_IR S_RT S_RI S_RR
    transferTT 0 Θ 0 S = S_TT + S_TI * (1 - Θ * S_II)⁻¹ * Θ * S_IT ∧
    transferRT 0 Θ 0 S = S_RT + S_RI * (1 - Θ * S_II)⁻¹ * Θ * S_IT ∧
    generalChannel 0 Θ 0 S =
      (S_RT + S_RI * (1 - Θ * S_II)⁻¹ * Θ * S_IT) *
        (1 + S_TT + S_TI * (1 - Θ * S_II)⁻¹ * Θ * S_IT)⁻¹ := by
  intro S
  have hDet :=
    isUnit_det_one_sub_gammaBlock_zero Θ S_TT S_TI S_TR S_IT S_II S_IR S_RT S_RI S_RR hLoop
  have hcol : ∀ u_T : T → ℂ,
      let y := Sum.elim u_T (Sum.elim ((1 - Θ * S_II)⁻¹ *ᵥ (Θ *ᵥ (S_IT *ᵥ u_T))) 0)
      (1 - gammaBlock (0 : Matrix T T ℂ) Θ (0 : Matrix R R ℂ) * S) *ᵥ y =
        Sum.elim u_T (Sum.elim 0 0) := by
    intro u_T y
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    dsimp [y, S]
    rw [blockMatrix3_mulVec, gammaBlock_mulVec]
    have hII : (1 - Θ * S_II) *ᵥ ((1 - Θ * S_II)⁻¹ *ᵥ (Θ *ᵥ (S_IT *ᵥ u_T))) =
        Θ *ᵥ (S_IT *ᵥ u_T) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hLoop, Matrix.one_mulVec]
    have hIeq : ((1 - Θ * S_II)⁻¹ *ᵥ (Θ *ᵥ (S_IT *ᵥ u_T))) -
        Θ *ᵥ (S_IT *ᵥ u_T + S_II *ᵥ ((1 - Θ * S_II)⁻¹ *ᵥ (Θ *ᵥ (S_IT *ᵥ u_T))) +
          S_IR *ᵥ 0) = 0 := by
      rw [Matrix.mulVec_zero, add_zero, Matrix.mulVec_add]
      have h1 := hII
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h1
      linear_combination h1
    ext p
    rcases p with t | (i | r)
    · simp
    · exact congrFun hIeq i
    · simp
  have hT_eq : ∀ u_T : T → ℂ,
      transferTT 0 Θ 0 S *ᵥ u_T = (S_TT + S_TI * (1 - Θ * S_II)⁻¹ * Θ * S_IT) *ᵥ u_T := by
    intro u_T
    have hy : (1 - gammaBlock (0 : Matrix T T ℂ) Θ (0 : Matrix R R ℂ) * S)⁻¹ *ᵥ
        Sum.elim u_T (Sum.elim 0 0) =
        Sum.elim u_T (Sum.elim ((1 - Θ * S_II)⁻¹ *ᵥ (Θ *ᵥ (S_IT *ᵥ u_T))) 0) := by
      have h := congrArg ((1 - gammaBlock (0 : Matrix T T ℂ) Θ (0 : Matrix R R ℂ) * S)⁻¹ *ᵥ ·)
        (hcol u_T)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec] at h
      exact h.symm
    have hSy : transferMatrix 0 Θ 0 S *ᵥ Sum.elim u_T (Sum.elim 0 0) =
        S *ᵥ Sum.elim u_T (Sum.elim ((1 - Θ * S_II)⁻¹ *ᵥ (Θ *ᵥ (S_IT *ᵥ u_T))) 0) := by
      rw [transferMatrix_def, ← Matrix.mulVec_mulVec, hy]
    ext t
    have ht := congrFun hSy (Sum.inl t)
    conv at ht => rhs; dsimp [S]; rw [blockMatrix3_mulVec]
    simp only [Sum.elim_inl, Matrix.mulVec_zero, add_zero] at ht
    have ht_lhs : (transferMatrix 0 Θ 0 S *ᵥ Sum.elim u_T (Sum.elim 0 0)) (Sum.inl t) =
        (transferTT 0 Θ 0 S *ᵥ u_T) t := by
      simp [transferTT_def, Matrix.toBlocks₁₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [ht_lhs] at ht
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ht
  have hR_eq : ∀ u_T : T → ℂ,
      transferRT 0 Θ 0 S *ᵥ u_T = (S_RT + S_RI * (1 - Θ * S_II)⁻¹ * Θ * S_IT) *ᵥ u_T := by
    intro u_T
    have hy : (1 - gammaBlock (0 : Matrix T T ℂ) Θ (0 : Matrix R R ℂ) * S)⁻¹ *ᵥ
        Sum.elim u_T (Sum.elim 0 0) =
        Sum.elim u_T (Sum.elim ((1 - Θ * S_II)⁻¹ *ᵥ (Θ *ᵥ (S_IT *ᵥ u_T))) 0) := by
      have h := congrArg ((1 - gammaBlock (0 : Matrix T T ℂ) Θ (0 : Matrix R R ℂ) * S)⁻¹ *ᵥ ·)
        (hcol u_T)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec] at h
      exact h.symm
    have hSy : transferMatrix 0 Θ 0 S *ᵥ Sum.elim u_T (Sum.elim 0 0) =
        S *ᵥ Sum.elim u_T (Sum.elim ((1 - Θ * S_II)⁻¹ *ᵥ (Θ *ᵥ (S_IT *ᵥ u_T))) 0) := by
      rw [transferMatrix_def, ← Matrix.mulVec_mulVec, hy]
    ext r
    have hr := congrFun hSy (Sum.inr (Sum.inr r))
    conv at hr => rhs; dsimp [S]; rw [blockMatrix3_mulVec]
    simp only [Sum.elim_inr, Matrix.mulVec_zero, add_zero] at hr
    have hr_lhs : (transferMatrix 0 Θ 0 S *ᵥ Sum.elim u_T (Sum.elim 0 0)) (Sum.inr (Sum.inr r)) =
        (transferRT 0 Θ 0 S *ᵥ u_T) r := by
      simp [transferRT_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hr_lhs] at hr
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hr
  have hTT : transferTT 0 Θ 0 S = S_TT + S_TI * (1 - Θ * S_II)⁻¹ * Θ * S_IT := by
    ext t t'
    have := congrFun (hT_eq (Pi.single t' 1)) t
    simpa [Matrix.mulVec_single] using this
  have hRT : transferRT 0 Θ 0 S = S_RT + S_RI * (1 - Θ * S_II)⁻¹ * Θ * S_IT := by
    ext r t'
    have := congrFun (hR_eq (Pi.single t' 1)) r
    simpa [Matrix.mulVec_single] using this
  refine ⟨hTT, hRT, ?_⟩
  rw [generalChannel_def, hTT, hRT]
  simp [zero_add, add_zero, Matrix.one_mul, add_assoc]

/-- Invertibility of `simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + Z₀ • 1` when `Z₀ ≠ 0` and
the Schur matrix `result1B` is invertible. -/
theorem isUnit_det_simplifiedImpedance_add {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ)
    (hB : IsUnit (result1B Z₀ Z_TR Z_IT Z_RT Z_RI).det) :
    IsUnit (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + (Z₀ : ℂ) • 1).det := by
  have h2Z₀ : (2 * (Z₀ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hZ₀)
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx_ne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x_T : T → ℂ := fun t ↦ x (Sum.inl t)
  let x_I : I → ℂ := fun i ↦ x (Sum.inr (Sum.inl i))
  let x_R : R → ℂ := fun r ↦ x (Sum.inr (Sum.inr r))
  have hx_elim : x = Sum.elim x_T (Sum.elim x_I x_R) := by
    ext p; rcases p with t | (i | r) <;> rfl
  have hZadd : simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + (Z₀ : ℂ) • 1 =
      blockMatrix3 ((2 * (Z₀ : ℂ)) • 1) 0 Z_TR Z_IT ((2 * (Z₀ : ℂ)) • 1) 0
        Z_RT Z_RI ((2 * (Z₀ : ℂ)) • 1) := by
    ext p q
    rcases p with t | (i | r) <;> rcases q with t' | (i' | r') <;>
      simp [simplifiedImpedance_def, Matrix.one_apply, two_mul, add_smul]
  rw [hx_elim, hZadd, blockMatrix3_mulVec] at hx
  have hxT_eq : x_T = -((2 * (Z₀ : ℂ))⁻¹) • (Z_TR *ᵥ x_R) := by
    ext t
    have ht := congrFun hx (Sum.inl t)
    simp only [Sum.elim_inl, Pi.zero_apply, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
    have hmul : (2 * (Z₀ : ℂ)) * x_T t = -(Z_TR *ᵥ x_R) t := eq_neg_of_add_eq_zero_left ht
    have hdiv := congrArg ((2 * (Z₀ : ℂ))⁻¹ * ·) hmul
    rw [← mul_assoc, inv_mul_cancel₀ h2Z₀, one_mul] at hdiv
    simpa [mul_neg, neg_mul] using hdiv
  have hxI_eq : x_I = ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_IT *ᵥ (Z_TR *ᵥ x_R)) := by
    ext i
    have hi := congrFun hx (Sum.inr (Sum.inl i))
    simp only [Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, Matrix.zero_mulVec, add_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [hxT_eq, Matrix.mulVec_smul] at hi
    have hmul : (2 * (Z₀ : ℂ)) * x_I i = (2 * (Z₀ : ℂ))⁻¹ * (Z_IT *ᵥ (Z_TR *ᵥ x_R)) i := by
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      linear_combination hi
    have hdiv := congrArg ((2 * (Z₀ : ℂ))⁻¹ * ·) hmul
    rw [← mul_assoc, inv_mul_cancel₀ h2Z₀, one_mul] at hdiv
    have h4 : (2 * (Z₀ : ℂ))⁻¹ * (2 * (Z₀ : ℂ))⁻¹ = (4 * (Z₀ : ℂ) ^ 2)⁻¹ := by
      field_simp [hZ₀]
      ring
    rw [← mul_assoc, h4] at hdiv
    exact hdiv
  have hxR_lin : result1B Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ x_R = 0 := by
    ext r
    have hr := congrFun hx (Sum.inr (Sum.inr r))
    simp only [Sum.elim_inr, Pi.zero_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr
    rw [hxT_eq, hxI_eq, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hr
    rw [result1B_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢
    linear_combination hr
  have hxR : x_R = 0 := by
    have h := congrArg ((result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹ *ᵥ ·) hxR_lin
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact h
  have hxT : x_T = 0 := by rw [hxT_eq, hxR, Matrix.mulVec_zero, smul_zero]
  have hxI : x_I = 0 := by rw [hxI_eq, hxR, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
  apply hx_ne
  rw [hx_elim, hxT, hxI, hxR]
  ext p
  rcases p with t | (i | r) <;> rfl

/-- Result 1, Eqs. (13a)–(13c) (repaired): explicit scattering matrix blocks of
`scatteringOfImpedance Z₀ (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI)`. -/
theorem scatteringOfImpedance_simplifiedImpedance_blocks {T I R : Type*} [Fintype T] [Fintype I]
    [Fintype R] [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ)
    (hB : IsUnit (result1B Z₀ Z_TR Z_IT Z_RT Z_RI).det) :
    let S := scatteringOfImpedance Z₀ (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI)
    (∀ t t', S (Sum.inl t) (Sum.inl t') = result1STT Z₀ Z_TR Z_IT Z_RT Z_RI t t') ∧
    (∀ t i, S (Sum.inl t) (Sum.inr (Sum.inl i)) = result1STI Z₀ Z_TR Z_IT Z_RT Z_RI t i) ∧
    (∀ i t, S (Sum.inr (Sum.inl i)) (Sum.inl t) = result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI i t) ∧
    (∀ i i', S (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i')) =
      result1SII Z₀ Z_TR Z_IT Z_RT Z_RI i i') ∧
    (∀ r t, S (Sum.inr (Sum.inr r)) (Sum.inl t) = result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI r t) ∧
    (∀ r i, S (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl i)) =
      result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI r i) := by
  intro S
  have h2Z₀ : (2 * (Z₀ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hZ₀)
  have hDet := isUnit_det_simplifiedImpedance_add hZ₀ Z_TR Z_IT Z_RT Z_RI hB
  let B := result1B Z₀ Z_TR Z_IT Z_RT Z_RI
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hA_I1 : (2 * (Z₀ : ℂ)) • result1AII Z₀ Z_TR Z_IT Z_RT Z_RI -
      ((2 * (Z₀ : ℂ))⁻¹) • (Z_IT * Z_TR * result1ARI Z₀ Z_TR Z_IT Z_RT Z_RI) = 1 := by
    have hc : (2 * (Z₀ : ℂ)) * (8 * (Z₀ : ℂ) ^ 3)⁻¹ = (4 * (Z₀ : ℂ) ^ 2)⁻¹ := by
      field_simp [hZ₀]; ring
    have hc2 : (2 * (Z₀ : ℂ))⁻¹ * (2 * (Z₀ : ℂ))⁻¹ = (4 * (Z₀ : ℂ) ^ 2)⁻¹ := by
      field_simp [hZ₀]; ring
    rw [result1AII_def, result1ARI_def, smul_sub, smul_smul, smul_smul,
      mul_inv_cancel₀ h2Z₀, one_smul, hc, Matrix.mul_smul, smul_smul, mul_neg, hc2, neg_smul]
    simp only [Matrix.mul_assoc]
    abel
  have hA_I2 : (2 * (Z₀ : ℂ)) • result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI -
      ((2 * (Z₀ : ℂ))⁻¹) • (Z_IT * Z_TR * result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI) = 0 := by
    rw [result1AIR_def, result1ARR_def, smul_smul]
    have hc : (2 * (Z₀ : ℂ)) * (4 * (Z₀ : ℂ) ^ 2)⁻¹ = (2 * (Z₀ : ℂ))⁻¹ := by
      field_simp [hZ₀]; ring
    rw [hc, sub_self]
  have hA_R1 : Z_RI * result1AII Z₀ Z_TR Z_IT Z_RT Z_RI +
      ((2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR)) *
        result1ARI Z₀ Z_TR Z_IT Z_RT Z_RI = 0 := by
    have hB_def : B = (2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR) +
        ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_RI * Z_IT * Z_TR) := rfl
    have hmid : (2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR) =
        B - ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_RI * Z_IT * Z_TR) := eq_sub_of_add_eq hB_def.symm
    have hc : (2 * (Z₀ : ℂ))⁻¹ * (4 * (Z₀ : ℂ) ^ 2)⁻¹ = (8 * (Z₀ : ℂ) ^ 3)⁻¹ := by
      field_simp [hZ₀]; ring
    rw [hmid, result1AII_def, result1ARI_def, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, neg_mul]
    rw [← Matrix.mul_assoc B B⁻¹ Z_RI, hBBinv, Matrix.one_mul, hc]
    simp only [Matrix.mul_assoc, neg_smul]
    abel
  have hA_R2 : Z_RI * result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI +
      ((2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR)) *
        result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI = 1 := by
    have hB_def : B = (2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR) +
        ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_RI * Z_IT * Z_TR) := rfl
    have hmid : (2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR) =
        B - ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_RI * Z_IT * Z_TR) := eq_sub_of_add_eq hB_def.symm
    rw [hmid, result1AIR_def, result1ARR_def, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
      hBBinv]
    simp only [Matrix.mul_assoc]
    abel
  have hZadd : simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + (Z₀ : ℂ) • 1 =
      blockMatrix3 ((2 * (Z₀ : ℂ)) • 1) 0 Z_TR Z_IT ((2 * (Z₀ : ℂ)) • 1) 0
        Z_RT Z_RI ((2 * (Z₀ : ℂ)) • 1) := by
    ext p q
    rcases p with t | (i | r) <;> rcases q with t' | (i' | r') <;>
      simp [simplifiedImpedance_def, Matrix.one_apply, two_mul, add_smul]
  have hZsub : simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI - (Z₀ : ℂ) • 1 =
      blockMatrix3 0 0 Z_TR Z_IT 0 0 Z_RT Z_RI 0 := by
    ext p q
    rcases p with t | (i | r) <;> rcases q with t' | (i' | r') <;>
      simp [simplifiedImpedance_def, Matrix.one_apply]
  have hcolT : ∀ u_T : T → ℂ,
      S *ᵥ Sum.elim u_T (Sum.elim 0 0) =
        Sum.elim (result1STT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T)
          (Sum.elim (result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T)
            (result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T)) := by
    intro u_T
    have hlin : (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + (Z₀ : ℂ) • 1) *ᵥ
        Sum.elim (result1STT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T)
          (Sum.elim (result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T)
            (result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T)) =
        (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI - (Z₀ : ℂ) • 1) *ᵥ
          Sum.elim u_T (Sum.elim 0 0) := by
      rw [hZadd, hZsub, blockMatrix3_mulVec, blockMatrix3_mulVec]
      have hrow1 : ((2 * (Z₀ : ℂ)) • (1 : Matrix T T ℂ)) *ᵥ
            (result1STT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T) +
          (0 : Matrix T I ℂ) *ᵥ (result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T) +
          Z_TR *ᵥ (result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T) = 0 := by
        rw [Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, result1STT_def,
          ← result1SRT_def, Matrix.smul_mulVec, neg_smul, smul_neg, smul_smul,
          mul_inv_cancel₀ h2Z₀, one_smul, ← Matrix.mulVec_mulVec, neg_add_cancel]
      have hrow2 : Z_IT *ᵥ (result1STT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T) +
          ((2 * (Z₀ : ℂ)) • (1 : Matrix I I ℂ)) *ᵥ
            (result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T) +
          (0 : Matrix I R ℂ) *ᵥ (result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T) = Z_IT *ᵥ u_T := by
        have hM : (Z_IT * result1STT Z₀ Z_TR Z_IT Z_RT Z_RI +
            (2 * (Z₀ : ℂ)) • result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI) = Z_IT := by
          calc Z_IT * result1STT Z₀ Z_TR Z_IT Z_RT Z_RI +
                (2 * (Z₀ : ℂ)) • result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI
              = (((2 * (Z₀ : ℂ)) • result1AII Z₀ Z_TR Z_IT Z_RT Z_RI -
                  ((2 * (Z₀ : ℂ))⁻¹) •
                    (Z_IT * Z_TR * result1ARI Z₀ Z_TR Z_IT Z_RT Z_RI)) * Z_IT +
                 ((2 * (Z₀ : ℂ)) • result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI -
                  ((2 * (Z₀ : ℂ))⁻¹) •
                    (Z_IT * Z_TR * result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI)) * Z_RT) := by
                simp only [result1STT_def, result1SIT_def, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_add, smul_add, neg_smul,
                  Matrix.mul_assoc]
                abel
            _ = Z_IT := by rw [hA_I1, hA_I2, Matrix.one_mul, Matrix.zero_mul, add_zero]
        rw [Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
          ← Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hM]
      have hrow3 : Z_RT *ᵥ (result1STT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T) +
          Z_RI *ᵥ (result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T) +
          ((2 * (Z₀ : ℂ)) • (1 : Matrix R R ℂ)) *ᵥ
            (result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_T) = Z_RT *ᵥ u_T := by
        have hM : Z_RT * result1STT Z₀ Z_TR Z_IT Z_RT Z_RI +
            Z_RI * result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI +
            (2 * (Z₀ : ℂ)) • result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI = Z_RT := by
          calc Z_RT * result1STT Z₀ Z_TR Z_IT Z_RT Z_RI +
                Z_RI * result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI +
                (2 * (Z₀ : ℂ)) • result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI
              = (Z_RI * result1AII Z₀ Z_TR Z_IT Z_RT Z_RI +
                  ((2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR)) *
                    result1ARI Z₀ Z_TR Z_IT Z_RT Z_RI) * Z_IT +
                (Z_RI * result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI +
                  ((2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR)) *
                    result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI) * Z_RT := by
                simp only [result1STT_def, result1SIT_def, result1SRT_def, Matrix.mul_smul,
                  Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, smul_add,
                  Matrix.one_mul, Matrix.mul_assoc, neg_smul, Matrix.mul_neg]
                abel
            _ = Z_RT := by rw [hA_R1, hA_R2, Matrix.zero_mul, zero_add, Matrix.one_mul]
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.smul_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec, hM]
      rw [hrow1, hrow2, hrow3]
      simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]
    have hmul := congrArg ((simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + (Z₀ : ℂ) • 1)⁻¹ *ᵥ ·) hlin
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, ← scatteringOfImpedance_def] at hmul
    exact hmul.symm
  have hcolI : ∀ u_I : I → ℂ,
      S *ᵥ Sum.elim 0 (Sum.elim u_I 0) =
        Sum.elim (result1STI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I)
          (Sum.elim (result1SII Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I)
            (result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I)) := by
    intro u_I
    have hlin : (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + (Z₀ : ℂ) • 1) *ᵥ
        Sum.elim (result1STI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I)
          (Sum.elim (result1SII Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I)
            (result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I)) =
        (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI - (Z₀ : ℂ) • 1) *ᵥ
          Sum.elim 0 (Sum.elim u_I 0) := by
      rw [hZadd, hZsub, blockMatrix3_mulVec, blockMatrix3_mulVec]
      have hrow1 : ((2 * (Z₀ : ℂ)) • (1 : Matrix T T ℂ)) *ᵥ
            (result1STI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I) +
          (0 : Matrix T I ℂ) *ᵥ (result1SII Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I) +
          Z_TR *ᵥ (result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I) = 0 := by
        rw [Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, result1STI_def,
          Matrix.mul_assoc Z_TR _ Z_RI, ← result1SRI_def, Matrix.smul_mulVec, neg_smul, smul_neg,
          smul_smul, mul_inv_cancel₀ h2Z₀, one_smul, ← Matrix.mulVec_mulVec, neg_add_cancel]
      have hrow2 : Z_IT *ᵥ (result1STI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I) +
          ((2 * (Z₀ : ℂ)) • (1 : Matrix I I ℂ)) *ᵥ
            (result1SII Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I) +
          (0 : Matrix I R ℂ) *ᵥ (result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I) = 0 := by
        have hM : Z_IT * result1STI Z₀ Z_TR Z_IT Z_RT Z_RI +
            (2 * (Z₀ : ℂ)) • result1SII Z₀ Z_TR Z_IT Z_RT Z_RI = 0 := by
          calc Z_IT * result1STI Z₀ Z_TR Z_IT Z_RT Z_RI +
                (2 * (Z₀ : ℂ)) • result1SII Z₀ Z_TR Z_IT Z_RT Z_RI
              = ((2 * (Z₀ : ℂ)) • result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI -
                  ((2 * (Z₀ : ℂ))⁻¹) • (Z_IT * Z_TR * result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI)) *
                  Z_RI := by
                simp only [result1STI_def, result1SII_def, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.sub_mul, Matrix.mul_assoc, neg_smul, Matrix.mul_neg]
                abel
            _ = 0 := by rw [hA_I2, Matrix.zero_mul]
        rw [Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
          ← Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hM, Matrix.zero_mulVec]
      have hrow3 : Z_RT *ᵥ (result1STI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I) +
          Z_RI *ᵥ (result1SII Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I) +
          ((2 * (Z₀ : ℂ)) • (1 : Matrix R R ℂ)) *ᵥ
            (result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI *ᵥ u_I) = Z_RI *ᵥ u_I := by
        have hM : Z_RT * result1STI Z₀ Z_TR Z_IT Z_RT Z_RI +
            Z_RI * result1SII Z₀ Z_TR Z_IT Z_RT Z_RI +
            (2 * (Z₀ : ℂ)) • result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI = Z_RI := by
          calc Z_RT * result1STI Z₀ Z_TR Z_IT Z_RT Z_RI +
                Z_RI * result1SII Z₀ Z_TR Z_IT Z_RT Z_RI +
                (2 * (Z₀ : ℂ)) • result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI
              = (Z_RI * result1AIR Z₀ Z_TR Z_IT Z_RT Z_RI +
                  ((2 * (Z₀ : ℂ)) • 1 - ((2 * (Z₀ : ℂ))⁻¹) • (Z_RT * Z_TR)) *
                    result1ARR Z₀ Z_TR Z_IT Z_RT Z_RI) * Z_RI := by
                simp only [result1STI_def, result1SII_def, result1SRI_def, Matrix.mul_smul,
                  Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
                  neg_smul, Matrix.mul_neg]
                abel
            _ = Z_RI := by rw [hA_R2, Matrix.one_mul]
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.smul_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec, hM]
      rw [hrow1, hrow2, hrow3]
      simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, zero_add]
    have hmul := congrArg ((simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + (Z₀ : ℂ) • 1)⁻¹ *ᵥ ·) hlin
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, ← scatteringOfImpedance_def] at hmul
    exact hmul.symm
  have evalT : ∀ t' : T, S *ᵥ Sum.elim (Pi.single t' 1) (Sum.elim 0 0) =
      fun p ↦ S p (Sum.inl t') := by
    intro t'
    have he : Sum.elim (Pi.single t' (1 : ℂ)) (Sum.elim (0 : I → ℂ) (0 : R → ℂ)) =
        Pi.single (Sum.inl t') 1 := by
      ext p; rcases p with t | (i | r) <;> simp [Pi.single_apply]
    rw [he]
    ext p
    simp [Matrix.mulVec_single]
  have evalI : ∀ i' : I, S *ᵥ Sum.elim 0 (Sum.elim (Pi.single i' 1) 0) =
      fun p ↦ S p (Sum.inr (Sum.inl i')) := by
    intro i'
    have he : Sum.elim (0 : T → ℂ) (Sum.elim (Pi.single i' (1 : ℂ)) (0 : R → ℂ)) =
        Pi.single (Sum.inr (Sum.inl i')) 1 := by
      ext p; rcases p with t | (i | r) <;> simp [Pi.single_apply]
    rw [he]
    ext p
    simp [Matrix.mulVec_single]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t t'
    have h := congrFun (hcolT (Pi.single t' 1)) (Sum.inl t)
    rw [evalT t'] at h
    simpa [Matrix.mulVec_single] using h
  · intro t i
    have h := congrFun (hcolI (Pi.single i 1)) (Sum.inl t)
    rw [evalI i] at h
    simpa [Matrix.mulVec_single] using h
  · intro i t
    have h := congrFun (hcolT (Pi.single t 1)) (Sum.inr (Sum.inl i))
    rw [evalT t] at h
    simpa [Matrix.mulVec_single] using h
  · intro i i'
    have h := congrFun (hcolI (Pi.single i' 1)) (Sum.inr (Sum.inl i))
    rw [evalI i'] at h
    simpa [Matrix.mulVec_single] using h
  · intro r t
    have h := congrFun (hcolT (Pi.single t 1)) (Sum.inr (Sum.inr r))
    rw [evalT t] at h
    simpa [Matrix.mulVec_single] using h
  · intro r i
    have h := congrFun (hcolI (Pi.single i 1)) (Sum.inr (Sum.inr r))
    rw [evalI i] at h
    simpa [Matrix.mulVec_single] using h

/-- Result 1, Eq. (12): simplified channel formula for `generalChannel 0 Θ 0 S` applied to
`S = scatteringOfImpedance Z₀ (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI)`. -/
theorem result1_generalChannel {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (Θ : Matrix I I ℂ)
    (Z_TR : Matrix T R ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ)
    (hB : IsUnit (result1B Z₀ Z_TR Z_IT Z_RT Z_RI).det)
    (hLoop : IsUnit (1 - Θ * result1SII Z₀ Z_TR Z_IT Z_RT Z_RI).det) :
    let S := scatteringOfImpedance Z₀ (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI)
    let S_TT := result1STT Z₀ Z_TR Z_IT Z_RT Z_RI
    let S_TI := result1STI Z₀ Z_TR Z_IT Z_RT Z_RI
    let S_IT := result1SIT Z₀ Z_TR Z_IT Z_RT Z_RI
    let S_II := result1SII Z₀ Z_TR Z_IT Z_RT Z_RI
    let S_RT := result1SRT Z₀ Z_TR Z_IT Z_RT Z_RI
    let S_RI := result1SRI Z₀ Z_TR Z_IT Z_RT Z_RI
    generalChannel 0 Θ 0 S =
      (S_RT + S_RI * (1 - Θ * S_II)⁻¹ * Θ * S_IT) *
        (1 + S_TT + S_TI * (1 - Θ * S_II)⁻¹ * Θ * S_IT)⁻¹ := by
  intro S S_TT S_TI S_IT S_II S_RT S_RI
  obtain ⟨hTT, hTI, hIT, hII, hRT, hRI⟩ :=
    scatteringOfImpedance_simplifiedImpedance_blocks hZ₀ Z_TR Z_IT Z_RT Z_RI hB
  let S_TR : Matrix T R ℂ := fun t r ↦ S (Sum.inl t) (Sum.inr (Sum.inr r))
  let S_IR : Matrix I R ℂ := fun i r ↦ S (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr r))
  let S_RR : Matrix R R ℂ := fun r r' ↦ S (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inr r'))
  have hS : S = blockMatrix3 S_TT S_TI S_TR S_IT S_II S_IR S_RT S_RI S_RR := by
    ext p q
    rcases p with t | (i | r) <;> rcases q with t' | (i' | r')
    · rw [blockMatrix3_apply_inl_inl]; exact hTT t t'
    · rw [blockMatrix3_apply_inl_inr_inl]; exact hTI t i'
    · rw [blockMatrix3_apply_inl_inr_inr]
    · rw [blockMatrix3_apply_inr_inl_inl]; exact hIT i t'
    · rw [blockMatrix3_apply_inr_inl_inr_inl]; exact hII i i'
    · rw [blockMatrix3_apply_inr_inl_inr_inr]
    · rw [blockMatrix3_apply_inr_inr_inl]; exact hRT r t'
    · rw [blockMatrix3_apply_inr_inr_inr_inl]; exact hRI r i'
    · rw [blockMatrix3_apply_inr_inr_inr_inr]
  rw [hS]
  exact (generalChannel_zero_gamma Θ S_TT S_TI S_TR S_IT S_II S_IR S_RT S_RI S_RR hLoop).2.2

end Result1

/-! ### 2. Assumption 4, Result 2, and Remark 2 (Section III.B) -/

section Result2

/-- Structural-scattering-aware RIS channel $\mathbf{H} = \mathbf{H}_{RT} +
\mathbf{H}_{RI}(\mathbf{\Theta} - \mathbf{I}_{N_I})\mathbf{H}_{IT}$ from Eq. (18). -/
noncomputable def ssChannel {T I R : Type*} [Fintype I] [DecidableEq I]
    (H_RT : Matrix R T ℂ) (H_RI : Matrix R I ℂ) (Θ : Matrix I I ℂ)
    (H_IT : Matrix I T ℂ) : Matrix R T ℂ :=
  H_RT + H_RI * (Θ - 1) * H_IT

/-- Conventional RIS channel model ignoring structural scattering,
$\tilde{\mathbf{H}} = \mathbf{H}_{RT} + \mathbf{H}_{RI}\mathbf{\Theta}\mathbf{H}_{IT}$,
from Eq. (22). -/
noncomputable def noSSChannel {T I R : Type*} [Fintype I]
    (H_RT : Matrix R T ℂ) (H_RI : Matrix R I ℂ) (Θ : Matrix I I ℂ)
    (H_IT : Matrix I T ℂ) : Matrix R T ℂ :=
  H_RT + H_RI * Θ * H_IT

/-- Definitional unfolding of `ssChannel`. -/
theorem ssChannel_def {T I R : Type*} [Fintype I] [DecidableEq I]
    (H_RT : Matrix R T ℂ) (H_RI : Matrix R I ℂ) (Θ : Matrix I I ℂ)
    (H_IT : Matrix I T ℂ) :
    ssChannel H_RT H_RI Θ H_IT = H_RT + H_RI * (Θ - 1) * H_IT := by
  rfl

/-- Definitional unfolding of `noSSChannel`. -/
theorem noSSChannel_def {T I R : Type*} [Fintype I]
    (H_RT : Matrix R T ℂ) (H_RI : Matrix R I ℂ) (Θ : Matrix I I ℂ)
    (H_IT : Matrix I T ℂ) :
    noSSChannel H_RT H_RI Θ H_IT = H_RT + H_RI * Θ * H_IT := by
  rfl

/-- Remark 2: `ssChannel` equals `noSSChannel` shifted by the structural scattering term
`-H_RI * H_IT`. -/
theorem ssChannel_eq_noSSChannel_sub {T I R : Type*} [Fintype I] [DecidableEq I]
    (H_RT : Matrix R T ℂ) (H_RI : Matrix R I ℂ) (Θ : Matrix I I ℂ)
    (H_IT : Matrix I T ℂ) :
    ssChannel H_RT H_RI Θ H_IT = noSSChannel H_RT H_RI Θ H_IT - H_RI * H_IT := by
  rw [ssChannel_def, noSSChannel_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    add_sub_assoc]

/-- Remark 2: when all RIS ports are matched (`Θ = 0`), `ssChannel` retains the virtual direct
link `-H_RI * H_IT`. -/
@[simp]
theorem ssChannel_zero {T I R : Type*} [Fintype I] [DecidableEq I]
    (H_RT : Matrix R T ℂ) (H_RI : Matrix R I ℂ) (H_IT : Matrix I T ℂ) :
    ssChannel H_RT H_RI 0 H_IT = H_RT - H_RI * H_IT := by
  simp [ssChannel_def, sub_eq_add_neg]

/-- Under Assumption 4 (`Z_TR = 0`), `result1B` simplifies to `(2 * Z₀) • 1`. -/
theorem result1B_zero_ZTR {T I R : Type*} [Fintype T] [Fintype I]
    [DecidableEq R] (Z₀ : ℝ) (Z_IT : Matrix I T ℂ) (Z_RT : Matrix R T ℂ)
    (Z_RI : Matrix R I ℂ) :
    result1B Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI = (2 * (Z₀ : ℂ)) • 1 := by
  simp [result1B_def]

/-- Result 2, Eqs. (15)–(18): under Assumption 4 (`Z_TR = 0`) and `Z₀ ≠ 0`, `generalChannel`
reduces to `ssChannel ((2*Z₀)⁻¹ • Z_RT) ((2*Z₀)⁻¹ • Z_RI) Θ ((2*Z₀)⁻¹ • Z_IT)`. -/
theorem result2_generalChannel_zero_ZTR {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (Θ : Matrix I I ℂ) (Z_IT : Matrix I T ℂ)
    (Z_RT : Matrix R T ℂ) (Z_RI : Matrix R I ℂ) :
    let S := scatteringOfImpedance Z₀ (simplifiedImpedance Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI)
    generalChannel 0 Θ 0 S =
      ssChannel (((2 * (Z₀ : ℂ))⁻¹) • Z_RT) (((2 * (Z₀ : ℂ))⁻¹) • Z_RI) Θ
        (((2 * (Z₀ : ℂ))⁻¹) • Z_IT) := by
  have h2Z₀ : (2 * (Z₀ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hZ₀)
  have hB_eq : result1B Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI = (2 * (Z₀ : ℂ)) • 1 :=
    result1B_zero_ZTR Z₀ Z_IT Z_RT Z_RI
  have hB : IsUnit (result1B Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI).det := by
    rw [hB_eq, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ h2Z₀).isUnit
  have hBinv : (result1B Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI)⁻¹ =
      ((2 * (Z₀ : ℂ))⁻¹) • (1 : Matrix R R ℂ) := by
    rw [hB_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ h2Z₀,
      one_smul]
  have hSII : result1SII Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI = 0 := by
    simp [result1SII_def, result1AIR_def]
  have hLoop : IsUnit (1 - Θ * result1SII Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI).det := by
    rw [hSII, Matrix.mul_zero, sub_zero, Matrix.det_one]
    exact isUnit_one
  have hgen := result1_generalChannel hZ₀ Θ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI hB hLoop
  have hSTT : result1STT Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI = 0 := by
    simp [result1STT_def]
  have hSTI : result1STI Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI = 0 := by
    simp [result1STI_def]
  have hSIT : result1SIT Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI = ((2 * (Z₀ : ℂ))⁻¹) • Z_IT := by
    simp [result1SIT_def, result1AII_def, result1AIR_def, Matrix.smul_mul, Matrix.one_mul]
  have hSRT : result1SRT Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI =
      ((2 * (Z₀ : ℂ))⁻¹) • Z_RT - ((4 * (Z₀ : ℂ) ^ 2)⁻¹) • (Z_RI * Z_IT) := by
    rw [result1SRT_def, result1ARI_def, result1ARR_def, hBinv]
    simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    have hc : (2 * (Z₀ : ℂ))⁻¹ * (2 * (Z₀ : ℂ))⁻¹ = (4 * (Z₀ : ℂ) ^ 2)⁻¹ := by
      field_simp [hZ₀]; ring
    rw [neg_mul, hc, neg_smul, add_comm, ← sub_eq_add_neg]
  have hSRI : result1SRI Z₀ (0 : Matrix T R ℂ) Z_IT Z_RT Z_RI = ((2 * (Z₀ : ℂ))⁻¹) • Z_RI := by
    rw [result1SRI_def, result1ARR_def, hBinv, Matrix.smul_mul, Matrix.one_mul]
  have h1inv : (1 : Matrix T T ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hI1inv : (1 : Matrix I I ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  dsimp only at hgen ⊢
  rw [hgen, hSTT, hSTI, hSIT, hSII, hSRT, hSRI]
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero, h1inv, hI1inv, Matrix.mul_one]
  rw [ssChannel_def]
  have hc : (2 * (Z₀ : ℂ))⁻¹ * (2 * (Z₀ : ℂ))⁻¹ = (4 * (Z₀ : ℂ) ^ 2)⁻¹ := by
    field_simp [hZ₀]; ring
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hc]
  abel

/-- Partitioned $2 \times 2$ form of `ssChannel` over `(R_B ⊕ R_D) × (T_B ⊕ T_U)`,
Eqs. (20)–(21d). -/
theorem ssChannel_fromBlocks {T_B T_U I R_B R_D : Type*} [Fintype I] [DecidableEq I]
    (H_RBTB : Matrix R_B T_B ℂ) (H_RBTU : Matrix R_B T_U ℂ)
    (H_RDTB : Matrix R_D T_B ℂ) (H_RDTU : Matrix R_D T_U ℂ)
    (H_RBI : Matrix R_B I ℂ) (H_RDI : Matrix R_D I ℂ)
    (Θ : Matrix I I ℂ) (H_ITB : Matrix I T_B ℂ) (H_ITU : Matrix I T_U ℂ) :
    ssChannel (Matrix.fromBlocks H_RBTB H_RBTU H_RDTB H_RDTU)
        (Matrix.fromRows H_RBI H_RDI) Θ (Matrix.fromCols H_ITB H_ITU) =
      Matrix.fromBlocks
        (H_RBTB + H_RBI * (Θ - 1) * H_ITB) (H_RBTU + H_RBI * (Θ - 1) * H_ITU)
        (H_RDTB + H_RDI * (Θ - 1) * H_ITB) (H_RDTU + H_RDI * (Θ - 1) * H_ITU) := by
  rw [ssChannel_def]
  ext p q
  rcases p with rB | rD <;> rcases q with tB | tU <;>
    simp [Matrix.mul_apply, Finset.sum_mul]

end Result2

/-! ### 3. Section IV.A Case Study, Channel Strengths, Rates, and Normalized Bounds -/

section CaseStudy

/-- Single-antenna full-duplex $2 \times 2$ channel matrix capturing structural scattering
from Result 3, Eq. (23). -/
noncomputable def caseChannelSS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦
    match i, j with
    | 0, 0 => h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_BI)
    | 0, 1 => h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU)
    | 1, 0 => h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_BI)
    | 1, 1 => h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU)

/-- Single-antenna full-duplex $2 \times 2$ channel matrix ignoring structural scattering
from Result 3, Eq. (24). -/
noncomputable def caseChannelNoSS {ι : Type*} [Fintype ι]
    (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦
    match i, j with
    | 0, 0 => h_BI ⬝ᵥ (Θ *ᵥ h_BI)
    | 0, 1 => h_BI ⬝ᵥ (Θ *ᵥ h_ITU)
    | 1, 0 => h_RDI ⬝ᵥ (Θ *ᵥ h_BI)
    | 1, 1 => h_RDI ⬝ᵥ (Θ *ᵥ h_ITU)

/-- Definitional unfolding of `caseChannelSS`. -/
theorem caseChannelSS_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    caseChannelSS h_RDI h_BI h_ITU Θ = fun i j ↦
      match i, j with
      | 0, 0 => h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_BI)
      | 0, 1 => h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU)
      | 1, 0 => h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_BI)
      | 1, 1 => h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU) := by
  rfl

/-- Definitional unfolding of `caseChannelNoSS`. -/
theorem caseChannelNoSS_def {ι : Type*} [Fintype ι]
    (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    caseChannelNoSS h_RDI h_BI h_ITU Θ = fun i j ↦
      match i, j with
      | 0, 0 => h_BI ⬝ᵥ (Θ *ᵥ h_BI)
      | 0, 1 => h_BI ⬝ᵥ (Θ *ᵥ h_ITU)
      | 1, 0 => h_RDI ⬝ᵥ (Θ *ᵥ h_BI)
      | 1, 1 => h_RDI ⬝ᵥ (Θ *ᵥ h_ITU) := by
  rfl

private lemma fromRows_replicateRow_mul_fromCols_replicateCol {ι : Type*} [Fintype ι]
    (r₀ r₁ c₀ c₁ : ι → ℂ) (M : Matrix ι ι ℂ) :
    let L := Matrix.fromRows (Matrix.replicateRow Unit r₀) (Matrix.replicateRow Unit r₁)
    let R := Matrix.fromCols (Matrix.replicateCol Unit c₀) (Matrix.replicateCol Unit c₁)
    (L * M * R) (Sum.inl ()) (Sum.inl ()) = r₀ ⬝ᵥ (M *ᵥ c₀) ∧
    (L * M * R) (Sum.inl ()) (Sum.inr ()) = r₀ ⬝ᵥ (M *ᵥ c₁) ∧
    (L * M * R) (Sum.inr ()) (Sum.inl ()) = r₁ ⬝ᵥ (M *ᵥ c₀) ∧
    (L * M * R) (Sum.inr ()) (Sum.inr ()) = r₁ ⬝ᵥ (M *ᵥ c₁) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.replicateRow_apply,
      Matrix.fromCols_apply_inl, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  · simp only [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.replicateRow_apply,
      Matrix.fromCols_apply_inr, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  · simp only [Matrix.mul_apply, Matrix.fromRows_apply_inr, Matrix.replicateRow_apply,
      Matrix.fromCols_apply_inl, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  · simp only [Matrix.mul_apply, Matrix.fromRows_apply_inr, Matrix.replicateRow_apply,
      Matrix.fromCols_apply_inr, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

/-- Result 3 (Eq. (23)): under Assumptions 5–6 (`H_RT = 0`) and BS antenna reciprocity
`h_ITB = h_RBI = h_BI`, `ssChannel` reduces entrywise to `caseChannelSS`. -/
theorem result3_ssChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    let H_RI : Matrix (Unit ⊕ Unit) ι ℂ :=
      Matrix.fromRows (Matrix.replicateRow Unit h_BI) (Matrix.replicateRow Unit h_RDI)
    let H_IT : Matrix ι (Unit ⊕ Unit) ℂ :=
      Matrix.fromCols (Matrix.replicateCol Unit h_BI) (Matrix.replicateCol Unit h_ITU)
    let H := ssChannel (0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) H_RI Θ H_IT
    H (Sum.inl ()) (Sum.inl ()) = caseChannelSS h_RDI h_BI h_ITU Θ 0 0 ∧
    H (Sum.inl ()) (Sum.inr ()) = caseChannelSS h_RDI h_BI h_ITU Θ 0 1 ∧
    H (Sum.inr ()) (Sum.inl ()) = caseChannelSS h_RDI h_BI h_ITU Θ 1 0 ∧
    H (Sum.inr ()) (Sum.inr ()) = caseChannelSS h_RDI h_BI h_ITU Θ 1 1 := by
  intro H_RI H_IT H
  have h := fromRows_replicateRow_mul_fromCols_replicateCol h_BI h_RDI h_BI h_ITU (Θ - 1)
  simpa only [H, H_RI, H_IT, ssChannel_def, zero_add, caseChannelSS_def] using h

/-- Result 3 (Eq. (24)): under Assumptions 5–6 (`H_RT = 0`) and BS antenna reciprocity
`h_ITB = h_RBI = h_BI`, `noSSChannel` reduces entrywise to `caseChannelNoSS`. -/
theorem result3_noSSChannel {ι : Type*} [Fintype ι]
    (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    let H_RI : Matrix (Unit ⊕ Unit) ι ℂ :=
      Matrix.fromRows (Matrix.replicateRow Unit h_BI) (Matrix.replicateRow Unit h_RDI)
    let H_IT : Matrix ι (Unit ⊕ Unit) ℂ :=
      Matrix.fromCols (Matrix.replicateCol Unit h_BI) (Matrix.replicateCol Unit h_ITU)
    let H := noSSChannel (0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) H_RI Θ H_IT
    H (Sum.inl ()) (Sum.inl ()) = caseChannelNoSS h_RDI h_BI h_ITU Θ 0 0 ∧
    H (Sum.inl ()) (Sum.inr ()) = caseChannelNoSS h_RDI h_BI h_ITU Θ 0 1 ∧
    H (Sum.inr ()) (Sum.inl ()) = caseChannelNoSS h_RDI h_BI h_ITU Θ 1 0 ∧
    H (Sum.inr ()) (Sum.inr ()) = caseChannelNoSS h_RDI h_BI h_ITU Θ 1 1 := by
  intro H_RI H_IT H
  have h := fromRows_replicateRow_mul_fromCols_replicateCol h_BI h_RDI h_BI h_ITU Θ
  simpa only [H, H_RI, H_IT, noSSChannel_def, zero_add, caseChannelNoSS_def] using h

/-- Downlink channel strength $\bar{P}_D = |\mathbf{h}_{R_DI}^\mathsf{T}
(\mathbf{\Theta} - \mathbf{I})\mathbf{h}_{BI}|^2$ with structural scattering. -/
noncomputable def strengthSS_D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_RDI h_BI : ι → ℂ) (Θ : Matrix ι ι ℂ) : ℝ :=
  Complex.normSq (h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_BI))

/-- Uplink channel strength $\bar{P}_U = |\mathbf{h}_{BI}^\mathsf{T}
(\mathbf{\Theta} - \mathbf{I})\mathbf{h}_{IT_U}|^2$ with structural scattering. -/
noncomputable def strengthSS_U {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) : ℝ :=
  Complex.normSq (h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU))

/-- Downlink channel strength $\tilde{P}_D = |\mathbf{h}_{R_DI}^\mathsf{T}
\mathbf{\Theta}\mathbf{h}_{BI}|^2$ without structural scattering. -/
noncomputable def strengthNoSS_D {ι : Type*} [Fintype ι]
    (h_RDI h_BI : ι → ℂ) (Θ : Matrix ι ι ℂ) : ℝ :=
  Complex.normSq (h_RDI ⬝ᵥ (Θ *ᵥ h_BI))

/-- Uplink channel strength $\tilde{P}_U = |\mathbf{h}_{BI}^\mathsf{T}
\mathbf{\Theta}\mathbf{h}_{IT_U}|^2$ without structural scattering. -/
noncomputable def strengthNoSS_U {ι : Type*} [Fintype ι]
    (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) : ℝ :=
  Complex.normSq (h_BI ⬝ᵥ (Θ *ᵥ h_ITU))

/-- Definitional unfolding of `strengthSS_D`. -/
theorem strengthSS_D_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_RDI h_BI : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    strengthSS_D h_RDI h_BI Θ = Complex.normSq (h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_BI)) := by
  rfl

/-- Definitional unfolding of `strengthSS_U`. -/
theorem strengthSS_U_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    strengthSS_U h_BI h_ITU Θ = Complex.normSq (h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU)) := by
  rfl

/-- Definitional unfolding of `strengthNoSS_D`. -/
theorem strengthNoSS_D_def {ι : Type*} [Fintype ι]
    (h_RDI h_BI : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    strengthNoSS_D h_RDI h_BI Θ = Complex.normSq (h_RDI ⬝ᵥ (Θ *ᵥ h_BI)) := by
  rfl

/-- Definitional unfolding of `strengthNoSS_U`. -/
theorem strengthNoSS_U_def {ι : Type*} [Fintype ι]
    (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    strengthNoSS_U h_BI h_ITU Θ = Complex.normSq (h_BI ⬝ᵥ (Θ *ᵥ h_ITU)) := by
  rfl

/-- `strengthSS_D` is nonnegative. -/
theorem strengthSS_D_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_RDI h_BI : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    0 ≤ strengthSS_D h_RDI h_BI Θ := by
  rw [strengthSS_D_def]
  exact Complex.normSq_nonneg _

/-- `strengthSS_U` is nonnegative. -/
theorem strengthSS_U_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    0 ≤ strengthSS_U h_BI h_ITU Θ := by
  rw [strengthSS_U_def]
  exact Complex.normSq_nonneg _

/-- `strengthNoSS_D` is nonnegative. -/
theorem strengthNoSS_D_nonneg {ι : Type*} [Fintype ι]
    (h_RDI h_BI : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    0 ≤ strengthNoSS_D h_RDI h_BI Θ := by
  rw [strengthNoSS_D_def]
  exact Complex.normSq_nonneg _

/-- `strengthNoSS_U` is nonnegative. -/
theorem strengthNoSS_U_nonneg {ι : Type*} [Fintype ι]
    (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    0 ≤ strengthNoSS_U h_BI h_ITU Θ := by
  rw [strengthNoSS_U_def]
  exact Complex.normSq_nonneg _

/-- Downlink achievable rate $R_D$ with structural scattering, Eq. (27a). -/
noncomputable def rateSS_D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P_D P_U σD_sq : ℝ) (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) : ℝ :=
  Real.logb 2 (1 + (P_D * strengthSS_D h_RDI h_BI Θ) /
    (P_U * Complex.normSq (h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU)) + σD_sq))

/-- Uplink achievable rate $R_U$ with structural scattering, Eq. (27b). -/
noncomputable def rateSS_U {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P_D P_U σU_sq : ℝ) (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) : ℝ :=
  Real.logb 2 (1 + (P_U * strengthSS_U h_BI h_ITU Θ) /
    (P_D * Complex.normSq (h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_BI)) + σU_sq))

/-- Downlink achievable rate $\tilde{R}_D$ without structural scattering, Eq. (29a). -/
noncomputable def rateNoSS_D {ι : Type*} [Fintype ι]
    (P_D P_U σD_sq : ℝ) (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) : ℝ :=
  Real.logb 2 (1 + (P_D * strengthNoSS_D h_RDI h_BI Θ) /
    (P_U * Complex.normSq (h_RDI ⬝ᵥ (Θ *ᵥ h_ITU)) + σD_sq))

/-- Uplink achievable rate $\tilde{R}_U$ without structural scattering, Eq. (29b). -/
noncomputable def rateNoSS_U {ι : Type*} [Fintype ι]
    (P_D P_U σU_sq : ℝ) (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) : ℝ :=
  Real.logb 2 (1 + (P_U * strengthNoSS_U h_BI h_ITU Θ) /
    (P_D * Complex.normSq (h_BI ⬝ᵥ (Θ *ᵥ h_BI)) + σU_sq))

/-- Definitional unfolding of `rateSS_D`. -/
theorem rateSS_D_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P_D P_U σD_sq : ℝ) (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    rateSS_D P_D P_U σD_sq h_RDI h_BI h_ITU Θ =
      Real.logb 2 (1 + (P_D * strengthSS_D h_RDI h_BI Θ) /
        (P_U * Complex.normSq (h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU)) + σD_sq)) := by
  rfl

/-- Definitional unfolding of `rateSS_U`. -/
theorem rateSS_U_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P_D P_U σU_sq : ℝ) (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    rateSS_U P_D P_U σU_sq h_BI h_ITU Θ =
      Real.logb 2 (1 + (P_U * strengthSS_U h_BI h_ITU Θ) /
        (P_D * Complex.normSq (h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_BI)) + σU_sq)) := by
  rfl

/-- Definitional unfolding of `rateNoSS_D`. -/
theorem rateNoSS_D_def {ι : Type*} [Fintype ι]
    (P_D P_U σD_sq : ℝ) (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    rateNoSS_D P_D P_U σD_sq h_RDI h_BI h_ITU Θ =
      Real.logb 2 (1 + (P_D * strengthNoSS_D h_RDI h_BI Θ) /
        (P_U * Complex.normSq (h_RDI ⬝ᵥ (Θ *ᵥ h_ITU)) + σD_sq)) := by
  rfl

/-- Definitional unfolding of `rateNoSS_U`. -/
theorem rateNoSS_U_def {ι : Type*} [Fintype ι]
    (P_D P_U σU_sq : ℝ) (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    rateNoSS_U P_D P_U σU_sq h_BI h_ITU Θ =
      Real.logb 2 (1 + (P_U * strengthNoSS_U h_BI h_ITU Θ) /
        (P_D * Complex.normSq (h_BI ⬝ᵥ (Θ *ᵥ h_BI)) + σU_sq)) := by
  rfl

/-- Nonnegativity of `rateSS_D` for valid nonnegative transmit powers and noise variance. -/
theorem rateSS_D_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P_D P_U σD_sq : ℝ} (hPD : 0 ≤ P_D) (hPU : 0 ≤ P_U) (hσ : 0 < σD_sq)
    (h_RDI h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    0 ≤ rateSS_D P_D P_U σD_sq h_RDI h_BI h_ITU Θ := by
  rw [rateSS_D_def]
  refine Real.logb_nonneg one_lt_two ?_
  have hden : 0 < P_U * Complex.normSq (h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU)) + σD_sq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hPU (Complex.normSq_nonneg _)) hσ
  have hnum : 0 ≤ P_D * strengthSS_D h_RDI h_BI Θ :=
    mul_nonneg hPD (strengthSS_D_nonneg h_RDI h_BI Θ)
  linarith [div_nonneg hnum hden.le]

/-- Euclidean $\ell_2$-normalized vector $\bar{\mathbf{h}} = \mathbf{h} / \|\mathbf{h}\|_2$. -/
noncomputable def normalizeVec {ι : Type*} [Fintype ι] (v : ι → ℂ) : ι → ℂ :=
  ((‖WithLp.toLp 2 v‖ : ℂ)⁻¹) • v

/-- Definitional unfolding of `normalizeVec`. -/
theorem normalizeVec_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    normalizeVec v = ((‖WithLp.toLp 2 v‖ : ℂ)⁻¹) • v := by
  rfl

/-- A nonzero vector normalized by `normalizeVec` has unit Euclidean norm. -/
theorem norm_normalizeVec {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    ‖WithLp.toLp 2 (normalizeVec v)‖ = 1 := by
  have hvp : WithLp.toLp 2 v ≠ 0 := by
    intro h
    apply hv
    ext i
    exact congrFun (congrArg WithLp.ofLp h) i
  have hnorm_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr hvp
  have hsmul : WithLp.toLp 2 (normalizeVec v) =
      ((‖WithLp.toLp 2 v‖ : ℂ)⁻¹) • WithLp.toLp 2 v := rfl
  rw [hsmul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
  exact inv_mul_cancel₀ hnorm_pos.ne'

/-- Unit-modulus phase factor $e^{\jmath \angle z}$ extracted from `Complex.arg z`. -/
noncomputable def phaseFactor (z : ℂ) : ℂ :=
  Complex.exp ((Complex.arg z : ℂ) * Complex.I)

/-- Definitional unfolding of `phaseFactor`. -/
theorem phaseFactor_def (z : ℂ) :
    phaseFactor z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
  rfl

/-- `phaseFactor z` always lies on the unit circle. -/
@[simp]
theorem norm_phaseFactor (z : ℂ) : ‖phaseFactor z‖ = 1 := by
  rw [phaseFactor_def, Complex.norm_exp_ofReal_mul_I]

/-- Polar decomposition identity `‖z‖ * phaseFactor z = z` for all `z : ℂ`. -/
theorem norm_mul_phaseFactor (z : ℂ) : (‖z‖ : ℂ) * phaseFactor z = z := by
  rw [phaseFactor_def]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Optimal downlink target phase $\alpha_D = e^{\jmath \angle(-\mathbf{h}_{R_DI}^\mathsf{T}
\mathbf{h}_{BI})}$ from Eq. (31). -/
noncomputable def alphaD {ι : Type*} [Fintype ι] (h_RDI h_BI : ι → ℂ) : ℂ :=
  phaseFactor (-(h_RDI ⬝ᵥ h_BI))

/-- Optimal uplink target phase $\alpha_U = e^{\jmath \angle(-\mathbf{h}_{BI}^\mathsf{T}
\mathbf{h}_{IT_U})}$ from Eq. (33). -/
noncomputable def alphaU {ι : Type*} [Fintype ι] (h_BI h_ITU : ι → ℂ) : ℂ :=
  phaseFactor (-(h_BI ⬝ᵥ h_ITU))

/-- Definitional unfolding of `alphaD`. -/
theorem alphaD_def {ι : Type*} [Fintype ι] (h_RDI h_BI : ι → ℂ) :
    alphaD h_RDI h_BI = phaseFactor (-(h_RDI ⬝ᵥ h_BI)) := by
  rfl

/-- Definitional unfolding of `alphaU`. -/
theorem alphaU_def {ι : Type*} [Fintype ι] (h_BI h_ITU : ι → ℂ) :
    alphaU h_BI h_ITU = phaseFactor (-(h_BI ⬝ᵥ h_ITU)) := by
  rfl

/-- Downlink channel-strength upper bound $\bar{P}_D^{\max} = (|\mathbf{h}_{R_DI}^\mathsf{T}
\mathbf{h}_{BI}| + \|\mathbf{h}_{R_DI}\|_2 \|\mathbf{h}_{BI}\|_2)^2$ from Eq. (30). -/
noncomputable def maxStrengthSS_D {ι : Type*} [Fintype ι] (h_RDI h_BI : ι → ℂ) : ℝ :=
  (‖h_RDI ⬝ᵥ h_BI‖ + ‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖) ^ 2

/-- Uplink channel-strength upper bound $\bar{P}_U^{\max} = (|\mathbf{h}_{IT_U}^\mathsf{T}
\mathbf{h}_{BI}| + \|\mathbf{h}_{IT_U}\|_2 \|\mathbf{h}_{BI}\|_2)^2$ from Eq. (32). -/
noncomputable def maxStrengthSS_U {ι : Type*} [Fintype ι] (h_BI h_ITU : ι → ℂ) : ℝ :=
  (‖h_ITU ⬝ᵥ h_BI‖ + ‖WithLp.toLp 2 h_ITU‖ * ‖WithLp.toLp 2 h_BI‖) ^ 2

/-- Downlink channel-strength upper bound $\tilde{P}_D^{\max} = \|\mathbf{h}_{R_DI}\|_2^2
\|\mathbf{h}_{BI}\|_2^2$ without structural scattering, Eq. (34). -/
noncomputable def maxStrengthNoSS_D {ι : Type*} [Fintype ι] (h_RDI h_BI : ι → ℂ) : ℝ :=
  ‖WithLp.toLp 2 h_RDI‖ ^ 2 * ‖WithLp.toLp 2 h_BI‖ ^ 2

/-- Uplink channel-strength upper bound $\tilde{P}_U^{\max} = \|\mathbf{h}_{IT_U}\|_2^2
\|\mathbf{h}_{BI}\|_2^2$ without structural scattering, Eq. (36). -/
noncomputable def maxStrengthNoSS_U {ι : Type*} [Fintype ι] (h_BI h_ITU : ι → ℂ) : ℝ :=
  ‖WithLp.toLp 2 h_ITU‖ ^ 2 * ‖WithLp.toLp 2 h_BI‖ ^ 2

/-- Definitional unfolding of `maxStrengthSS_D`. -/
theorem maxStrengthSS_D_def {ι : Type*} [Fintype ι] (h_RDI h_BI : ι → ℂ) :
    maxStrengthSS_D h_RDI h_BI =
      (‖h_RDI ⬝ᵥ h_BI‖ + ‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖) ^ 2 := by
  rfl

/-- Definitional unfolding of `maxStrengthSS_U`. -/
theorem maxStrengthSS_U_def {ι : Type*} [Fintype ι] (h_BI h_ITU : ι → ℂ) :
    maxStrengthSS_U h_BI h_ITU =
      (‖h_ITU ⬝ᵥ h_BI‖ + ‖WithLp.toLp 2 h_ITU‖ * ‖WithLp.toLp 2 h_BI‖) ^ 2 := by
  rfl

/-- Definitional unfolding of `maxStrengthNoSS_D`. -/
theorem maxStrengthNoSS_D_def {ι : Type*} [Fintype ι] (h_RDI h_BI : ι → ℂ) :
    maxStrengthNoSS_D h_RDI h_BI =
      ‖WithLp.toLp 2 h_RDI‖ ^ 2 * ‖WithLp.toLp 2 h_BI‖ ^ 2 := by
  rfl

/-- Definitional unfolding of `maxStrengthNoSS_U`. -/
theorem maxStrengthNoSS_U_def {ι : Type*} [Fintype ι] (h_BI h_ITU : ι → ℂ) :
    maxStrengthNoSS_U h_BI h_ITU =
      ‖WithLp.toLp 2 h_ITU‖ ^ 2 * ‖WithLp.toLp 2 h_BI‖ ^ 2 := by
  rfl

end CaseStudy

end Papers.arxiv_2411_04370
