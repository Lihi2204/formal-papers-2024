module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Michael Herty, Alexander
   Kurganov, "Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind
   Schemes", arXiv:2405.01929, https://arxiv.org/abs/2405.01929. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01929.CharacteristicDecomposition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Thermal Rotating Shallow Water and Ripa Equations: Steady States and LCD Eigensystems

Under standard Lean axioms, this module formalizes the one- and two-dimensional thermal rotating
shallow water (TRSW) equations and one-dimensional Ripa system (Section 5.2), continuous
thermo-hydrostatic steady-state characterizations (Examples 6 and 8), and the local characteristic
decomposition (LCD) Fréchet Jacobians, interface averages, eigenvector matrices, and spectral
diagonalizations in both coordinate directions (Appendices B.1 and B.2), together with the
verified counterexample and sharp repair for the printed two-dimensional inverse eigenvector matrix
in Appendix B.2, from Chu, Herty, and Kurganov, *Novel Local Characteristic Decomposition Based
Path-Conservative Central-Upwind Schemes* (`arXiv:2405.01929v1`).

## Main declarations

- **Section 5.2 — 2-D TRSW and 1-D Ripa variables, admissibility, fluxes, and sources**:
  `trswDepth`, `trswVelX`, `trswVelY`, `trswBuoyancy`, `trswHydroPressure`, `trswWaveSpeed`,
  `trswState`, `IsAdmissibleTRSW`, `IsAdmissibleTRSW.waveSpeed_pos`, `trswFluxX`, `trswFluxY`,
  `trswFluxX_eq_primitives`, `trswFluxY_eq_primitives`, `trswCoriolis`, `trswSourceX`,
  `trswSourceY`, `ripaDepth`, `ripaVel`, `ripaBuoyancy`, `ripaHydroPressure`, `ripaState`,
  `IsAdmissibleRipa`, `ripaFlux`, `ripaSource`, `ripaToTRSW`, `trswToRipa`,
  `trswFluxY_ripaToTRSW`, `trswSourceY_zero_ripaToTRSW`.
- **Section 5.2 — Classical PDE reduction and thermo-hydrostatic steady states**:
  `IsTRSWSolution2D`, `IsRipaSolution1D`, `isTRSWSolution2D_ripaToTRSW_iff`,
  `trsw_quiescent_steadyState_iff`, `trsw_quiescent_steadyState_of_locallyConst_buoyancy_surface`,
  `trsw_quiescent_steadyState_of_const_buoyancy_surface`,
  `trsw_quiescent_steadyState_of_flat_const_pressure`, `ripa_quiescent_steadyState_iff`,
  `trswExample6_pressure_eq`.
- **Appendix B.1 — 1-D ($y$-direction) TRSW Fréchet Jacobian and eigensystem**:
  `trswMatrixC1`, `hasFDerivAt_trswFluxY`, `jacobianMatrix_trswFluxY`, `nonconsMatrix_trswFluxY`,
  `trswAvgDepth`, `trswAvgVelX`, `trswAvgVelY`, `trswAvgBuoyancy`, `trswAvg1D`, `trswAvg2DY`,
  `IsAdmissibleTRSW.trswAvg1D`, `trswR1D`, `trswRInv1D`, `trswR1D_mul_trswRInv1D`,
  `trswRInv1D_mul_trswR1D`, `trswRInv1D_mul_trswMatrixC1_mul_trswR1D`, `trswEigenvaluesY`,
  `trsw_waveSpeed_lt_left_1D`, `trsw_waveSpeed_lt_right_1D`.
- **Appendix B.2 — 2-D ($x$-direction) TRSW Fréchet Jacobian, repaired inverse, and erratum**:
  `trswMatrixD2`, `hasFDerivAt_trswFluxX`, `jacobianMatrix_trswFluxX`, `nonconsMatrix_trswFluxX`,
  `trswAvg2DX`, `IsAdmissibleTRSW.trswAvg2DX`, `trswR2DX`, `trswRInv2DX`, `trswRInv2DXPrinted`,
  `trswR2DX_mul_trswRInv2DX`, `trswRInv2DX_mul_trswR2DX`,
  `trswRInv2DX_mul_trswMatrixD2_mul_trswR2DX`, `trswEigenvaluesX`,
  `trswR2DX_mul_trswRInv2DXPrinted_ne_one`, `trswRInv2DXPrinted_mul_trswR2DX_ne_one`,
  `trswRInv2DXPrinted_conj_trswMatrixD2_ne_diagonal`,
  `trswRInv2DXPrinted_conj_ne_diagonal_of_velX_ne_zero`,
  `trswRInv2DXPrinted_conj_example10_ne_diagonal`, `trsw_lcdCuFlux_1D_self`,
  `trsw_lcdCuFlux_2DX_self`, `trsw_lcdCuFlux_1D_pccuDiag_eq_pccuFlux`,
  `trsw_lcdCuFlux_2DX_pccuDiag_eq_pccuFlux`, `trsw_lcdCuFlux_printed_inconsistent_example10`.

## Source correspondence

- `CHK.tex`, Section 5.2 (lines 726–775, 835–852, 900–907):
  Eq. `\label{5.21}` (`trswState`, `trswFluxX`, `trswFluxY`, `trswCoriolis`, `trswSourceX`,
  `trswSourceY`), lines 757–765 (`ripaState`, `ripaFlux`, `ripaSource`,
  `isTRSWSolution2D_ripaToTRSW_iff`), Example 6 Eq. `\label{7.2}`
  (`trsw_quiescent_steadyState_of_flat_const_pressure`, `trswExample6_pressure_eq`), and Example 8
  (`trsw_quiescent_steadyState_of_locallyConst_buoyancy_surface`).
- `CHK.tex`, Appendix B.1 (`\label{appc}`, lines 1061–1089):
  Eq. `\label{C1}` (`trswMatrixC1`, `nonconsMatrix_trswFluxY`), lines 1072–1077 (`trswAvg1D`),
  and lines 1084–1088 (`trswR1D`, `trswRInv1D`, `trswRInv1D_mul_trswMatrixC1_mul_trswR1D`).
- `CHK.tex`, Appendix B.2 (lines 1091–1119):
  Eq. `\label{D2}` (`trswMatrixD2`, `nonconsMatrix_trswFluxX`), lines 1103–1108 (`trswAvg2DX`),
  and lines 1114–1118 (`trswR2DX`, `trswRInv2DX`, `trswRInv2DXPrinted`).

## Formalization Notes

- In `arXiv:2405.01929v1`, Appendix B.2, unnumbered display for $R^{-1}_{j+1/2,k}$ (lines
  1116–1118), the second and third entries of the first row are printed as $(0,\,-2\sqrt{\hat b /
  \hat h})$ instead of $(-2\sqrt{\hat b / \hat h},\,0)$ (whereas the fourth row correctly places
  $2\sqrt{\hat b / \hat h}$ in column 2 and $0$ in column 3). Consequently, for every physically
  admissible interface state with $\hat h > 0$ and $\hat b > 0$, the printed matrix
  `trswRInv2DXPrinted` satisfies $R_{j+1/2,k} R^{-1}_{j+1/2,k} \ne I_4$
  (`trswR2DX_mul_trswRInv2DXPrinted_ne_one`) and fails to diagonalize $\widehat{\mathcal{A}}^{\bm
  F}_{j+1/2,k}$ (`trswRInv2DXPrinted_conj_example10_ne_diagonal`). Swapping those two entries in
  `trswRInv2DX` restores $R_{j+1/2,k} R^{-1}_{j+1/2,k} = R^{-1}_{j+1/2,k} R_{j+1/2,k} = I_4$ and
  exact spectral diagonalization (`trswRInv2DX_mul_trswMatrixD2_mul_trswR2DX`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_01929

/-! ### 1. 2-D TRSW and 1-D Ripa Variables, Admissibility, Fluxes, and Source Terms -/

section TRSWAndRipaModel

/-- Fluid layer thickness $h = U_0$ of a 2-D TRSW conservative state $\bm{U} = (h, q, p, hb)^\top$.
-/
def trswDepth (U : Fin 4 → ℝ) : ℝ := U 0
/-- Zonal ($x$-direction) velocity $u = q / h = U_1 / U_0$ of a 2-D TRSW conservative state. -/
noncomputable def trswVelX (U : Fin 4 → ℝ) : ℝ := U 1 / U 0
/-- Meridional ($y$-direction) velocity $v = p / h = U_2 / U_0$ of a 2-D TRSW conservative state. -/
noncomputable def trswVelY (U : Fin 4 → ℝ) : ℝ := U 2 / U 0
/-- Layer-averaged buoyancy $b = (hb) / h = U_3 / U_0$ of a 2-D TRSW conservative state. -/
noncomputable def trswBuoyancy (U : Fin 4 → ℝ) : ℝ := U 3 / U 0
/-- Depth-integrated thermo-hydrostatic pressure $\frac{1}{2} U_0 U_3$, equal to $\frac{b}{2} h^2$
whenever $h \ne 0$. -/
noncomputable def trswHydroPressure (U : Fin 4 → ℝ) : ℝ := (1 / 2 : ℝ) * U 0 * U 3
/-- Gravity-buoyancy acoustic wave speed $c = \sqrt{b h}$ of the TRSW and Ripa equations. -/
noncomputable def trswWaveSpeed (h b : ℝ) : ℝ := Real.sqrt (b * h)
/-- Conservative state constructor $\bm{U}(h, u, v, b) = (h, hu, hv, hb)^\top$ for 2-D TRSW. -/
def trswState (h u v b : ℝ) : Fin 4 → ℝ := ![h, h * u, h * v, h * b]

theorem trswDepth_def (U : Fin 4 → ℝ) : trswDepth U = U 0 := rfl
theorem trswVelX_def (U : Fin 4 → ℝ) : trswVelX U = U 1 / U 0 := rfl
theorem trswVelY_def (U : Fin 4 → ℝ) : trswVelY U = U 2 / U 0 := rfl
theorem trswBuoyancy_def (U : Fin 4 → ℝ) : trswBuoyancy U = U 3 / U 0 := rfl
theorem trswHydroPressure_def (U : Fin 4 → ℝ) :
    trswHydroPressure U = (1 / 2 : ℝ) * U 0 * U 3 := rfl
theorem trswWaveSpeed_def (h b : ℝ) : trswWaveSpeed h b = Real.sqrt (b * h) := rfl
theorem trswState_def (h u v b : ℝ) : trswState h u v b = ![h, h * u, h * v, h * b] := rfl

@[simp, grind =] theorem trswState_zero (h u v b : ℝ) : trswState h u v b 0 = h := rfl
@[simp, grind =] theorem trswState_one (h u v b : ℝ) : trswState h u v b 1 = h * u := rfl
@[simp, grind =] theorem trswState_two (h u v b : ℝ) : trswState h u v b 2 = h * v := rfl
@[simp, grind =] theorem trswState_three (h u v b : ℝ) : trswState h u v b 3 = h * b := rfl
@[simp, grind =] theorem trswDepth_trswState (h u v b : ℝ) : trswDepth (trswState h u v b) = h :=
  rfl
@[simp, grind =] theorem trswVelX_trswState {h : ℝ} (hh : h ≠ 0) (u v b : ℝ) :
    trswVelX (trswState h u v b) = u := by simp [trswVelX_def, mul_div_cancel_left₀ u hh]
@[simp, grind =] theorem trswVelY_trswState {h : ℝ} (hh : h ≠ 0) (u v b : ℝ) :
    trswVelY (trswState h u v b) = v := by simp [trswVelY_def, mul_div_cancel_left₀ v hh]
@[simp, grind =] theorem trswBuoyancy_trswState {h : ℝ} (hh : h ≠ 0) (u v b : ℝ) :
    trswBuoyancy (trswState h u v b) = b := by simp [trswBuoyancy_def, mul_div_cancel_left₀ b hh]
@[simp, grind =] theorem trswHydroPressure_trswState (h u v b : ℝ) :
    trswHydroPressure (trswState h u v b) = (b / 2) * h ^ 2 := by
  rw [trswHydroPressure_def, trswState_zero, trswState_three]; ring

/-- Whenever $U_0 \ne 0$, `trswHydroPressure U` coincides with $\frac{b}{2} h^2$. -/
theorem trswHydroPressure_eq_primitives {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    trswHydroPressure U = (trswBuoyancy U / 2) * trswDepth U ^ 2 := by
  rw [trswHydroPressure_def, trswBuoyancy_def, trswDepth_def]; field_simp [hU]

/-- Round-trip conservative state reconstruction from primitive extractors when $U_0 \ne 0$. -/
@[simp] theorem trswState_primitives {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    trswState (trswDepth U) (trswVelX U) (trswVelY U) (trswBuoyancy U) = U := by
  ext i; fin_cases i <;>
    simp [trswDepth_def, trswVelX_def, trswVelY_def, trswBuoyancy_def, mul_div_cancel₀ _ hU]

/-- Physical admissibility of a 2-D TRSW state: $h > 0$ and $b > 0$. -/
def IsAdmissibleTRSW (U : Fin 4 → ℝ) : Prop := 0 < U 0 ∧ 0 < trswBuoyancy U

theorem isAdmissibleTRSW_def (U : Fin 4 → ℝ) :
    IsAdmissibleTRSW U = (0 < U 0 ∧ 0 < trswBuoyancy U) := rfl
@[simp, grind =] theorem isAdmissibleTRSW_iff {U : Fin 4 → ℝ} :
    IsAdmissibleTRSW U ↔ 0 < U 0 ∧ 0 < trswBuoyancy U := Iff.rfl

/-- Admissibility in conservative coordinates: $0 < U_0 \wedge 0 < b$ iff $0 < U_0 \wedge 0 < U_3$.
-/
theorem isAdmissibleTRSW_iff_pos {U : Fin 4 → ℝ} :
    IsAdmissibleTRSW U ↔ 0 < U 0 ∧ 0 < U 3 := by
  rw [isAdmissibleTRSW_iff, trswBuoyancy_def]
  exact and_congr_right fun h0 ↦ div_pos_iff_of_pos_right h0

theorem IsAdmissibleTRSW.depth_pos {U : Fin 4 → ℝ} (hU : IsAdmissibleTRSW U) : 0 < trswDepth U :=
  hU.1
theorem IsAdmissibleTRSW.depth_ne_zero {U : Fin 4 → ℝ} (hU : IsAdmissibleTRSW U) : U 0 ≠ 0 :=
  hU.1.ne'
theorem IsAdmissibleTRSW.buoyancy_pos {U : Fin 4 → ℝ} (hU : IsAdmissibleTRSW U) :
    0 < trswBuoyancy U := hU.2
theorem IsAdmissibleTRSW.buoyancy_ne_zero {U : Fin 4 → ℝ} (hU : IsAdmissibleTRSW U) :
    trswBuoyancy U ≠ 0 := hU.2.ne'
theorem IsAdmissibleTRSW.hb_pos {U : Fin 4 → ℝ} (hU : IsAdmissibleTRSW U) : 0 < U 3 :=
  (isAdmissibleTRSW_iff_pos.mp hU).2

/-- Every physically admissible TRSW state has strictly positive wave speed $\sqrt{b h} > 0$. -/
theorem IsAdmissibleTRSW.waveSpeed_pos {U : Fin 4 → ℝ} (hU : IsAdmissibleTRSW U) :
    0 < trswWaveSpeed (trswDepth U) (trswBuoyancy U) :=
  Real.sqrt_pos.mpr (mul_pos hU.buoyancy_pos hU.depth_pos)

theorem isAdmissibleTRSW_trswState_iff {h u v b : ℝ} :
    IsAdmissibleTRSW (trswState h u v b) ↔ 0 < h ∧ 0 < b := by
  rw [isAdmissibleTRSW_iff_pos, trswState_zero, trswState_three]
  exact and_congr_right fun hh ↦ mul_pos_iff_of_pos_left hh

theorem isAdmissibleTRSW_unit_and_not_dry :
    IsAdmissibleTRSW (trswState 1 0 0 1) ∧ ¬ IsAdmissibleTRSW (trswState 0 0 0 1) ∧
      ¬ IsAdmissibleTRSW (trswState 1 0 0 (-1)) := by simp

/-- Zonal ($x$-direction) conservative flux $\bm{F}(\bm{U}) = (q,\, q^2 / h + \frac{1}{2} h(hb),\,
qp / h,\, q(hb) / h)^\top$ of the 2-D TRSW equations. -/
noncomputable def trswFluxX (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0 + (1 / 2 : ℝ) * U 0 * U 3, U 1 * U 2 / U 0, U 1 * U 3 / U 0]

/-- Meridional ($y$-direction) conservative flux $\bm{G}(\bm{U}) = (p,\, qp / h,\,
p^2 / h + \frac{1}{2} h(hb),\, p(hb) / h)^\top$ of the 2-D TRSW equations. -/
noncomputable def trswFluxY (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 2, U 1 * U 2 / U 0, U 2 ^ 2 / U 0 + (1 / 2 : ℝ) * U 0 * U 3, U 2 * U 3 / U 0]

theorem trswFluxX_def (U : Fin 4 → ℝ) :
    trswFluxX U =
      ![U 1, U 1 ^ 2 / U 0 + (1 / 2 : ℝ) * U 0 * U 3, U 1 * U 2 / U 0, U 1 * U 3 / U 0] := rfl
theorem trswFluxY_def (U : Fin 4 → ℝ) :
    trswFluxY U =
      ![U 2, U 1 * U 2 / U 0, U 2 ^ 2 / U 0 + (1 / 2 : ℝ) * U 0 * U 3, U 2 * U 3 / U 0] := rfl

@[simp, grind =] theorem trswFluxX_zero (U : Fin 4 → ℝ) : trswFluxX U 0 = U 1 := rfl
@[simp, grind =] theorem trswFluxX_one (U : Fin 4 → ℝ) :
    trswFluxX U 1 = U 1 ^ 2 / U 0 + (1 / 2 : ℝ) * U 0 * U 3 := rfl
@[simp, grind =] theorem trswFluxX_two (U : Fin 4 → ℝ) : trswFluxX U 2 = U 1 * U 2 / U 0 := rfl
@[simp, grind =] theorem trswFluxX_three (U : Fin 4 → ℝ) : trswFluxX U 3 = U 1 * U 3 / U 0 := rfl
@[simp, grind =] theorem trswFluxY_zero (U : Fin 4 → ℝ) : trswFluxY U 0 = U 2 := rfl
@[simp, grind =] theorem trswFluxY_one (U : Fin 4 → ℝ) : trswFluxY U 1 = U 1 * U 2 / U 0 := rfl
@[simp, grind =] theorem trswFluxY_two (U : Fin 4 → ℝ) :
    trswFluxY U 2 = U 2 ^ 2 / U 0 + (1 / 2 : ℝ) * U 0 * U 3 := rfl
@[simp, grind =] theorem trswFluxY_three (U : Fin 4 → ℝ) : trswFluxY U 3 = U 2 * U 3 / U 0 := rfl

/-- Agreement of `trswFluxX` with $(hu,\, hu^2 + \frac{b}{2} h^2,\, huv,\, hub)^\top$ whenever
$U_0 \ne 0$. -/
theorem trswFluxX_eq_primitives {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    trswFluxX U = ![trswDepth U * trswVelX U,
      trswDepth U * trswVelX U ^ 2 + (trswBuoyancy U / 2) * trswDepth U ^ 2,
      trswDepth U * trswVelX U * trswVelY U,
      trswDepth U * trswVelX U * trswBuoyancy U] := by
  ext i; fin_cases i <;>
    simp [trswDepth_def, trswVelX_def, trswVelY_def, trswBuoyancy_def] <;> field_simp [hU]

/-- Agreement of `trswFluxY` with $(hv,\, huv,\, hv^2 + \frac{b}{2} h^2,\, hvb)^\top$ whenever
$U_0 \ne 0$. -/
theorem trswFluxY_eq_primitives {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    trswFluxY U = ![trswDepth U * trswVelY U,
      trswDepth U * trswVelX U * trswVelY U,
      trswDepth U * trswVelY U ^ 2 + (trswBuoyancy U / 2) * trswDepth U ^ 2,
      trswDepth U * trswVelY U * trswBuoyancy U] := by
  ext i; fin_cases i <;>
    simp [trswDepth_def, trswVelX_def, trswVelY_def, trswBuoyancy_def] <;> field_simp [hU]

theorem trswFluxX_trswState {h : ℝ} (hh : h ≠ 0) (u v b : ℝ) :
    trswFluxX (trswState h u v b) =
      ![h * u, h * u ^ 2 + (b / 2) * h ^ 2, h * u * v, h * u * b] := by
  rw [trswFluxX_eq_primitives (by simpa using hh)]; simp [hh]

theorem trswFluxY_trswState {h : ℝ} (hh : h ≠ 0) (u v b : ℝ) :
    trswFluxY (trswState h u v b) =
      ![h * v, h * u * v, h * v ^ 2 + (b / 2) * h ^ 2, h * v * b] := by
  rw [trswFluxY_eq_primitives (by simpa using hh)]; simp [hh]

@[simp] theorem trswFluxX_quiescent (h b : ℝ) :
    trswFluxX (trswState h 0 0 b) = ![0, (b / 2) * h ^ 2, 0, 0] := by
  ext i; fin_cases i <;> simp; ring

@[simp] theorem trswFluxY_quiescent (h b : ℝ) :
    trswFluxY (trswState h 0 0 b) = ![0, 0, (b / 2) * h ^ 2, 0] := by
  ext i; fin_cases i <;> simp; ring

/-- $\beta$-plane Coriolis parameter $f(y) = f_0 + \beta y$. -/
def trswCoriolis (f0 beta y : ℝ) : ℝ := f0 + beta * y
/-- Zonal ($x$-direction) topography and Coriolis source $(0,\, f p - (hb) Z_x,\, 0,\, 0)^\top$. -/
def trswSourceX (fVal zx : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, fVal * U 2 - U 3 * zx, 0, 0]
/-- Meridional ($y$-direction) topography and Coriolis source
$(0,\, 0,\, -f q - (hb) Z_y,\, 0)^\top$. -/
def trswSourceY (fVal zy : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, -fVal * U 1 - U 3 * zy, 0]

theorem trswCoriolis_def (f0 beta y : ℝ) : trswCoriolis f0 beta y = f0 + beta * y := rfl
theorem trswSourceX_def (fVal zx : ℝ) (U : Fin 4 → ℝ) :
    trswSourceX fVal zx U = ![0, fVal * U 2 - U 3 * zx, 0, 0] := rfl
theorem trswSourceY_def (fVal zy : ℝ) (U : Fin 4 → ℝ) :
    trswSourceY fVal zy U = ![0, 0, -fVal * U 1 - U 3 * zy, 0] := rfl
@[simp, grind =] theorem trswCoriolis_zero_zero (y : ℝ) : trswCoriolis 0 0 y = 0 := by
  simp [trswCoriolis_def]

theorem trswSourceX_eq_primitives {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) (fVal zx : ℝ) :
    trswSourceX fVal zx U =
      ![0, fVal * trswDepth U * trswVelY U - trswDepth U * trswBuoyancy U * zx, 0, 0] := by
  ext i; fin_cases i <;> simp [trswSourceX_def, trswDepth_def, trswVelY_def, trswBuoyancy_def]
  field_simp [hU]

theorem trswSourceY_eq_primitives {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) (fVal zy : ℝ) :
    trswSourceY fVal zy U =
      ![0, 0, -fVal * trswDepth U * trswVelX U - trswDepth U * trswBuoyancy U * zy, 0] := by
  ext i; fin_cases i <;> simp [trswSourceY_def, trswDepth_def, trswVelX_def, trswBuoyancy_def]
  field_simp [hU]

@[simp] theorem trswSourceX_quiescent (fVal zx h b : ℝ) :
    trswSourceX fVal zx (trswState h 0 0 b) = ![0, -(h * b * zx), 0, 0] := by
  ext i; fin_cases i <;> simp [trswSourceX_def]

@[simp] theorem trswSourceY_quiescent (fVal zy h b : ℝ) :
    trswSourceY fVal zy (trswState h 0 0 b) = ![0, 0, -(h * b * zy), 0] := by
  ext i; fin_cases i <;> simp [trswSourceY_def]

/-- Fluid layer thickness $h = V_0$ of a 1-D Ripa conservative state $\bm{V} = (h, p, hb)^\top$. -/
def ripaDepth (V : Fin 3 → ℝ) : ℝ := V 0
/-- Velocity $v = p / h = V_1 / V_0$ of a 1-D Ripa conservative state. -/
noncomputable def ripaVel (V : Fin 3 → ℝ) : ℝ := V 1 / V 0
/-- Layer-averaged buoyancy $b = (hb) / h = V_2 / V_0$ of a 1-D Ripa conservative state. -/
noncomputable def ripaBuoyancy (V : Fin 3 → ℝ) : ℝ := V 2 / V 0
/-- Depth-integrated thermo-hydrostatic pressure $\frac{1}{2} V_0 V_2$ of a 1-D Ripa state. -/
noncomputable def ripaHydroPressure (V : Fin 3 → ℝ) : ℝ := (1 / 2 : ℝ) * V 0 * V 2
/-- Conservative state constructor $\bm{V}(h, v, b) = (h, hv, hb)^\top$ for the 1-D Ripa system. -/
def ripaState (h v b : ℝ) : Fin 3 → ℝ := ![h, h * v, h * b]

theorem ripaDepth_def (V : Fin 3 → ℝ) : ripaDepth V = V 0 := rfl
theorem ripaVel_def (V : Fin 3 → ℝ) : ripaVel V = V 1 / V 0 := rfl
theorem ripaBuoyancy_def (V : Fin 3 → ℝ) : ripaBuoyancy V = V 2 / V 0 := rfl
theorem ripaHydroPressure_def (V : Fin 3 → ℝ) :
    ripaHydroPressure V = (1 / 2 : ℝ) * V 0 * V 2 := rfl
theorem ripaState_def (h v b : ℝ) : ripaState h v b = ![h, h * v, h * b] := rfl

@[simp, grind =] theorem ripaState_zero (h v b : ℝ) : ripaState h v b 0 = h := rfl
@[simp, grind =] theorem ripaState_one (h v b : ℝ) : ripaState h v b 1 = h * v := rfl
@[simp, grind =] theorem ripaState_two (h v b : ℝ) : ripaState h v b 2 = h * b := rfl
@[simp, grind =] theorem ripaDepth_ripaState (h v b : ℝ) : ripaDepth (ripaState h v b) = h := rfl
@[simp, grind =] theorem ripaVel_ripaState {h : ℝ} (hh : h ≠ 0) (v b : ℝ) :
    ripaVel (ripaState h v b) = v := by simp [ripaVel_def, mul_div_cancel_left₀ v hh]
@[simp, grind =] theorem ripaBuoyancy_ripaState {h : ℝ} (hh : h ≠ 0) (v b : ℝ) :
    ripaBuoyancy (ripaState h v b) = b := by simp [ripaBuoyancy_def, mul_div_cancel_left₀ b hh]
@[simp, grind =] theorem ripaHydroPressure_ripaState (h v b : ℝ) :
    ripaHydroPressure (ripaState h v b) = (b / 2) * h ^ 2 := by
  rw [ripaHydroPressure_def, ripaState_zero, ripaState_two]; ring

@[simp] theorem ripaState_primitives {V : Fin 3 → ℝ} (hV : V 0 ≠ 0) :
    ripaState (ripaDepth V) (ripaVel V) (ripaBuoyancy V) = V := by
  ext i; fin_cases i <;>
    simp [ripaDepth_def, ripaVel_def, ripaBuoyancy_def, mul_div_cancel₀ _ hV]

/-- Physical admissibility of a 1-D Ripa state: $h > 0$ and $b > 0$. -/
def IsAdmissibleRipa (V : Fin 3 → ℝ) : Prop := 0 < V 0 ∧ 0 < ripaBuoyancy V

theorem isAdmissibleRipa_def (V : Fin 3 → ℝ) :
    IsAdmissibleRipa V = (0 < V 0 ∧ 0 < ripaBuoyancy V) := rfl
@[simp, grind =] theorem isAdmissibleRipa_iff {V : Fin 3 → ℝ} :
    IsAdmissibleRipa V ↔ 0 < V 0 ∧ 0 < ripaBuoyancy V := Iff.rfl

theorem isAdmissibleRipa_iff_pos {V : Fin 3 → ℝ} :
    IsAdmissibleRipa V ↔ 0 < V 0 ∧ 0 < V 2 := by
  rw [isAdmissibleRipa_iff, ripaBuoyancy_def]
  exact and_congr_right fun h0 ↦ div_pos_iff_of_pos_right h0

theorem IsAdmissibleRipa.depth_pos {V : Fin 3 → ℝ} (hV : IsAdmissibleRipa V) : 0 < ripaDepth V :=
  hV.1
theorem IsAdmissibleRipa.depth_ne_zero {V : Fin 3 → ℝ} (hV : IsAdmissibleRipa V) : V 0 ≠ 0 :=
  hV.1.ne'
theorem IsAdmissibleRipa.buoyancy_pos {V : Fin 3 → ℝ} (hV : IsAdmissibleRipa V) :
    0 < ripaBuoyancy V := hV.2
theorem IsAdmissibleRipa.waveSpeed_pos {V : Fin 3 → ℝ} (hV : IsAdmissibleRipa V) :
    0 < trswWaveSpeed (ripaDepth V) (ripaBuoyancy V) :=
  Real.sqrt_pos.mpr (mul_pos hV.buoyancy_pos hV.depth_pos)

theorem isAdmissibleRipa_ripaState_iff {h v b : ℝ} :
    IsAdmissibleRipa (ripaState h v b) ↔ 0 < h ∧ 0 < b := by
  rw [isAdmissibleRipa_iff_pos, ripaState_zero, ripaState_two]
  exact and_congr_right fun hh ↦ mul_pos_iff_of_pos_left hh

/-- Physical flux $\bm{G}_{\mathrm{Ripa}}(\bm{V}) = (p,\, p^2 / h + \frac{1}{2} h(hb),\,
p(hb) / h)^\top$ of the 1-D Ripa system. -/
noncomputable def ripaFlux (V : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![V 1, V 1 ^ 2 / V 0 + (1 / 2 : ℝ) * V 0 * V 2, V 1 * V 2 / V 0]

/-- Topographic source $\bm{S}_{\mathrm{Ripa}}(\bm{V}) = (0,\, -(hb) Z_y,\, 0)^\top$ of 1-D Ripa. -/
def ripaSource (zy : ℝ) (V : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, -V 2 * zy, 0]

theorem ripaFlux_def (V : Fin 3 → ℝ) :
    ripaFlux V = ![V 1, V 1 ^ 2 / V 0 + (1 / 2 : ℝ) * V 0 * V 2, V 1 * V 2 / V 0] := rfl
theorem ripaSource_def (zy : ℝ) (V : Fin 3 → ℝ) : ripaSource zy V = ![0, -V 2 * zy, 0] := rfl
@[simp, grind =] theorem ripaFlux_zero (V : Fin 3 → ℝ) : ripaFlux V 0 = V 1 := rfl
@[simp, grind =] theorem ripaFlux_one (V : Fin 3 → ℝ) :
    ripaFlux V 1 = V 1 ^ 2 / V 0 + (1 / 2 : ℝ) * V 0 * V 2 := rfl
@[simp, grind =] theorem ripaFlux_two (V : Fin 3 → ℝ) : ripaFlux V 2 = V 1 * V 2 / V 0 := rfl

theorem ripaFlux_eq_primitives {V : Fin 3 → ℝ} (hV : V 0 ≠ 0) :
    ripaFlux V = ![ripaDepth V * ripaVel V,
      ripaDepth V * ripaVel V ^ 2 + (ripaBuoyancy V / 2) * ripaDepth V ^ 2,
      ripaDepth V * ripaVel V * ripaBuoyancy V] := by
  ext i; fin_cases i <;> simp [ripaDepth_def, ripaVel_def, ripaBuoyancy_def] <;> field_simp [hV]

/-- Embedding $(h, p, hb)^\top \mapsto (h, 0, p, hb)^\top$ of 1-D Ripa into 2-D TRSW ($q = 0$). -/
def ripaToTRSW (V : Fin 3 → ℝ) : Fin 4 → ℝ := ![V 0, 0, V 1, V 2]
/-- Projection $(h, q, p, hb)^\top \mapsto (h, p, hb)^\top$ dropping the zonal discharge. -/
def trswToRipa (U : Fin 4 → ℝ) : Fin 3 → ℝ := ![U 0, U 2, U 3]

theorem ripaToTRSW_def (V : Fin 3 → ℝ) : ripaToTRSW V = ![V 0, 0, V 1, V 2] := rfl
theorem trswToRipa_def (U : Fin 4 → ℝ) : trswToRipa U = ![U 0, U 2, U 3] := rfl
@[simp] theorem trswToRipa_ripaToTRSW (V : Fin 3 → ℝ) : trswToRipa (ripaToTRSW V) = V := by
  ext i; fin_cases i <;> rfl
@[simp] theorem ripaToTRSW_ripaState (h v b : ℝ) :
    ripaToTRSW (ripaState h v b) = trswState h 0 v b := by
  ext i; fin_cases i <;> simp [ripaToTRSW_def]
theorem isAdmissibleTRSW_ripaToTRSW_iff {V : Fin 3 → ℝ} :
    IsAdmissibleTRSW (ripaToTRSW V) ↔ IsAdmissibleRipa V := by
  rw [isAdmissibleTRSW_iff_pos, isAdmissibleRipa_iff_pos]; simp [ripaToTRSW_def]

/-- Exact reduction of `trswFluxY` to `ripaFlux` on states with $q = 0$. -/
@[simp] theorem trswFluxY_ripaToTRSW (V : Fin 3 → ℝ) :
    trswFluxY (ripaToTRSW V) = ripaToTRSW (ripaFlux V) := by
  ext i; fin_cases i <;> simp [ripaToTRSW_def]

/-- Exact reduction of `trswSourceY` to `ripaSource` when $f = 0$ and $q = 0$. -/
@[simp] theorem trswSourceY_zero_ripaToTRSW (zy : ℝ) (V : Fin 3 → ℝ) :
    trswSourceY 0 zy (ripaToTRSW V) = ripaToTRSW (ripaSource zy V) := by
  ext i; fin_cases i <;> simp [trswSourceY_def, ripaToTRSW_def, ripaSource_def]

@[simp] theorem trswSourceX_zero_zero (U : Fin 4 → ℝ) : trswSourceX 0 0 U = 0 := by
  ext i; fin_cases i <;> simp [trswSourceX_def]

end TRSWAndRipaModel

/-! ### 2. Classical PDE Reduction to 1-D Ripa & Thermo-Hydrostatic Steady States -/

section SteadyStatesAndRipaReduction

/-- Classical smooth solution predicate on $\mathbb{R}^2 \times \mathbb{R}$ for the 2-D TRSW
balance-law system $\bm{U}_t + \bm{F}(\bm{U})_x + \bm{G}(\bm{U})_y = \bm{S}^x(\bm{U}) +
\bm{S}^y(\bm{U})$ with Coriolis profile `f` and bottom topography `Z`. -/
def IsTRSWSolution2D (f : ℝ → ℝ) (Z : ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ → (Fin 4 → ℝ)) : Prop :=
  ∀ x y t : ℝ, DifferentiableAt ℝ (fun τ ↦ U x y τ) t ∧
    DifferentiableAt ℝ (fun ξ ↦ U ξ y t) x ∧ DifferentiableAt ℝ (fun η ↦ U x η t) y ∧
    DifferentiableAt ℝ (fun ξ ↦ trswFluxX (U ξ y t)) x ∧
    DifferentiableAt ℝ (fun η ↦ trswFluxY (U x η t)) y ∧
    DifferentiableAt ℝ (fun ξ ↦ Z ξ y) x ∧ DifferentiableAt ℝ (fun η ↦ Z x η) y ∧
    deriv (fun τ ↦ U x y τ) t + deriv (fun ξ ↦ trswFluxX (U ξ y t)) x +
      deriv (fun η ↦ trswFluxY (U x η t)) y =
      trswSourceX (f y) (deriv (fun ξ ↦ Z ξ y) x) (U x y t) +
      trswSourceY (f y) (deriv (fun η ↦ Z x η) y) (U x y t)

theorem isTRSWSolution2D_def (f : ℝ → ℝ) (Z : ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ → (Fin 4 → ℝ)) :
    IsTRSWSolution2D f Z U = ∀ x y t : ℝ, DifferentiableAt ℝ (fun τ ↦ U x y τ) t ∧
      DifferentiableAt ℝ (fun ξ ↦ U ξ y t) x ∧ DifferentiableAt ℝ (fun η ↦ U x η t) y ∧
      DifferentiableAt ℝ (fun ξ ↦ trswFluxX (U ξ y t)) x ∧
      DifferentiableAt ℝ (fun η ↦ trswFluxY (U x η t)) y ∧
      DifferentiableAt ℝ (fun ξ ↦ Z ξ y) x ∧ DifferentiableAt ℝ (fun η ↦ Z x η) y ∧
      deriv (fun τ ↦ U x y τ) t + deriv (fun ξ ↦ trswFluxX (U ξ y t)) x +
        deriv (fun η ↦ trswFluxY (U x η t)) y =
        trswSourceX (f y) (deriv (fun ξ ↦ Z ξ y) x) (U x y t) +
        trswSourceY (f y) (deriv (fun η ↦ Z x η) y) (U x y t) := rfl

@[simp, grind =] theorem isTRSWSolution2D_iff {f : ℝ → ℝ} {Z : ℝ → ℝ → ℝ}
    {U : ℝ → ℝ → ℝ → (Fin 4 → ℝ)} :
    IsTRSWSolution2D f Z U ↔ ∀ x y t : ℝ, DifferentiableAt ℝ (fun τ ↦ U x y τ) t ∧
      DifferentiableAt ℝ (fun ξ ↦ U ξ y t) x ∧ DifferentiableAt ℝ (fun η ↦ U x η t) y ∧
      DifferentiableAt ℝ (fun ξ ↦ trswFluxX (U ξ y t)) x ∧
      DifferentiableAt ℝ (fun η ↦ trswFluxY (U x η t)) y ∧
      DifferentiableAt ℝ (fun ξ ↦ Z ξ y) x ∧ DifferentiableAt ℝ (fun η ↦ Z x η) y ∧
      deriv (fun τ ↦ U x y τ) t + deriv (fun ξ ↦ trswFluxX (U ξ y t)) x +
        deriv (fun η ↦ trswFluxY (U x η t)) y =
        trswSourceX (f y) (deriv (fun ξ ↦ Z ξ y) x) (U x y t) +
        trswSourceY (f y) (deriv (fun η ↦ Z x η) y) (U x y t) := Iff.rfl

/-- Classical smooth solution predicate on $\mathbb{R} \times \mathbb{R}$ for the 1-D Ripa system
$\bm{V}_t + \bm{G}_{\mathrm{Ripa}}(\bm{V})_y = \bm{S}_{\mathrm{Ripa}}(Z_y, \bm{V})$. -/
def IsRipaSolution1D (Z : ℝ → ℝ) (V : ℝ → ℝ → (Fin 3 → ℝ)) : Prop :=
  ∀ y t : ℝ, DifferentiableAt ℝ (fun τ ↦ V y τ) t ∧ DifferentiableAt ℝ (fun η ↦ V η t) y ∧
    DifferentiableAt ℝ (fun η ↦ ripaFlux (V η t)) y ∧ DifferentiableAt ℝ Z y ∧
    deriv (fun τ ↦ V y τ) t + deriv (fun η ↦ ripaFlux (V η t)) y =
      ripaSource (deriv Z y) (V y t)

theorem isRipaSolution1D_def (Z : ℝ → ℝ) (V : ℝ → ℝ → (Fin 3 → ℝ)) :
    IsRipaSolution1D Z V = ∀ y t : ℝ, DifferentiableAt ℝ (fun τ ↦ V y τ) t ∧
      DifferentiableAt ℝ (fun η ↦ V η t) y ∧ DifferentiableAt ℝ (fun η ↦ ripaFlux (V η t)) y ∧
      DifferentiableAt ℝ Z y ∧
      deriv (fun τ ↦ V y τ) t + deriv (fun η ↦ ripaFlux (V η t)) y =
        ripaSource (deriv Z y) (V y t) := rfl

@[simp, grind =] theorem isRipaSolution1D_iff {Z : ℝ → ℝ} {V : ℝ → ℝ → (Fin 3 → ℝ)} :
    IsRipaSolution1D Z V ↔ ∀ y t : ℝ, DifferentiableAt ℝ (fun τ ↦ V y τ) t ∧
      DifferentiableAt ℝ (fun η ↦ V η t) y ∧ DifferentiableAt ℝ (fun η ↦ ripaFlux (V η t)) y ∧
      DifferentiableAt ℝ Z y ∧
      deriv (fun τ ↦ V y τ) t + deriv (fun η ↦ ripaFlux (V η t)) y =
        ripaSource (deriv Z y) (V y t) := Iff.rfl

private lemma ripaToTRSW_differentiableAt_iff {g : ℝ → (Fin 3 → ℝ)} {s : ℝ} :
    DifferentiableAt ℝ (fun r ↦ ripaToTRSW (g r)) s ↔ DifferentiableAt ℝ g s := by
  rw [differentiableAt_pi, differentiableAt_pi]
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · fin_cases i
    · exact h 0
    · exact h 2
    · exact h 3
  · fin_cases j
    · exact h 0
    · exact differentiableAt_const 0
    · exact h 1
    · exact h 2

private lemma deriv_ripaToTRSW {g : ℝ → (Fin 3 → ℝ)} {s : ℝ} (hg : DifferentiableAt ℝ g s) :
    deriv (fun r ↦ ripaToTRSW (g r)) s = ripaToTRSW (deriv g s) := by
  have hpi4 := differentiableAt_pi.mp (ripaToTRSW_differentiableAt_iff.mpr hg)
  have hpi3 := differentiableAt_pi.mp hg
  ext j; rw [deriv_pi hpi4]
  fin_cases j <;> simp [ripaToTRSW_def, deriv_pi hpi3]

private lemma ripaToTRSW_injective : Function.Injective ripaToTRSW :=
  Function.LeftInverse.injective trswToRipa_ripaToTRSW

/-- Exact PDE reduction of the 2-D TRSW system to the 1-D Ripa system when $f \equiv 0$,
$Z(x, y) = Z_1(y)$, and $U(x, y, t) = \mathrm{ripaToTRSW}(V(y, t))$. -/
theorem isTRSWSolution2D_ripaToTRSW_iff (Z1 : ℝ → ℝ) (V : ℝ → ℝ → (Fin 3 → ℝ)) :
    IsTRSWSolution2D (fun _ ↦ 0) (fun _ y ↦ Z1 y) (fun _ y t ↦ ripaToTRSW (V y t)) ↔
      IsRipaSolution1D Z1 V := by
  constructor
  · intro h2D y t
    obtain ⟨ht, _, hy, _, hGy, _, hZy, hpde⟩ := h2D 0 y t
    have htV := ripaToTRSW_differentiableAt_iff.mp ht
    have hyV := ripaToTRSW_differentiableAt_iff.mp hy
    have hGyV := ripaToTRSW_differentiableAt_iff.mp
      (by simpa only [trswFluxY_ripaToTRSW] using hGy)
    refine ⟨htV, hyV, hGyV, hZy, ripaToTRSW_injective ?_⟩
    have hFx0 : deriv (fun _ : ℝ ↦ trswFluxX (ripaToTRSW (V y t))) 0 = 0 := deriv_const _ _
    have hZx0 : deriv (fun _ : ℝ ↦ Z1 y) 0 = 0 := deriv_const _ _
    simp only [hFx0, add_zero, hZx0, trswSourceX_zero_zero, zero_add, trswFluxY_ripaToTRSW,
      trswSourceY_zero_ripaToTRSW, deriv_ripaToTRSW htV, deriv_ripaToTRSW hGyV] at hpde
    have hadd : ripaToTRSW (deriv (fun τ ↦ V y τ) t) +
        ripaToTRSW (deriv (fun η ↦ ripaFlux (V η t)) y) =
        ripaToTRSW (deriv (fun τ ↦ V y τ) t + deriv (fun η ↦ ripaFlux (V η t)) y) := by
      ext j; fin_cases j <;> simp [ripaToTRSW_def]
    rwa [← hadd]
  · intro h1D x y t
    obtain ⟨htV, hyV, hGyV, hZy, hpde⟩ := h1D y t
    refine ⟨ripaToTRSW_differentiableAt_iff.mpr htV, differentiableAt_const _,
      ripaToTRSW_differentiableAt_iff.mpr hyV, differentiableAt_const _,
      by simpa only [trswFluxY_ripaToTRSW] using ripaToTRSW_differentiableAt_iff.mpr hGyV,
      differentiableAt_const _, hZy, ?_⟩
    have hFx0 : deriv (fun _ : ℝ ↦ trswFluxX (ripaToTRSW (V y t))) x = 0 := deriv_const _ _
    have hZx0 : deriv (fun _ : ℝ ↦ Z1 y) x = 0 := deriv_const _ _
    simp only [hFx0, add_zero, hZx0, trswSourceX_zero_zero, zero_add, trswFluxY_ripaToTRSW,
      trswSourceY_zero_ripaToTRSW, deriv_ripaToTRSW htV, deriv_ripaToTRSW hGyV]
    rw [← hpde]; ext j; fin_cases j <;> simp [ripaToTRSW_def]

private lemma hasDerivAt_quiescent_fluxX {p : ℝ → ℝ} {x p' : ℝ} (hp : HasDerivAt p p' x) :
    HasDerivAt (fun ξ ↦ (![0, p ξ, 0, 0] : Fin 4 → ℝ)) ![0, p', 0, 0] x := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hasDerivAt_const x 0
  · exact hp
  · exact hasDerivAt_const x 0
  · exact hasDerivAt_const x 0

private lemma hasDerivAt_quiescent_fluxY {p : ℝ → ℝ} {y p' : ℝ} (hp : HasDerivAt p p' y) :
    HasDerivAt (fun η ↦ (![0, 0, p η, 0] : Fin 4 → ℝ)) ![0, 0, p', 0] y := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hasDerivAt_const y 0
  · exact hasDerivAt_const y 0
  · exact hp
  · exact hasDerivAt_const y 0

/-- Continuous thermo-hydrostatic steady-state characterization for the 2-D TRSW equations: a
quiescent ($u = v = 0$) partially differentiable profile $(h, b)$ over topography $Z(x, y)$
satisfies the steady 2-D TRSW balance $\bm{F}(\bm{U})_x + \bm{G}(\bm{U})_y = \bm{S}^x(\bm{U}) +
\bm{S}^y(\bm{U})$ at $(x, y)$ (independent of the Coriolis profile `f`) if and only if
$\bigl(\frac{b}{2} h^2\bigr)_x = -h b Z_x$ and $\bigl(\frac{b}{2} h^2\bigr)_y = -h b Z_y$. -/
theorem trsw_quiescent_steadyState_iff {h b Z : ℝ → ℝ → ℝ} (f : ℝ → ℝ) {x y : ℝ}
    (hhx : DifferentiableAt ℝ (fun ξ ↦ h ξ y) x) (hhy : DifferentiableAt ℝ (fun η ↦ h x η) y)
    (hbx : DifferentiableAt ℝ (fun ξ ↦ b ξ y) x) (hby : DifferentiableAt ℝ (fun η ↦ b x η) y) :
    deriv (fun ξ ↦ trswFluxX (trswState (h ξ y) 0 0 (b ξ y))) x +
        deriv (fun η ↦ trswFluxY (trswState (h x η) 0 0 (b x η))) y =
      trswSourceX (f y) (deriv (fun ξ ↦ Z ξ y) x) (trswState (h x y) 0 0 (b x y)) +
        trswSourceY (f y) (deriv (fun η ↦ Z x η) y) (trswState (h x y) 0 0 (b x y)) ↔
      deriv (fun ξ ↦ (b ξ y / 2) * h ξ y ^ 2) x = -h x y * b x y * deriv (fun ξ ↦ Z ξ y) x ∧
        deriv (fun η ↦ (b x η / 2) * h x η ^ 2) y = -h x y * b x y * deriv (fun η ↦ Z x η) y := by
  have hpx : DifferentiableAt ℝ (fun ξ ↦ (b ξ y / 2) * h ξ y ^ 2) x :=
    (hbx.div_const 2).mul (hhx.pow 2)
  have hpy : DifferentiableAt ℝ (fun η ↦ (b x η / 2) * h x η ^ 2) y :=
    (hby.div_const 2).mul (hhy.pow 2)
  simp_rw [trswFluxX_quiescent, trswFluxY_quiescent]
  rw [(hasDerivAt_quiescent_fluxX hpx.hasDerivAt).deriv,
    (hasDerivAt_quiescent_fluxY hpy.hasDerivAt).deriv, trswSourceX_quiescent,
    trswSourceY_quiescent]
  constructor
  · intro heq
    have h1 := congrFun heq 1; have h2 := congrFun heq 2
    simp at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    ext i; fin_cases i <;> simp <;> linarith

/-- Local constant-buoyancy and constant-water-surface steady state over smooth nonflat topography
$Z(x, y)$: whenever $b$ and $h + Z$ are locally constant around $(x, y)$, the quiescent profile
$(h, 0, 0, b)$ satisfies the steady 2-D TRSW balance at $(x, y)$ for any Coriolis profile `f`. -/
theorem trsw_quiescent_steadyState_of_locallyConst_buoyancy_surface
    {h b Z : ℝ → ℝ → ℝ} (f : ℝ → ℝ) {x y : ℝ}
    (hZx : DifferentiableAt ℝ (fun ξ ↦ Z ξ y) x) (hZy : DifferentiableAt ℝ (fun η ↦ Z x η) y)
    (hbx : (fun ξ ↦ b ξ y) =ᶠ[nhds x] fun _ ↦ b x y)
    (hby : (fun η ↦ b x η) =ᶠ[nhds y] fun _ ↦ b x y)
    (hwx : (fun ξ ↦ h ξ y + Z ξ y) =ᶠ[nhds x] fun _ ↦ h x y + Z x y)
    (hwy : (fun η ↦ h x η + Z x η) =ᶠ[nhds y] fun _ ↦ h x y + Z x y) :
    deriv (fun ξ ↦ trswFluxX (trswState (h ξ y) 0 0 (b ξ y))) x +
        deriv (fun η ↦ trswFluxY (trswState (h x η) 0 0 (b x η))) y =
      trswSourceX (f y) (deriv (fun ξ ↦ Z ξ y) x) (trswState (h x y) 0 0 (b x y)) +
        trswSourceY (f y) (deriv (fun η ↦ Z x η) y) (trswState (h x y) 0 0 (b x y)) := by
  have hhx_hd : HasDerivAt (fun ξ ↦ h ξ y) (-deriv (fun ξ ↦ Z ξ y) x) x := by
    have hsub := (hasDerivAt_const x (h x y + Z x y)).sub hZx.hasDerivAt
    rw [zero_sub] at hsub
    exact hsub.congr_of_eventuallyEq (hwx.mono fun ξ hξ ↦ eq_sub_of_add_eq hξ)
  have hhy_hd : HasDerivAt (fun η ↦ h x η) (-deriv (fun η ↦ Z x η) y) y := by
    have hsub := (hasDerivAt_const y (h x y + Z x y)).sub hZy.hasDerivAt
    rw [zero_sub] at hsub
    exact hsub.congr_of_eventuallyEq (hwy.mono fun η hη ↦ eq_sub_of_add_eq hη)
  have hbx_hd : HasDerivAt (fun ξ ↦ b ξ y) 0 x :=
    (hasDerivAt_const x (b x y)).congr_of_eventuallyEq hbx
  have hby_hd : HasDerivAt (fun η ↦ b x η) 0 y :=
    (hasDerivAt_const y (b x y)).congr_of_eventuallyEq hby
  rw [trsw_quiescent_steadyState_iff f hhx_hd.differentiableAt hhy_hd.differentiableAt
    hbx_hd.differentiableAt hby_hd.differentiableAt]
  have hpx : HasDerivAt (fun ξ ↦ (b ξ y / 2) * h ξ y ^ 2)
      ((0 / 2) * h x y ^ 2 + (b x y / 2) * ((2 : ℕ) * h x y ^ (2 - 1) *
        (-deriv (fun ξ ↦ Z ξ y) x))) x := (hbx_hd.div_const 2).mul (hhx_hd.pow 2)
  have hpy : HasDerivAt (fun η ↦ (b x η / 2) * h x η ^ 2)
      ((0 / 2) * h x y ^ 2 + (b x y / 2) * ((2 : ℕ) * h x y ^ (2 - 1) *
        (-deriv (fun η ↦ Z x η) y))) y := (hby_hd.div_const 2).mul (hhy_hd.pow 2)
  exact ⟨by rw [hpx.deriv]; ring, by rw [hpy.deriv]; ring⟩

/-- Global lake-at-rest steady state over smooth nonflat topography $Z(x, y)$: for constant
free-surface elevation $w_0$ and constant buoyancy $b_0$, $(w_0 - Z(x, y),\, 0,\, 0,\, b_0)$
satisfies `IsTRSWSolution2D` for every Coriolis profile `f`. -/
theorem trsw_quiescent_steadyState_of_const_buoyancy_surface
    (f : ℝ → ℝ) {Z : ℝ → ℝ → ℝ} (w0 b0 : ℝ)
    (hZx : ∀ x y : ℝ, DifferentiableAt ℝ (fun ξ ↦ Z ξ y) x)
    (hZy : ∀ x y : ℝ, DifferentiableAt ℝ (fun η ↦ Z x η) y) :
    IsTRSWSolution2D f Z (fun x y _ ↦ trswState (w0 - Z x y) 0 0 b0) := by
  intro x y t
  have hhx : DifferentiableAt ℝ (fun ξ ↦ w0 - Z ξ y) x := (differentiableAt_const w0).sub (hZx x y)
  have hhy : DifferentiableAt ℝ (fun η ↦ w0 - Z x η) y := (differentiableAt_const w0).sub (hZy x y)
  have hUx : DifferentiableAt ℝ (fun ξ ↦ trswState (w0 - Z ξ y) 0 0 b0) x := by
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact hhx
    · exact hhx.mul_const 0
    · exact hhx.mul_const 0
    · exact hhx.mul_const b0
  have hUy : DifferentiableAt ℝ (fun η ↦ trswState (w0 - Z x η) 0 0 b0) y := by
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact hhy
    · exact hhy.mul_const 0
    · exact hhy.mul_const 0
    · exact hhy.mul_const b0
  have hFx : DifferentiableAt ℝ (fun ξ ↦ trswFluxX (trswState (w0 - Z ξ y) 0 0 b0)) x := by
    simp only [trswFluxX_quiescent]
    exact (hasDerivAt_quiescent_fluxX
      (((differentiableAt_const (b0 / 2)).mul (hhx.pow 2)).hasDerivAt)).differentiableAt
  have hFy : DifferentiableAt ℝ (fun η ↦ trswFluxY (trswState (w0 - Z x η) 0 0 b0)) y := by
    simp only [trswFluxY_quiescent]
    exact (hasDerivAt_quiescent_fluxY
      (((differentiableAt_const (b0 / 2)).mul (hhy.pow 2)).hasDerivAt)).differentiableAt
  refine ⟨differentiableAt_const _, hUx, hUy, hFx, hFy, hZx x y, hZy x y, ?_⟩
  rw [deriv_const, zero_add]
  exact trsw_quiescent_steadyState_of_locallyConst_buoyancy_surface
    (h := fun x y ↦ w0 - Z x y) (b := fun _ _ ↦ b0) f (hZx x y) (hZy x y)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    (Filter.Eventually.of_forall fun ξ ↦ by ring)
    (Filter.Eventually.of_forall fun η ↦ by ring)

/-- Constant-pressure thermo-hydrostatic steady state over flat bottom $Z \equiv 0$: whenever
$\frac{b(x, y)}{2} h(x, y)^2 = p_0$ is spatially constant, the quiescent 2-D TRSW flux balance
holds identically at every $(x, y)$ for any Coriolis profile `f`. -/
theorem trsw_quiescent_steadyState_of_flat_const_pressure
    {h b : ℝ → ℝ → ℝ} (f : ℝ → ℝ) {p0 : ℝ}
    (hp : ∀ x y : ℝ, (b x y / 2) * h x y ^ 2 = p0) (x y : ℝ) :
    deriv (fun ξ ↦ trswFluxX (trswState (h ξ y) 0 0 (b ξ y))) x +
        deriv (fun η ↦ trswFluxY (trswState (h x η) 0 0 (b x η))) y =
      trswSourceX (f y) (deriv (fun _ : ℝ ↦ (0 : ℝ)) x) (trswState (h x y) 0 0 (b x y)) +
        trswSourceY (f y) (deriv (fun _ : ℝ ↦ (0 : ℝ)) y) (trswState (h x y) 0 0 (b x y)) := by
  have hFx : (fun ξ ↦ trswFluxX (trswState (h ξ y) 0 0 (b ξ y))) = fun _ ↦ ![0, p0, 0, 0] := by
    ext ξ; rw [trswFluxX_quiescent, hp]
  have hFy : (fun η ↦ trswFluxY (trswState (h x η) 0 0 (b x η))) = fun _ ↦ ![0, 0, p0, 0] := by
    ext η; rw [trswFluxY_quiescent, hp]
  rw [hFx, hFy, deriv_const, deriv_const, deriv_const, deriv_const]
  ext i; fin_cases i <;> simp

/-- 1-D Ripa quiescent thermo-hydrostatic steady-state characterization: $(h, 0, b)$ over
topography $Z(y)$ satisfies $\bm{G}_{\mathrm{Ripa}}(\bm{V})_y = \bm{S}_{\mathrm{Ripa}}(Z_y, \bm{V})$
at $y$ iff $\bigl(\frac{b}{2} h^2\bigr)_y = -h b Z_y$. -/
theorem ripa_quiescent_steadyState_iff {h b Z : ℝ → ℝ} {y : ℝ}
    (hh : DifferentiableAt ℝ h y) (hb : DifferentiableAt ℝ b y) :
    deriv (fun η ↦ ripaFlux (ripaState (h η) 0 (b η))) y =
        ripaSource (deriv Z y) (ripaState (h y) 0 (b y)) ↔
      deriv (fun η ↦ (b η / 2) * h η ^ 2) y = -h y * b y * deriv Z y := by
  have hp : DifferentiableAt ℝ (fun η ↦ (b η / 2) * h η ^ 2) y :=
    (hb.div_const 2).mul (hh.pow 2)
  have hflux : (fun η ↦ ripaFlux (ripaState (h η) 0 (b η))) =
      fun η ↦ ![0, (b η / 2) * h η ^ 2, 0] := by
    ext η i; fin_cases i <;> simp; ring
  have hhd : HasDerivAt (fun η ↦ (![0, (b η / 2) * h η ^ 2, 0] : Fin 3 → ℝ))
      ![0, deriv (fun η ↦ (b η / 2) * h η ^ 2) y, 0] y := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_const y 0
    · exact hp.hasDerivAt
    · exact hasDerivAt_const y 0
  rw [hflux, hhd.deriv]
  constructor
  · intro heq
    have h1 := congrFun heq 1; simp [ripaSource_def] at h1; linarith
  · intro h1
    ext i; fin_cases i <;> simp [ripaSource_def, h1]

/-- Concrete constant-pressure equilibrium witness: the piecewise states $(h, v, b) = (2, 0, 1)$
for $y < 0$ and $(1, 0, 4)$ for $y \ge 0$ over flat bottom $Z \equiv 0$ are admissible and share
hydrostatic pressure $\frac{b}{2} h^2 = 2$, satisfying the steady 2-D TRSW flux balance everywhere.
-/
theorem trswExample6_pressure_eq :
    let h := fun (_ y : ℝ) ↦ if y < 0 then (2 : ℝ) else 1
    let b := fun (_ y : ℝ) ↦ if y < 0 then (1 : ℝ) else 4
    (∀ x y : ℝ, IsAdmissibleTRSW (trswState (h x y) 0 0 (b x y))) ∧
      (∀ x y : ℝ, (b x y / 2) * h x y ^ 2 = 2) ∧
      (∀ x y : ℝ,
        deriv (fun ξ ↦ trswFluxX (trswState (h ξ y) 0 0 (b ξ y))) x +
            deriv (fun η ↦ trswFluxY (trswState (h x η) 0 0 (b x η))) y =
          trswSourceX 0 (deriv (fun _ : ℝ ↦ (0 : ℝ)) x) (trswState (h x y) 0 0 (b x y)) +
            trswSourceY 0 (deriv (fun _ : ℝ ↦ (0 : ℝ)) y) (trswState (h x y) 0 0 (b x y))) := by
  dsimp only
  have hp : ∀ x y : ℝ, ((if y < 0 then (1 : ℝ) else 4) / 2) *
      (if y < 0 then (2 : ℝ) else 1) ^ 2 = 2 := fun _ y ↦ by split_ifs <;> norm_num
  refine ⟨fun _ y ↦ ?_, hp, trsw_quiescent_steadyState_of_flat_const_pressure (fun _ ↦ 0) hp⟩
  rw [isAdmissibleTRSW_trswState_iff]; split_ifs <;> norm_num

end SteadyStatesAndRipaReduction

/-! ### 3. Appendix B.1: 1-D ($y$-Direction) TRSW Fréchet Jacobian `(B.1)` & Eigensystem -/

section AppendixB1OneDimEigensystem

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : E → ℝ} {c' d' : E →L[ℝ] ℝ} {U : E}
    (hc : HasFDerivAt c c' U) (hd : HasFDerivAt d d' U) (hU : d U ≠ 0) :
    HasFDerivAt (fun V ↦ c V / d V) ((1 / d U ^ 2) • (d U • c' - c U • d')) U := by
  have hinv : HasFDerivAt (fun V ↦ (d V)⁻¹) ((-(d U ^ 2)⁻¹) • d') U :=
    ((hasFDerivAt_inv hU).comp U hd).congr_fderiv (by ext w; simp [mul_comm])
  have hmul : HasFDerivAt (fun V ↦ c V * (d V)⁻¹)
      ((1 / d U ^ 2) • (d U • c' - c U • d')) U :=
    (hc.mul hinv).congr_fderiv (by ext w; simp; field_simp [hU]; ring)
  simpa only [div_eq_mul_inv] using hmul

private lemma hasFDerivAt_coord_mul_div {d : ℕ} (a b z : Fin d) {U : Fin d → ℝ} (hU : U z ≠ 0) :
    HasFDerivAt (fun V : Fin d → ℝ ↦ V a * V b / V z)
      ((1 / U z ^ 2) • (U z • (U a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) b +
        U b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a) -
        (U a * U b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) z)) U :=
  hasFDerivAt_div_real
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a).hasFDerivAt.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) b).hasFDerivAt)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) z).hasFDerivAt hU

private lemma hasFDerivAt_matrix_of_coord {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {A : Matrix (Fin d) (Fin d) ℝ} {U : Fin d → ℝ}
    (h : ∀ i : Fin d, HasFDerivAt (fun V ↦ F V i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' A))) U) :
    HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) U :=
  (hasFDerivAt_pi.mpr h).congr_fderiv (by ext w i; rfl)

private lemma sqrt_div_mul_sqrt_mul {h b : ℝ} (hh : 0 < h) (hb : 0 < b) :
    Real.sqrt (b / h) * Real.sqrt (b * h) = b := by
  have hbh : (b / h) * (b * h) = b ^ 2 := by field_simp [hh.ne']
  rw [← Real.sqrt_mul (div_nonneg hb.le hh.le), hbh, Real.sqrt_sq hb.le]

/-- Meridional ($y$-direction) TRSW system Jacobian matrix $\mathcal{A}(\bm{U}) =
\frac{\partial \bm{G}}{\partial \bm{U}} - C$ (with $C \equiv 0$) in primitive variables
$(h, u, v, b)$. -/
noncomputable def trswMatrixC1 (h u v b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 0                 | 0, 1 => 0 | 0, 2 => 1     | 0, _ => 0
    | 1, 0 => -(u * v)          | 1, 1 => v | 1, 2 => u     | 1, _ => 0
    | 2, 0 => b * h / 2 - v ^ 2 | 2, 1 => 0 | 2, 2 => 2 * v | 2, _ => h / 2
    | _, 0 => -(b * v)          | _, 1 => 0 | _, 2 => b     | _, _ => v

theorem trswMatrixC1_def (h u v b : ℝ) :
    trswMatrixC1 h u v b = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 0                 | 0, 1 => 0 | 0, 2 => 1     | 0, _ => 0
      | 1, 0 => -(u * v)          | 1, 1 => v | 1, 2 => u     | 1, _ => 0
      | 2, 0 => b * h / 2 - v ^ 2 | 2, 1 => 0 | 2, 2 => 2 * v | 2, _ => h / 2
      | _, 0 => -(b * v)          | _, 1 => 0 | _, 2 => b     | _, _ => v := rfl

@[simp] theorem trace_trswMatrixC1 (h u v b : ℝ) : (trswMatrixC1 h u v b).trace = 4 * v := by
  simp [Matrix.trace, Fin.sum_univ_four, trswMatrixC1_def]; ring

/-- Genuine Fréchet derivative of `trswFluxY` at every conservative state $\bm{U} \in \mathbb{R}^4$
with $U_0 \ne 0$. -/
theorem hasFDerivAt_trswFluxY {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt trswFluxY
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (trswMatrixC1 (trswDepth U) (trswVelX U) (trswVelY U) (trswBuoyancy U)))) U := by
  refine hasFDerivAt_matrix_of_coord fun i ↦ ?_
  fin_cases i
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (2 : Fin 4)).hasFDerivAt.congr_fderiv
      (by ext w; simp [trswMatrixC1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
  · exact (hasFDerivAt_coord_mul_div (1 : Fin 4) 2 0 hU).congr_fderiv (by
      ext w
      simp [trswMatrixC1_def, trswVelX_def, trswVelY_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
      field_simp [hU]; ring)
  · have hfg : (fun V : Fin 4 → ℝ ↦ trswFluxY V 2) =
        fun V ↦ (V 2 * V 2) / V 0 + ((1 / 2 : ℝ) * V 0) * V 3 := by
      ext V; simp [sq, mul_assoc]
    change HasFDerivAt (fun V ↦ trswFluxY V 2) _ U
    rw [hfg]
    exact ((hasFDerivAt_coord_mul_div (2 : Fin 4) 2 0 hU).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 4)).hasFDerivAt.const_mul
        (1 / 2 : ℝ)).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (3 : Fin 4)).hasFDerivAt)).congr_fderiv
      (by
        ext w
        simp [trswMatrixC1_def, trswDepth_def, trswVelY_def, trswBuoyancy_def, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four]
        field_simp [hU]; ring)
  · exact (hasFDerivAt_coord_mul_div (2 : Fin 4) 3 0 hU).congr_fderiv (by
      ext w
      simp [trswMatrixC1_def, trswVelY_def, trswBuoyancy_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
      field_simp [hU]; ring)

/-- Coordinate Fréchet Jacobian of `trswFluxY` at every $\bm{U} \in \mathbb{R}^4$ with
$U_0 \ne 0$. -/
theorem jacobianMatrix_trswFluxY {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    NumericalAnalysis.jacobianMatrix trswFluxY U =
      trswMatrixC1 (trswDepth U) (trswVelX U) (trswVelY U) (trswBuoyancy U) := by
  rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt (hasFDerivAt_trswFluxY hU)]
  exact LinearMap.toMatrix'_toLin' _

/-- Nonconservative system matrix `nonconsMatrix trswFluxY 0 U` equals `trswMatrixC1` in primitive
variables for every $\bm{U} \in \mathbb{R}^4$ with $U_0 \ne 0$. -/
theorem nonconsMatrix_trswFluxY {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    nonconsMatrix trswFluxY 0 U =
      trswMatrixC1 (trswDepth U) (trswVelX U) (trswVelY U) (trswBuoyancy U) := by
  rw [nonconsMatrix_zero_right, jacobianMatrix_trswFluxY hU]

theorem IsAdmissibleTRSW.nonconsMatrix_trswFluxY {U : Fin 4 → ℝ} (hU : IsAdmissibleTRSW U) :
    nonconsMatrix trswFluxY 0 U =
      trswMatrixC1 (trswDepth U) (trswVelX U) (trswVelY U) (trswBuoyancy U) :=
  Papers.arxiv_2405_01929.nonconsMatrix_trswFluxY hU.depth_ne_zero

theorem nonconsMatrix_trswFluxY_trswState {h : ℝ} (hh : h ≠ 0) (u v b : ℝ) :
    nonconsMatrix trswFluxY 0 (trswState h u v b) = trswMatrixC1 h u v b := by
  rw [nonconsMatrix_trswFluxY (by simpa using hh)]; simp [hh]

/-- Arithmetic-mean interface fluid thickness $\hat h = (h_L + h_R) / 2$. -/
noncomputable def trswAvgDepth (UL UR : Fin 4 → ℝ) : ℝ := (trswDepth UL + trswDepth UR) / 2
/-- Arithmetic-mean interface zonal velocity $\hat u = (u_L + u_R) / 2$. -/
noncomputable def trswAvgVelX (UL UR : Fin 4 → ℝ) : ℝ := (trswVelX UL + trswVelX UR) / 2
/-- Arithmetic-mean interface meridional velocity $\hat v = (v_L + v_R) / 2$. -/
noncomputable def trswAvgVelY (UL UR : Fin 4 → ℝ) : ℝ := (trswVelY UL + trswVelY UR) / 2
/-- Arithmetic-mean interface buoyancy $\hat b = (b_L + b_R) / 2$. -/
noncomputable def trswAvgBuoyancy (UL UR : Fin 4 → ℝ) : ℝ :=
  (trswBuoyancy UL + trswBuoyancy UR) / 2

/-- 1-D ($y$-direction) interface average conservative state $\widehat{\bm{U}}_{k+1/2}$. -/
noncomputable def trswAvg1D (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : Fin 4 → ℝ :=
  trswState (trswAvgDepth (Ubar k) (Ubar (k + 1))) (trswAvgVelX (Ubar k) (Ubar (k + 1)))
    (trswAvgVelY (Ubar k) (Ubar (k + 1))) (trswAvgBuoyancy (Ubar k) (Ubar (k + 1)))

/-- 2-D meridional ($y$-direction) interface average conservative state
$\widehat{\bm{U}}_{j,k+1/2}$. -/
noncomputable def trswAvg2DY (Ubar : ℤ → ℤ → Fin 4 → ℝ) (j k : ℤ) : Fin 4 → ℝ :=
  trswAvg1D (Ubar j) k

theorem trswAvgDepth_def (UL UR : Fin 4 → ℝ) :
    trswAvgDepth UL UR = (trswDepth UL + trswDepth UR) / 2 := rfl
theorem trswAvgVelX_def (UL UR : Fin 4 → ℝ) :
    trswAvgVelX UL UR = (trswVelX UL + trswVelX UR) / 2 := rfl
theorem trswAvgVelY_def (UL UR : Fin 4 → ℝ) :
    trswAvgVelY UL UR = (trswVelY UL + trswVelY UR) / 2 := rfl
theorem trswAvgBuoyancy_def (UL UR : Fin 4 → ℝ) :
    trswAvgBuoyancy UL UR = (trswBuoyancy UL + trswBuoyancy UR) / 2 := rfl
theorem trswAvg1D_def (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) :
    trswAvg1D Ubar k =
      trswState (trswAvgDepth (Ubar k) (Ubar (k + 1))) (trswAvgVelX (Ubar k) (Ubar (k + 1)))
        (trswAvgVelY (Ubar k) (Ubar (k + 1))) (trswAvgBuoyancy (Ubar k) (Ubar (k + 1))) := rfl
theorem trswAvg2DY_def (Ubar : ℤ → ℤ → Fin 4 → ℝ) (j k : ℤ) :
    trswAvg2DY Ubar j k = trswAvg1D (Ubar j) k := rfl

/-- Positivity of $\hat h$ and $\hat b$ across any interface joining two admissible TRSW states. -/
theorem IsAdmissibleTRSW.avg_depth_and_buoyancy_pos {UL UR : Fin 4 → ℝ}
    (hL : IsAdmissibleTRSW UL) (hR : IsAdmissibleTRSW UR) :
    0 < trswAvgDepth UL UR ∧ 0 < trswAvgBuoyancy UL UR :=
  ⟨by rw [trswAvgDepth_def]; linarith [hL.depth_pos, hR.depth_pos],
   by rw [trswAvgBuoyancy_def]; linarith [hL.buoyancy_pos, hR.buoyancy_pos]⟩

theorem IsAdmissibleTRSW.trswAvg1D {Ubar : ℤ → Fin 4 → ℝ} {k : ℤ}
    (hk : IsAdmissibleTRSW (Ubar k)) (hk1 : IsAdmissibleTRSW (Ubar (k + 1))) :
    IsAdmissibleTRSW (trswAvg1D Ubar k) := by
  rw [trswAvg1D_def, isAdmissibleTRSW_trswState_iff]; exact hk.avg_depth_and_buoyancy_pos hk1

theorem nonconsMatrix_trswFluxY_trswAvg1D {Ubar : ℤ → Fin 4 → ℝ} {k : ℤ}
    (hh : trswAvgDepth (Ubar k) (Ubar (k + 1)) ≠ 0) :
    nonconsMatrix trswFluxY 0 (trswAvg1D Ubar k) =
      trswMatrixC1 (trswAvgDepth (Ubar k) (Ubar (k + 1))) (trswAvgVelX (Ubar k) (Ubar (k + 1)))
        (trswAvgVelY (Ubar k) (Ubar (k + 1))) (trswAvgBuoyancy (Ubar k) (Ubar (k + 1))) := by
  rw [trswAvg1D_def, nonconsMatrix_trswFluxY_trswState hh]

/-- Right-eigenvector matrix $R_{k+1/2}$ of $\widehat{\mathcal{A}}_{k+1/2}$ for the 1-D
($y$-direction) TRSW equations. -/
noncomputable def trswR1D (hHat uHat vHat bHat : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / bHat : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1                               | 0, 1 => -1    | 0, 2 => 0    | 0, _ => 1
    | 1, 0 => uHat                            | 1, 1 => 0     | 1, 2 => bHat | 1, _ => uHat
    | 2, 0 => vHat - Real.sqrt (bHat * hHat)  | 2, 1 => -vHat | 2, 2 => 0    |
        2, _ => vHat + Real.sqrt (bHat * hHat)
    | _, 0 => bHat                            | _, 1 => bHat  | _, 2 => 0    | _, _ => bHat

/-- Inverse right-eigenvector matrix $R^{-1}_{k+1/2}$ for the 1-D ($y$-direction) TRSW
equations. -/
noncomputable def trswRInv1D (hHat uHat vHat bHat : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => bHat + 2 * vHat * Real.sqrt (bHat / hHat) | 0, 1 => 0 |
        0, 2 => -2 * Real.sqrt (bHat / hHat) | 0, _ => 1
    | 1, 0 => -2 * bHat | 1, 1 => 0 | 1, 2 => 0 | 1, _ => 2
    | 2, 0 => -2 * uHat | 2, 1 => 4 | 2, 2 => 0 | 2, _ => -2 * (uHat / bHat)
    | _, 0 => bHat - 2 * vHat * Real.sqrt (bHat / hHat) | _, 1 => 0 |
        _, 2 => 2 * Real.sqrt (bHat / hHat) | _, _ => 1

theorem trswR1D_def (hHat uHat vHat bHat : ℝ) :
    trswR1D hHat uHat vHat bHat =
      (1 / bHat : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => 1                               | 0, 1 => -1    | 0, 2 => 0    | 0, _ => 1
        | 1, 0 => uHat                            | 1, 1 => 0     | 1, 2 => bHat | 1, _ => uHat
        | 2, 0 => vHat - Real.sqrt (bHat * hHat)  | 2, 1 => -vHat | 2, 2 => 0    |
            2, _ => vHat + Real.sqrt (bHat * hHat)
        | _, 0 => bHat                            | _, 1 => bHat  | _, 2 => 0    | _, _ => bHat :=
  rfl

theorem trswRInv1D_def (hHat uHat vHat bHat : ℝ) :
    trswRInv1D hHat uHat vHat bHat =
      (1 / 4 : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => bHat + 2 * vHat * Real.sqrt (bHat / hHat) | 0, 1 => 0 |
            0, 2 => -2 * Real.sqrt (bHat / hHat) | 0, _ => 1
        | 1, 0 => -2 * bHat | 1, 1 => 0 | 1, 2 => 0 | 1, _ => 2
        | 2, 0 => -2 * uHat | 2, 1 => 4 | 2, 2 => 0 | 2, _ => -2 * (uHat / bHat)
        | _, 0 => bHat - 2 * vHat * Real.sqrt (bHat / hHat) | _, 1 => 0 |
            _, 2 => 2 * Real.sqrt (bHat / hHat) | _, _ => 1 := rfl

/-- Ordered meridional ($y$-direction) eigenvalue vector
$(\hat v - \sqrt{\hat b \hat h},\, \hat v,\, \hat v,\, \hat v + \sqrt{\hat b \hat h})^\top$. -/
noncomputable def trswEigenvaluesY (hHat vHat bHat : ℝ) : Fin 4 → ℝ :=
  ![vHat - Real.sqrt (bHat * hHat), vHat, vHat, vHat + Real.sqrt (bHat * hHat)]

theorem trswEigenvaluesY_def (hHat vHat bHat : ℝ) :
    trswEigenvaluesY hHat vHat bHat =
      ![vHat - Real.sqrt (bHat * hHat), vHat, vHat, vHat + Real.sqrt (bHat * hHat)] := rfl

/-- Left-inverse identity $R^{-1}_{k+1/2} R_{k+1/2} = I_4$ for all $\hat h > 0$ and $\hat b > 0$. -/
theorem trswRInv1D_mul_trswR1D {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat : ℝ) :
    trswRInv1D hHat uHat vHat bHat * trswR1D hHat uHat vHat bHat = 1 := by
  have hsc : Real.sqrt (bHat * hHat⁻¹) * Real.sqrt (bHat * hHat) = bHat := by
    simpa only [div_eq_mul_inv] using sqrt_div_mul_sqrt_mul hh hb
  have hcs : Real.sqrt (bHat * hHat) * Real.sqrt (bHat * hHat⁻¹) = bHat := by
    rw [mul_comm]; exact hsc
  apply smul_right_injective (Matrix (Fin 4) (Fin 4) ℝ) (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
    hb.ne')
  dsimp only
  have hscale : 4 * bHat * (1 / 4 : ℝ) * (1 / bHat) = 1 := by field_simp [hb.ne']
  rw [trswRInv1D_def, trswR1D_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    hscale, one_smul]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hb.ne'] <;> ring_nf <;> linarith [hsc, hcs]

/-- Right-inverse identity $R_{k+1/2} R^{-1}_{k+1/2} = I_4$ for all $\hat h > 0$ and
$\hat b > 0$. -/
theorem trswR1D_mul_trswRInv1D {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat : ℝ) :
    trswR1D hHat uHat vHat bHat * trswRInv1D hHat uHat vHat bHat = 1 :=
  mul_eq_one_comm.mp (trswRInv1D_mul_trswR1D hh hb uHat vHat)

/-- Right-eigenvector identity $\widehat{\mathcal{A}}_{k+1/2} R_{k+1/2} = R_{k+1/2}
\mathrm{diag}(\hat v - \sqrt{\hat b \hat h},\, \hat v,\, \hat v,\,
\hat v + \sqrt{\hat b \hat h})$ for $\hat h \ge 0$ and $\hat b \ge 0$. -/
theorem trswMatrixC1_mul_trswR1D {hHat bHat : ℝ} (hh : 0 ≤ hHat) (hb : 0 ≤ bHat)
    (uHat vHat : ℝ) :
    trswMatrixC1 hHat uHat vHat bHat * trswR1D hHat uHat vHat bHat =
      trswR1D hHat uHat vHat bHat *
        Matrix.diagonal ![vHat - Real.sqrt (bHat * hHat), vHat, vHat,
          vHat + Real.sqrt (bHat * hHat)] := by
  have hcsq : Real.sqrt (bHat * hHat) ^ 2 = bHat * hHat := Real.sq_sqrt (mul_nonneg hb hh)
  rw [trswR1D_def, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [trswMatrixC1_def] <;> ring_nf <;> linarith [hcsq]

/-- Exact spectral diagonalization of `trswMatrixC1` by `trswR1D` and `trswRInv1D` for all
$\hat h > 0$ and $\hat b > 0$. -/
theorem trswRInv1D_mul_trswMatrixC1_mul_trswR1D {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat : ℝ) :
    trswRInv1D hHat uHat vHat bHat * trswMatrixC1 hHat uHat vHat bHat *
        trswR1D hHat uHat vHat bHat =
      Matrix.diagonal ![vHat - Real.sqrt (bHat * hHat), vHat, vHat,
        vHat + Real.sqrt (bHat * hHat)] := by
  rw [Matrix.mul_assoc, trswMatrixC1_mul_trswR1D hh.le hb.le uHat vHat, ← Matrix.mul_assoc,
    trswRInv1D_mul_trswR1D hh hb uHat vHat, Matrix.one_mul]

/-- Determinant of `trswMatrixC1 h u v b` equals $v^2 (v^2 - b h)$ when $h, b > 0$. -/
theorem det_trswMatrixC1 {h b : ℝ} (hh : 0 < h) (hb : 0 < b) (u v : ℝ) :
    (trswMatrixC1 h u v b).det = v ^ 2 * (v ^ 2 - b * h) := by
  have hdiag := congrArg Matrix.det (trswRInv1D_mul_trswMatrixC1_mul_trswR1D hh hb u v)
  have hinv := congrArg Matrix.det (trswRInv1D_mul_trswR1D hh hb u v)
  rw [Matrix.det_mul, Matrix.det_one] at hinv
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hinv, one_mul, Matrix.det_diagonal,
    Fin.prod_univ_four] at hdiag
  have hcsq : Real.sqrt (b * h) ^ 2 = b * h := Real.sq_sqrt (mul_nonneg hb.le hh.le)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hdiag
  rw [hdiag]; ring_nf; rw [hcsq]; ring

/-- Strict separation of the left-going acoustic-gravity wave speed
$\hat v - \sqrt{\hat b \hat h} < \hat v$ whenever $\hat h > 0$ and $\hat b > 0$. -/
theorem trsw_waveSpeed_lt_left_1D {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat) (vHat : ℝ) :
    vHat - Real.sqrt (bHat * hHat) < vHat :=
  sub_lt_self vHat (Real.sqrt_pos.mpr (mul_pos hb hh))

/-- Strict separation of the right-going acoustic-gravity wave speed
$\hat v < \hat v + \sqrt{\hat b \hat h}$ whenever $\hat h > 0$ and $\hat b > 0$. -/
theorem trsw_waveSpeed_lt_right_1D {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat) (vHat : ℝ) :
    vHat < vHat + Real.sqrt (bHat * hHat) :=
  lt_add_of_pos_right vHat (Real.sqrt_pos.mpr (mul_pos hb hh))

end AppendixB1OneDimEigensystem

/-! ### 4. Appendix B.2: 2-D ($x$-Direction) Jacobian `(B.2)`, Repaired Inverse & Erratum #4 -/

section AppendixB2TwoDimEigensystemAndErratum

/-- Zonal ($x$-direction) 2-D TRSW system Jacobian matrix $\mathcal{A}^{\bm{F}}(\bm{U}) =
\frac{\partial \bm{F}}{\partial \bm{U}} - B$ (with $B \equiv 0$) in primitive variables
$(h, u, v, b)$. -/
noncomputable def trswMatrixD2 (h u v b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 0                 | 0, 1 => 1     | 0, 2 => 0 | 0, _ => 0
    | 1, 0 => b * h / 2 - u ^ 2 | 1, 1 => 2 * u | 1, 2 => 0 | 1, _ => h / 2
    | 2, 0 => -(u * v)          | 2, 1 => v     | 2, 2 => u | 2, _ => 0
    | _, 0 => -(b * u)          | _, 1 => b     | _, 2 => 0 | _, _ => u

theorem trswMatrixD2_def (h u v b : ℝ) :
    trswMatrixD2 h u v b = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 0                 | 0, 1 => 1     | 0, 2 => 0 | 0, _ => 0
      | 1, 0 => b * h / 2 - u ^ 2 | 1, 1 => 2 * u | 1, 2 => 0 | 1, _ => h / 2
      | 2, 0 => -(u * v)          | 2, 1 => v     | 2, 2 => u | 2, _ => 0
      | _, 0 => -(b * u)          | _, 1 => b     | _, 2 => 0 | _, _ => u := rfl

@[simp] theorem trace_trswMatrixD2 (h u v b : ℝ) : (trswMatrixD2 h u v b).trace = 4 * u := by
  simp [Matrix.trace, Fin.sum_univ_four, trswMatrixD2_def]; ring

/-- Genuine Fréchet derivative of `trswFluxX` at every conservative state $\bm{U} \in \mathbb{R}^4$
with $U_0 \ne 0$. -/
theorem hasFDerivAt_trswFluxX {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt trswFluxX
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (trswMatrixD2 (trswDepth U) (trswVelX U) (trswVelY U) (trswBuoyancy U)))) U := by
  refine hasFDerivAt_matrix_of_coord fun i ↦ ?_
  fin_cases i
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 4)).hasFDerivAt.congr_fderiv
      (by ext w; simp [trswMatrixD2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
  · have hfg : (fun V : Fin 4 → ℝ ↦ trswFluxX V 1) =
        fun V ↦ (V 1 * V 1) / V 0 + ((1 / 2 : ℝ) * V 0) * V 3 := by
      ext V; simp [sq, mul_assoc]
    change HasFDerivAt (fun V ↦ trswFluxX V 1) _ U
    rw [hfg]
    exact ((hasFDerivAt_coord_mul_div (1 : Fin 4) 1 0 hU).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 4)).hasFDerivAt.const_mul
        (1 / 2 : ℝ)).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (3 : Fin 4)).hasFDerivAt)).congr_fderiv
      (by
        ext w
        simp [trswMatrixD2_def, trswDepth_def, trswVelX_def, trswBuoyancy_def, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four]
        field_simp [hU]; ring)
  · exact (hasFDerivAt_coord_mul_div (1 : Fin 4) 2 0 hU).congr_fderiv (by
      ext w
      simp [trswMatrixD2_def, trswVelX_def, trswVelY_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
      field_simp [hU]; ring)
  · exact (hasFDerivAt_coord_mul_div (1 : Fin 4) 3 0 hU).congr_fderiv (by
      ext w
      simp [trswMatrixD2_def, trswVelX_def, trswBuoyancy_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
      field_simp [hU]; ring)

/-- Coordinate Fréchet Jacobian of `trswFluxX` at every $\bm{U} \in \mathbb{R}^4$ with
$U_0 \ne 0$. -/
theorem jacobianMatrix_trswFluxX {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    NumericalAnalysis.jacobianMatrix trswFluxX U =
      trswMatrixD2 (trswDepth U) (trswVelX U) (trswVelY U) (trswBuoyancy U) := by
  rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt (hasFDerivAt_trswFluxX hU)]
  exact LinearMap.toMatrix'_toLin' _

/-- Nonconservative system matrix `nonconsMatrix trswFluxX 0 U` equals `trswMatrixD2` in primitive
variables for every $\bm{U} \in \mathbb{R}^4$ with $U_0 \ne 0$. -/
theorem nonconsMatrix_trswFluxX {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    nonconsMatrix trswFluxX 0 U =
      trswMatrixD2 (trswDepth U) (trswVelX U) (trswVelY U) (trswBuoyancy U) := by
  rw [nonconsMatrix_zero_right, jacobianMatrix_trswFluxX hU]

theorem IsAdmissibleTRSW.nonconsMatrix_trswFluxX {U : Fin 4 → ℝ} (hU : IsAdmissibleTRSW U) :
    nonconsMatrix trswFluxX 0 U =
      trswMatrixD2 (trswDepth U) (trswVelX U) (trswVelY U) (trswBuoyancy U) :=
  Papers.arxiv_2405_01929.nonconsMatrix_trswFluxX hU.depth_ne_zero

theorem nonconsMatrix_trswFluxX_trswState {h : ℝ} (hh : h ≠ 0) (u v b : ℝ) :
    nonconsMatrix trswFluxX 0 (trswState h u v b) = trswMatrixD2 h u v b := by
  rw [nonconsMatrix_trswFluxX (by simpa using hh)]; simp [hh]

/-- 2-D zonal ($x$-direction) interface average conservative state
$\widehat{\bm{U}}_{j+1/2,k}$. -/
noncomputable def trswAvg2DX (Ubar : ℤ → ℤ → Fin 4 → ℝ) (j k : ℤ) : Fin 4 → ℝ :=
  trswState (trswAvgDepth (Ubar j k) (Ubar (j + 1) k)) (trswAvgVelX (Ubar j k) (Ubar (j + 1) k))
    (trswAvgVelY (Ubar j k) (Ubar (j + 1) k)) (trswAvgBuoyancy (Ubar j k) (Ubar (j + 1) k))

theorem trswAvg2DX_def (Ubar : ℤ → ℤ → Fin 4 → ℝ) (j k : ℤ) :
    trswAvg2DX Ubar j k =
      trswState (trswAvgDepth (Ubar j k) (Ubar (j + 1) k))
        (trswAvgVelX (Ubar j k) (Ubar (j + 1) k)) (trswAvgVelY (Ubar j k) (Ubar (j + 1) k))
        (trswAvgBuoyancy (Ubar j k) (Ubar (j + 1) k)) := rfl

theorem IsAdmissibleTRSW.trswAvg2DX {Ubar : ℤ → ℤ → Fin 4 → ℝ} {j k : ℤ}
    (hj : IsAdmissibleTRSW (Ubar j k)) (hj1 : IsAdmissibleTRSW (Ubar (j + 1) k)) :
    IsAdmissibleTRSW (trswAvg2DX Ubar j k) := by
  rw [trswAvg2DX_def, isAdmissibleTRSW_trswState_iff]; exact hj.avg_depth_and_buoyancy_pos hj1

theorem nonconsMatrix_trswFluxX_trswAvg2DX {Ubar : ℤ → ℤ → Fin 4 → ℝ} {j k : ℤ}
    (hh : trswAvgDepth (Ubar j k) (Ubar (j + 1) k) ≠ 0) :
    nonconsMatrix trswFluxX 0 (trswAvg2DX Ubar j k) =
      trswMatrixD2 (trswAvgDepth (Ubar j k) (Ubar (j + 1) k))
        (trswAvgVelX (Ubar j k) (Ubar (j + 1) k)) (trswAvgVelY (Ubar j k) (Ubar (j + 1) k))
        (trswAvgBuoyancy (Ubar j k) (Ubar (j + 1) k)) := by
  rw [trswAvg2DX_def, nonconsMatrix_trswFluxX_trswState hh]

/-- Right-eigenvector matrix $R_{j+1/2,k}$ of $\widehat{\mathcal{A}}^{\bm{F}}_{j+1/2,k}$ for the
2-D ($x$-direction) TRSW equations. -/
noncomputable def trswR2DX (hHat uHat vHat bHat : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / bHat : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1                               | 0, 1 => -1    | 0, 2 => 0    | 0, _ => 1
    | 1, 0 => uHat - Real.sqrt (bHat * hHat)  | 1, 1 => -uHat | 1, 2 => 0    |
        1, _ => uHat + Real.sqrt (bHat * hHat)
    | 2, 0 => vHat                            | 2, 1 => 0     | 2, 2 => bHat | 2, _ => vHat
    | _, 0 => bHat                            | _, 1 => bHat  | _, 2 => 0    | _, _ => bHat

/-- Repaired inverse right-eigenvector matrix $R^{-1}_{j+1/2,k}$ for the 2-D ($x$-direction) TRSW
equations, placing $-2\sqrt{\hat b / \hat h}$ in row 0, column 1 and $0$ in row 0, column 2. -/
noncomputable def trswRInv2DX (hHat uHat vHat bHat : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => bHat + 2 * uHat * Real.sqrt (bHat / hHat) |
        0, 1 => -2 * Real.sqrt (bHat / hHat) | 0, 2 => 0 | 0, _ => 1
    | 1, 0 => -2 * bHat | 1, 1 => 0 | 1, 2 => 0 | 1, _ => 2
    | 2, 0 => -2 * vHat | 2, 1 => 0 | 2, 2 => 4 | 2, _ => -2 * (vHat / bHat)
    | _, 0 => bHat - 2 * uHat * Real.sqrt (bHat / hHat) |
        _, 1 => 2 * Real.sqrt (bHat / hHat) | _, 2 => 0 | _, _ => 1

/-- Verbatim printed candidate matrix for $R^{-1}_{j+1/2,k}$ in the 2-D ($x$-direction) TRSW
equations, with $0$ in row 0, column 1 and $-2\sqrt{\hat b / \hat h}$ in row 0, column 2. -/
noncomputable def trswRInv2DXPrinted (hHat uHat vHat bHat : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => bHat + 2 * uHat * Real.sqrt (bHat / hHat) | 0, 1 => 0 |
        0, 2 => -2 * Real.sqrt (bHat / hHat) | 0, _ => 1
    | 1, 0 => -2 * bHat | 1, 1 => 0 | 1, 2 => 0 | 1, _ => 2
    | 2, 0 => -2 * vHat | 2, 1 => 0 | 2, 2 => 4 | 2, _ => -2 * (vHat / bHat)
    | _, 0 => bHat - 2 * uHat * Real.sqrt (bHat / hHat) |
        _, 1 => 2 * Real.sqrt (bHat / hHat) | _, 2 => 0 | _, _ => 1

theorem trswR2DX_def (hHat uHat vHat bHat : ℝ) :
    trswR2DX hHat uHat vHat bHat =
      (1 / bHat : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => 1                               | 0, 1 => -1    | 0, 2 => 0    | 0, _ => 1
        | 1, 0 => uHat - Real.sqrt (bHat * hHat)  | 1, 1 => -uHat | 1, 2 => 0    |
            1, _ => uHat + Real.sqrt (bHat * hHat)
        | 2, 0 => vHat                            | 2, 1 => 0     | 2, 2 => bHat | 2, _ => vHat
        | _, 0 => bHat                            | _, 1 => bHat  | _, 2 => 0    | _, _ => bHat :=
  rfl

theorem trswRInv2DX_def (hHat uHat vHat bHat : ℝ) :
    trswRInv2DX hHat uHat vHat bHat =
      (1 / 4 : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => bHat + 2 * uHat * Real.sqrt (bHat / hHat) |
            0, 1 => -2 * Real.sqrt (bHat / hHat) | 0, 2 => 0 | 0, _ => 1
        | 1, 0 => -2 * bHat | 1, 1 => 0 | 1, 2 => 0 | 1, _ => 2
        | 2, 0 => -2 * vHat | 2, 1 => 0 | 2, 2 => 4 | 2, _ => -2 * (vHat / bHat)
        | _, 0 => bHat - 2 * uHat * Real.sqrt (bHat / hHat) |
            _, 1 => 2 * Real.sqrt (bHat / hHat) | _, 2 => 0 | _, _ => 1 := rfl

theorem trswRInv2DXPrinted_def (hHat uHat vHat bHat : ℝ) :
    trswRInv2DXPrinted hHat uHat vHat bHat =
      (1 / 4 : ℝ) • Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => bHat + 2 * uHat * Real.sqrt (bHat / hHat) | 0, 1 => 0 |
            0, 2 => -2 * Real.sqrt (bHat / hHat) | 0, _ => 1
        | 1, 0 => -2 * bHat | 1, 1 => 0 | 1, 2 => 0 | 1, _ => 2
        | 2, 0 => -2 * vHat | 2, 1 => 0 | 2, 2 => 4 | 2, _ => -2 * (vHat / bHat)
        | _, 0 => bHat - 2 * uHat * Real.sqrt (bHat / hHat) |
            _, 1 => 2 * Real.sqrt (bHat / hHat) | _, 2 => 0 | _, _ => 1 := rfl

/-- Ordered zonal ($x$-direction) eigenvalue vector
$(\hat u - \sqrt{\hat b \hat h},\, \hat u,\, \hat u,\, \hat u + \sqrt{\hat b \hat h})^\top$. -/
noncomputable def trswEigenvaluesX (hHat uHat bHat : ℝ) : Fin 4 → ℝ :=
  ![uHat - Real.sqrt (bHat * hHat), uHat, uHat, uHat + Real.sqrt (bHat * hHat)]

theorem trswEigenvaluesX_def (hHat uHat bHat : ℝ) :
    trswEigenvaluesX hHat uHat bHat =
      ![uHat - Real.sqrt (bHat * hHat), uHat, uHat, uHat + Real.sqrt (bHat * hHat)] := rfl

/-- Left-inverse identity $R^{-1}_{j+1/2,k} R_{j+1/2,k} = I_4$ for the repaired matrix
`trswRInv2DX` whenever $\hat h > 0$ and $\hat b > 0$. -/
theorem trswRInv2DX_mul_trswR2DX {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat : ℝ) :
    trswRInv2DX hHat uHat vHat bHat * trswR2DX hHat uHat vHat bHat = 1 := by
  have hsc : Real.sqrt (bHat * hHat⁻¹) * Real.sqrt (bHat * hHat) = bHat := by
    simpa only [div_eq_mul_inv] using sqrt_div_mul_sqrt_mul hh hb
  have hcs : Real.sqrt (bHat * hHat) * Real.sqrt (bHat * hHat⁻¹) = bHat := by
    rw [mul_comm]; exact hsc
  apply smul_right_injective (Matrix (Fin 4) (Fin 4) ℝ) (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
    hb.ne')
  dsimp only
  have hscale : 4 * bHat * (1 / 4 : ℝ) * (1 / bHat) = 1 := by field_simp [hb.ne']
  rw [trswRInv2DX_def, trswR2DX_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    hscale, one_smul]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hb.ne'] <;> ring_nf <;> linarith [hsc, hcs]

/-- Right-inverse identity $R_{j+1/2,k} R^{-1}_{j+1/2,k} = I_4$ for the repaired matrix
`trswRInv2DX` whenever $\hat h > 0$ and $\hat b > 0$. -/
theorem trswR2DX_mul_trswRInv2DX {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat : ℝ) :
    trswR2DX hHat uHat vHat bHat * trswRInv2DX hHat uHat vHat bHat = 1 :=
  mul_eq_one_comm.mp (trswRInv2DX_mul_trswR2DX hh hb uHat vHat)

/-- Right-eigenvector identity $\widehat{\mathcal{A}}^{\bm{F}}_{j+1/2,k} R_{j+1/2,k} =
R_{j+1/2,k} \mathrm{diag}(\hat u - \sqrt{\hat b \hat h},\, \hat u,\, \hat u,\,
\hat u + \sqrt{\hat b \hat h})$ for $\hat h \ge 0$ and $\hat b \ge 0$. -/
theorem trswMatrixD2_mul_trswR2DX {hHat bHat : ℝ} (hh : 0 ≤ hHat) (hb : 0 ≤ bHat)
    (uHat vHat : ℝ) :
    trswMatrixD2 hHat uHat vHat bHat * trswR2DX hHat uHat vHat bHat =
      trswR2DX hHat uHat vHat bHat *
        Matrix.diagonal ![uHat - Real.sqrt (bHat * hHat), uHat, uHat,
          uHat + Real.sqrt (bHat * hHat)] := by
  have hcsq : Real.sqrt (bHat * hHat) ^ 2 = bHat * hHat := Real.sq_sqrt (mul_nonneg hb hh)
  rw [trswR2DX_def, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [trswMatrixD2_def] <;> ring_nf <;> linarith [hcsq]

/-- Exact spectral diagonalization of `trswMatrixD2` by `trswR2DX` and the repaired inverse
`trswRInv2DX` for all $\hat h > 0$ and $\hat b > 0$. -/
theorem trswRInv2DX_mul_trswMatrixD2_mul_trswR2DX {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat : ℝ) :
    trswRInv2DX hHat uHat vHat bHat * trswMatrixD2 hHat uHat vHat bHat *
        trswR2DX hHat uHat vHat bHat =
      Matrix.diagonal ![uHat - Real.sqrt (bHat * hHat), uHat, uHat,
        uHat + Real.sqrt (bHat * hHat)] := by
  rw [Matrix.mul_assoc, trswMatrixD2_mul_trswR2DX hh.le hb.le uHat vHat, ← Matrix.mul_assoc,
    trswRInv2DX_mul_trswR2DX hh hb uHat vHat, Matrix.one_mul]

/-- Determinant of `trswMatrixD2 h u v b` equals $u^2 (u^2 - b h)$ when $h, b > 0$. -/
theorem det_trswMatrixD2 {h b : ℝ} (hh : 0 < h) (hb : 0 < b) (u v : ℝ) :
    (trswMatrixD2 h u v b).det = u ^ 2 * (u ^ 2 - b * h) := by
  have hdiag := congrArg Matrix.det (trswRInv2DX_mul_trswMatrixD2_mul_trswR2DX hh hb u v)
  have hinv := congrArg Matrix.det (trswRInv2DX_mul_trswR2DX hh hb u v)
  rw [Matrix.det_mul, Matrix.det_one] at hinv
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hinv, one_mul, Matrix.det_diagonal,
    Fin.prod_univ_four] at hdiag
  have hcsq : Real.sqrt (b * h) ^ 2 = b * h := Real.sq_sqrt (mul_nonneg hb.le hh.le)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hdiag
  rw [hdiag]; ring_nf; rw [hcsq]; ring

theorem trsw_waveSpeed_lt_left_2DX {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat) (uHat : ℝ) :
    uHat - Real.sqrt (bHat * hHat) < uHat :=
  sub_lt_self uHat (Real.sqrt_pos.mpr (mul_pos hb hh))

theorem trsw_waveSpeed_lt_right_2DX {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat) (uHat : ℝ) :
    uHat < uHat + Real.sqrt (bHat * hHat) :=
  lt_add_of_pos_right uHat (Real.sqrt_pos.mpr (mul_pos hb hh))

/-- Explicit nonzero `(0, 2)` off-diagonal entry of `trswR2DX * trswRInv2DXPrinted`. -/
theorem trswR2DX_mul_trswRInv2DXPrinted_zero_two (hHat uHat vHat bHat : ℝ) :
    (trswR2DX hHat uHat vHat bHat * trswRInv2DXPrinted hHat uHat vHat bHat) 0 2 =
      -Real.sqrt (bHat / hHat) / (2 * bHat) := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [trswR2DX_def, trswRInv2DXPrinted_def]; ring

/-- Universal failure of the right-inverse relation for the printed matrix `trswRInv2DXPrinted`:
for every physically admissible state with $\hat h > 0$ and $\hat b > 0$,
`trswR2DX hHat uHat vHat bHat * trswRInv2DXPrinted hHat uHat vHat bHat ≠ 1`. -/
theorem trswR2DX_mul_trswRInv2DXPrinted_ne_one {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat : ℝ) :
    trswR2DX hHat uHat vHat bHat * trswRInv2DXPrinted hHat uHat vHat bHat ≠ 1 := by
  intro heq
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 2) heq
  rw [trswR2DX_mul_trswRInv2DXPrinted_zero_two] at h02
  have h102 : (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 2 = 0 := by simp
  rw [h102] at h02
  have hs : 0 < Real.sqrt (bHat / hHat) := Real.sqrt_pos.mpr (div_pos hb hh)
  have hneg : -Real.sqrt (bHat / hHat) / (2 * bHat) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hs) (by positivity)
  linarith

/-- Explicit nonzero `(0, 2)` off-diagonal entry of `trswRInv2DXPrinted * trswR2DX` when
$\hat b \ne 0$. -/
theorem trswRInv2DXPrinted_mul_trswR2DX_zero_two {bHat : ℝ} (hb : bHat ≠ 0)
    (hHat uHat vHat : ℝ) :
    (trswRInv2DXPrinted hHat uHat vHat bHat * trswR2DX hHat uHat vHat bHat) 0 2 =
      -Real.sqrt (bHat / hHat) / 2 := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp [trswRInv2DXPrinted_def, trswR2DX_def]; field_simp [hb]; ring

/-- Universal failure of the left-inverse relation for `trswRInv2DXPrinted` when $\hat h > 0$ and
$\hat b > 0$. -/
theorem trswRInv2DXPrinted_mul_trswR2DX_ne_one {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat : ℝ) :
    trswRInv2DXPrinted hHat uHat vHat bHat * trswR2DX hHat uHat vHat bHat ≠ 1 :=
  fun heq ↦ trswR2DX_mul_trswRInv2DXPrinted_ne_one hh hb uHat vHat (mul_eq_one_comm.mp heq)

/-- Off-diagonal `(0, 2)` entry of `trswRInv2DXPrinted * trswMatrixD2 * trswR2DX` for $\hat h \ge 0$
and $\hat b > 0$. -/
theorem trswRInv2DXPrinted_conj_zero_two {hHat bHat : ℝ} (hh : 0 ≤ hHat) (hb : 0 < bHat)
    (uHat vHat : ℝ) :
    (trswRInv2DXPrinted hHat uHat vHat bHat * trswMatrixD2 hHat uHat vHat bHat *
        trswR2DX hHat uHat vHat bHat) 0 2 = -(uHat * Real.sqrt (bHat / hHat)) / 2 := by
  rw [Matrix.mul_assoc, trswMatrixD2_mul_trswR2DX hh hb.le uHat vHat, ← Matrix.mul_assoc,
    Matrix.mul_diagonal]
  simp [trswRInv2DXPrinted_mul_trswR2DX_zero_two hb.ne']; ring

/-- Non-diagonality of `trswRInv2DXPrinted * trswMatrixD2 * trswR2DX` for every flowing physical
state ($\hat h > 0$, $\hat b > 0$, $\hat u \ne 0$) via its nonzero `(0, 2)` entry. -/
theorem trswRInv2DXPrinted_conj_ne_diagonal_of_velX_ne_zero {hHat bHat uHat : ℝ}
    (hh : 0 < hHat) (hb : 0 < bHat) (hu : uHat ≠ 0) (vHat : ℝ) (d : Fin 4 → ℝ) :
    trswRInv2DXPrinted hHat uHat vHat bHat * trswMatrixD2 hHat uHat vHat bHat *
      trswR2DX hHat uHat vHat bHat ≠ Matrix.diagonal d := by
  intro hd
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 2) hd
  rw [trswRInv2DXPrinted_conj_zero_two hh.le hb uHat vHat] at h02
  have hd02 : Matrix.diagonal d 0 2 = 0 := by simp
  rw [hd02] at h02
  have hs : Real.sqrt (bHat / hHat) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hb hh)).ne'
  exact mul_ne_zero hu hs (by linarith)

/-- Universal failure of spectral diagonalization to the true zonal eigenvalues for the printed
matrix `trswRInv2DXPrinted` across all $\hat h > 0$, $\hat b > 0$, and $(\hat u, \hat v)$. -/
theorem trswRInv2DXPrinted_conj_trswMatrixD2_ne_diagonal {hHat bHat : ℝ}
    (hh : 0 < hHat) (hb : 0 < bHat) (uHat vHat : ℝ) :
    trswRInv2DXPrinted hHat uHat vHat bHat * trswMatrixD2 hHat uHat vHat bHat *
        trswR2DX hHat uHat vHat bHat ≠
      Matrix.diagonal ![uHat - Real.sqrt (bHat * hHat), uHat, uHat,
        uHat + Real.sqrt (bHat * hHat)] := by
  by_cases hu : uHat ≠ 0
  · exact trswRInv2DXPrinted_conj_ne_diagonal_of_velX_ne_zero hh hb hu vHat _
  · push Not at hu; subst hu
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) heq
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 3) heq
    rw [Matrix.mul_assoc, trswMatrixD2_mul_trswR2DX hh.le hb.le 0 vHat, ← Matrix.mul_assoc]
      at h00 h03
    have hsame : (trswRInv2DXPrinted hHat 0 vHat bHat * trswR2DX hHat 0 vHat bHat) 0 0 =
        (trswRInv2DXPrinted hHat 0 vHat bHat * trswR2DX hHat 0 vHat bHat) 0 3 := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [trswRInv2DXPrinted_def, trswR2DX_def]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq,
      Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      zero_sub, zero_add] at h00 h03
    have hc : Real.sqrt (bHat * hHat) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hb hh)).ne'
    have hp03 : (trswRInv2DXPrinted hHat 0 vHat bHat * trswR2DX hHat 0 vHat bHat) 0 3 = 0 :=
      (mul_eq_zero.mp h03).resolve_right hc
    rw [hsame, hp03, zero_mul] at h00
    exact hc (neg_eq_zero.mp h00.symm)

/-- Concrete physical counterexample at $(\hat h, \hat u, \hat v, \hat b) = (1, 0, 0, 1)$:
`trswR2DX 1 0 0 1 * trswRInv2DXPrinted 1 0 0 1` has `(0, 2)` entry $-1/2 \ne 0$, and
`trswRInv2DXPrinted 1 0 0 1 * trswMatrixD2 1 0 0 1 * trswR2DX 1 0 0 1` has nonzero off-diagonal
`(0, 3)` entry $1/2 \ne 0$, so it is not diagonal (`≠ Matrix.diagonal d` for all `d`); at the
flowing state $(1, 1, 0, 1)$, its `(0, 2)` entry equals $-1/2 \ne 0$. -/
theorem trswRInv2DXPrinted_conj_example10_ne_diagonal :
    IsAdmissibleTRSW (trswState 1 0 0 1) ∧
    (trswR2DX 1 0 0 1 * trswRInv2DXPrinted 1 0 0 1) 0 2 = -1 / 2 ∧
    trswR2DX 1 0 0 1 * trswRInv2DXPrinted 1 0 0 1 ≠ 1 ∧
    (trswRInv2DXPrinted 1 0 0 1 * trswMatrixD2 1 0 0 1 * trswR2DX 1 0 0 1) 0 3 = 1 / 2 ∧
    (∀ d : Fin 4 → ℝ,
      trswRInv2DXPrinted 1 0 0 1 * trswMatrixD2 1 0 0 1 * trswR2DX 1 0 0 1 ≠
        Matrix.diagonal d) ∧
    (trswRInv2DXPrinted 1 1 0 1 * trswMatrixD2 1 1 0 1 * trswR2DX 1 1 0 1) 0 2 = -1 / 2 := by
  have h03 : (trswRInv2DXPrinted 1 0 0 1 * trswMatrixD2 1 0 0 1 * trswR2DX 1 0 0 1) 0 3 =
      1 / 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [Matrix.mul_apply, Fin.sum_univ_four, trswRInv2DXPrinted_def, trswMatrixD2_def,
      trswR2DX_def]
    norm_num
  refine ⟨by simp, ?_, trswR2DX_mul_trswRInv2DXPrinted_ne_one zero_lt_one zero_lt_one 0 0,
    h03, fun d hd ↦ ?_, ?_⟩
  · rw [trswR2DX_mul_trswRInv2DXPrinted_zero_two]; norm_num
  · have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 3) hd
    rw [h03] at h; simp at h
  · rw [trswRInv2DXPrinted_conj_zero_two zero_le_one zero_lt_one 1 0]; norm_num

end AppendixB2TwoDimEigensystemAndErratum

/-! ### 5. TRSW LCD-CU / PCCU Numerical Flux Consistency & Erratum Flux Consequence -/

section TRSWLCDFluxConsistency

/-- Consistency of the 1-D ($y$-direction) TRSW LCD-CU numerical flux on identical left and right
global fluxes and states whenever $\hat h > 0$, $\hat b > 0$, and $\varepsilon_0 \ge 0$. -/
theorem trsw_lcdCuFlux_1D_self {hHat bHat eps0 : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (heps : 0 ≤ eps0) (uHat vHat aMinus aPlus : ℝ) (lamMinus lamPlus G U : Fin 4 → ℝ) :
    lcdCuFlux (trswR1D hHat uHat vHat bHat) (trswRInv1D hHat uHat vHat bHat)
      (lcdDiagP eps0 aMinus aPlus lamMinus lamPlus) (lcdDiagM eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagQ eps0 aMinus aPlus lamMinus lamPlus) G G U U = G :=
  lcdCuFlux_lcdDiag_self (trswR1D_mul_trswRInv1D hh hb uHat vHat) heps aMinus aPlus
    lamMinus lamPlus G U

/-- Consistency of the 2-D ($x$-direction) TRSW LCD-CU numerical flux with the repaired inverse
`trswRInv2DX` whenever $\hat h > 0$, $\hat b > 0$, and $\varepsilon_0 \ge 0$. -/
theorem trsw_lcdCuFlux_2DX_self {hHat bHat eps0 : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (heps : 0 ≤ eps0) (uHat vHat aMinus aPlus : ℝ) (lamMinus lamPlus K U : Fin 4 → ℝ) :
    lcdCuFlux (trswR2DX hHat uHat vHat bHat) (trswRInv2DX hHat uHat vHat bHat)
      (lcdDiagP eps0 aMinus aPlus lamMinus lamPlus) (lcdDiagM eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagQ eps0 aMinus aPlus lamMinus lamPlus) K K U U = K :=
  lcdCuFlux_lcdDiag_self (trswR2DX_mul_trswRInv2DX hh hb uHat vHat) heps aMinus aPlus
    lamMinus lamPlus K U

/-- Scalar-speed PCCU reduction of the 1-D ($y$-direction) TRSW LCD-CU flux whenever $\hat h > 0$
and $\hat b > 0$. -/
theorem trsw_lcdCuFlux_1D_pccuDiag_eq_pccuFlux {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat eps0 aMinus aPlus : ℝ) (Gminus Gplus Uminus Uplus : Fin 4 → ℝ) :
    lcdCuFlux (trswR1D hHat uHat vHat bHat) (trswRInv1D hHat uHat vHat bHat)
      (pccuDiagP 4 eps0 aMinus aPlus) (pccuDiagM 4 eps0 aMinus aPlus)
      (pccuDiagQ 4 eps0 aMinus aPlus) Gminus Gplus Uminus Uplus =
    pccuFlux eps0 aMinus aPlus Gminus Gplus Uminus Uplus :=
  lcdCuFlux_pccuDiag_eq_pccuFlux (trswR1D_mul_trswRInv1D hh hb uHat vHat) eps0 aMinus aPlus
    Gminus Gplus Uminus Uplus

/-- Scalar-speed PCCU reduction of the 2-D ($x$-direction) TRSW LCD-CU flux with the repaired
inverse `trswRInv2DX` whenever $\hat h > 0$ and $\hat b > 0$. -/
theorem trsw_lcdCuFlux_2DX_pccuDiag_eq_pccuFlux {hHat bHat : ℝ} (hh : 0 < hHat) (hb : 0 < bHat)
    (uHat vHat eps0 aMinus aPlus : ℝ) (Kminus Kplus Uminus Uplus : Fin 4 → ℝ) :
    lcdCuFlux (trswR2DX hHat uHat vHat bHat) (trswRInv2DX hHat uHat vHat bHat)
      (pccuDiagP 4 eps0 aMinus aPlus) (pccuDiagM 4 eps0 aMinus aPlus)
      (pccuDiagQ 4 eps0 aMinus aPlus) Kminus Kplus Uminus Uplus =
    pccuFlux eps0 aMinus aPlus Kminus Kplus Uminus Uplus :=
  lcdCuFlux_pccuDiag_eq_pccuFlux (trswR2DX_mul_trswRInv2DX hh hb uHat vHat) eps0 aMinus aPlus
    Kminus Kplus Uminus Uplus

/-- Numerical inconsistency of `trswRInv2DXPrinted` on the uniform quiescent lake-at-rest state
$\bm{U}_0 = (1, 0, 0, 1)^\top$ with physical flux $\bm{F}(\bm{U}_0) = (0, 1/2, 0, 0)^\top$: even on
identical left and right states with scalar weights $P + M = I_4$, `lcdCuFlux` with
`trswRInv2DXPrinted` produces spurious mass flux $1/4 \ne 0$, whereas `trswRInv2DX` preserves
$\bm{F}(\bm{U}_0)$ exactly. -/
theorem trsw_lcdCuFlux_printed_inconsistent_example10 {eps0 : ℝ} (heps : 0 ≤ eps0)
    (aMinus aPlus : ℝ) :
    let U0 := trswState 1 0 0 1
    let F0 := trswFluxX U0
    lcdCuFlux (trswR2DX 1 0 0 1) (trswRInv2DXPrinted 1 0 0 1)
        (pccuDiagP 4 eps0 aMinus aPlus) (pccuDiagM 4 eps0 aMinus aPlus)
        (pccuDiagQ 4 eps0 aMinus aPlus) F0 F0 U0 U0 ≠ F0 ∧
      lcdCuFlux (trswR2DX 1 0 0 1) (trswRInv2DX 1 0 0 1)
        (pccuDiagP 4 eps0 aMinus aPlus) (pccuDiagM 4 eps0 aMinus aPlus)
        (pccuDiagQ 4 eps0 aMinus aPlus) F0 F0 U0 U0 = F0 := by
  dsimp only
  refine ⟨?_, lcdCuFlux_self (trswR2DX_mul_trswRInv2DX zero_lt_one zero_lt_one 0 0)
    (pccuDiagP_add_pccuDiagM 4 heps aMinus aPlus) _ _ _⟩
  intro heq
  rw [lcdCuFlux_def, sub_self, Matrix.mulVec_zero, add_zero, ← Matrix.add_mulVec,
    ← Matrix.add_mul, ← Matrix.mul_add, pccuDiagP_add_pccuDiagM 4 heps aMinus aPlus,
    Matrix.mul_one] at heq
  have h0 := congrFun heq 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
    trswR2DX_def, trswRInv2DXPrinted_def] at h0

end TRSWLCDFluxConsistency

end Papers.arxiv_2405_01929
