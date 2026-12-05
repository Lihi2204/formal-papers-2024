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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# $\gamma$-Based Compressible Multifluid Equations and LCD Eigensystems

Under standard Lean axioms, this module formalizes the one- and two-dimensional $\gamma$-based
stiffened-gas compressible multifluid equations (Section 5.1) and their local characteristic
decomposition (LCD) Jacobians, interface averages, eigenvector matrices, and exact spectral
diagonalizations (Appendix A) from Chu, Herty, and Kurganov, *Novel Local Characteristic
Decomposition Based Path-Conservative Central-Upwind Schemes* (`arXiv:2405.01929`).

## Main declarations

- **Section 5.1 — Stiffened-gas thermodynamics, $(\Gamma, \Pi)$ variables, and advection**:
  `multifluidCapGamma`, `multifluidCapPi`, `multifluidGammaOf`, `multifluidPiInfOf`,
  `multifluidRho1D`, `multifluidVel1D`, `multifluidPressure1D`, `multifluidSoundSpeed1D`,
  `multifluidState1D`, `multifluidRho2D`, `multifluidVelX2D`, `multifluidVelY2D`,
  `multifluidPressure2D`, `multifluidSoundSpeed2D`, `multifluidState2D`,
  `IsAdmissibleMultifluid1D`, `IsAdmissibleMultifluid2D`, `multifluidFlux1D`,
  `multifluidFluxX2D`, `multifluidFluxY2D`, `multifluidB1D`, `multifluidB2D`, `multifluidC2D`,
  `multifluidB1DPrinted`, `multifluidB2DPrinted`, `multifluidC2DPrinted`,
  `multifluidPressure1D_eq_eos`, `multifluidPressure2D_eq_eos`,
  `deriv_comp_species_add_flux_eq_zero_iff_advection`.
- **Appendix A.1 — 1-D Fréchet Jacobian, eigenvector diagonalization, and source discrepancies**:
  `multifluidMatrixA1`, `multifluidAvg1D`, `multifluidR1D`, `multifluidRInv1D`,
  `multifluidRInv1DPrinted`, `multifluidEigvals1D`, `nonconsMatrix_multifluidFlux1D_eq_of_sq`,
  `nonconsMatrix_multifluidFlux1D_eq_of_isAdmissible`, `multifluidR1D_mul_multifluidRInv1D`,
  `multifluidRInv1D_mul_multifluidR1D`,
  `multifluidRInv1D_mul_multifluidMatrixA1_mul_multifluidR1D`,
  `nonconsMatrix_multifluidFlux1D_printed_ne`, `multifluidR1D_mul_printed_ne`.
- **Appendix A.2 — 2-D Fréchet Jacobians, eigenvector diagonalizations, and source discrepancies**:
  `multifluidMatrixA21`, `multifluidSwapMatrix`, `multifluidMatrixAG2D`, `multifluidAvg2DX`,
  `multifluidR2DX`, `multifluidRInv2DX`, `multifluidRInv2DXPrinted`, `multifluidEigvals2DX`,
  `multifluidR2DY`, `multifluidRInv2DY`, `multifluidEigvals2DY`,
  `nonconsMatrix_multifluidFluxX2D_eq_of_sq`,
  `nonconsMatrix_multifluidFluxX2D_eq_of_isAdmissible`,
  `nonconsMatrix_multifluidFluxY2D_eq_of_isAdmissible`, `multifluidR2DX_mul_multifluidRInv2DX`,
  `multifluidRInv2DX_mul_multifluidR2DX`,
  `multifluidRInv2DX_mul_multifluidMatrixA21_mul_multifluidR2DX`,
  `multifluidRInv2DY_mul_multifluidMatrixAG2D_mul_multifluidR2DY`,
  `not_exists_left_inv_multifluidRInv2DXPrinted`.

## Source correspondence

- `CHK.tex`, Section 5.1 (lines 534–558, Eq. `\label{A2}`,
  Remark 5.2): `multifluidCapGamma`, `multifluidCapPi`, `multifluidGammaOf`, `multifluidPiInfOf`,
  `multifluidPressure1D_eq_eos`, `multifluidPressure2D_eq_eos`, `multifluidFlux1D`,
  `multifluidFluxX2D`, `multifluidFluxY2D`, `multifluidB1D`, `multifluidB2D`, `multifluidC2D`.
- `CHK.tex`, Appendix A.1 (`\label{appa}`, lines 965–1007, Eq.
  `\label{A1}`): `multifluidMatrixA1`, `multifluidAvg1D`, `multifluidR1D`, `multifluidRInv1D`,
  `nonconsMatrix_multifluidFlux1D_eq_of_isAdmissible`,
  `multifluidRInv1D_mul_multifluidMatrixA1_mul_multifluidR1D`.
- `CHK.tex`, Appendix A.2 (`\label{appa}`, lines 1009–1058, Eq.
  `\label{A21}`): `multifluidMatrixA21`, `multifluidMatrixAG2D`, `multifluidAvg2DX`,
  `multifluidR2DX`, `multifluidRInv2DX`, `multifluidR2DY`, `multifluidRInv2DY`,
  `nonconsMatrix_multifluidFluxX2D_eq_of_isAdmissible`,
  `nonconsMatrix_multifluidFluxY2D_eq_of_isAdmissible`,
  `multifluidRInv2DX_mul_multifluidMatrixA21_mul_multifluidR2DX`,
  `multifluidRInv2DY_mul_multifluidMatrixAG2D_mul_multifluidR2DY`.

## Formalization Notes

1. **Section 5.1 (lines 538–539, nonconservative matrices $B, C$)**: The source writes
   $B(\bm{U}) = \mathrm{diag}(0, 0, 0, 0, u, u)$ and $C(\bm{U}) = \mathrm{diag}(0, 0, 0, 0, v, v)$
   in `\label{1.2}`, where $B \bm{U}_x + C \bm{U}_y$ appears on the right-hand side; matching the
   material advection equations $\Gamma_t + u\Gamma_x + v\Gamma_y = 0$ and
   $\Pi_t + u\Pi_x + v\Pi_y = 0$ as well as the positive $+u$ diagonal entries of `\label{A1}`
   and `\label{A21}` requires $-u$ and $-v$ on the diagonal (`multifluidB1D`, `multifluidB2D`,
   `multifluidC2D`). Counterexample: `nonconsMatrix_multifluidFlux1D_printed_ne`.
2. **Appendix A.1 (line 1004, 1-D $R_\jph^{-1}$ entry `(4, 5)`)**: The source prints
   $-\frac{2\hat c^2}{\hat p}$ in row 4, column 5 (1-indexed) of $R_\jph^{-1}$
   (`multifluidRInv1DPrinted`); invertibility requires $+\frac{2\hat c^2}{\hat p}$
   (`multifluidRInv1D`). Counterexample: `multifluidR1D_mul_printed_ne`.
3. **Appendix A.2 (lines 1050–1056, 2-D $R_{\jph,k}^{-1}$ missing row)**: The printed
   $R_{\jph,k}^{-1}$ (`multifluidRInv2DXPrinted`) omits the fifth row
   $\frac{1}{2\hat c^2}(0, 0, 0, 0, 0, -2\hat c^2 / \hat p)$ and therefore has size $5 \times 6$;
   restoring this row yields the true two-sided inverse `multifluidRInv2DX`. Counterexample:
   `not_exists_left_inv_multifluidRInv2DXPrinted`.
4. **Appendix A.2 (line 1035, 2-D interface $y$-velocity)**: The source prints
   $v_{j,k} = \frac{(\overline{\rho u})_{j,k}}{\overline{\rho}_{j,k}}$ instead of
   $v_{j,k} = \frac{(\overline{\rho v})_{j,k}}{\overline{\rho}_{j,k}}$; `multifluidAvg2DX` uses
   `multifluidVelY2D` ($(\rho v)/\rho$).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2405_01929

/-! ### 1. Stiffened-Gas Thermodynamics, $(\Gamma, \Pi)$ Variables, and Mixture Advection -/

section StiffenedGasThermodynamics

/-- Conservative variable $\Gamma := \frac{1}{\gamma - 1}$ associated with the specific heat
ratio $\gamma$. -/
def multifluidCapGamma (γ : ℝ) : ℝ := 1 / (γ - 1)

/-- Conservative stiffness variable $\Pi := \frac{\gamma \pi_\infty}{\gamma - 1}$ associated with
specific heat ratio $\gamma$ and stiffness pressure $\pi_\infty$. -/
def multifluidCapPi (γ πInf : ℝ) : ℝ := γ * πInf / (γ - 1)

/-- Specific heat ratio $\gamma(\Gamma) := \frac{1}{\Gamma} + 1$ recovered from $\Gamma$. -/
def multifluidGammaOf (Γ : ℝ) : ℝ := 1 / Γ + 1

/-- Stiffness parameter $\pi_\infty(\Gamma, \Pi) := \frac{\Pi}{\Gamma + 1}$ recovered from
$(\Gamma, \Pi)$. -/
def multifluidPiInfOf (Γ piVal : ℝ) : ℝ := piVal / (Γ + 1)

@[grind =] theorem multifluidCapGamma_def (γ : ℝ) :
    multifluidCapGamma γ = 1 / (γ - 1) := rfl
@[grind =] theorem multifluidCapPi_def (γ πInf : ℝ) :
    multifluidCapPi γ πInf = γ * πInf / (γ - 1) := rfl
@[grind =] theorem multifluidGammaOf_def (Γ : ℝ) :
    multifluidGammaOf Γ = 1 / Γ + 1 := rfl
@[grind =] theorem multifluidPiInfOf_def (Γ piVal : ℝ) :
    multifluidPiInfOf Γ piVal = piVal / (Γ + 1) := rfl

@[simp, grind =] theorem multifluidCapPi_zero (γ : ℝ) : multifluidCapPi γ 0 = 0 := by
  simp [multifluidCapPi_def]

@[simp, grind =] theorem multifluidPiInfOf_zero (Γ : ℝ) : multifluidPiInfOf Γ 0 = 0 := by
  simp [multifluidPiInfOf_def]

/-- Positivity equivalence $0 < \Gamma(\gamma) \iff 1 < \gamma$. -/
theorem multifluidCapGamma_pos_iff (γ : ℝ) : 0 < multifluidCapGamma γ ↔ 1 < γ := by
  rw [multifluidCapGamma_def, one_div_pos, sub_pos]

/-- Positivity equivalence $1 < \gamma(\Gamma) \iff 0 < \Gamma$. -/
theorem one_lt_multifluidGammaOf_iff (Γ : ℝ) : 1 < multifluidGammaOf Γ ↔ 0 < Γ := by
  rw [multifluidGammaOf_def, lt_add_iff_pos_left, one_div_pos]

/-- Exact recovery $\gamma(\Gamma(\gamma)) = \gamma$ for all $\gamma \in \mathbb{R}$. -/
@[simp] theorem multifluidGammaOf_multifluidCapGamma (γ : ℝ) :
    multifluidGammaOf (multifluidCapGamma γ) = γ := by
  rw [multifluidGammaOf_def, multifluidCapGamma_def, one_div_one_div]; ring

/-- Exact recovery $\Gamma(\gamma(\Gamma)) = \Gamma$ for all $\Gamma \neq 0$. -/
@[simp] theorem multifluidCapGamma_multifluidGammaOf {Γ : ℝ} (hΓ : Γ ≠ 0) :
    multifluidCapGamma (multifluidGammaOf Γ) = Γ := by
  rw [multifluidCapGamma_def, multifluidGammaOf_def]; field_simp; ring

/-- Exact recovery $\pi_\infty(\Gamma(\gamma), \Pi(\gamma, \pi_\infty)) = \pi_\infty$ whenever
$\gamma \neq 0$ and $\gamma \neq 1$. -/
@[simp] theorem multifluidPiInfOf_multifluidCapPi {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1)
    (πInf : ℝ) :
    multifluidPiInfOf (multifluidCapGamma γ) (multifluidCapPi γ πInf) = πInf := by
  rw [multifluidPiInfOf_def, multifluidCapGamma_def, multifluidCapPi_def]
  have hsub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  field_simp [hγ0, hsub]; ring

/-- Exact recovery $\Pi(\gamma(\Gamma), \pi_\infty(\Gamma, \Pi)) = \Pi$ whenever $\Gamma \neq 0$
and $\Gamma + 1 \neq 0$. -/
@[simp] theorem multifluidCapPi_multifluidPiInfOf {Γ : ℝ} (hΓ0 : Γ ≠ 0) (hΓ1 : Γ + 1 ≠ 0)
    (piVal : ℝ) :
    multifluidCapPi (multifluidGammaOf Γ) (multifluidPiInfOf Γ piVal) = piVal := by
  rw [multifluidCapPi_def, multifluidGammaOf_def, multifluidPiInfOf_def]
  field_simp; ring

/-- Exact round-trip thermodynamic parameter recovery for $1 < \gamma$. -/
theorem multifluid_param_roundTrip_of_one_lt {γ : ℝ} (hγ : 1 < γ) (πInf : ℝ) :
    multifluidGammaOf (multifluidCapGamma γ) = γ ∧
      multifluidPiInfOf (multifluidCapGamma γ) (multifluidCapPi γ πInf) = πInf :=
  ⟨multifluidGammaOf_multifluidCapGamma γ,
    multifluidPiInfOf_multifluidCapPi (zero_lt_one.trans hγ).ne' hγ.ne' πInf⟩

/-- Exact round-trip thermodynamic parameter recovery for $0 < \Gamma$. -/
theorem multifluid_param_roundTrip_of_pos {Γ : ℝ} (hΓ : 0 < Γ) (piVal : ℝ) :
    multifluidCapGamma (multifluidGammaOf Γ) = Γ ∧
      multifluidCapPi (multifluidGammaOf Γ) (multifluidPiInfOf Γ piVal) = piVal :=
  ⟨multifluidCapGamma_multifluidGammaOf hΓ.ne',
    multifluidCapPi_multifluidPiInfOf hΓ.ne' (by linarith) piVal⟩

/-- 1-D density $\rho = U_0$. -/
def multifluidRho1D (U : Fin 5 → ℝ) : ℝ := U 0
/-- 1-D velocity $u = (\rho u) / \rho = U_1 / U_0$. -/
def multifluidVel1D (U : Fin 5 → ℝ) : ℝ := U 1 / U 0
/-- 1-D stiffened-gas pressure $p = \bigl(E - (\rho u)^2 / (2\rho) - \Pi\bigr) / \Gamma$. -/
def multifluidPressure1D (U : Fin 5 → ℝ) : ℝ := (U 2 - U 1 ^ 2 / (2 * U 0) - U 4) / U 3
/-- 1-D stiffened-gas sound speed $c = \sqrt{\gamma (p + \pi_\infty) / \rho}$. -/
def multifluidSoundSpeed1D (U : Fin 5 → ℝ) : ℝ :=
  Real.sqrt (multifluidGammaOf (U 3) * (multifluidPressure1D U +
    multifluidPiInfOf (U 3) (U 4)) / U 0)

theorem multifluidRho1D_def (U : Fin 5 → ℝ) : multifluidRho1D U = U 0 := rfl
theorem multifluidVel1D_def (U : Fin 5 → ℝ) : multifluidVel1D U = U 1 / U 0 := rfl
theorem multifluidPressure1D_def (U : Fin 5 → ℝ) :
    multifluidPressure1D U = (U 2 - U 1 ^ 2 / (2 * U 0) - U 4) / U 3 := rfl
theorem multifluidSoundSpeed1D_def (U : Fin 5 → ℝ) :
    multifluidSoundSpeed1D U = Real.sqrt (multifluidGammaOf (U 3) * (multifluidPressure1D U +
      multifluidPiInfOf (U 3) (U 4)) / U 0) := rfl

/-- Equivalence of `multifluidPressure1D` with the stiffened-gas equation of state `\label{A2}`
$p = (\gamma - 1)\bigl(E - \frac{\rho}{2} u^2\bigr) - \gamma \pi_\infty$. -/
theorem multifluidPressure1D_eq_eos {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) (hΓ0 : U 3 ≠ 0)
    (hΓ1 : U 3 + 1 ≠ 0) :
    multifluidPressure1D U =
      (multifluidGammaOf (U 3) - 1) * (U 2 - (U 0 / 2) * (multifluidVel1D U) ^ 2) -
        multifluidGammaOf (U 3) * multifluidPiInfOf (U 3) (U 4) := by
  rw [multifluidPressure1D_def, multifluidGammaOf_def, multifluidVel1D_def, multifluidPiInfOf_def]
  field_simp; ring

/-- At $\pi_\infty = 0$ ($\Pi = 0$), `multifluidPressure1D` reduces to the ideal-gas EOS
$p = (\gamma - 1)\bigl(E - \frac{\rho}{2} u^2\bigr)$. -/
theorem multifluidPressure1D_ideal {U : Fin 5 → ℝ} (hPiVal : U 4 = 0) (hΓ0 : U 3 ≠ 0) :
    multifluidPressure1D U =
      (multifluidGammaOf (U 3) - 1) * (U 2 - (U 0 / 2) * (multifluidVel1D U) ^ 2) := by
  by_cases hρ : U 0 = 0
  · simp [multifluidPressure1D_def, multifluidGammaOf_def, multifluidVel1D_def, hρ, hPiVal]
    ring
  · rw [multifluidPressure1D_def, multifluidGammaOf_def, multifluidVel1D_def, hPiVal]
    field_simp; ring

/-- Conservative 1-D state vector `![ρ, ρ * u, E, Γ, Π]` constructed from primitive variables
$(\rho, u, p, \gamma, \pi_\infty)$. -/
def multifluidState1D (ρ u p γ πInf : ℝ) : Fin 5 → ℝ :=
  ![ρ, ρ * u, (p + γ * πInf) / (γ - 1) + ρ * u ^ 2 / 2,
    multifluidCapGamma γ, multifluidCapPi γ πInf]

theorem multifluidState1D_def (ρ u p γ πInf : ℝ) :
    multifluidState1D ρ u p γ πInf =
      ![ρ, ρ * u, (p + γ * πInf) / (γ - 1) + ρ * u ^ 2 / 2,
        multifluidCapGamma γ, multifluidCapPi γ πInf] := rfl

@[simp, grind =] theorem multifluidState1D_zero (ρ u p γ πInf : ℝ) :
    multifluidState1D ρ u p γ πInf 0 = ρ := rfl
@[simp, grind =] theorem multifluidState1D_one (ρ u p γ πInf : ℝ) :
    multifluidState1D ρ u p γ πInf 1 = ρ * u := rfl
@[simp, grind =] theorem multifluidState1D_two (ρ u p γ πInf : ℝ) :
    multifluidState1D ρ u p γ πInf 2 = (p + γ * πInf) / (γ - 1) + ρ * u ^ 2 / 2 := rfl
@[simp, grind =] theorem multifluidState1D_three (ρ u p γ πInf : ℝ) :
    multifluidState1D ρ u p γ πInf 3 = multifluidCapGamma γ := rfl
@[simp, grind =] theorem multifluidState1D_four (ρ u p γ πInf : ℝ) :
    multifluidState1D ρ u p γ πInf 4 = multifluidCapPi γ πInf := rfl

@[simp] theorem multifluidRho1D_state1D (ρ u p γ πInf : ℝ) :
    multifluidRho1D (multifluidState1D ρ u p γ πInf) = ρ := rfl

@[simp] theorem multifluidVel1D_state1D {ρ : ℝ} (hρ : ρ ≠ 0) (u p γ πInf : ℝ) :
    multifluidVel1D (multifluidState1D ρ u p γ πInf) = u := by
  simp [multifluidVel1D_def, mul_div_cancel_left₀ u hρ]

@[simp] theorem multifluidPressure1D_state1D {γ : ℝ} (hγ : γ ≠ 1) (ρ u p πInf : ℝ) :
    multifluidPressure1D (multifluidState1D ρ u p γ πInf) = p := by
  have hsub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  simp only [multifluidPressure1D_def, multifluidState1D_two, multifluidState1D_one,
    multifluidState1D_zero, multifluidState1D_four, multifluidState1D_three,
    multifluidCapGamma_def, multifluidCapPi_def]
  by_cases hρ : ρ = 0
  · subst hρ; simp; field_simp; ring
  · field_simp; ring

@[simp] theorem multifluidSoundSpeed1D_state1D {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1)
    (ρ u p πInf : ℝ) :
    multifluidSoundSpeed1D (multifluidState1D ρ u p γ πInf) =
      Real.sqrt (γ * (p + πInf) / ρ) := by
  rw [multifluidSoundSpeed1D_def, multifluidState1D_three, multifluidState1D_four,
    multifluidState1D_zero, multifluidGammaOf_multifluidCapGamma γ,
    multifluidPiInfOf_multifluidCapPi hγ0 hγ1, multifluidPressure1D_state1D hγ1]

/-- Recovering a conservative 1-D state `U` from `multifluidState1D` applied to its extracted
primitive variables. -/
theorem multifluidState1D_prim {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) (hΓ0 : U 3 ≠ 0) (hΓ1 : U 3 + 1 ≠ 0) :
    multifluidState1D (multifluidRho1D U) (multifluidVel1D U) (multifluidPressure1D U)
      (multifluidGammaOf (U 3)) (multifluidPiInfOf (U 3) (U 4)) = U := by
  ext i; fin_cases i
  · rfl
  · simp [multifluidRho1D_def, multifluidVel1D_def, mul_div_cancel₀ _ hρ]
  · change (multifluidPressure1D U + multifluidGammaOf (U 3) * multifluidPiInfOf (U 3) (U 4)) /
        (multifluidGammaOf (U 3) - 1) +
        multifluidRho1D U * (multifluidVel1D U) ^ 2 / 2 = U 2
    simp only [multifluidPressure1D_def, multifluidGammaOf_def, multifluidPiInfOf_def,
      multifluidRho1D_def, multifluidVel1D_def]
    field_simp; ring
  · simp [multifluidCapGamma_multifluidGammaOf hΓ0]
  · simp [multifluidCapPi_multifluidPiInfOf hΓ0 hΓ1]

/-- 2-D density $\rho = U_0$. -/
def multifluidRho2D (U : Fin 6 → ℝ) : ℝ := U 0

/-- 2-D $x$-velocity $u = (\rho u) / \rho = U_1 / U_0$. -/
def multifluidVelX2D (U : Fin 6 → ℝ) : ℝ := U 1 / U 0

/-- 2-D $y$-velocity $v = (\rho v) / \rho = U_2 / U_0$. -/
def multifluidVelY2D (U : Fin 6 → ℝ) : ℝ := U 2 / U 0

/-- 2-D stiffened-gas pressure
$p = \bigl(E - ((\rho u)^2 + (\rho v)^2) / (2\rho) - \Pi\bigr) / \Gamma$. -/
def multifluidPressure2D (U : Fin 6 → ℝ) : ℝ :=
  (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0) - U 5) / U 4

/-- 2-D stiffened-gas sound speed $c = \sqrt{\gamma (p + \pi_\infty) / \rho}$. -/
noncomputable def multifluidSoundSpeed2D (U : Fin 6 → ℝ) : ℝ :=
  Real.sqrt (multifluidGammaOf (U 4) * (multifluidPressure2D U +
    multifluidPiInfOf (U 4) (U 5)) / U 0)

theorem multifluidRho2D_def (U : Fin 6 → ℝ) : multifluidRho2D U = U 0 := rfl
theorem multifluidVelX2D_def (U : Fin 6 → ℝ) : multifluidVelX2D U = U 1 / U 0 := rfl
theorem multifluidVelY2D_def (U : Fin 6 → ℝ) : multifluidVelY2D U = U 2 / U 0 := rfl
theorem multifluidPressure2D_def (U : Fin 6 → ℝ) :
    multifluidPressure2D U = (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0) - U 5) / U 4 := rfl
theorem multifluidSoundSpeed2D_def (U : Fin 6 → ℝ) :
    multifluidSoundSpeed2D U = Real.sqrt (multifluidGammaOf (U 4) * (multifluidPressure2D U +
      multifluidPiInfOf (U 4) (U 5)) / U 0) := rfl

/-- Equivalence of `multifluidPressure2D` with the stiffened-gas equation of state `\label{A2}`
$p = (\gamma - 1)\bigl(E - \frac{\rho}{2} (u^2 + v^2)\bigr) - \gamma \pi_\infty$. -/
theorem multifluidPressure2D_eq_eos {U : Fin 6 → ℝ} (hρ : U 0 ≠ 0) (hΓ0 : U 4 ≠ 0)
    (hΓ1 : U 4 + 1 ≠ 0) :
    multifluidPressure2D U =
      (multifluidGammaOf (U 4) - 1) *
        (U 3 - (U 0 / 2) * ((multifluidVelX2D U) ^ 2 + (multifluidVelY2D U) ^ 2)) -
        multifluidGammaOf (U 4) * multifluidPiInfOf (U 4) (U 5) := by
  rw [multifluidPressure2D_def, multifluidGammaOf_def, multifluidVelX2D_def, multifluidVelY2D_def,
    multifluidPiInfOf_def]
  field_simp; ring

/-- At $\pi_\infty = 0$ ($\Pi = 0$), `multifluidPressure2D` reduces to the ideal-gas EOS
$p = (\gamma - 1)\bigl(E - \frac{\rho}{2} (u^2 + v^2)\bigr)$. -/
theorem multifluidPressure2D_ideal {U : Fin 6 → ℝ} (hPiVal : U 5 = 0) (hΓ0 : U 4 ≠ 0) :
    multifluidPressure2D U =
      (multifluidGammaOf (U 4) - 1) *
        (U 3 - (U 0 / 2) * ((multifluidVelX2D U) ^ 2 + (multifluidVelY2D U) ^ 2)) := by
  by_cases hρ : U 0 = 0
  · simp [multifluidPressure2D_def, multifluidGammaOf_def, multifluidVelX2D_def,
      multifluidVelY2D_def, hρ, hPiVal]
    ring
  · rw [multifluidPressure2D_def, multifluidGammaOf_def, multifluidVelX2D_def, multifluidVelY2D_def,
      hPiVal]
    field_simp; ring

/-- Conservative 2-D state vector `![ρ, ρ * u, ρ * v, E, Γ, Π]` constructed from primitive
variables $(\rho, u, v, p, \gamma, \pi_\infty)$. -/
def multifluidState2D (ρ u v p γ πInf : ℝ) : Fin 6 → ℝ :=
  ![ρ, ρ * u, ρ * v, (p + γ * πInf) / (γ - 1) + ρ * (u ^ 2 + v ^ 2) / 2,
    multifluidCapGamma γ, multifluidCapPi γ πInf]

theorem multifluidState2D_def (ρ u v p γ πInf : ℝ) :
    multifluidState2D ρ u v p γ πInf =
      ![ρ, ρ * u, ρ * v, (p + γ * πInf) / (γ - 1) + ρ * (u ^ 2 + v ^ 2) / 2,
        multifluidCapGamma γ, multifluidCapPi γ πInf] := rfl

@[simp, grind =] theorem multifluidState2D_zero (ρ u v p γ πInf : ℝ) :
    multifluidState2D ρ u v p γ πInf 0 = ρ := rfl
@[simp, grind =] theorem multifluidState2D_one (ρ u v p γ πInf : ℝ) :
    multifluidState2D ρ u v p γ πInf 1 = ρ * u := rfl
@[simp, grind =] theorem multifluidState2D_two (ρ u v p γ πInf : ℝ) :
    multifluidState2D ρ u v p γ πInf 2 = ρ * v := rfl
@[simp, grind =] theorem multifluidState2D_three (ρ u v p γ πInf : ℝ) :
    multifluidState2D ρ u v p γ πInf 3 =
      (p + γ * πInf) / (γ - 1) + ρ * (u ^ 2 + v ^ 2) / 2 := rfl
@[simp, grind =] theorem multifluidState2D_four (ρ u v p γ πInf : ℝ) :
    multifluidState2D ρ u v p γ πInf 4 = multifluidCapGamma γ := rfl
@[simp, grind =] theorem multifluidState2D_five (ρ u v p γ πInf : ℝ) :
    multifluidState2D ρ u v p γ πInf 5 = multifluidCapPi γ πInf := rfl

@[simp] theorem multifluidRho2D_state2D (ρ u v p γ πInf : ℝ) :
    multifluidRho2D (multifluidState2D ρ u v p γ πInf) = ρ := rfl

@[simp] theorem multifluidVelX2D_state2D {ρ : ℝ} (hρ : ρ ≠ 0) (u v p γ πInf : ℝ) :
    multifluidVelX2D (multifluidState2D ρ u v p γ πInf) = u := by
  simp [multifluidVelX2D_def, mul_div_cancel_left₀ u hρ]

@[simp] theorem multifluidVelY2D_state2D {ρ : ℝ} (hρ : ρ ≠ 0) (u v p γ πInf : ℝ) :
    multifluidVelY2D (multifluidState2D ρ u v p γ πInf) = v := by
  simp [multifluidVelY2D_def, mul_div_cancel_left₀ v hρ]

@[simp] theorem multifluidPressure2D_state2D {γ : ℝ} (hγ : γ ≠ 1) (ρ u v p πInf : ℝ) :
    multifluidPressure2D (multifluidState2D ρ u v p γ πInf) = p := by
  have hsub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  simp only [multifluidPressure2D_def, multifluidState2D_three, multifluidState2D_one,
    multifluidState2D_two, multifluidState2D_zero, multifluidState2D_five, multifluidState2D_four,
    multifluidCapGamma_def, multifluidCapPi_def]
  by_cases hρ : ρ = 0
  · subst hρ; simp; field_simp; ring
  · field_simp; ring

@[simp] theorem multifluidSoundSpeed2D_state2D {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1)
    (ρ u v p πInf : ℝ) :
    multifluidSoundSpeed2D (multifluidState2D ρ u v p γ πInf) =
      Real.sqrt (γ * (p + πInf) / ρ) := by
  rw [multifluidSoundSpeed2D_def, multifluidState2D_four, multifluidState2D_five,
    multifluidState2D_zero, multifluidGammaOf_multifluidCapGamma γ,
    multifluidPiInfOf_multifluidCapPi hγ0 hγ1, multifluidPressure2D_state2D hγ1]

/-- Recovering a conservative 2-D state `U` from `multifluidState2D` applied to its extracted
primitive variables. -/
theorem multifluidState2D_prim {U : Fin 6 → ℝ} (hρ : U 0 ≠ 0) (hΓ0 : U 4 ≠ 0) (hΓ1 : U 4 + 1 ≠ 0) :
    multifluidState2D (multifluidRho2D U) (multifluidVelX2D U) (multifluidVelY2D U)
      (multifluidPressure2D U) (multifluidGammaOf (U 4)) (multifluidPiInfOf (U 4) (U 5)) = U := by
  ext i; fin_cases i
  · rfl
  · simp [multifluidRho2D_def, multifluidVelX2D_def, mul_div_cancel₀ _ hρ]
  · simp [multifluidRho2D_def, multifluidVelY2D_def, mul_div_cancel₀ _ hρ]
  · change (multifluidPressure2D U + multifluidGammaOf (U 4) * multifluidPiInfOf (U 4) (U 5)) /
        (multifluidGammaOf (U 4) - 1) +
        multifluidRho2D U * ((multifluidVelX2D U) ^ 2 + (multifluidVelY2D U) ^ 2) / 2 = U 3
    simp only [multifluidPressure2D_def, multifluidGammaOf_def, multifluidPiInfOf_def,
      multifluidRho2D_def, multifluidVelX2D_def, multifluidVelY2D_def]
    field_simp; ring
  · simp [multifluidCapGamma_multifluidGammaOf hΓ0]
  · simp [multifluidCapPi_multifluidPiInfOf hΓ0 hΓ1]

/-- Physical hyperbolicity and eigenvector-invertibility admissibility for 1-D multifluid states:
$\rho > 0$, $\Gamma > 0$ ($\gamma > 1$), $p + \pi_\infty > 0$, and $p \neq 0$. -/
def IsAdmissibleMultifluid1D (U : Fin 5 → ℝ) : Prop :=
  0 < U 0 ∧ 0 < U 3 ∧ 0 < multifluidPressure1D U + multifluidPiInfOf (U 3) (U 4) ∧
    multifluidPressure1D U ≠ 0

theorem isAdmissibleMultifluid1D_def (U : Fin 5 → ℝ) :
    IsAdmissibleMultifluid1D U =
      (0 < U 0 ∧ 0 < U 3 ∧ 0 < multifluidPressure1D U + multifluidPiInfOf (U 3) (U 4) ∧
        multifluidPressure1D U ≠ 0) := rfl

@[simp, grind =] theorem isAdmissibleMultifluid1D_iff {U : Fin 5 → ℝ} :
    IsAdmissibleMultifluid1D U ↔
      0 < U 0 ∧ 0 < U 3 ∧ 0 < multifluidPressure1D U + multifluidPiInfOf (U 3) (U 4) ∧
        multifluidPressure1D U ≠ 0 := Iff.rfl

theorem IsAdmissibleMultifluid1D.rho_pos {U : Fin 5 → ℝ} (h : IsAdmissibleMultifluid1D U) :
    0 < U 0 := h.1

theorem IsAdmissibleMultifluid1D.capGamma_pos {U : Fin 5 → ℝ} (h : IsAdmissibleMultifluid1D U) :
    0 < U 3 := h.2.1
theorem IsAdmissibleMultifluid1D.pressure_ne_zero {U : Fin 5 → ℝ}
    (h : IsAdmissibleMultifluid1D U) : multifluidPressure1D U ≠ 0 := h.2.2.2
theorem IsAdmissibleMultifluid1D.one_lt_gammaOf {U : Fin 5 → ℝ}
    (h : IsAdmissibleMultifluid1D U) : 1 < multifluidGammaOf (U 3) :=
  (one_lt_multifluidGammaOf_iff (U 3)).mpr h.capGamma_pos
theorem IsAdmissibleMultifluid1D.soundSpeed_pos {U : Fin 5 → ℝ}
    (h : IsAdmissibleMultifluid1D U) : 0 < multifluidSoundSpeed1D U := by
  rw [multifluidSoundSpeed1D_def, Real.sqrt_pos]
  exact div_pos (mul_pos (zero_lt_one.trans h.one_lt_gammaOf) h.2.2.1) h.rho_pos
theorem IsAdmissibleMultifluid1D.sq_soundSpeed {U : Fin 5 → ℝ}
    (h : IsAdmissibleMultifluid1D U) :
    (multifluidSoundSpeed1D U) ^ 2 =
      multifluidGammaOf (U 3) * (multifluidPressure1D U + multifluidPiInfOf (U 3) (U 4)) /
        U 0 := by
  rw [multifluidSoundSpeed1D_def, Real.sq_sqrt]
  exact (div_pos (mul_pos (zero_lt_one.trans h.one_lt_gammaOf) h.2.2.1) h.rho_pos).le

theorem isAdmissibleMultifluid1D_state1D {ρ u p γ πInf : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ)
    (hpInf : 0 < p + πInf) (hp : p ≠ 0) :
    IsAdmissibleMultifluid1D (multifluidState1D ρ u p γ πInf) := by
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  refine ⟨hρ, (multifluidCapGamma_pos_iff γ).mpr hγ, ?_, ?_⟩
  · simpa [multifluidPressure1D_state1D hγ.ne',
      multifluidPiInfOf_multifluidCapPi hγ0 hγ.ne'] using hpInf
  · simpa [multifluidPressure1D_state1D hγ.ne'] using hp

/-- Physical hyperbolicity and eigenvector-invertibility admissibility for 2-D multifluid states:
$\rho > 0$, $\Gamma > 0$ ($\gamma > 1$), $p + \pi_\infty > 0$, and $p \neq 0$. -/
def IsAdmissibleMultifluid2D (U : Fin 6 → ℝ) : Prop :=
  0 < U 0 ∧ 0 < U 4 ∧ 0 < multifluidPressure2D U + multifluidPiInfOf (U 4) (U 5) ∧
    multifluidPressure2D U ≠ 0

theorem isAdmissibleMultifluid2D_def (U : Fin 6 → ℝ) :
    IsAdmissibleMultifluid2D U =
      (0 < U 0 ∧ 0 < U 4 ∧ 0 < multifluidPressure2D U + multifluidPiInfOf (U 4) (U 5) ∧
        multifluidPressure2D U ≠ 0) := rfl
@[simp, grind =] theorem isAdmissibleMultifluid2D_iff {U : Fin 6 → ℝ} :
    IsAdmissibleMultifluid2D U ↔
      0 < U 0 ∧ 0 < U 4 ∧ 0 < multifluidPressure2D U + multifluidPiInfOf (U 4) (U 5) ∧
        multifluidPressure2D U ≠ 0 := Iff.rfl
theorem IsAdmissibleMultifluid2D.rho_pos {U : Fin 6 → ℝ} (h : IsAdmissibleMultifluid2D U) :
    0 < U 0 := h.1
theorem IsAdmissibleMultifluid2D.capGamma_pos {U : Fin 6 → ℝ} (h : IsAdmissibleMultifluid2D U) :
    0 < U 4 := h.2.1
theorem IsAdmissibleMultifluid2D.pressure_ne_zero {U : Fin 6 → ℝ}
    (h : IsAdmissibleMultifluid2D U) : multifluidPressure2D U ≠ 0 := h.2.2.2
theorem IsAdmissibleMultifluid2D.one_lt_gammaOf {U : Fin 6 → ℝ}
    (h : IsAdmissibleMultifluid2D U) : 1 < multifluidGammaOf (U 4) :=
  (one_lt_multifluidGammaOf_iff (U 4)).mpr h.capGamma_pos
theorem IsAdmissibleMultifluid2D.soundSpeed_pos {U : Fin 6 → ℝ}
    (h : IsAdmissibleMultifluid2D U) : 0 < multifluidSoundSpeed2D U := by
  rw [multifluidSoundSpeed2D_def, Real.sqrt_pos]
  exact div_pos (mul_pos (zero_lt_one.trans h.one_lt_gammaOf) h.2.2.1) h.rho_pos
theorem IsAdmissibleMultifluid2D.sq_soundSpeed {U : Fin 6 → ℝ}
    (h : IsAdmissibleMultifluid2D U) :
    (multifluidSoundSpeed2D U) ^ 2 =
      multifluidGammaOf (U 4) * (multifluidPressure2D U + multifluidPiInfOf (U 4) (U 5)) /
        U 0 := by
  rw [multifluidSoundSpeed2D_def, Real.sq_sqrt]
  exact (div_pos (mul_pos (zero_lt_one.trans h.one_lt_gammaOf) h.2.2.1) h.rho_pos).le

theorem isAdmissibleMultifluid2D_state2D {ρ u v p γ πInf : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ)
    (hpInf : 0 < p + πInf) (hp : p ≠ 0) :
    IsAdmissibleMultifluid2D (multifluidState2D ρ u v p γ πInf) := by
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  refine ⟨hρ, (multifluidCapGamma_pos_iff γ).mpr hγ, ?_, ?_⟩
  · simpa [multifluidPressure2D_state2D hγ.ne',
      multifluidPiInfOf_multifluidCapPi hγ0 hγ.ne'] using hpInf
  · simpa [multifluidPressure2D_state2D hγ.ne'] using hp

/-- Physical flux $\bm{F}(\bm{U}) = (\rho u, \rho u^2 + p, u(E + p), 0, 0)^\top$ for the 1-D
$\gamma$-based compressible multifluid system. -/
def multifluidFlux1D (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0 + multifluidPressure1D U,
    (U 1 / U 0) * (U 2 + multifluidPressure1D U), 0, 0]
/-- Physical $x$-flux $\bm{F}(\bm{U}) = (\rho u, \rho u^2 + p, \rho u v, u(E + p), 0, 0)^\top$
for the 2-D $\gamma$-based compressible multifluid system. -/
def multifluidFluxX2D (U : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0 + multifluidPressure2D U, U 1 * U 2 / U 0,
    (U 1 / U 0) * (U 3 + multifluidPressure2D U), 0, 0]
/-- Physical $y$-flux $\bm{G}(\bm{U}) = (\rho v, \rho u v, \rho v^2 + p, v(E + p), 0, 0)^\top$
for the 2-D $\gamma$-based compressible multifluid system. -/
def multifluidFluxY2D (U : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![U 2, U 1 * U 2 / U 0, U 2 ^ 2 / U 0 + multifluidPressure2D U,
    (U 2 / U 0) * (U 3 + multifluidPressure2D U), 0, 0]

theorem multifluidFlux1D_def (U : Fin 5 → ℝ) :
    multifluidFlux1D U =
      ![U 1, U 1 ^ 2 / U 0 + multifluidPressure1D U,
        (U 1 / U 0) * (U 2 + multifluidPressure1D U), 0, 0] := rfl
theorem multifluidFluxX2D_def (U : Fin 6 → ℝ) :
    multifluidFluxX2D U =
      ![U 1, U 1 ^ 2 / U 0 + multifluidPressure2D U, U 1 * U 2 / U 0,
        (U 1 / U 0) * (U 3 + multifluidPressure2D U), 0, 0] := rfl
theorem multifluidFluxY2D_def (U : Fin 6 → ℝ) :
    multifluidFluxY2D U =
      ![U 2, U 1 * U 2 / U 0, U 2 ^ 2 / U 0 + multifluidPressure2D U,
        (U 2 / U 0) * (U 3 + multifluidPressure2D U), 0, 0] := rfl

/-- Repaired 1-D nonconservative matrix $B(\bm{U}) = \mathrm{diag}(0, 0, 0, -u, -u)$ matching
$\Gamma_t + u\Gamma_x = 0$, $\Pi_t + u\Pi_x = 0$ on the right-hand side of `\label{1.1}` and
`\label{A1}`. -/
def multifluidB1D (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![0, 0, 0, -multifluidVel1D U, -multifluidVel1D U]
/-- Repaired 2-D $x$-direction nonconservative matrix
$B(\bm{U}) = \mathrm{diag}(0, 0, 0, 0, -u, -u)$ matching `\label{1.2}` and `\label{A21}`. -/
def multifluidB2D (U : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![0, 0, 0, 0, -multifluidVelX2D U, -multifluidVelX2D U]
/-- Repaired 2-D $y$-direction nonconservative matrix
$C(\bm{U}) = \mathrm{diag}(0, 0, 0, 0, -v, -v)$ matching `\label{1.2}`. -/
def multifluidC2D (U : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![0, 0, 0, 0, -multifluidVelY2D U, -multifluidVelY2D U]
/-- Printed 1-D nonconservative matrix $\mathrm{diag}(0, 0, 0, u, u)$ from Section 5.1. -/
def multifluidB1DPrinted (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![0, 0, 0, multifluidVel1D U, multifluidVel1D U]
/-- Printed 2-D $x$-direction nonconservative matrix $\mathrm{diag}(0, 0, 0, 0, u, u)$ from
Section 5.1. -/
def multifluidB2DPrinted (U : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![0, 0, 0, 0, multifluidVelX2D U, multifluidVelX2D U]
/-- Printed 2-D $y$-direction nonconservative matrix $\mathrm{diag}(0, 0, 0, 0, v, v)$ from
Section 5.1. -/
def multifluidC2DPrinted (U : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![0, 0, 0, 0, multifluidVelY2D U, multifluidVelY2D U]

theorem multifluidB1D_def (U : Fin 5 → ℝ) :
    multifluidB1D U = Matrix.diagonal ![0, 0, 0, -multifluidVel1D U, -multifluidVel1D U] := rfl
theorem multifluidB2D_def (U : Fin 6 → ℝ) :
    multifluidB2D U =
      Matrix.diagonal ![0, 0, 0, 0, -multifluidVelX2D U, -multifluidVelX2D U] := rfl
theorem multifluidC2D_def (U : Fin 6 → ℝ) :
    multifluidC2D U =
      Matrix.diagonal ![0, 0, 0, 0, -multifluidVelY2D U, -multifluidVelY2D U] := rfl
theorem multifluidB1DPrinted_def (U : Fin 5 → ℝ) :
    multifluidB1DPrinted U =
      Matrix.diagonal ![0, 0, 0, multifluidVel1D U, multifluidVel1D U] := rfl
theorem multifluidB2DPrinted_def (U : Fin 6 → ℝ) :
    multifluidB2DPrinted U =
      Matrix.diagonal ![0, 0, 0, 0, multifluidVelX2D U, multifluidVelX2D U] := rfl
theorem multifluidC2DPrinted_def (U : Fin 6 → ℝ) :
    multifluidC2DPrinted U =
      Matrix.diagonal ![0, 0, 0, 0, multifluidVelY2D U, multifluidVelY2D U] := rfl

/-- Equivalence between conservative species balance $(\rho \Gamma)_t + (\rho u \Gamma)_x = 0$ and
nonconservative advection $\Gamma_t = -u\,\Gamma_x$ for smooth positive-density flows satisfying
mass conservation $\rho_t + (\rho u)_x = 0$. -/
theorem deriv_comp_species_add_flux_eq_zero_iff_advection
    {ρ u Γ : ℝ → ℝ → ℝ} {x t : ℝ} (hρpos : 0 < ρ x t)
    (hρt : DifferentiableAt ℝ (fun τ ↦ ρ x τ) t)
    (hρx : DifferentiableAt ℝ (fun ξ ↦ ρ ξ t) x)
    (hux : DifferentiableAt ℝ (fun ξ ↦ u ξ t) x)
    (hΓt : DifferentiableAt ℝ (fun τ ↦ Γ x τ) t)
    (hΓx : DifferentiableAt ℝ (fun ξ ↦ Γ ξ t) x)
    (hmass : deriv (fun τ ↦ ρ x τ) t + deriv (fun ξ ↦ ρ ξ t * u ξ t) x = 0) :
    deriv (fun τ ↦ ρ x τ * Γ x τ) t + deriv (fun ξ ↦ ρ ξ t * u ξ t * Γ ξ t) x = 0 ↔
      deriv (fun τ ↦ Γ x τ) t = -u x t * deriv (fun ξ ↦ Γ ξ t) x := by
  have ht : HasDerivAt (fun τ ↦ ρ x τ * Γ x τ)
      (deriv (fun τ ↦ ρ x τ) t * Γ x t + ρ x t * deriv (fun τ ↦ Γ x τ) t) t :=
    hρt.hasDerivAt.mul hΓt.hasDerivAt
  have hρux : HasDerivAt (fun ξ ↦ ρ ξ t * u ξ t) (deriv (fun ξ ↦ ρ ξ t * u ξ t) x) x :=
    (hρx.mul hux).hasDerivAt
  have hx : HasDerivAt (fun ξ ↦ ρ ξ t * u ξ t * Γ ξ t)
      (deriv (fun ξ ↦ ρ ξ t * u ξ t) x * Γ x t +
        (ρ x t * u x t) * deriv (fun ξ ↦ Γ ξ t) x) x :=
    hρux.mul hΓx.hasDerivAt
  rw [ht.deriv, hx.deriv]
  have hcomb : (deriv (fun τ ↦ ρ x τ) t * Γ x t + ρ x t * deriv (fun τ ↦ Γ x τ) t) +
      (deriv (fun ξ ↦ ρ ξ t * u ξ t) x * Γ x t + ρ x t * u x t * deriv (fun ξ ↦ Γ ξ t) x) =
      (deriv (fun τ ↦ ρ x τ) t + deriv (fun ξ ↦ ρ ξ t * u ξ t) x) * Γ x t +
        ρ x t * (deriv (fun τ ↦ Γ x τ) t + u x t * deriv (fun ξ ↦ Γ ξ t) x) := by ring
  rw [hcomb, hmass, zero_mul, zero_add, mul_eq_zero, or_iff_right hρpos.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In any classical 1-D solution of
`IsNonconsBalanceSolution1D multifluidFlux1D 0 multifluidB1D U`, the components $\Gamma = U_3$
and $\Pi = U_4$ satisfy $\Gamma_t = -u\,\Gamma_x$ and $\Pi_t = -u\,\Pi_x$. -/
theorem isNonconsBalanceSolution1D_multifluid_advection {U : ℝ → ℝ → Fin 5 → ℝ}
    (hSol : IsNonconsBalanceSolution1D multifluidFlux1D 0 multifluidB1D U) (x t : ℝ) :
    deriv (fun τ ↦ U x τ 3) t = -multifluidVel1D (U x t) * deriv (fun ξ ↦ U ξ t 3) x ∧
      deriv (fun τ ↦ U x τ 4) t = -multifluidVel1D (U x t) * deriv (fun ξ ↦ U ξ t 4) x := by
  obtain ⟨hUt, hUx, hFUx, hEq⟩ := (isNonconsBalanceSolution1D_iff.mp hSol) x t
  have hcomp : ∀ i : Fin 5,
      deriv (fun τ ↦ U x τ) t i + deriv (fun ξ ↦ multifluidFlux1D (U ξ t)) x i =
        (multifluidB1D (U x t) *ᵥ deriv (fun ξ ↦ U ξ t) x) i := fun i ↦ by
    simpa using congrFun hEq i
  have hproj : ∀ (g : ℝ → Fin 5 → ℝ) (y : ℝ) (i : Fin 5),
      DifferentiableAt ℝ g y → deriv (fun s ↦ g s i) y = deriv g y i := by
    intro g y i hg
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).hasFDerivAt
      (x := g y)
    have hcompd : HasDerivAt (fun s ↦ g s i) (deriv g y i) y :=
      (hp.comp_hasDerivAt y hg.hasDerivAt).congr_deriv rfl
    exact hcompd.deriv
  have hF3 : (fun ξ ↦ multifluidFlux1D (U ξ t) 3) = fun _ ↦ 0 := rfl
  have hF4 : (fun ξ ↦ multifluidFlux1D (U ξ t) 4) = fun _ ↦ 0 := rfl
  have hFX3 : deriv (fun ξ ↦ multifluidFlux1D (U ξ t)) x 3 = 0 := by
    rw [← hproj (fun ξ ↦ multifluidFlux1D (U ξ t)) x 3 hFUx, hF3, deriv_const]
  have hFX4 : deriv (fun ξ ↦ multifluidFlux1D (U ξ t)) x 4 = 0 := by
    rw [← hproj (fun ξ ↦ multifluidFlux1D (U ξ t)) x 4 hFUx, hF4, deriv_const]
  have h3 := hcomp 3
  have h4 := hcomp 4
  rw [hFX3, add_zero, multifluidB1D_def, Matrix.mulVec_diagonal] at h3
  rw [hFX4, add_zero, multifluidB1D_def, Matrix.mulVec_diagonal] at h4
  refine ⟨?_, ?_⟩
  · rw [hproj (fun τ ↦ U x τ) t 3 hUt, hproj (fun ξ ↦ U ξ t) x 3 hUx, h3]; simp
  · rw [hproj (fun τ ↦ U x τ) t 4 hUt, hproj (fun ξ ↦ U ξ t) x 4 hUx, h4]; simp

end StiffenedGasThermodynamics

/-! ### 2. Appendix A.1: 1-D Multifluid Jacobian, Eigensystem, and Source Discrepancies -/

section MultifluidEigensystem1D

/-- 1-D multifluid quasilinear matrix $\mathcal{A}(\bm{U}) = \frac{\partial \bm{F}}{\partial \bm{U}}
- B(\bm{U})$ given in `\label{A1}` as a function of primitive variables $(\gamma, u, p, c)$. -/
def multifluidMatrixA1 (γ u p c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 1
    | 1, 0 => (γ - 3) / 2 * u ^ 2 | 1, 1 => (3 - γ) * u | 1, 2 => γ - 1
    | 1, 3 => (1 - γ) * p | 1, 4 => 1 - γ
    | 2, 0 => u * c ^ 2 / (1 - γ) + (γ / 2 - 1) * u ^ 3
    | 2, 1 => c ^ 2 / (γ - 1) + (3 / 2 - γ) * u ^ 2 | 2, 2 => γ * u
    | 2, 3 => (1 - γ) * p * u | 2, 4 => (1 - γ) * u
    | 3, 3 => u | 4, 4 => u | _, _ => 0

theorem multifluidMatrixA1_def (γ u p c : ℝ) :
    multifluidMatrixA1 γ u p c =
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 1 => 1
        | 1, 0 => (γ - 3) / 2 * u ^ 2 | 1, 1 => (3 - γ) * u | 1, 2 => γ - 1
        | 1, 3 => (1 - γ) * p | 1, 4 => 1 - γ
        | 2, 0 => u * c ^ 2 / (1 - γ) + (γ / 2 - 1) * u ^ 3
        | 2, 1 => c ^ 2 / (γ - 1) + (3 / 2 - γ) * u ^ 2 | 2, 2 => γ * u
        | 2, 3 => (1 - γ) * p * u | 2, 4 => (1 - γ) * u
        | 3, 3 => u | 4, 4 => u | _, _ => 0 := rfl

private abbrev proj5 (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i

private lemma hasFDerivAt5_eq_of_apply {f : (Fin 5 → ℝ) → ℝ} {f' g' : (Fin 5 → ℝ) →L[ℝ] ℝ}
    {U : Fin 5 → ℝ} (hf : HasFDerivAt f f' U) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' U :=
  (ContinuousLinearMap.ext h) ▸ hf

private lemma hasFDerivAt5_eq_of_fun {f g : (Fin 5 → ℝ) → ℝ} {f' g' : (Fin 5 → ℝ) →L[ℝ] ℝ}
    {U : Fin 5 → ℝ} (hf : HasFDerivAt f f' U) (hfg : ∀ x, f x = g x) (h : ∀ v, f' v = g' v) :
    HasFDerivAt g g' U :=
  (funext hfg) ▸ hasFDerivAt5_eq_of_apply hf h

private lemma hasFDerivAt5_div_rho {f : (Fin 5 → ℝ) → ℝ} {f' : (Fin 5 → ℝ) →L[ℝ] ℝ}
    {U : Fin 5 → ℝ} (hf : HasFDerivAt f f' U) (hρ : U 0 ≠ 0) :
    HasFDerivAt (fun x ↦ f x / x 0)
      ((U 0)⁻¹ • f' + (-(f U / (U 0) ^ 2)) • proj5 0) U := by
  have hinv := hasFDerivAt5_eq_of_apply
    ((hasFDerivAt_inv hρ).comp U ((proj5 0).hasFDerivAt (x := U)))
    (fun _ ↦ by simp [proj5]; ring) (g' := (-(U 0 ^ 2)⁻¹) • proj5 0)
  rw [show (fun x ↦ f x / x 0) = (fun x ↦ f x * (x 0)⁻¹) from funext fun _ ↦ div_eq_mul_inv _ _]
  exact hasFDerivAt5_eq_of_apply (hf.mul hinv) (fun _ ↦ by simp [proj5, smul_eq_mul]; ring)

private lemma hasFDerivAt5_div_gamma {f : (Fin 5 → ℝ) → ℝ} {f' : (Fin 5 → ℝ) →L[ℝ] ℝ}
    {U : Fin 5 → ℝ} (hf : HasFDerivAt f f' U) (hΓ : U 3 ≠ 0) :
    HasFDerivAt (fun x ↦ f x / x 3)
      ((U 3)⁻¹ • f' + (-(f U / (U 3) ^ 2)) • proj5 3) U := by
  have hinv := hasFDerivAt5_eq_of_apply
    ((hasFDerivAt_inv hΓ).comp U ((proj5 3).hasFDerivAt (x := U)))
    (fun _ ↦ by simp [proj5]; ring) (g' := (-(U 3 ^ 2)⁻¹) • proj5 3)
  rw [show (fun x ↦ f x / x 3) = (fun x ↦ f x * (x 3)⁻¹) from funext fun _ ↦ div_eq_mul_inv _ _]
  exact hasFDerivAt5_eq_of_apply (hf.mul hinv) (fun _ ↦ by simp [proj5, smul_eq_mul]; ring)

private lemma hasFDerivAt5_pressure {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) (hΓ : U 3 ≠ 0) :
    HasFDerivAt multifluidPressure1D
      ((U 3)⁻¹ • ((proj5 2 -
        (2 : ℝ)⁻¹ • ((U 0)⁻¹ • ((2 * U 1) • proj5 1) +
          (-(U 1 ^ 2 / U 0 ^ 2)) • proj5 0)) - proj5 4) +
        (-((U 2 - U 1 ^ 2 / (2 * U 0) - U 4) / U 3 ^ 2)) • proj5 3) U := by
  have hsq : HasFDerivAt (fun x : Fin 5 → ℝ ↦ (x 1) ^ 2) ((2 * U 1) • proj5 1) U :=
    hasFDerivAt5_eq_of_apply (((proj5 1).hasFDerivAt (x := U)).pow 2) fun _ ↦ by simp [proj5]
  have hkin : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x 1 ^ 2 / (2 * x 0))
      ((2 : ℝ)⁻¹ • ((U 0)⁻¹ • ((2 * U 1) • proj5 1) + (-(U 1 ^ 2 / U 0 ^ 2)) • proj5 0)) U := by
    rw [show (fun x : Fin 5 → ℝ ↦ x 1 ^ 2 / (2 * x 0)) =
        fun x ↦ (2 : ℝ)⁻¹ * (x 1 ^ 2 / x 0) from funext fun _ ↦ by ring]
    exact (hasFDerivAt5_div_rho hsq hρ).const_mul (2 : ℝ)⁻¹
  have hnum : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x 2 - x 1 ^ 2 / (2 * x 0) - x 4)
      ((proj5 2 - (2 : ℝ)⁻¹ • ((U 0)⁻¹ • ((2 * U 1) • proj5 1) +
        (-(U 1 ^ 2 / U 0 ^ 2)) • proj5 0)) - proj5 4) U :=
    (((proj5 2).hasFDerivAt (x := U)).sub hkin).sub ((proj5 4).hasFDerivAt (x := U))
  exact hasFDerivAt5_eq_of_fun (hasFDerivAt5_div_gamma hnum hΓ)
    (fun x ↦ (multifluidPressure1D_def x).symm) (fun _ ↦ rfl)

private lemma hasFDerivAt_multifluidFlux1D_comp {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) (hΓ : U 3 ≠ 0)
    (hΓ1 : U 3 + 1 ≠ 0) {c : ℝ} (hc2 : c ^ 2 = multifluidGammaOf (U 3) * (multifluidPressure1D U +
      multifluidPiInfOf (U 3) (U 4)) / U 0) (i : Fin 5) :
    HasFDerivAt (fun x ↦ multifluidFlux1D x i)
      ((proj5 i).comp (Matrix.toLin'
        (multifluidMatrixA1 (multifluidGammaOf (U 3)) (multifluidVel1D U)
          (multifluidPressure1D U) c + multifluidB1D U)).toContinuousLinearMap) U := by
  let h1 := (proj5 1).hasFDerivAt (x := U)
  let h2 := (proj5 2).hasFDerivAt (x := U)
  let hp := hasFDerivAt5_pressure hρ hΓ
  have hsq1 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x 1 ^ 2) ((2 * U 1) • proj5 1) U :=
    hasFDerivAt5_eq_of_apply (h1.pow 2) fun _ ↦ by simp [proj5]
  have hmEp := h1.mul (h2.add hp)
  fin_cases i
  · exact hasFDerivAt5_eq_of_fun h1 (fun _ ↦ rfl) fun v ↦ by
      simp [proj5, multifluidMatrixA1, multifluidB1D, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_five]
  · exact hasFDerivAt5_eq_of_fun ((hasFDerivAt5_div_rho hsq1 hρ).add hp) (fun _ ↦ rfl) fun v ↦ by
      simp [proj5, multifluidMatrixA1, multifluidB1D, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_five, multifluidGammaOf_def, multifluidVel1D_def,
        multifluidPressure1D_def]
      field_simp [hρ, hΓ]; ring
  · refine hasFDerivAt5_eq_of_fun (hasFDerivAt5_div_rho hmEp hρ)
      (fun x ↦ by simp [multifluidFlux1D_def]; ring) fun v ↦ ?_
    simp [proj5, multifluidMatrixA1, multifluidB1D, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_five, hc2, multifluidGammaOf_def, multifluidVel1D_def,
      multifluidPressure1D_def, multifluidPiInfOf_def]
    field_simp [hρ, hΓ, hΓ1]; ring
  · exact hasFDerivAt5_eq_of_fun (hasFDerivAt_const (0 : ℝ) U) (fun _ ↦ rfl) fun v ↦ by
      simp [proj5, multifluidMatrixA1, multifluidB1D, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_five, multifluidVel1D_def]
  · exact hasFDerivAt5_eq_of_fun (hasFDerivAt_const (0 : ℝ) U) (fun _ ↦ rfl) fun v ↦ by
      simp [proj5, multifluidMatrixA1, multifluidB1D, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_five, multifluidVel1D_def]

/-- Exact Fréchet derivative of `multifluidFlux1D` at any state `U` with $\rho \neq 0$,
$\Gamma \neq 0$, $\Gamma + 1 \neq 0$, and $c^2 = \gamma (p + \pi_\infty) / \rho$. -/
theorem hasFDerivAt_multifluidFlux1D {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) (hΓ : U 3 ≠ 0)
    (hΓ1 : U 3 + 1 ≠ 0) {c : ℝ} (hc2 : c ^ 2 = multifluidGammaOf (U 3) * (multifluidPressure1D U +
      multifluidPiInfOf (U 3) (U 4)) / U 0) :
    HasFDerivAt multifluidFlux1D
      (Matrix.toLin'
        (multifluidMatrixA1 (multifluidGammaOf (U 3)) (multifluidVel1D U)
          (multifluidPressure1D U) c + multifluidB1D U)).toContinuousLinearMap U := by
  have hpi := hasFDerivAt_pi.mpr (hasFDerivAt_multifluidFlux1D_comp hρ hΓ hΓ1 hc2)
  have heq : ContinuousLinearMap.pi (fun i : Fin 5 ↦
      (proj5 i).comp (Matrix.toLin'
        (multifluidMatrixA1 (multifluidGammaOf (U 3)) (multifluidVel1D U)
          (multifluidPressure1D U) c + multifluidB1D U)).toContinuousLinearMap) =
      (Matrix.toLin'
        (multifluidMatrixA1 (multifluidGammaOf (U 3)) (multifluidVel1D U)
          (multifluidPressure1D U) c + multifluidB1D U)).toContinuousLinearMap := by
    ext v i; rfl
  rw [← heq]; exact hpi

/-- Exact Fréchet Jacobian identity $\mathcal{A}(\bm{U}) = \frac{\partial \bm{F}}{\partial \bm{U}}
- B(\bm{U})$ (`nonconsMatrix multifluidFlux1D multifluidB1D U = multifluidMatrixA1 ...`) whenever
$\rho \neq 0$, $\Gamma \neq 0$, $\Gamma + 1 \neq 0$, and $c^2 = \gamma(p + \pi_\infty)/\rho$. -/
theorem nonconsMatrix_multifluidFlux1D_eq_of_sq {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) (hΓ : U 3 ≠ 0)
    (hΓ1 : U 3 + 1 ≠ 0) {c : ℝ} (hc2 : c ^ 2 = multifluidGammaOf (U 3) * (multifluidPressure1D U +
      multifluidPiInfOf (U 3) (U 4)) / U 0) :
    nonconsMatrix multifluidFlux1D multifluidB1D U =
      multifluidMatrixA1 (multifluidGammaOf (U 3)) (multifluidVel1D U)
        (multifluidPressure1D U) c := by
  rw [nonconsMatrix_def,
    NumericalAnalysis.jacobianMatrix_of_hasFDerivAt
      (hasFDerivAt_multifluidFlux1D hρ hΓ hΓ1 hc2)]
  change LinearMap.toMatrix' (Matrix.toLin'
    (multifluidMatrixA1 (multifluidGammaOf (U 3)) (multifluidVel1D U)
      (multifluidPressure1D U) c + multifluidB1D U)) - multifluidB1D U = _
  rw [LinearMap.toMatrix'_toLin', add_sub_cancel_right]

/-- For every physically admissible 1-D state (`IsAdmissibleMultifluid1D U`), the nonconservative
Jacobian `nonconsMatrix multifluidFlux1D multifluidB1D U` equals `\label{A1}`. -/
theorem nonconsMatrix_multifluidFlux1D_eq_of_isAdmissible {U : Fin 5 → ℝ}
    (hU : IsAdmissibleMultifluid1D U) :
    nonconsMatrix multifluidFlux1D multifluidB1D U =
      multifluidMatrixA1 (multifluidGammaOf (U 3)) (multifluidVel1D U)
        (multifluidPressure1D U) (multifluidSoundSpeed1D U) :=
  nonconsMatrix_multifluidFlux1D_eq_of_sq hU.rho_pos.ne' hU.capGamma_pos.ne'
    (by linarith [hU.capGamma_pos]) hU.sq_soundSpeed

/-- Erratum #1 compiling counterexample (Section 5.1, lines 538–539): on the concrete admissible
1-D ambient state $(\rho, u, p, \gamma, \pi_\infty) = (1, 1, 1, 7/5, 0)$, the printed $B(\bm{U}) =
\mathrm{diag}(0, 0, 0, u, u)$ yields $J_{\bm{F}}(\bm{U}) - B_{\mathrm{printed}}(\bm{U}) \neq
\mathcal{A}(\bm{U})$. -/
theorem nonconsMatrix_multifluidFlux1D_printed_ne :
    let U := multifluidState1D 1 1 1 (7 / 5) 0
    IsAdmissibleMultifluid1D U ∧
      nonconsMatrix multifluidFlux1D multifluidB1DPrinted U ≠
        multifluidMatrixA1 (7 / 5) 1 1 (Real.sqrt (7 / 5)) := by
  let U := multifluidState1D 1 1 1 (7 / 5) 0
  have hAdm : IsAdmissibleMultifluid1D U :=
    isAdmissibleMultifluid1D_state1D zero_lt_one (by norm_num) (by norm_num) one_ne_zero
  have hGood := nonconsMatrix_multifluidFlux1D_eq_of_isAdmissible hAdm
  have hγ : multifluidGammaOf (U 3) = 7 / 5 := by
    change multifluidGammaOf (multifluidCapGamma (7 / 5)) = 7 / 5
    exact multifluidGammaOf_multifluidCapGamma (7 / 5)
  have hu : multifluidVel1D U = 1 := multifluidVel1D_state1D one_ne_zero 1 1 (7 / 5) 0
  have hp : multifluidPressure1D U = 1 :=
    multifluidPressure1D_state1D (by norm_num) 1 1 1 0
  have hc : multifluidSoundSpeed1D U = Real.sqrt (7 / 5) := by
    have := multifluidSoundSpeed1D_state1D (by norm_num : (7 / 5 : ℝ) ≠ 0)
      (by norm_num : (7 / 5 : ℝ) ≠ 1) 1 1 1 0
    simpa [U] using this
  rw [hγ, hu, hp, hc] at hGood
  refine ⟨hAdm, fun hEq ↦ ?_⟩
  have hDiff : nonconsMatrix multifluidFlux1D multifluidB1DPrinted U 3 3 =
      nonconsMatrix multifluidFlux1D multifluidB1D U 3 3 := by
    rw [hEq, ← hGood]
  rw [nonconsMatrix_apply, nonconsMatrix_apply] at hDiff
  have hB33 : multifluidB1DPrinted U 3 3 = multifluidB1D U 3 3 := by linarith
  simp [multifluidB1DPrinted_def, multifluidB1D_def, hu] at hB33
  norm_num at hB33

/-- 1-D interface Roe-like arithmetic average state $(\hat\gamma, \hat u, \hat p, \hat c)$
computed from left and right conservative cell averages `UL, UR : Fin 5 → ℝ` (Appendix A.1, lines
977–988). -/
def multifluidAvg1D (UL UR : Fin 5 → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let γHat := (multifluidGammaOf (UL 3) + multifluidGammaOf (UR 3)) / 2
  let uHat := (multifluidVel1D UL + multifluidVel1D UR) / 2
  let pHat := (multifluidPressure1D UL + multifluidPressure1D UR) / 2
  let ρHat := (UL 0 + UR 0) / 2
  let piInfHat := (multifluidPiInfOf (UL 3) (UL 4) + multifluidPiInfOf (UR 3) (UR 4)) / 2
  (γHat, uHat, pHat, Real.sqrt (γHat * (pHat + piInfHat) / ρHat))

theorem multifluidAvg1D_def (UL UR : Fin 5 → ℝ) :
    multifluidAvg1D UL UR =
      let γHat := (multifluidGammaOf (UL 3) + multifluidGammaOf (UR 3)) / 2
      let uHat := (multifluidVel1D UL + multifluidVel1D UR) / 2
      let pHat := (multifluidPressure1D UL + multifluidPressure1D UR) / 2
      let ρHat := (UL 0 + UR 0) / 2
      let piInfHat := (multifluidPiInfOf (UL 3) (UL 4) + multifluidPiInfOf (UR 3) (UR 4)) / 2
      (γHat, uHat, pHat, Real.sqrt (γHat * (pHat + piInfHat) / ρHat)) := rfl

@[simp] theorem multifluidAvg1D_self (U : Fin 5 → ℝ) :
    multifluidAvg1D U U = (multifluidGammaOf (U 3), multifluidVel1D U, multifluidPressure1D U,
      multifluidSoundSpeed1D U) := by
  simp [multifluidAvg1D_def, multifluidSoundSpeed1D_def]

/-- Right eigenvector matrix $R_{\jph}$ of the 1-D multifluid Jacobian `\label{A1}` (Appendix A.1,
lines 996–999). -/
def multifluidR1D (γHat uHat pHat cHat : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 4 => 1
    | 1, 0 => uHat - cHat | 1, 1 => uHat | 1, 4 => uHat + cHat
    | 2, 0 => cHat ^ 2 / (γHat - 1) + 1 / 2 * uHat ^ 2 - uHat * cHat
    | 2, 1 => uHat ^ 2 / 2 | 2, 2 => pHat
    | 2, 4 => cHat ^ 2 / (γHat - 1) + 1 / 2 * uHat ^ 2 + uHat * cHat
    | 3, 2 => 1 | 3, 3 => -1 | 4, 3 => pHat | _, _ => 0
/-- Unscaled ($2\hat c^2$-multiplied) repaired inverse eigenvector matrix for 1-D multifluids. -/
def multifluidRInv1DUnscaled (γHat uHat pHat cHat : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => (γHat - 1) * uHat ^ 2 / 2 + uHat * cHat | 0, 1 => -cHat - (γHat - 1) * uHat
    | 0, 2 => γHat - 1 | 0, 3 => (1 - γHat) * pHat | 0, 4 => 1 - γHat
    | 1, 0 => 2 * cHat ^ 2 - (γHat - 1) * uHat ^ 2 | 1, 1 => 2 * (γHat - 1) * uHat
    | 1, 2 => 2 * (1 - γHat) | 1, 3 => 2 * (γHat - 1) * pHat | 1, 4 => 2 * (γHat - 1)
    | 2, 3 => 2 * cHat ^ 2 | 2, 4 => 2 * cHat ^ 2 / pHat | 3, 4 => 2 * cHat ^ 2 / pHat
    | 4, 0 => (γHat - 1) * uHat ^ 2 / 2 - uHat * cHat | 4, 1 => cHat - (γHat - 1) * uHat
    | 4, 2 => γHat - 1 | 4, 3 => (1 - γHat) * pHat | 4, 4 => 1 - γHat | _, _ => 0

/-- Repaired inverse eigenvector matrix $R_{\jph}^{-1}$ for the 1-D multifluid Jacobian, fixing
the sign error in row 3, column 4 (0-indexed; i.e. entry `(4, 5)` 1-indexed) to
$+\frac{2\hat c^2}{\hat p}$. -/
def multifluidRInv1D (γHat uHat pHat cHat : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / (2 * cHat ^ 2)) • multifluidRInv1DUnscaled γHat uHat pHat cHat

/-- Printed $R_{\jph}^{-1}$ verbatim from Appendix A.1 (line 1004) with $-\frac{2\hat c^2}{\hat p}$
in row 3, column 4 (0-indexed). -/
def multifluidRInv1DPrinted (γHat uHat pHat cHat : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / (2 * cHat ^ 2)) • Matrix.of fun i j ↦
    if i.1 = 3 ∧ j.1 = 4 then -(2 * cHat ^ 2 / pHat)
    else multifluidRInv1DUnscaled γHat uHat pHat cHat i j

/-- Characteristic wave speeds $(\hat u - \hat c, \hat u, \hat u, \hat u, \hat u + \hat c)$ of
the 1-D multifluid Jacobian `\label{A1}`. -/
def multifluidEigvals1D (uHat cHat : ℝ) : Fin 5 → ℝ :=
  ![uHat - cHat, uHat, uHat, uHat, uHat + cHat]

theorem multifluidEigvals1D_def (uHat cHat : ℝ) :
    multifluidEigvals1D uHat cHat = ![uHat - cHat, uHat, uHat, uHat, uHat + cHat] := rfl

/-- Exact left-inverse identity $R_{\jph}^{-1} R_{\jph} = I_5$ for all $\hat\gamma \neq 1$,
$\hat c \neq 0$, and $\hat p \neq 0$. -/
theorem multifluidRInv1D_mul_multifluidR1D {γHat uHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    (hp : pHat ≠ 0) (hc : cHat ≠ 0) :
    multifluidRInv1D γHat uHat pHat cHat * multifluidR1D γHat uHat pHat cHat = 1 := by
  have hsub : γHat - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have h2c : 2 * cHat ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  apply smul_right_injective (Matrix (Fin 5) (Fin 5) ℝ) h2c
  dsimp only
  rw [multifluidRInv1D, Matrix.smul_mul, smul_smul, mul_one_div_cancel h2c, one_smul]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [multifluidRInv1DUnscaled, multifluidR1D] <;>
    field_simp [hsub, hp] <;> ring

/-- Exact right-inverse identity $R_{\jph} R_{\jph}^{-1} = I_5$ for all $\hat\gamma \neq 1$,
$\hat c \neq 0$, and $\hat p \neq 0$. -/
theorem multifluidR1D_mul_multifluidRInv1D {γHat uHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    (hp : pHat ≠ 0) (hc : cHat ≠ 0) :
    multifluidR1D γHat uHat pHat cHat * multifluidRInv1D γHat uHat pHat cHat = 1 :=
  mul_eq_one_comm.mp (multifluidRInv1D_mul_multifluidR1D hγ hp hc)

/-- Exact spectral intertwining $\widehat{\mathcal{A}}_{\jph} R_{\jph} = R_{\jph}
\mathrm{diag}(\hat u - \hat c, \hat u, \hat u, \hat u, \hat u + \hat c)$ for $\hat\gamma \neq 1$. -/
theorem multifluidMatrixA1_mul_multifluidR1D {γHat uHat pHat cHat : ℝ} (hγ : γHat ≠ 1) :
    multifluidMatrixA1 γHat uHat pHat cHat * multifluidR1D γHat uHat pHat cHat =
      multifluidR1D γHat uHat pHat cHat * Matrix.diagonal (multifluidEigvals1D uHat cHat) := by
  have hsub : γHat - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hsub' : 1 - γHat ≠ 0 := sub_ne_zero.mpr hγ.symm
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [multifluidMatrixA1, multifluidR1D, multifluidEigvals1D] <;>
    field_simp [hsub, hsub'] <;> ring

/-- Exact 1-D spectral diagonalization $R_{\jph}^{-1} \widehat{\mathcal{A}}_{\jph} R_{\jph} =
\mathrm{diag}(\hat u - \hat c, \hat u, \hat u, \hat u, \hat u + \hat c)$ for all
$\hat\gamma \neq 1$, $\hat p \neq 0$, and $\hat c \neq 0$. -/
theorem multifluidRInv1D_mul_multifluidMatrixA1_mul_multifluidR1D {γHat uHat pHat cHat : ℝ}
    (hγ : γHat ≠ 1) (hp : pHat ≠ 0) (hc : cHat ≠ 0) :
    multifluidRInv1D γHat uHat pHat cHat * multifluidMatrixA1 γHat uHat pHat cHat *
        multifluidR1D γHat uHat pHat cHat =
      Matrix.diagonal (multifluidEigvals1D uHat cHat) := by
  rw [Matrix.mul_assoc, multifluidMatrixA1_mul_multifluidR1D hγ, ← Matrix.mul_assoc,
    multifluidRInv1D_mul_multifluidR1D hγ hp hc, Matrix.one_mul]

/-- Erratum #2 compiling counterexample (Appendix A.1, line 1004): on the concrete physical
Example 1 ambient state $(\hat\gamma, \hat u, \hat p, \hat c) = (7/5, 0, 1, \sqrt{7/5})$, the
printed inverse `multifluidRInv1DPrinted` fails to invert `multifluidR1D`. -/
theorem multifluidR1D_mul_printed_ne :
    multifluidR1D (7 / 5) 0 1 (Real.sqrt (7 / 5)) *
        multifluidRInv1DPrinted (7 / 5) 0 1 (Real.sqrt (7 / 5)) ≠ 1 := by
  intro hEq
  have h44 := congrFun (congrFun hEq 4) 4
  have hc0 : Real.sqrt (7 / 5) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Matrix.mul_apply, Fin.sum_univ_five] at h44
  simp [multifluidR1D, multifluidRInv1DPrinted, multifluidRInv1DUnscaled] at h44
  field_simp [hc0] at h44; norm_num at h44

end MultifluidEigensystem1D

/-! ### 3. Appendix A.2: 2-D Multifluid Jacobians, Eigensystems, and Source Discrepancies -/

section MultifluidEigensystem2D

/-- 2-D multifluid $x$-direction quasilinear matrix
$\mathcal{A}^{\bm{F}}(\bm{U}) = \frac{\partial \bm{F}}{\partial \bm{U}} - B(\bm{U})$ given in
`\label{A21}` as a function of $(\gamma, u, v, p, c)$. -/
def multifluidMatrixA21 (γ u v p c : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![ ![0, 1, 0, 0, 0, 0],
       ![(γ - 3) / 2 * u ^ 2 + (γ - 1) / 2 * v ^ 2, (3 - γ) * u, (1 - γ) * v,
         γ - 1, (1 - γ) * p, 1 - γ],
       ![-u * v, v, u, 0, 0, 0],
       ![u * c ^ 2 / (1 - γ) + (γ / 2 - 1) * u * (u ^ 2 + v ^ 2),
         c ^ 2 / (γ - 1) + (3 / 2 - γ) * u ^ 2 + 1 / 2 * v ^ 2,
         (1 - γ) * u * v, γ * u, (1 - γ) * p * u, (1 - γ) * u],
       ![0, 0, 0, 0, u, 0],
       ![0, 0, 0, 0, 0, u] ]

/-- Involution permutation matrix swapping the 2-D momentum components $(\rho u, \rho v)$
(indices `1` and `2`), used to express the $y$-direction eigensystem from Remark 5.2. -/
def multifluidSwapMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![ ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
       ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1] ]

/-- 2-D multifluid $y$-direction quasilinear matrix
$\mathcal{A}^{\bm{G}}(\bm{U}) = \frac{\partial \bm{G}}{\partial \bm{U}} - C(\bm{U})$ obtained
from `multifluidMatrixA21` by swapping $(u, v)$ and conjugating by `multifluidSwapMatrix`. -/
def multifluidMatrixAG2D (γ u v p c : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  multifluidSwapMatrix * multifluidMatrixA21 γ v u p c * multifluidSwapMatrix

theorem multifluidMatrixA21_def (γ u v p c : ℝ) :
    multifluidMatrixA21 γ u v p c =
      Matrix.of
        ![ ![0, 1, 0, 0, 0, 0],
           ![(γ - 3) / 2 * u ^ 2 + (γ - 1) / 2 * v ^ 2, (3 - γ) * u, (1 - γ) * v,
             γ - 1, (1 - γ) * p, 1 - γ],
           ![-u * v, v, u, 0, 0, 0],
           ![u * c ^ 2 / (1 - γ) + (γ / 2 - 1) * u * (u ^ 2 + v ^ 2),
             c ^ 2 / (γ - 1) + (3 / 2 - γ) * u ^ 2 + 1 / 2 * v ^ 2,
             (1 - γ) * u * v, γ * u, (1 - γ) * p * u, (1 - γ) * u],
           ![0, 0, 0, 0, u, 0],
           ![0, 0, 0, 0, 0, u] ] := rfl

theorem multifluidSwapMatrix_mul_self :
    multifluidSwapMatrix * multifluidSwapMatrix = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [multifluidSwapMatrix]

private abbrev proj6 (i : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i

private lemma hasFDerivAt6_eq_of_apply {f : (Fin 6 → ℝ) → ℝ} {f' g' : (Fin 6 → ℝ) →L[ℝ] ℝ}
    {U : Fin 6 → ℝ} (hf : HasFDerivAt f f' U) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' U :=
  (ContinuousLinearMap.ext h) ▸ hf

private lemma hasFDerivAt6_eq_of_fun {f g : (Fin 6 → ℝ) → ℝ} {f' g' : (Fin 6 → ℝ) →L[ℝ] ℝ}
    {U : Fin 6 → ℝ} (hf : HasFDerivAt f f' U) (hfg : ∀ x, f x = g x) (h : ∀ v, f' v = g' v) :
    HasFDerivAt g g' U :=
  (funext hfg) ▸ hasFDerivAt6_eq_of_apply hf h

private lemma hasFDerivAt6_div_rho {f : (Fin 6 → ℝ) → ℝ} {f' : (Fin 6 → ℝ) →L[ℝ] ℝ}
    {U : Fin 6 → ℝ} (hf : HasFDerivAt f f' U) (hρ : U 0 ≠ 0) :
    HasFDerivAt (fun x ↦ f x / x 0)
      ((U 0)⁻¹ • f' + (-(f U / (U 0) ^ 2)) • proj6 0) U := by
  have hinv := hasFDerivAt6_eq_of_apply
    ((hasFDerivAt_inv hρ).comp U ((proj6 0).hasFDerivAt (x := U)))
    (fun _ ↦ by simp [proj6]; ring) (g' := (-(U 0 ^ 2)⁻¹) • proj6 0)
  rw [show (fun x ↦ f x / x 0) = (fun x ↦ f x * (x 0)⁻¹) from funext fun _ ↦ div_eq_mul_inv _ _]
  exact hasFDerivAt6_eq_of_apply (hf.mul hinv) (fun _ ↦ by simp [proj6, smul_eq_mul]; ring)

private lemma hasFDerivAt6_div_gamma {f : (Fin 6 → ℝ) → ℝ} {f' : (Fin 6 → ℝ) →L[ℝ] ℝ}
    {U : Fin 6 → ℝ} (hf : HasFDerivAt f f' U) (hΓ : U 4 ≠ 0) :
    HasFDerivAt (fun x ↦ f x / x 4)
      ((U 4)⁻¹ • f' + (-(f U / (U 4) ^ 2)) • proj6 4) U := by
  have hinv := hasFDerivAt6_eq_of_apply
    ((hasFDerivAt_inv hΓ).comp U ((proj6 4).hasFDerivAt (x := U)))
    (fun _ ↦ by simp [proj6]; ring) (g' := (-(U 4 ^ 2)⁻¹) • proj6 4)
  rw [show (fun x ↦ f x / x 4) = (fun x ↦ f x * (x 4)⁻¹) from funext fun _ ↦ div_eq_mul_inv _ _]
  exact hasFDerivAt6_eq_of_apply (hf.mul hinv) (fun _ ↦ by simp [proj6, smul_eq_mul]; ring)

private lemma hasFDerivAt6_pressure {U : Fin 6 → ℝ} (hρ : U 0 ≠ 0) (hΓ : U 4 ≠ 0) :
    HasFDerivAt multifluidPressure2D
      ((U 4)⁻¹ • ((proj6 3 -
        (2 : ℝ)⁻¹ • ((U 0)⁻¹ • ((2 * U 1) • proj6 1 + (2 * U 2) • proj6 2) +
          (-((U 1 ^ 2 + U 2 ^ 2) / U 0 ^ 2)) • proj6 0)) - proj6 5) +
        (-((U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0) - U 5) / U 4 ^ 2)) • proj6 4) U := by
  have hsq : HasFDerivAt (fun x : Fin 6 → ℝ ↦ x 1 ^ 2 + x 2 ^ 2)
      ((2 * U 1) • proj6 1 + (2 * U 2) • proj6 2) U :=
    hasFDerivAt6_eq_of_apply
      ((((proj6 1).hasFDerivAt (x := U)).pow 2).add (((proj6 2).hasFDerivAt (x := U)).pow 2))
      fun _ ↦ by simp [proj6]
  have hkin : HasFDerivAt (fun x : Fin 6 → ℝ ↦ (x 1 ^ 2 + x 2 ^ 2) / (2 * x 0))
      ((2 : ℝ)⁻¹ • ((U 0)⁻¹ • ((2 * U 1) • proj6 1 + (2 * U 2) • proj6 2) +
        (-((U 1 ^ 2 + U 2 ^ 2) / U 0 ^ 2)) • proj6 0)) U := by
    rw [show (fun x : Fin 6 → ℝ ↦ (x 1 ^ 2 + x 2 ^ 2) / (2 * x 0)) =
        fun x ↦ (2 : ℝ)⁻¹ * ((x 1 ^ 2 + x 2 ^ 2) / x 0) from funext fun _ ↦ by ring]
    exact (hasFDerivAt6_div_rho hsq hρ).const_mul (2 : ℝ)⁻¹
  have hnum : HasFDerivAt (fun x : Fin 6 → ℝ ↦ x 3 - (x 1 ^ 2 + x 2 ^ 2) / (2 * x 0) - x 5)
      ((proj6 3 - (2 : ℝ)⁻¹ • ((U 0)⁻¹ • ((2 * U 1) • proj6 1 + (2 * U 2) • proj6 2) +
        (-((U 1 ^ 2 + U 2 ^ 2) / U 0 ^ 2)) • proj6 0)) - proj6 5) U :=
    (((proj6 3).hasFDerivAt (x := U)).sub hkin).sub ((proj6 5).hasFDerivAt (x := U))
  exact hasFDerivAt6_eq_of_fun (hasFDerivAt6_div_gamma hnum hΓ)
    (fun x ↦ (multifluidPressure2D_def x).symm) (fun _ ↦ rfl)

private lemma hasFDerivAt_multifluidFluxX2D_comp {U : Fin 6 → ℝ} (hρ : U 0 ≠ 0) (hΓ : U 4 ≠ 0)
    (hΓ1 : U 4 + 1 ≠ 0) {c : ℝ} (hc2 : c ^ 2 = multifluidGammaOf (U 4) * (multifluidPressure2D U +
      multifluidPiInfOf (U 4) (U 5)) / U 0) (i : Fin 6) :
    HasFDerivAt (fun x ↦ multifluidFluxX2D x i)
      ((proj6 i).comp (Matrix.toLin'
        (multifluidMatrixA21 (multifluidGammaOf (U 4)) (multifluidVelX2D U) (multifluidVelY2D U)
          (multifluidPressure2D U) c + multifluidB2D U)).toContinuousLinearMap) U := by
  let h1 := (proj6 1).hasFDerivAt (x := U)
  let h2 := (proj6 2).hasFDerivAt (x := U)
  let h3 := (proj6 3).hasFDerivAt (x := U)
  let hp := hasFDerivAt6_pressure hρ hΓ
  have hsq1 : HasFDerivAt (fun x : Fin 6 → ℝ ↦ x 1 ^ 2) ((2 * U 1) • proj6 1) U :=
    hasFDerivAt6_eq_of_apply (h1.pow 2) fun _ ↦ by simp [proj6]
  have hm12 := h1.mul h2
  have hmEp := h1.mul (h3.add hp)
  fin_cases i
  · exact hasFDerivAt6_eq_of_fun h1 (fun _ ↦ rfl) fun v ↦ by
      simp [proj6, multifluidMatrixA21, multifluidB2D, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_six]
  · exact hasFDerivAt6_eq_of_fun ((hasFDerivAt6_div_rho hsq1 hρ).add hp) (fun _ ↦ rfl) fun v ↦ by
      simp [proj6, multifluidMatrixA21, multifluidB2D, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_six, multifluidGammaOf_def, multifluidVelX2D_def,
        multifluidVelY2D_def, multifluidPressure2D_def]
      field_simp [hρ, hΓ]; ring
  · exact hasFDerivAt6_eq_of_fun (hasFDerivAt6_div_rho hm12 hρ)
      (fun x ↦ by simp [multifluidFluxX2D_def]) fun v ↦ by
      simp [proj6, multifluidMatrixA21, multifluidB2D, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_six, multifluidVelX2D_def, multifluidVelY2D_def]
      field_simp [hρ]; ring
  · refine hasFDerivAt6_eq_of_fun (hasFDerivAt6_div_rho hmEp hρ)
      (fun x ↦ by simp [multifluidFluxX2D_def]; ring) fun v ↦ ?_
    simp [proj6, multifluidMatrixA21, multifluidB2D, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_six, hc2, multifluidGammaOf_def, multifluidVelX2D_def,
      multifluidVelY2D_def, multifluidPressure2D_def, multifluidPiInfOf_def]
    field_simp [hρ, hΓ, hΓ1]; ring
  · exact hasFDerivAt6_eq_of_fun (hasFDerivAt_const (0 : ℝ) U) (fun _ ↦ rfl) fun v ↦ by
      simp [proj6, multifluidMatrixA21, multifluidB2D, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_six, multifluidVelX2D_def]
  · exact hasFDerivAt6_eq_of_fun (hasFDerivAt_const (0 : ℝ) U) (fun _ ↦ rfl) fun v ↦ by
      simp [proj6, multifluidMatrixA21, multifluidB2D, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_six, multifluidVelX2D_def]

/-- Exact Fréchet derivative of `multifluidFluxX2D` at any state `U` with $\rho \neq 0$,
$\Gamma \neq 0$, $\Gamma + 1 \neq 0$, and $c^2 = \gamma (p + \pi_\infty) / \rho$. -/
theorem hasFDerivAt_multifluidFluxX2D {U : Fin 6 → ℝ} (hρ : U 0 ≠ 0) (hΓ : U 4 ≠ 0)
    (hΓ1 : U 4 + 1 ≠ 0) {c : ℝ} (hc2 : c ^ 2 = multifluidGammaOf (U 4) * (multifluidPressure2D U +
      multifluidPiInfOf (U 4) (U 5)) / U 0) :
    HasFDerivAt multifluidFluxX2D
      (Matrix.toLin'
        (multifluidMatrixA21 (multifluidGammaOf (U 4)) (multifluidVelX2D U) (multifluidVelY2D U)
          (multifluidPressure2D U) c + multifluidB2D U)).toContinuousLinearMap U := by
  have hpi := hasFDerivAt_pi.mpr (hasFDerivAt_multifluidFluxX2D_comp hρ hΓ hΓ1 hc2)
  have heq : ContinuousLinearMap.pi (fun i : Fin 6 ↦
      (proj6 i).comp (Matrix.toLin'
        (multifluidMatrixA21 (multifluidGammaOf (U 4)) (multifluidVelX2D U) (multifluidVelY2D U)
          (multifluidPressure2D U) c + multifluidB2D U)).toContinuousLinearMap) =
      (Matrix.toLin'
        (multifluidMatrixA21 (multifluidGammaOf (U 4)) (multifluidVelX2D U) (multifluidVelY2D U)
          (multifluidPressure2D U) c + multifluidB2D U)).toContinuousLinearMap := by
    ext v i; rfl
  rw [← heq]; exact hpi

/-- Exact 2-D $x$-direction Fréchet Jacobian identity
$\mathcal{A}^{\bm{F}}(\bm{U}) = \frac{\partial \bm{F}}{\partial \bm{U}} - B(\bm{U})$
(`nonconsMatrix multifluidFluxX2D multifluidB2D U = multifluidMatrixA21 ...`). -/
theorem nonconsMatrix_multifluidFluxX2D_eq_of_sq {U : Fin 6 → ℝ} (hρ : U 0 ≠ 0) (hΓ : U 4 ≠ 0)
    (hΓ1 : U 4 + 1 ≠ 0) {c : ℝ} (hc2 : c ^ 2 = multifluidGammaOf (U 4) * (multifluidPressure2D U +
      multifluidPiInfOf (U 4) (U 5)) / U 0) :
    nonconsMatrix multifluidFluxX2D multifluidB2D U =
      multifluidMatrixA21 (multifluidGammaOf (U 4)) (multifluidVelX2D U) (multifluidVelY2D U)
        (multifluidPressure2D U) c := by
  rw [nonconsMatrix_def,
    NumericalAnalysis.jacobianMatrix_of_hasFDerivAt
      (hasFDerivAt_multifluidFluxX2D hρ hΓ hΓ1 hc2)]
  change LinearMap.toMatrix' (Matrix.toLin'
    (multifluidMatrixA21 (multifluidGammaOf (U 4)) (multifluidVelX2D U) (multifluidVelY2D U)
      (multifluidPressure2D U) c + multifluidB2D U)) - multifluidB2D U = _
  rw [LinearMap.toMatrix'_toLin', add_sub_cancel_right]

/-- For every physically admissible 2-D state (`IsAdmissibleMultifluid2D U`), the $x$-direction
nonconservative Jacobian `nonconsMatrix multifluidFluxX2D multifluidB2D U` equals `\label{A21}`. -/
theorem nonconsMatrix_multifluidFluxX2D_eq_of_isAdmissible {U : Fin 6 → ℝ}
    (hU : IsAdmissibleMultifluid2D U) :
    nonconsMatrix multifluidFluxX2D multifluidB2D U =
      multifluidMatrixA21 (multifluidGammaOf (U 4)) (multifluidVelX2D U) (multifluidVelY2D U)
        (multifluidPressure2D U) (multifluidSoundSpeed2D U) :=
  nonconsMatrix_multifluidFluxX2D_eq_of_sq hU.rho_pos.ne' hU.capGamma_pos.ne'
    (by linarith [hU.capGamma_pos]) hU.sq_soundSpeed

private lemma multifluidSwapMatrix_mulVec (x : Fin 6 → ℝ) :
    multifluidSwapMatrix *ᵥ x = ![x 0, x 2, x 1, x 3, x 4, x 5] := by
  ext i; fin_cases i <;> simp [multifluidSwapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

private lemma multifluidFluxY2D_eq_swap_comp (x : Fin 6 → ℝ) :
    multifluidFluxY2D x =
      multifluidSwapMatrix *ᵥ multifluidFluxX2D (multifluidSwapMatrix *ᵥ x) := by
  rw [multifluidSwapMatrix_mulVec, multifluidSwapMatrix_mulVec]
  ext i; fin_cases i <;>
    simp [multifluidFluxY2D_def, multifluidFluxX2D_def, multifluidPressure2D_def,
      mul_comm, add_comm]

/-- Exact 2-D $y$-direction Fréchet Jacobian identity (Remark 5.2):
$\mathcal{A}^{\bm{G}}(\bm{U}) = \frac{\partial \bm{G}}{\partial \bm{U}} - C(\bm{U})$ equals
`multifluidMatrixAG2D`. -/
theorem nonconsMatrix_multifluidFluxY2D_eq_of_isAdmissible {U : Fin 6 → ℝ}
    (hU : IsAdmissibleMultifluid2D U) :
    nonconsMatrix multifluidFluxY2D multifluidC2D U =
      multifluidMatrixAG2D (multifluidGammaOf (U 4)) (multifluidVelX2D U) (multifluidVelY2D U)
        (multifluidPressure2D U) (multifluidSoundSpeed2D U) := by
  let S := multifluidSwapMatrix
  let V := S *ᵥ U
  have hV : V = ![U 0, U 2, U 1, U 3, U 4, U 5] := multifluidSwapMatrix_mulVec U
  have hV0 : V 0 = U 0 := congrFun hV 0
  have hV1 : V 1 = U 2 := congrFun hV 1
  have hV2 : V 2 = U 1 := congrFun hV 2
  have hV3 : V 3 = U 3 := congrFun hV 3
  have hV4 : V 4 = U 4 := congrFun hV 4
  have hV5 : V 5 = U 5 := congrFun hV 5
  have hVp : multifluidPressure2D V = multifluidPressure2D U := by
    rw [multifluidPressure2D_def, multifluidPressure2D_def, hV0, hV1, hV2, hV3, hV4, hV5,
      add_comm (U 2 ^ 2) (U 1 ^ 2)]
  have hVc : multifluidSoundSpeed2D V = multifluidSoundSpeed2D U := by
    rw [multifluidSoundSpeed2D_def, multifluidSoundSpeed2D_def, hV0, hV4, hV5, hVp]
  have hVadm : IsAdmissibleMultifluid2D V := by
    rw [isAdmissibleMultifluid2D_iff, hV0, hV4, hV5, hVp]; exact hU
  have hX := hasFDerivAt_multifluidFluxX2D hVadm.rho_pos.ne' hVadm.capGamma_pos.ne'
    (by linarith [hVadm.capGamma_pos]) hVadm.sq_soundSpeed
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' S)
  let A := multifluidMatrixA21 (multifluidGammaOf (V 4)) (multifluidVelX2D V) (multifluidVelY2D V)
    (multifluidPressure2D V) (multifluidSoundSpeed2D V)
  have hL : HasFDerivAt (fun x : Fin 6 → ℝ ↦ S *ᵥ x) L U := L.hasFDerivAt
  have hR : HasFDerivAt (fun y : Fin 6 → ℝ ↦ S *ᵥ y) L (multifluidFluxX2D V) := L.hasFDerivAt
  have hComp : HasFDerivAt multifluidFluxY2D
      (L.comp ((Matrix.toLin' (A + multifluidB2D V)).toContinuousLinearMap.comp L)) U := by
    rw [show multifluidFluxY2D = fun x ↦ S *ᵥ multifluidFluxX2D (S *ᵥ x) from
      funext multifluidFluxY2D_eq_swap_comp]
    exact hR.comp U (hX.comp U hL)
  rw [nonconsMatrix_def, NumericalAnalysis.jacobianMatrix_of_hasFDerivAt hComp]
  have hmat : LinearMap.toMatrix'
      (L.comp ((Matrix.toLin' (A + multifluidB2D V)).toContinuousLinearMap.comp L)).toLinearMap =
      S * (A + multifluidB2D V) * S := by
    change LinearMap.toMatrix'
      ((Matrix.toLin' S).comp ((Matrix.toLin' (A + multifluidB2D V)).comp (Matrix.toLin' S))) = _
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_toLin', Matrix.mul_assoc]
  rw [hmat, Matrix.mul_add, Matrix.add_mul]
  have hVx : multifluidVelX2D V = multifluidVelY2D U := by
    rw [multifluidVelX2D_def, multifluidVelY2D_def, hV0, hV1]
  have hVy : multifluidVelY2D V = multifluidVelX2D U := by
    rw [multifluidVelY2D_def, multifluidVelX2D_def, hV0, hV2]
  have hSB : S * multifluidB2D V * S = multifluidC2D U := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;>
      simp [S, multifluidSwapMatrix, multifluidB2D_def, multifluidC2D_def, hVx]
  rw [hSB, add_sub_cancel_right, multifluidMatrixAG2D]
  dsimp only [A]
  rw [hV4, hVx, hVy, hVp, hVc]

/-- 2-D $x$-interface arithmetic average state $(\hat\gamma, \hat u, \hat v, \hat p, \hat c)$
computed from adjacent conservative cell averages `UL, UR : Fin 6 → ℝ` (Appendix A.2, lines
1027–1038, using $v = (\rho v)/\rho$). -/
noncomputable def multifluidAvg2DX (UL UR : Fin 6 → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let γHat := (multifluidGammaOf (UL 4) + multifluidGammaOf (UR 4)) / 2
  let uHat := (multifluidVelX2D UL + multifluidVelX2D UR) / 2
  let vHat := (multifluidVelY2D UL + multifluidVelY2D UR) / 2
  let pHat := (multifluidPressure2D UL + multifluidPressure2D UR) / 2
  let ρHat := (UL 0 + UR 0) / 2
  let piInfHat := (multifluidPiInfOf (UL 4) (UL 5) + multifluidPiInfOf (UR 4) (UR 5)) / 2
  (γHat, uHat, vHat, pHat, Real.sqrt (γHat * (pHat + piInfHat) / ρHat))

@[simp] theorem multifluidAvg2DX_self (U : Fin 6 → ℝ) :
    multifluidAvg2DX U U = (multifluidGammaOf (U 4), multifluidVelX2D U, multifluidVelY2D U,
      multifluidPressure2D U, multifluidSoundSpeed2D U) := by
  simp [multifluidAvg2DX, multifluidSoundSpeed2D_def]

/-- Right eigenvector matrix $R_{\jph,k}$ of the 2-D $x$-direction multifluid Jacobian
`\label{A21}` (Appendix A.2, lines 1047–1049). -/
def multifluidR2DX (γHat uHat vHat pHat cHat : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![ ![1, 1, 0, 0, 0, 1],
       ![uHat - cHat, uHat, 0, 0, 0, uHat + cHat],
       ![vHat, vHat, 1, 0, 0, vHat],
       ![cHat ^ 2 / (γHat - 1) + (uHat ^ 2 + vHat ^ 2) / 2 - uHat * cHat,
         (uHat ^ 2 + vHat ^ 2) / 2, vHat, pHat, 0,
         cHat ^ 2 / (γHat - 1) + (uHat ^ 2 + vHat ^ 2) / 2 + uHat * cHat],
       ![0, 0, 0, 1, 1, 0],
       ![0, 0, 0, 0, -pHat, 0] ]
/-- Unscaled ($2\hat c^2$-multiplied) repaired inverse eigenvector matrix for 2-D multifluids. -/
def multifluidRInv2DXUnscaled (γHat uHat vHat pHat cHat : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![ ![(γHat - 1) * (uHat ^ 2 + vHat ^ 2) / 2 + uHat * cHat, -cHat - (γHat - 1) * uHat,
         (1 - γHat) * vHat, γHat - 1, (1 - γHat) * pHat, 1 - γHat],
       ![2 * cHat ^ 2 - (γHat - 1) * (uHat ^ 2 + vHat ^ 2), 2 * (γHat - 1) * uHat,
         2 * (γHat - 1) * vHat, 2 * (1 - γHat), 2 * (γHat - 1) * pHat, 2 * (γHat - 1)],
       ![-2 * cHat ^ 2 * vHat, 0, 2 * cHat ^ 2, 0, 0, 0],
       ![0, 0, 0, 0, 2 * cHat ^ 2, 2 * cHat ^ 2 / pHat],
       ![0, 0, 0, 0, 0, -(2 * cHat ^ 2 / pHat)],
       ![(γHat - 1) * (uHat ^ 2 + vHat ^ 2) / 2 - uHat * cHat, cHat - (γHat - 1) * uHat,
         (1 - γHat) * vHat, γHat - 1, (1 - γHat) * pHat, 1 - γHat] ]

/-- Repaired $6 \times 6$ inverse eigenvector matrix $R_{\jph,k}^{-1}$ restoring the omitted
fifth row $\frac{1}{2\hat c^2}(0, 0, 0, 0, 0, -2\hat c^2 / \hat p)$ (Appendix A.2, lines
1050–1056). -/
def multifluidRInv2DX (γHat uHat vHat pHat cHat : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / (2 * cHat ^ 2)) • multifluidRInv2DXUnscaled γHat uHat vHat pHat cHat

/-- Printed $5 \times 6$ matrix $R_{\jph,k}^{-1}$ verbatim from Appendix A.2 (lines 1050–1056),
which omits the fifth row and therefore fails to be square. -/
def multifluidRInv2DXPrinted (γHat uHat vHat pHat cHat : ℝ) : Matrix (Fin 5) (Fin 6) ℝ :=
  (1 / (2 * cHat ^ 2)) • Matrix.of fun i j ↦
    multifluidRInv2DXUnscaled γHat uHat vHat pHat cHat
      (if i.1 < 4 then ⟨i.1, by omega⟩ else 5) j

/-- Characteristic wave speeds $(\hat u - \hat c, \hat u, \hat u, \hat u, \hat u, \hat u + \hat c)$
of the 2-D $x$-direction multifluid Jacobian `\label{A21}`. -/
def multifluidEigvals2DX (uHat cHat : ℝ) : Fin 6 → ℝ :=
  ![uHat - cHat, uHat, uHat, uHat, uHat, uHat + cHat]
/-- 2-D $y$-direction right eigenvector matrix $R_{j,\kph} = S\,R_{\jph,k}^{(u \leftrightarrow v)}$
(Remark 5.2). -/
def multifluidR2DY (γHat uHat vHat pHat cHat : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  multifluidSwapMatrix * multifluidR2DX γHat vHat uHat pHat cHat
/-- 2-D $y$-direction inverse eigenvector matrix
$R_{j,\kph}^{-1} = (R_{\jph,k}^{(u \leftrightarrow v)})^{-1}\,S$ (Remark 5.2). -/
def multifluidRInv2DY (γHat uHat vHat pHat cHat : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  multifluidRInv2DX γHat vHat uHat pHat cHat * multifluidSwapMatrix
/-- Characteristic wave speeds $(\hat v - \hat c, \hat v, \hat v, \hat v, \hat v, \hat v + \hat c)$
of the 2-D $y$-direction multifluid Jacobian $\mathcal{A}^{\bm{G}}$. -/
def multifluidEigvals2DY (vHat cHat : ℝ) : Fin 6 → ℝ :=
  multifluidEigvals2DX vHat cHat

private lemma multifluidRInv2DXUnscaled_mul_row012 {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    {i j : Fin 6} (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    (multifluidRInv2DXUnscaled γHat uHat vHat pHat cHat *
        multifluidR2DX γHat uHat vHat pHat cHat) i j =
      (2 * cHat ^ 2) * (if i = j then (1 : ℝ) else 0) := by
  have hsub : γHat - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hsub' : -1 + γHat ≠ 0 := fun h ↦ hγ (by linarith)
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  rcases hi with rfl | rfl | rfl <;> fin_cases j <;>
    simp [multifluidRInv2DXUnscaled, multifluidR2DX] <;> field_simp [hsub, hsub'] <;> ring

private lemma multifluidRInv2DXUnscaled_mul_row345 {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    (hp : pHat ≠ 0) {i j : Fin 6} (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    (multifluidRInv2DXUnscaled γHat uHat vHat pHat cHat *
        multifluidR2DX γHat uHat vHat pHat cHat) i j =
      (2 * cHat ^ 2) * (if i = j then (1 : ℝ) else 0) := by
  have hsub : γHat - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hsub' : -1 + γHat ≠ 0 := fun h ↦ hγ (by linarith)
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  rcases hi with rfl | rfl | rfl <;> fin_cases j <;>
    simp [multifluidRInv2DXUnscaled, multifluidR2DX] <;> field_simp [hsub, hsub', hp] <;> ring

/-- Exact 2-D left-inverse identity $R_{\jph,k}^{-1} R_{\jph,k} = I_6$ for all
$\hat\gamma \neq 1$, $\hat p \neq 0$, and $\hat c \neq 0$. -/
theorem multifluidRInv2DX_mul_multifluidR2DX {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    (hp : pHat ≠ 0) (hc : cHat ≠ 0) :
    multifluidRInv2DX γHat uHat vHat pHat cHat *
      multifluidR2DX γHat uHat vHat pHat cHat = 1 := by
  have h2c : 2 * cHat ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  apply smul_right_injective (Matrix (Fin 6) (Fin 6) ℝ) h2c
  dsimp only
  rw [multifluidRInv2DX, Matrix.smul_mul, smul_smul, mul_one_div_cancel h2c, one_smul]
  ext i j
  change (multifluidRInv2DXUnscaled γHat uHat vHat pHat cHat *
      multifluidR2DX γHat uHat vHat pHat cHat) i j =
    (2 * cHat ^ 2) * (if i = j then (1 : ℝ) else 0)
  fin_cases i <;> first
    | exact multifluidRInv2DXUnscaled_mul_row012 hγ (by decide)
    | exact multifluidRInv2DXUnscaled_mul_row345 hγ hp (by decide)

/-- Exact 2-D right-inverse identity $R_{\jph,k} R_{\jph,k}^{-1} = I_6$ for all
$\hat\gamma \neq 1$, $\hat p \neq 0$, and $\hat c \neq 0$. -/
theorem multifluidR2DX_mul_multifluidRInv2DX {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    (hp : pHat ≠ 0) (hc : cHat ≠ 0) :
    multifluidR2DX γHat uHat vHat pHat cHat *
      multifluidRInv2DX γHat uHat vHat pHat cHat = 1 :=
  mul_eq_one_comm.mp (multifluidRInv2DX_mul_multifluidR2DX hγ hp hc)

private lemma multifluidMatrixA21_mul_R2DX_row012 {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    {i j : Fin 6} (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    (multifluidMatrixA21 γHat uHat vHat pHat cHat *
        multifluidR2DX γHat uHat vHat pHat cHat) i j =
      (multifluidR2DX γHat uHat vHat pHat cHat *
        Matrix.diagonal (multifluidEigvals2DX uHat cHat)) i j := by
  have hsub : γHat - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hsub' : -1 + γHat ≠ 0 := fun h ↦ hγ (by linarith)
  rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.mul_diagonal]
  rcases hi with rfl | rfl | rfl <;> fin_cases j <;>
    simp [multifluidMatrixA21, multifluidR2DX, multifluidEigvals2DX] <;>
    field_simp [hsub, hsub'] <;> ring

private lemma multifluidMatrixA21_mul_R2DX_row345 {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    {i j : Fin 6} (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    (multifluidMatrixA21 γHat uHat vHat pHat cHat *
        multifluidR2DX γHat uHat vHat pHat cHat) i j =
      (multifluidR2DX γHat uHat vHat pHat cHat *
        Matrix.diagonal (multifluidEigvals2DX uHat cHat)) i j := by
  have hsub : γHat - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hsub' : 1 - γHat ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hsub'' : -1 + γHat ≠ 0 := fun h ↦ hγ (by linarith)
  rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.mul_diagonal]
  rcases hi with rfl | rfl | rfl <;> fin_cases j <;>
    simp [multifluidMatrixA21, multifluidR2DX, multifluidEigvals2DX] <;>
    field_simp [hsub, hsub', hsub''] <;> ring

/-- Exact 2-D spectral intertwining $\widehat{\mathcal{A}}^{\,\bm{F}}_{\jph,k} R_{\jph,k} =
R_{\jph,k}\,\mathrm{diag}(\hat u - \hat c, \hat u, \hat u, \hat u, \hat u, \hat u + \hat c)$
for $\hat\gamma \neq 1$. -/
theorem multifluidMatrixA21_mul_multifluidR2DX {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1) :
    multifluidMatrixA21 γHat uHat vHat pHat cHat *
        multifluidR2DX γHat uHat vHat pHat cHat =
      multifluidR2DX γHat uHat vHat pHat cHat *
        Matrix.diagonal (multifluidEigvals2DX uHat cHat) := by
  ext i j
  fin_cases i <;> first
    | exact multifluidMatrixA21_mul_R2DX_row012 hγ (by decide)
    | exact multifluidMatrixA21_mul_R2DX_row345 hγ (by decide)

/-- Exact 2-D $x$-direction spectral diagonalization
$R_{\jph,k}^{-1} \widehat{\mathcal{A}}^{\,\bm{F}}_{\jph,k} R_{\jph,k} =
\mathrm{diag}(\hat u - \hat c, \hat u, \hat u, \hat u, \hat u, \hat u + \hat c)$ for all
$\hat\gamma \neq 1$, $\hat p \neq 0$, and $\hat c \neq 0$. -/
theorem multifluidRInv2DX_mul_multifluidMatrixA21_mul_multifluidR2DX
    {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1) (hp : pHat ≠ 0) (hc : cHat ≠ 0) :
    multifluidRInv2DX γHat uHat vHat pHat cHat *
        multifluidMatrixA21 γHat uHat vHat pHat cHat *
        multifluidR2DX γHat uHat vHat pHat cHat =
      Matrix.diagonal (multifluidEigvals2DX uHat cHat) := by
  rw [Matrix.mul_assoc, multifluidMatrixA21_mul_multifluidR2DX hγ, ← Matrix.mul_assoc,
    multifluidRInv2DX_mul_multifluidR2DX hγ hp hc, Matrix.one_mul]

/-- Exact 2-D $y$-direction right-inverse identity $R_{j,\kph} R_{j,\kph}^{-1} = I_6$. -/
theorem multifluidR2DY_mul_multifluidRInv2DY {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    (hp : pHat ≠ 0) (hc : cHat ≠ 0) :
    multifluidR2DY γHat uHat vHat pHat cHat *
      multifluidRInv2DY γHat uHat vHat pHat cHat = 1 := by
  rw [multifluidR2DY, multifluidRInv2DY, Matrix.mul_assoc,
    ← Matrix.mul_assoc (multifluidR2DX γHat vHat uHat pHat cHat),
    multifluidR2DX_mul_multifluidRInv2DX hγ hp hc, Matrix.one_mul,
    multifluidSwapMatrix_mul_self]

/-- Exact 2-D $y$-direction left-inverse identity $R_{j,\kph}^{-1} R_{j,\kph} = I_6$. -/
theorem multifluidRInv2DY_mul_multifluidR2DY {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1)
    (hp : pHat ≠ 0) (hc : cHat ≠ 0) :
    multifluidRInv2DY γHat uHat vHat pHat cHat *
      multifluidR2DY γHat uHat vHat pHat cHat = 1 := by
  rw [multifluidRInv2DY, multifluidR2DY, Matrix.mul_assoc,
    ← Matrix.mul_assoc multifluidSwapMatrix multifluidSwapMatrix,
    multifluidSwapMatrix_mul_self, Matrix.one_mul,
    multifluidRInv2DX_mul_multifluidR2DX hγ hp hc]

/-- Exact 2-D $y$-direction spectral diagonalization
$R_{j,\kph}^{-1} \widehat{\mathcal{A}}^{\,\bm{G}}_{j,\kph} R_{j,\kph} =
\mathrm{diag}(\hat v - \hat c, \hat v, \hat v, \hat v, \hat v, \hat v + \hat c)$ for all
$\hat\gamma \neq 1$, $\hat p \neq 0$, and $\hat c \neq 0$. -/
theorem multifluidRInv2DY_mul_multifluidMatrixAG2D_mul_multifluidR2DY
    {γHat uHat vHat pHat cHat : ℝ} (hγ : γHat ≠ 1) (hp : pHat ≠ 0) (hc : cHat ≠ 0) :
    multifluidRInv2DY γHat uHat vHat pHat cHat *
        multifluidMatrixAG2D γHat uHat vHat pHat cHat *
        multifluidR2DY γHat uHat vHat pHat cHat =
      Matrix.diagonal (multifluidEigvals2DY vHat cHat) := by
  have hS := multifluidSwapMatrix_mul_self
  calc
    multifluidRInv2DY γHat uHat vHat pHat cHat *
        multifluidMatrixAG2D γHat uHat vHat pHat cHat *
        multifluidR2DY γHat uHat vHat pHat cHat
      = multifluidRInv2DX γHat vHat uHat pHat cHat * (multifluidSwapMatrix *
          multifluidSwapMatrix) * multifluidMatrixA21 γHat vHat uHat pHat cHat *
          (multifluidSwapMatrix * multifluidSwapMatrix) *
          multifluidR2DX γHat vHat uHat pHat cHat := by
        simp only [multifluidRInv2DY, multifluidMatrixAG2D, multifluidR2DY, Matrix.mul_assoc]
    _ = multifluidRInv2DX γHat vHat uHat pHat cHat *
          multifluidMatrixA21 γHat vHat uHat pHat cHat *
          multifluidR2DX γHat vHat uHat pHat cHat := by rw [hS, Matrix.mul_one, Matrix.mul_one]
    _ = Matrix.diagonal (multifluidEigvals2DY vHat cHat) :=
        multifluidRInv2DX_mul_multifluidMatrixA21_mul_multifluidR2DX hγ hp hc

/-- Erratum #3 compiling counterexample (Appendix A.2, lines 1050–1056): on the concrete
Example 3 ambient air state $(\hat\gamma, \hat u, \hat v, \hat p, \hat c) =
(7/5, 0, 0, 1, \sqrt{7/5})$, the printed $5 \times 6$ matrix `multifluidRInv2DXPrinted` has
the nonzero vector $w = (0, 0, 0, 0, 1, -1)^\top$ in its right kernel, so no $6 \times 5$ left
inverse $L$ can satisfy $L \cdot R_{\mathrm{printed}}^{-1} = I_6$. -/
theorem not_exists_left_inv_multifluidRInv2DXPrinted :
    ∀ L : Matrix (Fin 6) (Fin 5) ℝ,
      L * multifluidRInv2DXPrinted (7 / 5) 0 0 1 (Real.sqrt (7 / 5)) ≠ 1 := by
  intro L hEq
  let w : Fin 6 → ℝ := ![0, 0, 0, 0, 1, -1]
  have hker : multifluidRInv2DXPrinted (7 / 5) 0 0 1 (Real.sqrt (7 / 5)) *ᵥ w = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    fin_cases i <;> simp [multifluidRInv2DXPrinted, multifluidRInv2DXUnscaled, w]
  have hw := congrArg (· *ᵥ w) hEq
  rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero, Matrix.one_mulVec] at hw
  have h4 := congrFun hw 4
  norm_num [w] at h4

end MultifluidEigensystem2D

end Papers.arxiv_2405_01929
