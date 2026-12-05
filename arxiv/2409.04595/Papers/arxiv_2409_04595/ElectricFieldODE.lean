/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04595.DiracMatrices
public import Papers.arxiv_2409_04595.RVFunctions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Electric-Field Valley Dirac ODEs, Gauge Transformations, and $R,V$ General Solution

Formalization of Section II (`\label{sec:Analytical solutions}`, lines 184–250) of
`manuscript.tex`: shifted coordinates $\alpha = \varepsilon + F x$
and
$\xi = \varepsilon/F + x$, sublattice-$A$ elimination, second-order $x$-ODE and $\xi$-ODE, two-stage
exponential gauge transformations reducing to the $R,V$ ODE, IVP uniqueness, reality symmetry,
Wronskian conservation, and the general two-parameter $R,V$ spinor solution `rvFieldSpinor`.

## Formalization Notes

1. `manuscript.tex` line 186 prints
   $\pm (F \kappa_y / \alpha + \kappa_y^2 - \alpha^2) \phi_B$, giving wrong
$+\kappa_y^2 - \alpha^2$ in valley $\mathbf{K}$ (line 191 restores $\mp \kappa_y^2 \pm F^2 \xi^2$).
   Disproved in `erratum_phiB_second_order_x_literal_K_valley` and repaired in
   `SolvesValleyDirac.phiB_second_order_x_ode`.
-/

public section

open Complex
open scoped ComplexConjugate

namespace Papers.arxiv_2409_04595

private lemma deriv_rvSeries_second_deriv_eq (μ ν lam a₀ a₂ z : ℂ) :
    deriv (deriv (rvSeries μ ν lam a₀ a₂)) z =
      rvDerivDivZ μ ν lam a₀ a₂ z + z * deriv (rvDerivDivZ μ ν lam a₀ a₂) z := by
  rw [show deriv (rvSeries μ ν lam a₀ a₂) = fun w ↦ w * rvDerivDivZ μ ν lam a₀ a₂ w from
    funext (deriv_rvSeries_eq_mul_rvDerivDivZ μ ν lam a₀ a₂)]
  simpa [one_mul] using
    ((hasDerivAt_id' z).fun_mul (differentiable_rvDerivDivZ μ ν lam a₀ a₂ z).hasDerivAt).deriv
section CoordinatesAndParams

/-- Local potential energy $\alpha(x) = \varepsilon + F x$ in the uniform electric field $F$. -/
def localPotential (F ε x : ℝ) : ℝ := ε + F * x
/-- Defining formula for `Papers.arxiv_2409_04595.localPotential`. -/
theorem localPotential_def (F ε x : ℝ) : localPotential F ε x = ε + F * x := (rfl)
/-- Shifted electric coordinate $\xi(x) = \varepsilon / F + x$. -/
noncomputable def shiftedCoord (F ε x : ℝ) : ℝ := ε / F + x
/-- Defining formula for `Papers.arxiv_2409_04595.shiftedCoord`. -/
theorem shiftedCoord_def (F ε x : ℝ) : shiftedCoord F ε x = ε / F + x := (rfl)
/-- Upper stripe boundary coordinate $\xi_1 = \varepsilon / F + L / 2$. -/
noncomputable def xiUpper (F ε L : ℝ) : ℝ := ε / F + L / 2
/-- Defining formula for `Papers.arxiv_2409_04595.xiUpper`. -/
theorem xiUpper_def (F ε L : ℝ) : xiUpper F ε L = ε / F + L / 2 := (rfl)
/-- Lower stripe boundary coordinate $\xi_2 = \varepsilon / F - L / 2$. -/
noncomputable def xiLower (F ε L : ℝ) : ℝ := ε / F - L / 2
/-- Defining formula for `Papers.arxiv_2409_04595.xiLower`. -/
theorem xiLower_def (F ε L : ℝ) : xiLower F ε L = ε / F - L / 2 := (rfl)
theorem shiftedCoord_upper (F ε L : ℝ) : shiftedCoord F ε (L / 2) = xiUpper F ε L := by
  rw [shiftedCoord_def, xiUpper_def]
theorem shiftedCoord_lower (F ε L : ℝ) : shiftedCoord F ε (-L / 2) = xiLower F ε L := by
  rw [shiftedCoord_def, xiLower_def]; ring
@[simp] theorem shiftedCoord_at_neg_div (F ε : ℝ) : shiftedCoord F ε (-(ε / F)) = 0 := by
  rw [shiftedCoord_def]; ring
@[simp] theorem xiUpper_sub_xiLower (F ε L : ℝ) : xiUpper F ε L - xiLower F ε L = L := by
  rw [xiUpper_def, xiLower_def]; ring
/-- Relation $F \xi(x) = \alpha(x)$ for $F \neq 0$. -/
@[simp] theorem mul_shiftedCoord (ε x : ℝ) {F : ℝ} (hF : F ≠ 0) :
    F * shiftedCoord F ε x = localPotential F ε x := by
  rw [shiftedCoord_def, localPotential_def]; field_simp [hF]
/-- Difference of squared boundary coordinates: $(F / 2)(\xi_1^2 - \xi_2^2) = \varepsilon L$ for
$F \neq 0$. -/
@[simp] theorem half_field_mul_xiUpper_sq_sub_xiLower_sq {F : ℝ} (ε L : ℝ) (hF : F ≠ 0) :
    (F / 2) * (xiUpper F ε L ^ 2 - xiLower F ε L ^ 2) = ε * L := by
  rw [xiUpper_def, xiLower_def]; field_simp [hF]; ring
/-- First parameter $\mu = 2 \kappa_y$ in the $R,V$ equation. -/
def rvParamMu (κ_y : ℝ) : ℂ := 2 * (κ_y : ℂ)
/-- Defining formula for `Papers.arxiv_2409_04595.rvParamMu`. -/
theorem rvParamMu_def (κ_y : ℝ) : rvParamMu κ_y = 2 * (κ_y : ℂ) := (rfl)
/-- Second parameter $\nu = 2 i F$ in the $R,V$ equation. -/
def rvParamNu (F : ℝ) : ℂ := 2 * I * (F : ℂ)
/-- Defining formula for `Papers.arxiv_2409_04595.rvParamNu`. -/
theorem rvParamNu_def (F : ℝ) : rvParamNu F = 2 * I * (F : ℂ) := (rfl)
/-- Third parameter $\lambda = 2 i \kappa_y F$ in the $R,V$ equation. -/
def rvParamLambda (F κ_y : ℝ) : ℂ := 2 * I * (κ_y : ℂ) * (F : ℂ)
/-- Defining formula for `Papers.arxiv_2409_04595.rvParamLambda`. -/
theorem rvParamLambda_def (F κ_y : ℝ) : rvParamLambda F κ_y = 2 * I * (κ_y : ℂ) * (F : ℂ) := (rfl)
@[simp] theorem rvParamNu_ne_zero_iff (F : ℝ) : rvParamNu F ≠ 0 ↔ F ≠ 0 := by
  rw [rvParamNu_def]; simp [Complex.I_ne_zero, Complex.ofReal_eq_zero]
@[simp] theorem rvParamLambda_ne_zero_iff (F κ_y : ℝ) :
    rvParamLambda F κ_y ≠ 0 ↔ κ_y ≠ 0 ∧ F ≠ 0 := by
  rw [rvParamLambda_def]; simp [Complex.I_ne_zero, Complex.ofReal_eq_zero]
@[simp] theorem star_rvParamMu (κ_y : ℝ) : starRingEnd ℂ (rvParamMu κ_y) = rvParamMu κ_y := by
  rw [rvParamMu_def, map_mul, map_ofNat, Complex.conj_ofReal]
@[simp] theorem star_rvParamNu (F : ℝ) : starRingEnd ℂ (rvParamNu F) = -rvParamNu F := by
  rw [rvParamNu_def, map_mul, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
@[simp] theorem star_rvParamLambda (F κ_y : ℝ) :
    starRingEnd ℂ (rvParamLambda F κ_y) = -rvParamLambda F κ_y := by
  rw [rvParamLambda_def, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal]; ring

end CoordinatesAndParams

section GeneralODEAndErratum

/-- Pointwise first derivative of sublattice component $\phi_A(x) = \psi(x)_0$ along any
solution of `SolvesValleyDirac v F κ_y ε ψ`. -/
theorem SolvesValleyDirac.hasDerivAt_phiA {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) (x : ℝ) :
    HasDerivAt (fun t ↦ ψ t 0)
      (-(v.sign * κ_y : ℂ) * ψ x 0 + I * (localPotential F ε x : ℂ) * ψ x 1) x := by
  obtain ⟨φA', _, hdA, _, heqA, _⟩ := (solvesValleyDirac_iff_components v F κ_y ε ψ).mp h x
  have hA : φA' = -(v.sign * κ_y : ℂ) * ψ x 0 + I * (localPotential F ε x : ℂ) * ψ x 1 := by
    rw [localPotential_def]; linear_combination heqA
  exact hA ▸ hdA
/-- Pointwise first derivative of sublattice component $\phi_B(x) = \psi(x)_1$ along any
solution of `SolvesValleyDirac v F κ_y ε ψ`. -/
theorem SolvesValleyDirac.hasDerivAt_phiB {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) (x : ℝ) :
    HasDerivAt (fun t ↦ ψ t 1)
      ((v.sign * κ_y : ℂ) * ψ x 1 + I * (localPotential F ε x : ℂ) * ψ x 0) x := by
  obtain ⟨_, φB', _, hdB, _, heqB⟩ := (solvesValleyDirac_iff_components v F κ_y ε ψ).mp h x
  have hB : φB' = (v.sign * κ_y : ℂ) * ψ x 1 + I * (localPotential F ε x : ℂ) * ψ x 0 := by
    rw [localPotential_def]; linear_combination heqB
  exact hB ▸ hdB
/-- Global differentiability of $\phi_A(x) = \psi(x)_0$ for any `SolvesValleyDirac` solution. -/
theorem SolvesValleyDirac.differentiable_phiA {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) : Differentiable ℝ (fun t ↦ ψ t 0) :=
  fun x ↦ (h.hasDerivAt_phiA x).differentiableAt
/-- Global differentiability of $\phi_B(x) = \psi(x)_1$ for any `SolvesValleyDirac` solution. -/
theorem SolvesValleyDirac.differentiable_phiB {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) : Differentiable ℝ (fun t ↦ ψ t 1) :=
  fun x ↦ (h.hasDerivAt_phiB x).differentiableAt
private lemma hasDerivAt_localPotential_ofReal (F ε x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (localPotential F ε t : ℂ)) (F : ℂ) x := by
  simpa [localPotential_def] using
    ((hasDerivAt_const x ε).add ((hasDerivAt_id' x).const_mul F)).ofReal_comp
private lemma SolvesValleyDirac.hasDerivAt_deriv_phiA {v : Valley} {F κ_y ε : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v F κ_y ε ψ) (x : ℝ) :
    HasDerivAt (deriv (fun t ↦ ψ t 0))
      (((v.sign * κ_y : ℂ) ^ 2 - (localPotential F ε x : ℂ) ^ 2) * ψ x 0 + I * (F : ℂ) * ψ x 1)
      x := by
  rw [show deriv (fun t ↦ ψ t 0) = fun t ↦ -(v.sign * κ_y : ℂ) * ψ t 0 +
      I * (localPotential F ε t : ℂ) * ψ t 1 from funext fun t ↦ (h.hasDerivAt_phiA t).deriv]
  refine (((h.hasDerivAt_phiA x).const_mul _).add
    (((hasDerivAt_localPotential_ofReal F ε x).const_mul I).mul
      (h.hasDerivAt_phiB x))).congr_deriv ?_
  calc _ = ((↑v.sign * ↑κ_y) ^ 2 + Complex.I ^ 2 * ↑(localPotential F ε x) ^ 2) * ψ x 0 +
        I * ↑F * ψ x 1 := by ring
    _ = _ := by rw [Complex.I_sq]; ring
private lemma SolvesValleyDirac.hasDerivAt_deriv_phiB {v : Valley} {F κ_y ε : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v F κ_y ε ψ) (x : ℝ) :
    HasDerivAt (deriv (fun t ↦ ψ t 1))
      (((v.sign * κ_y : ℂ) ^ 2 - (localPotential F ε x : ℂ) ^ 2) * ψ x 1 + I * (F : ℂ) * ψ x 0)
      x := by
  rw [show deriv (fun t ↦ ψ t 1) = fun t ↦ (v.sign * κ_y : ℂ) * ψ t 1 +
      I * (localPotential F ε t : ℂ) * ψ t 0 from funext fun t ↦ (h.hasDerivAt_phiB t).deriv]
  refine (((h.hasDerivAt_phiB x).const_mul _).add
    (((hasDerivAt_localPotential_ofReal F ε x).const_mul I).mul
      (h.hasDerivAt_phiA x))).congr_deriv ?_
  calc _ = ((↑v.sign * ↑κ_y) ^ 2 + Complex.I ^ 2 * ↑(localPotential F ε x) ^ 2) * ψ x 1 +
        I * ↑F * ψ x 0 := by ring
    _ = _ := by rw [Complex.I_sq]; ring
/-- Global differentiability of `deriv (fun t ↦ ψ t 0)` for any `SolvesValleyDirac` solution. -/
theorem SolvesValleyDirac.differentiable_deriv_phiA {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) : Differentiable ℝ (deriv (fun t ↦ ψ t 0)) :=
  fun x ↦ (h.hasDerivAt_deriv_phiA x).differentiableAt
/-- Global differentiability of `deriv (fun t ↦ ψ t 1)` for any `SolvesValleyDirac` solution. -/
theorem SolvesValleyDirac.differentiable_deriv_phiB {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) : Differentiable ℝ (deriv (fun t ↦ ψ t 1)) :=
  fun x ↦ (h.hasDerivAt_deriv_phiB x).differentiableAt
/-- Algebraic elimination of $\phi_A$ in terms of $\phi_B$ and $\phi_B'$ where
$\alpha(x) = \varepsilon + F x \neq 0$. -/
theorem SolvesValleyDirac.phiA_eq_of_localPotential_ne_zero {v : Valley} {F κ_y ε : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v F κ_y ε ψ) {x : ℝ}
    (hα : localPotential F ε x ≠ 0) :
    ψ x 0 = (deriv (fun t ↦ ψ t 1) x - (v.sign * κ_y : ℂ) * ψ x 1) /
      (I * (localPotential F ε x : ℂ)) := by
  have hαc : (localPotential F ε x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [(h.hasDerivAt_phiB x).deriv]; field_simp [Complex.I_ne_zero, hαc]; ring
/-- **Repaired second-order $x$-ODE for $\phi_B$**: for `SolvesValleyDirac v F κ_y ε ψ` and
$\alpha(x) \neq 0$, $\phi_B'' - (F/\alpha)\phi_B' + (\mathrm{sign}(v) F \kappa_y / \alpha -
\kappa_y^2 + \alpha^2)\phi_B = 0$. -/
theorem SolvesValleyDirac.phiB_second_order_x_ode {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) {x : ℝ} (hα : localPotential F ε x ≠ 0) :
    deriv (deriv (fun t ↦ ψ t 1)) x -
        ((F : ℂ) / (localPotential F ε x : ℂ)) * deriv (fun t ↦ ψ t 1) x +
        (((v.sign * F * κ_y : ℝ) : ℂ) / (localPotential F ε x : ℂ) -
          (κ_y : ℂ) ^ 2 + (localPotential F ε x : ℂ) ^ 2) * ψ x 1 = 0 := by
  have hαc : (localPotential F ε x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hsign : (v.sign : ℂ) ^ 2 = 1 := by exact_mod_cast v.sign_sq
  rw [(h.hasDerivAt_deriv_phiB x).deriv, (h.hasDerivAt_phiB x).deriv]
  exact (mul_eq_zero.mp (show (localPotential F ε x : ℂ) * _ = 0 by
    field_simp [hαc]; push_cast; rw [hsign]; ring)).resolve_left hαc
/-- **Erratum disproof for the literal second-order $x$-ODE in valley $\mathbf{K}$**:
the literal source equation in line 186 displays $+\kappa_y^2 - \alpha^2$ instead of
$-\kappa_y^2 + \alpha^2$. On the concrete $F = 1 \neq 0, \kappa_y = 0, \varepsilon = 0$ solution
$\psi(x) = (i \sin(x^2 / 2), \cos(x^2 / 2))^T$ of `SolvesValleyDirac .K 1 0 0` at $x = 1$
(where $\alpha(1) = 1 \neq 0$), the literal equation evaluates to $-2 \cos(1/2) \neq 0$. -/
private lemma hasDerivAt_sin_quad (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.sin ((t : ℂ) ^ 2 / 2 - c))
      ((x : ℂ) * Complex.cos ((x : ℂ) ^ 2 / 2 - c)) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 / 2 - c) (x : ℂ) x := by
    convert (((hasDerivAt_pow 2 (x : ℂ)).div_const (2 : ℂ)).sub_const c).comp_ofReal using 1; ring
  convert (Complex.hasDerivAt_sin _).comp x hp using 1
  · ext t; simp
  · ring
private lemma hasDerivAt_cos_quad (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cos ((t : ℂ) ^ 2 / 2 - c))
      (-((x : ℂ) * Complex.sin ((x : ℂ) ^ 2 / 2 - c))) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 / 2 - c) (x : ℂ) x := by
    convert (((hasDerivAt_pow 2 (x : ℂ)).div_const (2 : ℂ)).sub_const c).comp_ofReal using 1; ring
  convert (Complex.hasDerivAt_cos _).comp x hp using 1
  · ext t; simp
  · ring
theorem erratum_phiB_second_order_x_literal_K_valley :
    let ψ : ℝ → Fin 2 → ℂ :=
      fun x ↦ ![I * Complex.sin ((x : ℂ) ^ 2 / 2), Complex.cos ((x : ℂ) ^ 2 / 2)]
    (1 : ℝ) ≠ 0 ∧ localPotential 1 0 1 ≠ 0 ∧ SolvesValleyDirac .K 1 0 0 ψ ∧
      deriv (deriv (fun t ↦ ψ t 1)) 1 -
          ((1 : ℂ) / (localPotential 1 0 1 : ℂ)) * deriv (fun t ↦ ψ t 1) 1 +
          (((Valley.K.sign * 1 * 0 : ℝ) : ℂ) / (localPotential 1 0 1 : ℂ) +
            (0 : ℂ) ^ 2 - (localPotential 1 0 1 : ℂ) ^ 2) * ψ 1 1 ≠ 0 := by
  intro ψ
  have hd_cos (x : ℝ) : HasDerivAt (fun t ↦ ψ t 1)
      (-((x : ℂ) * Complex.sin ((x : ℂ) ^ 2 / 2))) x := by
    simpa [ψ] using hasDerivAt_cos_quad 0 x
  have hd_sin (x : ℝ) : HasDerivAt (fun t ↦ ψ t 0)
      (I * ((x : ℂ) * Complex.cos ((x : ℂ) ^ 2 / 2))) x := by
    have h0 : HasDerivAt (fun t : ℝ ↦ I * Complex.sin ((t : ℂ) ^ 2 / 2 - 0))
        (I * ((x : ℂ) * Complex.cos ((x : ℂ) ^ 2 / 2 - 0))) x :=
      (hasDerivAt_sin_quad 0 x).const_mul I
    simpa [ψ] using h0
  have hsol : SolvesValleyDirac .K 1 0 0 ψ := by
    rw [solvesValleyDirac_iff_components]; intro x; refine ⟨_, _, hd_sin x, hd_cos x, ?_, ?_⟩
    · simp [ψ]; ring
    · simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Valley.sign_K,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_add, one_mul]
      calc _ = -(x : ℂ) * Complex.sin ((x : ℂ) ^ 2 / 2) * (1 + Complex.I ^ 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
  refine ⟨one_ne_zero, by simp [localPotential_def], hsol, ?_⟩
  have hd1_eq : deriv (fun t ↦ ψ t 1) = fun t : ℝ ↦ -(t : ℂ) * Complex.sin ((t : ℂ) ^ 2 / 2) :=
    funext fun t ↦ by simpa [neg_mul] using (hd_cos t).deriv
  have hd2_1 : deriv (deriv (fun t ↦ ψ t 1)) 1 =
      -(Complex.sin ((1 : ℂ) ^ 2 / 2) + Complex.cos ((1 : ℂ) ^ 2 / 2)) := by
    rw [hd1_eq]
    have hmul := (by simpa using (hasDerivAt_id' (1 : ℂ)).neg.comp_ofReal :
      HasDerivAt (fun t : ℝ ↦ -(t : ℂ)) (-1) 1).mul
      (by simpa only [sub_zero] using hasDerivAt_sin_quad 0 1)
    change deriv ((fun y : ℝ ↦ -(y : ℂ)) * (fun t : ℝ ↦ Complex.sin ((t : ℂ) ^ 2 / 2))) 1 = _
    rw [hmul.deriv]; simp only [Complex.ofReal_one]; ring
  rw [hd2_1, show deriv (fun t ↦ ψ t 1) 1 = -Complex.sin ((1 : ℂ) ^ 2 / 2) by rw [hd1_eq]; simp]
  intro hzero
  have hpot1 : localPotential 1 0 1 = 1 := by simp [localPotential_def]
  have hψ1 : ψ 1 1 = Complex.cos ((1 : ℂ) ^ 2 / 2) := rfl
  rw [hpot1, hψ1, show ((Valley.K.sign * 1 * 0 : ℝ) : ℂ) = 0 by simp, Complex.ofReal_one] at hzero
  have hcos_zero : Complex.cos ((1 : ℂ) ^ 2 / 2) = 0 := (mul_eq_zero.mp (show
    (-2 : ℂ) * Complex.cos ((1 : ℂ) ^ 2 / 2) = 0 by linear_combination hzero)).resolve_left
    (by norm_num)
  have hre := congrArg Complex.re hcos_zero
  rw [show ((1 : ℂ) ^ 2 / 2) = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring, Complex.cos_ofReal_re,
    Complex.zero_re] at hre
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩).ne'
    hre
/-- **Shifted-coordinate second-order ODE for $\phi_B$**: for $F \neq 0$,
`SolvesValleyDirac v F κ_y ε ψ`, and $\xi \neq 0$, setting $\varphi_B(\xi) = \psi(\xi - \varepsilon
/ F)_1$, $\varphi_B''(\xi) - (1 / \xi) \varphi_B'(\xi) + \mathrm{sign}(v) (\kappa_y / \xi -
\mathrm{sign}(v) \kappa_y^2 + \mathrm{sign}(v) F^2 \xi^2) \varphi_B(\xi) = 0$. -/
theorem SolvesValleyDirac.phiB_shifted_ode {v : Valley} {F κ_y ε : ℝ}
    (hF : F ≠ 0) {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v F κ_y ε ψ)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    let φB : ℝ → ℂ := fun t ↦ ψ (t - ε / F) 1
    deriv (deriv φB) ξ - (1 / (ξ : ℂ)) * deriv φB ξ +
      (v.sign : ℂ) * ((κ_y : ℂ) / (ξ : ℂ) - (v.sign : ℂ) * (κ_y : ℂ) ^ 2 +
        (v.sign : ℂ) * (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * φB ξ = 0 := by
  intro φB
  let x : ℝ := ξ - ε / F
  have hx_eq : ε + F * x = F * ξ := by dsimp [x]; field_simp [hF]; ring
  have hα : localPotential F ε x ≠ 0 := by rw [localPotential_def, hx_eq]; exact mul_ne_zero hF hξ
  have hshift (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s - ε / F) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const (ε / F)
  have hd1_fun : deriv φB = fun t : ℝ ↦ deriv (fun s ↦ ψ s 1) (t - ε / F) := funext fun t ↦ by
    simpa [φB, Function.comp_def] using
      ((h.differentiable_phiB (t - ε / F)).hasDerivAt.scomp t (hshift t)).deriv
  have hd2 : deriv (deriv φB) ξ = deriv (deriv (fun s ↦ ψ s 1)) x := by
    rw [hd1_fun]
    simpa [x, Function.comp_def] using
      ((h.differentiable_deriv_phiB x).hasDerivAt.scomp ξ (hshift ξ)).deriv
  have hd1 : deriv φB ξ = deriv (fun s ↦ ψ s 1) x := by rw [hd1_fun]
  have hode := h.phiB_second_order_x_ode hα
  rw [show (localPotential F ε x : ℂ) = (F : ℂ) * (ξ : ℂ) from by
    rw [localPotential_def]; exact_mod_cast hx_eq] at hode
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hsign : (v.sign : ℂ) ^ 2 = 1 := by exact_mod_cast v.sign_sq
  rw [hd2, hd1]; dsimp only [φB, x]
  have hode' : (F : ℂ) * (deriv (deriv fun s ↦ ψ s 1) x * (ξ : ℂ) - deriv (fun s ↦ ψ s 1) x) +
      ((v.sign : ℂ) * (F : ℂ) * (κ_y : ℂ) - (F : ℂ) * (ξ : ℂ) * (κ_y : ℂ) ^ 2 +
        (F : ℂ) ^ 3 * (ξ : ℂ) ^ 3) * ψ x 1 = 0 := by
    field_simp [hFc, hξc] at hode; push_cast at hode; linear_combination hode
  have hfact : (F : ℂ) * (ξ : ℂ) * (deriv (deriv (fun s ↦ ψ s 1)) x -
      (1 / (ξ : ℂ)) * deriv (fun s ↦ ψ s 1) x +
      (v.sign : ℂ) * ((κ_y : ℂ) / (ξ : ℂ) - (v.sign : ℂ) * (κ_y : ℂ) ^ 2 +
        (v.sign : ℂ) * (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * ψ x 1) = 0 := by
    calc _ = (F : ℂ) * (deriv (deriv fun s ↦ ψ s 1) x * (ξ : ℂ) - deriv (fun s ↦ ψ s 1) x) +
          ((v.sign : ℂ) * (F : ℂ) * (κ_y : ℂ) -
            (F : ℂ) * (ξ : ℂ) * (κ_y : ℂ) ^ 2 * (v.sign : ℂ) ^ 2 +
            (F : ℂ) ^ 3 * (ξ : ℂ) ^ 3 * (v.sign : ℂ) ^ 2) * ψ x 1 := by
          field_simp [hFc, hξc]
      _ = 0 := by rw [hsign]; linear_combination hode'
  exact (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hFc hξc)

end GeneralODEAndErratum

section GaugeTransformations

/-- First exponential gauge transformation $\varphi_B(\xi) = u(\xi) \exp(\mathrm{sign}(v) \kappa_y
\xi)$ between the shifted $\xi$-ODE and the reduced $u$-ODE. -/
private lemma deriv2_mul_cexp {f θ θ' : ℝ → ℂ} {ξ : ℝ} (hf1 : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (deriv f)) (hθ : ∀ t, HasDerivAt θ (θ' t) t)
    (hθ' : HasDerivAt θ' (deriv θ' ξ) ξ) :
    deriv (fun t ↦ f t * Complex.exp (θ t)) ξ = (deriv f ξ + θ' ξ * f ξ) * Complex.exp (θ ξ) ∧
      deriv (deriv (fun t ↦ f t * Complex.exp (θ t))) ξ =
        (deriv (deriv f) ξ + 2 * θ' ξ * deriv f ξ + (deriv θ' ξ + θ' ξ ^ 2) * f ξ) *
          Complex.exp (θ ξ) := by
  let E : ℝ → ℂ := fun t ↦ Complex.exp (θ t)
  have hE (t : ℝ) : HasDerivAt E (θ' t * E t) t := by
    simpa [E, mul_comm (Complex.exp _)] using (hθ t).cexp
  have hd1 : deriv (fun t ↦ f t * E t) = fun t ↦ deriv f t * E t + θ' t * (f t * E t) :=
    funext fun t ↦ by
      have h := ((hf1 t).hasDerivAt.mul (hE t)).deriv
      change deriv (f * E) t = _ at h; change deriv (f * E) t = _; rw [h]; ring
  refine ⟨by rw [hd1]; ring, ?_⟩
  rw [hd1]
  have hsum := ((hf2 ξ).hasDerivAt.mul (hE ξ)).add
    ((hθ'.mul ((hf1 ξ).hasDerivAt.mul (hE ξ))))
  change deriv (deriv f * E + θ' * (f * E)) ξ = _
  rw [hsum.deriv]; simp only [Pi.mul_apply]; ring
theorem phiB_shifted_ode_iff_uSub (v : Valley) (F κ_y : ℝ) {u : ℝ → ℂ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u)) :
    let φB : ℝ → ℂ := fun t ↦ u t * Complex.exp ((v.sign * κ_y : ℂ) * (t : ℂ))
    (deriv (deriv φB) ξ - (1 / (ξ : ℂ)) * deriv φB ξ +
      (v.sign : ℂ) * ((κ_y : ℂ) / (ξ : ℂ) - (v.sign : ℂ) * (κ_y : ℂ) ^ 2 +
        (v.sign : ℂ) * (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * φB ξ = 0) ↔
    (deriv (deriv u) ξ + (v.sign : ℂ) * (2 * (κ_y : ℂ) - (v.sign : ℂ) / (ξ : ℂ)) * deriv u ξ +
      (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * u ξ = 0) := by
  intro φB; let a : ℂ := (v.sign : ℂ) * (κ_y : ℂ)
  obtain ⟨hd1, hd2⟩ := deriv2_mul_cexp hu1 hu2
    (fun t ↦ by simpa using ((hasDerivAt_id (t : ℂ)).const_mul a).comp_ofReal)
    (by simpa using hasDerivAt_const ξ a)
  rw [show deriv (fun _ : ℝ ↦ a) ξ = 0 from deriv_const ξ a] at hd2
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hsign : (v.sign : ℂ) ^ 2 = 1 := by exact_mod_cast v.sign_sq
  have hid : deriv (deriv φB) ξ - (1 / (ξ : ℂ)) * deriv φB ξ +
      (v.sign : ℂ) * ((κ_y : ℂ) / (ξ : ℂ) - (v.sign : ℂ) * (κ_y : ℂ) ^ 2 +
        (v.sign : ℂ) * (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * φB ξ =
      (deriv (deriv u) ξ + (v.sign : ℂ) * (2 * (κ_y : ℂ) - (v.sign : ℂ) / (ξ : ℂ)) * deriv u ξ +
        (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * u ξ) * Complex.exp (a * (ξ : ℂ)) := by
    rw [hd2, hd1]; dsimp only [φB, a]
    apply mul_left_cancel₀ hξc
    field_simp [hξc]; ring_nf; rw [hsign]; ring
  rw [hid, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (Complex.exp_ne_zero _), fun h ↦ Or.inl h⟩
/-- Second exponential gauge transformation $u(\xi) = g(\xi) \exp(\mathrm{sign}(v) i F \xi^2 / 2)$
reducing the $u$-ODE to the $R,V$ equation. -/
theorem uSub_ode_iff_gSub (v : Valley) (F κ_y : ℝ) {g : ℝ → ℂ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hg1 : Differentiable ℝ g) (hg2 : Differentiable ℝ (deriv g)) :
    let u : ℝ → ℂ := fun t ↦ g t * Complex.exp ((v.sign : ℂ) * I * (F : ℂ) * (t : ℂ) ^ 2 / 2)
    (deriv (deriv u) ξ + (v.sign : ℂ) * (2 * (κ_y : ℂ) - (v.sign : ℂ) / (ξ : ℂ)) * deriv u ξ +
      (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * u ξ = 0) ↔
    (deriv (deriv g) ξ +
      ((v.sign : ℂ) * 2 * (κ_y : ℂ) - 1 / (ξ : ℂ) +
        (v.sign : ℂ) * 2 * I * (F : ℂ) * (ξ : ℂ)) * deriv g ξ +
      2 * I * (κ_y : ℂ) * (F : ℂ) * (ξ : ℂ) * g ξ = 0) := by
  intro u; let b : ℂ := (v.sign : ℂ) * I * (F : ℂ)
  have hθ' (t : ℝ) : HasDerivAt (fun s : ℝ ↦ b * (s : ℂ)) b t := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul b).comp_ofReal
  have hθ (t : ℝ) : HasDerivAt (fun s : ℝ ↦ b * (s : ℂ) ^ 2 / 2) (b * (t : ℂ)) t := by
    convert (((hasDerivAt_pow 2 (t : ℂ)).const_mul b).div_const (2 : ℂ)).comp_ofReal using 1; ring
  have hθ'_eq : deriv (fun s : ℝ ↦ b * (s : ℂ)) ξ = b := (hθ' ξ).deriv
  have hθ'_at : HasDerivAt (fun s : ℝ ↦ b * (s : ℂ)) (deriv (fun s : ℝ ↦ b * (s : ℂ)) ξ) ξ := by
    rw [hθ'_eq]; exact hθ' ξ
  obtain ⟨hd1, hd2⟩ := deriv2_mul_cexp hg1 hg2 hθ hθ'_at
  rw [hθ'_eq] at hd2
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hsign : (v.sign : ℂ) ^ 2 = 1 := by exact_mod_cast v.sign_sq
  have hid : deriv (deriv u) ξ +
      (v.sign : ℂ) * (2 * (κ_y : ℂ) - (v.sign : ℂ) / (ξ : ℂ)) * deriv u ξ +
      (F : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * u ξ =
      (deriv (deriv g) ξ + ((v.sign : ℂ) * 2 * (κ_y : ℂ) - 1 / (ξ : ℂ) +
        (v.sign : ℂ) * 2 * I * (F : ℂ) * (ξ : ℂ)) * deriv g ξ +
        2 * I * (κ_y : ℂ) * (F : ℂ) * (ξ : ℂ) * g ξ) * Complex.exp (b * (ξ : ℂ) ^ 2 / 2) := by
    rw [hd2, hd1]; dsimp only [u, b]
    apply mul_left_cancel₀ hξc
    field_simp [hξc]; ring_nf
    simp only [show (v.sign : ℂ) ^ 3 = (v.sign : ℂ) by rw [pow_succ, hsign, one_mul],
      hsign, Complex.I_sq]; ring
  rw [hid, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (Complex.exp_ne_zero _), fun h ↦ Or.inl h⟩
/-- Equivalence between the $g$-ODE in valley `v` and the $R,V$ ODE with parameters
$(\mathrm{sign}(v) \cdot \mu, \mathrm{sign}(v) \cdot \nu, \lambda)$, where the zero-order
coefficient $\lambda = 2 i \kappa_y F$ is independent of the valley sign. -/
theorem gSub_ode_iff_rvParams (v : Valley) (F κ_y : ℝ) (g : ℝ → ℂ) (ξ : ℝ) :
    (deriv (deriv g) ξ +
      ((v.sign : ℂ) * 2 * (κ_y : ℂ) - 1 / (ξ : ℂ) +
        (v.sign : ℂ) * 2 * I * (F : ℂ) * (ξ : ℂ)) * deriv g ξ +
      2 * I * (κ_y : ℂ) * (F : ℂ) * (ξ : ℂ) * g ξ = 0) ↔
    (deriv (deriv g) ξ +
      ((v.sign : ℂ) * rvParamMu κ_y - 1 / (ξ : ℂ) + (v.sign : ℂ) * rvParamNu F * (ξ : ℂ)) *
        deriv g ξ +
      rvParamLambda F κ_y * (ξ : ℂ) * g ξ = 0) := by
  rw [rvParamMu_def, rvParamNu_def, rvParamLambda_def]
  simp only [mul_assoc]

end GaugeTransformations

section UniquenessAndWronskian

/-- Derivative of $N(x) = |\phi_A(x)|^2 + |\phi_B(x)|^2$ along `SolvesValleyDirac v F κ_y ε ψ`. -/
theorem SolvesValleyDirac.hasDerivAt_spinorNormSq {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) (x : ℝ) :
    HasDerivAt (spinorNormSq ψ) (2 * v.sign * κ_y * (‖ψ x 1‖ ^ 2 - ‖ψ x 0‖ ^ 2)) x := by
  rw [show spinorNormSq ψ = fun t ↦ ‖ψ t 0‖ ^ 2 + ‖ψ t 1‖ ^ 2 from funext (spinorNormSq_def ψ)]
  refine ((h.hasDerivAt_phiA x).norm_sq.add (h.hasDerivAt_phiB x).norm_sq).congr_deriv ?_
  rw [Complex.inner, Complex.inner, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im, Complex.mul_im, Complex.neg_im, mul_zero, sub_zero, zero_mul, add_zero,
    zero_sub, zero_add]
  ring
/-- **Global IVP uniqueness (zero case)** via Gronwall exponential monotonicity on
$N(x) = |\phi_A(x)|^2 + |\phi_B(x)|^2$: if `SolvesValleyDirac v F κ_y ε ψ` vanishes at a single
point $x_0 \in \mathbb{R}$, then $\psi$ vanishes identically on $\mathbb{R}$. -/
theorem SolvesValleyDirac.eq_zero_of_apply_eq_zero {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) {x₀ : ℝ} (h0 : ψ x₀ = 0) : ψ = 0 := by
  let N := spinorNormSq ψ; let C := 2 * |κ_y|
  have hN0 : N x₀ = 0 := by simp [N, spinorNormSq_def, h0]
  have hN_deriv (x : ℝ) := h.hasDerivAt_spinorNormSq x
  have hC_bound (x : ℝ) : |deriv N x| ≤ C * N x := by
    rw [(hN_deriv x).deriv]
    have hdiff : |‖ψ x 1‖ ^ 2 - ‖ψ x 0‖ ^ 2| ≤ N x := by
      rw [abs_le]; have := sq_nonneg ‖ψ x 0‖; have := sq_nonneg ‖ψ x 1‖
      dsimp only [N]; rw [spinorNormSq_def]; constructor <;> linarith
    calc |2 * v.sign * κ_y * (‖ψ x 1‖ ^ 2 - ‖ψ x 0‖ ^ 2)|
        = C * |‖ψ x 1‖ ^ 2 - ‖ψ x 0‖ ^ 2| := by
          simp only [abs_mul, Valley.abs_sign, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          dsimp [C]; ring
      _ ≤ C * N x := mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hN_diff : Differentiable ℝ N := fun x ↦ (hN_deriv x).differentiableAt
  have hderiv_exp (a x : ℝ) : deriv (fun t ↦ Real.exp (a * t) * N t) x =
      Real.exp (a * x) * (a * N x + deriv N x) := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * x)) x := by
      simpa [mul_comm (Real.exp _)] using ((hasDerivAt_id' x).const_mul a).exp
    have hd := (hexp.mul (hN_deriv x)).deriv
    change deriv ((fun t ↦ Real.exp (a * t)) * spinorNormSq ψ) x = _
    rw [hd, (hN_deriv x).deriv]; ring
  have hanti : Antitone (fun x : ℝ ↦ Real.exp (-C * x) * N x) :=
    antitone_of_deriv_nonpos (Differentiable.mul (by fun_prop) hN_diff) fun x ↦ by
      rw [hderiv_exp]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [(abs_le.mp (hC_bound x)).2])
  have hmono : Monotone (fun x : ℝ ↦ Real.exp (C * x) * N x) :=
    monotone_of_deriv_nonneg (Differentiable.mul (by fun_prop) hN_diff) fun x ↦ by
      rw [hderiv_exp]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hC_bound x)).1])
  funext x; refine (spinorNormSq_eq_zero_iff ψ x).mp ?_
  rcases le_total x₀ x with hx | hx
  · have hle : Real.exp (-C * x) * N x ≤ Real.exp (-C * x₀) * N x₀ := hanti hx
    rw [hN0, mul_zero] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (spinorNormSq_nonneg ψ x)
  · have hle : Real.exp (C * x) * N x ≤ Real.exp (C * x₀) * N x₀ := hmono hx
    rw [hN0, mul_zero] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (spinorNormSq_nonneg ψ x)
/-- **Global IVP uniqueness**: two solutions of `SolvesValleyDirac v F κ_y ε` that agree at a
single point $x_0 \in \mathbb{R}$ are equal everywhere on $\mathbb{R}$. -/
theorem SolvesValleyDirac.eq_of_apply_eq {v : Valley} {F κ_y ε : ℝ} {ψ₁ ψ₂ : ℝ → Fin 2 → ℂ}
    (h₁ : SolvesValleyDirac v F κ_y ε ψ₁) (h₂ : SolvesValleyDirac v F κ_y ε ψ₂)
    {x₀ : ℝ} (heq : ψ₁ x₀ = ψ₂ x₀) : ψ₁ = ψ₂ := by
  have hdiff : SolvesValleyDirac v F κ_y ε (fun x ↦ ψ₁ x - ψ₂ x) := by
    simpa [sub_eq_add_neg] using h₁.add (h₂.smul (-1))
  have hz := hdiff.eq_zero_of_apply_eq_zero (x₀ := x₀) (by simp [heq])
  funext x; simpa [sub_eq_zero] using congrFun hz x
/-- **Anti-unitary reality symmetry** of the electric-field valley Dirac equation:
if $\psi$ solves `SolvesValleyDirac v F κ_y ε`, then so does
$x \mapsto (-\overline{\psi(x)_0}, \overline{\psi(x)_1})^T$. -/
theorem SolvesValleyDirac.neg_conj_zero_conj_one {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) :
    SolvesValleyDirac v F κ_y ε (fun x ↦ ![-conj (ψ x 0), conj (ψ x 1)]) := by
  rw [solvesValleyDirac_iff_components]; intro x
  refine ⟨_, _, ((h.hasDerivAt_phiA x).star).neg, (h.hasDerivAt_phiB x).star, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_add, map_neg,
      map_mul, Complex.conj_I, Complex.conj_ofReal, localPotential_def]; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal, localPotential_def]; ring
/-- **Abel's constant Wronskian identity**: for any two solutions $\psi_1, \psi_2$ of
`SolvesValleyDirac v F κ_y ε`, $\psi_1(x)_0 \psi_2(x)_1 - \psi_1(x)_1 \psi_2(x)_0$ is constant. -/
theorem SolvesValleyDirac.wronskian_const {v : Valley} {F κ_y ε : ℝ} {ψ₁ ψ₂ : ℝ → Fin 2 → ℂ}
    (h₁ : SolvesValleyDirac v F κ_y ε ψ₁) (h₂ : SolvesValleyDirac v F κ_y ε ψ₂) (x₁ x₂ : ℝ) :
    ψ₁ x₁ 0 * ψ₂ x₁ 1 - ψ₁ x₁ 1 * ψ₂ x₁ 0 = ψ₁ x₂ 0 * ψ₂ x₂ 1 - ψ₁ x₂ 1 * ψ₂ x₂ 0 := by
  let W : ℝ → ℂ := fun x ↦ ψ₁ x 0 * ψ₂ x 1 - ψ₁ x 1 * ψ₂ x 0
  have hW_deriv (x : ℝ) : HasDerivAt W 0 x := by
    have hsub := ((h₁.hasDerivAt_phiA x).mul (h₂.hasDerivAt_phiB x)).sub
      ((h₁.hasDerivAt_phiB x).mul (h₂.hasDerivAt_phiA x))
    change HasDerivAt ((fun x ↦ ψ₁ x 0) * (fun x ↦ ψ₂ x 1) -
      (fun x ↦ ψ₁ x 1) * (fun x ↦ ψ₂ x 0)) 0 x
    exact hsub.congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun x ↦ (hW_deriv x).differentiableAt)
    (fun x ↦ (hW_deriv x).deriv) x₁ x₂

end UniquenessAndWronskian

section GeneralRVSolution

private noncomputable def rvGaugePhase (v : Valley) (F κ_y ξ : ℝ) : ℂ :=
  Complex.exp ((v.sign * κ_y : ℂ) * (ξ : ℂ) + (v.sign : ℂ) * I * (F : ℂ) * (ξ : ℂ) ^ 2 / 2)
private lemma hasDerivAt_rvGaugePhase (v : Valley) (F κ_y : ℝ) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rvGaugePhase v F κ_y t)
      (((v.sign * κ_y : ℂ) + (v.sign : ℂ) * I * (F : ℂ) * (ξ : ℂ)) * rvGaugePhase v F κ_y ξ) ξ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (v.sign * κ_y : ℂ) * (t : ℂ)) (v.sign * κ_y : ℂ) ξ := by
    simpa using ((hasDerivAt_id (ξ : ℂ)).const_mul (v.sign * κ_y : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ ↦ (v.sign : ℂ) * I * (F : ℂ) * (t : ℂ) ^ 2 / 2)
      ((v.sign : ℂ) * I * (F : ℂ) * (ξ : ℂ)) ξ := by
    convert (((hasDerivAt_pow 2 (ξ : ℂ)).const_mul
      ((v.sign : ℂ) * I * (F : ℂ))).div_const (2 : ℂ)).comp_ofReal using 1; ring
  simpa [rvGaugePhase, mul_comm (Complex.exp _)] using (h1.add h2).cexp
private lemma hasDerivAt_rvSeries_comp_ofReal (μ ν lam a₀ a₂ : ℂ) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rvSeries μ ν lam a₀ a₂ (t : ℂ))
      ((ξ : ℂ) * rvDerivDivZ μ ν lam a₀ a₂ (ξ : ℂ)) ξ := by
  simpa [deriv_rvSeries_eq_mul_rvDerivDivZ] using
    (hasDerivAt_rvSeries μ ν lam a₀ a₂ (ξ : ℂ)).comp_ofReal
private lemma hasDerivAt_rvDerivDivZ_comp_ofReal (μ ν lam a₀ a₂ : ℂ) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rvDerivDivZ μ ν lam a₀ a₂ (t : ℂ))
      (deriv (rvDerivDivZ μ ν lam a₀ a₂) (ξ : ℂ)) ξ :=
  ((differentiable_rvDerivDivZ μ ν lam a₀ a₂ (ξ : ℂ)).hasDerivAt).comp_ofReal
/-- **Fundamental electric-field valley Dirac spinor** $\psi_{v}(x; c_1, c_2)$ expressed in terms of
$R(\xi, \pm \mu, \pm \nu, \lambda)$, $V(\xi, \pm \mu, \pm \nu, \lambda)$, and the
divided derivative `rvDerivDivZ` (avoiding $1/\xi$ singularity at $\xi = 0$). For $F \neq 0$, this
is everywhere smooth and solves `SolvesValleyDirac v F κ_y ε` for all $x \in \mathbb{R}$. -/
noncomputable def rvFieldSpinor (v : Valley) (F κ_y ε : ℝ) (c₁ c₂ : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  let ξ : ℝ := shiftedCoord F ε x; let μv := (v.sign : ℂ) * rvParamMu κ_y
  let νv := (v.sign : ℂ) * rvParamNu F; let lam := rvParamLambda F κ_y
  let E := rvGaugePhase v F κ_y ξ; let S := rvSeries μv νv lam c₁ c₂ (ξ : ℂ)
  ![(-I / (F : ℂ)) * E * (rvDerivDivZ μv νv lam c₁ c₂ (ξ : ℂ) + (v.sign : ℂ) * I * (F : ℂ) * S),
    E * S]
/-- Defining formula for `Papers.arxiv_2409_04595.rvFieldSpinor`. -/
theorem rvFieldSpinor_def (v : Valley) (F κ_y ε : ℝ) (c₁ c₂ : ℂ) (x : ℝ) :
    rvFieldSpinor v F κ_y ε c₁ c₂ x =
      let ξ : ℝ := shiftedCoord F ε x; let μv := (v.sign : ℂ) * rvParamMu κ_y
      let νv := (v.sign : ℂ) * rvParamNu F; let lam := rvParamLambda F κ_y
      let E := Complex.exp ((v.sign * κ_y : ℂ) * (ξ : ℂ) +
        (v.sign : ℂ) * I * (F : ℂ) * (ξ : ℂ) ^ 2 / 2)
      let S := rvSeries μv νv lam c₁ c₂ (ξ : ℂ); let D := rvDerivDivZ μv νv lam c₁ c₂ (ξ : ℂ)
      ![(-I / (F : ℂ)) * E * (D + (v.sign : ℂ) * I * (F : ℂ) * S), E * S] := (rfl)
@[simp] theorem rvFieldSpinor_apply_one (v : Valley) (F κ_y ε : ℝ) (c₁ c₂ : ℂ) (x : ℝ) :
    rvFieldSpinor v F κ_y ε c₁ c₂ x 1 =
      Complex.exp ((v.sign * κ_y : ℂ) * (shiftedCoord F ε x : ℂ) +
          (v.sign : ℂ) * I * (F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2) *
        rvSeries ((v.sign : ℂ) * rvParamMu κ_y) ((v.sign : ℂ) * rvParamNu F)
          (rvParamLambda F κ_y) c₁ c₂ (shiftedCoord F ε x : ℂ) := (rfl)
@[simp] theorem rvFieldSpinor_apply_zero (v : Valley) (F κ_y ε : ℝ) (c₁ c₂ : ℂ) (x : ℝ) :
    rvFieldSpinor v F κ_y ε c₁ c₂ x 0 =
      (-I / (F : ℂ)) * Complex.exp ((v.sign * κ_y : ℂ) * (shiftedCoord F ε x : ℂ) +
          (v.sign : ℂ) * I * (F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2) *
        (rvDerivDivZ ((v.sign : ℂ) * rvParamMu κ_y) ((v.sign : ℂ) * rvParamNu F)
          (rvParamLambda F κ_y) c₁ c₂ (shiftedCoord F ε x : ℂ) + (v.sign : ℂ) * I * (F : ℂ) *
            rvSeries ((v.sign : ℂ) * rvParamMu κ_y) ((v.sign : ℂ) * rvParamNu F)
              (rvParamLambda F κ_y) c₁ c₂ (shiftedCoord F ε x : ℂ)) := (rfl)
/-- Lower component $\phi_B$ of `rvFieldSpinor` written explicitly in terms of `rvR` and `rvV`. -/
theorem rvFieldSpinor_apply_one_eq_rvR_rvV (v : Valley) (F κ_y ε : ℝ) (c₁ c₂ : ℂ) (x : ℝ) :
    rvFieldSpinor v F κ_y ε c₁ c₂ x 1 =
      Complex.exp ((v.sign * κ_y : ℂ) * (shiftedCoord F ε x : ℂ) +
          (v.sign : ℂ) * I * (F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2) *
        (c₁ * rvR (shiftedCoord F ε x : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
            ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) +
          c₂ * rvV (shiftedCoord F ε x : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
            ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y)) := by
  rw [rvFieldSpinor_apply_one, rvSeries_eq_mul_rvR_add_mul_rvV]
/-- Upper component $\phi_A$ of `rvFieldSpinor` at any point $\xi \neq 0$ written explicitly in
terms of `rvR`, `rvV`, and their derivatives `deriv (fun z ↦ rvR z ...)` and
`deriv (fun z ↦ rvV z ...)`, matching `\label{eq:DiracEquation4GNRSingleComponentphiAEfieldGenSol}`.
-/
theorem rvFieldSpinor_apply_zero_eq_deriv_rvR_rvV (v : Valley) {F : ℝ} (hF : F ≠ 0)
    (κ_y ε : ℝ) (c₁ c₂ : ℂ) {x : ℝ} (hξ : shiftedCoord F ε x ≠ 0) :
    rvFieldSpinor v F κ_y ε c₁ c₂ x 0 =
      (-I / (localPotential F ε x : ℂ)) *
        Complex.exp ((v.sign * κ_y : ℂ) * (shiftedCoord F ε x : ℂ) +
          (v.sign : ℂ) * I * (F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2) *
        (c₁ * deriv (fun z ↦ rvR z ((v.sign : ℂ) * rvParamMu κ_y)
            ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y))
            (shiftedCoord F ε x : ℂ) +
          c₂ * deriv (fun z ↦ rvV z ((v.sign : ℂ) * rvParamMu κ_y)
            ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y))
            (shiftedCoord F ε x : ℂ) +
          (v.sign : ℂ) * I * (localPotential F ε x : ℂ) *
            (c₁ * rvR (shiftedCoord F ε x : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
                ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) +
              c₂ * rvV (shiftedCoord F ε x : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
                ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y))) := by
  let ξ : ℝ := shiftedCoord F ε x
  let μv : ℂ := (v.sign : ℂ) * rvParamMu κ_y
  let νv : ℂ := (v.sign : ℂ) * rvParamNu F
  let lam : ℂ := rvParamLambda F κ_y
  have hα_eq : (localPotential F ε x : ℂ) = (F : ℂ) * (ξ : ℂ) := by
    exact_mod_cast (mul_shiftedCoord ε x hF).symm
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hd_S : (ξ : ℂ) * rvDerivDivZ μv νv lam c₁ c₂ (ξ : ℂ) =
      c₁ * deriv (fun z ↦ rvR z μv νv lam) (ξ : ℂ) +
      c₂ * deriv (fun z ↦ rvV z μv νv lam) (ξ : ℂ) := by
    rw [← deriv_rvSeries_eq_mul_rvDerivDivZ, show rvSeries μv νv lam c₁ c₂ =
      fun z ↦ c₁ * rvR z μv νv lam + c₂ * rvV z μv νv lam from
      funext (rvSeries_eq_mul_rvR_add_mul_rvV μv νv lam c₁ c₂)]
    exact (((differentiable_rvR μv νv lam (ξ : ℂ)).hasDerivAt.const_mul c₁).add
      ((differentiable_rvV μv νv lam (ξ : ℂ)).hasDerivAt.const_mul c₂)).deriv
  rw [rvFieldSpinor_apply_zero, hα_eq]
  change (-I / (F : ℂ)) * rvGaugePhase v F κ_y ξ *
      (rvDerivDivZ μv νv lam c₁ c₂ (ξ : ℂ) +
        (v.sign : ℂ) * I * (F : ℂ) * rvSeries μv νv lam c₁ c₂ (ξ : ℂ)) =
    (-I / ((F : ℂ) * (ξ : ℂ))) * rvGaugePhase v F κ_y ξ *
      (c₁ * deriv (fun z ↦ rvR z μv νv lam) (ξ : ℂ) +
        c₂ * deriv (fun z ↦ rvV z μv νv lam) (ξ : ℂ) +
        (v.sign : ℂ) * I * ((F : ℂ) * (ξ : ℂ)) *
          (c₁ * rvR (ξ : ℂ) μv νv lam + c₂ * rvV (ξ : ℂ) μv νv lam))
  rw [← hd_S, ← rvSeries_eq_mul_rvR_add_mul_rvV]
  field_simp [hFc, hξc]
private lemma rvSeries_add_init_eq (μ ν lam a₀ a₂ b₀ b₂ z : ℂ) :
    rvSeries μ ν lam (a₀ + b₀) (a₂ + b₂) z =
      rvSeries μ ν lam a₀ a₂ z + rvSeries μ ν lam b₀ b₂ z := by
  simp only [rvSeries_eq_mul_rvR_add_mul_rvV]; ring
private lemma rvSeries_smul_init_eq (μ ν lam c a₀ a₂ z : ℂ) :
    rvSeries μ ν lam (c * a₀) (c * a₂) z = c * rvSeries μ ν lam a₀ a₂ z := by
  simp only [rvSeries_eq_mul_rvR_add_mul_rvV]; ring
private lemma rvDerivDivZ_add_init_eq (μ ν lam a₀ a₂ b₀ b₂ z : ℂ) :
    rvDerivDivZ μ ν lam (a₀ + b₀) (a₂ + b₂) z =
      rvDerivDivZ μ ν lam a₀ a₂ z + rvDerivDivZ μ ν lam b₀ b₂ z :=
  (hasSum_rvDerivDivZ μ ν lam (a₀ + b₀) (a₂ + b₂) z).unique
    (((hasSum_rvDerivDivZ μ ν lam a₀ a₂ z).add (hasSum_rvDerivDivZ μ ν lam b₀ b₂ z)).congr_fun
      fun n ↦ by rw [rvCoeff_add_init]; ring)
private lemma rvDerivDivZ_smul_init_eq (μ ν lam c a₀ a₂ z : ℂ) :
    rvDerivDivZ μ ν lam (c * a₀) (c * a₂) z = c * rvDerivDivZ μ ν lam a₀ a₂ z :=
  (hasSum_rvDerivDivZ μ ν lam (c * a₀) (c * a₂) z).unique
    (((hasSum_rvDerivDivZ μ ν lam a₀ a₂ z).mul_left c).congr_fun fun n ↦ by
      rw [rvCoeff_smul_init]; ring)
/-- Linearity of `rvFieldSpinor` in the coefficient pair `(c₁, c₂)`. -/
theorem rvFieldSpinor_add (v : Valley) (F κ_y ε : ℝ) (c₁ c₂ d₁ d₂ : ℂ) (x : ℝ) :
    rvFieldSpinor v F κ_y ε (c₁ + d₁) (c₂ + d₂) x =
      rvFieldSpinor v F κ_y ε c₁ c₂ x + rvFieldSpinor v F κ_y ε d₁ d₂ x := by
  ext i; fin_cases i
  · change rvFieldSpinor v F κ_y ε (c₁ + d₁) (c₂ + d₂) x 0 =
        rvFieldSpinor v F κ_y ε c₁ c₂ x 0 + rvFieldSpinor v F κ_y ε d₁ d₂ x 0
    simp only [rvFieldSpinor_apply_zero, rvDerivDivZ_add_init_eq, rvSeries_add_init_eq]; ring
  · change rvFieldSpinor v F κ_y ε (c₁ + d₁) (c₂ + d₂) x 1 =
        rvFieldSpinor v F κ_y ε c₁ c₂ x 1 + rvFieldSpinor v F κ_y ε d₁ d₂ x 1
    simp only [rvFieldSpinor_apply_one, rvSeries_add_init_eq]; ring
/-- Complex scaling of `rvFieldSpinor` in the coefficient pair `(c₁, c₂)`. -/
theorem rvFieldSpinor_smul (v : Valley) (F κ_y ε : ℝ) (s c₁ c₂ : ℂ) (x : ℝ) :
    rvFieldSpinor v F κ_y ε (s * c₁) (s * c₂) x = s • rvFieldSpinor v F κ_y ε c₁ c₂ x := by
  ext i; fin_cases i
  · change rvFieldSpinor v F κ_y ε (s * c₁) (s * c₂) x 0 = s * rvFieldSpinor v F κ_y ε c₁ c₂ x 0
    simp only [rvFieldSpinor_apply_zero, rvDerivDivZ_smul_init_eq, rvSeries_smul_init_eq]; ring
  · change rvFieldSpinor v F κ_y ε (s * c₁) (s * c₂) x 1 = s * rvFieldSpinor v F κ_y ε c₁ c₂ x 1
    simp only [rvFieldSpinor_apply_one, rvSeries_smul_init_eq]; ring
/-- Evaluation of `rvFieldSpinor` at the classical turning point $x_0 = -\varepsilon / F$
(where $\xi = 0$): $\psi(x_0) = (-(2 i / F) c_2 + \mathrm{sign}(v) c_1, c_1)^T$. -/
@[simp] theorem rvFieldSpinor_at_origin (v : Valley) {F : ℝ} (hF : F ≠ 0) (κ_y ε : ℝ)
    (c₁ c₂ : ℂ) :
    rvFieldSpinor v F κ_y ε c₁ c₂ (-(ε / F)) =
      ![(-2 * I / (F : ℂ)) * c₂ + (v.sign : ℂ) * c₁, c₁] := by
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  ext i; fin_cases i
  · change rvFieldSpinor v F κ_y ε c₁ c₂ (-(ε / F)) 0 = (-2 * I / (F : ℂ)) * c₂ + (v.sign : ℂ) * c₁
    rw [rvFieldSpinor_apply_zero, shiftedCoord_at_neg_div]
    simp only [Complex.ofReal_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero, Complex.exp_zero, mul_one, rvDerivDivZ_zero, rvSeries_zero]
    field_simp [hFc]
    calc _ = -(I * 2 * c₂) - Complex.I ^ 2 * (F : ℂ) * (v.sign : ℂ) * c₁ := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  · change rvFieldSpinor v F κ_y ε c₁ c₂ (-(ε / F)) 1 = c₁
    simp [rvFieldSpinor_apply_one, shiftedCoord_at_neg_div]
/-- **Main forward theorem (Section II)**: for any $F \neq 0$, valley `v`, $\kappa_y, \varepsilon$,
and arbitrary $c_1, c_2 \in \mathbb{C}$, `rvFieldSpinor v F κ_y ε c₁ c₂` is a global smooth solution
of `SolvesValleyDirac v F κ_y ε` on $\mathbb{R}$. -/
theorem solvesValleyDirac_rvFieldSpinor (v : Valley) {F : ℝ} (hF : F ≠ 0) (κ_y ε : ℝ)
    (c₁ c₂ : ℂ) : SolvesValleyDirac v F κ_y ε (rvFieldSpinor v F κ_y ε c₁ c₂) := by
  let μv := (v.sign : ℂ) * rvParamMu κ_y; let νv := (v.sign : ℂ) * rvParamNu F
  let lam := rvParamLambda F κ_y
  let S : ℝ → ℂ := fun t ↦ rvSeries μv νv lam c₁ c₂ (shiftedCoord F ε t : ℂ)
  let D : ℝ → ℂ := fun t ↦ rvDerivDivZ μv νv lam c₁ c₂ (shiftedCoord F ε t : ℂ)
  let E : ℝ → ℂ := fun t ↦ rvGaugePhase v F κ_y (shiftedCoord F ε t)
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  have hsign : (v.sign : ℂ) ^ 2 = 1 := by exact_mod_cast v.sign_sq
  have hshift (t : ℝ) : HasDerivAt (fun s : ℝ ↦ shiftedCoord F ε s) 1 t := by
    simpa [shiftedCoord_def] using (hasDerivAt_id' t).const_add (ε / F)
  have hE_d (t : ℝ) : HasDerivAt E
      (((v.sign * κ_y : ℂ) + (v.sign : ℂ) * I * (F : ℂ) * (shiftedCoord F ε t : ℂ)) * E t) t := by
    simpa [E, Function.comp_def] using
      (hasDerivAt_rvGaugePhase v F κ_y (shiftedCoord F ε t)).scomp t (hshift t)
  have hS_d (t : ℝ) : HasDerivAt S ((shiftedCoord F ε t : ℂ) * D t) t := by
    simpa [S, D, Function.comp_def] using
      (hasDerivAt_rvSeries_comp_ofReal μv νv lam c₁ c₂ (shiftedCoord F ε t)).scomp t (hshift t)
  have hD_d (t : ℝ) :
      HasDerivAt D (deriv (rvDerivDivZ μv νv lam c₁ c₂) (shiftedCoord F ε t : ℂ)) t := by
    simpa [D, Function.comp_def] using
      (hasDerivAt_rvDerivDivZ_comp_ofReal μv νv lam c₁ c₂ (shiftedCoord F ε t)).scomp t (hshift t)
  rw [solvesValleyDirac_iff_components]; intro x; let ξ := shiftedCoord F ε x
  have hα_eq : ((ε + F * x : ℝ) : ℂ) = (F : ℂ) * (ξ : ℂ) := by
    exact_mod_cast (show ε + F * x = F * ξ by dsimp [ξ]; rw [shiftedCoord_def]; field_simp [hF])
  have hdB : HasDerivAt (fun t ↦ rvFieldSpinor v F κ_y ε c₁ c₂ t 1)
      ((((v.sign * κ_y : ℂ) + (v.sign : ℂ) * I * (F : ℂ) * (ξ : ℂ)) * E x) * S x +
        E x * ((ξ : ℂ) * D x)) x := (hE_d x).mul (hS_d x)
  have hdA : HasDerivAt (fun t ↦ rvFieldSpinor v F κ_y ε c₁ c₂ t 0)
      ((-I / (F : ℂ)) * ((((v.sign * κ_y : ℂ) + (v.sign : ℂ) * I * (F : ℂ) * (ξ : ℂ)) * E x) *
          (D x + (v.sign : ℂ) * I * (F : ℂ) * S x) +
        E x * (deriv (rvDerivDivZ μv νv lam c₁ c₂) (ξ : ℂ) +
          (v.sign : ℂ) * I * (F : ℂ) * ((ξ : ℂ) * D x)))) x := by
    have hsum : HasDerivAt (fun t ↦ D t + (v.sign : ℂ) * I * (F : ℂ) * S t)
        (deriv (rvDerivDivZ μv νv lam c₁ c₂) (ξ : ℂ) +
          (v.sign : ℂ) * I * (F : ℂ) * ((ξ : ℂ) * D x)) x :=
      (hD_d x).add ((hS_d x).const_mul ((v.sign : ℂ) * I * (F : ℂ)))
    exact (((hE_d x).const_mul (-I / (F : ℂ))).mul hsum).congr_deriv (by ring)
  refine ⟨_, _, hdA, hdB, ?_, ?_⟩
  · have hode_div : deriv (rvDerivDivZ μv νv lam c₁ c₂) (ξ : ℂ) +
        (μv + νv * (ξ : ℂ)) * D x + lam * S x = 0 := by
      by_cases hξ : ξ = 0
      · have hξc : (ξ : ℂ) = 0 := by simp [hξ]
        rw [show D x = 2 * c₂ from by dsimp [D, ξ]; rw [hξc, rvDerivDivZ_zero],
          show S x = c₁ from by dsimp [S, ξ]; rw [hξc, rvSeries_zero],
          hξc, deriv_rvDerivDivZ_zero]; ring
      · have hode_series := deriv_deriv_rvSeries_eq_zero μv νv lam c₁ c₂ (ξ : ℂ)
        rw [Papers.arxiv_2409_04595.deriv_rvSeries_second_deriv_eq,
          deriv_rvSeries_eq_mul_rvDerivDivZ] at hode_series
        exact (mul_eq_zero.mp (show (ξ : ℂ) ^ 2 * _ = 0 by
          dsimp [D, S, ξ]; linear_combination hode_series)).resolve_left
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hξ))
    rw [rvFieldSpinor_apply_zero, rvFieldSpinor_apply_one, hα_eq]
    dsimp only [μv, νv, lam] at hode_div
    rw [rvParamMu_def, rvParamNu_def, rvParamLambda_def] at hode_div
    have hD' : deriv (rvDerivDivZ ((v.sign : ℂ) * (2 * (κ_y : ℂ)))
          ((v.sign : ℂ) * (2 * I * (F : ℂ))) (2 * I * (κ_y : ℂ) * (F : ℂ)) c₁ c₂) (ξ : ℂ) =
        -(((v.sign : ℂ) * (2 * (κ_y : ℂ)) + (v.sign : ℂ) * (2 * I * (F : ℂ)) * (ξ : ℂ)) * D x +
          (2 * I * (κ_y : ℂ) * (F : ℂ)) * S x) := by linear_combination hode_div
    change (-I / (F : ℂ)) * ((((v.sign * κ_y : ℂ) + (v.sign : ℂ) * I * (F : ℂ) * (ξ : ℂ)) *
            E x) * (D x + (v.sign : ℂ) * I * (F : ℂ) * S x) +
          E x * (deriv (rvDerivDivZ ((v.sign : ℂ) * (2 * (κ_y : ℂ)))
              ((v.sign : ℂ) * (2 * I * (F : ℂ))) (2 * I * (κ_y : ℂ) * (F : ℂ)) c₁ c₂) (ξ : ℂ) +
            (v.sign : ℂ) * I * (F : ℂ) * ((ξ : ℂ) * D x))) +
        (v.sign * κ_y : ℂ) * ((-I / (F : ℂ)) * E x * (D x + (v.sign : ℂ) * I * (F : ℂ) * S x)) -
        I * ((F : ℂ) * (ξ : ℂ)) * (E x * S x) = 0
    rw [hD']; field_simp [hFc]; ring_nf
    simp only [Complex.I_pow_three, Complex.I_sq, hsign]; ring
  · rw [rvFieldSpinor_apply_zero, rvFieldSpinor_apply_one, hα_eq]
    change (((v.sign * κ_y : ℂ) + (v.sign : ℂ) * I * (F : ℂ) * (ξ : ℂ)) * E x) * S x +
        E x * ((ξ : ℂ) * D x) - (v.sign * κ_y : ℂ) * (E x * S x) -
      I * ((F : ℂ) * (ξ : ℂ)) *
        ((-I / (F : ℂ)) * E x * (D x + (v.sign : ℂ) * I * (F : ℂ) * S x)) = 0
    field_simp [hFc]; rw [Complex.I_sq]; ring
/-- **Completeness of the $R,V$ general solution**: for $F \neq 0$, every solution $\psi$ of
`SolvesValleyDirac v F κ_y ε ψ` equals `rvFieldSpinor v F κ_y ε c₁ c₂` for unique $(c_1, c_2) \in
\mathbb{C}^2$. -/
theorem existsUnique_rvFieldSpinor_of_solvesValleyDirac (v : Valley) {F : ℝ} (hF : F ≠ 0)
    (κ_y ε : ℝ) {ψ : ℝ → Fin 2 → ℂ} (hψ : SolvesValleyDirac v F κ_y ε ψ) :
    ∃! c : ℂ × ℂ, ψ = rvFieldSpinor v F κ_y ε c.1 c.2 := by
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  let x₀ := -(ε / F); let c₁ := ψ x₀ 1
  let c₂ := (I * (F : ℂ) / 2) * (ψ x₀ 0 - (v.sign : ℂ) * ψ x₀ 1)
  refine ⟨(c₁, c₂), ?_, ?_⟩
  · apply hψ.eq_of_apply_eq (solvesValleyDirac_rvFieldSpinor v hF κ_y ε c₁ c₂) (x₀ := x₀)
    rw [rvFieldSpinor_at_origin v hF κ_y ε c₁ c₂]
    ext i; fin_cases i
    · change ψ x₀ 0 = (-2 * I / (F : ℂ)) * c₂ + (v.sign : ℂ) * c₁
      dsimp only [c₁, c₂]; field_simp [hFc]; rw [Complex.I_sq]; ring
    · simp [c₁]
  · rintro ⟨d₁, d₂⟩ rfl
    have h0 := rvFieldSpinor_at_origin v hF κ_y ε d₁ d₂
    have hd1 : d₁ = c₁ := by simp [c₁, x₀]
    have hd0 : (-2 * I / (F : ℂ)) * d₂ + (v.sign : ℂ) * d₁ =
        rvFieldSpinor v F κ_y ε d₁ d₂ x₀ 0 := by simpa [x₀] using (congrFun h0 0).symm
    have hd1' : d₁ = rvFieldSpinor v F κ_y ε d₁ d₂ x₀ 1 := by simp [x₀]
    refine Prod.ext hd1 ?_
    change d₂ = (I * (F : ℂ) / 2) *
      (rvFieldSpinor v F κ_y ε d₁ d₂ x₀ 0 - (v.sign : ℂ) * rvFieldSpinor v F κ_y ε d₁ d₂ x₀ 1)
    rw [← hd1', ← hd0]; field_simp [hFc]; ring_nf; simp only [Complex.I_sq]; ring
/-- **General solution characterization** for $F \neq 0$: `SolvesValleyDirac v F κ_y ε ψ` holds
if and only if $\psi$ belongs to the two-parameter family `rvFieldSpinor v F κ_y ε c₁ c₂`. -/
theorem solvesValleyDirac_iff_exists_rvFieldSpinor (v : Valley) {F : ℝ} (hF : F ≠ 0)
    (κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v F κ_y ε ψ ↔ ∃ c₁ c₂ : ℂ, ψ = rvFieldSpinor v F κ_y ε c₁ c₂ :=
  ⟨fun hψ ↦ let ⟨⟨c₁, c₂⟩, hEq, _⟩ := existsUnique_rvFieldSpinor_of_solvesValleyDirac v hF κ_y ε hψ
    ⟨c₁, c₂, hEq⟩, fun ⟨c₁, c₂, h⟩ ↦ h ▸ solvesValleyDirac_rvFieldSpinor v hF κ_y ε c₁ c₂⟩
/-- **Constant Wronskian of the $R,V$ basis spinors**: for $F \neq 0$, the spinors
$\psi^{(R)} = \psi_v(\cdot; 1, 0)$ and $\psi^{(V)} = \psi_v(\cdot; 0, 1)$ have constant
nonvanishing determinant $2 i / F$ for all $x \in \mathbb{R}$. -/
theorem wronskian_rvFieldSpinor_basis (v : Valley) {F : ℝ} (hF : F ≠ 0) (κ_y ε x : ℝ) :
    rvFieldSpinor v F κ_y ε 1 0 x 0 * rvFieldSpinor v F κ_y ε 0 1 x 1 -
      rvFieldSpinor v F κ_y ε 1 0 x 1 * rvFieldSpinor v F κ_y ε 0 1 x 0 = 2 * I / (F : ℂ) := by
  rw [(solvesValleyDirac_rvFieldSpinor v hF κ_y ε 1 0).wronskian_const
    (solvesValleyDirac_rvFieldSpinor v hF κ_y ε 0 1) x (-(ε / F)),
    rvFieldSpinor_at_origin v hF, rvFieldSpinor_at_origin v hF]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one]; ring

end GeneralRVSolution

end Papers.arxiv_2409_04595

end
