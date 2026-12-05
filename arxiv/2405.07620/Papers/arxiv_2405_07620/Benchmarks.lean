module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Alexander Kurganov, Ruixiao
   Xin, "New Low-Dissipation Central-Upwind Schemes. Part II", arXiv:2405.07620 (v1),
   https://arxiv.org/abs/2405.07620, DOI: https://doi.org/10.1007/s10915-025-02845-w.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2405_07620.Scheme2D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Experiments: SSP-RK3 Time Integration, Boundary Conditions, and Benchmarks

Formalization of Section 3 (`\label{sec3}`, `L568–672`) of S. Chu, A. Kurganov, and R. Xin,
*New Low-Dissipation Central-Upwind Schemes. Part II*
(`CKX_Ustar.tex`):

1. **Three-stage third-order SSP Runge–Kutta time integration (`\S 3`, `L573–575`)**:
   explicit stages `shuOsherRK3Stage1`, `shuOsherRK3Stage2`, and step `shuOsherRK3Step`, exact
   equivalence with `RungeKutta.shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta` and
   `shuOsherRK3Tableau` stage solution / readout, classical 3rd-order Butcher conditions
   (`shuOsherRK3Step_isOrderThree`), Gottlieb–Shu–Osher strong stability preservation
   (`shuOsherRK3Step_strong_stability`), convex-combination decomposition in terms of forward-Euler
   steps, invariant-domain preservation for arbitrary `Convex ℝ S` sets (and specifically
   `eulerAdmissibleSet 1` and `eulerAdmissibleSet 2`), 3rd-order linear ODE polynomial consistency
   $1 + \Delta t\,\lambda + \frac{1}{2}(\Delta t\,\lambda)^2 + \frac{1}{6}(\Delta t\,\lambda)^3$,
   and exact 1-D/2-D discrete conservation (`sum_shuOsherRK3Step_eq`,
   `sum_Icc_shuOsherRK3Step_ldcu1D_eq`, `sum_Icc_shuOsherRK3Step_ldcu2D_eq`).
2. **Section 3 numerical parameters and CFL conditions (`L570`, `L574–575`)**:
   `ldcuGamma = 7 / 5` ($\gamma = 1.4$), `ldcuCFL = 19 / 40` ($\mathrm{CFL} = 0.475$),
   `ldcuEps = 10⁻¹²`, and 1-D / 2-D CFL admissibility (`ldcuCFL_satisfiesCFL1D`,
   `ldcuCFL_satisfiesCFL2D`).
3. **Free and solid-wall boundary conditions (`L586–587`, `L624`, `L642–643`, `L662`)**:
   1-D ghost-cell free boundary extension `freeBC1D` with exact boundary flux matching and
   discrete conservation, 2-D free boundary extension `freeBC2D`, 2-D reflective solid-wall
   operators `wallReflectX` and `wallReflectY` with involutivity, density/pressure/admissibility
   invariance, $x \leftrightarrow y$ conjugate symmetry, and exact zero normal mass and energy
   fluxes, plus 2-D grid boundary operators for mixed wall/free and pure solid-wall domains.
4. **Benchmark initial-boundary value problems (Examples 1–5, `L577–672`) and Example 1
Rankine–Hugoniot analysis**:
   - **Example 1** (`example1Init`, shock-entropy wave interaction on $[-5, 5]$): global
     admissibility in `eulerAdmissibleSet 1` and exact ideal-gas Rankine–Hugoniot shock jump
     verification (`erratum3_shock_entropy_mach_witness`) proving that $p_L = 1.805$ into
     $(\rho_R, u_R, p_R) = (1, 0, 1)$ at $\gamma = 7 / 5$ forces $M_s^2 = 169 / 100$ ($M_s = 1.3$,
     refuting printed $M_s = 1.1$ which yields $p_L = 1.245$) and post-shock density
     $\rho_L = 338 / 223 \ne 1.51695$.
   - **Example 2** (`example2Init`, stationary contact, shock, and rarefaction on $[0, 1]$):
     global admissibility and uniform velocity $u = -19.59745$.
   - **Example 3** (`example3Init`, 2-D Riemann problem Configuration 3 on $[0, 1.2]^2$):
     quadrant and global admissibility in `eulerAdmissibleSet 2` and diagonal swap symmetry.
   - **Example 4** (`example4Init`, 2-D explosion problem on $[0, 1.5]^2$): global admissibility
     and diagonal transpose symmetry `eulerSwapXY (example4Init y x) = example4Init x y`.
   - **Example 5** (`example5Init`, 2-D implosion problem on $[0, 0.3]^2$): global admissibility
     and diagonal transpose symmetry `eulerSwapXY (example5Init y x) = example5Init x y`.

## Main declarations

- `Papers.arxiv_2405_07620`: `shuOsherRK3Stage1`, `shuOsherRK3Stage2`, `shuOsherRK3Step`,
  `shuOsherRK3Stage1_eq_shuOsherStages`, `shuOsherRK3Stage2_eq_shuOsherStages`,
  `shuOsherRK3Step_eq_shuOsherStages`, `shuOsherRK3_stages_isStageSolution`,
  `shuOsherRK3Step_eq_stageOut`, `shuOsherRK3Step_isOrderThree`, `shuOsherRK3Step_strong_stability`,
  `shuOsherRK3Step_eq_convex_fe`, `shuOsherRK3Step_mem_of_convex`,
  `shuOsherRK3Step_admissible1D`, `shuOsherRK3Step_admissible2D`, `shuOsherRK3Step_linear_ode`,
  `linear_shuOsherRK3Step_eq`, `sum_shuOsherRK3Step_eq`, `sum_sum_shuOsherRK3Step_eq`,
  `sum_Icc_shuOsherRK3Step_ldcu1D_eq`, `sum_Icc_shuOsherRK3Step_ldcu2D_eq`, `ldcuGamma`, `ldcuCFL`,
  `ldcuEps`, `ldcuCFL_satisfiesCFL1D`, `ldcuCFL_cflTimeStep_satisfiesCFL1D`,
  `ldcuCFL_satisfiesCFL2D`, `freeBC1D`, `freeBC1D_left_ghost`, `freeBC1D_right_ghost`,
  `freeBC1D_of_mem_Icc`, `freeBC1D_mem_of_mem`, `freeBC1D_boundary_flux_eq`,
  `sum_Icc_ldcu1D_freeBC_eq_zero`, `freeBC2D`, `freeBC2D_mem_of_mem`, `wallReflectX`,
  `wallReflectY`, `wallReflectX_involutive`, `wallReflectY_involutive`,
  `eulerPressureOfCons_wallReflectX`, `eulerPressureOfCons_wallReflectY`,
  `wallReflectX_mem_eulerAdmissibleSet_iff`, `wallReflectY_mem_eulerAdmissibleSet_iff`,
  `eulerFlux2DX_wallReflectX_add_fst`, `eulerFlux2DX_wallReflectX_add_momentum_one`,
  `eulerFlux2DX_wallReflectX_add_energy`, `eulerFlux2DY_wallReflectY_add_fst`,
  `eulerFlux2DY_wallReflectY_add_momentum_zero`, `eulerFlux2DY_wallReflectY_add_energy`,
  `wallAllBC2D`, `wallLeftBottomFreeRightTopBC2D`, `eulerState1DOfPrim`, `eulerState2DOfPrim`,
  `example1Init`, `example1Init_mem_eulerAdmissibleSet`, `IsRankineHugoniotShock1D`,
  `rankineHugoniot_jump_ratios`, `rankineHugoniot_mach13_air_witness`,
  `erratum3_shock_entropy_mach_witness`, `example2Init`, `example2Init_mem_eulerAdmissibleSet`,
  `example2Init_velocity_eq`, `example3Init`, `example3Init_mem_eulerAdmissibleSet`,
  `eulerSwapXY_example3Init_swap`, `example4Init`, `example4Init_mem_eulerAdmissibleSet`,
  `eulerSwapXY_example4Init_swap`, `example5Init`, `example5Init_mem_eulerAdmissibleSet`,
  `eulerSwapXY_example5Init_swap`.

## Source correspondence

- `CKX_Ustar.tex`:
  - `\S 3` (`L570`, `L573–575`): `shuOsherRK3Step`, `shuOsherRK3Step_eq_shuOsherStages`,
    `shuOsherRK3Step_strong_stability`, `sum_Icc_shuOsherRK3Step_ldcu1D_eq`,
    `sum_Icc_shuOsherRK3Step_ldcu2D_eq`, `ldcuGamma`, `ldcuCFL`, `ldcuEps`,
    `ldcuCFL_satisfiesCFL1D`, `ldcuCFL_satisfiesCFL2D`.
  - Example 1 (`L577–595`): `freeBC1D`, `example1Init`, `example1Init_mem_eulerAdmissibleSet`,
    `erratum3_shock_entropy_mach_witness`.
  - Example 2 (`L597–612`): `example2Init`, `example2Init_mem_eulerAdmissibleSet`,
    `example2Init_velocity_eq`.
  - Example 3 (`L614–632`): `freeBC2D`, `example3Init`, `example3Init_mem_eulerAdmissibleSet`,
    `eulerSwapXY_example3Init_swap`.
  - Example 4 (`L634–652`): `wallReflectX`, `wallReflectY`, `wallLeftBottomFreeRightTopBC2D`,
    `example4Init`, `example4Init_mem_eulerAdmissibleSet`, `eulerSwapXY_example4Init_swap`.
  - Example 5 (`L654–671`): `wallAllBC2D`, `example5Init`,
    `example5Init_mem_eulerAdmissibleSet`, `eulerSwapXY_example5Init_swap`.

## Formalization notes

- **Example 1 Rankine–Hugoniot Mach number and density** (Section 3, `L580–582`): `CKX_Ustar.tex`
  states that the left state $(\rho_L, u_L, p_L) = (1.51695, 0.523346, 1.805)$ propagating into
  $(\rho_R, u_R, p_R) = (1, 0, 1)$ at $\gamma = 1.4$ corresponds to a Mach $1.1$ shock. Under the
  ideal-gas Rankine–Hugoniot conditions, $p_L = 1.805$ corresponds to $M_s = 1.3$ ($M_s = 1.1$
  gives $p_L = 1.245$), and $M_s = 1.3$ yields exact post-shock density
  $\rho_L = 338 / 223 \approx 1.515695$ rather than $1.51695$. Formalized in
  `erratum3_shock_entropy_mach_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_07620

open MeasureTheory NumericalAnalysis.FiniteVolume CompressibleEuler

/-! ### 1. Three-Stage Third-Order SSP Runge–Kutta Time Integration (`\S 3`, `L573–575`) -/

section ShuOsherRK3

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- First intermediate stage $\mathbf{u}^{(1)} = \mathbf{u} + \Delta t\,\mathcal{L}(\mathbf{u})$
of the three-stage third-order Shu–Osher SSP Runge–Kutta scheme (`L573–574`). -/
def shuOsherRK3Stage1 (L : V → V) (dt : ℝ) (u : V) : V :=
  u + dt • L u

/-- Second intermediate stage
$\mathbf{u}^{(2)} = \frac{3}{4}\mathbf{u} + \frac{1}{4}\bigl(\mathbf{u}^{(1)} +
\Delta t\,\mathcal{L}(\mathbf{u}^{(1)})\bigr)$ of the three-stage third-order Shu–Osher SSP
Runge–Kutta scheme (`L573–574`). -/
def shuOsherRK3Stage2 (L : V → V) (dt : ℝ) (u : V) : V :=
  let u1 := shuOsherRK3Stage1 L dt u
  (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • (u1 + dt • L u1)

/-- Full single-step update
$\mathbf{u}^{(3)} = \frac{1}{3}\mathbf{u} + \frac{2}{3}\bigl(\mathbf{u}^{(2)} +
\Delta t\,\mathcal{L}(\mathbf{u}^{(2)})\bigr)$ of the three-stage third-order Shu–Osher SSP
Runge–Kutta time integrator (`L573–574`). -/
def shuOsherRK3Step (L : V → V) (dt : ℝ) (u : V) : V :=
  let u2 := shuOsherRK3Stage2 L dt u
  (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • (u2 + dt • L u2)

theorem shuOsherRK3Stage1_def (L : V → V) (dt : ℝ) (u : V) :
    shuOsherRK3Stage1 L dt u = u + dt • L u := by
  unfold shuOsherRK3Stage1; rfl

theorem shuOsherRK3Stage2_def (L : V → V) (dt : ℝ) (u : V) :
    shuOsherRK3Stage2 L dt u =
      (3 / 4 : ℝ) • u +
        (1 / 4 : ℝ) • (shuOsherRK3Stage1 L dt u + dt • L (shuOsherRK3Stage1 L dt u)) := by
  unfold shuOsherRK3Stage2; rfl

theorem shuOsherRK3Step_def (L : V → V) (dt : ℝ) (u : V) :
    shuOsherRK3Step L dt u =
      (1 / 3 : ℝ) • u +
        (2 / 3 : ℝ) • (shuOsherRK3Stage2 L dt u + dt • L (shuOsherRK3Stage2 L dt u)) := by
  unfold shuOsherRK3Step; rfl

/-- Equivalence between `shuOsherRK3Stage1` and stage `1` of `RungeKutta.shuOsherStages`. -/
theorem shuOsherRK3Stage1_eq_shuOsherStages (L : V → V) (dt : ℝ) (u : V) :
    shuOsherRK3Stage1 L dt u =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 1 := by
  have hsol := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u)) 1
  rw [Fin.sum_univ_three, shuOsherRK3Tableau_matrix_one_zero,
    shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 1),
    shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2)] at hsol
  simp only [Fin.val_zero, Fin.val_one, shuOsherStages_zero, zero_smul, add_zero, one_smul] at hsol
  rw [← hsol, shuOsherRK3Stage1_def]

/-- Equivalence between `shuOsherRK3Stage2` and stage `2` of `RungeKutta.shuOsherStages`. -/
theorem shuOsherRK3Stage2_eq_shuOsherStages (L : V → V) (dt : ℝ) (u : V) :
    shuOsherRK3Stage2 L dt u =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 2 := by
  have hsol := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u)) 2
  rw [Fin.sum_univ_three, shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (by decide : (2 : Fin 3) ≤ 2)] at hsol
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero, zero_smul,
    add_zero] at hsol
  rw [← shuOsherRK3Stage1_eq_shuOsherStages] at hsol
  rw [← hsol, shuOsherRK3Stage2_def, shuOsherRK3Stage1_def]
  module

/-- Equivalence between `shuOsherRK3Step` and stage `3` of `RungeKutta.shuOsherStages`. -/
theorem shuOsherRK3Step_eq_shuOsherStages (L : V → V) (dt : ℝ) (u : V) :
    shuOsherRK3Step L dt u =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3 := by
  rw [shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply, Fin.sum_univ_three,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero]
  rw [← shuOsherRK3Stage1_eq_shuOsherStages, ← shuOsherRK3Stage2_eq_shuOsherStages,
    shuOsherRK3Step_def, shuOsherRK3Stage2_def, shuOsherRK3Stage1_def]
  module

/-- The explicit stage triple `(u, u⁽¹⁾, u⁽²⁾)` solves the Butcher stage equation of
`shuOsherRK3Tableau`. -/
theorem shuOsherRK3_stages_isStageSolution (L : V → V) (dt : ℝ) (u : V) :
    let Y : Fin 3 → V := fun i ↦
      if i = 0 then u else if i = 1 then shuOsherRK3Stage1 L dt u else shuOsherRK3Stage2 L dt u
    shuOsherRK3Tableau.IsStageSolution L dt u Y := by
  have hfun : (fun i : Fin 3 ↦
      if i = 0 then u else if i = 1 then shuOsherRK3Stage1 L dt u
      else shuOsherRK3Stage2 L dt u) =
      fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u i := by
    funext i
    fin_cases i
    · simp
    · simp [shuOsherRK3Stage1_eq_shuOsherStages]
    · simp [shuOsherRK3Stage2_eq_shuOsherStages]
  dsimp only
  rw [hfun]
  exact shuOsherRK3Tableau_isStageSolution L dt u

/-- `shuOsherRK3Step` equals the canonical Butcher stage readout of `shuOsherRK3Tableau`. -/
theorem shuOsherRK3Step_eq_stageOut (L : V → V) (dt : ℝ) (u : V) :
    let Y : Fin 3 → V := fun i ↦
      if i = 0 then u else if i = 1 then shuOsherRK3Stage1 L dt u else shuOsherRK3Stage2 L dt u
    shuOsherRK3Step L dt u = shuOsherRK3Tableau.stageOut L dt u Y := by
  have hfun : (fun i : Fin 3 ↦
      if i = 0 then u else if i = 1 then shuOsherRK3Stage1 L dt u
      else shuOsherRK3Stage2 L dt u) =
      fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u i := by
    funext i
    fin_cases i
    · simp
    · simp [shuOsherRK3Stage1_eq_shuOsherStages]
    · simp [shuOsherRK3Stage2_eq_shuOsherStages]
  dsimp only
  rw [hfun, shuOsherRK3Step_eq_shuOsherStages]
  exact shuOsherStages_three_eq_stageOut L dt u

/-- Classical third-order Butcher accuracy conditions of `shuOsherRK3Tableau`. -/
theorem shuOsherRK3Step_isOrderThree : shuOsherRK3Tableau.IsOrderThree :=
  shuOsherRK3Tableau_isOrderThree

/-- **Gottlieb–Shu–Osher strong stability preservation for `shuOsherRK3Step`**: if `J : V → ℝ`
is convex on `V` and forward Euler decreases `J` for all steps `τ ∈ [0, τ_FE]`, then all stages
and `shuOsherRK3Step L dt u` satisfy `J (...) ≤ J u` for `0 ≤ dt ≤ τ_FE`. -/
theorem shuOsherRK3Step_strong_stability {J : V → ℝ} {L : V → V} {τ_FE dt : ℝ} (u : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ v : V, J (forwardEulerStep L τ v) ≤ J v)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) :
    J (shuOsherRK3Stage1 L dt u) ≤ J u ∧
      J (shuOsherRK3Stage2 L dt u) ≤ J u ∧
      J (shuOsherRK3Step L dt u) ≤ J u := by
  have h := (shuOsherRK3_strong_stability u hJ hFE hdt_nonneg hdt_le).1
  rw [shuOsherRK3Stage1_eq_shuOsherStages, shuOsherRK3Stage2_eq_shuOsherStages,
    shuOsherRK3Step_eq_shuOsherStages]
  exact ⟨h 1 (by decide), h 2 (by decide), h 3 le_rfl⟩

/-- Forward-Euler decomposition of `shuOsherRK3Stage1`. -/
theorem shuOsherRK3Stage1_eq_fe (L : V → V) (dt : ℝ) (u : V) :
    shuOsherRK3Stage1 L dt u = forwardEulerStep L dt u := by
  rw [shuOsherRK3Stage1_def, forwardEulerStep_apply]

/-- Convex-combination decomposition of `shuOsherRK3Stage2` in terms of forward Euler steps. -/
theorem shuOsherRK3Stage2_eq_convex_fe (L : V → V) (dt : ℝ) (u : V) :
    shuOsherRK3Stage2 L dt u =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • forwardEulerStep L dt (forwardEulerStep L dt u) := by
  rw [shuOsherRK3Stage2_def, shuOsherRK3Stage1_def, forwardEulerStep_apply, forwardEulerStep_apply]

/-- Convex-combination decomposition of `shuOsherRK3Step` in terms of forward Euler steps. -/
theorem shuOsherRK3Step_eq_convex_fe (L : V → V) (dt : ℝ) (u : V) :
    shuOsherRK3Step L dt u =
      (1 / 3 : ℝ) • u +
        (2 / 3 : ℝ) • forwardEulerStep L dt (shuOsherRK3Stage2 L dt u) := by
  rw [shuOsherRK3Step_def, forwardEulerStep_apply]

/-- **Convex Invariant-Domain Preservation**: if `S : Set V` is convex and forward Euler
$v \mapsto v + \Delta t\,\mathcal{L}(v)$ maps `S` into `S`, then `shuOsherRK3Step L dt` maps `S`
into `S`. -/
theorem shuOsherRK3Step_mem_of_convex {S : Set V} (hS : Convex ℝ S) {L : V → V} {dt : ℝ}
    (hFE : ∀ v ∈ S, forwardEulerStep L dt v ∈ S) {u : V} (hu : u ∈ S) :
    shuOsherRK3Step L dt u ∈ S := by
  have hu1 : shuOsherRK3Stage1 L dt u ∈ S := hFE u hu
  have hfe1 : forwardEulerStep L dt (shuOsherRK3Stage1 L dt u) ∈ S := hFE _ hu1
  have hu2 : shuOsherRK3Stage2 L dt u ∈ S := by
    rw [shuOsherRK3Stage2_def]
    exact hS hu hfe1 (by norm_num) (by norm_num) (by norm_num)
  have hfe2 : forwardEulerStep L dt (shuOsherRK3Stage2 L dt u) ∈ S := hFE _ hu2
  rw [shuOsherRK3Step_def]
  exact hS hu hfe2 (by norm_num) (by norm_num) (by norm_num)

/-- 1-D Euler invariant-domain preservation under `shuOsherRK3Step`: whenever a forward-Euler step
preserves pointwise membership in `eulerAdmissibleSet 1` across `I`, `shuOsherRK3Step` preserves
it as well. -/
theorem shuOsherRK3Step_admissible1D
    {L : (ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) → (ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)}
    {dt : ℝ} {I : Set ℤ}
    (hFE : ∀ U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ,
      (∀ j ∈ I, U j ∈ eulerAdmissibleSet 1) →
      ∀ j ∈ I, forwardEulerStep L dt U j ∈ eulerAdmissibleSet 1)
    {U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hU : ∀ j ∈ I, U j ∈ eulerAdmissibleSet 1) :
    ∀ j ∈ I, shuOsherRK3Step L dt U j ∈ eulerAdmissibleSet 1 := by
  let S : Set (ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :=
    {W | ∀ j ∈ I, W j ∈ eulerAdmissibleSet 1}
  have hS : Convex ℝ S := by
    intro W₁ hW₁ W₂ hW₂ a b ha hb hab j hj
    exact convex_eulerAdmissibleSet 1 (hW₁ j hj) (hW₂ j hj) ha hb hab
  exact shuOsherRK3Step_mem_of_convex hS hFE hU

/-- 2-D Euler invariant-domain preservation under `shuOsherRK3Step`: whenever a forward-Euler step
preserves pointwise membership in `eulerAdmissibleSet 2` across `I`, `shuOsherRK3Step` preserves
it as well. -/
theorem shuOsherRK3Step_admissible2D
    {L : (ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) →
      (ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)}
    {dt : ℝ} {I : Set (ℤ × ℤ)}
    (hFE : ∀ U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ,
      (∀ j k, (j, k) ∈ I → U j k ∈ eulerAdmissibleSet 2) →
      ∀ j k, (j, k) ∈ I → forwardEulerStep L dt U j k ∈ eulerAdmissibleSet 2)
    {U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hU : ∀ j k, (j, k) ∈ I → U j k ∈ eulerAdmissibleSet 2) :
    ∀ j k, (j, k) ∈ I → shuOsherRK3Step L dt U j k ∈ eulerAdmissibleSet 2 := by
  let S : Set (ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {W | ∀ j k, (j, k) ∈ I → W j k ∈ eulerAdmissibleSet 2}
  have hS : Convex ℝ S := by
    intro W₁ hW₁ W₂ hW₂ a b ha hb hab j k hjk
    exact convex_eulerAdmissibleSet 2 (hW₁ j k hjk) (hW₂ j k hjk) ha hb hab
  exact shuOsherRK3Step_mem_of_convex hS hFE hU

/-- **Third-Order Linear ODE Consistency**: on the linear test operator
$\mathcal{L}(u) = \lambda u$, `shuOsherRK3Step` reproduces the exact third-order Taylor polynomial
$\bigl(1 + \Delta t\,\lambda + \frac{1}{2}(\Delta t\,\lambda)^2 +
\frac{1}{6}(\Delta t\,\lambda)^3\bigr) u$. -/
theorem shuOsherRK3Step_linear_ode (lam dt : ℝ) (u : V) :
    shuOsherRK3Step (fun v : V ↦ lam • v) dt u =
      (1 + dt * lam + (dt * lam) ^ 2 / 2 + (dt * lam) ^ 3 / 6) • u := by
  have hu1 : shuOsherRK3Stage1 (fun v : V ↦ lam • v) dt u = (1 + dt * lam) • u := by
    rw [shuOsherRK3Stage1_def, add_smul, one_smul, smul_smul]
  have hu2 : shuOsherRK3Stage2 (fun v : V ↦ lam • v) dt u =
      (1 + (dt * lam) / 2 + (dt * lam) ^ 2 / 4) • u := by
    rw [shuOsherRK3Stage2_def, hu1]
    simp only [add_smul, one_smul, smul_add, smul_smul]
    module
  rw [shuOsherRK3Step_def, hu2]
  simp only [add_smul, one_smul, smul_add, smul_smul]
  module

/-- **Linear Invariant Conservation**: any linear functional $\Phi : V \to_{\mathbb{R}} W$
annihilating $\mathcal{L}$ along the stage evaluations is preserved by `shuOsherRK3Step`. -/
theorem linear_shuOsherRK3Step_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Φ : V →ₗ[ℝ] W) (L : V → V) (dt : ℝ) (u : V)
    (h0 : Φ (L u) = 0)
    (h1 : Φ (L (shuOsherRK3Stage1 L dt u)) = 0)
    (h2 : Φ (L (shuOsherRK3Stage2 L dt u)) = 0) :
    Φ (shuOsherRK3Step L dt u) = Φ u := by
  have hΦ1 : Φ (shuOsherRK3Stage1 L dt u) = Φ u := by
    rw [shuOsherRK3Stage1_def, map_add, map_smul, h0, smul_zero, add_zero]
  have hΦ2 : Φ (shuOsherRK3Stage2 L dt u) = Φ u := by
    rw [shuOsherRK3Stage2_def, map_add, map_smul, map_smul, map_add, map_smul, hΦ1, h1, smul_zero,
      add_zero]
    module
  rw [shuOsherRK3Step_def, map_add, map_smul, map_smul, map_add, map_smul, hΦ2, h2, smul_zero,
    add_zero]
  module

/-- **Exact 1-D Discrete Conservation**: if the spatial semi-discrete operator sums to zero over a
finite index set `s` at the initial and intermediate stages, `shuOsherRK3Step` preserves the sum
$\sum_{j \in s} U_j$ identically. -/
theorem sum_shuOsherRK3Step_eq {ι : Type*} (s : Finset ι) (L : (ι → V) → (ι → V))
    (dt : ℝ) (u : ι → V)
    (h0 : ∑ i ∈ s, L u i = 0)
    (h1 : ∑ i ∈ s, L (shuOsherRK3Stage1 L dt u) i = 0)
    (h2 : ∑ i ∈ s, L (shuOsherRK3Stage2 L dt u) i = 0) :
    ∑ i ∈ s, shuOsherRK3Step L dt u i = ∑ i ∈ s, u i := by
  let Φ : (ι → V) →ₗ[ℝ] V :=
    { toFun := fun f ↦ ∑ i ∈ s, f i
      map_add' := fun f g ↦ Finset.sum_add_distrib
      map_smul' := fun c f ↦ by simp [Finset.smul_sum] }
  exact linear_shuOsherRK3Step_eq Φ L dt u h0 h1 h2

/-- **Exact 2-D Discrete Conservation**: if the 2-D spatial operator sums to zero over `sx ×ˢ sy` at
the initial and intermediate stages, `shuOsherRK3Step` preserves $\sum_{j, k} U_{j, k}$. -/
theorem sum_sum_shuOsherRK3Step_eq {ι₁ ι₂ : Type*} (sx : Finset ι₁) (sy : Finset ι₂)
    (L : (ι₁ → ι₂ → V) → (ι₁ → ι₂ → V)) (dt : ℝ) (u : ι₁ → ι₂ → V)
    (h0 : ∑ j ∈ sx, ∑ k ∈ sy, L u j k = 0)
    (h1 : ∑ j ∈ sx, ∑ k ∈ sy, L (shuOsherRK3Stage1 L dt u) j k = 0)
    (h2 : ∑ j ∈ sx, ∑ k ∈ sy, L (shuOsherRK3Stage2 L dt u) j k = 0) :
    ∑ j ∈ sx, ∑ k ∈ sy, shuOsherRK3Step L dt u j k = ∑ j ∈ sx, ∑ k ∈ sy, u j k := by
  let Φ : (ι₁ → ι₂ → V) →ₗ[ℝ] V :=
    { toFun := fun f ↦ ∑ j ∈ sx, ∑ k ∈ sy, f j k
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [Finset.smul_sum] }
  exact linear_shuOsherRK3Step_eq Φ L dt u h0 h1 h2

/-- Coupling of `shuOsherRK3Step` with the 1-D semi-discrete LDCU operator `ldcuSemiDiscreteRHS1D`:
when boundary fluxes match at each stage ($F_{j_{\max}} = F_{j_{\min} - 1}$), the total cell
integral $\sum_{j = j_{\min}}^{j_{\max}} U_j$ is conserved identically. -/
theorem sum_Icc_shuOsherRK3Step_ldcu1D_eq (dx dt : ℝ)
    (F : (ℤ → V) → (ℤ → V)) (u : ℤ → V) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hF0 : F u jMax = F u (jMin - 1))
    (hF1 : F (shuOsherRK3Stage1 (fun w ↦ ldcuSemiDiscreteRHS1D dx (F w)) dt u) jMax =
      F (shuOsherRK3Stage1 (fun w ↦ ldcuSemiDiscreteRHS1D dx (F w)) dt u) (jMin - 1))
    (hF2 : F (shuOsherRK3Stage2 (fun w ↦ ldcuSemiDiscreteRHS1D dx (F w)) dt u) jMax =
      F (shuOsherRK3Stage2 (fun w ↦ ldcuSemiDiscreteRHS1D dx (F w)) dt u) (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax,
        shuOsherRK3Step (fun w ↦ ldcuSemiDiscreteRHS1D dx (F w)) dt u j =
      ∑ j ∈ Finset.Icc jMin jMax, u j :=
  sum_shuOsherRK3Step_eq (Finset.Icc jMin jMax)
    (fun w ↦ ldcuSemiDiscreteRHS1D dx (F w)) dt u
    (sum_Icc_ldcuSemiDiscreteRHS1D_eq_zero_of_flux_eq dx (F u) h hF0)
    (sum_Icc_ldcuSemiDiscreteRHS1D_eq_zero_of_flux_eq dx _ h hF1)
    (sum_Icc_ldcuSemiDiscreteRHS1D_eq_zero_of_flux_eq dx _ h hF2)

/-- Coupling of `shuOsherRK3Step` with the 2-D semi-discrete LDCU operator `ldcuSemiDiscreteRHS2D`:
when opposing-face boundary fluxes match at each RK stage, the rectangular integral
$\sum_{j, k} U_{j, k}$ is conserved identically. -/
theorem sum_Icc_shuOsherRK3Step_ldcu2D_eq (dx dy dt : ℝ)
    (F G : (ℤ → ℤ → V) → (ℤ → ℤ → V)) (u : ℤ → ℤ → V)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    (hF0 : ∀ k ∈ Finset.Icc kMin kMax, F u jMax k = F u (jMin - 1) k)
    (hG0 : ∀ j ∈ Finset.Icc jMin jMax, G u j kMax = G u j (kMin - 1))
    (hF1 : ∀ k ∈ Finset.Icc kMin kMax,
      F (shuOsherRK3Stage1 (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u) jMax k =
        F (shuOsherRK3Stage1 (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u)
          (jMin - 1) k)
    (hG1 : ∀ j ∈ Finset.Icc jMin jMax,
      G (shuOsherRK3Stage1 (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u) j kMax =
        G (shuOsherRK3Stage1 (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u)
          j (kMin - 1))
    (hF2 : ∀ k ∈ Finset.Icc kMin kMax,
      F (shuOsherRK3Stage2 (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u) jMax k =
        F (shuOsherRK3Stage2 (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u)
          (jMin - 1) k)
    (hG2 : ∀ j ∈ Finset.Icc jMin jMax,
      G (shuOsherRK3Stage2 (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u) j kMax =
        G (shuOsherRK3Stage2 (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u)
          j (kMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        shuOsherRK3Step (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u j k =
      ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, u j k :=
  sum_sum_shuOsherRK3Step_eq (Finset.Icc jMin jMax) (Finset.Icc kMin kMax)
    (fun w ↦ ldcuSemiDiscreteRHS2D dx dy (F w) (G w)) dt u
    (sum_Icc_ldcuSemiDiscreteRHS2D_eq_zero_of_flux_eq dx dy (F u) (G u) hj hk hF0 hG0)
    (sum_Icc_ldcuSemiDiscreteRHS2D_eq_zero_of_flux_eq dx dy _ _ hj hk hF1 hG1)
    (sum_Icc_ldcuSemiDiscreteRHS2D_eq_zero_of_flux_eq dx dy _ _ hj hk hF2 hG2)

end ShuOsherRK3

/-! ### 2. Section 3 Numerical Parameters and CFL Admissibility (`L570`, `L574–575`) -/

section ParametersAndCFL

/-- Ideal-gas adiabatic index $\gamma = 1.4 = 7 / 5$ used across all Section 3 benchmarks
(`L570`). -/
def ldcuGamma : ℝ := 7 / 5

/-- CFL number $\mathrm{CFL} = 0.475 = 19 / 40$ used for 3-stage SSP-RK3 time stepping (`L574`). -/
def ldcuCFL : ℝ := 19 / 40

/-- Small desingularization parameter $\varepsilon = 10^{-12}$ used in the wave-speed / flux
desingularization (`L575`). -/
def ldcuEps : ℝ := (10 : ℝ)⁻¹ ^ 12

theorem ldcuGamma_def : ldcuGamma = 7 / 5 := by unfold ldcuGamma; rfl
theorem ldcuCFL_def : ldcuCFL = 19 / 40 := by unfold ldcuCFL; rfl
theorem ldcuEps_def : ldcuEps = (10 : ℝ)⁻¹ ^ 12 := by unfold ldcuEps; rfl

theorem one_lt_ldcuGamma : 1 < ldcuGamma := by rw [ldcuGamma_def]; norm_num
theorem ldcuGamma_pos : 0 < ldcuGamma := by rw [ldcuGamma_def]; norm_num
theorem ldcuCFL_pos : 0 < ldcuCFL := by rw [ldcuCFL_def]; norm_num
theorem ldcuCFL_le_one : ldcuCFL ≤ 1 := by rw [ldcuCFL_def]; norm_num
theorem ldcuEps_pos : 0 < ldcuEps := by rw [ldcuEps_def]; positivity
theorem ldcuEps_lt_one : ldcuEps < 1 := by rw [ldcuEps_def]; norm_num

/-- 1-D CFL admissibility for `ldcuCFL = 0.475`: any positive time step satisfying
$\Delta t \cdot a_{\max} \le 0.475\,\Delta x$ satisfies `SatisfiesCFLCondition`. -/
theorem ldcuCFL_satisfiesCFL1D {dt dx aMax : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (ha : 0 ≤ aMax)
    (hcfl : dt * aMax ≤ ldcuCFL * dx) :
    SatisfiesCFLCondition dt dx aMax ldcuCFL :=
  ⟨hdt, hdx, ha, ldcuCFL_pos, ldcuCFL_le_one, hcfl⟩

/-- The explicit 1-D CFL time step `cflTimeStep ldcuCFL dx aMax` satisfies `SatisfiesCFLCondition`
whenever $\Delta x > 0$ and $a_{\max} > 0$. -/
theorem ldcuCFL_cflTimeStep_satisfiesCFL1D {dx aMax : ℝ} (hdx : 0 < dx) (ha : 0 < aMax) :
    SatisfiesCFLCondition (cflTimeStep ldcuCFL dx aMax) dx aMax ldcuCFL :=
  satisfiesCFLCondition_cflTimeStep ldcuCFL_pos ldcuCFL_le_one hdx ha

/-- 2-D split CFL admissibility for `ldcuCFL = 0.475`: any positive time step satisfying
$\Delta t\,(a_{\max}/\Delta x + b_{\max}/\Delta y) \le 0.475$ satisfies `SatisfiesCFL2D`. -/
theorem ldcuCFL_satisfiesCFL2D {dt dx dy aMax bMax : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (hdy : 0 < dy) (ha : 0 ≤ aMax) (hb : 0 ≤ bMax)
    (hcfl : dt * (aMax / dx + bMax / dy) ≤ ldcuCFL) :
    SatisfiesCFL2D dt dx dy aMax bMax ldcuCFL :=
  ⟨hdt, hdx, hdy, ha, hb, ldcuCFL_pos, ldcuCFL_le_one, hcfl⟩

end ParametersAndCFL

/-! ### 3. Free and Solid-Wall Reflective Boundary Conditions (`L586–587`, `L642–643`, `L662`) -/

section BoundaryConditions

/-- 1-D free (zero-order extrapolation) boundary condition on `[jMin, jMax]` (`L586–587`):
sets $\xbar{\mathbf{U}}_j := \xbar{\mathbf{U}}_{j_{\min}}$ for $j < j_{\min}$ (in particular
$\xbar{\mathbf{U}}_0 := \xbar{\mathbf{U}}_1$ for $j_{\min} = 1$) and
$\xbar{\mathbf{U}}_j := \xbar{\mathbf{U}}_{j_{\max}}$ for $j > j_{\max}$ (in particular
$\xbar{\mathbf{U}}_{N+1} := \xbar{\mathbf{U}}_N$ for $j_{\max} = N$). -/
def freeBC1D {E : Type*} (jMin jMax : ℤ) (U : ℤ → E) (j : ℤ) : E :=
  if j < jMin then U jMin else if jMax < j then U jMax else U j

theorem freeBC1D_def {E : Type*} (jMin jMax : ℤ) (U : ℤ → E) (j : ℤ) :
    freeBC1D jMin jMax U j =
      if j < jMin then U jMin else if jMax < j then U jMax else U j := by
  unfold freeBC1D; rfl

/-- Left ghost-cell formula $\xbar{\mathbf{U}}_{j_{\min} - 1} = \xbar{\mathbf{U}}_{j_{\min}}$
(`L586`). -/
@[simp, grind =]
theorem freeBC1D_left_ghost {E : Type*} (jMin jMax : ℤ) (U : ℤ → E) :
    freeBC1D jMin jMax U (jMin - 1) = U jMin := by
  rw [freeBC1D_def, ite_eq_left (by omega)]

/-- Right ghost-cell formula $\xbar{\mathbf{U}}_{j_{\max} + 1} = \xbar{\mathbf{U}}_{j_{\max}}$
(`L587`). -/
@[simp, grind =]
theorem freeBC1D_right_ghost {E : Type*} (jMin jMax : ℤ) (U : ℤ → E) (h : jMin ≤ jMax) :
    freeBC1D jMin jMax U (jMax + 1) = U jMax := by
  rw [freeBC1D_def, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- Interior cells $j \in [j_{\min}, j_{\max}]$ are left unchanged by `freeBC1D`. -/
theorem freeBC1D_of_mem_Icc {E : Type*} {jMin jMax j : ℤ} (U : ℤ → E)
    (hj : j ∈ Finset.Icc jMin jMax) :
    freeBC1D jMin jMax U j = U j := by
  rw [Finset.mem_Icc] at hj
  rw [freeBC1D_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `freeBC1D` preserves membership in any invariant set `S` across all $j \in \mathbb{Z}$. -/
theorem freeBC1D_mem_of_mem {E : Type*} {S : Set E} {jMin jMax : ℤ} (h : jMin ≤ jMax)
    {U : ℤ → E} (hU : ∀ j ∈ Finset.Icc jMin jMax, U j ∈ S) (j : ℤ) :
    freeBC1D jMin jMax U j ∈ S := by
  rw [freeBC1D_def]
  split_ifs with h1 h2
  · exact hU jMin (Finset.left_mem_Icc.mpr h)
  · exact hU jMax (Finset.right_mem_Icc.mpr h)
  · exact hU j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Under `freeBC1D` with zero boundary slopes, the outer boundary numerical fluxes at
$j_{\min} - 1/2$ and $j_{\max} + 1/2$ equal the physical Euler fluxes at the boundary cells
$j_{\min}$ and $j_{\max}$. -/
theorem freeBC1D_boundary_flux_eq {γ ε aMinusL aPlusL aMinusR aPlusR : ℝ}
    (hε : 0 < ε) (haML : aMinusL ≤ 0) (haPL : 0 ≤ aPlusL)
    (haMR : aMinusR ≤ 0) (haPR : 0 ≤ aPlusR)
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    let UExt := freeBC1D jMin jMax U
    ldcuFlux1DDesing γ ε aMinusL aPlusL (UExt (jMin - 1)) (UExt jMin) =
        eulerFlux1D γ (U jMin) ∧
      ldcuFlux1DDesing γ ε aMinusR aPlusR (UExt jMax) (UExt (jMax + 1)) =
        eulerFlux1D γ (U jMax) := by
  dsimp only
  rw [freeBC1D_left_ghost, freeBC1D_right_ghost jMin jMax U h,
    freeBC1D_of_mem_Icc U (Finset.left_mem_Icc.mpr h),
    freeBC1D_of_mem_Icc U (Finset.right_mem_Icc.mpr h)]
  exact ⟨ldcuFlux1DDesing_self γ hε haML haPL (U jMin),
    ldcuFlux1DDesing_self γ hε haMR haPR (U jMax)⟩

/-- Exact discrete conservation under `freeBC1D` whenever the left and right boundary cell states
coincide ($U_{j_{\max}} = U_{j_{\min}}$). -/
theorem sum_Icc_ldcu1D_freeBC_eq_zero {γ ε dx aMinusL aPlusL aMinusR aPlusR : ℝ}
    (hε : 0 < ε) (haML : aMinusL ≤ 0) (haPL : 0 ≤ aPlusL)
    (haMR : aMinusR ≤ 0) (haPR : 0 ≤ aPlusR)
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
    (F : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
    (hFL : F (jMin - 1) =
      ldcuFlux1DDesing γ ε aMinusL aPlusL
        (freeBC1D jMin jMax U (jMin - 1)) (freeBC1D jMin jMax U jMin))
    (hFR : F jMax =
      ldcuFlux1DDesing γ ε aMinusR aPlusR
        (freeBC1D jMin jMax U jMax) (freeBC1D jMin jMax U (jMax + 1)))
    (hBC : U jMax = U jMin) :
    ∑ j ∈ Finset.Icc jMin jMax, ldcuSemiDiscreteRHS1D dx F j = 0 := by
  have ⟨hL, hR⟩ := freeBC1D_boundary_flux_eq (γ := γ) hε haML haPL haMR haPR h U
  apply sum_Icc_ldcuSemiDiscreteRHS1D_eq_zero_of_flux_eq dx F h
  rw [hFR, hFL, hR, hL, hBC]

/-- 2-D free (zero-order extrapolation) boundary condition on `[jMin, jMax] × [kMin, kMax]`
(`L624`, `L643`). -/
def freeBC2D {E : Type*} (jMin jMax kMin kMax : ℤ) (U : ℤ → ℤ → E) (j k : ℤ) : E :=
  U (if j < jMin then jMin else if jMax < j then jMax else j)
    (if k < kMin then kMin else if kMax < k then kMax else k)

theorem freeBC2D_def {E : Type*} (jMin jMax kMin kMax : ℤ) (U : ℤ → ℤ → E) (j k : ℤ) :
    freeBC2D jMin jMax kMin kMax U j k =
      U (if j < jMin then jMin else if jMax < j then jMax else j)
        (if k < kMin then kMin else if kMax < k then kMax else k) := by
  unfold freeBC2D; rfl

/-- Interior cells `(j, k) ∈ [jMin, jMax] × [kMin, kMax]` are left unchanged by `freeBC2D`. -/
theorem freeBC2D_of_mem_Icc {E : Type*} {jMin jMax kMin kMax j k : ℤ} (U : ℤ → ℤ → E)
    (hj : j ∈ Finset.Icc jMin jMax) (hk : k ∈ Finset.Icc kMin kMax) :
    freeBC2D jMin jMax kMin kMax U j k = U j k := by
  rw [Finset.mem_Icc] at hj hk
  rw [freeBC2D_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `freeBC2D` preserves membership in any invariant set `S` across all `(j, k) ∈ ℤ × ℤ`. -/
theorem freeBC2D_mem_of_mem {E : Type*} {S : Set E} {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) {U : ℤ → ℤ → E}
    (hU : ∀ j ∈ Finset.Icc jMin jMax, ∀ k ∈ Finset.Icc kMin kMax, U j k ∈ S) (j k : ℤ) :
    freeBC2D jMin jMax kMin kMax U j k ∈ S := by
  rw [freeBC2D_def]
  split_ifs with h1 h2 h3 h4
  · exact hU jMin (Finset.left_mem_Icc.mpr hj) kMin (Finset.left_mem_Icc.mpr hk)
  · exact hU jMin (Finset.left_mem_Icc.mpr hj) kMax (Finset.right_mem_Icc.mpr hk)
  · exact hU jMin (Finset.left_mem_Icc.mpr hj) k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact hU jMax (Finset.right_mem_Icc.mpr hj) kMin (Finset.left_mem_Icc.mpr hk)
  · exact hU jMax (Finset.right_mem_Icc.mpr hj) kMax (Finset.right_mem_Icc.mpr hk)
  · exact hU jMax (Finset.right_mem_Icc.mpr hj) k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact hU j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) kMin (Finset.left_mem_Icc.mpr hk)
  · exact hU j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) kMax (Finset.right_mem_Icc.mpr hk)
  · exact hU j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- 2-D solid-wall reflective operator across an $x$-normal wall (`L642`, `L662`): negates the
normal momentum $m_x$ while preserving density $\rho$, tangential momentum $m_y$, and total
energy $E$. -/
def wallReflectX (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D U.1 (-U.2.1 0) (U.2.1 1) U.2.2

/-- 2-D solid-wall reflective operator across a $y$-normal wall (`L642`, `L662`): negates the
normal momentum $m_y$ while preserving density $\rho$, tangential momentum $m_x$, and total
energy $E$. -/
def wallReflectY (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D U.1 (U.2.1 0) (-U.2.1 1) U.2.2

theorem wallReflectX_def (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    wallReflectX U = mkEuler2D U.1 (-U.2.1 0) (U.2.1 1) U.2.2 := by
  unfold wallReflectX; rfl

theorem wallReflectY_def (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    wallReflectY U = mkEuler2D U.1 (U.2.1 0) (-U.2.1 1) U.2.2 := by
  unfold wallReflectY; rfl

@[simp, grind =] theorem wallReflectX_fst (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (wallReflectX U).1 = U.1 := by unfold wallReflectX; rfl
@[simp, grind =] theorem wallReflectX_momentum_zero (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (wallReflectX U).2.1 0 = -U.2.1 0 := by unfold wallReflectX; rfl
@[simp, grind =] theorem wallReflectX_momentum_one (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (wallReflectX U).2.1 1 = U.2.1 1 := by unfold wallReflectX; rfl
@[simp, grind =] theorem wallReflectX_energy (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (wallReflectX U).2.2 = U.2.2 := by unfold wallReflectX; rfl

@[simp, grind =] theorem wallReflectY_fst (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (wallReflectY U).1 = U.1 := by unfold wallReflectY; rfl
@[simp, grind =] theorem wallReflectY_momentum_zero (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (wallReflectY U).2.1 0 = U.2.1 0 := by unfold wallReflectY; rfl
@[simp, grind =] theorem wallReflectY_momentum_one (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (wallReflectY U).2.1 1 = -U.2.1 1 := by unfold wallReflectY; rfl
@[simp, grind =] theorem wallReflectY_energy (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (wallReflectY U).2.2 = U.2.2 := by unfold wallReflectY; rfl

@[simp, grind =] theorem wallReflectX_involutive (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    wallReflectX (wallReflectX U) = U := by
  refine eulerState2D_ext rfl ?_ rfl rfl
  simp

@[simp, grind =] theorem wallReflectY_involutive (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    wallReflectY (wallReflectY U) = U := by
  refine eulerState2D_ext rfl rfl ?_ rfl
  simp

/-- Conjugate $x \leftrightarrow y$ relation `wallReflectY U = swap (wallReflectX (swap U))`. -/
theorem wallReflectY_eq_swap (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    wallReflectY U = eulerSwapXY (wallReflectX (eulerSwapXY U)) :=
  eulerState2D_ext rfl rfl rfl rfl

/-- Conjugate $x \leftrightarrow y$ relation `wallReflectX U = swap (wallReflectY (swap U))`. -/
theorem wallReflectX_eq_swap (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    wallReflectX U = eulerSwapXY (wallReflectY (eulerSwapXY U)) :=
  eulerState2D_ext rfl rfl rfl rfl

/-- Pressure invariance under $x$-wall reflection `wallReflectX`. -/
@[simp, grind =]
theorem eulerPressureOfCons_wallReflectX (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerPressureOfCons γ (wallReflectX U) = eulerPressureOfCons γ U := by
  rw [eulerPressureOfCons_def, eulerPressureOfCons_def, wallReflectX_fst, wallReflectX_energy,
    norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_two, wallReflectX_momentum_zero,
    wallReflectX_momentum_one, neg_sq]

/-- Pressure invariance under $y$-wall reflection `wallReflectY`. -/
@[simp, grind =]
theorem eulerPressureOfCons_wallReflectY (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerPressureOfCons γ (wallReflectY U) = eulerPressureOfCons γ U := by
  rw [eulerPressureOfCons_def, eulerPressureOfCons_def, wallReflectY_fst, wallReflectY_energy,
    norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_two, wallReflectY_momentum_zero,
    wallReflectY_momentum_one, neg_sq]

/-- Physical admissibility equivalence under `wallReflectX`. -/
theorem wallReflectX_mem_eulerAdmissibleSet_iff (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    wallReflectX U ∈ eulerAdmissibleSet 2 ↔ U ∈ eulerAdmissibleSet 2 := by
  rw [mem_eulerAdmissibleSet_iff, mem_eulerAdmissibleSet_iff, wallReflectX_fst,
    wallReflectX_energy, norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_two,
    wallReflectX_momentum_zero, wallReflectX_momentum_one, neg_sq]

/-- Physical admissibility equivalence under `wallReflectY`. -/
theorem wallReflectY_mem_eulerAdmissibleSet_iff (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    wallReflectY U ∈ eulerAdmissibleSet 2 ↔ U ∈ eulerAdmissibleSet 2 := by
  rw [mem_eulerAdmissibleSet_iff, mem_eulerAdmissibleSet_iff, wallReflectY_fst,
    wallReflectY_energy, norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_two,
    wallReflectY_momentum_zero, wallReflectY_momentum_one, neg_sq]

/-- **Zero normal mass flux at an $x$-solid wall**:
$\mathbf{F}_1(\mathrm{wallReflectX}(\mathbf{U})) + \mathbf{F}_1(\mathbf{U}) = 0$. -/
theorem eulerFlux2DX_wallReflectX_add_fst (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DX γ (wallReflectX U) + eulerFlux2DX γ U).1 = 0 := by
  simp

/-- **Zero tangential momentum flux at an $x$-solid wall**:
$\mathbf{F}_3(\mathrm{wallReflectX}(\mathbf{U})) + \mathbf{F}_3(\mathbf{U}) = 0$. -/
theorem eulerFlux2DX_wallReflectX_add_momentum_one (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DX γ (wallReflectX U) + eulerFlux2DX γ U).2.1 1 = 0 := by
  simp [neg_mul, neg_div]

/-- **Zero normal energy flux at an $x$-solid wall**:
$\mathbf{F}_4(\mathrm{wallReflectX}(\mathbf{U})) + \mathbf{F}_4(\mathbf{U}) = 0$. -/
theorem eulerFlux2DX_wallReflectX_add_energy (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DX γ (wallReflectX U) + eulerFlux2DX γ U).2.2 = 0 := by
  simp [neg_div, mul_neg]

/-- **Zero normal mass flux at a $y$-solid wall**:
$\mathbf{G}_1(\mathrm{wallReflectY}(\mathbf{U})) + \mathbf{G}_1(\mathbf{U}) = 0$. -/
theorem eulerFlux2DY_wallReflectY_add_fst (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DY γ (wallReflectY U) + eulerFlux2DY γ U).1 = 0 := by
  simp

/-- **Zero tangential momentum flux at a $y$-solid wall**:
$\mathbf{G}_2(\mathrm{wallReflectY}(\mathbf{U})) + \mathbf{G}_2(\mathbf{U}) = 0$. -/
theorem eulerFlux2DY_wallReflectY_add_momentum_zero (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DY γ (wallReflectY U) + eulerFlux2DY γ U).2.1 0 = 0 := by
  simp [mul_neg, neg_div]

/-- **Zero normal energy flux at a $y$-solid wall**:
$\mathbf{G}_4(\mathrm{wallReflectY}(\mathbf{U})) + \mathbf{G}_4(\mathbf{U}) = 0$. -/
theorem eulerFlux2DY_wallReflectY_add_energy (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DY γ (wallReflectY U) + eulerFlux2DY γ U).2.2 = 0 := by
  simp [neg_div, mul_neg]

/-- 2-D solid-wall ghost-cell extension on all four sides of `[jMin, jMax] × [kMin, kMax]`
(used in Example 5, `L662`): applies `wallReflectX` when crossing $j < j_{\min}$ or
$j > j_{\max}$, and `wallReflectY` when crossing $k < k_{\min}$ or $k > k_{\max}$. -/
def wallAllBC2D (jMin jMax kMin kMax : ℤ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  let U0 := freeBC2D jMin jMax kMin kMax U j k
  let U1 := if j < jMin ∨ jMax < j then wallReflectX U0 else U0
  if k < kMin ∨ kMax < k then wallReflectY U1 else U1

/-- 2-D mixed solid-wall / free boundary extension on `[jMin, jMax] × [kMin, kMax]`
(used in Example 4, `L642–643`): applies `wallReflectX` at $j < j_{\min}$ ($x = 0$),
`wallReflectY` at $k < k_{\min}$ ($y = 0$), and zero-order extrapolation at $j > j_{\max}$ and
$k > k_{\max}$. -/
def wallLeftBottomFreeRightTopBC2D (jMin jMax kMin kMax : ℤ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  let U0 := freeBC2D jMin jMax kMin kMax U j k
  let U1 := if j < jMin then wallReflectX U0 else U0
  if k < kMin then wallReflectY U1 else U1

theorem wallAllBC2D_def (jMin jMax kMin kMax : ℤ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    wallAllBC2D jMin jMax kMin kMax U j k =
      let U0 := freeBC2D jMin jMax kMin kMax U j k
      let U1 := if j < jMin ∨ jMax < j then wallReflectX U0 else U0
      if k < kMin ∨ kMax < k then wallReflectY U1 else U1 := by
  unfold wallAllBC2D; rfl

theorem wallLeftBottomFreeRightTopBC2D_def (jMin jMax kMin kMax : ℤ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    wallLeftBottomFreeRightTopBC2D jMin jMax kMin kMax U j k =
      let U0 := freeBC2D jMin jMax kMin kMax U j k
      let U1 := if j < jMin then wallReflectX U0 else U0
      if k < kMin then wallReflectY U1 else U1 := by
  unfold wallLeftBottomFreeRightTopBC2D; rfl

/-- `wallAllBC2D` preserves membership in `eulerAdmissibleSet 2` across all `(j, k) ∈ ℤ × ℤ`. -/
theorem wallAllBC2D_admissible {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    {U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hU : ∀ j ∈ Finset.Icc jMin jMax, ∀ k ∈ Finset.Icc kMin kMax,
      U j k ∈ eulerAdmissibleSet 2) (j k : ℤ) :
    wallAllBC2D jMin jMax kMin kMax U j k ∈ eulerAdmissibleSet 2 := by
  rw [wallAllBC2D_def]
  have h0 : freeBC2D jMin jMax kMin kMax U j k ∈ eulerAdmissibleSet 2 :=
    freeBC2D_mem_of_mem hj hk hU j k
  have h1 : (if j < jMin ∨ jMax < j then wallReflectX (freeBC2D jMin jMax kMin kMax U j k)
      else freeBC2D jMin jMax kMin kMax U j k) ∈ eulerAdmissibleSet 2 := by
    by_cases hjw : j < jMin ∨ jMax < j
    · rw [ite_eq_left hjw]
      exact (wallReflectX_mem_eulerAdmissibleSet_iff _).mpr h0
    · rw [ite_eq_right hjw]
      exact h0
  by_cases hkw : k < kMin ∨ kMax < k
  · rw [ite_eq_left hkw]
    exact (wallReflectY_mem_eulerAdmissibleSet_iff _).mpr h1
  · rw [ite_eq_right hkw]
    exact h1

/-- `wallLeftBottomFreeRightTopBC2D` preserves membership in `eulerAdmissibleSet 2` across all
`(j, k) ∈ ℤ × ℤ`. -/
theorem wallLeftBottomFreeRightTopBC2D_admissible {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    {U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hU : ∀ j ∈ Finset.Icc jMin jMax, ∀ k ∈ Finset.Icc kMin kMax,
      U j k ∈ eulerAdmissibleSet 2) (j k : ℤ) :
    wallLeftBottomFreeRightTopBC2D jMin jMax kMin kMax U j k ∈ eulerAdmissibleSet 2 := by
  rw [wallLeftBottomFreeRightTopBC2D_def]
  have h0 : freeBC2D jMin jMax kMin kMax U j k ∈ eulerAdmissibleSet 2 :=
    freeBC2D_mem_of_mem hj hk hU j k
  have h1 : (if j < jMin then wallReflectX (freeBC2D jMin jMax kMin kMax U j k)
      else freeBC2D jMin jMax kMin kMax U j k) ∈ eulerAdmissibleSet 2 := by
    by_cases hjw : j < jMin
    · rw [ite_eq_left hjw]
      exact (wallReflectX_mem_eulerAdmissibleSet_iff _).mpr h0
    · rw [ite_eq_right hjw]
      exact h0
  by_cases hkw : k < kMin
  · rw [ite_eq_left hkw]
    exact (wallReflectY_mem_eulerAdmissibleSet_iff _).mpr h1
  · rw [ite_eq_right hkw]
    exact h1

end BoundaryConditions

/-! ### 4. Primitive-to-Conservative Constructors and Benchmark Examples 1–5 (`L577–672`) -/

section BenchmarkExamples

/-- Canonical 1-D conservative Euler state $(\rho, \rho u, \frac{p}{\gamma - 1} +
\frac{1}{2}\rho u^2)$ built from primitive variables $(\rho, u, p)$. -/
def eulerState1DOfPrim (γ ρ u p : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  mkEuler1D ρ (ρ * u) (p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2)

theorem eulerState1DOfPrim_def (γ ρ u p : ℝ) :
    eulerState1DOfPrim γ ρ u p =
      mkEuler1D ρ (ρ * u) (p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2) := by
  unfold eulerState1DOfPrim; rfl

@[simp, grind =] theorem eulerState1DOfPrim_fst (γ ρ u p : ℝ) :
    (eulerState1DOfPrim γ ρ u p).1 = ρ := by unfold eulerState1DOfPrim; rfl
@[simp, grind =] theorem eulerState1DOfPrim_momentum_apply (γ ρ u p : ℝ) (i : Fin 1) :
    (eulerState1DOfPrim γ ρ u p).2.1 i = ρ * u := by unfold eulerState1DOfPrim; rfl
@[simp, grind =] theorem eulerState1DOfPrim_energy (γ ρ u p : ℝ) :
    (eulerState1DOfPrim γ ρ u p).2.2 = p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2 := by
  unfold eulerState1DOfPrim; rfl

/-- Polytropic pressure of `eulerState1DOfPrim γ ρ u p` recovers `p` whenever $\gamma \ne 1$ and
$\rho \ne 0$. -/
theorem eulerPressureOfCons_eulerState1DOfPrim {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerPressureOfCons γ (eulerState1DOfPrim γ ρ u p) = p := by
  rw [eulerState1DOfPrim_def, eulerPressureOfCons_1d_primitive γ hρ]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1]
  ring

/-- `eulerState1DOfPrim γ ρ u p` lies in `eulerAdmissibleSet 1` whenever $\gamma > 1$, $\rho > 0$,
and $p > 0$. -/
theorem eulerState1DOfPrim_mem_eulerAdmissibleSet {γ ρ u p : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    eulerState1DOfPrim γ ρ u p ∈ eulerAdmissibleSet 1 := by
  rw [eulerState1DOfPrim_def, mem_eulerAdmissibleSet_1d_iff]
  refine ⟨hρ, ?_⟩
  have hkin : (ρ * u) ^ 2 / (2 * ρ) = (1 / 2 : ℝ) * ρ * u ^ 2 := by field_simp [hρ.ne']
  rw [hkin, add_sub_cancel_right]
  exact div_pos hp (sub_pos.mpr hγ)

/-- Canonical 2-D conservative Euler state $(\rho, \rho u, \rho v, \frac{p}{\gamma - 1} +
\frac{1}{2}\rho(u^2 + v^2))$ built from primitive variables $(\rho, u, v, p)$. -/
def eulerState2DOfPrim (γ ρ u v p : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D ρ (ρ * u) (ρ * v) (p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2))

theorem eulerState2DOfPrim_def (γ ρ u v p : ℝ) :
    eulerState2DOfPrim γ ρ u v p =
      mkEuler2D ρ (ρ * u) (ρ * v) (p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)) := by
  unfold eulerState2DOfPrim; rfl

@[simp, grind =] theorem eulerState2DOfPrim_fst (γ ρ u v p : ℝ) :
    (eulerState2DOfPrim γ ρ u v p).1 = ρ := by unfold eulerState2DOfPrim; rfl
@[simp, grind =] theorem eulerState2DOfPrim_momentum_zero (γ ρ u v p : ℝ) :
    (eulerState2DOfPrim γ ρ u v p).2.1 0 = ρ * u := by unfold eulerState2DOfPrim; rfl
@[simp, grind =] theorem eulerState2DOfPrim_momentum_one (γ ρ u v p : ℝ) :
    (eulerState2DOfPrim γ ρ u v p).2.1 1 = ρ * v := by unfold eulerState2DOfPrim; rfl
@[simp, grind =] theorem eulerState2DOfPrim_energy (γ ρ u v p : ℝ) :
    (eulerState2DOfPrim γ ρ u v p).2.2 =
      p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) := by
  unfold eulerState2DOfPrim; rfl

/-- Polytropic pressure of `eulerState2DOfPrim γ ρ u v p` recovers `p` whenever $\gamma \ne 1$ and
$\rho \ne 0$. -/
theorem eulerPressureOfCons_eulerState2DOfPrim {γ ρ u v p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerPressureOfCons γ (eulerState2DOfPrim γ ρ u v p) = p := by
  rw [eulerState2DOfPrim_def, eulerPressureOfCons_2d_primitive γ hρ]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1]
  ring

/-- `eulerState2DOfPrim γ ρ u v p` lies in `eulerAdmissibleSet 2` whenever $\gamma > 1$, $\rho > 0$,
and $p > 0$. -/
theorem eulerState2DOfPrim_mem_eulerAdmissibleSet {γ ρ u v p : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    eulerState2DOfPrim γ ρ u v p ∈ eulerAdmissibleSet 2 := by
  rw [eulerState2DOfPrim_def, mem_eulerAdmissibleSet_2d_iff]
  refine ⟨hρ, ?_⟩
  have hkin : ((ρ * u) ^ 2 + (ρ * v) ^ 2) / (2 * ρ) = (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) := by
    field_simp [hρ.ne']
  rw [hkin, add_sub_cancel_right]
  exact div_pos hp (sub_pos.mpr hγ)

/-- Coordinate transpose $x \leftrightarrow y$ on `eulerState2DOfPrim` swaps $u$ and $v$. -/
theorem eulerSwapXY_eulerState2DOfPrim (γ ρ u v p : ℝ) :
    eulerSwapXY (eulerState2DOfPrim γ ρ u v p) = eulerState2DOfPrim γ ρ v u p := by
  refine eulerState2D_ext rfl rfl rfl ?_
  simp only [eulerSwapXY_energy, eulerState2DOfPrim_energy]
  ring

/-! #### Example 1: Shock-Entropy Wave Interaction (`L577–595`) and Rankine–Hugoniot Erratum 3 -/

/-- Initial condition for Example 1 (`L580`) on $[-5, 5]$ ($\Delta x \in \{1/80, 1/800\}$,
$T = 5$, $\gamma = 7 / 5$): $(\rho_L, u_L, p_L) = (1.51695, 0.523346, 1.805)$ for $x < -4.5$ and
$(\rho_R(x), u_R, p_R) = (1 + 0.1\sin(20 x), 0, 1)$ for $x \ge -4.5$. -/
def example1Init (x : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  if x < -9 / 2 then
    eulerState1DOfPrim ldcuGamma (151695 / 100000) (523346 / 1000000) (1805 / 1000)
  else
    eulerState1DOfPrim ldcuGamma (1 + (1 / 10 : ℝ) * Real.sin (20 * x)) 0 1

theorem example1Init_def (x : ℝ) :
    example1Init x =
      if x < -9 / 2 then
        eulerState1DOfPrim ldcuGamma (151695 / 100000) (523346 / 1000000) (1805 / 1000)
      else
        eulerState1DOfPrim ldcuGamma (1 + (1 / 10 : ℝ) * Real.sin (20 * x)) 0 1 := by
  unfold example1Init; rfl

theorem example1Init_left {x : ℝ} (hx : x < -9 / 2) :
    example1Init x =
      eulerState1DOfPrim ldcuGamma (151695 / 100000) (523346 / 1000000) (1805 / 1000) := by
  rw [example1Init_def, ite_eq_left hx]

theorem example1Init_right {x : ℝ} (hx : -9 / 2 ≤ x) :
    example1Init x =
      eulerState1DOfPrim ldcuGamma (1 + (1 / 10 : ℝ) * Real.sin (20 * x)) 0 1 := by
  rw [example1Init_def, ite_eq_right (not_lt.mpr hx)]

/-- Global physical admissibility of `example1Init` in `eulerAdmissibleSet 1` for all
$x \in \mathbb{R}$. -/
theorem example1Init_mem_eulerAdmissibleSet (x : ℝ) :
    example1Init x ∈ eulerAdmissibleSet 1 := by
  rw [example1Init_def]
  split_ifs
  · exact eulerState1DOfPrim_mem_eulerAdmissibleSet one_lt_ldcuGamma (by norm_num) (by norm_num)
  · have hsin : -1 ≤ Real.sin (20 * x) := Real.neg_one_le_sin (20 * x)
    exact eulerState1DOfPrim_mem_eulerAdmissibleSet one_lt_ldcuGamma (by linarith) zero_lt_one

/-- Ideal-gas Rankine–Hugoniot jump relations across a 1-D shock moving at speed `s` between
left state $(\rho_L, u_L, p_L)$ and right state $(\rho_R, u_R, p_R)$ (`L580–582`). -/
def IsRankineHugoniotShock1D (γ ρL uL pL ρR uR pR s : ℝ) : Prop :=
  ρL * (uL - s) = ρR * (uR - s) ∧
    ρL * (uL - s) ^ 2 + pL = ρR * (uR - s) ^ 2 + pR ∧
    γ / (γ - 1) * (pL / ρL) + (1 / 2 : ℝ) * (uL - s) ^ 2 =
      γ / (γ - 1) * (pR / ρR) + (1 / 2 : ℝ) * (uR - s) ^ 2

theorem isRankineHugoniotShock1D_def (γ ρL uL pL ρR uR pR s : ℝ) :
    IsRankineHugoniotShock1D γ ρL uL pL ρR uR pR s ↔
      ρL * (uL - s) = ρR * (uR - s) ∧
        ρL * (uL - s) ^ 2 + pL = ρR * (uR - s) ^ 2 + pR ∧
        γ / (γ - 1) * (pL / ρL) + (1 / 2 : ℝ) * (uL - s) ^ 2 =
          γ / (γ - 1) * (pR / ρR) + (1 / 2 : ℝ) * (uR - s) ^ 2 := by
  unfold IsRankineHugoniotShock1D; rfl

/-- **Normal-shock Rankine–Hugoniot density and pressure jump laws**: for a nontrivial shock
($p_L \ne p_R$) propagating into $(\rho_R, u_R, p_R)$ with $\gamma > 1$ and squared shock Mach
number $M_s^2 = \rho_R (s - u_R)^2 / (\gamma p_R)$, the Rankine–Hugoniot conservation laws force
$\rho_L / \rho_R = \frac{(\gamma + 1) M_s^2}{(\gamma - 1) M_s^2 + 2}$ and
$p_L / p_R = 1 + \frac{2\gamma}{\gamma + 1}(M_s^2 - 1)$. -/
theorem rankineHugoniot_jump_ratios {γ ρL uL pL ρR uR pR s Ms : ℝ}
    (hγ : 1 < γ) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) (hpR : pR ≠ 0) (hws : uR - s ≠ 0)
    (hp_ne : pL ≠ pR)
    (hMs : Ms ^ 2 = ρR * (s - uR) ^ 2 / (γ * pR))
    (hrh : IsRankineHugoniotShock1D γ ρL uL pL ρR uR pR s) :
    ρL / ρR = (γ + 1) * Ms ^ 2 / ((γ - 1) * Ms ^ 2 + 2) ∧
      pL / pR = 1 + 2 * γ / (γ + 1) * (Ms ^ 2 - 1) := by
  rcases hrh with ⟨hmass, hmom, henerg⟩
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hγp : γ + 1 ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := by linarith
  have hη : ρR / ρL = (uL - s) / (uR - s) := by
    rw [div_eq_div_iff hρL hws]
    linarith
  have hpL_sub : pL - pR = ρR * (uR - s) ^ 2 * (1 - ρR / ρL) := by
    have h1 : pL - pR = ρR * (uR - s) ^ 2 - ρL * (uL - s) ^ 2 := by linarith
    have h2 : ρL * (uL - s) ^ 2 = ρR * (uR - s) ^ 2 * (ρR / ρL) := by
      calc ρL * (uL - s) ^ 2 = (ρL * (uL - s)) * (uL - s) := by ring
        _ = (ρR * (uR - s)) * (uL - s) := by rw [hmass]
        _ = ρR * (uR - s) ^ 2 * ((uL - s) / (uR - s)) := by field_simp [hws]
        _ = ρR * (uR - s) ^ 2 * (ρR / ρL) := by rw [← hη]
    rw [h1, h2]; ring
  have hη_ne_one : ρR / ρL ≠ 1 := by
    intro h1
    rw [h1, sub_self, mul_zero] at hpL_sub
    exact hp_ne (sub_eq_zero.mp hpL_sub)
  have hkin_sub : (uL - s) ^ 2 - (uR - s) ^ 2 = (uR - s) ^ 2 * ((ρR / ρL) ^ 2 - 1) := by
    rw [hη]; field_simp [hws]
  have henerg2 : γ / (γ - 1) * (pL / ρL - pR / ρR) +
      (1 / 2 : ℝ) * ((uL - s) ^ 2 - (uR - s) ^ 2) = 0 := by linarith
  have hp_div : pL / ρL - pR / ρR =
      (pL - pR) / ρR * (ρR / ρL) + pR / ρR * (ρR / ρL - 1) := by
    field_simp [hρL, hρR]; ring
  rw [hp_div, hpL_sub, hkin_sub] at henerg2
  have hfactor : (ρR / ρL - 1) *
      ((γ + 1) * ρR * (uR - s) ^ 2 * (ρR / ρL) -
        (γ - 1) * ρR * (uR - s) ^ 2 - 2 * γ * pR) = 0 := by
    have hclear : 2 * (γ - 1) * ρR *
        (γ / (γ - 1) * (ρR * (uR - s) ^ 2 * (1 - ρR / ρL) / ρR * (ρR / ρL) +
          pR / ρR * (ρR / ρL - 1)) +
        1 / 2 * ((uR - s) ^ 2 * ((ρR / ρL) ^ 2 - 1))) = 0 := by
      rw [henerg2, mul_zero]
    have hexp : 2 * (γ - 1) * ρR *
        (γ / (γ - 1) * (ρR * (uR - s) ^ 2 * (1 - ρR / ρL) / ρR * (ρR / ρL) +
          pR / ρR * (ρR / ρL - 1)) +
        1 / 2 * ((uR - s) ^ 2 * ((ρR / ρL) ^ 2 - 1))) =
        -((ρR / ρL - 1) *
          ((γ + 1) * ρR * (uR - s) ^ 2 * (ρR / ρL) -
            (γ - 1) * ρR * (uR - s) ^ 2 - 2 * γ * pR)) := by
      field_simp [hγ1, hρR]; ring
    linarith
  have hlin : (γ + 1) * ρR * (uR - s) ^ 2 * (ρR / ρL) -
      (γ - 1) * ρR * (uR - s) ^ 2 - 2 * γ * pR = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hη_ne_one)
  have hws2 : ρR * (uR - s) ^ 2 = γ * pR * Ms ^ 2 := by
    rw [hMs, show (s - uR) ^ 2 = (uR - s) ^ 2 by ring]
    field_simp [hγ0, hpR]
  have hlin_Ms : ((γ + 1) * Ms ^ 2) * (ρR / ρL) - ((γ - 1) * Ms ^ 2 + 2) = 0 := by
    have h0 : γ * pR * (((γ + 1) * Ms ^ 2) * (ρR / ρL) - ((γ - 1) * Ms ^ 2 + 2)) =
        (γ + 1) * ρR * (uR - s) ^ 2 * (ρR / ρL) -
          (γ - 1) * ρR * (uR - s) ^ 2 - 2 * γ * pR := by
      calc γ * pR * (((γ + 1) * Ms ^ 2) * (ρR / ρL) - ((γ - 1) * Ms ^ 2 + 2))
          = (γ + 1) * (γ * pR * Ms ^ 2) * (ρR / ρL) -
              (γ - 1) * (γ * pR * Ms ^ 2) - 2 * γ * pR := by ring
        _ = (γ + 1) * (ρR * (uR - s) ^ 2) * (ρR / ρL) -
              (γ - 1) * (ρR * (uR - s) ^ 2) - 2 * γ * pR := by rw [← hws2]
        _ = (γ + 1) * ρR * (uR - s) ^ 2 * (ρR / ρL) -
              (γ - 1) * ρR * (uR - s) ^ 2 - 2 * γ * pR := by ring
    rw [hlin] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hγ0 hpR)
  have hMs_ne0 : Ms ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hws2
    have hcontra : ρR * (uR - s) ^ 2 ≠ 0 := mul_ne_zero hρR (pow_ne_zero 2 hws)
    exact hcontra (by linarith)
  have hden1 : (γ + 1) * Ms ^ 2 ≠ 0 := mul_ne_zero hγp hMs_ne0
  have hden2 : (γ - 1) * Ms ^ 2 + 2 ≠ 0 := by
    have hγ_pos : 0 < γ - 1 := sub_pos.mpr hγ
    have hsq : 0 ≤ Ms ^ 2 := sq_nonneg Ms
    linarith [mul_nonneg hγ_pos.le hsq]
  have hη_eq : ρR / ρL = ((γ - 1) * Ms ^ 2 + 2) / ((γ + 1) * Ms ^ 2) := by
    rw [eq_div_iff hden1]
    linarith
  have hρ_ratio : ρL / ρR = (γ + 1) * Ms ^ 2 / ((γ - 1) * Ms ^ 2 + 2) := by
    rw [← inv_div, hη_eq, inv_div]
  refine ⟨hρ_ratio, ?_⟩
  have hp_ratio : pL / pR = 1 + γ * Ms ^ 2 * (1 - ρR / ρL) := by
    calc pL / pR = 1 + (pL - pR) / pR := by field_simp [hpR]; ring
      _ = 1 + (ρR * (uR - s) ^ 2 * (1 - ρR / ρL)) / pR := by rw [hpL_sub]
      _ = 1 + (γ * pR * Ms ^ 2 * (1 - ρR / ρL)) / pR := by rw [hws2]
      _ = 1 + γ * Ms ^ 2 * (1 - ρR / ρL) := by field_simp [hpR]
  rw [hp_ratio, hη_eq]
  set z := Ms ^ 2
  have hz : z ≠ 0 := hMs_ne0
  field_simp [hγp, hz]
  ring

/-- Non-vacuity witness for `IsRankineHugoniotShock1D`: the exact Mach $M_s = 1.3$ right-moving
air shock ($\gamma = 7 / 5$, $c_R = \sqrt{7 / 5}$, $s = \frac{13}{10} c_R$) into
$(\rho_R, u_R, p_R) = (1, 0, 1)$ with $(\rho_L, u_L, p_L) = (338 / 223, \frac{23}{52} c_R, 1.805)$
satisfies all three Rankine–Hugoniot jump relations identically. -/
theorem rankineHugoniot_mach13_air_witness :
    let cR := Real.sqrt (7 / 5)
    IsRankineHugoniotShock1D ldcuGamma (338 / 223) ((23 / 52) * cR) (1805 / 1000)
      1 0 1 ((13 / 10) * cR) := by
  dsimp only
  have hc2 : Real.sqrt (7 / 5) ^ 2 = 7 / 5 := Real.sq_sqrt (by norm_num)
  rw [isRankineHugoniotShock1D_def, ldcuGamma_def]
  refine ⟨by ring, ?_, ?_⟩
  · ring_nf; rw [hc2]; norm_num
  · ring_nf; rw [hc2]; norm_num

/-- **Source Erratum 3 (`\S 3`, Example 1, `L580–582`)**:
For a right-propagating ideal-gas shock into $(\rho_R, u_R, p_R) = (1, 0, 1)$ at $\gamma = 7 / 5$
(`ldcuGamma`):
1. The Example 1 post-shock pressure $p_L = 1.805 = 1805 / 1000$ forces $M_s^2 = 169 / 100$ and
   $M_s = 1.3 = 13 / 10$ (refuting the printed Mach number $M_s = 1.1 = 11 / 10$).
2. Conversely, $M_s = 1.1 = 11 / 10$ produces post-shock pressure $p_L = 249 / 200 = 1.245 \ne
   1.805$.
3. At $p_L = 1.805$ ($M_s = 1.3$), the exact Rankine–Hugoniot post-shock density is
   $\rho_L = 338 / 223 \ne 1.51695$, so the printed left state $(1.51695, 0.523346, 1.805)$ also
   violates the exact Rankine–Hugoniot jump relations. -/
theorem erratum3_shock_entropy_mach_witness :
    (∀ {ρL uL s Ms : ℝ}, 0 < Ms → ρL ≠ 0 → 0 - s ≠ 0 →
      Ms ^ 2 = 1 * (s - 0) ^ 2 / (ldcuGamma * 1) →
      IsRankineHugoniotShock1D ldcuGamma ρL uL (1805 / 1000) 1 0 1 s →
      Ms ^ 2 = 169 / 100 ∧ Ms = 13 / 10 ∧ Ms ≠ 11 / 10 ∧
        ρL = 338 / 223 ∧ ρL ≠ 151695 / 100000) ∧
    (∀ {ρL uL pL s : ℝ}, ρL ≠ 0 → 0 - s ≠ 0 →
      (11 / 10 : ℝ) ^ 2 = 1 * (s - 0) ^ 2 / (ldcuGamma * 1) →
      pL ≠ 1 →
      IsRankineHugoniotShock1D ldcuGamma ρL uL pL 1 0 1 s →
      pL = 249 / 200 ∧ pL ≠ 1805 / 1000) ∧
    (∀ s : ℝ, ¬ IsRankineHugoniotShock1D ldcuGamma
      (151695 / 100000) (523346 / 1000000) (1805 / 1000) 1 0 1 s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρL uL s Ms hMs_pos hρL hws hMs hrh
    have ⟨hρ, hp⟩ := rankineHugoniot_jump_ratios one_lt_ldcuGamma hρL one_ne_zero one_ne_zero hws
      (by norm_num) hMs hrh
    rw [ldcuGamma_def] at hρ hp
    have hMs2 : Ms ^ 2 = 169 / 100 := by linarith
    have hMs_eq : Ms = 13 / 10 := by
      have hsq : (Ms - 13 / 10) * (Ms + 13 / 10) = 0 := by linarith
      rcases mul_eq_zero.mp hsq with h1 | h2
      · linarith
      · linarith
    rw [hMs2] at hρ
    have hρ_eq : ρL = 338 / 223 := by linarith
    exact ⟨hMs2, hMs_eq, by linarith, hρ_eq, by linarith⟩
  · intro ρL uL pL s hρL hws hMs hp_ne hrh
    have ⟨_, hp⟩ := rankineHugoniot_jump_ratios one_lt_ldcuGamma hρL one_ne_zero one_ne_zero hws
      hp_ne hMs hrh
    rw [ldcuGamma_def] at hp
    have hp_eq : pL = 249 / 200 := by linarith
    exact ⟨hp_eq, by linarith⟩
  · intro s hrh
    have hws : (0 : ℝ) - s ≠ 0 := by
      intro h0
      have hmass := hrh.1
      rw [h0, mul_zero] at hmass
      have hs0 : s = 0 := by linarith
      rw [hs0, sub_zero] at hmass
      norm_num at hmass
    have hMs_nonneg : 0 ≤ 1 * (s - 0) ^ 2 / (ldcuGamma * 1) := by
      rw [ldcuGamma_def]; positivity
    let Ms := Real.sqrt (1 * (s - 0) ^ 2 / (ldcuGamma * 1))
    have hMs : Ms ^ 2 = 1 * (s - 0) ^ 2 / (ldcuGamma * 1) := Real.sq_sqrt hMs_nonneg
    have ⟨hρ, _⟩ := rankineHugoniot_jump_ratios one_lt_ldcuGamma (by norm_num) one_ne_zero
      one_ne_zero hws (by norm_num) hMs hrh
    have ⟨_, hp⟩ := rankineHugoniot_jump_ratios one_lt_ldcuGamma (by norm_num) one_ne_zero
      one_ne_zero hws (by norm_num) hMs hrh
    rw [ldcuGamma_def] at hρ hp
    have hMs2 : Ms ^ 2 = 169 / 100 := by linarith
    rw [hMs2] at hρ
    linarith

/-! #### Example 2: Stationary Contact, Traveling Shock, and Rarefaction (`L597–612`) -/

/-- Initial condition for Example 2 (`L600`) on $[0, 1]$ ($\Delta x \in \{1/200, 1/8000\}$,
$T = 0.012$, $\gamma = 7 / 5$): $(\rho, u, p) = (1, -19.59745, 1000)$ for $x < 0.8$ and
$(\rho, u, p) = (1, -19.59745, 0.01)$ otherwise. -/
def example2Init (x : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  if x < 4 / 5 then
    eulerState1DOfPrim ldcuGamma 1 (-1959745 / 100000) 1000
  else
    eulerState1DOfPrim ldcuGamma 1 (-1959745 / 100000) (1 / 100)

theorem example2Init_def (x : ℝ) :
    example2Init x =
      if x < 4 / 5 then
        eulerState1DOfPrim ldcuGamma 1 (-1959745 / 100000) 1000
      else
        eulerState1DOfPrim ldcuGamma 1 (-1959745 / 100000) (1 / 100) := by
  unfold example2Init; rfl

theorem example2Init_left {x : ℝ} (hx : x < 4 / 5) :
    example2Init x = eulerState1DOfPrim ldcuGamma 1 (-1959745 / 100000) 1000 := by
  rw [example2Init_def, ite_eq_left hx]

theorem example2Init_right {x : ℝ} (hx : 4 / 5 ≤ x) :
    example2Init x = eulerState1DOfPrim ldcuGamma 1 (-1959745 / 100000) (1 / 100) := by
  rw [example2Init_def, ite_eq_right (not_lt.mpr hx)]

/-- Global physical admissibility of `example2Init` in `eulerAdmissibleSet 1` for all
$x \in \mathbb{R}$. -/
theorem example2Init_mem_eulerAdmissibleSet (x : ℝ) :
    example2Init x ∈ eulerAdmissibleSet 1 := by
  rw [example2Init_def]
  split_ifs
  · exact eulerState1DOfPrim_mem_eulerAdmissibleSet one_lt_ldcuGamma zero_lt_one (by norm_num)
  · exact eulerState1DOfPrim_mem_eulerAdmissibleSet one_lt_ldcuGamma zero_lt_one (by norm_num)

/-- Uniform unit density $\rho(x, 0) = 1$ across `example2Init`. -/
@[simp, grind =]
theorem example2Init_fst (x : ℝ) : (example2Init x).1 = 1 := by
  rw [example2Init_def]; split_ifs <;> rfl

/-- Uniform initial velocity $u(x, 0) = -19.59745$ across `example2Init`. -/
theorem example2Init_velocity_eq (x : ℝ) :
    (example2Init x).2.1 0 / (example2Init x).1 = -1959745 / 100000 := by
  rw [example2Init_def]
  split_ifs <;> simp

/-! #### Example 3: 2-D Riemann Problem Configuration 3 (`L614–632`) -/

/-- Initial condition for Example 3 (`L617–622`, Configuration 3 of 2-D Riemann problems) on
$[0, 1.2]^2$ ($\Delta x = \Delta y = 0.001$, $T = 1$, $\gamma = 7 / 5$). -/
def example3Init (x y : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if 1 < x then
    if 1 < y then
      eulerState2DOfPrim ldcuGamma (15 / 10) 0 0 (15 / 10)
    else
      eulerState2DOfPrim ldcuGamma (5323 / 10000) 0 (1206 / 1000) (3 / 10)
  else
    if 1 < y then
      eulerState2DOfPrim ldcuGamma (5323 / 10000) (1206 / 1000) 0 (3 / 10)
    else
      eulerState2DOfPrim ldcuGamma (138 / 1000) (1206 / 1000) (1206 / 1000) (29 / 1000)

theorem example3Init_def (x y : ℝ) :
    example3Init x y =
      if 1 < x then
        if 1 < y then
          eulerState2DOfPrim ldcuGamma (15 / 10) 0 0 (15 / 10)
        else
          eulerState2DOfPrim ldcuGamma (5323 / 10000) 0 (1206 / 1000) (3 / 10)
      else
        if 1 < y then
          eulerState2DOfPrim ldcuGamma (5323 / 10000) (1206 / 1000) 0 (3 / 10)
        else
          eulerState2DOfPrim ldcuGamma (138 / 1000) (1206 / 1000) (1206 / 1000) (29 / 1000) := by
  unfold example3Init; rfl

theorem example3Init_ne {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    example3Init x y = eulerState2DOfPrim ldcuGamma (15 / 10) 0 0 (15 / 10) := by
  rw [example3Init_def, ite_eq_left hx, ite_eq_left hy]

theorem example3Init_nw {x y : ℝ} (hx : x < 1) (hy : 1 < y) :
    example3Init x y = eulerState2DOfPrim ldcuGamma (5323 / 10000) (1206 / 1000) 0 (3 / 10) := by
  rw [example3Init_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_left hy]

theorem example3Init_sw {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    example3Init x y =
      eulerState2DOfPrim ldcuGamma (138 / 1000) (1206 / 1000) (1206 / 1000) (29 / 1000) := by
  rw [example3Init_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_right (not_lt.mpr hy.le)]

theorem example3Init_se {x y : ℝ} (hx : 1 < x) (hy : y < 1) :
    example3Init x y = eulerState2DOfPrim ldcuGamma (5323 / 10000) 0 (1206 / 1000) (3 / 10) := by
  rw [example3Init_def, ite_eq_left hx, ite_eq_right (not_lt.mpr hy.le)]

/-- Quadrant and global physical admissibility of `example3Init` in `eulerAdmissibleSet 2`. -/
theorem example3Init_mem_eulerAdmissibleSet (x y : ℝ) :
    example3Init x y ∈ eulerAdmissibleSet 2 := by
  rw [example3Init_def]
  split_ifs <;>
    exact eulerState2DOfPrim_mem_eulerAdmissibleSet one_lt_ldcuGamma (by norm_num) (by norm_num)

/-- Diagonal transpose symmetry `eulerSwapXY (example3Init y x) = example3Init x y` of Example 3. -/
theorem eulerSwapXY_example3Init_swap (x y : ℝ) :
    eulerSwapXY (example3Init y x) = example3Init x y := by
  rw [example3Init_def, example3Init_def]
  split_ifs <;> simp [eulerSwapXY_eulerState2DOfPrim]

/-! #### Example 4: 2-D Explosion Problem (`L634–652`) -/

/-- Initial condition for Example 4 (`L637–640`, 2-D explosion problem) on $[0, 1.5]^2$
($\Delta x = \Delta y = 3 / 800$, $T = 3.2$, $\gamma = 7 / 5$):
$(\rho, u, v, p) = (1, 0, 0, 1)$ for $x^2 + y^2 < 0.16$ and $(0.125, 0, 0, 0.1)$ otherwise. -/
def example4Init (x y : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if x ^ 2 + y ^ 2 < 4 / 25 then
    eulerState2DOfPrim ldcuGamma 1 0 0 1
  else
    eulerState2DOfPrim ldcuGamma (1 / 8) 0 0 (1 / 10)

theorem example4Init_def (x y : ℝ) :
    example4Init x y =
      if x ^ 2 + y ^ 2 < 4 / 25 then
        eulerState2DOfPrim ldcuGamma 1 0 0 1
      else
        eulerState2DOfPrim ldcuGamma (1 / 8) 0 0 (1 / 10) := by
  unfold example4Init; rfl

theorem example4Init_inner {x y : ℝ} (h : x ^ 2 + y ^ 2 < 4 / 25) :
    example4Init x y = eulerState2DOfPrim ldcuGamma 1 0 0 1 := by
  rw [example4Init_def, ite_eq_left h]

theorem example4Init_outer {x y : ℝ} (h : 4 / 25 ≤ x ^ 2 + y ^ 2) :
    example4Init x y = eulerState2DOfPrim ldcuGamma (1 / 8) 0 0 (1 / 10) := by
  rw [example4Init_def, ite_eq_right (not_lt.mpr h)]

/-- Global physical admissibility of `example4Init` in `eulerAdmissibleSet 2` for all
$(x, y) \in \mathbb{R}^2$. -/
theorem example4Init_mem_eulerAdmissibleSet (x y : ℝ) :
    example4Init x y ∈ eulerAdmissibleSet 2 := by
  rw [example4Init_def]
  split_ifs <;>
    exact eulerState2DOfPrim_mem_eulerAdmissibleSet one_lt_ldcuGamma (by norm_num) (by norm_num)

/-- Diagonal transpose symmetry `eulerSwapXY (example4Init y x) = example4Init x y` of Example 4. -/
theorem eulerSwapXY_example4Init_swap (x y : ℝ) :
    eulerSwapXY (example4Init y x) = example4Init x y := by
  have hcomm : y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := add_comm _ _
  rw [example4Init_def, example4Init_def, hcomm]
  split_ifs <;> simp [eulerSwapXY_eulerState2DOfPrim]

/-! #### Example 5: 2-D Implosion Problem (`L654–671`) -/

/-- Initial condition for Example 5 (`L657–660`, 2-D implosion problem) on $[0, 0.3]^2$
($\Delta x = \Delta y = 1 / 2000$, $T = 2.5$, $\gamma = 7 / 5$):
$(\rho, u, v, p) = (0.125, 0, 0, 0.14)$ for $|x| + |y| < 0.15$ and $(1, 0, 0, 1)$ otherwise. -/
def example5Init (x y : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if |x| + |y| < 3 / 20 then
    eulerState2DOfPrim ldcuGamma (1 / 8) 0 0 (7 / 50)
  else
    eulerState2DOfPrim ldcuGamma 1 0 0 1

theorem example5Init_def (x y : ℝ) :
    example5Init x y =
      if |x| + |y| < 3 / 20 then
        eulerState2DOfPrim ldcuGamma (1 / 8) 0 0 (7 / 50)
      else
        eulerState2DOfPrim ldcuGamma 1 0 0 1 := by
  unfold example5Init; rfl

theorem example5Init_inner {x y : ℝ} (h : |x| + |y| < 3 / 20) :
    example5Init x y = eulerState2DOfPrim ldcuGamma (1 / 8) 0 0 (7 / 50) := by
  rw [example5Init_def, ite_eq_left h]

theorem example5Init_outer {x y : ℝ} (h : 3 / 20 ≤ |x| + |y|) :
    example5Init x y = eulerState2DOfPrim ldcuGamma 1 0 0 1 := by
  rw [example5Init_def, ite_eq_right (not_lt.mpr h)]

/-- Global physical admissibility of `example5Init` in `eulerAdmissibleSet 2` for all
$(x, y) \in \mathbb{R}^2$. -/
theorem example5Init_mem_eulerAdmissibleSet (x y : ℝ) :
    example5Init x y ∈ eulerAdmissibleSet 2 := by
  rw [example5Init_def]
  split_ifs <;>
    exact eulerState2DOfPrim_mem_eulerAdmissibleSet one_lt_ldcuGamma (by norm_num) (by norm_num)

/-- Diagonal transpose symmetry `eulerSwapXY (example5Init y x) = example5Init x y` of Example 5. -/
theorem eulerSwapXY_example5Init_swap (x y : ℝ) :
    eulerSwapXY (example5Init y x) = example5Init x y := by
  have hcomm : |y| + |x| = |x| + |y| := add_comm _ _
  rw [example5Init_def, example5Init_def, hcomm]
  split_ifs <;> simp [eulerSwapXY_eulerState2DOfPrim]

end BenchmarkExamples

end Papers.arxiv_2405_07620
