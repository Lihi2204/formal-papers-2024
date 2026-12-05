module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Brodskyi, Vitaliy Gyrya, Anatoly
   Zlotnik, "Simulation of Gas Mixture Dynamics in a Pipeline Network using Explicit
   Staggered-Grid Discretization", arXiv:2404.04451 (v1), https://arxiv.org/abs/2404.04451v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2404_04451.EquationOfState
public import Papers.arxiv_2404_04451.StaggeredPipe
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Pipe Benchmark IBVP and Analytical Steady-State Verification

This module formalizes the single-pipe initial-boundary value problem (IBVP) benchmark of
Section 5.1 under standard Lean axioms, establishing parameter positivity and multi-scale
wave-speed separation, analytical properties of the periodic and piecewise-linear boundary profiles,
uniform radicand positivity and exact classical steady-state PDE satisfaction, nonzero diffusive
curvature explaining small-diffusion perturbations, and exact 200-cell / 40,000-step staggered-grid
discretization invariants.

## Main declarations

* `Papers.arxiv_2404_04451.singlePipeLambda`,
  `Papers.arxiv_2404_04451.singlePipeWaveSpeedH2`,
  `Papers.arxiv_2404_04451.singlePipeWaveSpeedNG`,
  `Papers.arxiv_2404_04451.singlePipeRT_H2`,
  `Papers.arxiv_2404_04451.singlePipeRT_NG`,
  `Papers.arxiv_2404_04451.singlePipeDiameter`,
  `Papers.arxiv_2404_04451.singlePipeLength`,
  `Papers.arxiv_2404_04451.singlePipeHorizon`,
  `Papers.arxiv_2404_04451.singlePipeFlux0`,
  `Papers.arxiv_2404_04451.singlePipeRho0`,
  `Papers.arxiv_2404_04451.singlePipeSpaceCells`,
  `Papers.arxiv_2404_04451.singlePipeTimeSteps`,
  `Papers.arxiv_2404_04451.singlePipeDx`,
  `Papers.arxiv_2404_04451.singlePipeDt`: physical pipe, gas, horizon, and discretization grid
  constants, wave-speed ordering (`singlePipeWaveSpeed_ratio_gt`), and step evaluations
  (`Δx = 500`, `Δt = 1.08`).
* `Papers.arxiv_2404_04451.singlePipeInletDensity`,
  `Papers.arxiv_2404_04451.singlePipeOutletFlux`,
  `Papers.arxiv_2404_04451.singlePipeBlendRamp`,
  `Papers.arxiv_2404_04451.singlePipeInletD1`,
  `Papers.arxiv_2404_04451.singlePipeInletD2`: time-varying sinusoidal inlet density and
  outlet flux, continuous piecewise-linear hydrogen injection ramp, inlet partial densities,
  periodicity, monotonicity, continuity, and tight physical bounds.
* `Papers.arxiv_2404_04451.steadyPipeRadicand`,
  `Papers.arxiv_2404_04451.singlePipeInitRadicand`,
  `Papers.arxiv_2404_04451.singlePipeInitD1`,
  `Papers.arxiv_2404_04451.singlePipeInitD2`,
  `Papers.arxiv_2404_04451.singlePipeInitFlux`,
  `Papers.arxiv_2404_04451.singlePipeSteadyDensity`,
  `Papers.arxiv_2404_04451.singlePipeSteadyFlux`,
  `Papers.arxiv_2404_04451.singlePipeSteadyPressure`: steady-state natural-gas profile, uniform
  radicand lower bound (`783 < singlePipeInitRadicand x`), strict spatial decrease, first and
  nonzero second derivatives, and exact satisfaction of `SatisfiesMixtureFluxPDE` and
  `SatisfiesNonIdealPipePDE` across `[0, L]`.
* `Papers.arxiv_2404_04451.singlePipeDiscreteInitDensity`,
  `Papers.arxiv_2404_04451.singlePipeDiscreteInitDensity_cfl_lt`,
  `Papers.arxiv_2404_04451.singlePipeDiscrete_upwind_nonneg`,
  `Papers.arxiv_2404_04451.singlePipeDiscrete_sum_stepCellDensity_telescoping`,
  `Papers.arxiv_2404_04451.singlePipeDiscrete_interiorFlux_steady`: 200-cell / 40,000-step
  staggered-grid instantiation verifying the outgoing CFL bound, upwind nonnegativity preservation,
  pipe-wide telescoping mass conservation, and exact steady-state momentum preservation by
  `stepInteriorFluxNonIdeal` across all 199 interior cell interfaces.

## Source correspondence

* `\label{sec:onepipe_example}` (Section 5.1, Single Pipe Simulations, lines 607–696 of
  `main.tex`, `arXiv:2404.04451v1`):
  - Physical and discretization parameters: `singlePipeLambda`, `singlePipeWaveSpeedH2`,
    `singlePipeWaveSpeedNG`, `singlePipeRT_H2`, `singlePipeRT_NG`, `singlePipeDiameter`,
    `singlePipeLength`, `singlePipeHorizon`, `singlePipeFlux0`, `singlePipeRho0`,
    `singlePipeSpaceCells`, `singlePipeTimeSteps`, `singlePipeDx`, `singlePipeDt`.
  - Inlet/outlet profiles and hydrogen blending ramp: `singlePipeInletDensity`,
    `singlePipeOutletFlux`, `singlePipeBlendRamp`, `singlePipeInletD1`, `singlePipeInletD2`.
  - Steady-state initial conditions and continuous PDE dynamics: `steadyPipeRadicand`,
    `singlePipeInitRadicand`, `singlePipeInitD1`, `singlePipeInitD2`, `singlePipeInitFlux`,
    `singlePipeSteadyDensity`, `singlePipeSteadyFlux`, `singlePipeSteadyPressure`,
    `singlePipeInit_satisfiesMixtureFluxPDE`, `singlePipeInit_satisfiesNonIdealPipePDE`,
    `deriv_deriv_singlePipeInitD2_ne_zero`.
  - Staggered-grid discretization instantiation on 200 spatial cells and 40,000 time steps:
    `singlePipeDiscreteInitDensity`, `singlePipeDiscreteInitDensity_cfl_lt`,
    `singlePipeDiscrete_upwind_nonneg`, `singlePipeDiscrete_sum_stepCellDensity_telescoping`,
    `singlePipeDiscrete_interiorFlux_steady`.

## Formalization Notes

* **Section 5.1 (`\label{sec:onepipe_example}`, boundary condition display on line 645 of
  `arXiv:2404.04451v1`)**: Throughout Section 5.1 (lines 613, 620, 626, 635, and the hydrogen
  blending simulation caption on line 664), index `1` denotes hydrogen (`a_1 = 1320`, `d_1(0, x) =
  0`) and index `2` denotes natural gas (`a_2 = 377.9683`, steady `d_2(0, x) > 0` with `d_2(0, 0) =
  s(0)`), while `c(t) ∈ [0, 0.1]` with `c(0) = 0` is the mass fraction of the injected hydrogen.
  The printed inlet display on line 645 writes `d_1(t, 0) = s(t) * (1 - c(t))` and `d_2(t, 0) =
  s(t) * c(t)`, which swaps the two species indices relative to the initial condition at `t = 0,
  x = 0` (`singlePipeInletD1_ne_initD1_zero`, `singlePipeInletD2_ne_initD2_zero`) and gives 90%
  `d_1` and 10% `d_2` for `t ≥ T / 4`. Reversing the two right-hand sides to `(s(t) * c(t), s(t) *
  (1 - c(t)))` restores exact `t = 0` initial-boundary compatibility
  (`singlePipeCompatibleInlet_at_zero`) and matches up to 10% added hydrogen.
-/

public section

namespace Papers.arxiv_2404_04451

open scoped Topology

/-! ### 1. Physical and Discretization Parameters of the Single-Pipe IBVP -/

section SinglePipeParameters

/-- Darcy-Weisbach friction factor `λ = 0.011` of the single-pipe benchmark. -/
noncomputable def singlePipeLambda : ℝ := 0.011

lemma singlePipeLambda_def : singlePipeLambda = 0.011 := by rfl

@[simp]
lemma singlePipeLambda_pos : 0 < singlePipeLambda := by
  rw [singlePipeLambda_def]; norm_num

@[simp]
lemma singlePipeLambda_ne_zero : singlePipeLambda ≠ 0 := singlePipeLambda_pos.ne'

/-- Isothermal wave speed `a₁ = 1320` (m/s) of hydrogen in the single-pipe benchmark. -/
noncomputable def singlePipeWaveSpeedH2 : ℝ := 1320

lemma singlePipeWaveSpeedH2_def : singlePipeWaveSpeedH2 = 1320 := by rfl

@[simp]
lemma singlePipeWaveSpeedH2_pos : 0 < singlePipeWaveSpeedH2 := by
  rw [singlePipeWaveSpeedH2_def]; norm_num

@[simp]
lemma singlePipeWaveSpeedH2_ne_zero : singlePipeWaveSpeedH2 ≠ 0 := singlePipeWaveSpeedH2_pos.ne'

/-- Isothermal wave speed `a₂ = 377.9683` (m/s) of natural gas in the single-pipe benchmark. -/
noncomputable def singlePipeWaveSpeedNG : ℝ := 377.9683

lemma singlePipeWaveSpeedNG_def : singlePipeWaveSpeedNG = 377.9683 := by rfl

@[simp]
lemma singlePipeWaveSpeedNG_pos : 0 < singlePipeWaveSpeedNG := by
  rw [singlePipeWaveSpeedNG_def]; norm_num

@[simp]
lemma singlePipeWaveSpeedNG_ne_zero : singlePipeWaveSpeedNG ≠ 0 := singlePipeWaveSpeedNG_pos.ne'

/-- Squared isothermal wave speed `R₁ T = a₁²` of hydrogen. -/
noncomputable def singlePipeRT_H2 : ℝ := singlePipeWaveSpeedH2 ^ 2

lemma singlePipeRT_H2_def : singlePipeRT_H2 = singlePipeWaveSpeedH2 ^ 2 := by rfl

@[simp]
lemma singlePipeRT_H2_pos : 0 < singlePipeRT_H2 := by
  rw [singlePipeRT_H2_def]; exact sq_pos_of_pos singlePipeWaveSpeedH2_pos

@[simp]
lemma singlePipeRT_H2_ne_zero : singlePipeRT_H2 ≠ 0 := singlePipeRT_H2_pos.ne'

/-- Squared isothermal wave speed `R₂ T = a₂²` of natural gas. -/
noncomputable def singlePipeRT_NG : ℝ := singlePipeWaveSpeedNG ^ 2

lemma singlePipeRT_NG_def : singlePipeRT_NG = singlePipeWaveSpeedNG ^ 2 := by rfl

@[simp]
lemma singlePipeRT_NG_pos : 0 < singlePipeRT_NG := by
  rw [singlePipeRT_NG_def]; exact sq_pos_of_pos singlePipeWaveSpeedNG_pos

@[simp]
lemma singlePipeRT_NG_ne_zero : singlePipeRT_NG ≠ 0 := singlePipeRT_NG_pos.ne'

/-- `homogeneousWaveSpeed` recovers `singlePipeWaveSpeedH2` from `singlePipeRT_H2`. -/
lemma homogeneousWaveSpeed_singlePipeRT_H2 :
    homogeneousWaveSpeed 1 singlePipeRT_H2 1 = singlePipeWaveSpeedH2 := by
  rw [homogeneousWaveSpeed_def, singlePipeRT_H2_def, one_mul, mul_one]
  exact Real.sqrt_sq singlePipeWaveSpeedH2_pos.le

/-- `homogeneousWaveSpeed` recovers `singlePipeWaveSpeedNG` from `singlePipeRT_NG`. -/
lemma homogeneousWaveSpeed_singlePipeRT_NG :
    homogeneousWaveSpeed 1 singlePipeRT_NG 1 = singlePipeWaveSpeedNG := by
  rw [homogeneousWaveSpeed_def, singlePipeRT_NG_def, one_mul, mul_one]
  exact Real.sqrt_sq singlePipeWaveSpeedNG_pos.le

/-- Strict wave-speed ordering `a₂ < a₁` between natural gas and hydrogen. -/
theorem singlePipeWaveSpeed_lt : singlePipeWaveSpeedNG < singlePipeWaveSpeedH2 := by
  rw [singlePipeWaveSpeedNG_def, singlePipeWaveSpeedH2_def]; norm_num

/-- Multi-scale wave-speed stiffness: the hydrogen wave speed exceeds `3.49` times the natural-gas
wave speed. -/
theorem singlePipeWaveSpeed_ratio_gt :
    3.49 * singlePipeWaveSpeedNG < singlePipeWaveSpeedH2 := by
  rw [singlePipeWaveSpeedNG_def, singlePipeWaveSpeedH2_def]; norm_num

/-- Squared wave-speed ordering `R₂ T < R₁ T`. -/
theorem singlePipeRT_lt : singlePipeRT_NG < singlePipeRT_H2 := by
  rw [singlePipeRT_NG_def, singlePipeRT_H2_def]
  exact sq_lt_sq' (by linarith [singlePipeWaveSpeedNG_pos, singlePipeWaveSpeedH2_pos])
    singlePipeWaveSpeed_lt

/-- Internal pipe diameter `D = 0.5` (m). -/
noncomputable def singlePipeDiameter : ℝ := 0.5

lemma singlePipeDiameter_def : singlePipeDiameter = 0.5 := by rfl

@[simp]
lemma singlePipeDiameter_pos : 0 < singlePipeDiameter := by
  rw [singlePipeDiameter_def]; norm_num

@[simp]
lemma singlePipeDiameter_ne_zero : singlePipeDiameter ≠ 0 := singlePipeDiameter_pos.ne'

/-- Pipe length `L = 100 × 10³` (m). -/
noncomputable def singlePipeLength : ℝ := 100 * 10 ^ 3

lemma singlePipeLength_def : singlePipeLength = 100 * 10 ^ 3 := by rfl

lemma singlePipeLength_eq : singlePipeLength = 100000 := by
  rw [singlePipeLength_def]; norm_num

@[simp]
lemma singlePipeLength_pos : 0 < singlePipeLength := by
  rw [singlePipeLength_eq]; norm_num

@[simp]
lemma singlePipeLength_ne_zero : singlePipeLength ≠ 0 := singlePipeLength_pos.ne'

/-- Simulation time horizon `T = 3600 × 12` (s, i.e., 12 hours). -/
noncomputable def singlePipeHorizon : ℝ := 3600 * 12

lemma singlePipeHorizon_def : singlePipeHorizon = 3600 * 12 := by rfl

lemma singlePipeHorizon_eq : singlePipeHorizon = 43200 := by
  rw [singlePipeHorizon_def]; norm_num

@[simp]
lemma singlePipeHorizon_pos : 0 < singlePipeHorizon := by
  rw [singlePipeHorizon_eq]; norm_num

@[simp]
lemma singlePipeHorizon_ne_zero : singlePipeHorizon ≠ 0 := singlePipeHorizon_pos.ne'

/-- Baseline steady-state mass flux `φ₀ = 289` (kg/(m²·s)). -/
noncomputable def singlePipeFlux0 : ℝ := 289

lemma singlePipeFlux0_def : singlePipeFlux0 = 289 := by rfl

@[simp]
lemma singlePipeFlux0_pos : 0 < singlePipeFlux0 := by
  rw [singlePipeFlux0_def]; norm_num

@[simp]
lemma singlePipeFlux0_ne_zero : singlePipeFlux0 ≠ 0 := singlePipeFlux0_pos.ne'

@[simp]
lemma singlePipeFlux0_abs : |singlePipeFlux0| = singlePipeFlux0 := abs_of_pos singlePipeFlux0_pos

/-- Baseline inlet density `ρ₀ = 45.4990786148` (kg/m³). -/
noncomputable def singlePipeRho0 : ℝ := 45.4990786148

lemma singlePipeRho0_def : singlePipeRho0 = 45.4990786148 := by rfl

@[simp]
lemma singlePipeRho0_pos : 0 < singlePipeRho0 := by
  rw [singlePipeRho0_def]; norm_num

@[simp]
lemma singlePipeRho0_ne_zero : singlePipeRho0 ≠ 0 := singlePipeRho0_pos.ne'

/-- Number of spatial discretization cells `N = 200` on the single pipe. -/
abbrev singlePipeSpaceCells : ℕ := 200

lemma singlePipeSpaceCells_def : singlePipeSpaceCells = 200 := by rfl

/-- Positivity of the number of spatial discretization cells `N = 200`. -/
lemma singlePipeSpaceCells_pos : 0 < singlePipeSpaceCells := by
  rw [singlePipeSpaceCells_def]; norm_num

/-- Nonvanishing of the number of spatial discretization cells `N = 200`. -/
lemma singlePipeSpaceCells_ne_zero : singlePipeSpaceCells ≠ 0 := singlePipeSpaceCells_pos.ne'

/-- Number of temporal discretization steps `M = 40000` over the 12-hour horizon. -/
def singlePipeTimeSteps : ℕ := 40000

lemma singlePipeTimeSteps_def : singlePipeTimeSteps = 40000 := by rfl

@[simp]
lemma singlePipeTimeSteps_pos : 0 < singlePipeTimeSteps := by
  rw [singlePipeTimeSteps_def]; norm_num

@[simp]
lemma singlePipeTimeSteps_ne_zero : singlePipeTimeSteps ≠ 0 := singlePipeTimeSteps_pos.ne'

/-- Spatial mesh size `Δx = L / N` of the single-pipe discretization. -/
noncomputable def singlePipeDx : ℝ := pipeStepSize singlePipeLength singlePipeSpaceCells

lemma singlePipeDx_def :
    singlePipeDx = pipeStepSize singlePipeLength singlePipeSpaceCells := by rfl

/-- Exact spatial step evaluation `Δx = 500` (m). -/
theorem singlePipeDx_eq : singlePipeDx = 500 := by
  rw [singlePipeDx_def, pipeStepSize_def, singlePipeLength_eq, singlePipeSpaceCells_def]
  norm_num

@[simp]
lemma singlePipeDx_pos : 0 < singlePipeDx := by
  rw [singlePipeDx_eq]; norm_num

@[simp]
lemma singlePipeDx_ne_zero : singlePipeDx ≠ 0 := singlePipeDx_pos.ne'

/-- Temporal step size `Δt = T / M` of the single-pipe discretization. -/
noncomputable def singlePipeDt : ℝ := singlePipeHorizon / (singlePipeTimeSteps : ℝ)

lemma singlePipeDt_def :
    singlePipeDt = singlePipeHorizon / (singlePipeTimeSteps : ℝ) := by rfl

/-- Exact time step evaluation `Δt = 1.08` (s). -/
theorem singlePipeDt_eq : singlePipeDt = 1.08 := by
  rw [singlePipeDt_def, singlePipeHorizon_eq, singlePipeTimeSteps_def]
  norm_num

@[simp]
lemma singlePipeDt_pos : 0 < singlePipeDt := by
  rw [singlePipeDt_eq]; norm_num

@[simp]
lemma singlePipeDt_ne_zero : singlePipeDt ≠ 0 := singlePipeDt_pos.ne'

end SinglePipeParameters

/-! ### 2. Time-Varying Inlet Density, Outlet Flux, and Hydrogen Blending Ramp -/

section SinglePipeBoundaryProfiles

/-- Time-varying inlet total density profile `s(t) = ρ₀ (1 + (1/10) sin(6π t / T))`. -/
noncomputable def singlePipeInletDensity (t : ℝ) : ℝ :=
  singlePipeRho0 * (1 + (1 / 10) * Real.sin (6 * Real.pi * t / singlePipeHorizon))

lemma singlePipeInletDensity_def (t : ℝ) :
    singlePipeInletDensity t =
      singlePipeRho0 * (1 + (1 / 10) * Real.sin (6 * Real.pi * t / singlePipeHorizon)) := by
  rfl

/-- Time-varying outlet mass flux profile `l(t) = φ₀ (1 + (1/10) sin(4π t / T))`. -/
noncomputable def singlePipeOutletFlux (t : ℝ) : ℝ :=
  singlePipeFlux0 * (1 + (1 / 10) * Real.sin (4 * Real.pi * t / singlePipeHorizon))

lemma singlePipeOutletFlux_def (t : ℝ) :
    singlePipeOutletFlux t =
      singlePipeFlux0 * (1 + (1 / 10) * Real.sin (4 * Real.pi * t / singlePipeHorizon)) := by
  rfl

/-- Piecewise-linear hydrogen blending mass-fraction ramp `c(t)` rising linearly from `0` at
`t = 0` to `0.1` at `t = T / 4` and remaining constant at `0.1` thereafter. -/
noncomputable def singlePipeBlendRamp (t : ℝ) : ℝ :=
  if t ≤ singlePipeHorizon / 4 then 0.4 * t / singlePipeHorizon else 0.1

lemma singlePipeBlendRamp_def (t : ℝ) :
    singlePipeBlendRamp t =
      if t ≤ singlePipeHorizon / 4 then 0.4 * t / singlePipeHorizon else 0.1 := by
  rfl

/-- Printed inlet boundary profile `d₁(t, 0) = s(t) (1 - c(t))` for constituent 1. -/
noncomputable def singlePipeInletD1 (t : ℝ) : ℝ :=
  singlePipeInletDensity t * (1 - singlePipeBlendRamp t)

lemma singlePipeInletD1_def (t : ℝ) :
    singlePipeInletD1 t = singlePipeInletDensity t * (1 - singlePipeBlendRamp t) := by
  rfl

/-- Printed inlet boundary profile `d₂(t, 0) = s(t) c(t)` for constituent 2. -/
noncomputable def singlePipeInletD2 (t : ℝ) : ℝ :=
  singlePipeInletDensity t * singlePipeBlendRamp t

lemma singlePipeInletD2_def (t : ℝ) :
    singlePipeInletD2 t = singlePipeInletDensity t * singlePipeBlendRamp t := by
  rfl

@[simp]
lemma singlePipeInletDensity_zero : singlePipeInletDensity 0 = singlePipeRho0 := by
  rw [singlePipeInletDensity_def]
  simp

@[simp]
lemma singlePipeOutletFlux_zero : singlePipeOutletFlux 0 = singlePipeFlux0 := by
  rw [singlePipeOutletFlux_def]
  simp

@[simp]
lemma singlePipeBlendRamp_zero : singlePipeBlendRamp 0 = 0 := by
  rw [singlePipeBlendRamp_def]
  split_ifs with h
  · simp
  · exfalso; exact h (div_nonneg singlePipeHorizon_pos.le (by norm_num))

@[simp]
lemma singlePipeInletD1_zero : singlePipeInletD1 0 = singlePipeRho0 := by
  rw [singlePipeInletD1_def, singlePipeInletDensity_zero, singlePipeBlendRamp_zero, sub_zero,
    mul_one]

@[simp]
lemma singlePipeInletD2_zero : singlePipeInletD2 0 = 0 := by
  rw [singlePipeInletD2_def, singlePipeInletDensity_zero, singlePipeBlendRamp_zero, mul_zero]

/-- On `t ≤ T / 4`, `singlePipeBlendRamp t` equals the linear ramp `0.4 * t / T`. -/
lemma singlePipeBlendRamp_of_le {t : ℝ} (ht : t ≤ singlePipeHorizon / 4) :
    singlePipeBlendRamp t = 0.4 * t / singlePipeHorizon := by
  rw [singlePipeBlendRamp_def]
  split_ifs
  rfl

/-- On `T / 4 ≤ t`, `singlePipeBlendRamp t` equals the plateau value `0.1`. -/
lemma singlePipeBlendRamp_of_ge {t : ℝ} (ht : singlePipeHorizon / 4 ≤ t) :
    singlePipeBlendRamp t = 0.1 := by
  rw [singlePipeBlendRamp_def]
  split_ifs with hle
  · have heq : t = singlePipeHorizon / 4 := le_antisymm hle ht
    rw [heq, singlePipeHorizon_eq]
    norm_num
  · rfl

/-- Exact transition equality `singlePipeBlendRamp (T / 4) = 0.1`. -/
@[simp]
lemma singlePipeBlendRamp_quarter : singlePipeBlendRamp (singlePipeHorizon / 4) = 0.1 :=
  singlePipeBlendRamp_of_ge le_rfl

/-- Exact minimum representation `c(t) = min (0.4 * t / T) 0.1` valid on all of `ℝ`. -/
theorem singlePipeBlendRamp_eq_min (t : ℝ) :
    singlePipeBlendRamp t = min (0.4 * t / singlePipeHorizon) 0.1 := by
  rw [singlePipeBlendRamp_def]
  split_ifs with h
  · symm
    refine min_eq_left ?_
    rw [div_le_iff₀ singlePipeHorizon_pos]
    linarith
  · have hlt : singlePipeHorizon / 4 < t := lt_of_not_ge h
    symm
    refine min_eq_right ?_
    rw [le_div_iff₀ singlePipeHorizon_pos]
    linarith

/-- Continuity of the inlet density profile `s(t)` on `ℝ`. -/
theorem continuous_singlePipeInletDensity : Continuous singlePipeInletDensity := by
  have hfun : singlePipeInletDensity = fun t ↦
      singlePipeRho0 * (1 + (1 / 10) * Real.sin (6 * Real.pi * t / singlePipeHorizon)) :=
    funext singlePipeInletDensity_def
  rw [hfun]
  exact continuous_const.mul (continuous_const.add (continuous_const.mul
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _))))

/-- Continuity of the outlet flux profile `l(t)` on `ℝ`. -/
theorem continuous_singlePipeOutletFlux : Continuous singlePipeOutletFlux := by
  have hfun : singlePipeOutletFlux = fun t ↦
      singlePipeFlux0 * (1 + (1 / 10) * Real.sin (4 * Real.pi * t / singlePipeHorizon)) :=
    funext singlePipeOutletFlux_def
  rw [hfun]
  exact continuous_const.mul (continuous_const.add (continuous_const.mul
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _))))

/-- Continuity of the piecewise-linear blending ramp `c(t)` on all of `ℝ`. -/
theorem continuous_singlePipeBlendRamp : Continuous singlePipeBlendRamp := by
  have hfun : singlePipeBlendRamp = fun t ↦ min (0.4 * t / singlePipeHorizon) 0.1 :=
    funext singlePipeBlendRamp_eq_min
  rw [hfun]
  exact ((continuous_const.mul continuous_id).div_const _).min continuous_const

/-- Continuity of the inlet partial density `singlePipeInletD1` on `ℝ`. -/
theorem continuous_singlePipeInletD1 : Continuous singlePipeInletD1 := by
  have hfun : singlePipeInletD1 = fun t ↦
      singlePipeInletDensity t * (1 - singlePipeBlendRamp t) :=
    funext singlePipeInletD1_def
  rw [hfun]
  exact continuous_singlePipeInletDensity.mul (continuous_const.sub continuous_singlePipeBlendRamp)

/-- Continuity of the inlet partial density `singlePipeInletD2` on `ℝ`. -/
theorem continuous_singlePipeInletD2 : Continuous singlePipeInletD2 := by
  have hfun : singlePipeInletD2 = fun t ↦ singlePipeInletDensity t * singlePipeBlendRamp t :=
    funext singlePipeInletD2_def
  rw [hfun]
  exact continuous_singlePipeInletDensity.mul continuous_singlePipeBlendRamp

/-- Global monotonicity of the hydrogen blending ramp `c(t)` on `ℝ`. -/
theorem monotone_singlePipeBlendRamp : Monotone singlePipeBlendRamp := by
  have hfun : singlePipeBlendRamp = fun t ↦ min (0.4 * t / singlePipeHorizon) 0.1 :=
    funext singlePipeBlendRamp_eq_min
  rw [hfun]
  have hlin : Monotone (fun t : ℝ ↦ 0.4 * t / singlePipeHorizon) := fun a b hab ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num))
      singlePipeHorizon_pos.le
  exact hlin.min monotone_const

/-- `T`-periodicity of the inlet density profile `s(t + T) = s(t)` (3 cycles per horizon). -/
theorem singlePipeInletDensity_periodic (t : ℝ) :
    singlePipeInletDensity (t + singlePipeHorizon) = singlePipeInletDensity t := by
  rw [singlePipeInletDensity_def, singlePipeInletDensity_def]
  have harg : 6 * Real.pi * (t + singlePipeHorizon) / singlePipeHorizon =
      6 * Real.pi * t / singlePipeHorizon + (3 : ℤ) * (2 * Real.pi) := by
    field_simp [singlePipeHorizon_ne_zero]
    ring
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- `T`-periodicity of the outlet mass flux profile `l(t + T) = l(t)` (2 cycles per horizon). -/
theorem singlePipeOutletFlux_periodic (t : ℝ) :
    singlePipeOutletFlux (t + singlePipeHorizon) = singlePipeOutletFlux t := by
  rw [singlePipeOutletFlux_def, singlePipeOutletFlux_def]
  have harg : 4 * Real.pi * (t + singlePipeHorizon) / singlePipeHorizon =
      4 * Real.pi * t / singlePipeHorizon + (2 : ℤ) * (2 * Real.pi) := by
    field_simp [singlePipeHorizon_ne_zero]
    ring
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Tight 10% oscillation bounds `singlePipeInletDensity t ∈ [0.9 * ρ₀, 1.1 * ρ₀]` for all
`t : ℝ`. -/
theorem singlePipeInletDensity_mem_Icc (t : ℝ) :
    singlePipeInletDensity t ∈ Set.Icc (0.9 * singlePipeRho0) (1.1 * singlePipeRho0) := by
  rw [singlePipeInletDensity_def]
  have hsin := Real.sin_mem_Icc (6 * Real.pi * t / singlePipeHorizon)
  have hρ := singlePipeRho0_pos.le
  refine ⟨?_, ?_⟩ <;> nlinarith [hsin.1, hsin.2]

/-- Strict positivity of `singlePipeInletDensity t` for all `t : ℝ`. -/
theorem singlePipeInletDensity_pos (t : ℝ) : 0 < singlePipeInletDensity t :=
  lt_of_lt_of_le (by linarith [singlePipeRho0_pos]) (singlePipeInletDensity_mem_Icc t).1

/-- Tight 10% oscillation bounds `singlePipeOutletFlux t ∈ [0.9 * φ₀, 1.1 * φ₀]` for all
`t : ℝ`. -/
theorem singlePipeOutletFlux_mem_Icc (t : ℝ) :
    singlePipeOutletFlux t ∈ Set.Icc (0.9 * singlePipeFlux0) (1.1 * singlePipeFlux0) := by
  rw [singlePipeOutletFlux_def]
  have hsin := Real.sin_mem_Icc (4 * Real.pi * t / singlePipeHorizon)
  have hφ := singlePipeFlux0_pos.le
  refine ⟨?_, ?_⟩ <;> nlinarith [hsin.1, hsin.2]

/-- Strict positivity of `singlePipeOutletFlux t` for all `t : ℝ`. -/
theorem singlePipeOutletFlux_pos (t : ℝ) : 0 < singlePipeOutletFlux t :=
  lt_of_lt_of_le (by linarith [singlePipeFlux0_pos]) (singlePipeOutletFlux_mem_Icc t).1

/-- Simplex bounds `singlePipeBlendRamp t ∈ [0, 0.1]` for all nonnegative times `0 ≤ t`. -/
theorem singlePipeBlendRamp_mem_Icc {t : ℝ} (ht : 0 ≤ t) :
    singlePipeBlendRamp t ∈ Set.Icc 0 0.1 := by
  rw [singlePipeBlendRamp_eq_min]
  refine ⟨le_min ?_ (by norm_num), min_le_right _ _⟩
  exact div_nonneg (mul_nonneg (by norm_num) ht) singlePipeHorizon_pos.le

/-- Strict positivity of `singlePipeInletD1 t` for all `0 ≤ t`. -/
theorem singlePipeInletD1_pos {t : ℝ} (ht : 0 ≤ t) : 0 < singlePipeInletD1 t := by
  rw [singlePipeInletD1_def]
  have hsub : 0 < 1 - singlePipeBlendRamp t := by linarith [(singlePipeBlendRamp_mem_Icc ht).2]
  exact mul_pos (singlePipeInletDensity_pos t) hsub

/-- Nonnegativity of `singlePipeInletD2 t` for all `0 ≤ t`. -/
theorem singlePipeInletD2_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ singlePipeInletD2 t := by
  rw [singlePipeInletD2_def]
  exact mul_nonneg (singlePipeInletDensity_pos t).le (singlePipeBlendRamp_mem_Icc ht).1

/-- Partition identity `singlePipeInletD1 t + singlePipeInletD2 t = singlePipeInletDensity t`. -/
theorem singlePipeInletD1_add_inletD2 (t : ℝ) :
    singlePipeInletD1 t + singlePipeInletD2 t = singlePipeInletDensity t := by
  rw [singlePipeInletD1_def, singlePipeInletD2_def]
  ring

end SinglePipeBoundaryProfiles

/-! ### 3. Initial Steady-State Profile, Derivatives, and Exact PDE Satisfaction -/

section SinglePipeSteadyState

/-- General steady-state squared-density profile `s₀² - (λ / (R T · D)) · φ₀ |φ₀| · x` along
a horizontal isothermal pipe. -/
noncomputable def steadyPipeRadicand (s0 lam rt D phi0 x : ℝ) : ℝ :=
  s0 ^ 2 - (lam / (rt * D)) * (phi0 * |phi0|) * x

lemma steadyPipeRadicand_def (s0 lam rt D phi0 x : ℝ) :
    steadyPipeRadicand s0 lam rt D phi0 x =
      s0 ^ 2 - (lam / (rt * D)) * (phi0 * |phi0|) * x := by rfl

/-- Concrete steady-state radicand for the single-pipe benchmark initial profile. -/
noncomputable def singlePipeInitRadicand (x : ℝ) : ℝ :=
  steadyPipeRadicand (singlePipeInletDensity 0) singlePipeLambda singlePipeRT_NG
    singlePipeDiameter singlePipeFlux0 x

lemma singlePipeInitRadicand_def (x : ℝ) :
    singlePipeInitRadicand x =
      steadyPipeRadicand (singlePipeInletDensity 0) singlePipeLambda singlePipeRT_NG
        singlePipeDiameter singlePipeFlux0 x := by rfl

/-- Initial partial density of constituent 1 (`d₁(0, x) = 0`). -/
def singlePipeInitD1 (_x : ℝ) : ℝ := 0

lemma singlePipeInitD1_def (x : ℝ) : singlePipeInitD1 x = 0 := by rfl

/-- Initial partial density of constituent 2 (`d₂(0, x) = √(singlePipeInitRadicand x)`). -/
noncomputable def singlePipeInitD2 (x : ℝ) : ℝ := Real.sqrt (singlePipeInitRadicand x)

lemma singlePipeInitD2_def (x : ℝ) :
    singlePipeInitD2 x = Real.sqrt (singlePipeInitRadicand x) := by rfl

/-- Initial total mass flux (`φ(0, x) = φ₀ = 289`). -/
noncomputable def singlePipeInitFlux (_x : ℝ) : ℝ := singlePipeFlux0

lemma singlePipeInitFlux_def (x : ℝ) : singlePipeInitFlux x = singlePipeFlux0 := by rfl

private lemma singlePipeFrictionSlope_pos :
    0 < (singlePipeLambda / (singlePipeRT_NG * singlePipeDiameter)) *
      (singlePipeFlux0 * |singlePipeFlux0|) := by
  rw [singlePipeFlux0_abs]
  exact mul_pos (div_pos singlePipeLambda_pos (mul_pos singlePipeRT_NG_pos singlePipeDiameter_pos))
    (mul_pos singlePipeFlux0_pos singlePipeFlux0_pos)

/-- Exact value of the single-pipe radicand at `x = 0`. -/
@[simp]
lemma singlePipeInitRadicand_zero : singlePipeInitRadicand 0 = singlePipeRho0 ^ 2 := by
  rw [singlePipeInitRadicand_def, steadyPipeRadicand_def, singlePipeInletDensity_zero]
  ring

/-- Global strict spatial decrease of `singlePipeInitRadicand` on `ℝ`. -/
theorem strictAnti_singlePipeInitRadicand : StrictAnti singlePipeInitRadicand := by
  intro x y hxy
  rw [singlePipeInitRadicand_def, singlePipeInitRadicand_def,
    steadyPipeRadicand_def, steadyPipeRadicand_def]
  have hmul := mul_lt_mul_of_pos_left hxy singlePipeFrictionSlope_pos
  linarith

/-- Uniform lower bound `783 < singlePipeInitRadicand singlePipeLength` at the pipe outlet. -/
theorem singlePipeInitRadicand_length_gt : 783 < singlePipeInitRadicand singlePipeLength := by
  rw [singlePipeInitRadicand_def, steadyPipeRadicand_def, singlePipeInletDensity_zero,
    singlePipeRho0_def, singlePipeLambda_def, singlePipeRT_NG_def, singlePipeWaveSpeedNG_def,
    singlePipeDiameter_def, singlePipeFlux0_def, singlePipeLength_eq]
  norm_num

/-- Uniform radicand positivity `783 < singlePipeInitRadicand x` across the entire 100 km pipe
`[0, L]`. -/
theorem singlePipeInitRadicand_gt {x : ℝ} (hx : x ∈ Set.Icc 0 singlePipeLength) :
    783 < singlePipeInitRadicand x := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · exact singlePipeInitRadicand_length_gt
  · exact singlePipeInitRadicand_length_gt.trans (strictAnti_singlePipeInitRadicand hlt)

/-- Strict positivity `0 < singlePipeInitRadicand x` across `[0, L]`. -/
theorem singlePipeInitRadicand_pos {x : ℝ} (hx : x ∈ Set.Icc 0 singlePipeLength) :
    0 < singlePipeInitRadicand x := by
  linarith [singlePipeInitRadicand_gt hx]

private lemma singlePipeInitRadicand_pos_of_lt_succ {x : ℝ} (hx : x < singlePipeLength + 1) :
    0 < singlePipeInitRadicand x := by
  have h1 : singlePipeInitRadicand (singlePipeLength + 1) < singlePipeInitRadicand x :=
    strictAnti_singlePipeInitRadicand hx
  have hlen1 : 780 < singlePipeInitRadicand (singlePipeLength + 1) := by
    rw [singlePipeInitRadicand_def, steadyPipeRadicand_def, singlePipeInletDensity_zero,
      singlePipeRho0_def, singlePipeLambda_def, singlePipeRT_NG_def, singlePipeWaveSpeedNG_def,
      singlePipeDiameter_def, singlePipeFlux0_def, singlePipeLength_eq]
    norm_num
  linarith

/-- Inlet value `singlePipeInitD2 0 = singlePipeRho0`. -/
@[simp]
theorem singlePipeInitD2_zero : singlePipeInitD2 0 = singlePipeRho0 := by
  rw [singlePipeInitD2_def, singlePipeInitRadicand_zero]
  exact Real.sqrt_sq singlePipeRho0_pos.le

/-- Outlet lower bound `27 < singlePipeInitD2 singlePipeLength`. -/
theorem singlePipeInitD2_length_gt : 27 < singlePipeInitD2 singlePipeLength := by
  rw [singlePipeInitD2_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27)]
  refine Real.sqrt_lt_sqrt (by norm_num) ?_
  linarith [singlePipeInitRadicand_length_gt]

/-- Uniform lower bound `27 < singlePipeInitD2 x` across `[0, L]`. -/
theorem singlePipeInitD2_gt {x : ℝ} (hx : x ∈ Set.Icc 0 singlePipeLength) :
    27 < singlePipeInitD2 x := by
  rw [singlePipeInitD2_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27)]
  refine Real.sqrt_lt_sqrt (by norm_num) ?_
  linarith [singlePipeInitRadicand_gt hx]

/-- Strict positivity `0 < singlePipeInitD2 x` across `[0, L]`. -/
theorem singlePipeInitD2_pos {x : ℝ} (hx : x ∈ Set.Icc 0 singlePipeLength) :
    0 < singlePipeInitD2 x := by
  linarith [singlePipeInitD2_gt hx]

/-- Strict spatial decrease of the initial natural-gas density `singlePipeInitD2` on `[0, L]`. -/
theorem strictAntiOn_singlePipeInitD2 :
    StrictAntiOn singlePipeInitD2 (Set.Icc 0 singlePipeLength) := by
  intro x _ y hy hxy
  rw [singlePipeInitD2_def, singlePipeInitD2_def]
  exact Real.sqrt_lt_sqrt (singlePipeInitRadicand_pos hy).le (strictAnti_singlePipeInitRadicand hxy)

/-- Upper bound `singlePipeInitD2 x ≤ singlePipeRho0` across `[0, L]`. -/
theorem singlePipeInitD2_le_rho0 {x : ℝ} (hx : x ∈ Set.Icc 0 singlePipeLength) :
    singlePipeInitD2 x ≤ singlePipeRho0 := by
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, singlePipeInitD2_zero]
  · rw [← singlePipeInitD2_zero]
    exact (strictAntiOn_singlePipeInitD2 ⟨le_rfl, singlePipeLength_pos.le⟩ hx h0).le

/-- Exact affine spatial derivative of `singlePipeInitRadicand` on `ℝ`. -/
theorem hasDerivAt_singlePipeInitRadicand (x : ℝ) :
    HasDerivAt singlePipeInitRadicand
      (-(singlePipeLambda / (singlePipeRT_NG * singlePipeDiameter)) *
        (singlePipeFlux0 * |singlePipeFlux0|)) x := by
  let c₀ : ℝ := singlePipeInletDensity 0 ^ 2
  let m₀ : ℝ := (singlePipeLambda / (singlePipeRT_NG * singlePipeDiameter)) *
    (singlePipeFlux0 * |singlePipeFlux0|)
  have hfun : singlePipeInitRadicand = fun y ↦ c₀ - m₀ * y := by
    ext y
    rw [singlePipeInitRadicand_def, steadyPipeRadicand_def]
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ m₀ * y) (m₀ * 1) x :=
    (hasDerivAt_id x).const_mul m₀
  refine ((hasDerivAt_const x c₀).sub hlin).congr_deriv ?_
  dsimp only [m₀]
  ring

private lemma hasDerivAt_singlePipeInitD2_of_pos {x : ℝ}
    (hx_pos : 0 < singlePipeInitRadicand x) :
    HasDerivAt singlePipeInitD2
      (-(singlePipeLambda / (2 * singlePipeRT_NG * singlePipeDiameter)) *
        (singlePipeFlux0 * |singlePipeFlux0|) / singlePipeInitD2 x) x := by
  have hsq := (hasDerivAt_singlePipeInitRadicand x).sqrt hx_pos.ne'
  have hfun : (fun y ↦ Real.sqrt (singlePipeInitRadicand y)) = singlePipeInitD2 :=
    funext fun y ↦ (singlePipeInitD2_def y).symm
  rw [hfun] at hsq
  refine hsq.congr_deriv ?_
  rw [singlePipeInitD2_def]
  ring

/-- Exact first spatial derivative of the steady-state natural-gas density `singlePipeInitD2` at
every `x ∈ [0, L]`. -/
theorem hasDerivAt_singlePipeInitD2 {x : ℝ} (hx : x ∈ Set.Icc 0 singlePipeLength) :
    HasDerivAt singlePipeInitD2
      (-(singlePipeLambda / (2 * singlePipeRT_NG * singlePipeDiameter)) *
        (singlePipeFlux0 * |singlePipeFlux0|) / singlePipeInitD2 x) x :=
  hasDerivAt_singlePipeInitD2_of_pos (singlePipeInitRadicand_pos hx)

/-- Exact second spatial derivative of `singlePipeInitD2` at every `x ∈ [0, L]`. -/
theorem hasDerivAt_deriv_singlePipeInitD2 {x : ℝ} (hx : x ∈ Set.Icc 0 singlePipeLength) :
    HasDerivAt (deriv singlePipeInitD2)
      (-((singlePipeLambda / (singlePipeRT_NG * singlePipeDiameter)) *
        (singlePipeFlux0 * |singlePipeFlux0|)) ^ 2 / (4 * singlePipeInitD2 x ^ 3)) x := by
  let b : ℝ := (singlePipeLambda / (singlePipeRT_NG * singlePipeDiameter)) *
    (singlePipeFlux0 * |singlePipeFlux0|)
  have hx_lt : x < singlePipeLength + 1 := by linarith [hx.2]
  have hev_eq : (deriv singlePipeInitD2) =ᶠ[𝓝 x] fun y ↦ (-b / 2) * (singlePipeInitD2 y)⁻¹ := by
    filter_upwards [Iio_mem_nhds hx_lt] with y hy
    have hy_pos : 0 < singlePipeInitRadicand y := singlePipeInitRadicand_pos_of_lt_succ hy
    rw [(hasDerivAt_singlePipeInitD2_of_pos hy_pos).deriv]
    dsimp only [b]
    ring
  have hd_ne : singlePipeInitD2 x ≠ 0 := (singlePipeInitD2_pos hx).ne'
  have hinv := ((hasDerivAt_singlePipeInitD2 hx).inv hd_ne).const_mul (-b / 2)
  refine (hinv.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  dsimp only [b]
  field_simp [hd_ne]
  ring

/-- Strictly negative second spatial derivative of `singlePipeInitD2` on `[0, L]`. -/
theorem deriv_deriv_singlePipeInitD2_neg {x : ℝ} (hx : x ∈ Set.Icc 0 singlePipeLength) :
    deriv (deriv singlePipeInitD2) x < 0 := by
  rw [(hasDerivAt_deriv_singlePipeInitD2 hx).deriv]
  have hb_pos : 0 < (singlePipeLambda / (singlePipeRT_NG * singlePipeDiameter)) *
      (singlePipeFlux0 * |singlePipeFlux0|) := singlePipeFrictionSlope_pos
  have hd_pos : 0 < singlePipeInitD2 x := singlePipeInitD2_pos hx
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hb_pos))
    (mul_pos (by norm_num) (pow_pos hd_pos 3))

/-- Nonvanishing of the second spatial derivative `∂ₓₓ d₂(0, x) ≠ 0` across `[0, L]`, confirming
that any nonzero diffusion coefficient `ε > 0` introduces a nonzero `O(ε)` perturbation relative to
the diffusionless baseline. -/
theorem deriv_deriv_singlePipeInitD2_ne_zero {x : ℝ} (hx : x ∈ Set.Icc 0 singlePipeLength) :
    deriv (deriv singlePipeInitD2) x ≠ 0 :=
  (deriv_deriv_singlePipeInitD2_neg hx).ne

private lemma fin_two_cases (α : Fin 2) : α = 0 ∨ α = 1 := by
  fin_cases α <;> simp

/-- Stationary two-species partial density field `d(α, t, x)` representing pure steady natural-gas
flow (`d₀ = 0`, `d₁ = singlePipeInitD2 x`). -/
noncomputable def singlePipeSteadyDensity (α : Fin 2) (_t x : ℝ) : ℝ :=
  if α = 0 then singlePipeInitD1 x else singlePipeInitD2 x

lemma singlePipeSteadyDensity_def (α : Fin 2) (t x : ℝ) :
    singlePipeSteadyDensity α t x =
      if α = 0 then singlePipeInitD1 x else singlePipeInitD2 x := by rfl

@[simp]
lemma singlePipeSteadyDensity_zero (t x : ℝ) :
    singlePipeSteadyDensity 0 t x = 0 := by
  rw [singlePipeSteadyDensity_def]
  split_ifs with h
  · exact singlePipeInitD1_def x
  · exact absurd rfl h

@[simp]
lemma singlePipeSteadyDensity_one (t x : ℝ) :
    singlePipeSteadyDensity 1 t x = singlePipeInitD2 x := by
  rw [singlePipeSteadyDensity_def]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- Total density of the stationary benchmark profile equals `singlePipeInitD2 x`. -/
@[simp]
lemma totalDensity_singlePipeSteadyDensity (t x : ℝ) :
    totalDensity (fun α ↦ singlePipeSteadyDensity α t x) = singlePipeInitD2 x := by
  rw [totalDensity_def, Fin.sum_univ_two, singlePipeSteadyDensity_zero,
    singlePipeSteadyDensity_one, zero_add]

/-- Stationary total mass flux `φ(t, x) = φ₀ = 289` of the single-pipe steady state. -/
noncomputable def singlePipeSteadyFlux (_t _x : ℝ) : ℝ := singlePipeFlux0

lemma singlePipeSteadyFlux_def (t x : ℝ) : singlePipeSteadyFlux t x = singlePipeFlux0 := by rfl

/-- Stationary ideal-gas mixture pressure `p(t, x) = (R₂ T) · d₂(0, x)` induced by
`singlePipeSteadyDensity`. -/
noncomputable def singlePipeSteadyPressure (t x : ℝ) : ℝ :=
  idealMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 1
    (fun α ↦ singlePipeSteadyDensity α t x)

lemma singlePipeSteadyPressure_def (t x : ℝ) :
    singlePipeSteadyPressure t x =
      idealMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 1
        (fun α ↦ singlePipeSteadyDensity α t x) := by rfl

/-- Simplified expression `p(t, x) = singlePipeRT_NG * singlePipeInitD2 x` for the stationary
benchmark pressure. -/
@[simp]
lemma singlePipeSteadyPressure_eq (t x : ℝ) :
    singlePipeSteadyPressure t x = singlePipeRT_NG * singlePipeInitD2 x := by
  rw [singlePipeSteadyPressure_def, idealMixturePressure_def, Fin.sum_univ_two]
  simp [mul_comm]

/-- Exact classical PDE satisfaction (`SatisfiesMixtureFluxPDE`) of the single-pipe steady-state
initial profile across all `t : ℝ` and all `x ∈ [0, L]`. -/
theorem singlePipeInit_satisfiesMixtureFluxPDE (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 singlePipeLength) :
    SatisfiesMixtureFluxPDE singlePipeLambda singlePipeDiameter
      singlePipeSteadyDensity singlePipeSteadyFlux singlePipeSteadyPressure t x := by
  rw [satisfiesMixtureFluxPDE_def]
  refine ⟨fun α ↦ ?_, ?_⟩
  · rcases fin_two_cases α with rfl | rfl
    · have htime : deriv (fun s ↦ singlePipeSteadyDensity 0 s x) t = 0 := by
        simp_rw [singlePipeSteadyDensity_zero]
        exact deriv_const t (0 : ℝ)
      have hspace :
          deriv (fun y ↦ massFraction (fun β ↦ singlePipeSteadyDensity β t y) 0 *
            singlePipeSteadyFlux t y) x = 0 := by
        have hzero : (fun y ↦ massFraction (fun β ↦ singlePipeSteadyDensity β t y) 0 *
            singlePipeSteadyFlux t y) = fun _ ↦ 0 := by
          ext y
          rw [massFraction_def, singlePipeSteadyDensity_zero, zero_div, zero_mul]
        rw [hzero]
        exact deriv_const x (0 : ℝ)
      rw [htime, hspace, add_zero]
    · have htime : deriv (fun s ↦ singlePipeSteadyDensity 1 s x) t = 0 := by
        simp_rw [singlePipeSteadyDensity_one]
        exact deriv_const t (singlePipeInitD2 x)
      have hx_lt : x < singlePipeLength + 1 := by linarith [hx.2]
      have hev : (fun y ↦ massFraction (fun β ↦ singlePipeSteadyDensity β t y) 1 *
          singlePipeSteadyFlux t y) =ᶠ[𝓝 x] fun _ ↦ singlePipeFlux0 := by
        filter_upwards [Iio_mem_nhds hx_lt] with y hy
        have hd_pos : 0 < singlePipeInitD2 y := by
          rw [singlePipeInitD2_def]
          exact Real.sqrt_pos.mpr (singlePipeInitRadicand_pos_of_lt_succ hy)
        rw [massFraction_def, totalDensity_singlePipeSteadyDensity, singlePipeSteadyDensity_one,
          div_self hd_pos.ne', one_mul, singlePipeSteadyFlux_def]
      have hspace :
          deriv (fun y ↦ massFraction (fun β ↦ singlePipeSteadyDensity β t y) 1 *
            singlePipeSteadyFlux t y) x = 0 := by
        rw [hev.deriv_eq]
        exact deriv_const x singlePipeFlux0
      rw [htime, hspace, add_zero]
  · have hflux_t : deriv (fun s ↦ singlePipeSteadyFlux s x) t = 0 := by
      simp_rw [singlePipeSteadyFlux_def]
      exact deriv_const t singlePipeFlux0
    have hp_fun : (fun y ↦ singlePipeSteadyPressure t y) =
        fun y ↦ singlePipeRT_NG * singlePipeInitD2 y := by
      ext y; exact singlePipeSteadyPressure_eq t y
    have hp_deriv :
        HasDerivAt (fun y ↦ singlePipeSteadyPressure t y)
          (singlePipeRT_NG * (-(singlePipeLambda / (2 * singlePipeRT_NG * singlePipeDiameter)) *
            (singlePipeFlux0 * |singlePipeFlux0|) / singlePipeInitD2 x)) x := by
      rw [hp_fun]
      exact (hasDerivAt_singlePipeInitD2 hx).const_mul singlePipeRT_NG
    rw [hflux_t, hp_deriv.deriv, zero_add, totalDensity_singlePipeSteadyDensity,
      singlePipeSteadyFlux_def]
    field_simp [singlePipeRT_NG_ne_zero]

/-- Exact non-ideal PDE satisfaction (`SatisfiesNonIdealPipePDE` with `a = 0`, `T = 1`) of the
single-pipe steady-state profile across `[0, L]`. -/
theorem singlePipeInit_satisfiesNonIdealPipePDE (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 singlePipeLength) :
    SatisfiesNonIdealPipePDE singlePipeLambda singlePipeDiameter 1
      ![singlePipeRT_H2, singlePipeRT_NG] 0
      singlePipeSteadyDensity singlePipeSteadyFlux singlePipeSteadyPressure t x := by
  rw [satisfiesNonIdealPipePDE_iff_satisfiesMixtureFluxPDE]
  refine ⟨singlePipeInit_satisfiesMixtureFluxPDE t hx, ?_⟩
  rw [linearMixturePressure_zero_slope, singlePipeSteadyPressure_def]

/-- With zero diffusion (`ε = ![0, 0]`) and velocity `v = φ₀ / d₂`, the steady-state profile
satisfies the component advection-diffusion equation across `[0, L]`. -/
theorem singlePipeInit_speciesAdvection_zero_diffusion (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 singlePipeLength) :
    ∀ α : Fin 2,
      deriv (fun s ↦ singlePipeSteadyDensity α s x) t +
        deriv (fun y ↦ singlePipeSteadyDensity α t y * (singlePipeFlux0 / singlePipeInitD2 y)) x =
      (![0, 0] : Fin 2 → ℝ) α * deriv (deriv (fun y ↦ singlePipeSteadyDensity α t y)) x := by
  intro α
  rcases fin_two_cases α with rfl | rfl
  · simp_rw [singlePipeSteadyDensity_zero, zero_mul]
    rw [deriv_const, deriv_const, add_zero, Matrix.cons_val_zero, zero_mul]
  · have htime : deriv (fun s ↦ singlePipeSteadyDensity 1 s x) t = 0 := by
      simp_rw [singlePipeSteadyDensity_one]
      exact deriv_const t (singlePipeInitD2 x)
    have hx_lt : x < singlePipeLength + 1 := by linarith [hx.2]
    have hev :
        (fun y ↦ singlePipeSteadyDensity 1 t y * (singlePipeFlux0 / singlePipeInitD2 y)) =ᶠ[𝓝 x]
          fun _ ↦ singlePipeFlux0 := by
      filter_upwards [Iio_mem_nhds hx_lt] with y hy
      have hd_pos : 0 < singlePipeInitD2 y := by
        rw [singlePipeInitD2_def]
        exact Real.sqrt_pos.mpr (singlePipeInitRadicand_pos_of_lt_succ hy)
      rw [singlePipeSteadyDensity_one, mul_div_cancel₀ _ hd_pos.ne']
    have hspace :
        deriv (fun y ↦ singlePipeSteadyDensity 1 t y * (singlePipeFlux0 / singlePipeInitD2 y)) x =
          0 := by
      rw [hev.deriv_eq]
      exact deriv_const x singlePipeFlux0
    rw [htime, hspace, add_zero, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul]

/-- For any nonzero diffusion coefficient `ε₁ ≠ 0`, the zero-diffusion steady profile violates the
component advection-diffusion equation for natural gas (`α = 1`) at every `x ∈ [0, L]`. -/
theorem singlePipeInit_nonzero_diffusion_residual (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 singlePipeLength) {ε₁ : ℝ} (hε : ε₁ ≠ 0) :
    deriv (fun s ↦ singlePipeSteadyDensity 1 s x) t +
      deriv (fun y ↦ singlePipeSteadyDensity 1 t y * (singlePipeFlux0 / singlePipeInitD2 y)) x ≠
      ε₁ * deriv (deriv (fun y ↦ singlePipeSteadyDensity 1 t y)) x := by
  have hzero := singlePipeInit_speciesAdvection_zero_diffusion t hx 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul] at hzero
  rw [hzero]
  have hd2_deriv : (fun y ↦ singlePipeSteadyDensity 1 t y) = singlePipeInitD2 := by
    ext y; exact singlePipeSteadyDensity_one t y
  rw [hd2_deriv]
  exact (mul_ne_zero hε (deriv_deriv_singlePipeInitD2_ne_zero hx)).symm

/-- Discrepancy at `(t, x) = (0, 0)` between the printed inlet display for constituent 1 and its
initial condition (`45.4990786148 ≠ 0`). -/
theorem singlePipeInletD1_ne_initD1_zero : singlePipeInletD1 0 ≠ singlePipeInitD1 0 := by
  rw [singlePipeInletD1_zero, singlePipeInitD1_def]
  exact singlePipeRho0_ne_zero

/-- Discrepancy at `(t, x) = (0, 0)` between the printed inlet display for constituent 2 and its
initial condition (`0 ≠ 45.4990786148`). -/
theorem singlePipeInletD2_ne_initD2_zero : singlePipeInletD2 0 ≠ singlePipeInitD2 0 := by
  rw [singlePipeInletD2_zero, singlePipeInitD2_zero]
  exact singlePipeRho0_ne_zero.symm

/-- Swapping the printed inlet boundary right-hand sides so that `s(t) * c(t)` feeds hydrogen
(`d₁`) and `s(t) * (1 - c(t))` feeds natural gas (`d₂`) restores exact `t = 0` compatibility. -/
theorem singlePipeCompatibleInlet_at_zero :
    singlePipeInletDensity 0 * singlePipeBlendRamp 0 = singlePipeInitD1 0 ∧
      singlePipeInletDensity 0 * (1 - singlePipeBlendRamp 0) = singlePipeInitD2 0 := by
  rw [singlePipeInletDensity_zero, singlePipeBlendRamp_zero, singlePipeInitD1_def,
    singlePipeInitD2_zero]
  constructor <;> ring

end SinglePipeSteadyState

/-! ### 4. 200-Cell / 40,000-Step Staggered-Grid Discretization Instantiation -/

section SinglePipeStaggeredDiscretization

/-- Staggered cell-center discretization of `singlePipeSteadyDensity` across all
`N = 200` cells `r : Fin singlePipeSpaceCells`. -/
noncomputable def singlePipeDiscreteInitDensity (r : Fin singlePipeSpaceCells) (α : Fin 2) : ℝ :=
  singlePipeSteadyDensity α 0 (staggeredSpacePoint singlePipeDx r)

lemma singlePipeDiscreteInitDensity_def (r : Fin singlePipeSpaceCells) (α : Fin 2) :
    singlePipeDiscreteInitDensity r α =
      singlePipeSteadyDensity α 0 (staggeredSpacePoint singlePipeDx r) := by rfl

@[simp]
lemma singlePipeDiscreteInitDensity_zero (r : Fin singlePipeSpaceCells) :
    singlePipeDiscreteInitDensity r 0 = 0 := by
  rw [singlePipeDiscreteInitDensity_def, singlePipeSteadyDensity_zero]

@[simp]
lemma singlePipeDiscreteInitDensity_one (r : Fin singlePipeSpaceCells) :
    singlePipeDiscreteInitDensity r 1 = singlePipeInitD2 (staggeredSpacePoint singlePipeDx r) := by
  rw [singlePipeDiscreteInitDensity_def, singlePipeSteadyDensity_one]

/-- Every staggered cell center on the 200-cell single-pipe grid lies strictly in `(0, L)`. -/
lemma singlePipeStaggeredPoint_mem_Icc (r : Fin singlePipeSpaceCells) :
    staggeredSpacePoint singlePipeDx r ∈ Set.Icc 0 singlePipeLength := by
  rw [singlePipeDx_def]
  exact Set.Ioo_subset_Icc_self (staggeredSpacePoint_mem_Ioo singlePipeLength_pos r)

/-- Exact endpoints and horizon consistency of the 200-cell / 40,000-step single-pipe grid. -/
theorem singlePipeGrid_endpoints_and_horizon :
    mainSpacePoint singlePipeDx (0 : Fin (singlePipeSpaceCells + 1)) = 0 ∧
      mainSpacePoint singlePipeDx (Fin.last singlePipeSpaceCells) = singlePipeLength ∧
      mainTimePoint singlePipeDt singlePipeTimeSteps = singlePipeHorizon := by
  refine ⟨mainSpacePoint_zero _, ?_, ?_⟩
  · rw [singlePipeDx_def]
    exact mainSpacePoint_last singlePipeLength singlePipeSpaceCells_pos
  · rw [mainTimePoint_def, singlePipeDt_def]
    exact mul_div_cancel₀ singlePipeHorizon (Nat.cast_ne_zero.mpr singlePipeTimeSteps_ne_zero)

/-- Nonnegativity of all initial discrete partial densities across all 200 cells. -/
lemma singlePipeDiscreteInitDensity_nonneg (r : Fin singlePipeSpaceCells) (α : Fin 2) :
    0 ≤ singlePipeDiscreteInitDensity r α := by
  rcases fin_two_cases α with rfl | rfl
  · rw [singlePipeDiscreteInitDensity_zero]
  · rw [singlePipeDiscreteInitDensity_one]
    exact (singlePipeInitD2_pos (singlePipeStaggeredPoint_mem_Icc r)).le

/-- Total discrete initial density in cell `r` equals `singlePipeInitD2` at the cell center. -/
@[simp]
lemma totalDensity_singlePipeDiscreteInitDensity (r : Fin singlePipeSpaceCells) :
    totalDensity (singlePipeDiscreteInitDensity r) =
      singlePipeInitD2 (staggeredSpacePoint singlePipeDx r) := by
  rw [totalDensity_def, Fin.sum_univ_two, singlePipeDiscreteInitDensity_zero,
    singlePipeDiscreteInitDensity_one, zero_add]

/-- Uniform lower bound `27 < totalDensity (singlePipeDiscreteInitDensity r)` across all `200`
staggered cells. -/
theorem singlePipeDiscreteInitDensity_total_gt (r : Fin singlePipeSpaceCells) :
    27 < totalDensity (singlePipeDiscreteInitDensity r) := by
  rw [totalDensity_singlePipeDiscreteInitDensity]
  exact singlePipeInitD2_gt (singlePipeStaggeredPoint_mem_Icc r)

/-- Exact numerical evaluation `(Δt / Δx) * φ₀ = 0.62424` of the single-pipe CFL product. -/
theorem singlePipeCFL_exact : (singlePipeDt / singlePipeDx) * singlePipeFlux0 = 0.62424 := by
  rw [singlePipeDt_eq, singlePipeDx_eq, singlePipeFlux0_def]
  norm_num

/-- Outgoing CFL stability inequality `(Δt / Δx) * φ₀ < totalDensity (dCurr r)` across all
`200` staggered cells (`0.62424 < 27 < totalDensity`). -/
theorem singlePipeDiscreteInitDensity_cfl_lt (r : Fin singlePipeSpaceCells) :
    (singlePipeDt / singlePipeDx) * singlePipeFlux0 <
      totalDensity (singlePipeDiscreteInitDensity r) := by
  have hcfl : (singlePipeDt / singlePipeDx) * singlePipeFlux0 < 27 := by
    rw [singlePipeCFL_exact]; norm_num
  exact hcfl.trans (singlePipeDiscreteInitDensity_total_gt r)

/-- Upwind nonnegativity preservation across all `200` cells: for any nonnegative adjacent cell
or boundary densities `dLeft, dRight : Fin 2 → ℝ`, one explicit Euler-upwind step at flux
`singlePipeFlux0` keeps every constituent partial density nonnegative. -/
theorem singlePipeDiscrete_upwind_nonneg (r : Fin singlePipeSpaceCells)
    {dLeft dRight : Fin 2 → ℝ} (hdLeft : ∀ α, 0 ≤ dLeft α) (hdRight : ∀ α, 0 ≤ dRight α)
    (α : Fin 2) :
    0 ≤ stepCellDensity singlePipeDt singlePipeDx (singlePipeDiscreteInitDensity r α)
      (upwindComponentFlux singlePipeFlux0 (singlePipeDiscreteInitDensity r) dRight α)
      (upwindComponentFlux singlePipeFlux0 dLeft (singlePipeDiscreteInitDensity r) α) := by
  have htot : 0 < totalDensity (singlePipeDiscreteInitDensity r) := by
    linarith [singlePipeDiscreteInitDensity_total_gt r]
  have hcfl : (singlePipeDt / singlePipeDx) *
      (max singlePipeFlux0 0 + max (-singlePipeFlux0) 0) ≤
      totalDensity (singlePipeDiscreteInitDensity r) := by
    have hmax1 : max singlePipeFlux0 0 = singlePipeFlux0 := max_eq_left singlePipeFlux0_pos.le
    have hmax2 : max (-singlePipeFlux0) 0 = 0 :=
      max_eq_right (neg_nonpos.mpr singlePipeFlux0_pos.le)
    rw [hmax1, hmax2, add_zero]
    exact (singlePipeDiscreteInitDensity_cfl_lt r).le
  exact stepCellDensity_upwind_nonneg singlePipeDt_pos.le singlePipeDx_pos
    (singlePipeDiscreteInitDensity_nonneg r) hdLeft hdRight htot hcfl α

/-- Exact telescoping mass conservation instantiated on the 200-cell grid for any interface
component flux array `F : Fin (singlePipeSpaceCells + 1) → Fin 2 → ℝ`. -/
theorem singlePipeDiscrete_sum_stepCellDensity_telescoping
    (F : Fin (singlePipeSpaceCells + 1) → Fin 2 → ℝ) (α : Fin 2) :
    singlePipeDx *
        (∑ r : Fin singlePipeSpaceCells,
          stepCellDensity singlePipeDt singlePipeDx (singlePipeDiscreteInitDensity r α)
            (F r.succ α) (F r.castSucc α)) -
        singlePipeDx * (∑ r : Fin singlePipeSpaceCells, singlePipeDiscreteInitDensity r α) =
      singlePipeDt * (F 0 α - F (Fin.last singlePipeSpaceCells) α) :=
  sum_stepCellDensity_telescoping singlePipeDx_ne_zero singlePipeDt singlePipeDiscreteInitDensity
    F α

/-- Steady-state interface fluxes with pure natural-gas inflow leave every cell of
`singlePipeDiscreteInitDensity` invariant under `stepCellDensity`. -/
theorem singlePipeDiscrete_steady_stepCellDensity (r : Fin singlePipeSpaceCells)
    (dLeft : Fin 2 → ℝ) (hdLeft0 : dLeft 0 = 0) (hdLeft1 : 0 < dLeft 1) (α : Fin 2) :
    stepCellDensity singlePipeDt singlePipeDx (singlePipeDiscreteInitDensity r α)
      (upwindComponentFlux singlePipeFlux0 (singlePipeDiscreteInitDensity r) dLeft α)
      (upwindComponentFlux singlePipeFlux0 dLeft (singlePipeDiscreteInitDensity r) α) =
      singlePipeDiscreteInitDensity r α := by
  have hc_curr : ∀ β, massFraction (singlePipeDiscreteInitDensity r) β =
      if β = 0 then 0 else 1 := by
    intro β
    rcases fin_two_cases β with rfl | rfl
    · rw [massFraction_def, singlePipeDiscreteInitDensity_zero, zero_div]
      simp
    · rw [massFraction_def, totalDensity_singlePipeDiscreteInitDensity,
        singlePipeDiscreteInitDensity_one, div_self]
      · simp
      · exact (singlePipeInitD2_pos (singlePipeStaggeredPoint_mem_Icc r)).ne'
  have hc_left : ∀ β, massFraction dLeft β = if β = 0 then 0 else 1 := by
    intro β
    have htot : totalDensity dLeft = dLeft 1 := by
      rw [totalDensity_def, Fin.sum_univ_two, hdLeft0, zero_add]
    rcases fin_two_cases β with rfl | rfl
    · rw [massFraction_def, hdLeft0, zero_div]
      simp
    · rw [massFraction_def, htot, div_self hdLeft1.ne']
      simp
  rw [upwindComponentFlux_of_nonneg singlePipeFlux0_pos.le,
    upwindComponentFlux_of_nonneg singlePipeFlux0_pos.le, hc_curr α, hc_left α]
  exact stepCellDensity_same_flux _ _ _ _

/-- Exact discrete steady-state momentum invariance on the 200-cell grid: at every interior
interface `r : Fin 199` between staggered cells `r.castSucc` and `r.succ`, the non-ideal explicit
flux update `stepInteriorFluxNonIdeal` (with `a = 0`, `T = 1`, `R = ![singlePipeRT_H2,
singlePipeRT_NG]`) reproduces `singlePipeFlux0 = 289` with zero discrete momentum residual. -/
theorem singlePipeDiscrete_interiorFlux_steady (r : Fin 199) :
    stepInteriorFluxNonIdeal singlePipeDt singlePipeDx singlePipeLambda singlePipeDiameter
        ![singlePipeRT_H2, singlePipeRT_NG] 0 1 singlePipeFlux0
        (singlePipeDiscreteInitDensity r.succ) (singlePipeDiscreteInitDensity r.castSucc) =
      singlePipeFlux0 ∧
      discreteMomentumResidual singlePipeDt singlePipeDx singlePipeLambda singlePipeDiameter
        singlePipeFlux0 singlePipeFlux0
        (idealMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 1
          (singlePipeDiscreteInitDensity r.succ))
        (idealMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 1
          (singlePipeDiscreteInitDensity r.castSucc))
        (totalDensity (singlePipeDiscreteInitDensity r.succ))
        (totalDensity (singlePipeDiscreteInitDensity r.castSucc)) = 0 := by
  let dL := singlePipeDiscreteInitDensity r.castSucc
  let dR := singlePipeDiscreteInitDensity r.succ
  let xL := staggeredSpacePoint singlePipeDx r.castSucc
  let xR := staggeredSpacePoint singlePipeDx r.succ
  have hdL_pos : 0 < totalDensity dL := by
    linarith [singlePipeDiscreteInitDensity_total_gt r.castSucc]
  have hdR_pos : 0 < totalDensity dR := by linarith [singlePipeDiscreteInitDensity_total_gt r.succ]
  have hd_sum_pos : 0 < totalDensity dR + totalDensity dL := add_pos hdR_pos hdL_pos
  have hx_diff : xR - xL = singlePipeDx := by
    simp only [xR, xL, staggeredSpacePoint_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one]
    ring
  have hdL_sq : totalDensity dL ^ 2 = singlePipeInitRadicand xL := by
    dsimp only [dL]
    rw [totalDensity_singlePipeDiscreteInitDensity, singlePipeInitD2_def]
    exact Real.sq_sqrt (singlePipeInitRadicand_pos (singlePipeStaggeredPoint_mem_Icc r.castSucc)).le
  have hdR_sq : totalDensity dR ^ 2 = singlePipeInitRadicand xR := by
    dsimp only [dR]
    rw [totalDensity_singlePipeDiscreteInitDensity, singlePipeInitD2_def]
    exact Real.sq_sqrt (singlePipeInitRadicand_pos (singlePipeStaggeredPoint_mem_Icc r.succ)).le
  have hsq_diff :
      totalDensity dR ^ 2 - totalDensity dL ^ 2 =
        -(singlePipeLambda / (singlePipeRT_NG * singlePipeDiameter)) *
          (singlePipeFlux0 * |singlePipeFlux0|) * singlePipeDx := by
    rw [hdR_sq, hdL_sq, singlePipeInitRadicand_def, singlePipeInitRadicand_def,
      steadyPipeRadicand_def, steadyPipeRadicand_def, ← hx_diff]
    ring
  have hpL : idealMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 1 dL =
      singlePipeRT_NG * totalDensity dL := by
    dsimp only [dL]
    rw [idealMixturePressure_def, Fin.sum_univ_two, singlePipeDiscreteInitDensity_zero,
      totalDensity_singlePipeDiscreteInitDensity, singlePipeDiscreteInitDensity_one]
    simp [mul_comm]
  have hpR : idealMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 1 dR =
      singlePipeRT_NG * totalDensity dR := by
    dsimp only [dR]
    rw [idealMixturePressure_def, Fin.sum_univ_two, singlePipeDiscreteInitDensity_zero,
      totalDensity_singlePipeDiscreteInitDensity, singlePipeDiscreteInitDensity_one]
    simp [mul_comm]
  have hres :
      discreteMomentumResidual singlePipeDt singlePipeDx singlePipeLambda singlePipeDiameter
        singlePipeFlux0 singlePipeFlux0
        (idealMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 1 dR)
        (idealMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 1 dL)
        (totalDensity dR) (totalDensity dL) = 0 := by
    rw [discreteMomentumResidual_def, staggeredFriction_def, hpR, hpL, sub_self, zero_div, zero_add]
    have hmul :
        (singlePipeRT_NG * totalDensity dR - singlePipeRT_NG * totalDensity dL) *
            (totalDensity dR + totalDensity dL) =
          singlePipeRT_NG * (totalDensity dR ^ 2 - totalDensity dL ^ 2) := by ring
    have hp_grad :
        (singlePipeRT_NG * totalDensity dR - singlePipeRT_NG * totalDensity dL) / singlePipeDx =
          -((singlePipeLambda / (2 * singlePipeDiameter)) *
            ((singlePipeFlux0 * |singlePipeFlux0| + singlePipeFlux0 * |singlePipeFlux0|) /
              (totalDensity dR + totalDensity dL))) := by
      rw [div_eq_iff singlePipeDx_ne_zero, neg_mul, eq_neg_iff_add_eq_zero]
      have hdiv_eq :
          (singlePipeRT_NG * totalDensity dR - singlePipeRT_NG * totalDensity dL) =
            singlePipeRT_NG * (totalDensity dR ^ 2 - totalDensity dL ^ 2) /
              (totalDensity dR + totalDensity dL) := by
        rw [eq_div_iff hd_sum_pos.ne']
        exact hmul
      rw [hdiv_eq, hsq_diff]
      field_simp [singlePipeRT_NG_ne_zero, hd_sum_pos.ne']
      ring
    rw [hp_grad, neg_add_cancel]
  have hstep :=
    (discreteMomentumResidual_eq_zero_iff_eq_stepInteriorFluxNonIdeal
      singlePipeDt_pos singlePipeLambda_pos singlePipeDiameter_pos hd_sum_pos
      singlePipeDx ![singlePipeRT_H2, singlePipeRT_NG] 0 1 singlePipeFlux0 singlePipeFlux0).mp
  have hstep' :
      stepInteriorFluxNonIdeal singlePipeDt singlePipeDx singlePipeLambda singlePipeDiameter
        ![singlePipeRT_H2, singlePipeRT_NG] 0 1 singlePipeFlux0 dR dL = singlePipeFlux0 := by
    have hres' :
        discreteMomentumResidual singlePipeDt singlePipeDx singlePipeLambda singlePipeDiameter
          singlePipeFlux0 singlePipeFlux0
          (linearMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 0 1 dR)
          (linearMixturePressure ![singlePipeRT_H2, singlePipeRT_NG] 0 1 dL)
          (totalDensity dR) (totalDensity dL) = 0 := by
      simpa only [linearMixturePressure_zero_slope] using hres
    exact (hstep hres').symm
  exact ⟨hstep', hres⟩

end SinglePipeStaggeredDiscretization

end Papers.arxiv_2404_04451
