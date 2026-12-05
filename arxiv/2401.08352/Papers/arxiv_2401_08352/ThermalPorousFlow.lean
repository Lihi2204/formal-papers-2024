module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Eirik Keilegavlen, Einar
   Iversen, Inga Berre, "Automated solver selection for simulation of multiphysics processes in
   porous media", arXiv:2401.08352, https://arxiv.org/abs/2401.08352v1, DOI:
   https://doi.org/10.1016/j.cma.2024.117031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Tactic.NoncommRing

/-!
# Non-Isothermal Single-Phase Porous Media Flow, CPR, and Thermal Schur Preconditioners

Formalization of the non-isothermal single-phase porous media flow model, two-stage Constrained
Pressure Residual (CPR) multiplicative preconditioning, block $LDU$ thermal Schur complement
preconditioners, continuum approximate thermal Schur operators, and SPE10 benchmark constitutive
laws from `arXiv:2401.08352` (*Automated solver selection for simulation of multiphysics processes
in porous media*):

1. **Continuum non-isothermal flow and energy conservation PDEs**: fluid and rock specific
   enthalpies `fluidEnthalpy` ($h = \rho c_v T$) and `rockEnthalpy` ($h_r = \rho_r c_r T$),
   porosity-weighted effective thermal conductivity `effectiveThermalCond`
   ($k_T = \phi k_{Tf} + (1 - \phi) k_{Tr}$) with endpoint, positivity, and convex-combination
   bounds, Fourier diffusive heat flux `fourierHeatFlux` ($\mathbf{q}_T = -k_T \nabla T$) with
   constant-shift invariance and Laplacian divergence identity, and the space-time conservation
   predicate `IsThermalPorousFlowSolution` with an explicit non-degenerate smooth two-dimensional
   solution witness `exists_nontrivial_thermalPorousFlowSolution_fin_two`.
2. **Constrained Pressure Residual (CPR) two-stage multiplicative preconditioner**: two-stage
   action `cprStep1`, `cprResidual`, `cprApply`, matrix representation `cprMatrix`, multiplicative
   left and right error factorizations, exactness when either stage is exact, and exact pressure
   residual elimination for the block pressure stage `cprPressureStage`.
3. **Thermal block $LDU$ inverse, Schur preconditioner variants, and continuum $\widetilde{S}_T$**:
   thermal Schur complement `thermalSchurComplement` ($S_T = A_{TT} - A_{Tp} A_{pp}^{-1} A_{pT}$),
   full, upper, and lower block Schur preconditioners `thermalSchurFull`, `thermalSchurUpper`, and
   `thermalSchurLower`, explicit `Matrix.fromBlocks` representations, exact two-sided inverse
   identity for `thermalSchurFull`, exact two-step Krylov nilpotency for both `thermalSchurUpper`
   and `thermalSchurLower`, the continuum approximate thermal Schur operator
   `approxThermalSchurOp` with elliptic diffusive and hyperbolic advective regime reductions, and
   the dimensionless `thermalPecletNumber`.
4. **SPE10 thermal benchmark constitutive laws and Peaceman well model**: Peaceman equivalent
   radius `peacemanEquivRadius`, productivity index `peacemanWellIndex`, and volumetric well rate
   `peacemanWellRate`, exponential compressible thermally expanding fluid density
   `expFluidDensity` with multiplicative shift law and exact pressure/temperature derivatives,
   Bennison power-law viscosity `bennisonViscosity` and water specialization
   `bennisonWaterViscosity` with strict positivity, exact derivative, and strict antitonicity on
   $(0, \infty)$, and SPE10 physical parameters with Peaceman grid admissibility.

## Main declarations

- `SolverSelection.fluidEnthalpy`, `SolverSelection.rockEnthalpy`,
  `SolverSelection.effectiveThermalCond`, `SolverSelection.effectiveThermalCond_pos`,
  `SolverSelection.min_le_effectiveThermalCond`, `SolverSelection.effectiveThermalCond_le_max`.
- `SolverSelection.fourierHeatFlux`, `SolverSelection.spatialDiv_fourierHeatFlux`,
  `SolverSelection.IsThermalPorousFlowSolution`,
  `SolverSelection.exists_nontrivial_thermalPorousFlowSolution_fin_two`.
- `SolverSelection.cprStep1`, `SolverSelection.cprResidual`, `SolverSelection.cprApply`,
  `SolverSelection.cprMatrix`, `SolverSelection.cprApply_eq_cprMatrix_mulVec`,
  `SolverSelection.one_sub_cprMatrix_mul`, `SolverSelection.one_sub_mul_cprMatrix`,
  `SolverSelection.cprMatrix_mul_eq_one_of_stage1`,
  `SolverSelection.cprMatrix_mul_eq_one_of_stage2`, `SolverSelection.cprPressureStage`,
  `SolverSelection.cprResidual_cprPressureStage_inl`,
  `SolverSelection.cprResidual_cprPressureStage_inr`.
- `SolverSelection.thermalSchurComplement`, `SolverSelection.thermalBlockJacobian_eq_ldu`,
  `SolverSelection.thermalSchurFull`, `SolverSelection.thermalSchurUpper`,
  `SolverSelection.thermalSchurLower`, `SolverSelection.thermalSchurUpper_eq_fromBlocks`,
  `SolverSelection.thermalSchurLower_eq_fromBlocks`,
  `SolverSelection.thermalBlockJacobian_mul_thermalSchurFull`,
  `SolverSelection.thermalSchurFull_mul_thermalBlockJacobian`,
  `SolverSelection.inv_thermalBlockJacobian_eq_thermalSchurFull`,
  `SolverSelection.sq_mul_thermalSchurUpper_sub_one`,
  `SolverSelection.sq_thermalSchurLower_mul_sub_one`.
- `SolverSelection.approxThermalSchurOp`,
  `SolverSelection.approxThermalSchurOp_diffusive`,
  `SolverSelection.approxThermalSchurOp_advective`,
  `SolverSelection.approxThermalSchurOp_advective_drift`,
  `SolverSelection.thermalPecletNumber`, `SolverSelection.thermalPecletNumber_pos`,
  `SolverSelection.thermalPecletNumber_strictMono_vel`,
  `SolverSelection.thermalPecletNumber_strictAnti_kT`.
- `SolverSelection.peacemanEquivRadius`, `SolverSelection.peacemanEquivRadius_pos`,
  `SolverSelection.peacemanWellIndex`, `SolverSelection.peacemanWellIndex_pos`,
  `SolverSelection.peacemanWellRate`, `SolverSelection.peacemanWellRate_pos_iff`,
  `SolverSelection.peacemanWellRate_swap`.
- `SolverSelection.expFluidDensity`, `SolverSelection.expFluidDensity_pos`,
  `SolverSelection.expFluidDensity_add_shift`,
  `SolverSelection.hasDerivAt_expFluidDensity_pressure`,
  `SolverSelection.hasDerivAt_expFluidDensity_temp`.
- `SolverSelection.bennisonViscosity`, `SolverSelection.bennisonWaterViscosity`,
  `SolverSelection.bennisonViscosity_pos`, `SolverSelection.bennisonWaterViscosity_pos`,
  `SolverSelection.hasDerivAt_bennisonViscosity`,
  `SolverSelection.strictAntiOn_bennisonWaterViscosity`.
- `SolverSelection.spe10RockDensity`, `SolverSelection.spe10RockHeatCap`,
  `SolverSelection.spe10RockThermalCond`, `SolverSelection.spe10FluidHeatCap`,
  `SolverSelection.spe10InitPressureMPa`, `SolverSelection.spe10InitTempK`,
  `SolverSelection.spe10InjTempK`, `SolverSelection.spe10WellHeight`,
  `SolverSelection.spe10WellRadius`, `SolverSelection.spe10WellRadius_lt_peacemanEquivRadius`,
  `SolverSelection.spe10_peacemanWellIndex_pos`.

## Source correspondence

- `3.1_physics_new.tex`:
  - , : `SolverSelection.fluidEnthalpy`,
    `SolverSelection.rockEnthalpy`, `SolverSelection.effectiveThermalCond`,
    `SolverSelection.effectiveThermalCond_pos`, `SolverSelection.min_le_effectiveThermalCond`,
    `SolverSelection.effectiveThermalCond_le_max`, `SolverSelection.fourierHeatFlux`,
    `SolverSelection.spatialDiv_fourierHeatFlux`, `SolverSelection.IsThermalPorousFlowSolution`,
    `SolverSelection.exists_nontrivial_thermalPorousFlowSolution_fin_two`.
  - , :
    `SolverSelection.cprStep1`, `SolverSelection.cprResidual`, `SolverSelection.cprApply`,
    `SolverSelection.cprMatrix`, `SolverSelection.cprApply_eq_cprMatrix_mulVec`,
    `SolverSelection.one_sub_cprMatrix_mul`, `SolverSelection.one_sub_mul_cprMatrix`,
    `SolverSelection.cprMatrix_mul_eq_one_of_stage1`,
    `SolverSelection.cprMatrix_mul_eq_one_of_stage2`, `SolverSelection.cprPressureStage`,
    `SolverSelection.cprResidual_cprPressureStage_inl`,
    `SolverSelection.cprResidual_cprPressureStage_inr`.
  - : `SolverSelection.thermalSchurComplement`,
    `SolverSelection.thermalBlockJacobian_eq_ldu`, `SolverSelection.thermalSchurFull`,
    `SolverSelection.thermalSchurUpper`, `SolverSelection.thermalSchurLower`,
    `SolverSelection.thermalSchurUpper_eq_fromBlocks`,
    `SolverSelection.thermalSchurLower_eq_fromBlocks`,
    `SolverSelection.thermalBlockJacobian_mul_thermalSchurFull`,
    `SolverSelection.thermalSchurFull_mul_thermalBlockJacobian`,
    `SolverSelection.inv_thermalBlockJacobian_eq_thermalSchurFull`,
    `SolverSelection.sq_mul_thermalSchurUpper_sub_one`,
    `SolverSelection.sq_thermalSchurLower_mul_sub_one`.
  - : `SolverSelection.approxThermalSchurOp`,
    `SolverSelection.approxThermalSchurOp_diffusive`,
    `SolverSelection.approxThermalSchurOp_advective`,
    `SolverSelection.approxThermalSchurOp_advective_drift`,
    `SolverSelection.thermalPecletNumber`, `SolverSelection.thermalPecletNumber_pos`,
    `SolverSelection.thermalPecletNumber_strictMono_vel`,
    `SolverSelection.thermalPecletNumber_strictAnti_kT`.
- `6_appendix.tex`:
  - : `SolverSelection.peacemanEquivRadius`,
    `SolverSelection.peacemanEquivRadius_pos`, `SolverSelection.peacemanWellIndex`,
    `SolverSelection.peacemanWellIndex_pos`, `SolverSelection.peacemanWellRate`,
    `SolverSelection.peacemanWellRate_pos_iff`, `SolverSelection.peacemanWellRate_swap`,
    `SolverSelection.expFluidDensity`, `SolverSelection.expFluidDensity_pos`,
    `SolverSelection.expFluidDensity_add_shift`,
    `SolverSelection.hasDerivAt_expFluidDensity_pressure`,
    `SolverSelection.hasDerivAt_expFluidDensity_temp`,
    `SolverSelection.bennisonViscosity`, `SolverSelection.bennisonWaterViscosity`,
    `SolverSelection.bennisonViscosity_pos`, `SolverSelection.bennisonWaterViscosity_pos`,
    `SolverSelection.hasDerivAt_bennisonViscosity`,
    `SolverSelection.strictAntiOn_bennisonWaterViscosity`,
    `SolverSelection.spe10RockDensity`, `SolverSelection.spe10RockHeatCap`,
    `SolverSelection.spe10RockThermalCond`, `SolverSelection.spe10FluidHeatCap`,
    `SolverSelection.spe10InitPressureMPa`, `SolverSelection.spe10InitTempK`,
    `SolverSelection.spe10InjTempK`, `SolverSelection.spe10WellHeight`,
    `SolverSelection.spe10WellRadius`, `SolverSelection.spe10WellRadius_lt_peacemanEquivRadius`,
    `SolverSelection.spe10_peacemanWellIndex_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SolverSelection

namespace TauCeti.PDE
export PaperLib.Analysis.PDE (partialDeriv spatialGrad spatialDiv)
end TauCeti.PDE

open InnerProductSpace Laplacian Matrix Set PaperLib.Analysis.PDE
open scoped Matrix RealInnerProductSpace

/-! ### 1. Continuum Non-Isothermal Single-Phase Flow and Energy Conservation PDEs -/

section ThermalContinuumPDE

/-- Specific enthalpy $h = \rho c_v T$ of the pore fluid from fluid density $\rho$, specific heat
capacity $c_v$, and temperature $T$. -/
def fluidEnthalpy (ρ cv temp : ℝ) : ℝ := ρ * cv * temp

/-- Definitional unfolding of `SolverSelection.fluidEnthalpy`. -/
theorem fluidEnthalpy_def (ρ cv temp : ℝ) : fluidEnthalpy ρ cv temp = ρ * cv * temp := rfl

@[simp, grind =]
theorem fluidEnthalpy_zero_temp (ρ cv : ℝ) : fluidEnthalpy ρ cv 0 = 0 := by
  rw [fluidEnthalpy_def, mul_zero]

@[simp, grind =]
theorem fluidEnthalpy_zero_density (cv temp : ℝ) : fluidEnthalpy 0 cv temp = 0 := by
  rw [fluidEnthalpy_def, zero_mul, zero_mul]

/-- Strict positivity of `fluidEnthalpy ρ cv temp` for positive density, heat capacity, and
temperature. -/
theorem fluidEnthalpy_pos {ρ cv temp : ℝ} (hρ : 0 < ρ) (hcv : 0 < cv) (htemp : 0 < temp) :
    0 < fluidEnthalpy ρ cv temp :=
  mul_pos (mul_pos hρ hcv) htemp

/-- Specific enthalpy $h_r = \rho_r c_r T$ of the porous rock matrix from rock density $\rho_r$,
specific heat capacity $c_r$, and temperature $T$. -/
def rockEnthalpy (ρr cr temp : ℝ) : ℝ := ρr * cr * temp

/-- Definitional unfolding of `SolverSelection.rockEnthalpy`. -/
theorem rockEnthalpy_def (ρr cr temp : ℝ) : rockEnthalpy ρr cr temp = ρr * cr * temp := rfl

@[simp, grind =]
theorem rockEnthalpy_zero_temp (ρr cr : ℝ) : rockEnthalpy ρr cr 0 = 0 := by
  rw [rockEnthalpy_def, mul_zero]

/-- Strict positivity of `rockEnthalpy ρr cr temp` for positive rock density, heat capacity, and
temperature. -/
theorem rockEnthalpy_pos {ρr cr temp : ℝ} (hρr : 0 < ρr) (hcr : 0 < cr) (htemp : 0 < temp) :
    0 < rockEnthalpy ρr cr temp :=
  mul_pos (mul_pos hρr hcr) htemp

/-- Porosity-weighted effective thermal conductivity $k_T = \phi k_{Tf} + (1 - \phi) k_{Tr}$ of a
fluid-saturated porous medium from porosity $\phi$, fluid thermal conductivity $k_{Tf}$, and rock
thermal conductivity $k_{Tr}$. -/
def effectiveThermalCond (φ kTf kTr : ℝ) : ℝ := φ * kTf + (1 - φ) * kTr

/-- Definitional unfolding of `SolverSelection.effectiveThermalCond`. -/
theorem effectiveThermalCond_def (φ kTf kTr : ℝ) :
    effectiveThermalCond φ kTf kTr = φ * kTf + (1 - φ) * kTr := rfl

@[simp, grind =]
theorem effectiveThermalCond_zero (kTf kTr : ℝ) : effectiveThermalCond 0 kTf kTr = kTr := by
  simp [effectiveThermalCond_def]

@[simp, grind =]
theorem effectiveThermalCond_one (kTf kTr : ℝ) : effectiveThermalCond 1 kTf kTr = kTf := by
  simp [effectiveThermalCond_def]

@[simp, grind =]
theorem effectiveThermalCond_self (φ kT : ℝ) : effectiveThermalCond φ kT kT = kT := by
  rw [effectiveThermalCond_def]
  ring

/-- Strict positivity of `effectiveThermalCond φ kTf kTr` for porosity $\phi \in [0, 1]$ and
positive phase thermal conductivities $k_{Tf}, k_{Tr} > 0$. -/
theorem effectiveThermalCond_pos {φ kTf kTr : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1)
    (hkTf : 0 < kTf) (hkTr : 0 < kTr) : 0 < effectiveThermalCond φ kTf kTr := by
  rcases eq_or_lt_of_le hφ₀ with rfl | hφ_pos
  · simpa using hkTr
  · rw [effectiveThermalCond_def]
    exact add_pos_of_pos_of_nonneg (mul_pos hφ_pos hkTf)
      (mul_nonneg (sub_nonneg.mpr hφ₁) hkTr.le)

/-- Lower convex-combination bound $\min(k_{Tf}, k_{Tr}) \le k_T$ for $\phi \in [0, 1]$. -/
theorem min_le_effectiveThermalCond {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) (kTf kTr : ℝ) :
    min kTf kTr ≤ effectiveThermalCond φ kTf kTr := by
  have h1 : φ * min kTf kTr ≤ φ * kTf := mul_le_mul_of_nonneg_left (min_le_left _ _) hφ₀
  have h2 : (1 - φ) * min kTf kTr ≤ (1 - φ) * kTr :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hφ₁)
  rw [effectiveThermalCond_def]
  linarith

/-- Upper convex-combination bound $k_T \le \max(k_{Tf}, k_{Tr})$ for $\phi \in [0, 1]$. -/
theorem effectiveThermalCond_le_max {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) (kTf kTr : ℝ) :
    effectiveThermalCond φ kTf kTr ≤ max kTf kTr := by
  have h1 : φ * kTf ≤ φ * max kTf kTr := mul_le_mul_of_nonneg_left (le_max_left _ _) hφ₀
  have h2 : (1 - φ) * kTr ≤ (1 - φ) * max kTf kTr :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hφ₁)
  rw [effectiveThermalCond_def]
  linarith

/-- Fourier diffusive heat flux $\mathbf{q}_T(x) = -k_T \nabla T(x)$ on $\mathbb{R}^d$. -/
noncomputable def fourierHeatFlux {d : ℕ} (kT : ℝ) (temp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -kT • TauCeti.PDE.spatialGrad temp x

/-- Definitional unfolding of `SolverSelection.fourierHeatFlux`. -/
theorem fourierHeatFlux_def {d : ℕ} (kT : ℝ) (temp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierHeatFlux kT temp x = -kT • TauCeti.PDE.spatialGrad temp x := rfl

@[simp, grind =]
theorem fourierHeatFlux_apply {d : ℕ} (kT : ℝ) (temp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fourierHeatFlux kT temp x i = -kT * TauCeti.PDE.partialDeriv i temp x := rfl

@[simp]
theorem fourierHeatFlux_const {d : ℕ} (kT T₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierHeatFlux kT (fun _ ↦ T₀) x = 0 := by
  ext i
  simp [fourierHeatFlux_apply, partialDeriv_const]

/-- Shifting temperature by an additive reference constant leaves `fourierHeatFlux` unchanged. -/
theorem fourierHeatFlux_add_const {d : ℕ} (kT T₀ : ℝ) {temp : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (htemp : DifferentiableAt ℝ temp x) :
    fourierHeatFlux kT (fun y ↦ temp y + T₀) x = fourierHeatFlux kT temp x := by
  ext i
  rw [fourierHeatFlux_apply, fourierHeatFlux_apply,
    partialDeriv_add i htemp (differentiableAt_const T₀), partialDeriv_const, add_zero]

/-- Pointwise divergence of the Fourier heat flux with constant conductivity $k_T$ equals
$-k_T \Delta T(x)$ for $C^2$ temperature fields. -/
theorem spatialDiv_fourierHeatFlux {d : ℕ} (kT : ℝ) {temp : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (htemp : ContDiffAt ℝ 2 temp x) :
    TauCeti.PDE.spatialDiv (fourierHeatFlux kT temp) x = -kT * Δ temp x := by
  have hgrad_diff : ∀ i : Fin d, DifferentiableAt ℝ (partialDeriv i temp) x := fun i ↦
    (htemp.partialDeriv (m := 1) (by norm_num) i).differentiableAt (by norm_num)
  rw [spatialDiv_apply, ← spatialDiv_spatialGrad htemp, spatialDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ fourierHeatFlux kT temp y i) =
      fun y ↦ (-kT) • partialDeriv i temp y := by
    funext y
    simp only [fourierHeatFlux_apply, smul_eq_mul, neg_mul]
  rw [hfun, partialDeriv_const_smul i (-kT) (hgrad_diff i), smul_eq_mul]
  rfl

/-- Classical space-time solution predicate on $\Omega \times [0, t_{\mathrm{end}}]$ for the
coupled single-phase non-isothermal porous media mass and energy conservation equations
$$\phi \partial_t \rho + \nabla \cdot (\rho \mathbf{q}) = f, \qquad
  \phi \partial_t h + (1 - \phi) \partial_t h_r + \nabla \cdot (h \mathbf{q})
  + \nabla \cdot \mathbf{q}_T = f_T,$$
with explicit temporal and spatial differentiability guards at every point of
$\Omega \times [0, t_{\mathrm{end}}]$. -/
def IsThermalPorousFlowSolution {d : ℕ} (φ cv ρr cr kT tEnd : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ temp : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f fT : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 tEnd, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧
    DifferentiableAt ℝ (fun s ↦ temp s x) t ∧
    DifferentiableAt ℝ (ρ t) x ∧
    DifferentiableAt ℝ (temp t) x ∧
    DifferentiableAt ℝ (q t) x ∧
    DifferentiableAt ℝ (fourierHeatFlux kT (temp t)) x ∧
    φ * deriv (fun s ↦ ρ s x) t +
      TauCeti.PDE.spatialDiv (fun y ↦ ρ t y • q t y) x = f t x ∧
    φ * deriv (fun s ↦ fluidEnthalpy (ρ s x) cv (temp s x)) t +
      (1 - φ) * deriv (fun s ↦ rockEnthalpy ρr cr (temp s x)) t +
      TauCeti.PDE.spatialDiv (fun y ↦ fluidEnthalpy (ρ t y) cv (temp t y) • q t y) x +
      TauCeti.PDE.spatialDiv (fourierHeatFlux kT (temp t)) x = fT t x

@[simp, grind =]
theorem isThermalPorousFlowSolution_iff {d : ℕ} {φ cv ρr cr kT tEnd : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ temp : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f fT : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsThermalPorousFlowSolution φ cv ρr cr kT tEnd Ω ρ temp q f fT ↔
      ∀ t ∈ Set.Icc 0 tEnd, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧
        DifferentiableAt ℝ (fun s ↦ temp s x) t ∧
        DifferentiableAt ℝ (ρ t) x ∧
        DifferentiableAt ℝ (temp t) x ∧
        DifferentiableAt ℝ (q t) x ∧
        DifferentiableAt ℝ (fourierHeatFlux kT (temp t)) x ∧
        φ * deriv (fun s ↦ ρ s x) t +
          TauCeti.PDE.spatialDiv (fun y ↦ ρ t y • q t y) x = f t x ∧
        φ * deriv (fun s ↦ fluidEnthalpy (ρ s x) cv (temp s x)) t +
          (1 - φ) * deriv (fun s ↦ rockEnthalpy ρr cr (temp s x)) t +
          TauCeti.PDE.spatialDiv (fun y ↦ fluidEnthalpy (ρ t y) cv (temp t y) • q t y) x +
          TauCeti.PDE.spatialDiv (fourierHeatFlux kT (temp t)) x = fT t x :=
  Iff.rfl

/-- Pointwise mass conservation equation extracted from `IsThermalPorousFlowSolution`. -/
theorem IsThermalPorousFlowSolution.mass_conservation {d : ℕ} {φ cv ρr cr kT tEnd : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ temp : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f fT : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsThermalPorousFlowSolution φ cv ρr cr kT tEnd Ω ρ temp q f fT)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    φ * deriv (fun s ↦ ρ s x) t +
      TauCeti.PDE.spatialDiv (fun y ↦ ρ t y • q t y) x = f t x :=
  (hsol t ht x hx).2.2.2.2.2.2.1

/-- Pointwise energy conservation equation extracted from `IsThermalPorousFlowSolution`. -/
theorem IsThermalPorousFlowSolution.energy_conservation {d : ℕ} {φ cv ρr cr kT tEnd : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ temp : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f fT : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsThermalPorousFlowSolution φ cv ρr cr kT tEnd Ω ρ temp q f fT)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    φ * deriv (fun s ↦ fluidEnthalpy (ρ s x) cv (temp s x)) t +
      (1 - φ) * deriv (fun s ↦ rockEnthalpy ρr cr (temp s x)) t +
      TauCeti.PDE.spatialDiv (fun y ↦ fluidEnthalpy (ρ t y) cv (temp t y) • q t y) x +
      TauCeti.PDE.spatialDiv (fourierHeatFlux kT (temp t)) x = fT t x :=
  (hsol t ht x hx).2.2.2.2.2.2.2

private lemma partialDeriv_coord {d : ℕ} (i k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x = if i = k then 1 else 0 := by
  have hclm : (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) =
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := rfl
  rw [hclm, partialDeriv_clm]
  simp [eq_comm]

private lemma differentiableAt_coord {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt

private lemma differentiableAt_coord_sq {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y k) ^ 2) x := by
  have hsq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y k) ^ 2) = fun y ↦ y k * y k := by
    funext y; ring
  rw [hsq]
  exact (differentiableAt_coord k x).mul (differentiableAt_coord k x)

private lemma partialDeriv_const_add_coord_sq (c : ℝ) (i : Fin 2)
    (y : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (fun z : EuclideanSpace ℝ (Fin 2) ↦ c + (z 1) ^ 2) y =
      if i = 1 then 2 * y 1 else 0 := by
  have h1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) y :=
    differentiableAt_coord 1 y
  have hsq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2) = fun z ↦ z 1 * z 1 := by
    funext z; ring
  rw [partialDeriv_add i (differentiableAt_const c) (differentiableAt_coord_sq 1 y),
    partialDeriv_const, zero_add, hsq, partialDeriv_fun_mul i h1 h1, partialDeriv_coord]
  split_ifs <;> ring

/-- Non-degenerate smooth two-dimensional witness for `IsThermalPorousFlowSolution` on the open
unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ over $[0, 1]$, with physically positive porous
parameters ($0 < \phi < 1$, $k_T, c_v, \rho_r, c_r > 0$), strictly positive spatially non-constant
temperature and fluid density fields, and non-vanishing advective and diffusive heat fluxes. -/
theorem exists_nontrivial_thermalPorousFlowSolution_fin_two :
    ∃ (φ cv ρr cr kT tEnd : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ temp : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (q : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f fT : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < φ ∧ φ < 1 ∧ 0 < kT ∧ 0 < cv ∧ 0 < ρr ∧ 0 < cr ∧ 0 < tEnd ∧
      IsOpen Ω ∧ Ω.Nonempty ∧
      IsThermalPorousFlowSolution φ cv ρr cr kT tEnd Ω ρ temp q f fT ∧
      (∀ t ∈ Set.Icc 0 tEnd, ∀ x ∈ Ω, 0 < ρ t x ∧ 0 < temp t x) ∧
      (∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, temp 0 x₁ ≠ temp 0 x₂ ∧ ρ 0 x₁ ≠ ρ 0 x₂) ∧
      (∃ x ∈ Ω, q 0 x ≠ 0 ∧ fourierHeatFlux kT (temp 0) x ≠ 0) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ 2 + t + x 0
  let temp : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ 300 + t + (x 1) ^ 2
  let q : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ EuclideanSpace.single 0 1
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 3 / 2
  let fT : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t x ↦ (3 / 2) * temp t x + (1 / 2) * ρ t x - 1
  refine ⟨1 / 2, 1, 2, 1, 1, 1, Ω, ρ, temp, q, f, fT,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Metric.isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_, ?_, ?_, ?_⟩
  · intro t _ x _
    have hx0_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
      differentiableAt_coord 0 x
    have hx1_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
      differentiableAt_coord 1 x
    have hρt : DifferentiableAt ℝ (fun s ↦ ρ s x) t :=
      ((differentiableAt_const (2 : ℝ)).add differentiableAt_id).add (differentiableAt_const (x 0))
    have hTt : DifferentiableAt ℝ (fun s ↦ temp s x) t :=
      ((differentiableAt_const (300 : ℝ)).add differentiableAt_id).add
        (differentiableAt_const ((x 1) ^ 2))
    have hρx : DifferentiableAt ℝ (ρ t) x :=
      (differentiableAt_const (2 + t)).add hx0_diff
    have hTx : DifferentiableAt ℝ (temp t) x :=
      (differentiableAt_const (300 + t)).add (differentiableAt_coord_sq 1 x)
    have hqx : DifferentiableAt ℝ (q t) x := differentiableAt_const _
    have hpT0 : ∀ y : EuclideanSpace ℝ (Fin 2), partialDeriv 0 (temp t) y = 0 := fun y ↦ by
      simpa using partialDeriv_const_add_coord_sq (300 + t) 0 y
    have hpT1 : ∀ y : EuclideanSpace ℝ (Fin 2), partialDeriv 1 (temp t) y = 2 * y 1 := fun y ↦ by
      simpa using partialDeriv_const_add_coord_sq (300 + t) 1 y
    have hflux_eq : fourierHeatFlux 1 (temp t) =
        fun y ↦ (-2 * y 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext y i
      fin_cases i
      · simp [fourierHeatFlux_apply, hpT0]
      · simp [fourierHeatFlux_apply, hpT1]
    have hfx : DifferentiableAt ℝ (fourierHeatFlux 1 (temp t)) x := by
      rw [hflux_eq]
      exact ((differentiableAt_const (-2 : ℝ)).mul hx1_diff).smul (differentiableAt_const _)
    have hdρ : HasDerivAt (fun s ↦ ρ s x) 1 t :=
      ((hasDerivAt_id' t).const_add 2).add_const (x 0)
    have hdT : HasDerivAt (fun s ↦ temp s x) 1 t :=
      ((hasDerivAt_id' t).const_add 300).add_const ((x 1) ^ 2)
    refine ⟨hρt, hTt, hρx, hTx, hqx, hfx, ?_, ?_⟩
    · have hdiv_mass : spatialDiv (fun y ↦ ρ t y • q t y) x = 1 := by
        rw [spatialDiv_apply, Fin.sum_univ_two]
        have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (ρ t y • q t y) 0) = ρ t := by
          funext y; simp [q]
        have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (ρ t y • q t y) 1) = fun _ ↦ 0 := by
          funext y; simp [q]
        rw [h0, h1, partialDeriv_const, show ρ t = fun y ↦ (2 + t) + y 0 from rfl,
          partialDeriv_add 0 (differentiableAt_const _) hx0_diff,
          partialDeriv_const, partialDeriv_coord]
        simp
      rw [hdρ.deriv, hdiv_mass]
      norm_num [f]
    · have hdh : HasDerivAt (fun s ↦ fluidEnthalpy (ρ s x) 1 (temp s x))
          (1 * temp t x + ρ t x * 1) t := by
        have hfn : (fun s ↦ fluidEnthalpy (ρ s x) 1 (temp s x)) = fun s ↦ ρ s x * temp s x := by
          funext s; simp [fluidEnthalpy_def]
        rw [hfn]
        exact hdρ.mul hdT
      have hdhr : HasDerivAt (fun s ↦ rockEnthalpy 2 1 (temp s x)) (2 * 1) t := by
        have hfn : (fun s ↦ rockEnthalpy 2 1 (temp s x)) = fun s ↦ 2 * temp s x := by
          funext s; simp [rockEnthalpy_def]
        rw [hfn]
        exact hdT.const_mul 2
      have hdiv_adv :
          spatialDiv (fun y ↦ fluidEnthalpy (ρ t y) 1 (temp t y) • q t y) x = temp t x := by
        rw [spatialDiv_apply, Fin.sum_univ_two]
        have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (fluidEnthalpy (ρ t y) 1 (temp t y) • q t y) 0) = fun y ↦ ρ t y * temp t y := by
          funext y; simp [fluidEnthalpy_def, q]
        have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (fluidEnthalpy (ρ t y) 1 (temp t y) • q t y) 1) = fun _ ↦ 0 := by
          funext y; simp [fluidEnthalpy_def, q]
        rw [h0, h1, partialDeriv_const, partialDeriv_fun_mul 0 hρx hTx, hpT0 x,
          show ρ t = fun y ↦ (2 + t) + y 0 from rfl,
          partialDeriv_add 0 (differentiableAt_const _) hx0_diff,
          partialDeriv_const, partialDeriv_coord]
        simp
      have hdiv_diff : spatialDiv (fourierHeatFlux 1 (temp t)) x = -2 := by
        rw [spatialDiv_apply, Fin.sum_univ_two]
        have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fourierHeatFlux 1 (temp t) y 0) =
            fun _ ↦ 0 := by
          funext y; simp [fourierHeatFlux_apply, hpT0]
        have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fourierHeatFlux 1 (temp t) y 1) =
            fun y ↦ (-2 : ℝ) • y 1 := by
          funext y; simp [fourierHeatFlux_apply, hpT1]
        rw [h0, h1, partialDeriv_const, partialDeriv_const_smul 1 (-2) hx1_diff,
          partialDeriv_coord]
        simp
      rw [hdh.deriv, hdhr.deriv, hdiv_adv, hdiv_diff]
      simp only [fT]
      ring
  · intro t ht x hx
    have hnorm : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    have hx0_abs : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have hx0_gt : -1 < x 0 := (abs_lt.mp (lt_of_le_of_lt hx0_abs hnorm)).1
    refine ⟨by dsimp [ρ]; linarith [ht.1], ?_⟩
    dsimp [temp]
    nlinarith [ht.1, sq_nonneg (x 1)]
  · let x₂ : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    have hx₂_mem : x₂ ∈ Ω := by
      simp only [Ω, Metric.mem_ball, dist_zero_right]
      have hsq : ‖x₂‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [x₂]
        norm_num
      nlinarith [norm_nonneg x₂]
    refine ⟨0, Metric.mem_ball_self zero_lt_one, x₂, hx₂_mem, ?_, ?_⟩
    · simp [temp, x₂]
    · simp [ρ, x₂]
  · let x₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 1 1
    have hx₁_mem : x₁ ∈ Ω := by
      simp only [Ω, Metric.mem_ball, dist_zero_right]
      have hsq : ‖x₁‖ ^ 2 = 1 / 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [x₁]
        norm_num
      nlinarith [norm_nonneg x₁]
    refine ⟨x₁, hx₁_mem, ?_, ?_⟩
    · intro hq0
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hq0
      simp [q] at h
    · intro hf0
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hf0
      have hp1 : partialDeriv 1 (temp 0) x₁ = 2 * x₁ 1 := by
        rw [show temp 0 = fun z ↦ (300 + 0) + (z 1) ^ 2 from rfl,
          partialDeriv_const_add_coord_sq]
        simp
      rw [fourierHeatFlux_apply, hp1] at h
      simp [x₁] at h

end ThermalContinuumPDE

/-! ### 2. Constrained Pressure Residual (CPR) Two-Stage Multiplicative Preconditioner -/

section CPRVectorAction

variable {N R : Type*} [Fintype N] [CommRing R]

/-- First CPR preconditioning stage $x_1 = M_1^{-1} b$. -/
def cprStep1 (M₁Inv : Matrix N N R) (b : N → R) : N → R := M₁Inv *ᵥ b

/-- Definitional unfolding of `SolverSelection.cprStep1`. -/
theorem cprStep1_def (M₁Inv : Matrix N N R) (b : N → R) : cprStep1 M₁Inv b = M₁Inv *ᵥ b := rfl

@[simp, grind =]
theorem cprStep1_zero (M₁Inv : Matrix N N R) : cprStep1 M₁Inv 0 = 0 :=
  Matrix.mulVec_zero M₁Inv

/-- Intermediate residual $b_1 = b - J x_1 = b - J M_1^{-1} b$ after the first CPR stage. -/
def cprResidual (J M₁Inv : Matrix N N R) (b : N → R) : N → R :=
  b - J *ᵥ cprStep1 M₁Inv b

/-- Definitional unfolding of `SolverSelection.cprResidual`. -/
theorem cprResidual_def (J M₁Inv : Matrix N N R) (b : N → R) :
    cprResidual J M₁Inv b = b - J *ᵥ cprStep1 M₁Inv b := rfl

@[simp, grind =]
theorem cprResidual_zero (J M₁Inv : Matrix N N R) : cprResidual J M₁Inv 0 = 0 := by
  simp [cprResidual_def]

/-- Full two-stage CPR preconditioned vector $x = M_2^{-1} b_1 + x_1$. -/
def cprApply (J M₁Inv M₂Inv : Matrix N N R) (b : N → R) : N → R :=
  M₂Inv *ᵥ cprResidual J M₁Inv b + cprStep1 M₁Inv b

/-- Definitional unfolding of `SolverSelection.cprApply`. -/
theorem cprApply_def (J M₁Inv M₂Inv : Matrix N N R) (b : N → R) :
    cprApply J M₁Inv M₂Inv b = M₂Inv *ᵥ cprResidual J M₁Inv b + cprStep1 M₁Inv b := rfl

@[simp, grind =]
theorem cprApply_zero (J M₁Inv M₂Inv : Matrix N N R) : cprApply J M₁Inv M₂Inv 0 = 0 := by
  simp [cprApply_def]

end CPRVectorAction

section CPRMatrixIdentities

variable {N R : Type*} [Fintype N] [DecidableEq N] [CommRing R]

/-- Matrix representation $M_{\mathrm{CPR}}^{-1} = M_1^{-1} + M_2^{-1} (I - J M_1^{-1})$ of the
two-stage multiplicative CPR preconditioner. -/
def cprMatrix (J M₁Inv M₂Inv : Matrix N N R) : Matrix N N R :=
  M₁Inv + M₂Inv * (1 - J * M₁Inv)

/-- Definitional unfolding of `SolverSelection.cprMatrix`. -/
theorem cprMatrix_def (J M₁Inv M₂Inv : Matrix N N R) :
    cprMatrix J M₁Inv M₂Inv = M₁Inv + M₂Inv * (1 - J * M₁Inv) := rfl

/-- The two-stage CPR vector algorithm coincides with matrix-vector multiplication by
`cprMatrix J M₁Inv M₂Inv`. -/
theorem cprApply_eq_cprMatrix_mulVec (J M₁Inv M₂Inv : Matrix N N R) (b : N → R) :
    cprApply J M₁Inv M₂Inv b = cprMatrix J M₁Inv M₂Inv *ᵥ b := by
  rw [cprApply_def, cprResidual_def, cprStep1_def, cprMatrix_def, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, add_comm]

/-- Left multiplicative error factorization for the two-stage CPR preconditioner:
$I - M_{\mathrm{CPR}}^{-1} J = (I - M_2^{-1} J) (I - M_1^{-1} J)$. -/
theorem one_sub_cprMatrix_mul (J M₁Inv M₂Inv : Matrix N N R) :
    1 - cprMatrix J M₁Inv M₂Inv * J = (1 - M₂Inv * J) * (1 - M₁Inv * J) := by
  rw [cprMatrix_def]
  noncomm_ring

/-- Right multiplicative error factorization for the two-stage CPR preconditioner:
$I - J M_{\mathrm{CPR}}^{-1} = (I - J M_2^{-1}) (I - J M_1^{-1})$. -/
theorem one_sub_mul_cprMatrix (J M₁Inv M₂Inv : Matrix N N R) :
    1 - J * cprMatrix J M₁Inv M₂Inv = (1 - J * M₂Inv) * (1 - J * M₁Inv) := by
  rw [cprMatrix_def]
  noncomm_ring

/-- If the first stage is an exact left inverse of $J$ ($M_1^{-1} J = I$), then the two-stage CPR
preconditioner is an exact left inverse of $J$ for any second stage $M_2^{-1}$. -/
theorem cprMatrix_mul_eq_one_of_stage1 (J : Matrix N N R) {M₁Inv : Matrix N N R}
    (M₂Inv : Matrix N N R) (h₁ : M₁Inv * J = 1) :
    cprMatrix J M₁Inv M₂Inv * J = 1 := by
  have herr := one_sub_cprMatrix_mul J M₁Inv M₂Inv
  rw [h₁, sub_self, mul_zero, sub_eq_zero] at herr
  exact herr.symm

/-- If the second stage is an exact left inverse of $J$ ($M_2^{-1} J = I$), then the two-stage CPR
preconditioner is an exact left inverse of $J$ for any first stage $M_1^{-1}$. -/
theorem cprMatrix_mul_eq_one_of_stage2 (J M₁Inv : Matrix N N R) {M₂Inv : Matrix N N R}
    (h₂ : M₂Inv * J = 1) :
    cprMatrix J M₁Inv M₂Inv * J = 1 := by
  have herr := one_sub_cprMatrix_mul J M₁Inv M₂Inv
  rw [h₂, sub_self, zero_mul, sub_eq_zero] at herr
  exact herr.symm

end CPRMatrixIdentities

section CPRPressureStage

/-- First-stage CPR pressure block operator $\mathrm{diag}(A_{pp}^{-1}, 0)$ on the coupled
pressure-temperature index type $\mathrm{mp} \oplus \mathrm{mT}$. -/
noncomputable def cprPressureStage {mp mT R : Type*} [Fintype mp] [DecidableEq mp] [CommRing R]
    (App : Matrix mp mp R) : Matrix (mp ⊕ mT) (mp ⊕ mT) R :=
  Matrix.fromBlocks App⁻¹ 0 0 0

/-- Definitional unfolding of `SolverSelection.cprPressureStage`. -/
theorem cprPressureStage_def {mp mT R : Type*} [Fintype mp] [DecidableEq mp] [CommRing R]
    (App : Matrix mp mp R) :
    (cprPressureStage App : Matrix (mp ⊕ mT) (mp ⊕ mT) R) = Matrix.fromBlocks App⁻¹ 0 0 0 := rfl

@[simp, grind =]
theorem cprStep1_cprPressureStage_inl {mp mT R : Type*} [Fintype mp] [Fintype mT]
    [DecidableEq mp] [CommRing R] (App : Matrix mp mp R) (b : mp ⊕ mT → R) :
    cprStep1 (cprPressureStage App) b ∘ Sum.inl = App⁻¹ *ᵥ (b ∘ Sum.inl) := by
  have hb : b = Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr) := by
    funext x; cases x <;> rfl
  conv_lhs => rw [cprStep1_def, cprPressureStage_def, hb, Matrix.fromBlocks_mulVec]
  simp

@[simp, grind =]
theorem cprStep1_cprPressureStage_inr {mp mT R : Type*} [Fintype mp] [Fintype mT]
    [DecidableEq mp] [CommRing R] (App : Matrix mp mp R) (b : mp ⊕ mT → R) :
    cprStep1 (cprPressureStage App) b ∘ Sum.inr = 0 := by
  have hb : b = Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr) := by
    funext x; cases x <;> rfl
  conv_lhs => rw [cprStep1_def, cprPressureStage_def, hb, Matrix.fromBlocks_mulVec]
  simp

/-- Exact pressure-residual elimination: when the pressure block $A_{pp}$ is invertible and the
first CPR stage uses the exact pressure inverse `cprPressureStage App`, the pressure component of
the intermediate residual vanishes identically. -/
theorem cprResidual_cprPressureStage_inl {mp mT R : Type*} [Fintype mp] [Fintype mT]
    [DecidableEq mp] [CommRing R] {App : Matrix mp mp R} (hApp : IsUnit App)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) (ATT : Matrix mT mT R) (b : mp ⊕ mT → R) :
    cprResidual (Matrix.fromBlocks App ApT ATp ATT) (cprPressureStage App) b ∘ Sum.inl = 0 := by
  have hdet : IsUnit App.det := (Matrix.isUnit_iff_isUnit_det App).mp hApp
  let x₁ := cprStep1 (cprPressureStage App) b
  have hx₁ : x₁ = Sum.elim (App⁻¹ *ᵥ (b ∘ Sum.inl)) 0 := by
    funext k
    rcases k with i | j
    · exact congrFun (cprStep1_cprPressureStage_inl App b) i
    · exact congrFun (cprStep1_cprPressureStage_inr App b) j
  change (b - Matrix.fromBlocks App ApT ATp ATT *ᵥ x₁) ∘ Sum.inl = 0
  rw [hx₁, Matrix.fromBlocks_mulVec]
  ext i
  simp only [Function.comp_apply, Pi.sub_apply, Sum.elim_inl, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv App hdet, Matrix.one_mulVec, sub_self, Pi.zero_apply]

/-- After exact first-stage pressure inversion via `cprPressureStage App`, the temperature
component of the intermediate CPR residual equals $b_T - A_{Tp} A_{pp}^{-1} b_p$. -/
theorem cprResidual_cprPressureStage_inr {mp mT R : Type*} [Fintype mp] [Fintype mT]
    [DecidableEq mp] [CommRing R] (App : Matrix mp mp R)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) (ATT : Matrix mT mT R) (b : mp ⊕ mT → R) :
    cprResidual (Matrix.fromBlocks App ApT ATp ATT) (cprPressureStage App) b ∘ Sum.inr =
      (b ∘ Sum.inr) - (ATp * App⁻¹) *ᵥ (b ∘ Sum.inl) := by
  let x₁ := cprStep1 (cprPressureStage App) b
  have hx₁ : x₁ = Sum.elim (App⁻¹ *ᵥ (b ∘ Sum.inl)) 0 := by
    funext k
    rcases k with i | j
    · exact congrFun (cprStep1_cprPressureStage_inl App b) i
    · exact congrFun (cprStep1_cprPressureStage_inr App b) j
  change (b - Matrix.fromBlocks App ApT ATp ATT *ᵥ x₁) ∘ Sum.inr = _
  rw [hx₁, Matrix.fromBlocks_mulVec]
  ext j
  simp [Matrix.mulVec_mulVec]

end CPRPressureStage

/-! ### 3. Thermal Block $LDU$ Inverse, Three Schur Preconditioner Variants & Continuum Schur -/

section ThermalBlockSchur

/-- Thermal Schur complement $S_T = A_{TT} - A_{Tp} A_{pp}^{-1} A_{pT}$ eliminating the pressure
block $A_{pp}$ from the coupled pressure-temperature Jacobian. -/
noncomputable def thermalSchurComplement {mp mT R : Type*} [Fintype mp] [DecidableEq mp]
    [CommRing R] (App : Matrix mp mp R) (ApT : Matrix mp mT R) (ATp : Matrix mT mp R)
    (ATT : Matrix mT mT R) : Matrix mT mT R :=
  ATT - ATp * App⁻¹ * ApT

/-- Definitional unfolding of `SolverSelection.thermalSchurComplement`. -/
theorem thermalSchurComplement_def {mp mT R : Type*} [Fintype mp] [DecidableEq mp] [CommRing R]
    (App : Matrix mp mp R) (ApT : Matrix mp mT R) (ATp : Matrix mT mp R)
    (ATT : Matrix mT mT R) :
    thermalSchurComplement App ApT ATp ATT = ATT - ATp * App⁻¹ * ApT := rfl

section BlockPreconditioners

variable {mp mT R : Type*} [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT] [CommRing R]

/-- Block $LDU$ factorization of the coupled pressure-temperature Jacobian when $A_{pp}$ is
invertible:
$$J = \begin{bmatrix} I & 0 \\ A_{Tp} A_{pp}^{-1} & I \end{bmatrix}
      \begin{bmatrix} A_{pp} & 0 \\ 0 & S_T \end{bmatrix}
      \begin{bmatrix} I & A_{pp}^{-1} A_{pT} \\ 0 & I \end{bmatrix}.$$ -/
theorem thermalBlockJacobian_eq_ldu {App : Matrix mp mp R} (hApp : IsUnit App)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) (ATT : Matrix mT mT R) :
    Matrix.fromBlocks App ApT ATp ATT =
      Matrix.fromBlocks 1 0 (ATp * App⁻¹) 1 *
        Matrix.fromBlocks App 0 0 (thermalSchurComplement App ApT ATp ATT) *
        Matrix.fromBlocks 1 (App⁻¹ * ApT) 0 1 := by
  have hdet : IsUnit App.det := (Matrix.isUnit_iff_isUnit_det App).mp hApp
  have hcancel1 : ATp * App⁻¹ * App = ATp := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul App hdet, Matrix.mul_one]
  have hcancel2 : App * (App⁻¹ * ApT) = ApT := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv App hdet, Matrix.one_mul]
  rw [thermalSchurComplement_def]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one, hcancel1, hcancel2, Matrix.mul_assoc, add_sub_cancel]

/-- Full three-factor block Schur preconditioner approximating $J^{-1} = U^{-1} D^{-1} L^{-1}$
with approximate pressure and Schur block inverses $P_{pp}$ and $P_{S_T}$. -/
def thermalSchurFull (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) : Matrix (mp ⊕ mT) (mp ⊕ mT) R :=
  Matrix.fromBlocks 1 (-(Ppp * ApT)) 0 1 *
    Matrix.fromBlocks Ppp 0 0 PST *
    Matrix.fromBlocks 1 0 (-(ATp * Ppp)) 1

/-- Definitional unfolding of `SolverSelection.thermalSchurFull`. -/
theorem thermalSchurFull_def (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) :
    thermalSchurFull Ppp PST ApT ATp =
      Matrix.fromBlocks 1 (-(Ppp * ApT)) 0 1 *
        Matrix.fromBlocks Ppp 0 0 PST *
        Matrix.fromBlocks 1 0 (-(ATp * Ppp)) 1 := rfl

/-- Upper block-triangular Schur preconditioner $U^{-1} D^{-1}$ retaining the first two factors of
the block inverse decomposition. -/
def thermalSchurUpper (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) : Matrix (mp ⊕ mT) (mp ⊕ mT) R :=
  Matrix.fromBlocks 1 (-(Ppp * ApT)) 0 1 * Matrix.fromBlocks Ppp 0 0 PST

/-- Definitional unfolding of `SolverSelection.thermalSchurUpper`. -/
theorem thermalSchurUpper_def (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) :
    thermalSchurUpper Ppp PST ApT =
      Matrix.fromBlocks 1 (-(Ppp * ApT)) 0 1 * Matrix.fromBlocks Ppp 0 0 PST := rfl

/-- Lower block-triangular Schur preconditioner $D^{-1} L^{-1}$ retaining the last two factors of
the block inverse decomposition. -/
def thermalSchurLower (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ATp : Matrix mT mp R) : Matrix (mp ⊕ mT) (mp ⊕ mT) R :=
  Matrix.fromBlocks Ppp 0 0 PST * Matrix.fromBlocks 1 0 (-(ATp * Ppp)) 1

/-- Definitional unfolding of `SolverSelection.thermalSchurLower`. -/
theorem thermalSchurLower_def (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ATp : Matrix mT mp R) :
    thermalSchurLower Ppp PST ATp =
      Matrix.fromBlocks Ppp 0 0 PST * Matrix.fromBlocks 1 0 (-(ATp * Ppp)) 1 := rfl

/-- Explicit `Matrix.fromBlocks` formula for the upper block-triangular Schur preconditioner. -/
theorem thermalSchurUpper_eq_fromBlocks (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) :
    thermalSchurUpper Ppp PST ApT = Matrix.fromBlocks Ppp (-(Ppp * ApT * PST)) 0 PST := by
  rw [thermalSchurUpper_def, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Explicit `Matrix.fromBlocks` formula for the lower block-triangular Schur preconditioner. -/
theorem thermalSchurLower_eq_fromBlocks (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ATp : Matrix mT mp R) :
    thermalSchurLower Ppp PST ATp = Matrix.fromBlocks Ppp 0 (-(PST * ATp * Ppp)) PST := by
  rw [thermalSchurLower_def, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Explicit `Matrix.fromBlocks` formula for the full three-factor Schur preconditioner. -/
theorem thermalSchurFull_eq_fromBlocks (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) :
    thermalSchurFull Ppp PST ApT ATp =
      Matrix.fromBlocks (Ppp + Ppp * ApT * PST * ATp * Ppp)
        (-(Ppp * ApT * PST)) (-(PST * ATp * Ppp)) PST := by
  rw [thermalSchurFull_def, ← thermalSchurUpper_def, thermalSchurUpper_eq_fromBlocks,
    Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

private lemma unit_upper_mul_neg (X : Matrix mp mT R) :
    (Matrix.fromBlocks 1 X 0 1 : Matrix (mp ⊕ mT) (mp ⊕ mT) R) *
      Matrix.fromBlocks 1 (-X) 0 1 = 1 := by
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private lemma unit_neg_mul_upper (X : Matrix mp mT R) :
    (Matrix.fromBlocks 1 (-X) 0 1 : Matrix (mp ⊕ mT) (mp ⊕ mT) R) *
      Matrix.fromBlocks 1 X 0 1 = 1 := by
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private lemma unit_lower_mul_neg (Y : Matrix mT mp R) :
    (Matrix.fromBlocks 1 0 Y 1 : Matrix (mp ⊕ mT) (mp ⊕ mT) R) *
      Matrix.fromBlocks 1 0 (-Y) 1 = 1 := by
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private lemma unit_neg_mul_lower (Y : Matrix mT mp R) :
    (Matrix.fromBlocks 1 0 (-Y) 1 : Matrix (mp ⊕ mT) (mp ⊕ mT) R) *
      Matrix.fromBlocks 1 0 Y 1 = 1 := by
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private lemma block_diag_mul_inv {A : Matrix mp mp R} {S : Matrix mT mT R}
    (hA : IsUnit A) (hS : IsUnit S) :
    Matrix.fromBlocks A 0 0 S * Matrix.fromBlocks A⁻¹ 0 0 S⁻¹ = 1 := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  simp [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv A hAdet,
    Matrix.mul_nonsing_inv S hSdet, Matrix.fromBlocks_one]

private lemma block_inv_mul_diag {A : Matrix mp mp R} {S : Matrix mT mT R}
    (hA : IsUnit A) (hS : IsUnit S) :
    Matrix.fromBlocks A⁻¹ 0 0 S⁻¹ * Matrix.fromBlocks A 0 0 S = 1 := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  simp [Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul A hAdet,
    Matrix.nonsing_inv_mul S hSdet, Matrix.fromBlocks_one]

private lemma mul_thermalSchurUpper_exact {App : Matrix mp mp R}
    {ApT : Matrix mp mT R} {ATp : Matrix mT mp R} {ATT : Matrix mT mT R}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT)) :
    Matrix.fromBlocks App ApT ATp ATT *
      thermalSchurUpper App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT =
      Matrix.fromBlocks 1 0 (ATp * App⁻¹) 1 := by
  let S := thermalSchurComplement App ApT ATp ATT
  let L : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks 1 0 (ATp * App⁻¹) 1
  let D : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks App 0 0 S
  let U : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks 1 (App⁻¹ * ApT) 0 1
  let Dinv : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks App⁻¹ 0 0 S⁻¹
  let Uinv : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks 1 (-(App⁻¹ * ApT)) 0 1
  rw [thermalBlockJacobian_eq_ldu hApp ApT ATp ATT, thermalSchurUpper_def]
  change (L * D * U) * (Uinv * Dinv) = L
  calc
    (L * D * U) * (Uinv * Dinv) = L * D * (U * Uinv) * Dinv := by simp only [Matrix.mul_assoc]
    _ = L * (D * Dinv) := by rw [unit_upper_mul_neg, Matrix.mul_one, Matrix.mul_assoc]
    _ = L := by rw [block_diag_mul_inv hApp hST, Matrix.mul_one]

private lemma thermalSchurLower_mul_exact {App : Matrix mp mp R}
    {ApT : Matrix mp mT R} {ATp : Matrix mT mp R} {ATT : Matrix mT mT R}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT)) :
    thermalSchurLower App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ATp *
      Matrix.fromBlocks App ApT ATp ATT =
      Matrix.fromBlocks 1 (App⁻¹ * ApT) 0 1 := by
  let S := thermalSchurComplement App ApT ATp ATT
  let L : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks 1 0 (ATp * App⁻¹) 1
  let D : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks App 0 0 S
  let U : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks 1 (App⁻¹ * ApT) 0 1
  let Linv : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks 1 0 (-(ATp * App⁻¹)) 1
  let Dinv : Matrix (mp ⊕ mT) (mp ⊕ mT) R := Matrix.fromBlocks App⁻¹ 0 0 S⁻¹
  rw [thermalBlockJacobian_eq_ldu hApp ApT ATp ATT, thermalSchurLower_def]
  change (Dinv * Linv) * (L * D * U) = U
  calc
    (Dinv * Linv) * (L * D * U) = Dinv * (Linv * L) * D * U := by simp only [Matrix.mul_assoc]
    _ = (Dinv * D) * U := by rw [unit_neg_mul_lower, Matrix.mul_one]
    _ = U := by rw [block_inv_mul_diag hApp hST, Matrix.one_mul]

/-- Exact right-inverse identity: when $A_{pp}$ and the thermal Schur complement $S_T$ are
invertible, `thermalSchurFull App⁻¹ S_T⁻¹ ApT ATp` is a right inverse of the coupled block
Jacobian. -/
theorem thermalBlockJacobian_mul_thermalSchurFull {App : Matrix mp mp R}
    {ApT : Matrix mp mT R} {ATp : Matrix mT mp R} {ATT : Matrix mT mT R}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT)) :
    Matrix.fromBlocks App ApT ATp ATT *
      thermalSchurFull App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT ATp = 1 := by
  rw [thermalSchurFull_def, ← thermalSchurUpper_def, ← Matrix.mul_assoc,
    mul_thermalSchurUpper_exact hApp hST]
  exact unit_lower_mul_neg _

/-- Exact left-inverse identity: when $A_{pp}$ and the thermal Schur complement $S_T$ are
invertible, `thermalSchurFull App⁻¹ S_T⁻¹ ApT ATp` is a left inverse of the coupled block
Jacobian. -/
theorem thermalSchurFull_mul_thermalBlockJacobian {App : Matrix mp mp R}
    {ApT : Matrix mp mT R} {ATp : Matrix mT mp R} {ATT : Matrix mT mT R}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT)) :
    thermalSchurFull App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT ATp *
      Matrix.fromBlocks App ApT ATp ATT = 1 := by
  rw [thermalSchurFull_def, Matrix.mul_assoc _ (Matrix.fromBlocks App⁻¹ 0 0 _),
    ← thermalSchurLower_def, Matrix.mul_assoc, thermalSchurLower_mul_exact hApp hST]
  exact unit_neg_mul_upper _

/-- Exact block-inverse identity: when $A_{pp}$ and the thermal Schur complement $S_T$ are
invertible, `thermalSchurFull App⁻¹ S_T⁻¹ ApT ATp` equals the nonsingular matrix inverse
$(J)^{-1}$ of the coupled pressure-temperature Jacobian. -/
theorem inv_thermalBlockJacobian_eq_thermalSchurFull {App : Matrix mp mp R}
    {ApT : Matrix mp mT R} {ATp : Matrix mT mp R} {ATT : Matrix mT mT R}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT)) :
    (Matrix.fromBlocks App ApT ATp ATT)⁻¹ =
      thermalSchurFull App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT ATp := by
  let J := Matrix.fromBlocks App ApT ATp ATT
  let P := thermalSchurFull App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT ATp
  have hJP : J * P = 1 := thermalBlockJacobian_mul_thermalSchurFull hApp hST
  have hPJ : P * J = 1 := thermalSchurFull_mul_thermalBlockJacobian hApp hST
  have hJ : IsUnit J := isUnit_iff_exists.mpr ⟨P, hJP, hPJ⟩
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  calc
    J⁻¹ = J⁻¹ * (J * P) := by rw [hJP, Matrix.mul_one]
    _ = (J⁻¹ * J) * P := (Matrix.mul_assoc J⁻¹ J P).symm
    _ = P := by rw [Matrix.nonsing_inv_mul J hdet, Matrix.one_mul]

/-- Exact two-step Krylov nilpotency for the upper block-triangular Schur preconditioner: at exact
subblock inverses $A_{pp}^{-1}$ and $S_T^{-1}$, the right-preconditioned operator satisfies
$(J M_{\mathrm{upper}}^{-1} - I)^2 = 0$, so its minimal polynomial divides $(\lambda - 1)^2$. -/
theorem sq_mul_thermalSchurUpper_sub_one {App : Matrix mp mp R}
    {ApT : Matrix mp mT R} {ATp : Matrix mT mp R} {ATT : Matrix mT mT R}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT)) :
    (Matrix.fromBlocks App ApT ATp ATT *
      thermalSchurUpper App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT - 1) ^ 2 = 0 := by
  have hsub :
      (Matrix.fromBlocks 1 0 (ATp * App⁻¹) 1 : Matrix (mp ⊕ mT) (mp ⊕ mT) R) - 1 =
        Matrix.fromBlocks 0 0 (ATp * App⁻¹) 0 := by
    ext (i | i) (j | j) <;> simp [← Matrix.fromBlocks_one]
  rw [mul_thermalSchurUpper_exact hApp hST, hsub, sq, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_zero]

/-- Exact two-step Krylov nilpotency for the lower block-triangular Schur preconditioner: at exact
subblock inverses $A_{pp}^{-1}$ and $S_T^{-1}$, the left-preconditioned operator satisfies
$(M_{\mathrm{lower}}^{-1} J - I)^2 = 0$, so its minimal polynomial divides $(\lambda - 1)^2$. -/
theorem sq_thermalSchurLower_mul_sub_one {App : Matrix mp mp R}
    {ApT : Matrix mp mT R} {ATp : Matrix mT mp R} {ATT : Matrix mT mT R}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT)) :
    (thermalSchurLower App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ATp *
      Matrix.fromBlocks App ApT ATp ATT - 1) ^ 2 = 0 := by
  have hsub :
      (Matrix.fromBlocks 1 (App⁻¹ * ApT) 0 1 : Matrix (mp ⊕ mT) (mp ⊕ mT) R) - 1 =
        Matrix.fromBlocks 0 (App⁻¹ * ApT) 0 0 := by
    ext (i | i) (j | j) <;> simp [← Matrix.fromBlocks_one]
  rw [thermalSchurLower_mul_exact hApp hST, hsub, sq, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_zero]

end BlockPreconditioners

end ThermalBlockSchur

section ContinuumApproxSchur

/-- Continuum approximate thermal Schur operator $\widetilde{S}_T$ acting on a temperature field
$T$ at $x \in \mathbb{R}^d$:
$$\widetilde{S}_T(T)(x) =
  \left(\phi \frac{c_v \rho_f}{\Delta t} + (1 - \phi) \frac{\rho_r c_r}{\Delta t}\right) T(x)
  + \nabla \cdot (c_v \rho_f T \mathbf{q})(x)
  - \nabla \cdot (k_T \nabla T)(x) - c_v f_{\mathrm{prod}}(x) T(x).$$ -/
noncomputable def approxThermalSchurOp {d : ℕ} (φ cv ρf ρr cr dt : ℝ)
    (kT fProd : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (temp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (φ * (cv * ρf / dt) + (1 - φ) * (ρr * cr / dt)) * temp x +
    TauCeti.PDE.spatialDiv (fun y ↦ (cv * ρf * temp y) • q y) x -
    TauCeti.PDE.spatialDiv (fun y ↦ kT y • TauCeti.PDE.spatialGrad temp y) x -
    cv * fProd x * temp x

/-- Definitional unfolding of `SolverSelection.approxThermalSchurOp`. -/
theorem approxThermalSchurOp_def {d : ℕ} (φ cv ρf ρr cr dt : ℝ)
    (kT fProd : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (temp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    approxThermalSchurOp φ cv ρf ρr cr dt kT fProd q temp x =
      (φ * (cv * ρf / dt) + (1 - φ) * (ρr * cr / dt)) * temp x +
        TauCeti.PDE.spatialDiv (fun y ↦ (cv * ρf * temp y) • q y) x -
        TauCeti.PDE.spatialDiv (fun y ↦ kT y • TauCeti.PDE.spatialGrad temp y) x -
        cv * fProd x * temp x := rfl

/-- Diffusive regime reduction ($\mathbf{q} = 0$, spatially constant conductivity $k_{T0}$): for
$C^2$ temperature fields, `approxThermalSchurOp` reduces to the elliptic reaction-diffusion
operator $-k_{T0} \Delta T(x) + \alpha(x) T(x)$. -/
theorem approxThermalSchurOp_diffusive {d : ℕ} (φ cv ρf ρr cr dt kT₀ : ℝ)
    (fProd : EuclideanSpace ℝ (Fin d) → ℝ) {temp : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (htemp : ContDiffAt ℝ 2 temp x) :
    approxThermalSchurOp φ cv ρf ρr cr dt (fun _ ↦ kT₀) fProd 0 temp x =
      (φ * (cv * ρf / dt) + (1 - φ) * (ρr * cr / dt) - cv * fProd x) * temp x -
        kT₀ * Δ temp x := by
  have hadv : spatialDiv (fun y ↦ (cv * ρf * temp y) • (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
    have hzero : (fun y ↦ (cv * ρf * temp y) • (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
      funext y; simp
    rw [hzero, spatialDiv_apply]
    simp
  have hdiff_eq : (fun y ↦ kT₀ • spatialGrad temp y) = fourierHeatFlux (-kT₀) temp := by
    funext y
    rw [fourierHeatFlux_def, neg_neg]
  rw [approxThermalSchurOp_def, Pi.zero_def, hadv, hdiff_eq,
    spatialDiv_fourierHeatFlux (-kT₀) htemp]
  ring

/-- Advective regime reduction ($k_T = 0$): `approxThermalSchurOp` reduces to the pure
transport-reaction operator without second-order diffusion. -/
theorem approxThermalSchurOp_advective {d : ℕ} (φ cv ρf ρr cr dt : ℝ)
    (fProd : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (temp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    approxThermalSchurOp φ cv ρf ρr cr dt 0 fProd q temp x =
      (φ * (cv * ρf / dt) + (1 - φ) * (ρr * cr / dt) - cv * fProd x) * temp x +
        TauCeti.PDE.spatialDiv (fun y ↦ (cv * ρf * temp y) • q y) x := by
  have hdiff : spatialDiv (fun y ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) y •
      spatialGrad temp y) x = 0 := by
    have hzero : (fun y ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) y • spatialGrad temp y) = 0 := by
      funext y; simp
    rw [hzero, spatialDiv_apply]
    simp
  rw [approxThermalSchurOp_def, hdiff]
  ring

/-- Expanded hyperbolic drift-reaction form of `approxThermalSchurOp` at $k_T = 0$ for
differentiable temperature and Darcy velocity fields. -/
theorem approxThermalSchurOp_advective_drift {d : ℕ} (φ cv ρf ρr cr dt : ℝ)
    (fProd : EuclideanSpace ℝ (Fin d) → ℝ)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {temp : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (htemp : DifferentiableAt ℝ temp x) (hq : DifferentiableAt ℝ q x) :
    approxThermalSchurOp φ cv ρf ρr cr dt 0 fProd q temp x =
      (φ * (cv * ρf / dt) + (1 - φ) * (ρr * cr / dt) +
          cv * ρf * TauCeti.PDE.spatialDiv q x - cv * fProd x) * temp x +
        cv * ρf * ⟪TauCeti.PDE.spatialGrad temp x, q x⟫_ℝ := by
  have hscale : DifferentiableAt ℝ (fun y ↦ cv * ρf * temp y) x :=
    (differentiableAt_const (cv * ρf)).mul htemp
  have hgrad : spatialGrad (fun y ↦ cv * ρf * temp y) x = (cv * ρf) • spatialGrad temp x := by
    ext i
    rw [spatialGrad_apply, PiLp.smul_apply, spatialGrad_apply, smul_eq_mul]
    have hsmul : (fun y ↦ cv * ρf * temp y) = fun y ↦ (cv * ρf) • temp y := rfl
    rw [hsmul, partialDeriv_const_smul i (cv * ρf) htemp, smul_eq_mul]
  rw [approxThermalSchurOp_advective, spatialDiv_smul hscale hq, hgrad, real_inner_smul_left]
  ring

/-- Dimensionless thermal Péclet number $\mathrm{Pe}_T = \rho_f c_v v L / k_T$ measuring the ratio
of advective heat transport to diffusive thermal conduction. -/
noncomputable def thermalPecletNumber (ρf cv vel charLen kT : ℝ) : ℝ :=
  ρf * cv * vel * charLen / kT

/-- Definitional unfolding of `SolverSelection.thermalPecletNumber`. -/
theorem thermalPecletNumber_def (ρf cv vel charLen kT : ℝ) :
    thermalPecletNumber ρf cv vel charLen kT = ρf * cv * vel * charLen / kT := rfl

@[simp, grind =]
theorem thermalPecletNumber_zero_vel (ρf cv charLen kT : ℝ) :
    thermalPecletNumber ρf cv 0 charLen kT = 0 := by
  simp [thermalPecletNumber_def]

/-- Strict positivity of `thermalPecletNumber` when density, heat capacity, Darcy velocity scale,
characteristic length, and thermal conductivity are all strictly positive. -/
theorem thermalPecletNumber_pos {ρf cv vel charLen kT : ℝ}
    (hρf : 0 < ρf) (hcv : 0 < cv) (hvel : 0 < vel) (hL : 0 < charLen) (hkT : 0 < kT) :
    0 < thermalPecletNumber ρf cv vel charLen kT := by
  rw [thermalPecletNumber_def]
  exact div_pos (mul_pos (mul_pos (mul_pos hρf hcv) hvel) hL) hkT

/-- Strict monotonicity of `thermalPecletNumber` in the characteristic velocity `vel` for positive
$\rho_f, c_v, L, k_T > 0$. -/
theorem thermalPecletNumber_strictMono_vel {ρf cv charLen kT : ℝ}
    (hρf : 0 < ρf) (hcv : 0 < cv) (hL : 0 < charLen) (hkT : 0 < kT)
    {v₁ v₂ : ℝ} (hv : v₁ < v₂) :
    thermalPecletNumber ρf cv v₁ charLen kT < thermalPecletNumber ρf cv v₂ charLen kT := by
  rw [thermalPecletNumber_def, thermalPecletNumber_def]
  have hcoef : 0 < ρf * cv * charLen := mul_pos (mul_pos hρf hcv) hL
  have hnum : ρf * cv * v₁ * charLen < ρf * cv * v₂ * charLen := by nlinarith
  exact div_lt_div_of_pos_right hnum hkT

/-- Monotonicity of `thermalPecletNumber` in `kT⁻¹` (strict antitonicity in positive thermal
conductivity $0 < k_{T,1} < k_{T,2}$). -/
theorem thermalPecletNumber_strictAnti_kT {ρf cv vel charLen : ℝ}
    (hρf : 0 < ρf) (hcv : 0 < cv) (hvel : 0 < vel) (hL : 0 < charLen)
    {kT₁ kT₂ : ℝ} (hkT₁ : 0 < kT₁) (hkT : kT₁ < kT₂) :
    thermalPecletNumber ρf cv vel charLen kT₂ < thermalPecletNumber ρf cv vel charLen kT₁ := by
  rw [thermalPecletNumber_def, thermalPecletNumber_def]
  exact div_lt_div_of_pos_left (mul_pos (mul_pos (mul_pos hρf hcv) hvel) hL) hkT₁ hkT

end ContinuumApproxSchur

/-! ### 4. Peaceman Well Model, Exponential Fluid Density, Bennison Viscosity & SPE10 Constants -/

section PeacemanAndConstitutive

/-- Peaceman horizontal equivalent grid-block radius $r_e = 0.14 \sqrt{D_x^2 + D_y^2}$. -/
noncomputable def peacemanEquivRadius (Dx Dy : ℝ) : ℝ := 0.14 * √(Dx ^ 2 + Dy ^ 2)

/-- Definitional unfolding of `SolverSelection.peacemanEquivRadius`. -/
theorem peacemanEquivRadius_def (Dx Dy : ℝ) :
    peacemanEquivRadius Dx Dy = 0.14 * √(Dx ^ 2 + Dy ^ 2) := rfl

@[simp, grind =]
theorem peacemanEquivRadius_zero : peacemanEquivRadius 0 0 = 0 := by
  simp [peacemanEquivRadius_def]

/-- Nonnegativity of `peacemanEquivRadius Dx Dy` for all $D_x, D_y \in \mathbb{R}$. -/
theorem peacemanEquivRadius_nonneg (Dx Dy : ℝ) : 0 ≤ peacemanEquivRadius Dx Dy := by
  rw [peacemanEquivRadius_def]
  exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- Strict positivity of `peacemanEquivRadius Dx Dy` whenever $D_x \neq 0$ or $D_y \neq 0$. -/
theorem peacemanEquivRadius_pos {Dx Dy : ℝ} (h : Dx ≠ 0 ∨ Dy ≠ 0) :
    0 < peacemanEquivRadius Dx Dy := by
  rw [peacemanEquivRadius_def]
  have hsq : 0 < Dx ^ 2 + Dy ^ 2 := by
    rcases h with hDx | hDy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hDx) (sq_nonneg Dy)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg Dx) (sq_pos_of_ne_zero hDy)
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hsq)

/-- Isotropic Peaceman productivity index
$J_w = 2 \pi h_w K / (\mu \ln(r_e / r_w))$. -/
noncomputable def peacemanWellIndex (hw K μ re rw : ℝ) : ℝ :=
  2 * Real.pi * hw * K / (μ * Real.log (re / rw))

/-- Strict positivity of the Peaceman productivity index $(2 \pi h_w K) / (\mu \ln(r_e / r_w))$
when $h_w > 0$, $K > 0$, $\mu > 0$, $r_w > 0$, and $r_w < r_e$. -/
theorem peacemanWellIndex_pos {hw K μ re rw : ℝ}
    (hhw : 0 < hw) (hK : 0 < K) (hμ : 0 < μ) (hrw : 0 < rw) (hre : rw < re) :
    0 < peacemanWellIndex hw K μ re rw := by
  change 0 < 2 * Real.pi * hw * K / (μ * Real.log (re / rw))
  have hlog : 0 < Real.log (re / rw) := Real.log_pos ((one_lt_div hrw).mpr hre)
  have hnum : 0 < 2 * Real.pi * hw * K :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hhw) hK
  exact div_pos hnum (mul_pos hμ hlog)

/-- Isotropic Peaceman volumetric well rate
$q = \frac{2 \pi h_w K}{\mu \ln(r_e / r_w)} (p_{bh} - p)$. -/
noncomputable def peacemanWellRate (hw K μ re rw pbh p : ℝ) : ℝ :=
  (2 * Real.pi * hw * K / (μ * Real.log (re / rw))) * (pbh - p)

/-- Factorization of `peacemanWellRate` into `peacemanWellIndex` times the pressure drawdown
$(p_{bh} - p)$. -/
theorem peacemanWellRate_eq_peacemanWellIndex_mul (hw K μ re rw pbh p : ℝ) :
    peacemanWellRate hw K μ re rw pbh p = peacemanWellIndex hw K μ re rw * (pbh - p) := rfl

@[simp, grind =]
theorem peacemanWellRate_self (hw K μ re rw p : ℝ) :
    peacemanWellRate hw K μ re rw p p = 0 := by
  rw [peacemanWellRate_eq_peacemanWellIndex_mul, sub_self, mul_zero]

/-- Sign characterization of `peacemanWellRate`: under physical admissibility ($h_w, K, \mu > 0$
and $0 < r_w < r_e$), the volumetric well rate is strictly positive (injection into the reservoir)
if and only if the reservoir pressure $p$ is strictly below the bottom-hole pressure $p_{bh}$. -/
theorem peacemanWellRate_pos_iff {hw K μ re rw pbh p : ℝ}
    (hhw : 0 < hw) (hK : 0 < K) (hμ : 0 < μ) (hrw : 0 < rw) (hre : rw < re) :
    0 < peacemanWellRate hw K μ re rw pbh p ↔ p < pbh := by
  rw [peacemanWellRate_eq_peacemanWellIndex_mul,
    mul_pos_iff_of_pos_left (peacemanWellIndex_pos hhw hK hμ hrw hre), sub_pos]

/-- Antisymmetry of `peacemanWellRate` under swapping bottom-hole pressure $p_{bh}$ and cell
pressure $p$. -/
theorem peacemanWellRate_swap (hw K μ re rw pbh p : ℝ) :
    peacemanWellRate hw K μ re rw p pbh = -peacemanWellRate hw K μ re rw pbh p := by
  rw [peacemanWellRate_eq_peacemanWellIndex_mul, peacemanWellRate_eq_peacemanWellIndex_mul]
  ring

/-- Exponential compressible and thermally expanding single-phase fluid density law
$\rho(p, T) = \rho_0 e^{c (p - p_0)} e^{\beta (T - T_0)}$. -/
noncomputable def expFluidDensity (ρ₀ p₀ T₀ c β p temp : ℝ) : ℝ :=
  ρ₀ * Real.exp (c * (p - p₀)) * Real.exp (β * (temp - T₀))

/-- Definitional unfolding of `SolverSelection.expFluidDensity`. -/
theorem expFluidDensity_def (ρ₀ p₀ T₀ c β p temp : ℝ) :
    expFluidDensity ρ₀ p₀ T₀ c β p temp =
      ρ₀ * Real.exp (c * (p - p₀)) * Real.exp (β * (temp - T₀)) := rfl

@[simp, grind =]
theorem expFluidDensity_ref (ρ₀ p₀ T₀ c β : ℝ) :
    expFluidDensity ρ₀ p₀ T₀ c β p₀ T₀ = ρ₀ := by
  simp [expFluidDensity_def]

/-- Strict positivity of `expFluidDensity` whenever the reference density $\rho_0$ is strictly
positive. -/
theorem expFluidDensity_pos {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (p₀ T₀ c β p temp : ℝ) :
    0 < expFluidDensity ρ₀ p₀ T₀ c β p temp := by
  rw [expFluidDensity_def]
  exact mul_pos (mul_pos hρ₀ (Real.exp_pos _)) (Real.exp_pos _)

/-- Multiplicative shift law for `expFluidDensity` under pressure increment $\Delta p$ and
temperature increment $\Delta T$. -/
theorem expFluidDensity_add_shift (ρ₀ p₀ T₀ c β p temp dp dT : ℝ) :
    expFluidDensity ρ₀ p₀ T₀ c β (p + dp) (temp + dT) =
      expFluidDensity ρ₀ p₀ T₀ c β p temp * Real.exp (c * dp) * Real.exp (β * dT) := by
  rw [expFluidDensity_def, expFluidDensity_def]
  have hp : c * (p + dp - p₀) = c * (p - p₀) + c * dp := by ring
  have hT : β * (temp + dT - T₀) = β * (temp - T₀) + β * dT := by ring
  rw [hp, hT, Real.exp_add, Real.exp_add]
  ring

/-- Exact partial derivative of `expFluidDensity` with respect to pressure $p$:
$\partial_p \rho(p, T) = c \rho(p, T)$. -/
theorem hasDerivAt_expFluidDensity_pressure (ρ₀ p₀ T₀ c β p temp : ℝ) :
    HasDerivAt (fun q ↦ expFluidDensity ρ₀ p₀ T₀ c β q temp)
      (c * expFluidDensity ρ₀ p₀ T₀ c β p temp) p := by
  have hlin : HasDerivAt (fun q ↦ c * (q - p₀)) (c * 1) p :=
    ((hasDerivAt_id' p).sub_const p₀).const_mul c
  have hexp : HasDerivAt (fun q ↦ expFluidDensity ρ₀ p₀ T₀ c β q temp)
      (ρ₀ * (Real.exp (c * (p - p₀)) * (c * 1)) * Real.exp (β * (temp - T₀))) p :=
    ((hlin.exp).const_mul ρ₀).mul_const (Real.exp (β * (temp - T₀)))
  have hval : c * expFluidDensity ρ₀ p₀ T₀ c β p temp =
      ρ₀ * (Real.exp (c * (p - p₀)) * (c * 1)) * Real.exp (β * (temp - T₀)) := by
    rw [expFluidDensity_def]
    ring
  rw [hval]
  exact hexp

/-- Exact partial derivative of `expFluidDensity` with respect to temperature $T$:
$\partial_T \rho(p, T) = \beta \rho(p, T)$. -/
theorem hasDerivAt_expFluidDensity_temp (ρ₀ p₀ T₀ c β p temp : ℝ) :
    HasDerivAt (fun θ ↦ expFluidDensity ρ₀ p₀ T₀ c β p θ)
      (β * expFluidDensity ρ₀ p₀ T₀ c β p temp) temp := by
  have hlin : HasDerivAt (fun θ ↦ β * (θ - T₀)) (β * 1) temp :=
    ((hasDerivAt_id' temp).sub_const T₀).const_mul β
  have hexp : HasDerivAt (fun θ ↦ expFluidDensity ρ₀ p₀ T₀ c β p θ)
      (ρ₀ * Real.exp (c * (p - p₀)) * (Real.exp (β * (temp - T₀)) * (β * 1))) temp :=
    (hlin.exp).const_mul (ρ₀ * Real.exp (c * (p - p₀)))
  have hval : β * expFluidDensity ρ₀ p₀ T₀ c β p temp =
      ρ₀ * Real.exp (c * (p - p₀)) * (Real.exp (β * (temp - T₀)) * (β * 1)) := by
    rw [expFluidDensity_def]
    ring
  rw [hval]
  exact hexp

/-- Bennison temperature-viscosity power-law correlation
$\mu(T_F) = 10^{A_1 \gamma_{\mathrm{API}} + A_2} T_F^{A_3 \gamma_{\mathrm{API}} + A_4}$ for
Fahrenheit temperature $T_F > 0$. -/
noncomputable def bennisonViscosity (A₁ A₂ A₃ A₄ γAPI tempF : ℝ) : ℝ :=
  (10 : ℝ) ^ (A₁ * γAPI + A₂) * tempF ^ (A₃ * γAPI + A₄)

/-- Definitional unfolding of `SolverSelection.bennisonViscosity`. -/
theorem bennisonViscosity_def (A₁ A₂ A₃ A₄ γAPI tempF : ℝ) :
    bennisonViscosity A₁ A₂ A₃ A₄ γAPI tempF =
      (10 : ℝ) ^ (A₁ * γAPI + A₂) * tempF ^ (A₃ * γAPI + A₄) := rfl

/-- Bennison water viscosity specialization ($\gamma_{\mathrm{API}} = 10$, $A_1 = -0.8021$,
$A_2 = 23.8765$, $A_3 = 0.31458$, $A_4 = -9.21592$). -/
noncomputable def bennisonWaterViscosity (tempF : ℝ) : ℝ :=
  bennisonViscosity (-0.8021) 23.8765 0.31458 (-9.21592) 10 tempF

/-- Definitional unfolding of `SolverSelection.bennisonWaterViscosity`. -/
theorem bennisonWaterViscosity_def (tempF : ℝ) :
    bennisonWaterViscosity tempF =
      bennisonViscosity (-0.8021) 23.8765 0.31458 (-9.21592) 10 tempF := rfl

/-- Strict positivity of `bennisonViscosity` for positive Fahrenheit temperature $T_F > 0$. -/
theorem bennisonViscosity_pos (A₁ A₂ A₃ A₄ γAPI : ℝ) {tempF : ℝ} (htempF : 0 < tempF) :
    0 < bennisonViscosity A₁ A₂ A₃ A₄ γAPI tempF := by
  rw [bennisonViscosity_def]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos htempF _)

/-- Strict positivity of `bennisonWaterViscosity` for $T_F > 0$. -/
theorem bennisonWaterViscosity_pos {tempF : ℝ} (htempF : 0 < tempF) :
    0 < bennisonWaterViscosity tempF :=
  bennisonViscosity_pos _ _ _ _ _ htempF

/-- Exact derivative of `bennisonViscosity` with respect to Fahrenheit temperature $T_F > 0$. -/
theorem hasDerivAt_bennisonViscosity (A₁ A₂ A₃ A₄ γAPI : ℝ) {tempF : ℝ}
    (htempF : 0 < tempF) :
    HasDerivAt (bennisonViscosity A₁ A₂ A₃ A₄ γAPI)
      ((10 : ℝ) ^ (A₁ * γAPI + A₂) *
        ((A₃ * γAPI + A₄) * tempF ^ (A₃ * γAPI + A₄ - 1))) tempF :=
  (Real.hasDerivAt_rpow_const (Or.inl htempF.ne')).const_mul ((10 : ℝ) ^ (A₁ * γAPI + A₂))

/-- Exact derivative of `bennisonWaterViscosity` with respect to Fahrenheit temperature $T_F > 0$.
-/
theorem hasDerivAt_bennisonWaterViscosity {tempF : ℝ} (htempF : 0 < tempF) :
    HasDerivAt bennisonWaterViscosity
      ((10 : ℝ) ^ (15.8555 : ℝ) * ((-6.07012 : ℝ) * tempF ^ (-7.07012 : ℝ))) tempF := by
  have h := hasDerivAt_bennisonViscosity (-0.8021) 23.8765 0.31458 (-9.21592) 10 htempF
  have h1 : (-0.8021 * 10 + 23.8765 : ℝ) = 15.8555 := by norm_num
  have h2 : (0.31458 * 10 + -9.21592 : ℝ) = -6.07012 := by norm_num
  have h3 : (-6.07012 - 1 : ℝ) = -7.07012 := by norm_num
  rw [h1, h2, h3] at h
  exact h

/-- Whenever the thermal exponent $A_3 \gamma_{\mathrm{API}} + A_4$ is strictly negative,
`bennisonViscosity` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_bennisonViscosity_of_neg {A₁ A₂ A₃ A₄ γAPI : ℝ}
    (hexp : A₃ * γAPI + A₄ < 0) :
    StrictAntiOn (bennisonViscosity A₁ A₂ A₃ A₄ γAPI) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [bennisonViscosity_def, bennisonViscosity_def]
  exact mul_lt_mul_of_pos_left
    (Real.strictAntiOn_rpow_Ioi_of_exponent_neg hexp ht₁ ht₂ hlt)
    (Real.rpow_pos_of_pos (by norm_num) _)

/-- Water viscosity `bennisonWaterViscosity` is strictly decreasing with temperature on
$(0, \infty)$ since $0.31458 \cdot 10 - 9.21592 = -6.07012 < 0$. -/
theorem strictAntiOn_bennisonWaterViscosity :
    StrictAntiOn bennisonWaterViscosity (Set.Ioi 0) :=
  strictAntiOn_bennisonViscosity_of_neg (by norm_num)

end PeacemanAndConstitutive

section SPE10Parameters

/-- SPE10 benchmark solid rock density $\rho_r = 2650\ \mathrm{kg}\cdot\mathrm{m}^{-3}$. -/
def spe10RockDensity : ℝ := 2650

/-- SPE10 benchmark solid rock specific heat capacity
$c_r = 920\ \mathrm{J}\cdot\mathrm{kg}^{-1}\cdot\mathrm{K}^{-1}$. -/
def spe10RockHeatCap : ℝ := 920

/-- SPE10 benchmark solid rock thermal conductivity
$k_{Tr} = 1.7295772056\ \mathrm{W}\cdot\mathrm{m}^{-1}\cdot\mathrm{K}^{-1}$. -/
def spe10RockThermalCond : ℝ := 1.7295772056

/-- SPE10 benchmark fluid specific heat capacity
$c_f = 2093.4\ \mathrm{J}\cdot\mathrm{kg}^{-1}\cdot\mathrm{K}^{-1}$. -/
def spe10FluidHeatCap : ℝ := 2093.4

/-- SPE10 benchmark initial reservoir pressure $41.369\ \mathrm{MPa}$. -/
def spe10InitPressureMPa : ℝ := 41.369

/-- SPE10 benchmark initial reservoir temperature $288.706\ \mathrm{K}$. -/
def spe10InitTempK : ℝ := 288.706

/-- SPE10 benchmark hot-water injection temperature $422.039\ \mathrm{K}$. -/
def spe10InjTempK : ℝ := 422.039

/-- SPE10 benchmark well opening height $h_w = 5\ \mathrm{m}$. -/
def spe10WellHeight : ℝ := 5

/-- SPE10 benchmark wellbore radius $r_w = 0.1\ \mathrm{m}$. -/
def spe10WellRadius : ℝ := 0.1

/-- All SPE10 solid, fluid, thermodynamic, and well geometry constants are strictly positive, and
the hot-fluid injection temperature strictly exceeds the initial reservoir temperature. -/
theorem spe10_parameters_pos :
    0 < spe10RockDensity ∧ 0 < spe10RockHeatCap ∧ 0 < spe10RockThermalCond ∧
    0 < spe10FluidHeatCap ∧ 0 < spe10InitPressureMPa ∧ 0 < spe10InitTempK ∧
    spe10InitTempK < spe10InjTempK ∧ 0 < spe10WellHeight ∧ 0 < spe10WellRadius := by
  norm_num [spe10RockDensity, spe10RockHeatCap, spe10RockThermalCond, spe10FluidHeatCap,
    spe10InitPressureMPa, spe10InitTempK, spe10InjTempK, spe10WellHeight, spe10WellRadius]

/-- Peaceman radial admissibility for the SPE10 wellbore radius: on any grid cell with horizontal
length $D_x \ge 1\ \mathrm{m}$, the equivalent radius $r_e = 0.14 \sqrt{D_x^2 + D_y^2}$ strictly
exceeds $r_w = 0.1\ \mathrm{m}$. -/
theorem spe10WellRadius_lt_peacemanEquivRadius {Dx : ℝ} (hDx : 1 ≤ Dx) (Dy : ℝ) :
    spe10WellRadius < peacemanEquivRadius Dx Dy := by
  rw [spe10WellRadius, peacemanEquivRadius_def]
  have hsq : (1 : ℝ) ≤ Dx ^ 2 + Dy ^ 2 := by nlinarith [sq_nonneg Dy]
  have hsqrt : (1 : ℝ) ≤ √(Dx ^ 2 + Dy ^ 2) := by
    simpa using Real.sqrt_le_sqrt hsq
  linarith

/-- Strict positivity of the SPE10 Peaceman productivity index for any positive isotropic
permeability $K > 0$, positive Fahrenheit temperature $T_F > 0$, and grid cell with
$D_x \ge 1\ \mathrm{m}$. -/
theorem spe10_peacemanWellIndex_pos {K tempF Dx : ℝ} (hK : 0 < K) (htempF : 0 < tempF)
    (hDx : 1 ≤ Dx) (Dy : ℝ) :
    0 < peacemanWellIndex spe10WellHeight K (bennisonWaterViscosity tempF)
      (peacemanEquivRadius Dx Dy) spe10WellRadius :=
  peacemanWellIndex_pos (by norm_num [spe10WellHeight]) hK
    (bennisonWaterViscosity_pos htempF) (by norm_num [spe10WellRadius])
    (spe10WellRadius_lt_peacemanEquivRadius hDx Dy)

end SPE10Parameters

end SolverSelection
