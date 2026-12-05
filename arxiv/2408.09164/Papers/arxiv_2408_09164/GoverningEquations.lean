module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pardeep Kumar, Benjamin Sanderse, Patricio
   I. Rosen Esquivel, R. A. W. M. Henkes, "A new temperature evolution equation that enforces
   thermodynamic vapour-liquid equilibrium in multiphase flows -- application to CO2 modeling",
   arXiv:2408.09164 (v1), https://arxiv.org/abs/2408.09164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PipeFlow.Enthalpy
public import PaperLib.Analysis.Calculus.Thermodynamics.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Governing Equations and Helmholtz Thermodynamics for Multiphase $\mathrm{CO_2}$ Flow

Formalization of Section 2 (`paper/sections/governing_equations.tex`) of Kumar, Sanderse, Rosen
Esquivel, and Henkes
(`arXiv:2408.09164v1`):

1. **Homogeneous Equilibrium Model (HEM) for pipeline flow**:
   conservative state vectors $\mathcal{U} = (\rho, \rho u, \rho E) \in \mathbb{R}^3$, physical
   Euler flux $\mathcal{F}(\mathcal{U}, p) = (\rho u, \rho u^2 + p, (\rho E + p) u)$,
   two-phase mixture density $\rho = \alpha_g \rho_g + \alpha_l \rho_l$ and total energy
   $\rho E = \alpha_g \rho_g E_g + \alpha_l \rho_l E_l$, equivalence with
   $\rho E = \rho e + \frac{1}{2}\rho u^2$, and semi-discrete finite-volume flux-difference
   operators.
2. **Tank depressurization model**: convective heat transfer
   $\dot{Q}(T) = \eta A (T_{\mathrm{amb}} - T)$, valve mass discharge
   $\dot{m}(\rho, T) = K_v \sqrt{\rho(p(\rho, T) - p_{\mathrm{amb}})}$, and tank ODE right-hand
   side for $(\rho, \rho e)$.
3. **Helmholtz free-energy thermodynamics and UV-flash**:
   pressure $p$, specific internal energy $e$, specific entropy $s$, specific enthalpy $h$, and
   Gibbs free energy $G$ generated directly as partial derivatives of a specific Helmholtz
   free-energy potential $\mathcal{A} : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (with exact
   unit-mass correspondence to `Thermodynamics.{pressure, entropy, internalEnergy, enthalpy,
   gibbsEnergy}` via $V = 1 / \rho$ and `PipeFlow.specificEnthalpy`), together with the
   single-phase energy constraint, four-equation two-phase UV-flash equilibrium system, and
   two-phase saturation indicator.

## Main declarations

- `Papers.arxiv_2408_09164.hemConservedState`, `Papers.arxiv_2408_09164.hemVelocity`,
  `Papers.arxiv_2408_09164.hemFlux`, `Papers.arxiv_2408_09164.hemFluxOfConserved`,
  `Papers.arxiv_2408_09164.hemFluxOfConserved_eq_hemFlux`,
  `Papers.arxiv_2408_09164.mixtureTotalEnergy_eq_internal_add_kinetic`,
  `Papers.arxiv_2408_09164.fvSemiDiscreteRhs`: HEM conserved variables, fluxes, two-phase
  mixture energy decomposition, and semi-discrete finite-volume spatial operator.
- `Papers.arxiv_2408_09164.tankHeatTransfer`, `Papers.arxiv_2408_09164.tankMassFlowRate`,
  `Papers.arxiv_2408_09164.tankEnergyRhs`, `Papers.arxiv_2408_09164.tankConservativeRhs`:
  tank depressurization constitutive rates and conservative ODE right-hand side.
- `Papers.arxiv_2408_09164.helmholtzPressure`,
  `Papers.arxiv_2408_09164.helmholtzInternalEnergy`,
  `Papers.arxiv_2408_09164.helmholtzEntropy`, `Papers.arxiv_2408_09164.helmholtzEnthalpy`,
  `Papers.arxiv_2408_09164.helmholtzGibbsEnergy`,
  `Papers.arxiv_2408_09164.helmholtzFreeEnergy_eq_internal_sub_temp_mul_entropy`,
  `Papers.arxiv_2408_09164.helmholtzEnthalpy_eq_specificEnthalpy`,
  `Papers.arxiv_2408_09164.helmholtzGibbsEnergy_eq_freeEnergy_add_pressure_div_density`,
  `Papers.arxiv_2408_09164.helmholtzPressure_eq_thermodynamics_pressure`,
  `Papers.arxiv_2408_09164.IsSinglePhaseEquilibrium`,
  `Papers.arxiv_2408_09164.IsFullTwoPhaseUVFlash`,
  `Papers.arxiv_2408_09164.IsTwoPhaseState`: derivative-defined Helmholtz thermodynamic
  potentials, canonical bridges, and phase equilibrium predicates.

## Source correspondence

Source file: `paper/sections/governing_equations.tex`
(`arXiv:2408.09164v1`):

- Equations `\label{vectorised-model}`, `\label{vector_eqns}`: `hemConservedState`, `hemFlux`,
  `hemFluxOfConserved`, `hemFluxOfConserved_eq_hemFlux`.
- Mixture relations (`\label{sec:HEM}`, lines 31–36): `mixtureDensity`, `mixtureInternalEnergy`,
  `phaseTotalEnergy`, `mixtureTotalEnergy`, `mixtureTotalEnergy_eq_internal_add_kinetic`.
- Semi-discrete finite volume:
  `fvSemiDiscreteRhs`.
- Tank equations: `tankHeatTransfer`,
  `tankMassFlowRate`, `tankEnergyRhs`, `tankConservativeRhs`.
- Helmholtz relations (`\label{p-hemholtz}`–`\label{h-hemholtz}`): `helmholtzPressure`,
  `helmholtzInternalEnergy`, `helmholtzEntropy`, `helmholtzEnthalpy`, `helmholtzGibbsEnergy`,
  `helmholtzFreeEnergy_eq_internal_sub_temp_mul_entropy`,
  `helmholtzEnthalpy_eq_specificEnthalpy`,
  `helmholtzGibbsEnergy_eq_freeEnergy_add_pressure_div_density`,
  `helmholtzPressure_eq_thermodynamics_pressure`,
  `helmholtzEntropy_eq_thermodynamics_entropy`,
  `helmholtzInternalEnergy_eq_thermodynamics_internalEnergy`,
  `helmholtzEnthalpy_eq_thermodynamics_enthalpy`,
  `helmholtzGibbsEnergy_eq_thermodynamics_gibbsEnergy`.
- Single-phase and two-phase UV-flash (`\label{single-phase-eqm}`, line 125):
  `IsSinglePhaseEquilibrium`, `IsFullTwoPhaseUVFlash`, `IsTwoPhaseState`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09164

open PaperLib

/-! ### Homogeneous Equilibrium Model (HEM) for Pipeline Flow -/

section HEM

/-- Conserved variable vector $\mathcal{U} = [\rho, \rho u, \rho E]^{\mathsf{T}} \in \mathbb{R}^3$
for the one-dimensional Homogeneous Equilibrium Model. -/
def hemConservedState (ρ u E : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * u, ρ * E]

/-- Unfolding formula for `hemConservedState`. -/
lemma hemConservedState_def (ρ u E : ℝ) :
    hemConservedState ρ u E = ![ρ, ρ * u, ρ * E] :=
  rfl

/-- Component evaluations of `hemConservedState`. -/
@[simp, grind =]
lemma hemConservedState_zero (ρ u E : ℝ) : hemConservedState ρ u E 0 = ρ :=
  rfl

@[simp, grind =]
lemma hemConservedState_one (ρ u E : ℝ) : hemConservedState ρ u E 1 = ρ * u :=
  rfl

@[simp, grind =]
lemma hemConservedState_two (ρ u E : ℝ) : hemConservedState ρ u E 2 = ρ * E :=
  rfl

/-- Mixture velocity $u = \mathcal{U}_2 / \mathcal{U}_1$ recovered from a conservative state vector
$\mathcal{U} = (\rho, \rho u, \rho E)$. -/
noncomputable def hemVelocity (U : Fin 3 → ℝ) : ℝ :=
  U 1 / U 0

/-- Unfolding formula for `hemVelocity`. -/
lemma hemVelocity_def (U : Fin 3 → ℝ) :
    hemVelocity U = U 1 / U 0 :=
  rfl

/-- Velocity recovery on `hemConservedState ρ u E` for nonzero density `ρ ≠ 0`. -/
@[simp, grind =]
lemma hemVelocity_hemConservedState {ρ : ℝ} (hρ : ρ ≠ 0) (u E : ℝ) :
    hemVelocity (hemConservedState ρ u E) = u := by
  simp [hemVelocity_def, mul_div_cancel_left₀ u hρ]

/-- Physical HEM Euler flux vector
$\mathcal{F} = [\rho u, \rho u^2 + p, (\rho E + p) u]^{\mathsf{T}} \in \mathbb{R}^3$
expressed in primitive variables $(\rho, u, E, p)$. -/
def hemFlux (ρ u E p : ℝ) : Fin 3 → ℝ :=
  ![ρ * u, ρ * u ^ 2 + p, (ρ * E + p) * u]

/-- Unfolding formula for `hemFlux`. -/
lemma hemFlux_def (ρ u E p : ℝ) :
    hemFlux ρ u E p = ![ρ * u, ρ * u ^ 2 + p, (ρ * E + p) * u] :=
  rfl

/-- Component evaluations of `hemFlux`. -/
@[simp, grind =]
lemma hemFlux_zero (ρ u E p : ℝ) : hemFlux ρ u E p 0 = ρ * u :=
  rfl

@[simp, grind =]
lemma hemFlux_one (ρ u E p : ℝ) : hemFlux ρ u E p 1 = ρ * u ^ 2 + p :=
  rfl

@[simp, grind =]
lemma hemFlux_two (ρ u E p : ℝ) : hemFlux ρ u E p 2 = (ρ * E + p) * u :=
  rfl

/-- Physical HEM Euler flux written directly in terms of the conserved vector
$\mathcal{U} = (\mathcal{U}_1, \mathcal{U}_2, \mathcal{U}_3)$ and pressure $p$
(`\label{vector_eqns}`, right-hand expression). -/
noncomputable def hemFluxOfConserved (U : Fin 3 → ℝ) (p : ℝ) : Fin 3 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0 + p, (U 2 + p) * (U 1 / U 0)]

/-- Unfolding formula for `hemFluxOfConserved`. -/
lemma hemFluxOfConserved_def (U : Fin 3 → ℝ) (p : ℝ) :
    hemFluxOfConserved U p = ![U 1, U 1 ^ 2 / U 0 + p, (U 2 + p) * (U 1 / U 0)] :=
  rfl

/-- Equivalence between conservative and primitive forms of the HEM flux
for any nonzero density `ρ ≠ 0`. -/
theorem hemFluxOfConserved_eq_hemFlux {ρ : ℝ} (hρ : ρ ≠ 0) (u E p : ℝ) :
    hemFluxOfConserved (hemConservedState ρ u E) p = hemFlux ρ u E p := by
  ext i
  fin_cases i
  · simp [hemFluxOfConserved_def]
  · simp only [hemFluxOfConserved_def, hemConservedState_zero, hemConservedState_one,
      hemFlux_one, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hρ]
  · simp only [hemFluxOfConserved_def, hemConservedState_zero, hemConservedState_one,
      hemConservedState_two, hemFlux_two, Fin.reduceFinMk, Matrix.cons_val]
    field_simp [hρ]

/-- Two-phase mixture density $\rho = \alpha_g \rho_g + \alpha_l \rho_l$. -/
def mixtureDensity (αg αl ρg ρl : ℝ) : ℝ :=
  αg * ρg + αl * ρl

/-- Unfolding formula for `mixtureDensity`. -/
lemma mixtureDensity_def (αg αl ρg ρl : ℝ) :
    mixtureDensity αg αl ρg ρl = αg * ρg + αl * ρl :=
  rfl

/-- Two-phase mass-weighted specific internal energy
$e = (\alpha_g \rho_g e_g + \alpha_l \rho_l e_l) / \rho$. -/
noncomputable def mixtureInternalEnergy (αg αl ρg ρl eg el ρ : ℝ) : ℝ :=
  (αg * ρg * eg + αl * ρl * el) / ρ

/-- Unfolding formula for `mixtureInternalEnergy`. -/
lemma mixtureInternalEnergy_def (αg αl ρg ρl eg el ρ : ℝ) :
    mixtureInternalEnergy αg αl ρg ρl eg el ρ = (αg * ρg * eg + αl * ρl * el) / ρ :=
  rfl

/-- Specific total energy $E_k = e_k + \frac{1}{2} u^2$ of phase $k$. -/
noncomputable def phaseTotalEnergy (ek u : ℝ) : ℝ :=
  ek + u ^ 2 / 2

/-- Unfolding formula for `phaseTotalEnergy`. -/
lemma phaseTotalEnergy_def (ek u : ℝ) :
    phaseTotalEnergy ek u = ek + u ^ 2 / 2 :=
  rfl

/-- Two-phase mixture total energy per unit volume
$\rho E = \alpha_g \rho_g E_g + \alpha_l \rho_l E_l$. -/
def mixtureTotalEnergy (αg αl ρg ρl Eg El : ℝ) : ℝ :=
  αg * ρg * Eg + αl * ρl * El

/-- Unfolding formula for `mixtureTotalEnergy`. -/
lemma mixtureTotalEnergy_def (αg αl ρg ρl Eg El : ℝ) :
    mixtureTotalEnergy αg αl ρg ρl Eg El = αg * ρg * Eg + αl * ρl * El :=
  rfl

/-- Under equal phase velocities $u$, non-zero mixture density $\rho = \alpha_g \rho_g +
\alpha_l \rho_l \ne 0$, and $E_k = e_k + \frac{1}{2} u^2$, the mixture total energy decomposes as
$\rho E = \rho e + \frac{1}{2} \rho u^2$. -/
theorem mixtureTotalEnergy_eq_internal_add_kinetic {αg αl ρg ρl eg el u : ℝ}
    (hρ : mixtureDensity αg αl ρg ρl ≠ 0) :
    let ρ := mixtureDensity αg αl ρg ρl
    let e := mixtureInternalEnergy αg αl ρg ρl eg el ρ
    mixtureTotalEnergy αg αl ρg ρl (phaseTotalEnergy eg u) (phaseTotalEnergy el u) =
      ρ * e + ρ * u ^ 2 / 2 := by
  dsimp only
  rw [mixtureDensity_def] at hρ
  rw [mixtureTotalEnergy_def, phaseTotalEnergy_def, phaseTotalEnergy_def,
    mixtureInternalEnergy_def, mixtureDensity_def]
  rw [mul_div_cancel₀ _ hρ]
  ring

/-- Semi-discrete finite-volume flux difference operator
$f_i = -\frac{1}{\Delta x}(\hat{\mathcal{F}}_{i+1/2} - \hat{\mathcal{F}}_{i-1/2})$. -/
noncomputable def fvSemiDiscreteRhs (Δx : ℝ) (fluxRight fluxLeft : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(1 / Δx) • (fluxRight - fluxLeft)

/-- Unfolding formula for `fvSemiDiscreteRhs`. -/
lemma fvSemiDiscreteRhs_def (Δx : ℝ) (fluxRight fluxLeft : Fin 3 → ℝ) :
    fvSemiDiscreteRhs Δx fluxRight fluxLeft = -(1 / Δx) • (fluxRight - fluxLeft) :=
  rfl

/-- Component evaluation of `fvSemiDiscreteRhs`. -/
@[simp, grind =]
lemma fvSemiDiscreteRhs_apply (Δx : ℝ) (fluxRight fluxLeft : Fin 3 → ℝ) (k : Fin 3) :
    fvSemiDiscreteRhs Δx fluxRight fluxLeft k = -(fluxRight k - fluxLeft k) / Δx := by
  simp [fvSemiDiscreteRhs_def, Pi.smul_apply, smul_eq_mul]
  ring

end HEM

/-! ### Tank Depressurization Model -/

section TankModel

/-- Convective heat transfer rate $\dot{Q}(T) = \eta A (T_{\mathrm{amb}} - T)$ into the tank. -/
def tankHeatTransfer (η A Tamb T : ℝ) : ℝ :=
  η * A * (Tamb - T)

/-- Unfolding formula for `tankHeatTransfer`. -/
lemma tankHeatTransfer_def (η A Tamb T : ℝ) :
    tankHeatTransfer η A Tamb T = η * A * (Tamb - T) :=
  rfl

/-- Valve discharge mass flow rate $\dot{m}(\rho, T) = K_v \sqrt{\rho (p - p_{\mathrm{amb}})}$. -/
noncomputable def tankMassFlowRate (Kv ρ p pamb : ℝ) : ℝ :=
  Kv * Real.sqrt (ρ * (p - pamb))

/-- Unfolding formula for `tankMassFlowRate`. -/
lemma tankMassFlowRate_def (Kv ρ p pamb : ℝ) :
    tankMassFlowRate Kv ρ p pamb = Kv * Real.sqrt (ρ * (p - pamb)) :=
  rfl

/-- Tank internal-energy balance right-hand side
$\frac{\mathrm{d}(\rho e)}{\mathrm{d}t} = (\dot{Q}(T) - \dot{m} h) / v$. -/
noncomputable def tankEnergyRhs (v Qdot mdot h : ℝ) : ℝ :=
  (Qdot - mdot * h) / v

/-- Unfolding formula for `tankEnergyRhs`. -/
lemma tankEnergyRhs_def (v Qdot mdot h : ℝ) :
    tankEnergyRhs v Qdot mdot h = (Qdot - mdot * h) / v :=
  rfl

/-- Two-component conservative ODE right-hand side
$f(U) = \frac{1}{v}[-\dot{m}, \dot{Q} - \dot{m} h]^{\mathsf{T}}$ for the tank model. -/
noncomputable def tankConservativeRhs (v Qdot mdot h : ℝ) : Fin 2 → ℝ :=
  (1 / v) • ![-mdot, Qdot - mdot * h]

/-- Unfolding formula for `tankConservativeRhs`. -/
lemma tankConservativeRhs_def (v Qdot mdot h : ℝ) :
    tankConservativeRhs v Qdot mdot h = (1 / v) • ![-mdot, Qdot - mdot * h] :=
  rfl

/-- Component evaluations of `tankConservativeRhs`. -/
@[simp, grind =]
lemma tankConservativeRhs_zero (v Qdot mdot h : ℝ) :
    tankConservativeRhs v Qdot mdot h 0 = -mdot / v := by
  simp [tankConservativeRhs_def, Pi.smul_apply, smul_eq_mul]
  ring

@[simp, grind =]
lemma tankConservativeRhs_one (v Qdot mdot h : ℝ) :
    tankConservativeRhs v Qdot mdot h 1 = tankEnergyRhs v Qdot mdot h := by
  simp [tankConservativeRhs_def, tankEnergyRhs_def, Pi.smul_apply, smul_eq_mul]
  ring

end TankModel

/-! ### Helmholtz Free-Energy Thermodynamics and UV-Flash -/

section HelmholtzThermodynamics

/-- Thermodynamic pressure $p(\rho, T) = \rho^2 (\partial \mathcal{A} / \partial \rho)_T$
derived from a specific Helmholtz free-energy potential $\mathcal{A}(\rho, T)$. -/
noncomputable def helmholtzPressure (A : ℝ → ℝ → ℝ) (ρ T : ℝ) : ℝ :=
  ρ ^ 2 * deriv (fun r ↦ A r T) ρ

/-- Unfolding formula for `helmholtzPressure`. -/
lemma helmholtzPressure_def (A : ℝ → ℝ → ℝ) (ρ T : ℝ) :
    helmholtzPressure A ρ T = ρ ^ 2 * deriv (fun r ↦ A r T) ρ :=
  rfl

/-- Specific entropy $s(\rho, T) = -(\partial \mathcal{A} / \partial T)_\rho$
derived from a specific Helmholtz free-energy potential $\mathcal{A}(\rho, T)$. -/
noncomputable def helmholtzEntropy (A : ℝ → ℝ → ℝ) (ρ T : ℝ) : ℝ :=
  -deriv (fun t ↦ A ρ t) T

/-- Unfolding formula for `helmholtzEntropy`. -/
lemma helmholtzEntropy_def (A : ℝ → ℝ → ℝ) (ρ T : ℝ) :
    helmholtzEntropy A ρ T = -deriv (fun t ↦ A ρ t) T :=
  rfl

/-- Specific internal energy
$e(\rho, T) = \mathcal{A}(\rho, T) - T (\partial \mathcal{A} / \partial T)_\rho$
derived from a specific Helmholtz free-energy potential $\mathcal{A}(\rho, T)$. -/
noncomputable def helmholtzInternalEnergy (A : ℝ → ℝ → ℝ) (ρ T : ℝ) : ℝ :=
  A ρ T - T * deriv (fun t ↦ A ρ t) T

/-- Unfolding formula for `helmholtzInternalEnergy`. -/
lemma helmholtzInternalEnergy_def (A : ℝ → ℝ → ℝ) (ρ T : ℝ) :
    helmholtzInternalEnergy A ρ T = A ρ T - T * deriv (fun t ↦ A ρ t) T :=
  rfl

/-- Specific enthalpy
$h(\rho, T) = \mathcal{A}(\rho, T) + \rho (\partial \mathcal{A} / \partial \rho)_T -
T (\partial \mathcal{A} / \partial T)_\rho$
derived from a specific Helmholtz free-energy potential $\mathcal{A}(\rho, T)$. -/
noncomputable def helmholtzEnthalpy (A : ℝ → ℝ → ℝ) (ρ T : ℝ) : ℝ :=
  A ρ T + ρ * deriv (fun r ↦ A r T) ρ - T * deriv (fun t ↦ A ρ t) T

/-- Unfolding formula for `helmholtzEnthalpy`. -/
lemma helmholtzEnthalpy_def (A : ℝ → ℝ → ℝ) (ρ T : ℝ) :
    helmholtzEnthalpy A ρ T =
      A ρ T + ρ * deriv (fun r ↦ A r T) ρ - T * deriv (fun t ↦ A ρ t) T :=
  rfl

/-- Specific Gibbs free energy $G(\rho, T) = h(\rho, T) - T s(\rho, T)$
derived from a specific Helmholtz free-energy potential $\mathcal{A}(\rho, T)$
(`\label{sec:thermodynamics}`, line 115). -/
noncomputable def helmholtzGibbsEnergy (A : ℝ → ℝ → ℝ) (ρ T : ℝ) : ℝ :=
  helmholtzEnthalpy A ρ T - T * helmholtzEntropy A ρ T

/-- Unfolding formula for `helmholtzGibbsEnergy`. -/
lemma helmholtzGibbsEnergy_def (A : ℝ → ℝ → ℝ) (ρ T : ℝ) :
    helmholtzGibbsEnergy A ρ T = helmholtzEnthalpy A ρ T - T * helmholtzEntropy A ρ T :=
  rfl

/-- Fundamental Helmholtz identity $\mathcal{A}(\rho, T) = e(\rho, T) - T s(\rho, T)$
(`\label{sec:thermodynamics}`, line 84). -/
theorem helmholtzFreeEnergy_eq_internal_sub_temp_mul_entropy (A : ℝ → ℝ → ℝ) (ρ T : ℝ) :
    A ρ T = helmholtzInternalEnergy A ρ T - T * helmholtzEntropy A ρ T := by
  rw [helmholtzInternalEnergy_def, helmholtzEntropy_def]
  ring

/-- Consistency of the Helmholtz enthalpy formula with
`PipeFlow.specificEnthalpy` ($h = e + p/\rho$) for any nonzero density `ρ ≠ 0`. -/
theorem helmholtzEnthalpy_eq_specificEnthalpy (A : ℝ → ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (T : ℝ) :
    helmholtzEnthalpy A ρ T =
      PipeFlow.specificEnthalpy (helmholtzInternalEnergy A ρ T)
        (helmholtzPressure A ρ T) ρ := by
  rw [helmholtzEnthalpy_def, PipeFlow.specificEnthalpy_def, helmholtzInternalEnergy_def,
    helmholtzPressure_def]
  have hdiv : ρ ^ 2 * deriv (fun r ↦ A r T) ρ / ρ = ρ * deriv (fun r ↦ A r T) ρ := by
    calc ρ ^ 2 * deriv (fun r ↦ A r T) ρ / ρ
        = ρ * (ρ * deriv (fun r ↦ A r T) ρ) / ρ := by ring
      _ = ρ * deriv (fun r ↦ A r T) ρ := mul_div_cancel_left₀ _ hρ
  rw [hdiv]
  ring

/-- Gibbs free energy expressed directly in terms of Helmholtz free energy and pressure:
$G(\rho, T) = \mathcal{A}(\rho, T) + p(\rho, T) / \rho$ for nonzero density `ρ ≠ 0`. -/
theorem helmholtzGibbsEnergy_eq_freeEnergy_add_pressure_div_density
    (A : ℝ → ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (T : ℝ) :
    helmholtzGibbsEnergy A ρ T = A ρ T + helmholtzPressure A ρ T / ρ := by
  rw [helmholtzGibbsEnergy_def, helmholtzEnthalpy_eq_specificEnthalpy A hρ T,
    PipeFlow.specificEnthalpy_def, helmholtzInternalEnergy_def, helmholtzEntropy_def]
  ring

/-- Unit-mass Helmholtz potential bridge to `PaperLib.Analysis.Thermodynamics.Basic`:
given specific Helmholtz potential $\mathcal{A}(\rho, T)$, define the extensive unit-mass
potential $A_{\mathrm{ext}}(T, V, \mathbf{N}) = N_0 \mathcal{A}(N_0 / V, T)$ on
$\mathbb{R} \times \mathbb{R} \times (\mathrm{Fin}\, 1 \to \mathbb{R})$. -/
noncomputable def extensiveUnitHelmholtz (A : ℝ → ℝ → ℝ) (T V : ℝ) (N : Fin 1 → ℝ) : ℝ :=
  N 0 * A (N 0 / V) T

/-- Unfolding formula for `extensiveUnitHelmholtz`. -/
lemma extensiveUnitHelmholtz_def (A : ℝ → ℝ → ℝ) (T V : ℝ) (N : Fin 1 → ℝ) :
    extensiveUnitHelmholtz A T V N = N 0 * A (N 0 / V) T :=
  rfl

/-- Bridge from `helmholtzEntropy` to `Thermodynamics.entropy` at unit mass (`N = ![1]`,
`V = 1 / ρ`, `ρ ≠ 0`). -/
theorem helmholtzEntropy_eq_thermodynamics_entropy (A : ℝ → ℝ → ℝ) (ρ T : ℝ) :
    helmholtzEntropy A ρ T = Thermodynamics.entropy (extensiveUnitHelmholtz A) T (1 / ρ) ![1] := by
  rw [helmholtzEntropy_def, Thermodynamics.entropy_def]
  have hfun : (fun t ↦ extensiveUnitHelmholtz A t (1 / ρ) ![1]) = fun t ↦ A ρ t := by
    ext t
    rw [extensiveUnitHelmholtz_def]
    simp
  rw [hfun]

/-- Bridge from `helmholtzInternalEnergy` to `Thermodynamics.internalEnergy` at unit mass
(`N = ![1]`, `V = 1 / ρ`, `ρ ≠ 0`). -/
theorem helmholtzInternalEnergy_eq_thermodynamics_internalEnergy (A : ℝ → ℝ → ℝ) (ρ T : ℝ) :
    helmholtzInternalEnergy A ρ T =
      Thermodynamics.internalEnergy (extensiveUnitHelmholtz A) T (1 / ρ) ![1] := by
  rw [Thermodynamics.internalEnergy_def, extensiveUnitHelmholtz_def,
    ← helmholtzEntropy_eq_thermodynamics_entropy A ρ T,
    helmholtzInternalEnergy_def, helmholtzEntropy_def]
  simp
  ring

/-- Bridge from `helmholtzPressure` to `Thermodynamics.pressure` at unit mass (`N = ![1]`,
`V = 1 / ρ`, `ρ ≠ 0`) whenever $r \mapsto \mathcal{A}(r, T)$ is differentiable at $\rho$. -/
theorem helmholtzPressure_eq_thermodynamics_pressure (A : ℝ → ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (T : ℝ) (hdiff : DifferentiableAt ℝ (fun r ↦ A r T) ρ) :
    helmholtzPressure A ρ T =
      Thermodynamics.pressure (extensiveUnitHelmholtz A) T (1 / ρ) ![1] := by
  rw [helmholtzPressure_def, Thermodynamics.pressure_def]
  have hinv : HasDerivAt (fun v ↦ (1 : ℝ) / v) (-ρ ^ 2) (1 / ρ) := by
    have hinv' := hasDerivAt_inv (one_div_ne_zero hρ)
    have hfun : (fun v : ℝ ↦ v⁻¹) = fun v ↦ (1 : ℝ) / v := by
      ext v
      simp [one_div]
    have hval : -((1 / ρ) ^ 2)⁻¹ = -ρ ^ 2 := by
      field_simp [hρ]
    rwa [hfun, hval] at hinv'
  have hdiff' : HasDerivAt (fun r ↦ A r T) (deriv (fun r ↦ A r T) ρ) (1 / (1 / ρ)) := by
    simpa [one_div_one_div] using hdiff.hasDerivAt
  have hslice : HasDerivAt (fun v ↦ extensiveUnitHelmholtz A T v ![1])
      (deriv (fun r ↦ A r T) ρ * (-ρ ^ 2)) (1 / ρ) := by
    have hcomp := hdiff'.comp (1 / ρ) hinv
    have heq : (fun v ↦ extensiveUnitHelmholtz A T v ![1]) =
        ((fun r ↦ A r T) ∘ fun v ↦ (1 : ℝ) / v) := by
      ext v
      simp [extensiveUnitHelmholtz_def]
    rwa [← heq] at hcomp
  rw [hslice.deriv]
  ring

/-- Bridge from `helmholtzEnthalpy` to `Thermodynamics.enthalpy` at unit mass (`N = ![1]`,
`V = 1 / ρ`, `ρ ≠ 0`). -/
theorem helmholtzEnthalpy_eq_thermodynamics_enthalpy (A : ℝ → ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (T : ℝ) (hdiff : DifferentiableAt ℝ (fun r ↦ A r T) ρ) :
    helmholtzEnthalpy A ρ T =
      Thermodynamics.enthalpy (extensiveUnitHelmholtz A) T (1 / ρ) ![1] := by
  rw [helmholtzEnthalpy_eq_specificEnthalpy A hρ T, PipeFlow.specificEnthalpy_def,
    Thermodynamics.enthalpy_def, helmholtzInternalEnergy_eq_thermodynamics_internalEnergy A ρ T,
    helmholtzPressure_eq_thermodynamics_pressure A hρ T hdiff]
  ring

/-- Bridge from `helmholtzGibbsEnergy` to `Thermodynamics.gibbsEnergy` at unit mass (`N = ![1]`,
`V = 1 / ρ`, `ρ ≠ 0`). -/
theorem helmholtzGibbsEnergy_eq_thermodynamics_gibbsEnergy (A : ℝ → ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (T : ℝ) (hdiff : DifferentiableAt ℝ (fun r ↦ A r T) ρ) :
    helmholtzGibbsEnergy A ρ T =
      Thermodynamics.gibbsEnergy (extensiveUnitHelmholtz A) T (1 / ρ) ![1] := by
  rw [helmholtzGibbsEnergy_eq_freeEnergy_add_pressure_div_density A hρ T,
    Thermodynamics.gibbsEnergy_def, extensiveUnitHelmholtz_def,
    helmholtzPressure_eq_thermodynamics_pressure A hρ T hdiff]
  simp
  ring

/-- Single-phase UV thermodynamic equilibrium constraint $e(\tilde{\rho}, T) = \tilde{e}$. -/
def IsSinglePhaseEquilibrium (e : ℝ → ℝ → ℝ) (ρTilde eTilde T : ℝ) : Prop :=
  e ρTilde T = eTilde

/-- Unfolding formula for `IsSinglePhaseEquilibrium`. -/
lemma isSinglePhaseEquilibrium_def (e : ℝ → ℝ → ℝ) (ρTilde eTilde T : ℝ) :
    IsSinglePhaseEquilibrium e ρTilde eTilde T = (e ρTilde T = eTilde) :=
  rfl

/-- Equivalence characterization of `IsSinglePhaseEquilibrium`. -/
@[simp, grind =]
lemma isSinglePhaseEquilibrium_iff (e : ℝ → ℝ → ℝ) (ρTilde eTilde T : ℝ) :
    IsSinglePhaseEquilibrium e ρTilde eTilde T ↔ e ρTilde T = eTilde :=
  Iff.rfl

/-- Four-equation pure-component two-phase UV-flash equilibrium system
for unknowns $(\alpha_g, \rho_g, \rho_l, T)$ at prescribed mixture density $\tilde{\rho}$ and
specific internal energy $\tilde{e}$:
1. $\alpha_g \rho_g + (1 - \alpha_g) \rho_l = \tilde{\rho}$,
2. $\alpha_g \rho_g e(\rho_g, T) + (1 - \alpha_g) \rho_l e(\rho_l, T) = \tilde{\rho} \tilde{e}$,
3. $p(\rho_g, T) = p(\rho_l, T)$,
4. $G(\rho_g, T) = G(\rho_l, T)$. -/
def IsFullTwoPhaseUVFlash (e p G : ℝ → ℝ → ℝ) (ρTilde eTilde αg ρg ρl T : ℝ) : Prop :=
  αg * ρg + (1 - αg) * ρl = ρTilde ∧
    αg * ρg * e ρg T + (1 - αg) * ρl * e ρl T = ρTilde * eTilde ∧
    p ρg T = p ρl T ∧
    G ρg T = G ρl T

/-- Unfolding formula for `IsFullTwoPhaseUVFlash`. -/
lemma isFullTwoPhaseUVFlash_def (e p G : ℝ → ℝ → ℝ) (ρTilde eTilde αg ρg ρl T : ℝ) :
    IsFullTwoPhaseUVFlash e p G ρTilde eTilde αg ρg ρl T =
      (αg * ρg + (1 - αg) * ρl = ρTilde ∧
        αg * ρg * e ρg T + (1 - αg) * ρl * e ρl T = ρTilde * eTilde ∧
        p ρg T = p ρl T ∧
        G ρg T = G ρl T) :=
  rfl

/-- Equivalence characterization of `IsFullTwoPhaseUVFlash`. -/
@[simp, grind =]
lemma isFullTwoPhaseUVFlash_iff (e p G : ℝ → ℝ → ℝ) (ρTilde eTilde αg ρg ρl T : ℝ) :
    IsFullTwoPhaseUVFlash e p G ρTilde eTilde αg ρg ρl T ↔
      αg * ρg + (1 - αg) * ρl = ρTilde ∧
        αg * ρg * e ρg T + (1 - αg) * ρl * e ρl T = ρTilde * eTilde ∧
        p ρg T = p ρl T ∧
        G ρg T = G ρl T :=
  Iff.rfl

/-- Two-phase regime indicator $\rho_g(T) < \rho < \rho_l(T)$ (`\label{sec:thermodynamics}`,
line 125, and `\label{sec:transition}`, line 95). -/
def IsTwoPhaseState (ρgSat ρlSat : ℝ → ℝ) (ρ T : ℝ) : Prop :=
  ρgSat T < ρ ∧ ρ < ρlSat T

/-- Unfolding formula for `IsTwoPhaseState`. -/
lemma isTwoPhaseState_def (ρgSat ρlSat : ℝ → ℝ) (ρ T : ℝ) :
    IsTwoPhaseState ρgSat ρlSat ρ T = (ρgSat T < ρ ∧ ρ < ρlSat T) :=
  rfl

/-- Equivalence characterization of `IsTwoPhaseState`. -/
@[simp, grind =]
lemma isTwoPhaseState_iff (ρgSat ρlSat : ℝ → ℝ) (ρ T : ℝ) :
    IsTwoPhaseState ρgSat ρlSat ρ T ↔ ρgSat T < ρ ∧ ρ < ρlSat T :=
  Iff.rfl

end HelmholtzThermodynamics

end Papers.arxiv_2408_09164
