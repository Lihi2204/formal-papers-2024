module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maren Hantke, Siegfried Müller, Aleksey
   Sikstel, Ferdinand Thein, "A survey on isothermal and isentropic Baer-Nunziato-type models",
   arXiv:2407.06919 (v1), https://arxiv.org/abs/2407.06919v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06919.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stiffened-Gas Thermodynamics, Relaxation Source Models, and Benchmark Witnesses

Formalizes Examples 2.1–2.4, Section 2.3 relaxation source models, and Section 5.2 benchmark
states (Tables 1–3) of Hantke, Müller,
Sikstel, and Thein (`arXiv:2407.06919v1`) under standard Lean axioms.

## Main declarations

* `stiffenedGasInternalEnergy`, `stiffenedGasPressure`, `stiffenedGasEntropy`,
  `stiffenedGasSoundSpeedSq`, `stiffenedGasFundamentalDeriv`, `stiffenedGasTempOfTauS`,
  `hasDerivAt_stiffenedGasInternalEnergy_tau`, `hasDerivAt_stiffenedGasInternalEnergy_s`,
  `stiffenedGasSoundSpeedSq_eq_thermo_deriv`, `stiffenedGasFundamentalDeriv_eq_isentropic`,
  `stiffenedGasFundamentalDeriv_isothermal_deriv_ne`.
* `isothermalSoundSpeed`, `isothermalPressure`, `isothermalEntropy`, `isothermalInternalEnergy`,
  `isothermalGibbsFreeEnergy`, `isothermalStiffenedGasEos`, `isentropicCoeffA`,
  `isentropicCoeffB`, `isentropicPressure`, `isentropicTemperature`, `isentropicInternalEnergy`,
  `isentropicStiffenedGasEos`, `idealGasMixtureChemPotential`.
* `pressureRelaxSources`, `velocityRelaxSources`, `herardMechanicalRelaxSources`,
  `chemRelaxTwoCompSources`, `chemRelaxThreeCompSources`, and conservation/equivalence theorems.
* `table1VaporParams`, `table1LiquidParams`, `table2VaporCompressionLeft`, `table3Params`,
  `table3LeftPrim`, `table3RightPrim`.

## Source correspondence

* , , ,
  , : `stiffenedGasInternalEnergy`,
  `stiffenedGasPressure`, `stiffenedGasEntropy`, `stiffenedGasSoundSpeedSq`,
  `stiffenedGasFundamentalDeriv`.
* , , ,
  : `isothermalSoundSpeed`, `isothermalPressure`,
  `isothermalEntropy`, `isothermalInternalEnergy`, `isothermalGibbsFreeEnergy`,
  `isothermalStiffenedGasEos`.
* , : `isentropicCoeffA`,
  `isentropicCoeffB`, `isentropicPressure`, `isentropicTemperature`, `isentropicInternalEnergy`,
  `isentropicStiffenedGasEos`.
* : `idealGasMixtureChemPotential`.
* : `pressureRelaxSources`, `velocityRelaxSources`,
  `herardMechanicalRelaxSources`, `chemRelaxTwoCompSources`, `chemRelaxThreeCompSources`.
* , ,
  : `table1VaporParams`, `table1LiquidParams`,
  `table2VaporCompressionLeft`, `table3Params`, `table3LeftPrim`, `table3RightPrim`.

## Formalization Notes

* In Section 2.2, `\eqref{eq:sound-fdt-T-rho-general}` (lines 355 and 390–396 of
  `baer-nunziato-barotrop-arXiv-v1.tex`, `arXiv:2407.06919v1`) writes
  $\mathcal{G}_k(\rho_k, T_k) = 1 + \frac{\rho_k}{2 c_k(\rho_k, T_k)}
  \frac{\partial c_k}{\partial \rho_k}(\rho_k, T_k)$ and states
  $\mathcal{G}_k = \frac{\gamma_k + 1}{2}$ for
  $c_k(\rho_k, T_k) = \sqrt{\gamma_k T_k c_{v,k}(\gamma_k - 1)}$. At fixed $T_k$,
  $\frac{\partial c_k}{\partial \rho_k} = 0$ gives $1 \ne \frac{\gamma_k + 1}{2}$ for
  $\gamma_k > 1$ (and the denominator carries an extra factor of $2$). Differentiating at
  constant entropy $s_k$ (`\eqref{eq:sound-fdt-s-rho}`) yields $\frac{\gamma_k + 1}{2}$
  (`stiffenedGasFundamentalDeriv_eq_isentropic` vs
  `stiffenedGasFundamentalDeriv_isothermal_deriv_ne`).
-/

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Examples 2.1–2.4: Stiffened gas thermodynamics and chemical potential -/

section StiffenedGasSection

/-- Specific internal energy $e(\rho, T) = c_v T + \pi / \rho + q$ of a stiffened gas. -/
def stiffenedGasInternalEnergy (sg : StiffenedGasParams) (ρ T : ℝ) : ℝ :=
  sg.cv * T + sg.pi / ρ + sg.q

theorem stiffenedGasInternalEnergy_def (sg : StiffenedGasParams) (ρ T : ℝ) :
    stiffenedGasInternalEnergy sg ρ T = sg.cv * T + sg.pi / ρ + sg.q := rfl

/-- Pressure $p(\rho, T) = \rho (\gamma - 1) c_v T - \pi$ of a stiffened gas. -/
def stiffenedGasPressure (sg : StiffenedGasParams) (ρ T : ℝ) : ℝ :=
  ρ * (sg.gamma - 1) * sg.cv * T - sg.pi

theorem stiffenedGasPressure_def (sg : StiffenedGasParams) (ρ T : ℝ) :
    stiffenedGasPressure sg ρ T = ρ * (sg.gamma - 1) * sg.cv * T - sg.pi := rfl

/-- Specific entropy $s(\rho, T)$ of a stiffened gas relative to $(T_{\mathrm{ref}},
\rho_{\mathrm{ref}})$. -/
def stiffenedGasEntropy (sg : StiffenedGasParams) (ρ T : ℝ) : ℝ :=
  sg.cv + sg.cv * Real.log (T / sg.Tref) + sg.q / sg.Tref -
    (sg.gamma - 1) * sg.cv * Real.log (ρ / sg.rhoref) - sg.pi / sg.rhoref / sg.Tref

theorem stiffenedGasEntropy_def (sg : StiffenedGasParams) (ρ T : ℝ) :
    stiffenedGasEntropy sg ρ T = sg.cv + sg.cv * Real.log (T / sg.Tref) + sg.q / sg.Tref -
      (sg.gamma - 1) * sg.cv * Real.log (ρ / sg.rhoref) - sg.pi / sg.rhoref / sg.Tref := rfl

/-- Squared adiabatic sound speed $c^2(T) = \gamma T c_v (\gamma - 1)$ of a stiffened gas. -/
def stiffenedGasSoundSpeedSq (sg : StiffenedGasParams) (T : ℝ) : ℝ :=
  sg.gamma * T * sg.cv * (sg.gamma - 1)

theorem stiffenedGasSoundSpeedSq_def (sg : StiffenedGasParams) (T : ℝ) :
    stiffenedGasSoundSpeedSq sg T = sg.gamma * T * sg.cv * (sg.gamma - 1) := rfl

/-- Isentropic fundamental derivative $\mathcal{G} = (\gamma + 1) / 2$ of a stiffened gas. -/
def stiffenedGasFundamentalDeriv (sg : StiffenedGasParams) : ℝ := (sg.gamma + 1) / 2

theorem stiffenedGasFundamentalDeriv_def (sg : StiffenedGasParams) :
    stiffenedGasFundamentalDeriv sg = (sg.gamma + 1) / 2 := rfl

theorem stiffenedGasSoundSpeedSq_pos (sg : StiffenedGasParams) {T : ℝ} (hT : 0 < T) :
    0 < stiffenedGasSoundSpeedSq sg T :=
  mul_pos (mul_pos (mul_pos sg.gamma_pos hT) sg.cv_pos) sg.gamma_sub_one_pos

theorem stiffenedGasFundamentalDeriv_pos (sg : StiffenedGasParams) :
    0 < stiffenedGasFundamentalDeriv sg := by
  rw [stiffenedGasFundamentalDeriv_def]; linarith [sg.one_lt_gamma]

/-- Temperature $T(\tau, s)$ obtained by inverting the stiffened-gas entropy relation at specific
volume $\tau > 0$ and specific entropy $s$. -/
def stiffenedGasTempOfTauS (sg : StiffenedGasParams) (τ s : ℝ) : ℝ :=
  sg.Tref * Real.exp ((s - sg.cv - sg.q / sg.Tref + sg.pi / sg.rhoref / sg.Tref) / sg.cv) *
    (τ * sg.rhoref) ^ (-(sg.gamma - 1))

theorem stiffenedGasTempOfTauS_def (sg : StiffenedGasParams) (τ s : ℝ) :
    stiffenedGasTempOfTauS sg τ s =
      sg.Tref * Real.exp ((s - sg.cv - sg.q / sg.Tref + sg.pi / sg.rhoref / sg.Tref) / sg.cv) *
        (τ * sg.rhoref) ^ (-(sg.gamma - 1)) := rfl

theorem stiffenedGasEntropy_tau_inv_tempOfTauS (sg : StiffenedGasParams) {τ : ℝ}
    (hτ : 0 < τ) (s : ℝ) : stiffenedGasEntropy sg τ⁻¹ (stiffenedGasTempOfTauS sg τ s) = s := by
  rw [stiffenedGasEntropy_def, stiffenedGasTempOfTauS_def]
  have htau_pos := mul_pos hτ sg.rhoref_pos
  have hdiv : sg.Tref * Real.exp ((s - sg.cv - sg.q / sg.Tref +
      sg.pi / sg.rhoref / sg.Tref) / sg.cv) * (τ * sg.rhoref) ^ (-(sg.gamma - 1)) / sg.Tref =
      Real.exp ((s - sg.cv - sg.q / sg.Tref + sg.pi / sg.rhoref / sg.Tref) / sg.cv) *
      (τ * sg.rhoref) ^ (-(sg.gamma - 1)) := by field_simp [sg.Tref_pos.ne']
  rw [hdiv, Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos htau_pos _).ne',
    Real.log_exp, Real.log_rpow htau_pos, show τ⁻¹ / sg.rhoref = (τ * sg.rhoref)⁻¹ by field_simp,
    Real.log_inv]
  field_simp [sg.cv_pos.ne']; ring

/-- Thermodynamic identity $\partial e / \partial \tau \rvert_s = -p$ for a stiffened gas. -/
theorem hasDerivAt_stiffenedGasInternalEnergy_tau (sg : StiffenedGasParams) {τ : ℝ}
    (hτ : 0 < τ) (s : ℝ) :
    HasDerivAt (fun t ↦ stiffenedGasInternalEnergy sg t⁻¹ (stiffenedGasTempOfTauS sg t s))
      (-stiffenedGasPressure sg τ⁻¹ (stiffenedGasTempOfTauS sg τ s)) τ := by
  set E0 := Real.exp ((s - sg.cv - sg.q / sg.Tref + sg.pi / sg.rhoref / sg.Tref) / sg.cv)
  have htau_pos := mul_pos hτ sg.rhoref_pos
  have hp := (Real.hasDerivAt_rpow_const (p := -(sg.gamma - 1)) (Or.inl htau_pos.ne')).comp τ
    ((hasDerivAt_id τ).mul_const sg.rhoref)
  have hpi : HasDerivAt (fun t ↦ sg.pi / t⁻¹) sg.pi τ := by
    rw [show (fun t : ℝ ↦ sg.pi / t⁻¹) = fun t ↦ sg.pi * t by ext t; simp [div_inv_eq_mul]]
    simpa using (hasDerivAt_id τ).const_mul sg.pi
  refine ((((hp.const_mul (sg.Tref * E0)).const_mul sg.cv).add hpi).add_const sg.q).congr_deriv ?_
  have hrpow : (τ * sg.rhoref) ^ (-(sg.gamma - 1) - 1) * (τ * sg.rhoref) =
      (τ * sg.rhoref) ^ (-(sg.gamma - 1)) := by
    conv_lhs => rhs; rw [← Real.rpow_one (τ * sg.rhoref)]
    rw [← Real.rpow_add htau_pos]; ring_nf
  have hsimp : sg.cv * (sg.Tref * E0 * ((-(sg.gamma - 1)) *
      (τ * sg.rhoref) ^ (-(sg.gamma - 1) - 1) * (1 * sg.rhoref))) + sg.pi =
    -(τ⁻¹ * (sg.gamma - 1) * sg.cv * (sg.Tref * E0 *
      ((τ * sg.rhoref) ^ (-(sg.gamma - 1) - 1) * (τ * sg.rhoref))) - sg.pi) := by
    field_simp [hτ.ne']; ring
  rw [stiffenedGasPressure_def, stiffenedGasTempOfTauS_def, ← hrpow]; exact hsimp

/-- Thermodynamic identity $\partial e / \partial s \rvert_\tau = T$ for a stiffened gas. -/
theorem hasDerivAt_stiffenedGasInternalEnergy_s (sg : StiffenedGasParams) (τ s : ℝ) :
    HasDerivAt (fun u ↦ stiffenedGasInternalEnergy sg τ⁻¹ (stiffenedGasTempOfTauS sg τ u))
      (stiffenedGasTempOfTauS sg τ s) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u - sg.cv - sg.q / sg.Tref + sg.pi / sg.rhoref / sg.Tref)
      1 s := by
    simpa using (((hasDerivAt_id s).sub_const sg.cv).sub_const (sg.q / sg.Tref)).add_const
      (sg.pi / sg.rhoref / sg.Tref)
  have hT := ((h1.div_const sg.cv).exp.const_mul sg.Tref).mul_const
    ((τ * sg.rhoref) ^ (-(sg.gamma - 1)))
  refine (((hT.const_mul sg.cv).add_const (sg.pi / τ⁻¹)).add_const sg.q).congr_deriv ?_
  rw [stiffenedGasTempOfTauS_def]; field_simp [sg.cv_pos.ne']

/-- Thermodynamic sound-speed formula
$c^2 = \partial_\rho p \rvert_T + \frac{T}{\rho^2 c_v} (\partial_T p \rvert_\rho)^2$
for a stiffened gas. -/
theorem stiffenedGasSoundSpeedSq_eq_thermo_deriv (sg : StiffenedGasParams) {ρ T : ℝ}
    (hρ : ρ ≠ 0) :
    HasDerivAt (fun r ↦ stiffenedGasPressure sg r T) ((sg.gamma - 1) * sg.cv * T) ρ ∧
      HasDerivAt (fun temp ↦ stiffenedGasPressure sg ρ temp) (ρ * (sg.gamma - 1) * sg.cv) T ∧
      ((sg.gamma - 1) * sg.cv * T +
        T / (ρ ^ 2 * sg.cv) * (ρ * (sg.gamma - 1) * sg.cv) ^ 2 =
        stiffenedGasSoundSpeedSq sg T) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [stiffenedGasPressure_def] using
      ((((hasDerivAt_id ρ).mul_const (sg.gamma - 1)).mul_const sg.cv).mul_const T).sub_const sg.pi
  · simpa [stiffenedGasPressure_def] using
      ((hasDerivAt_id T).const_mul (ρ * (sg.gamma - 1) * sg.cv)).sub_const sg.pi
  · rw [stiffenedGasSoundSpeedSq_def]; field_simp [hρ, sg.cv_pos.ne']; ring

/-- Counterexample witness showing that holding $T$ fixed in the literal density derivative
formula gives $1 \ne (\gamma + 1) / 2$ for every stiffened gas with $\gamma > 1$. -/
theorem stiffenedGasFundamentalDeriv_isothermal_deriv_ne (sg : StiffenedGasParams) (ρ T : ℝ) :
    1 + ρ / (2 * Real.sqrt (stiffenedGasSoundSpeedSq sg T)) *
        deriv (fun _ : ℝ ↦ Real.sqrt (stiffenedGasSoundSpeedSq sg T)) ρ ≠
      stiffenedGasFundamentalDeriv sg := by
  rw [deriv_const, mul_zero, add_zero, stiffenedGasFundamentalDeriv_def]; linarith [sg.one_lt_gamma]

/-- Differentiating $\rho c(\rho, T(\rho^{-1}, s))$ at constant entropy $s$ recovers
$\mathcal{G} = (\gamma + 1) / 2$ for a stiffened gas. -/
theorem stiffenedGasFundamentalDeriv_eq_isentropic (sg : StiffenedGasParams) {ρ : ℝ}
    (hρ : 0 < ρ) (s : ℝ) :
    let c_s : ℝ → ℝ := fun r ↦
      Real.sqrt (stiffenedGasSoundSpeedSq sg (stiffenedGasTempOfTauS sg r⁻¹ s))
    deriv (fun r ↦ r * c_s r) ρ / c_s ρ = stiffenedGasFundamentalDeriv sg := by
  intro c_s
  set K₀ := sg.gamma * (sg.Tref *
    Real.exp ((s - sg.cv - sg.q / sg.Tref + sg.pi / sg.rhoref / sg.Tref) / sg.cv)) *
    sg.cv * (sg.gamma - 1) * sg.rhoref ^ (-(sg.gamma - 1))
  have hK₀ : 0 < K₀ := mul_pos (mul_pos (mul_pos (mul_pos sg.gamma_pos
    (mul_pos sg.Tref_pos (Real.exp_pos _))) sg.cv_pos) sg.gamma_sub_one_pos)
    (Real.rpow_pos_of_pos sg.rhoref_pos _)
  have hc_eq : ∀ r > 0, c_s r = Real.sqrt K₀ * r ^ ((sg.gamma - 1) / 2) := by
    intro r hr
    have hprod : stiffenedGasSoundSpeedSq sg (stiffenedGasTempOfTauS sg r⁻¹ s) =
        K₀ * r ^ (sg.gamma - 1) := by
      rw [stiffenedGasSoundSpeedSq_def, stiffenedGasTempOfTauS_def,
        Real.mul_rpow (inv_pos.2 hr).le sg.rhoref_pos.le, Real.inv_rpow hr.le,
        ← Real.rpow_neg hr.le, neg_neg]; ring
    rw [show c_s r = Real.sqrt (stiffenedGasSoundSpeedSq sg (stiffenedGasTempOfTauS sg r⁻¹ s))
      from rfl, hprod, Real.sqrt_mul hK₀.le]
    conv_lhs => rhs; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le,
      show (sg.gamma - 1) * (1 / 2) = (sg.gamma - 1) / 2 by ring]
  have hrc_eq : ∀ r > 0, r * c_s r = Real.sqrt K₀ * r ^ ((sg.gamma + 1) / 2) := by
    intro r hr; rw [hc_eq r hr, show (sg.gamma + 1) / 2 = 1 + (sg.gamma - 1) / 2 by ring,
      Real.rpow_add hr, Real.rpow_one]; ring
  have hderiv : HasDerivAt (fun r ↦ r * c_s r)
      (Real.sqrt K₀ * (((sg.gamma + 1) / 2) * ρ ^ ((sg.gamma + 1) / 2 - 1))) ρ :=
    ((Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).const_mul (Real.sqrt K₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hρ) fun r hr ↦ hrc_eq r hr)
  rw [hderiv.deriv, hc_eq ρ hρ, stiffenedGasFundamentalDeriv_def,
    show (sg.gamma + 1) / 2 - 1 = (sg.gamma - 1) / 2 by ring]
  field_simp [(Real.sqrt_pos.2 hK₀).ne', (Real.rpow_pos_of_pos hρ _).ne']

/-- Constant isothermal sound speed $\tilde{c} = \sqrt{T_{\mathrm{ref}} c_v (\gamma - 1)}$. -/
def isothermalSoundSpeed (sg : StiffenedGasParams) : ℝ :=
  Real.sqrt (sg.Tref * sg.cv * (sg.gamma - 1))

theorem isothermalSoundSpeed_def (sg : StiffenedGasParams) :
    isothermalSoundSpeed sg = Real.sqrt (sg.Tref * sg.cv * (sg.gamma - 1)) := rfl

theorem isothermalSoundSpeed_pos (sg : StiffenedGasParams) : 0 < isothermalSoundSpeed sg :=
  Real.sqrt_pos.2 (mul_pos (mul_pos sg.Tref_pos sg.cv_pos) sg.gamma_sub_one_pos)

@[simp, grind =] theorem sq_isothermalSoundSpeed (sg : StiffenedGasParams) :
    isothermalSoundSpeed sg ^ 2 = sg.Tref * sg.cv * (sg.gamma - 1) :=
  Real.sq_sqrt (mul_pos (mul_pos sg.Tref_pos sg.cv_pos) sg.gamma_sub_one_pos).le

theorem stiffenedGasSoundSpeedSq_eq_gamma_mul_isothermal (sg : StiffenedGasParams) :
    stiffenedGasSoundSpeedSq sg sg.Tref = sg.gamma * isothermalSoundSpeed sg ^ 2 := by
  rw [stiffenedGasSoundSpeedSq_def, sq_isothermalSoundSpeed]; ring

/-- Isothermal stiffened-gas pressure $p(\rho) = \tilde{c}^2 \rho - \pi$. -/
def isothermalPressure (sg : StiffenedGasParams) (ρ : ℝ) : ℝ :=
  isothermalSoundSpeed sg ^ 2 * ρ - sg.pi

theorem isothermalPressure_def (sg : StiffenedGasParams) (ρ : ℝ) :
    isothermalPressure sg ρ = isothermalSoundSpeed sg ^ 2 * ρ - sg.pi := rfl

/-- Isothermal stiffened-gas specific entropy $s(\rho)$ at reference temperature
$T_{\mathrm{ref}}$. -/
def isothermalEntropy (sg : StiffenedGasParams) (ρ : ℝ) : ℝ :=
  -(sg.gamma - 1) * sg.cv * Real.log ((isothermalPressure sg ρ + sg.pi) / (sg.pref + sg.pi)) +
    sg.cv + sg.q / sg.Tref

theorem isothermalEntropy_def (sg : StiffenedGasParams) (ρ : ℝ) : isothermalEntropy sg ρ =
    -(sg.gamma - 1) * sg.cv * Real.log ((isothermalPressure sg ρ + sg.pi) / (sg.pref + sg.pi)) +
      sg.cv + sg.q / sg.Tref := rfl

/-- Isothermal stiffened-gas specific internal energy $e(\rho)$ normalized at saturation. -/
def isothermalInternalEnergy (sg : StiffenedGasParams) (ρ : ℝ) : ℝ :=
  sg.cv * sg.Tref + sg.pi / ρ + (sg.q - (sg.gamma - 1) * sg.cv * sg.Tref)

theorem isothermalInternalEnergy_def (sg : StiffenedGasParams) (ρ : ℝ) :
    isothermalInternalEnergy sg ρ =
      sg.cv * sg.Tref + sg.pi / ρ + (sg.q - (sg.gamma - 1) * sg.cv * sg.Tref) := rfl

/-- Isothermal stiffened-gas specific Gibbs free energy
$g(\rho) = (\gamma - 1) c_v T_{\mathrm{ref}} \ln\frac{p(\rho) + \pi}{p_{\mathrm{ref}} + \pi}$. -/
def isothermalGibbsFreeEnergy (sg : StiffenedGasParams) (ρ : ℝ) : ℝ :=
  (sg.gamma - 1) * sg.cv * sg.Tref *
    Real.log ((isothermalPressure sg ρ + sg.pi) / (sg.pref + sg.pi))

theorem isothermalGibbsFreeEnergy_def (sg : StiffenedGasParams) (ρ : ℝ) :
    isothermalGibbsFreeEnergy sg ρ = (sg.gamma - 1) * sg.cv * sg.Tref *
      Real.log ((isothermalPressure sg ρ + sg.pi) / (sg.pref + sg.pi)) := rfl

/-- Thermodynamic identity $e(\rho) - T_{\mathrm{ref}} s(\rho) + p(\rho) / \rho = g(\rho)$ for
an isothermal stiffened gas. -/
theorem isothermalInternalEnergy_sub_Tref_mul_entropy_add_pressure_div
    (sg : StiffenedGasParams) {ρ : ℝ} (hρ : 0 < ρ) :
    isothermalInternalEnergy sg ρ - sg.Tref * isothermalEntropy sg ρ +
      isothermalPressure sg ρ / ρ = isothermalGibbsFreeEnergy sg ρ := by
  rw [isothermalInternalEnergy_def, isothermalEntropy_def, isothermalPressure_def,
    isothermalGibbsFreeEnergy_def]
  change sg.cv * sg.Tref + sg.pi / ρ + (sg.q - (sg.gamma - 1) * sg.cv * sg.Tref) -
      sg.Tref * (-(sg.gamma - 1) * sg.cv *
        Real.log ((isothermalSoundSpeed sg ^ 2 * ρ - sg.pi + sg.pi) / (sg.pref + sg.pi)) +
        sg.cv + sg.q / sg.Tref) + (isothermalSoundSpeed sg ^ 2 * ρ - sg.pi) / ρ =
    (sg.gamma - 1) * sg.cv * sg.Tref *
      Real.log ((isothermalSoundSpeed sg ^ 2 * ρ - sg.pi + sg.pi) / (sg.pref + sg.pi))
  rw [sq_isothermalSoundSpeed]; field_simp [hρ.ne', sg.Tref_pos.ne']; ring

/-- Derivative of the isothermal Gibbs free energy: $g'(\rho) = \tilde{c}^2 / \rho$. -/
theorem hasDerivAt_isothermalGibbsFreeEnergy (sg : StiffenedGasParams) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (isothermalGibbsFreeEnergy sg) (isothermalSoundSpeed sg ^ 2 / ρ) ρ := by
  have hden := add_pos_of_pos_of_nonneg sg.pref_pos sg.pi_nonneg
  have hfun : isothermalGibbsFreeEnergy sg = fun r ↦ (sg.gamma - 1) * sg.cv * sg.Tref *
      Real.log (isothermalSoundSpeed sg ^ 2 / (sg.pref + sg.pi) * r) := by
    ext r; rw [isothermalGibbsFreeEnergy_def, isothermalPressure_def]; ring_nf
  rw [hfun]
  have harg : HasDerivAt (fun r ↦ isothermalSoundSpeed sg ^ 2 / (sg.pref + sg.pi) * r)
      (isothermalSoundSpeed sg ^ 2 / (sg.pref + sg.pi)) ρ := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id ρ).const_mul (isothermalSoundSpeed sg ^ 2 / (sg.pref + sg.pi))
  have hc_pos := sq_pos_of_pos (isothermalSoundSpeed_pos sg)
  refine ((harg.log (mul_pos (div_pos hc_pos hden) hρ).ne').const_mul
    ((sg.gamma - 1) * sg.cv * sg.Tref)).congr_deriv ?_
  rw [sq_isothermalSoundSpeed]
  have h1 := mul_pos (mul_pos sg.Tref_pos sg.cv_pos) sg.gamma_sub_one_pos
  field_simp [hden.ne', hρ.ne', h1.ne']

/-- Barotropic equation-of-state instance for an isothermal stiffened gas. -/
def isothermalStiffenedGasEos (sg : StiffenedGasParams) : BarotropicEos where
  pressure := isothermalPressure sg
  pressureDeriv _ := isothermalSoundSpeed sg ^ 2
  pressureSecondDeriv _ := 0
  internalEnergy ρ := isothermalSoundSpeed sg ^ 2 * Real.log ρ + sg.pi / ρ
  hasDerivAt_pressure ρ _ := by
    rw [show isothermalPressure sg = fun r ↦ isothermalSoundSpeed sg ^ 2 * r - sg.pi from
      funext (isothermalPressure_def sg)]
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id ρ).const_mul (isothermalSoundSpeed sg ^ 2)).sub_const sg.pi
  hasDerivAt_pressureDeriv ρ _ := hasDerivAt_const ρ _
  hasDerivAt_internalEnergy ρ hρ := by
    refine (((Real.hasDerivAt_log hρ.ne').const_mul (isothermalSoundSpeed sg ^ 2)).add
      ((hasDerivAt_inv hρ.ne').const_mul sg.pi)).congr_deriv ?_
    rw [isothermalPressure_def]; field_simp [hρ.ne']; ring
  pressureDeriv_pos _ _ := sq_pos_of_pos (isothermalSoundSpeed_pos sg)
  fundamentalDeriv_pos ρ _ := by rw [fundamentalDeriv_def, mul_zero, add_zero]; exact zero_lt_one

@[simp, grind =] theorem isothermalStiffenedGasEos_pressure (sg : StiffenedGasParams) (ρ : ℝ) :
    (isothermalStiffenedGasEos sg).pressure ρ = isothermalPressure sg ρ := rfl

@[simp, grind =] theorem isothermalStiffenedGasEos_soundSpeed (sg : StiffenedGasParams) (ρ : ℝ) :
    (isothermalStiffenedGasEos sg).soundSpeed ρ = isothermalSoundSpeed sg :=
  Real.sqrt_sq (isothermalSoundSpeed_pos sg).le

@[simp, grind =] theorem isothermalStiffenedGasEos_fundamentalDeriv (sg : StiffenedGasParams)
    (ρ : ℝ) : fundamentalDeriv (isothermalStiffenedGasEos sg).pressureDeriv
      (isothermalStiffenedGasEos sg).pressureSecondDeriv ρ = 1 := by
  have h2 : (isothermalStiffenedGasEos sg).pressureSecondDeriv ρ = 0 := rfl
  rw [fundamentalDeriv_def, h2, mul_zero, add_zero]

/-- Isentropic pressure coefficient $A_k$ determined by reference state $(p_0, T_0)$. -/
def isentropicCoeffA (sg : StiffenedGasParams) (p0 T0 : ℝ) : ℝ :=
  T0 ^ sg.gamma / (p0 + sg.pi) ^ (sg.gamma - 1) * (sg.cv * (sg.gamma - 1)) ^ sg.gamma

theorem isentropicCoeffA_def (sg : StiffenedGasParams) (p0 T0 : ℝ) : isentropicCoeffA sg p0 T0 =
    T0 ^ sg.gamma / (p0 + sg.pi) ^ (sg.gamma - 1) * (sg.cv * (sg.gamma - 1)) ^ sg.gamma := rfl

/-- Isentropic temperature coefficient $B_k$ determined by reference state $(p_0, T_0)$. -/
def isentropicCoeffB (sg : StiffenedGasParams) (p0 T0 : ℝ) : ℝ :=
  T0 ^ sg.gamma / (p0 + sg.pi) ^ (sg.gamma - 1) * (sg.cv * (sg.gamma - 1)) ^ (sg.gamma - 1)

theorem isentropicCoeffB_def (sg : StiffenedGasParams) (p0 T0 : ℝ) : isentropicCoeffB sg p0 T0 =
    T0 ^ sg.gamma / (p0 + sg.pi) ^ (sg.gamma - 1) * (sg.cv * (sg.gamma - 1)) ^ (sg.gamma - 1) :=
  rfl

theorem isentropicCoeffA_pos (sg : StiffenedGasParams) {p0 T0 : ℝ}
    (hp0 : 0 < p0 + sg.pi) (hT0 : 0 < T0) : 0 < isentropicCoeffA sg p0 T0 :=
  mul_pos (div_pos (Real.rpow_pos_of_pos hT0 _) (Real.rpow_pos_of_pos hp0 _))
    (Real.rpow_pos_of_pos (mul_pos sg.cv_pos sg.gamma_sub_one_pos) _)

theorem isentropicCoeffA_eq_mul_coeffB (sg : StiffenedGasParams) (p0 T0 : ℝ) :
    isentropicCoeffA sg p0 T0 = sg.cv * (sg.gamma - 1) * isentropicCoeffB sg p0 T0 := by
  have hpow : (sg.cv * (sg.gamma - 1)) ^ (sg.gamma - 1) * (sg.cv * (sg.gamma - 1)) =
      (sg.cv * (sg.gamma - 1)) ^ sg.gamma := by
    conv_lhs => rhs; rw [← Real.rpow_one (sg.cv * (sg.gamma - 1))]
    rw [← Real.rpow_add (mul_pos sg.cv_pos sg.gamma_sub_one_pos), sub_add_cancel]
  rw [isentropicCoeffA_def, isentropicCoeffB_def, ← hpow]; ring

/-- Isentropic stiffened-gas pressure $p(\rho) = A \rho^\gamma - \pi$. -/
def isentropicPressure (sg : StiffenedGasParams) (p0 T0 ρ : ℝ) : ℝ :=
  isentropicCoeffA sg p0 T0 * ρ ^ sg.gamma - sg.pi

theorem isentropicPressure_def (sg : StiffenedGasParams) (p0 T0 ρ : ℝ) :
    isentropicPressure sg p0 T0 ρ = isentropicCoeffA sg p0 T0 * ρ ^ sg.gamma - sg.pi := rfl

/-- Isentropic stiffened-gas temperature $T(\rho) = B \rho^{\gamma - 1}$. -/
def isentropicTemperature (sg : StiffenedGasParams) (p0 T0 ρ : ℝ) : ℝ :=
  isentropicCoeffB sg p0 T0 * ρ ^ (sg.gamma - 1)

theorem isentropicTemperature_def (sg : StiffenedGasParams) (p0 T0 ρ : ℝ) :
    isentropicTemperature sg p0 T0 ρ = isentropicCoeffB sg p0 T0 * ρ ^ (sg.gamma - 1) := rfl

/-- Isentropic stiffened-gas specific internal energy $e(\rho)$. -/
def isentropicInternalEnergy (sg : StiffenedGasParams) (p0 T0 ρ : ℝ) : ℝ :=
  sg.cv * isentropicTemperature sg p0 T0 ρ + sg.pi / ρ +
    (sg.q - (sg.gamma - 1) * sg.cv * sg.Tref)

theorem isentropicInternalEnergy_def (sg : StiffenedGasParams) (p0 T0 ρ : ℝ) :
    isentropicInternalEnergy sg p0 T0 ρ = sg.cv * isentropicTemperature sg p0 T0 ρ + sg.pi / ρ +
      (sg.q - (sg.gamma - 1) * sg.cv * sg.Tref) := rfl

private theorem isentropic_fundamentalDeriv_aux (sg : StiffenedGasParams) {A ρ : ℝ}
    (hA : 0 < A) (hρ : 0 < ρ) : fundamentalDeriv (fun r ↦ A * sg.gamma * r ^ (sg.gamma - 1))
      (fun r ↦ A * sg.gamma * (sg.gamma - 1) * r ^ (sg.gamma - 2)) ρ = (sg.gamma + 1) / 2 := by
  rw [fundamentalDeriv_def]
  have hrpow := Real.rpow_pos_of_pos hρ (sg.gamma - 1)
  have hmul : ρ * ρ ^ (sg.gamma - 2) = ρ ^ (sg.gamma - 1) := by
    rw [show sg.gamma - 1 = 1 + (sg.gamma - 2) by ring, Real.rpow_add hρ, Real.rpow_one]
  calc 1 + ρ / (2 * (A * sg.gamma * ρ ^ (sg.gamma - 1))) *
        (A * sg.gamma * (sg.gamma - 1) * ρ ^ (sg.gamma - 2))
    _ = 1 + (A * sg.gamma * (sg.gamma - 1) * (ρ * ρ ^ (sg.gamma - 2))) /
        (2 * (A * sg.gamma * ρ ^ (sg.gamma - 1))) := by ring
    _ = 1 + (A * sg.gamma * (sg.gamma - 1) * ρ ^ (sg.gamma - 1)) /
        (2 * (A * sg.gamma * ρ ^ (sg.gamma - 1))) := by rw [hmul]
    _ = (sg.gamma + 1) / 2 := by field_simp [hA.ne', sg.gamma_pos.ne', hrpow.ne']; ring

/-- Barotropic equation-of-state instance for an isentropic stiffened gas. -/
def isentropicStiffenedGasEos (sg : StiffenedGasParams) (p0 T0 : ℝ)
    (hp0 : 0 < p0 + sg.pi) (hT0 : 0 < T0) : BarotropicEos where
  pressure := isentropicPressure sg p0 T0
  pressureDeriv ρ := isentropicCoeffA sg p0 T0 * sg.gamma * ρ ^ (sg.gamma - 1)
  pressureSecondDeriv ρ :=
    isentropicCoeffA sg p0 T0 * sg.gamma * (sg.gamma - 1) * ρ ^ (sg.gamma - 2)
  internalEnergy := isentropicInternalEnergy sg p0 T0
  hasDerivAt_pressure ρ hρ := by
    refine (((Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).const_mul
      (isentropicCoeffA sg p0 T0)).sub_const sg.pi).congr_deriv ?_; ring
  hasDerivAt_pressureDeriv ρ hρ := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).const_mul
      (isentropicCoeffA sg p0 T0 * sg.gamma)).congr_deriv ?_
    rw [show sg.gamma - 1 - 1 = sg.gamma - 2 by ring]; ring
  hasDerivAt_internalEnergy ρ hρ := by
    have h1 := ((Real.hasDerivAt_rpow_const (p := sg.gamma - 1) (Or.inl hρ.ne')).const_mul
      (isentropicCoeffB sg p0 T0)).const_mul sg.cv
    refine ((h1.add ((hasDerivAt_inv hρ.ne').const_mul sg.pi)).add_const _).congr_deriv ?_
    rw [isentropicPressure_def, isentropicCoeffA_eq_mul_coeffB]
    have hrpow : ρ ^ (sg.gamma - 1 - 1) * ρ ^ 2 = ρ ^ sg.gamma := by
      rw [← Real.rpow_two ρ, ← Real.rpow_add hρ]; ring_nf
    rw [← hrpow]; field_simp [hρ.ne']; ring
  pressureDeriv_pos ρ hρ :=
    mul_pos (mul_pos (isentropicCoeffA_pos sg hp0 hT0) sg.gamma_pos) (Real.rpow_pos_of_pos hρ _)
  fundamentalDeriv_pos ρ hρ := by
    rw [isentropic_fundamentalDeriv_aux sg (isentropicCoeffA_pos sg hp0 hT0) hρ]
    linarith [sg.one_lt_gamma]

@[simp, grind =] theorem isentropicStiffenedGasEos_pressure (sg : StiffenedGasParams) (p0 T0 : ℝ)
    (hp0 : 0 < p0 + sg.pi) (hT0 : 0 < T0) (ρ : ℝ) :
    (isentropicStiffenedGasEos sg p0 T0 hp0 hT0).pressure ρ = isentropicPressure sg p0 T0 ρ := rfl

theorem isentropicStiffenedGasEos_soundSpeed (sg : StiffenedGasParams) (p0 T0 : ℝ)
    (hp0 : 0 < p0 + sg.pi) (hT0 : 0 < T0) (ρ : ℝ) :
    (isentropicStiffenedGasEos sg p0 T0 hp0 hT0).soundSpeed ρ =
      Real.sqrt (sg.gamma * isentropicCoeffA sg p0 T0 * ρ ^ (sg.gamma - 1)) := by
  rw [BarotropicEos.soundSpeed_def, ConservationLaw.soundSpeed_def]
  have h1 : (isentropicStiffenedGasEos sg p0 T0 hp0 hT0).pressureDeriv ρ =
      isentropicCoeffA sg p0 T0 * sg.gamma * ρ ^ (sg.gamma - 1) := rfl
  rw [h1, mul_comm (isentropicCoeffA sg p0 T0) sg.gamma]

theorem isentropicStiffenedGasEos_fundamentalDeriv (sg : StiffenedGasParams) (p0 T0 : ℝ)
    (hp0 : 0 < p0 + sg.pi) (hT0 : 0 < T0) {ρ : ℝ} (hρ : 0 < ρ) :
    fundamentalDeriv (isentropicStiffenedGasEos sg p0 T0 hp0 hT0).pressureDeriv
      (isentropicStiffenedGasEos sg p0 T0 hp0 hT0).pressureSecondDeriv ρ = (sg.gamma + 1) / 2 :=
  isentropic_fundamentalDeriv_aux sg (isentropicCoeffA_pos sg hp0 hT0) hρ

/-- Chemical potential $\mu_k$ of component $k$ in a binary mixture of isothermal ideal gases
(Example 2.4). -/
def idealGasMixtureChemPotential (sgk sgj : StiffenedGasParams) (αk ρk αj ρj : ℝ) : ℝ :=
  isothermalGibbsFreeEnergy sgk ρk + (sgk.gamma - 1) * sgk.cv * sgk.Tref *
    Real.log ((αk * isothermalPressure sgk ρk) /
      (αk * isothermalPressure sgk ρk + αj * isothermalPressure sgj ρj))

theorem idealGasMixtureChemPotential_def (sgk sgj : StiffenedGasParams) (αk ρk αj ρj : ℝ) :
    idealGasMixtureChemPotential sgk sgj αk ρk αj ρj =
      isothermalGibbsFreeEnergy sgk ρk + (sgk.gamma - 1) * sgk.cv * sgk.Tref *
        Real.log ((αk * isothermalPressure sgk ρk) /
          (αk * isothermalPressure sgk ρk + αj * isothermalPressure sgj ρj)) := rfl

/-- When the second gas vanishes ($\alpha_j = 0$), the mixture chemical potential reduces to the
pure-phase Gibbs free energy. -/
theorem idealGasMixtureChemPotential_pure (sgk sgj : StiffenedGasParams)
    {αk ρk αj ρj : ℝ} (hαj : αj = 0) (hpk : αk * isothermalPressure sgk ρk ≠ 0) :
    idealGasMixtureChemPotential sgk sgj αk ρk αj ρj = isothermalGibbsFreeEnergy sgk ρk := by
  rw [idealGasMixtureChemPotential_def, hαj, zero_mul, add_zero, div_self hpk, Real.log_one,
    mul_zero, add_zero]

end StiffenedGasSection

/-! ### Section 2.3: Relaxation source terms and conservation laws -/

section RelaxationSourcesSection

/-- Pressure relaxation source terms (`\eqref{pres-relax-comp}`). -/
def pressureRelaxSources {K d : ℕ} (θp : ℝ) (α p : Fin K → ℝ) : RelaxationSources K d where
  sourceAlpha k := θp * α k * (p k - mixturePressure α p)
  sourceMass _ := 0
  sourceMomentum _ := 0
  sourceEnergy k := θp * α k * mixturePressure α p * (mixturePressure α p - p k)

theorem pressureRelaxSources_def {K d : ℕ} (θp : ℝ) (α p : Fin K → ℝ) :
    pressureRelaxSources (d := d) θp α p =
      { sourceAlpha := fun k ↦ θp * α k * (p k - mixturePressure α p)
        sourceMass := fun _ ↦ 0
        sourceMomentum := fun _ ↦ 0
        sourceEnergy := fun k ↦ θp * α k * mixturePressure α p * (mixturePressure α p - p k) } :=
  rfl

/-- Pressure relaxation sources satisfy all conservation constraints when $\sum_k \alpha_k = 1$. -/
theorem isConservativeSource_pressureRelaxSources {K d : ℕ} (θp : ℝ) {α p : Fin K → ℝ}
    (hα : ∑ k, α k = 1) : IsConservativeSource (pressureRelaxSources (d := d) θp α p) := by
  rw [isConservativeSource_iff, pressureRelaxSources_def]
  refine ⟨?_, by simp, by simp, ?_⟩
  · have h1 : (∑ k : Fin K, θp * α k * (p k - mixturePressure α p)) =
        θp * (∑ k : Fin K, α k * p k - (∑ k : Fin K, α k) * mixturePressure α p) := by
      simp_rw [mul_sub, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, hα, one_mul, ← mixturePressure_def, sub_self, mul_zero]
  · have ht : ∀ k : Fin K, θp * α k * mixturePressure α p * (mixturePressure α p - p k) =
        θp * mixturePressure α p * (α k * mixturePressure α p) -
          θp * mixturePressure α p * (α k * p k) := fun k ↦ by ring
    have h2 : (∑ k : Fin K, θp * α k * mixturePressure α p * (mixturePressure α p - p k)) =
        θp * mixturePressure α p * ((∑ k : Fin K, α k) * mixturePressure α p) -
          θp * mixturePressure α p * ∑ k : Fin K, α k * p k := by
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h2, hα, one_mul, ← mixturePressure_def, sub_self]

/-- Velocity relaxation source terms (`\eqref{velo-relax-comp}`). -/
def velocityRelaxSources {K d : ℕ} (θv : ℝ) (w : PrimitiveState K d) : RelaxationSources K d where
  sourceAlpha _ := 0
  sourceMass _ := 0
  sourceMomentum k := (θv * (w.alpha k * w.rho k)) • (mixtureVelocity w - w.vel k)
  sourceEnergy k :=
    θv * (w.alpha k * w.rho k) * inner ℝ (mixtureVelocity w) (mixtureVelocity w - w.vel k)

theorem velocityRelaxSources_def {K d : ℕ} (θv : ℝ) (w : PrimitiveState K d) :
    velocityRelaxSources θv w =
      { sourceAlpha := fun _ ↦ 0
        sourceMass := fun _ ↦ 0
        sourceMomentum := fun k ↦ (θv * (w.alpha k * w.rho k)) • (mixtureVelocity w - w.vel k)
        sourceEnergy := fun k ↦ θv * (w.alpha k * w.rho k) *
          inner ℝ (mixtureVelocity w) (mixtureVelocity w - w.vel k) } := rfl

private theorem sum_velocityRelax_momentum {K d : ℕ} (θv : ℝ) (w : PrimitiveState K d)
    (hρ : mixtureDensity w ≠ 0) :
    ∑ k : Fin K, (θv * (w.alpha k * w.rho k)) • (mixtureVelocity w - w.vel k) = 0 := by
  have h1 : ∀ k : Fin K, (θv * (w.alpha k * w.rho k)) • (mixtureVelocity w - w.vel k) =
      θv • ((w.alpha k * w.rho k) • mixtureVelocity w - (w.alpha k * w.rho k) • w.vel k) := by
    intro k; rw [smul_sub, mul_smul]; nth_rw 2 [mul_smul]; rw [← smul_sub]
  simp_rw [h1, ← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← mixtureDensity_def, ← mixtureMomentum_def, mixtureDensity_smul_mixtureVelocity w hρ,
    sub_self, smul_zero]

/-- Velocity relaxation sources satisfy all conservation constraints when $\rho \ne 0$. -/
theorem isConservativeSource_velocityRelaxSources {K d : ℕ} (θv : ℝ)
    {w : PrimitiveState K d} (hρ : mixtureDensity w ≠ 0) :
    IsConservativeSource (velocityRelaxSources θv w) := by
  rw [isConservativeSource_iff, velocityRelaxSources_def]
  have hmom := sum_velocityRelax_momentum θv w hρ
  refine ⟨by simp, by simp, hmom, ?_⟩
  have hinner : (∑ k : Fin K,
      θv * (w.alpha k * w.rho k) * inner ℝ (mixtureVelocity w) (mixtureVelocity w - w.vel k)) =
      inner ℝ (mixtureVelocity w)
        (∑ k : Fin K, (θv * (w.alpha k * w.rho k)) • (mixtureVelocity w - w.vel k)) := by
    rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm]
  rw [hinner, hmom, inner_zero_right]

/-- General pairwise mechanical relaxation source terms of Hérard
(`\eqref{pres-relax-comp-herard}`, `\eqref{velo-relax-comp-herard}`). -/
def herardMechanicalRelaxSources {K d : ℕ} (θp θv : ℝ)
    (dCoeff eCoeff : Fin K → Fin K → ℝ) (p : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) : RelaxationSources K d where
  sourceAlpha k := θp * ∑ l, dCoeff k l * (p k - p l)
  sourceMass _ := 0
  sourceMomentum k := θv • ∑ l, eCoeff k l • (v l - v k)
  sourceEnergy _ := 0

theorem herardMechanicalRelaxSources_def {K d : ℕ} (θp θv : ℝ)
    (dCoeff eCoeff : Fin K → Fin K → ℝ) (p : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    herardMechanicalRelaxSources θp θv dCoeff eCoeff p v =
      { sourceAlpha := fun k ↦ θp * ∑ l, dCoeff k l * (p k - p l)
        sourceMass := fun _ ↦ 0
        sourceMomentum := fun k ↦ θv • ∑ l, eCoeff k l • (v l - v k)
        sourceEnergy := fun _ ↦ 0 } := rfl

/-- Symmetric pairwise coefficients ensure Hérard mechanical relaxation sources are conservative. -/
theorem isConservativeSource_herardMechanicalRelaxSources {K d : ℕ} (θp θv : ℝ)
    {dCoeff eCoeff : Fin K → Fin K → ℝ}
    (hd : ∀ k l, dCoeff k l = dCoeff l k) (he : ∀ k l, eCoeff k l = eCoeff l k)
    (p : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsConservativeSource (herardMechanicalRelaxSources θp θv dCoeff eCoeff p v) := by
  rw [isConservativeSource_iff, herardMechanicalRelaxSources_def]
  refine ⟨?_, by simp, ?_, by simp⟩
  · rw [← Finset.mul_sum]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hswap : (∑ k : Fin K, ∑ l : Fin K, dCoeff k l * p l) =
        ∑ k : Fin K, ∑ l : Fin K, dCoeff k l * p k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hd l k]
    rw [hswap, sub_self, mul_zero]
  · rw [← Finset.smul_sum]; simp_rw [smul_sub, Finset.sum_sub_distrib]
    have hswap : (∑ k : Fin K, ∑ l : Fin K, eCoeff k l • v l) =
        ∑ k : Fin K, ∑ l : Fin K, eCoeff k l • v k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [he l k]
    rw [hswap, sub_self, smul_zero]

/-- Choosing $d_{k,l} = \alpha_k \alpha_l$ specializes Hérard pressure relaxation to
`pressureRelaxSources`. -/
theorem pressureRelaxSources_eq_herard {K d : ℕ} (θp : ℝ) {α p : Fin K → ℝ}
    (hα : ∑ k, α k = 1) (eCoeff : Fin K → Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    let H := herardMechanicalRelaxSources θp 0 (fun k l ↦ α k * α l) eCoeff p v
    let P := pressureRelaxSources (d := d) θp α p
    H.sourceAlpha = P.sourceAlpha ∧ H.sourceMass = P.sourceMass ∧
      H.sourceMomentum = P.sourceMomentum := by
  refine ⟨?_, rfl, ?_⟩
  · ext k; rw [herardMechanicalRelaxSources_def, pressureRelaxSources_def]
    have hsum : (∑ l : Fin K, α k * α l * (p k - p l)) = α k * (p k - mixturePressure α p) := by
      have h1 : ∀ l : Fin K, α k * α l * (p k - p l) =
          α k * (α l * p k) - α k * (α l * p l) := fun l ↦ by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hα, one_mul,
        ← mixturePressure_def]; ring
    dsimp only; rw [hsum, mul_assoc]
  · ext k; simp [herardMechanicalRelaxSources_def, pressureRelaxSources_def]

/-- Choosing $e_{k,l} = \alpha_k \rho_k \alpha_l \rho_l / \rho$ specializes Hérard velocity
relaxation to `velocityRelaxSources`. -/
theorem velocityRelaxSources_eq_herard {K d : ℕ} (θv : ℝ) {w : PrimitiveState K d}
    (hρ : mixtureDensity w ≠ 0) (dCoeff : Fin K → Fin K → ℝ) (p : Fin K → ℝ) :
    let H := herardMechanicalRelaxSources 0 θv dCoeff
      (fun k l ↦ (w.alpha k * w.rho k) * (w.alpha l * w.rho l) / mixtureDensity w) p w.vel
    let V := velocityRelaxSources θv w
    H.sourceAlpha = V.sourceAlpha ∧ H.sourceMass = V.sourceMass ∧
      H.sourceMomentum = V.sourceMomentum := by
  refine ⟨?_, rfl, ?_⟩
  · ext k; simp [herardMechanicalRelaxSources_def, velocityRelaxSources_def]
  · ext k; rw [herardMechanicalRelaxSources_def, velocityRelaxSources_def]; dsimp only
    set mk := w.alpha k * w.rho k
    have hsum : (∑ l : Fin K,
        (mk * (w.alpha l * w.rho l) / mixtureDensity w) • (w.vel l - w.vel k)) =
        mk • (mixtureVelocity w - w.vel k) := by
      have hterm : ∀ l : Fin K,
          (mk * (w.alpha l * w.rho l) / mixtureDensity w) • (w.vel l - w.vel k) =
          (mk * (mixtureDensity w)⁻¹) • ((w.alpha l * w.rho l) • w.vel l) -
            ((mk / mixtureDensity w) * (w.alpha l * w.rho l)) • w.vel k := by
        intro l
        have h1 : mk * (w.alpha l * w.rho l) / mixtureDensity w =
            (mk * (mixtureDensity w)⁻¹) * (w.alpha l * w.rho l) := by ring
        have h2 : mk * (w.alpha l * w.rho l) / mixtureDensity w =
            (mk / mixtureDensity w) * (w.alpha l * w.rho l) := by ring
        rw [smul_sub]; conv_lhs => lhs; rw [h1, mul_smul]
        conv_lhs => rhs; rw [h2]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
        ← Finset.mul_sum, ← mixtureMomentum_def, ← mixtureDensity_def, div_mul_cancel₀ mk hρ,
        mul_comm mk (mixtureDensity w)⁻¹, mul_smul, smul_comm (mixtureDensity w)⁻¹ mk,
        ← mixtureVelocity_def, ← smul_sub]
    rw [hsum, ← mul_smul]

/-- Chemical-potential relaxation source terms for a two-component mixture
(`\eqref{mass-relax-two-comp}`). -/
def chemRelaxTwoCompSources {d : ℕ} (θμ mdot varrho eps : ℝ)
    (vhat : EuclideanSpace ℝ (Fin d)) : RelaxationSources 2 d where
  sourceAlpha k := if k.val = 0 then θμ * (mdot / varrho) else -(θμ * (mdot / varrho))
  sourceMass k := if k.val = 0 then θμ * mdot else -(θμ * mdot)
  sourceMomentum k := if k.val = 0 then (θμ * mdot) • vhat else -((θμ * mdot) • vhat)
  sourceEnergy k := if k.val = 0 then θμ * mdot * (eps + ‖vhat‖ ^ 2 / 2)
    else -(θμ * mdot * (eps + ‖vhat‖ ^ 2 / 2))

theorem chemRelaxTwoCompSources_def {d : ℕ} (θμ mdot varrho eps : ℝ)
    (vhat : EuclideanSpace ℝ (Fin d)) :
    chemRelaxTwoCompSources θμ mdot varrho eps vhat =
      { sourceAlpha := fun k ↦ if k.val = 0 then θμ * (mdot / varrho) else -(θμ * (mdot / varrho))
        sourceMass := fun k ↦ if k.val = 0 then θμ * mdot else -(θμ * mdot)
        sourceMomentum := fun k ↦ if k.val = 0 then (θμ * mdot) • vhat else -((θμ * mdot) • vhat)
        sourceEnergy := fun k ↦ if k.val = 0 then θμ * mdot * (eps + ‖vhat‖ ^ 2 / 2)
          else -(θμ * mdot * (eps + ‖vhat‖ ^ 2 / 2)) } := rfl

theorem isConservativeSource_chemRelaxTwoCompSources {d : ℕ} (θμ mdot varrho eps : ℝ)
    (vhat : EuclideanSpace ℝ (Fin d)) :
    IsConservativeSource (chemRelaxTwoCompSources θμ mdot varrho eps vhat) := by
  rw [isConservativeSource_iff, chemRelaxTwoCompSources_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_two]

/-- Chemical-potential relaxation source terms for a three-component vapor–liquid–inert mixture
(`\eqref{mass-relax-three-comp}`). -/
def chemRelaxThreeCompSources {d : ℕ} (θμ mdot varrho1 varrho2 eps1 eps2 : ℝ)
    (vhat : EuclideanSpace ℝ (Fin d)) : RelaxationSources 3 d where
  sourceAlpha k := if k.val = 0 then θμ * (mdot / varrho1)
    else if k.val = 1 then θμ * (mdot / varrho2) else -(θμ * mdot * (1 / varrho1 + 1 / varrho2))
  sourceMass k := if k.val = 0 then θμ * mdot else if k.val = 1 then -(θμ * mdot) else 0
  sourceMomentum k :=
    if k.val = 0 then (θμ * mdot) • vhat else if k.val = 1 then -((θμ * mdot) • vhat) else 0
  sourceEnergy k := if k.val = 0 then θμ * mdot * (eps1 + ‖vhat‖ ^ 2 / 2)
    else if k.val = 1 then -(θμ * mdot * (eps2 + ‖vhat‖ ^ 2 / 2)) else θμ * mdot * (eps2 - eps1)

theorem chemRelaxThreeCompSources_def {d : ℕ} (θμ mdot varrho1 varrho2 eps1 eps2 : ℝ)
    (vhat : EuclideanSpace ℝ (Fin d)) :
    chemRelaxThreeCompSources θμ mdot varrho1 varrho2 eps1 eps2 vhat =
      { sourceAlpha := fun k ↦ if k.val = 0 then θμ * (mdot / varrho1)
          else if k.val = 1 then θμ * (mdot / varrho2)
          else -(θμ * mdot * (1 / varrho1 + 1 / varrho2))
        sourceMass := fun k ↦ if k.val = 0 then θμ * mdot else if k.val = 1 then -(θμ * mdot) else 0
        sourceMomentum := fun k ↦
          if k.val = 0 then (θμ * mdot) • vhat else if k.val = 1 then -((θμ * mdot) • vhat) else 0
        sourceEnergy := fun k ↦ if k.val = 0 then θμ * mdot * (eps1 + ‖vhat‖ ^ 2 / 2)
          else if k.val = 1 then -(θμ * mdot * (eps2 + ‖vhat‖ ^ 2 / 2))
          else θμ * mdot * (eps2 - eps1) } := rfl

theorem isConservativeSource_chemRelaxThreeCompSources {d : ℕ}
    (θμ mdot varrho1 varrho2 eps1 eps2 : ℝ) (vhat : EuclideanSpace ℝ (Fin d)) :
    IsConservativeSource (chemRelaxThreeCompSources θμ mdot varrho1 varrho2 eps1 eps2 vhat) := by
  rw [isConservativeSource_iff, chemRelaxThreeCompSources_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three] <;> ring

end RelaxationSourcesSection

/-! ### Section 5.2: Concrete benchmark parameter and state witnesses (Tables 1–3) -/

section BenchmarkWitnesses

/-- Water vapor stiffened-gas (ideal-gas) parameters at $T_{\mathrm{ref}} = 363.15\,\mathrm{K}$
(Table 1). -/
def table1VaporParams : StiffenedGasParams where
  cv := 1530.4
  gamma := 1 + 70182.4 / ((1 / 2.35915) * 1530.4 * 363.15)
  pi := 0
  q := (7478.1 - 1530.4) * 363.15
  Tref := 363.15
  pref := 70182.4
  rhoref := 1 / 2.35915
  cv_pos := by norm_num
  one_lt_gamma := by norm_num
  pi_nonneg := by norm_num
  Tref_pos := by norm_num
  pref_pos := by norm_num
  rhoref_pos := by norm_num

/-- Liquid water stiffened-gas parameters at $T_{\mathrm{ref}} = 363.15\,\mathrm{K}$
(Table 1). -/
def table1LiquidParams : StiffenedGasParams where
  cv := 3818.8
  gamma := 1 / 2 + Real.sqrt (1 / 4 + 1552.7 ^ 2 / (3818.8 * 363.15))
  pi := (1 / 0.00103594) *
    (1 / 2 + Real.sqrt (1 / 4 + 1552.7 ^ 2 / (3818.8 * 363.15)) - 1) * 3818.8 * 363.15 - 70182.4
  q := (1192.7 - 3818.8) * 363.15
  Tref := 363.15
  pref := 70182.4
  rhoref := 1 / 0.00103594
  cv_pos := by norm_num
  one_lt_gamma := by
    have hlt : (1 / 2 : ℝ) < Real.sqrt (1 / 4 + 1552.7 ^ 2 / (3818.8 * 363.15)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  pi_nonneg := by
    have hlt : (1 : ℝ) < Real.sqrt (1 / 4 + 1552.7 ^ 2 / (3818.8 * 363.15)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  Tref_pos := by norm_num
  pref_pos := by norm_num
  rhoref_pos := by norm_num

/-- Isothermal barotropic EoS for Table 1 water vapor. -/
def table1VaporIsothermalEos : BarotropicEos := isothermalStiffenedGasEos table1VaporParams

/-- Isothermal barotropic EoS for Table 1 liquid water. -/
def table1LiquidIsothermalEos : BarotropicEos := isothermalStiffenedGasEos table1LiquidParams

/-- Isentropic barotropic EoS for Table 1 water vapor anchored at saturation. -/
def table1VaporIsentropicEos : BarotropicEos :=
  isentropicStiffenedGasEos table1VaporParams 70182.4 363.15
    (by simp [table1VaporParams]; norm_num) (by norm_num)

/-- Isentropic barotropic EoS for Table 1 liquid water anchored at saturation. -/
def table1LiquidIsentropicEos : BarotropicEos :=
  isentropicStiffenedGasEos table1LiquidParams 70182.4 363.15
    (by linarith [table1LiquidParams.pi_nonneg]) (by norm_num)

/-- Left initial primitive state for the Table 2 vapor–vapor compression Riemann problem. -/
def table2VaporCompressionLeft : PrimitiveState 2 1 where
  alpha := ![1 - 10 ^ (-8 : ℤ), 10 ^ (-8 : ℤ)]
  rho k :=
    if k.val = 0 then (69985.63 + table1VaporParams.pi) / isothermalSoundSpeed table1VaporParams ^ 2
    else (69985.63 + table1LiquidParams.pi) / isothermalSoundSpeed table1LiquidParams ^ 2
  vel _ := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 2.7)

theorem isSaturated_table2VaporCompressionLeft : IsSaturated table2VaporCompressionLeft.alpha := by
  rw [isSaturated_iff]
  refine ⟨by simp [table2VaporCompressionLeft, Fin.sum_univ_two], fun k ↦ ?_⟩
  fin_cases k <;> simp [table2VaporCompressionLeft] <;> norm_num

theorem table2VaporCompressionLeft_rho_pos (k : Fin 2) : 0 < table2VaporCompressionLeft.rho k := by
  fin_cases k <;> simp only [table2VaporCompressionLeft]
  · exact div_pos (by linarith [table1VaporParams.pi_nonneg])
      (sq_pos_of_pos (isothermalSoundSpeed_pos table1VaporParams))
  · exact div_pos (by linarith [table1LiquidParams.pi_nonneg])
      (sq_pos_of_pos (isothermalSoundSpeed_pos table1LiquidParams))

theorem consToPrim_primToCons_table2 :
    consToPrim (by decide : 2 ≤ 2) (primToCons table2VaporCompressionLeft) =
      table2VaporCompressionLeft :=
  consToPrim_primToCons (by decide) table2VaporCompressionLeft
    isSaturated_table2VaporCompressionLeft table2VaporCompressionLeft_rho_pos

/-- Prescribed isothermal sound speeds $(600, 1000, 650, 1100)\,\mathrm{m/s}$ for the
four-component Table 3 Riemann problem. -/
def table3SoundSpeed : Fin 4 → ℝ := ![600, 1000, 650, 1100]

/-- Prescribed specific heats $(1100, 1200, 2100, 2400)\,\mathrm{J/(kg\,K)}$ for the
four-component Table 3 Riemann problem. -/
def table3Cv : Fin 4 → ℝ := ![1100, 1200, 2100, 2400]

theorem table3SoundSpeed_def : table3SoundSpeed = ![600, 1000, 650, 1100] := rfl
theorem table3Cv_def : table3Cv = ![1100, 1200, 2100, 2400] := rfl

/-- Four-component isothermal ideal-gas material parameters for Table 3 at
$T_{\mathrm{ref}} = 293.15\,\mathrm{K}$. -/
def table3Params (k : Fin 4) : StiffenedGasParams where
  cv := table3Cv k
  gamma := 1 + table3SoundSpeed k ^ 2 / (table3Cv k * 293.15)
  pi := 0
  q := 0
  Tref := 293.15
  pref := 100000
  rhoref := 100000 / table3SoundSpeed k ^ 2
  cv_pos := by fin_cases k <;> simp [table3Cv]
  one_lt_gamma := by fin_cases k <;> simp [table3SoundSpeed, table3Cv] <;> norm_num
  pi_nonneg := by norm_num
  Tref_pos := by norm_num
  pref_pos := by norm_num
  rhoref_pos := by fin_cases k <;> simp [table3SoundSpeed]

/-- Isothermal barotropic EoS for component $k \in \{0,1,2,3\}$ of Table 3. -/
def table3IsothermalEos (k : Fin 4) : BarotropicEos := isothermalStiffenedGasEos (table3Params k)

theorem table3IsothermalEos_def (k : Fin 4) :
    table3IsothermalEos k = isothermalStiffenedGasEos (table3Params k) := rfl

theorem table3_isothermalSoundSpeed (k : Fin 4) :
    isothermalSoundSpeed (table3Params k) = table3SoundSpeed k := by
  rw [isothermalSoundSpeed_def]
  have hcv : table3Cv k ≠ 0 := (table3Params k).cv_pos.ne'
  have hc_nn : 0 ≤ table3SoundSpeed k := by fin_cases k <;> simp [table3SoundSpeed]
  have harg : (table3Params k).Tref * (table3Params k).cv * ((table3Params k).gamma - 1) =
      table3SoundSpeed k ^ 2 := by simp only [table3Params]; field_simp [hcv]; ring
  rw [harg, Real.sqrt_sq hc_nn]

theorem table3IsothermalEos_soundSpeed (k : Fin 4) (ρ : ℝ) :
    (table3IsothermalEos k).soundSpeed ρ = table3SoundSpeed k := by
  rw [table3IsothermalEos_def, isothermalStiffenedGasEos_soundSpeed, table3_isothermalSoundSpeed]

/-- Left initial primitive state for the Table 3 four-component Riemann problem. -/
def table3LeftPrim : PrimitiveState 4 1 where
  alpha := extendAlpha (by decide : 2 ≤ 4) ![0.2, 0.3, 0.1]
  rho k := 100000 / table3SoundSpeed k ^ 2
  vel _ := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 60)

theorem table3LeftPrim_alpha :
    table3LeftPrim.alpha = extendAlpha (by decide : 2 ≤ 4) ![0.2, 0.3, 0.1] := rfl

theorem table3LeftPrim_rho (k : Fin 4) :
    table3LeftPrim.rho k = 100000 / table3SoundSpeed k ^ 2 := rfl

theorem table3LeftPrim_vel (k : Fin 4) :
    table3LeftPrim.vel k = (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 60) := rfl

/-- Right initial primitive state for the Table 3 four-component Riemann problem. -/
def table3RightPrim : PrimitiveState 4 1 where
  alpha := extendAlpha (by decide : 2 ≤ 4) ![0.5, 0.1, 0.2]
  rho k := 110000 / table3SoundSpeed k ^ 2
  vel _ := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ -50)

theorem table3RightPrim_alpha :
    table3RightPrim.alpha = extendAlpha (by decide : 2 ≤ 4) ![0.5, 0.1, 0.2] := rfl

theorem table3RightPrim_rho (k : Fin 4) :
    table3RightPrim.rho k = 110000 / table3SoundSpeed k ^ 2 := rfl

theorem table3RightPrim_vel (k : Fin 4) :
    table3RightPrim.vel k = (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ -50) := rfl

theorem isSaturated_table3LeftPrim : IsSaturated table3LeftPrim.alpha := by
  rw [table3LeftPrim_alpha, isSaturated_extendAlpha_iff]
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩; simp [Fin.sum_univ_three]; norm_num

theorem isSaturated_table3RightPrim : IsSaturated table3RightPrim.alpha := by
  rw [table3RightPrim_alpha, isSaturated_extendAlpha_iff]
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩; simp [Fin.sum_univ_three]; norm_num

private theorem table3_rho_pos (k : Fin 4) {p₀ : ℝ} (hp : 0 < p₀) :
    0 < p₀ / table3SoundSpeed k ^ 2 :=
  div_pos hp (sq_pos_of_pos (by fin_cases k <;> simp [table3SoundSpeed]))

private theorem table3_pressure_eq (k : Fin 4) (p₀ : ℝ) :
    (table3IsothermalEos k).pressure (p₀ / table3SoundSpeed k ^ 2) = p₀ := by
  rw [table3IsothermalEos_def, isothermalStiffenedGasEos_pressure, isothermalPressure_def,
    table3_isothermalSoundSpeed]
  have hc0 : table3SoundSpeed k ≠ 0 := by fin_cases k <;> simp [table3SoundSpeed]
  have hpi : (table3Params k).pi = 0 := rfl
  rw [hpi, sub_zero]; field_simp [hc0]

theorem table3LeftPrim_rho_pos (k : Fin 4) : 0 < table3LeftPrim.rho k :=
  table3_rho_pos k (by norm_num)

theorem table3RightPrim_rho_pos (k : Fin 4) : 0 < table3RightPrim.rho k :=
  table3_rho_pos k (by norm_num)

theorem table3LeftPrim_pressure_eq (k : Fin 4) :
    (table3IsothermalEos k).pressure (table3LeftPrim.rho k) = 100000 :=
  table3_pressure_eq k 100000

theorem table3RightPrim_pressure_eq (k : Fin 4) :
    (table3IsothermalEos k).pressure (table3RightPrim.rho k) = 110000 :=
  table3_pressure_eq k 110000

theorem consToPrim_primToCons_table3Left :
    consToPrim (by decide : 2 ≤ 4) (primToCons table3LeftPrim) = table3LeftPrim :=
  consToPrim_primToCons (by decide) table3LeftPrim
    isSaturated_table3LeftPrim table3LeftPrim_rho_pos

theorem consToPrim_primToCons_table3Right :
    consToPrim (by decide : 2 ≤ 4) (primToCons table3RightPrim) = table3RightPrim :=
  consToPrim_primToCons (by decide) table3RightPrim
    isSaturated_table3RightPrim table3RightPrim_rho_pos

end BenchmarkWitnesses

end Papers.arxiv_2407_06919
