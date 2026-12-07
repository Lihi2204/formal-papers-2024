module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Mossier, Steven Jöns,
   Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, "Numerical Simulation of Phase
   Transition with the Hyperbolic Godunov-Peshkov-Romenski Model", arXiv:2403.01847 (v1),
   https://arxiv.org/abs/2403.01847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mechanical System of the Two-Phase HLLP Riemann Solvers (`arxiv-2403.01847`)

Formalization of the Davis outer wave-speed estimates, outer mass fluxes, closed-form mechanical
jump system, positivity and consistency checks, and HLLC star-flux bridges for the two-phase
interfacial Riemann solvers `HLLP_{mq}` and `HLLP_m`, corresponding to Section 3.4 of
Mossier–Jöns–Chiocchetti–Beck–Munz
(`arXiv:2403.01847v1`).

## Main declarations

1. **Davis outer wave speeds and outer mass fluxes**:
   `davisWaveSpeedLeft`, `davisWaveSpeedRight`, `outerMassFluxLeft`, `outerMassFluxRight`,
   `outerMassFluxLeft_davis`, `outerMassFluxRight_davis`, `outerMassFluxLeft_davis_pos`,
   `outerMassFluxRight_davis_neg`, `outerMassFluxDiff_pos`.
2. **Mechanical system and HLLC bridge**:
   `SatisfiesMechanicalJump`, `satisfiesMechanicalJump_def`, `hllpInterfaceSpeed`,
   `hllpStarDensityLeft`, `hllpStarDensityRight`, `hllpStarVelocityLeft`,
   `hllpStarVelocityRight`, `hllpStarPressureLeft`, `hllpStarPressureRight`,
   `hllpInterfaceSpeed_eq_of_satisfiesMechanicalJump`, `satisfiesMechanicalJump_iff`,
   `hllpStarDensityLeft_pos`, `hllpStarDensityRight_pos`, `hllpMechanical_zero_massFlux`,
   `hllpInterfaceSpeed_zero_massFlux_zero_capillary`, `hllpMechanical_self`,
   `hllp_massFlux_eq_hllcStarFlux_left`, `hllp_massFlux_eq_hllcStarFlux_right`,
   `hllp_momentumFlux_eq_hllcStarFlux_left`, `hllp_momentumFlux_eq_hllcStarFlux_right`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`),
Section 3.4 (lines 671–708).

## Formalization Notes

None for the mechanical jump subsystem (lines 671–708); thermodynamic jump discrepancies in lines
710–819 are documented in `Papers/arxiv_2403_01847/ThermodynamicRiemann.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_01847

open NumericalAnalysis.FiniteVolume

/-! ### 1. Davis Outer Wave-Speed Estimates and Acoustic Impedances -/

section DavisWaveSpeeds

/-- Davis left outer wave-speed estimate $s_l = u_l - c_{s,l}$. -/
@[expose]
def davisWaveSpeedLeft (uL csL : ℝ) : ℝ :=
  uL - csL

/-- Definitional unfolding of `davisWaveSpeedLeft`. -/
theorem davisWaveSpeedLeft_def (uL csL : ℝ) :
    davisWaveSpeedLeft uL csL = uL - csL := rfl

/-- Davis right outer wave-speed estimate $s_v = u_v + c_{s,v}$. -/
@[expose]
def davisWaveSpeedRight (uV csV : ℝ) : ℝ :=
  uV + csV

/-- Definitional unfolding of `davisWaveSpeedRight`. -/
theorem davisWaveSpeedRight_def (uV csV : ℝ) :
    davisWaveSpeedRight uV csV = uV + csV := rfl

/-- Left outer wave mass flux $\dot{m}_l = \rho_l (u_l - s_l)$. -/
@[expose]
def outerMassFluxLeft (ρL uL sL : ℝ) : ℝ :=
  ρL * (uL - sL)

/-- Definitional unfolding of `outerMassFluxLeft`. -/
theorem outerMassFluxLeft_def (ρL uL sL : ℝ) :
    outerMassFluxLeft ρL uL sL = ρL * (uL - sL) := rfl

/-- Right outer wave mass flux $\dot{m}_v = \rho_v (u_v - s_v)$. -/
@[expose]
def outerMassFluxRight (ρV uV sV : ℝ) : ℝ :=
  ρV * (uV - sV)

/-- Definitional unfolding of `outerMassFluxRight`. -/
theorem outerMassFluxRight_def (ρV uV sV : ℝ) :
    outerMassFluxRight ρV uV sV = ρV * (uV - sV) := rfl

/-- Under the left Davis wave speed $s_l = u_l - c_{s,l}$, the left outer mass flux reduces to
the acoustic impedance $\rho_l c_{s,l}$. -/
@[simp, grind =]
theorem outerMassFluxLeft_davis (ρL uL csL : ℝ) :
    outerMassFluxLeft ρL uL (davisWaveSpeedLeft uL csL) = ρL * csL := by
  rw [outerMassFluxLeft_def, davisWaveSpeedLeft_def]
  ring

/-- Under the right Davis wave speed $s_v = u_v + c_{s,v}$, the right outer mass flux reduces to
the negated acoustic impedance $-\rho_v c_{s,v}$. -/
@[simp, grind =]
theorem outerMassFluxRight_davis (ρV uV csV : ℝ) :
    outerMassFluxRight ρV uV (davisWaveSpeedRight uV csV) = -(ρV * csV) := by
  rw [outerMassFluxRight_def, davisWaveSpeedRight_def]
  ring

/-- Positivity of the left outer mass flux under Davis wave-speed estimates for positive density
and sound speed. -/
theorem outerMassFluxLeft_davis_pos {ρL csL : ℝ} (hρL : 0 < ρL) (hcsL : 0 < csL) (uL : ℝ) :
    0 < outerMassFluxLeft ρL uL (davisWaveSpeedLeft uL csL) := by
  rw [outerMassFluxLeft_davis]
  exact mul_pos hρL hcsL

/-- Negativity of the right outer mass flux under Davis wave-speed estimates for positive density
and sound speed. -/
theorem outerMassFluxRight_davis_neg {ρV csV : ℝ} (hρV : 0 < ρV) (hcsV : 0 < csV) (uV : ℝ) :
    outerMassFluxRight ρV uV (davisWaveSpeedRight uV csV) < 0 := by
  rw [outerMassFluxRight_davis]
  exact neg_lt_zero.mpr (mul_pos hρV hcsV)

/-- Ordering of the Davis outer mass fluxes: for positive densities and sound speeds,
$\dot{m}_v < 0 < \dot{m}_l$. -/
theorem outerMassFluxRight_lt_zero_lt_left {ρL csL ρV csV : ℝ} (hρL : 0 < ρL) (hcsL : 0 < csL)
    (hρV : 0 < ρV) (hcsV : 0 < csV) (uL uV : ℝ) :
    outerMassFluxRight ρV uV (davisWaveSpeedRight uV csV) < 0 ∧
      0 < outerMassFluxLeft ρL uL (davisWaveSpeedLeft uL csL) :=
  ⟨outerMassFluxRight_davis_neg hρV hcsV uV, outerMassFluxLeft_davis_pos hρL hcsL uL⟩

/-- Strict positivity of the outer mass-flux difference $\dot{m}_l - \dot{m}_v > 0$ under Davis
wave-speed estimates for positive densities and sound speeds. -/
theorem outerMassFluxDiff_pos {ρL csL ρV csV : ℝ} (hρL : 0 < ρL) (hcsL : 0 < csL)
    (hρV : 0 < ρV) (hcsV : 0 < csV) (uL uV : ℝ) :
    0 < outerMassFluxLeft ρL uL (davisWaveSpeedLeft uL csL) -
      outerMassFluxRight ρV uV (davisWaveSpeedRight uV csV) := by
  have hlt := outerMassFluxRight_lt_zero_lt_left hρL hcsL hρV hcsV uL uV
  linarith

end DavisWaveSpeeds

/-! ### 2. The Mechanical System and HLLC Bridge -/

section MechanicalSystem

/-- The seven jump conditions defining the mechanical system of the two-phase HLLP Riemann solver:
mass and momentum Rankine–Hugoniot balances across the left outer wave $s_l$, the right outer wave
$s_v$, and the phase interface $s^{\#}$ with surface-tension pressure jump $\Delta p_\sigma$ and
interfacial mass flux $\dot{m}^*$. -/
@[expose]
def SatisfiesMechanicalJump
    (ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma
      ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp : ℝ) : Prop :=
  ρStarL * (uStarL - sL) = outerMassFluxLeft ρL uL sL ∧
  ρStarV * (uStarV - sV) = outerMassFluxRight ρV uV sV ∧
  ρStarL * (uStarL - sSharp) = mDotStar ∧
  ρStarV * (uStarV - sSharp) = mDotStar ∧
  outerMassFluxLeft ρL uL sL * uStarL + pStarL =
    outerMassFluxLeft ρL uL sL * uL + pL ∧
  outerMassFluxRight ρV uV sV * uStarV + pStarV =
    outerMassFluxRight ρV uV sV * uV + pV ∧
  mDotStar * uStarV + pStarV = mDotStar * uStarL + pStarL + ΔpSigma

/-- Definitional unfolding of `SatisfiesMechanicalJump`. -/
theorem satisfiesMechanicalJump_def
    (ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma
      ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp : ℝ) :
    SatisfiesMechanicalJump ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma
        ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp =
      (ρStarL * (uStarL - sL) = outerMassFluxLeft ρL uL sL ∧
      ρStarV * (uStarV - sV) = outerMassFluxRight ρV uV sV ∧
      ρStarL * (uStarL - sSharp) = mDotStar ∧
      ρStarV * (uStarV - sSharp) = mDotStar ∧
      outerMassFluxLeft ρL uL sL * uStarL + pStarL =
        outerMassFluxLeft ρL uL sL * uL + pL ∧
      outerMassFluxRight ρV uV sV * uStarV + pStarV =
        outerMassFluxRight ρV uV sV * uV + pV ∧
      mDotStar * uStarV + pStarV = mDotStar * uStarL + pStarL + ΔpSigma) := rfl

/-- Closed-form phase-interface velocity $s^{\#}$ solving the HLLP mechanical jump system:
$$s^{\#} = \frac{p_l - p_v + \dot{m}_l u_l - \dot{m}_v u_v + \Delta p_\sigma
  + \dot{m}^*(s_l - s_v)}{\dot{m}_l - \dot{m}_v}.$$ -/
@[expose]
noncomputable def hllpInterfaceSpeed
    (ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma : ℝ) : ℝ :=
  let mL := outerMassFluxLeft ρL uL sL
  let mV := outerMassFluxRight ρV uV sV
  (pL - pV + mL * uL - mV * uV + ΔpSigma + mDotStar * (sL - sV)) / (mL - mV)

/-- Definitional unfolding of `hllpInterfaceSpeed`. -/
theorem hllpInterfaceSpeed_def (ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma : ℝ) :
    hllpInterfaceSpeed ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma =
      (pL - pV + outerMassFluxLeft ρL uL sL * uL -
        outerMassFluxRight ρV uV sV * uV + ΔpSigma + mDotStar * (sL - sV)) /
        (outerMassFluxLeft ρL uL sL - outerMassFluxRight ρV uV sV) := rfl

/-- Closed-form left star density $\rho^*_l = (\dot{m}_l - \dot{m}^*) / (s^{\#} - s_l)$. -/
@[expose]
noncomputable def hllpStarDensityLeft (ρL uL sL sSharp mDotStar : ℝ) : ℝ :=
  (outerMassFluxLeft ρL uL sL - mDotStar) / (sSharp - sL)

/-- Definitional unfolding of `hllpStarDensityLeft`. -/
theorem hllpStarDensityLeft_def (ρL uL sL sSharp mDotStar : ℝ) :
    hllpStarDensityLeft ρL uL sL sSharp mDotStar =
      (outerMassFluxLeft ρL uL sL - mDotStar) / (sSharp - sL) := rfl

/-- Closed-form right star density $\rho^*_v = (\dot{m}_v - \dot{m}^*) / (s^{\#} - s_v)$. -/
@[expose]
noncomputable def hllpStarDensityRight (ρV uV sV sSharp mDotStar : ℝ) : ℝ :=
  (outerMassFluxRight ρV uV sV - mDotStar) / (sSharp - sV)

/-- Definitional unfolding of `hllpStarDensityRight`. -/
theorem hllpStarDensityRight_def (ρV uV sV sSharp mDotStar : ℝ) :
    hllpStarDensityRight ρV uV sV sSharp mDotStar =
      (outerMassFluxRight ρV uV sV - mDotStar) / (sSharp - sV) := rfl

/-- Closed-form left star velocity
$u^*_l = (\dot{m}_l s^{\#} - \dot{m}^* s_l) / (\dot{m}_l - \dot{m}^*)$. -/
@[expose]
noncomputable def hllpStarVelocityLeft (ρL uL sL sSharp mDotStar : ℝ) : ℝ :=
  let mL := outerMassFluxLeft ρL uL sL
  (mL * sSharp - mDotStar * sL) / (mL - mDotStar)

/-- Definitional unfolding of `hllpStarVelocityLeft`. -/
theorem hllpStarVelocityLeft_def (ρL uL sL sSharp mDotStar : ℝ) :
    hllpStarVelocityLeft ρL uL sL sSharp mDotStar =
      (outerMassFluxLeft ρL uL sL * sSharp - mDotStar * sL) /
        (outerMassFluxLeft ρL uL sL - mDotStar) := rfl

/-- Closed-form right star velocity
$u^*_v = (\dot{m}_v s^{\#} - \dot{m}^* s_v) / (\dot{m}_v - \dot{m}^*)$. -/
@[expose]
noncomputable def hllpStarVelocityRight (ρV uV sV sSharp mDotStar : ℝ) : ℝ :=
  let mV := outerMassFluxRight ρV uV sV
  (mV * sSharp - mDotStar * sV) / (mV - mDotStar)

/-- Definitional unfolding of `hllpStarVelocityRight`. -/
theorem hllpStarVelocityRight_def (ρV uV sV sSharp mDotStar : ℝ) :
    hllpStarVelocityRight ρV uV sV sSharp mDotStar =
      (outerMassFluxRight ρV uV sV * sSharp - mDotStar * sV) /
        (outerMassFluxRight ρV uV sV - mDotStar) := rfl

/-- Left star pressure $p^*_l = p_l + \dot{m}_l (u_l - u^*_l)$ from the left outer momentum
jump relation. -/
@[expose]
def hllpStarPressureLeft (ρL uL pL sL uStarL : ℝ) : ℝ :=
  pL + outerMassFluxLeft ρL uL sL * (uL - uStarL)

/-- Definitional unfolding of `hllpStarPressureLeft`. -/
theorem hllpStarPressureLeft_def (ρL uL pL sL uStarL : ℝ) :
    hllpStarPressureLeft ρL uL pL sL uStarL =
      pL + outerMassFluxLeft ρL uL sL * (uL - uStarL) := rfl

/-- Right star pressure $p^*_v = p_v + \dot{m}_v (u_v - u^*_v)$ from the right outer momentum
jump relation. -/
@[expose]
def hllpStarPressureRight (ρV uV pV sV uStarV : ℝ) : ℝ :=
  pV + outerMassFluxRight ρV uV sV * (uV - uStarV)

/-- Definitional unfolding of `hllpStarPressureRight`. -/
theorem hllpStarPressureRight_def (ρV uV pV sV uStarV : ℝ) :
    hllpStarPressureRight ρV uV pV sV uStarV =
      pV + outerMassFluxRight ρV uV sV * (uV - uStarV) := rfl

/-- Any solution of `SatisfiesMechanicalJump` with $\dot{m}_l \neq \dot{m}_v$ uniquely fixes
the phase-interface velocity $s^{\#}$ to `hllpInterfaceSpeed`. -/
theorem hllpInterfaceSpeed_eq_of_satisfiesMechanicalJump
    {ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma
      ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp : ℝ}
    (hmDiff : outerMassFluxLeft ρL uL sL - outerMassFluxRight ρV uV sV ≠ 0)
    (h : SatisfiesMechanicalJump ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma
      ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp) :
    sSharp = hllpInterfaceSpeed ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hL_lin : outerMassFluxLeft ρL uL sL * sSharp =
      (outerMassFluxLeft ρL uL sL - mDotStar) * uStarL + mDotStar * sL := by
    linear_combination -sSharp * h1 + sL * h3 + uStarL * (h1 - h3)
  have hV_lin : outerMassFluxRight ρV uV sV * sSharp =
      (outerMassFluxRight ρV uV sV - mDotStar) * uStarV + mDotStar * sV := by
    linear_combination -sSharp * h2 + sV * h4 + uStarV * (h2 - h4)
  have hdiff_sSharp : (outerMassFluxLeft ρL uL sL - outerMassFluxRight ρV uV sV) * sSharp =
      pL - pV + outerMassFluxLeft ρL uL sL * uL - outerMassFluxRight ρV uV sV * uV +
        ΔpSigma + mDotStar * (sL - sV) := by
    linear_combination hL_lin - hV_lin + h5 - h6 + h7
  rw [hllpInterfaceSpeed_def]
  exact eq_div_of_mul_eq hmDiff (by linear_combination hdiff_sSharp)

/-- Existence and uniqueness characterization of the HLLP mechanical jump system: under the
non-degeneracy conditions $\dot{m}_l \neq \dot{m}_v$, $s^{\#} \neq s_l, s_v$, and
$\dot{m}^* \neq \dot{m}_l, \dot{m}_v$ (with $s^{\#} = \mathrm{hllpInterfaceSpeed}$),
`SatisfiesMechanicalJump` holds if and only if all seven unknowns equal the closed-form
algebraic solver. -/
theorem satisfiesMechanicalJump_iff
    {ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma
      ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp : ℝ}
    (hmDiff : outerMassFluxLeft ρL uL sL ≠ outerMassFluxRight ρV uV sV)
    (hsL : hllpInterfaceSpeed ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma ≠ sL)
    (hsV : hllpInterfaceSpeed ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma ≠ sV)
    (hmL : mDotStar ≠ outerMassFluxLeft ρL uL sL)
    (hmV : mDotStar ≠ outerMassFluxRight ρV uV sV) :
    SatisfiesMechanicalJump ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma
        ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp ↔
      (let sS := hllpInterfaceSpeed ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma
       let uL' := hllpStarVelocityLeft ρL uL sL sS mDotStar
       let uV' := hllpStarVelocityRight ρV uV sV sS mDotStar
       ρStarL = hllpStarDensityLeft ρL uL sL sS mDotStar ∧
       ρStarV = hllpStarDensityRight ρV uV sV sS mDotStar ∧
       uStarL = uL' ∧
       uStarV = uV' ∧
       pStarL = hllpStarPressureLeft ρL uL pL sL uL' ∧
       pStarV = hllpStarPressureRight ρV uV pV sV uV' ∧
       sSharp = sS) := by
  let sS := hllpInterfaceSpeed ρL uL pL sL ρV uV pV sV mDotStar ΔpSigma
  let mL := outerMassFluxLeft ρL uL sL
  let mV := outerMassFluxRight ρV uV sV
  have hmDiff' : mL - mV ≠ 0 := sub_ne_zero.mpr hmDiff
  have hsL' : sS - sL ≠ 0 := sub_ne_zero.mpr hsL
  have hsV' : sS - sV ≠ 0 := sub_ne_zero.mpr hsV
  have hmL' : mL - mDotStar ≠ 0 := sub_ne_zero.mpr hmL.symm
  have hmV' : mV - mDotStar ≠ 0 := sub_ne_zero.mpr hmV.symm
  constructor
  · intro h
    have hsSharp_eq : sSharp = sS := hllpInterfaceSpeed_eq_of_satisfiesMechanicalJump hmDiff' h
    subst hsSharp_eq
    rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩
    have hρL_mul : ρStarL * (sS - sL) = mL - mDotStar := by
      dsimp only [sS, mL] at *; linear_combination h1 - h3
    have hρV_mul : ρStarV * (sS - sV) = mV - mDotStar := by
      dsimp only [sS, mV] at *; linear_combination h2 - h4
    have hρL_eq : ρStarL = hllpStarDensityLeft ρL uL sL sS mDotStar := by
      rw [hllpStarDensityLeft_def]
      exact eq_div_of_mul_eq hsL' hρL_mul
    have hρV_eq : ρStarV = hllpStarDensityRight ρV uV sV sS mDotStar := by
      rw [hllpStarDensityRight_def]
      exact eq_div_of_mul_eq hsV' hρV_mul
    have huL_mul : uStarL * (mL - mDotStar) = mL * sS - mDotStar * sL := by
      have h1' : ρStarL * uStarL - ρStarL * sL = mL := by linear_combination h1
      have h3' : ρStarL * uStarL - ρStarL * sS = mDotStar := by linear_combination h3
      calc uStarL * (mL - mDotStar)
          = uStarL * ((ρStarL * uStarL - ρStarL * sL) - (ρStarL * uStarL - ρStarL * sS)) := by
              rw [h1', h3']
        _ = (ρStarL * uStarL - ρStarL * sL) * sS - (ρStarL * uStarL - ρStarL * sS) * sL := by
              ring
        _ = mL * sS - mDotStar * sL := by rw [h1', h3']
    have huV_mul : uStarV * (mV - mDotStar) = mV * sS - mDotStar * sV := by
      have h2' : ρStarV * uStarV - ρStarV * sV = mV := by linear_combination h2
      have h4' : ρStarV * uStarV - ρStarV * sS = mDotStar := by linear_combination h4
      calc uStarV * (mV - mDotStar)
          = uStarV * ((ρStarV * uStarV - ρStarV * sV) - (ρStarV * uStarV - ρStarV * sS)) := by
              rw [h2', h4']
        _ = (ρStarV * uStarV - ρStarV * sV) * sS - (ρStarV * uStarV - ρStarV * sS) * sV := by
              ring
        _ = mV * sS - mDotStar * sV := by rw [h2', h4']
    have huL_eq : uStarL = hllpStarVelocityLeft ρL uL sL sS mDotStar := by
      rw [hllpStarVelocityLeft_def]
      exact eq_div_of_mul_eq hmL' huL_mul
    have huV_eq : uStarV = hllpStarVelocityRight ρV uV sV sS mDotStar := by
      rw [hllpStarVelocityRight_def]
      exact eq_div_of_mul_eq hmV' huV_mul
    have hpL_eq : pStarL = hllpStarPressureLeft ρL uL pL sL
        (hllpStarVelocityLeft ρL uL sL sS mDotStar) := by
      rw [hllpStarPressureLeft_def, ← huL_eq]
      dsimp only [mL] at *; linear_combination h5
    have hpV_eq : pStarV = hllpStarPressureRight ρV uV pV sV
        (hllpStarVelocityRight ρV uV sV sS mDotStar) := by
      rw [hllpStarPressureRight_def, ← huV_eq]
      dsimp only [mV] at *; linear_combination h6
    exact ⟨hρL_eq, hρV_eq, huL_eq, huV_eq, hpL_eq, hpV_eq, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [satisfiesMechanicalJump_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hllpStarDensityLeft_def, hllpStarVelocityLeft_def]
      have hsub : (mL * sS - mDotStar * sL) / (mL - mDotStar) - sL =
          mL * (sS - sL) / (mL - mDotStar) := by
        field_simp [hmL']; ring
      dsimp only [sS, mL] at hsub ⊢
      rw [hsub]
      field_simp [hsL', hmL']
    · rw [hllpStarDensityRight_def, hllpStarVelocityRight_def]
      have hsub : (mV * sS - mDotStar * sV) / (mV - mDotStar) - sV =
          mV * (sS - sV) / (mV - mDotStar) := by
        field_simp [hmV']; ring
      dsimp only [sS, mV] at hsub ⊢
      rw [hsub]
      field_simp [hsV', hmV']
    · rw [hllpStarDensityLeft_def, hllpStarVelocityLeft_def]
      have hsub : (mL * sS - mDotStar * sL) / (mL - mDotStar) - sS =
          mDotStar * (sS - sL) / (mL - mDotStar) := by
        field_simp [hmL']; ring
      dsimp only [sS, mL] at hsub ⊢
      rw [hsub]
      field_simp [hsL', hmL']
    · rw [hllpStarDensityRight_def, hllpStarVelocityRight_def]
      have hsub : (mV * sS - mDotStar * sV) / (mV - mDotStar) - sS =
          mDotStar * (sS - sV) / (mV - mDotStar) := by
        field_simp [hmV']; ring
      dsimp only [sS, mV] at hsub ⊢
      rw [hsub]
      field_simp [hsV', hmV']
    · rw [hllpStarPressureLeft_def]
      ring
    · rw [hllpStarPressureRight_def]
      ring
    · rw [hllpStarPressureRight_def, hllpStarPressureLeft_def,
        hllpStarVelocityRight_def, hllpStarVelocityLeft_def]
      have hsS_mul : (mL - mV) * sS =
          pL - pV + mL * uL - mV * uV + ΔpSigma + mDotStar * (sL - sV) := by
        dsimp only [sS, mL, mV]
        rw [hllpInterfaceSpeed_def]
        exact mul_div_cancel₀ _ hmDiff'
      have hL : (mL - mDotStar) * ((mL * sS - mDotStar * sL) / (mL - mDotStar)) =
          mL * sS - mDotStar * sL := mul_div_cancel₀ _ hmL'
      have hV : (mV - mDotStar) * ((mV * sS - mDotStar * sV) / (mV - mDotStar)) =
          mV * sS - mDotStar * sV := mul_div_cancel₀ _ hmV'
      dsimp only [sS, mL, mV] at hsS_mul hL hV ⊢
      linear_combination hsS_mul + hL - hV

/-- Positivity of the left star density when the wave ordering $s_l < s^{\#}$ and the mass-flux
bound $\dot{m}^* < \dot{m}_l$ hold. -/
theorem hllpStarDensityLeft_pos {ρL uL sL sSharp mDotStar : ℝ}
    (hsL : sL < sSharp) (hmL : mDotStar < outerMassFluxLeft ρL uL sL) :
    0 < hllpStarDensityLeft ρL uL sL sSharp mDotStar := by
  rw [hllpStarDensityLeft_def]
  exact div_pos (sub_pos.mpr hmL) (sub_pos.mpr hsL)

/-- Positivity of the right star density when the wave ordering $s^{\#} < s_v$ and the mass-flux
bound $\dot{m}_v < \dot{m}^*$ hold. -/
theorem hllpStarDensityRight_pos {ρV uV sV sSharp mDotStar : ℝ}
    (hsV : sSharp < sV) (hmV : outerMassFluxRight ρV uV sV < mDotStar) :
    0 < hllpStarDensityRight ρV uV sV sSharp mDotStar := by
  rw [hllpStarDensityRight_def]
  exact div_pos_of_neg_of_neg (sub_neg.mpr hmV) (sub_neg.mpr hsV)

/-- Specialization of the HLLP mechanical solver to zero interfacial mass flux $\dot{m}^* = 0$
(when $\dot{m}_l \neq 0$, $\dot{m}_v \neq 0$, $\dot{m}_l \neq \dot{m}_v$): both star velocities
equal the interface speed $s^{\#}$, and the star pressure jump equals $\Delta p_\sigma$. -/
theorem hllpMechanical_zero_massFlux {ρL uL pL sL ρV uV pV sV ΔpSigma : ℝ}
    (hmL : outerMassFluxLeft ρL uL sL ≠ 0)
    (hmV : outerMassFluxRight ρV uV sV ≠ 0)
    (hmDiff : outerMassFluxLeft ρL uL sL ≠ outerMassFluxRight ρV uV sV) :
    let sS := hllpInterfaceSpeed ρL uL pL sL ρV uV pV sV 0 ΔpSigma
    let uStarL := hllpStarVelocityLeft ρL uL sL sS 0
    let uStarV := hllpStarVelocityRight ρV uV sV sS 0
    uStarL = sS ∧
      uStarV = sS ∧
      hllpStarPressureRight ρV uV pV sV uStarV -
        hllpStarPressureLeft ρL uL pL sL uStarL = ΔpSigma := by
  dsimp only
  set sS := hllpInterfaceSpeed ρL uL pL sL ρV uV pV sV 0 ΔpSigma
  have huL : hllpStarVelocityLeft ρL uL sL sS 0 = sS := by
    rw [hllpStarVelocityLeft_def, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hmL]
  have huV : hllpStarVelocityRight ρV uV sV sS 0 = sS := by
    rw [hllpStarVelocityRight_def, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hmV]
  refine ⟨huL, huV, ?_⟩
  rw [huL, huV, hllpStarPressureRight_def, hllpStarPressureLeft_def]
  have hmDiff' : outerMassFluxLeft ρL uL sL - outerMassFluxRight ρV uV sV ≠ 0 :=
    sub_ne_zero.mpr hmDiff
  have hsS_mul : (outerMassFluxLeft ρL uL sL - outerMassFluxRight ρV uV sV) * sS =
      pL - pV + outerMassFluxLeft ρL uL sL * uL -
        outerMassFluxRight ρV uV sV * uV + ΔpSigma := by
    dsimp only [sS]
    rw [hllpInterfaceSpeed_def, zero_mul, add_zero]
    exact mul_div_cancel₀ _ hmDiff'
  linear_combination hsS_mul

/-- At zero interfacial mass flux ($\dot{m}^* = 0$) and zero surface-tension pressure jump
($\Delta p_\sigma = 0$), `hllpInterfaceSpeed` reduces to the classical Batten–Toro HLLC contact
wave speed. -/
theorem hllpInterfaceSpeed_zero_massFlux_zero_capillary (ρL uL pL sL ρV uV pV sV : ℝ) :
    hllpInterfaceSpeed ρL uL pL sL ρV uV pV sV 0 0 =
      (pL - pV + ρL * uL * (uL - sL) - ρV * uV * (uV - sV)) /
        (ρL * (uL - sL) - ρV * (uV - sV)) := by
  rw [hllpInterfaceSpeed_def, outerMassFluxLeft_def, outerMassFluxRight_def]
  ring_nf

/-- Uniform-state consistency of the HLLP mechanical solver: for constant data $(\rho, u, p)$
satisfying $s_l < u < s_v$ and $\rho \neq 0$, with $\dot{m}^* = 0$ and $\Delta p_\sigma = 0$,
all seven mechanical solver outputs recover the uniform state $(\rho, \rho, u, u, p, p, u)$. -/
theorem hllpMechanical_self {ρ u p sL sV : ℝ} (hρ : ρ ≠ 0) (hsL : sL < u) (hsV : u < sV) :
    let sS := hllpInterfaceSpeed ρ u p sL ρ u p sV 0 0
    let uStarL := hllpStarVelocityLeft ρ u sL sS 0
    let uStarV := hllpStarVelocityRight ρ u sV sS 0
    sS = u ∧
      hllpStarDensityLeft ρ u sL sS 0 = ρ ∧
      hllpStarDensityRight ρ u sV sS 0 = ρ ∧
      uStarL = u ∧
      uStarV = u ∧
      hllpStarPressureLeft ρ u p sL uStarL = p ∧
      hllpStarPressureRight ρ u p sV uStarV = p := by
  dsimp only
  have hmL : outerMassFluxLeft ρ u sL ≠ 0 := by
    rw [outerMassFluxLeft_def]
    exact mul_ne_zero hρ (sub_pos.mpr hsL).ne'
  have hmV : outerMassFluxRight ρ u sV ≠ 0 := by
    rw [outerMassFluxRight_def]
    exact mul_ne_zero hρ (sub_neg.mpr hsV).ne
  have hmDiff : outerMassFluxLeft ρ u sL - outerMassFluxRight ρ u sV ≠ 0 := by
    rw [outerMassFluxLeft_def, outerMassFluxRight_def]
    have hneq : sV - sL ≠ 0 := by linarith
    calc ρ * (u - sL) - ρ * (u - sV) = ρ * (sV - sL) := by ring
      _ ≠ 0 := mul_ne_zero hρ hneq
  have hsS : hllpInterfaceSpeed ρ u p sL ρ u p sV 0 0 = u := by
    rw [hllpInterfaceSpeed_def]
    rw [show p - p + outerMassFluxLeft ρ u sL * u - outerMassFluxRight ρ u sV * u + 0 +
        0 * (sL - sV) = (outerMassFluxLeft ρ u sL - outerMassFluxRight ρ u sV) * u by ring]
    exact mul_div_cancel_left₀ u hmDiff
  have hzero := hllpMechanical_zero_massFlux (pL := p) (pV := p) (ΔpSigma := 0)
    hmL hmV (sub_ne_zero.mp hmDiff)
  rcases hzero with ⟨huL0, huV0, _⟩
  have huL : hllpStarVelocityLeft ρ u sL (hllpInterfaceSpeed ρ u p sL ρ u p sV 0 0) 0 = u := by
    rw [huL0, hsS]
  have huV : hllpStarVelocityRight ρ u sV (hllpInterfaceSpeed ρ u p sL ρ u p sV 0 0) 0 = u := by
    rw [huV0, hsS]
  refine ⟨hsS, ?_, ?_, huL, huV, ?_, ?_⟩
  · rw [hllpStarDensityLeft_def, hsS, sub_zero, outerMassFluxLeft_def]
    exact mul_div_cancel_right₀ ρ (sub_pos.mpr hsL).ne'
  · rw [hllpStarDensityRight_def, hsS, sub_zero, outerMassFluxRight_def]
    exact mul_div_cancel_right₀ ρ (sub_neg.mpr hsV).ne
  · rw [huL, hllpStarPressureLeft_def, sub_self, mul_zero, add_zero]
  · rw [huV, hllpStarPressureRight_def, sub_self, mul_zero, add_zero]

/-- Bridge from the left mechanical outer mass-jump relation to `hllcStarFlux` in
`NumericalAnalysis.FiniteVolume`: any pair $(\rho^*_l, u^*_l)$ satisfying the left outer mass
relation $\rho^*_l (u^*_l - s_l) = \dot{m}_l$ has star mass flux $\rho^*_l u^*_l$ equal to
`hllcStarFlux sL ρL (ρL * uL) ρStarL`. -/
theorem hllp_massFlux_eq_hllcStarFlux_left {ρL uL sL ρStarL uStarL : ℝ}
    (h1 : ρStarL * (uStarL - sL) = outerMassFluxLeft ρL uL sL) :
    ρStarL * uStarL = hllcStarFlux sL ρL (ρL * uL) ρStarL := by
  rw [hllcStarFlux_def, smul_eq_mul]
  rw [outerMassFluxLeft_def] at h1
  linear_combination h1

/-- Bridge from the right mechanical outer mass-jump relation to `hllcStarFlux` in
`NumericalAnalysis.FiniteVolume`. -/
theorem hllp_massFlux_eq_hllcStarFlux_right {ρV uV sV ρStarV uStarV : ℝ}
    (h2 : ρStarV * (uStarV - sV) = outerMassFluxRight ρV uV sV) :
    ρStarV * uStarV = hllcStarFlux sV ρV (ρV * uV) ρStarV := by
  rw [hllcStarFlux_def, smul_eq_mul]
  rw [outerMassFluxRight_def] at h2
  linear_combination h2

/-- Bridge from the left mechanical outer momentum-jump relation to `hllcStarFlux`:
under the left mass and momentum jump equations, the left star momentum flux
$\rho^*_l (u^*_l)^2 + p^*_l$ equals
`hllcStarFlux sL (ρL * uL) (ρL * uL ^ 2 + pL) (ρStarL * uStarL)`. -/
theorem hllp_momentumFlux_eq_hllcStarFlux_left {ρL uL pL sL ρStarL uStarL pStarL : ℝ}
    (h1 : ρStarL * (uStarL - sL) = outerMassFluxLeft ρL uL sL)
    (h5 : outerMassFluxLeft ρL uL sL * uStarL + pStarL =
      outerMassFluxLeft ρL uL sL * uL + pL) :
    ρStarL * uStarL ^ 2 + pStarL =
      hllcStarFlux sL (ρL * uL) (ρL * uL ^ 2 + pL) (ρStarL * uStarL) := by
  rw [hllcStarFlux_def, smul_eq_mul]
  rw [outerMassFluxLeft_def] at h1 h5
  linear_combination uStarL * h1 + h5

/-- Bridge from the right mechanical outer momentum-jump relation to `hllcStarFlux`. -/
theorem hllp_momentumFlux_eq_hllcStarFlux_right {ρV uV pV sV ρStarV uStarV pStarV : ℝ}
    (h2 : ρStarV * (uStarV - sV) = outerMassFluxRight ρV uV sV)
    (h6 : outerMassFluxRight ρV uV sV * uStarV + pStarV =
      outerMassFluxRight ρV uV sV * uV + pV) :
    ρStarV * uStarV ^ 2 + pStarV =
      hllcStarFlux sV (ρV * uV) (ρV * uV ^ 2 + pV) (ρStarV * uStarV) := by
  rw [hllcStarFlux_def, smul_eq_mul]
  rw [outerMassFluxRight_def] at h2 h6
  linear_combination uStarV * h2 + h6

end MechanicalSystem

end Papers.arxiv_2403_01847
