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
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2403_01847.MechanicalRiemann

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermodynamic System of the `HLLP_{mq}` Two-Phase Riemann Solver (`arxiv-2403.01847`)

Formalization of the thermodynamic jump system, three-wave integral energy conservation, quadratic
temperature solver and EOS fallback, and star thermal impulse reconstruction for the two-phase
interfacial approximate Riemann solver `HLLP_{mq}`, corresponding to Section 3.4 of
Mossier–Jöns–Chiocchetti–Beck–Munz (`arXiv:2403.01847v1`). The
joint evaporating `HLLP_{mq}` witness and simplified `HLLP_m` solver live in `HllpMSolver.lean`.

## Main declarations

- **Thermodynamic jump system and 3-wave energy balance**:
  `SatisfiesPrintedEnergyJump`, `not_exists_satisfiesPrintedEnergyJump_uniform`,
  `SatisfiesEnergyJump`, `hllpMqStarEnergyRight`, `hllpMqStarEnergyLeft`,
  `hllpMqStarHeatFluxLeft`, `satisfiesEnergyJump_iff`, `hllpMq_energy_self`,
  `hllpMq_integral_energy_balance`, and `hllpMq_integral_energy_balance_hllState`.
- **Quadratic temperature solver, EOS fallback, and star thermal impulse**:
  `hllpTempDiscriminant`, `hllpTempPlusRoot`, `hllpTempMinusRoot`,
  `printedTempPlusFormula`, `printedQuadraticTempFormula_ne_solution`,
  `hllpTemp_quadratic_iff`, `hllpTempPlusRoot_zero_flux`, `hllpTempMinusRoot_zero_flux`,
  `hllpTempPlusRoot_uniform_constitutive`, `hllpTempMinusRoot_uniform_constitutive`,
  `hllpMqTempWithFallback`, `hllpStarThermalImpulse`, `hllpEffectiveTempJump`, and
  `hllpEffectiveTempJump_self`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`),
Section 3.4 ($\text{HLLP}_{mq}$, Eqs. (50)–(61), lines 710–779).

## Formalization Notes

Two typographical discrepancies in Section 3.4 ($\text{HLLP}_{mq}$) of `arXiv:2403.01847v1` are
audited:
1. **Energy and thermal-impulse interface jumps (Eq. (51), line 714; Eq. (54),
   line 720)**: the printed text writes the outer mass fluxes $\dot{m}_v$ and $\dot{m}_l$ in place
   of the interfacial mass flux $\dot{m}^*$ required by Eq. (13c).
   `not_exists_satisfiesPrintedEnergyJump_uniform` proves that the literal printed 3-equation
   energy system admits no solution on uniform resting data with $e \neq 0$; replacing
   $\dot{m}_v, \dot{m}_l$ by $\dot{m}^*$ yields `SatisfiesEnergyJump` and exact 3-wave energy
   conservation.
2. **Quadratic temperature equation and root formula (lines 735–741)**: line 736 prints
   $\dot{m}_v j_l$ and $q_l^*/(\alpha^2 T_l^*)$ on the vapor side instead of $\dot{m}_v j_v$ and
   $q_v^*/(\alpha^2 T_v^*)$, and lines 740–741 retain $T_l^*$ and $T_v^*$ inside the denominator
   under the square root of the quadratic solution formula.
   `printedQuadraticTempFormula_ne_solution` exhibits an explicit positive counterexample where
   the printed formula disagrees with the quadratic root, while `hllpTemp_quadratic_iff`
   establishes the exact equivalence for the corrected quadratic root formulas.
-/

public section

namespace Papers.arxiv_2403_01847

open NumericalAnalysis.FiniteVolume

/-! ### Energy Jump System & Three-Wave Integral Energy Conservation -/

section EnergySystem

/-- Literal printed three-equation energy jump system where the interface jump uses $\dot{m}_v$
and $\dot{m}_l$ in place of $\dot{m}^*$. -/
@[expose]
def SatisfiesPrintedEnergyJump
    (mL eL uL pL qL mV eV uV pV qV uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV
      eStarL eStarV qStarL : ℝ) : Prop :=
  mL * eL + uL * pL + qL = mL * eStarL + uStarL * pStarL + qStarL ∧
  mV * eStarV + uStarV * pStarV + qStarV =
    mL * eStarL + uStarL * pStarL + qStarL + sSharp * ΔpSigma ∧
  mV * eV + uV * pV + qV = mV * eStarV + uStarV * pStarV + qStarV

/-- Definitional unfolding of `SatisfiesPrintedEnergyJump`. -/
theorem satisfiesPrintedEnergyJump_def
    (mL eL uL pL qL mV eV uV pV qV uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV
      eStarL eStarV qStarL : ℝ) :
    SatisfiesPrintedEnergyJump mL eL uL pL qL mV eV uV pV qV uStarL pStarL uStarV pStarV
        sSharp ΔpSigma qStarV eStarL eStarV qStarL =
      (mL * eL + uL * pL + qL = mL * eStarL + uStarL * pStarL + qStarL ∧
      mV * eStarV + uStarV * pStarV + qStarV =
        mL * eStarL + uStarL * pStarL + qStarL + sSharp * ΔpSigma ∧
      mV * eV + uV * pV + qV = mV * eStarV + uStarV * pStarV + qStarV) := rfl

/-- Counterexample demonstrating that the literal printed energy jump system admits no solution on
uniform resting data with nonzero specific energy $e \neq 0$ under positive Davis outer
acoustic parameters ($\rho_l, c_{s,l}, \rho_v, c_{s,v} > 0$). -/
theorem not_exists_satisfiesPrintedEnergyJump_uniform
    {ρL csL ρV csV e p sSharp : ℝ}
    (hρL : 0 < ρL) (hcsL : 0 < csL) (hρV : 0 < ρV) (hcsV : 0 < csV) (he : e ≠ 0) :
    ¬ ∃ eStarL eStarV qStarL : ℝ,
      SatisfiesPrintedEnergyJump
        (outerMassFluxLeft ρL 0 (davisWaveSpeedLeft 0 csL)) e 0 p 0
        (outerMassFluxRight ρV 0 (davisWaveSpeedRight 0 csV)) e 0 p 0
        0 p 0 p sSharp 0 0 eStarL eStarV qStarL := by
  rintro ⟨eStarL, eStarV, qStarL, h1, h2, h3⟩
  have hdiff : outerMassFluxLeft ρL 0 (davisWaveSpeedLeft 0 csL) -
      outerMassFluxRight ρV 0 (davisWaveSpeedRight 0 csV) ≠ 0 :=
    (outerMassFluxDiff_pos hρL hcsL hρV hcsV 0 0).ne'
  have hzero : (outerMassFluxLeft ρL 0 (davisWaveSpeedLeft 0 csL) -
      outerMassFluxRight ρV 0 (davisWaveSpeedRight 0 csV)) * e = 0 := by
    linear_combination h1 - h2 - h3
  exact he ((mul_eq_zero.mp hzero).resolve_left hdiff)

/-- Corrected three-equation energy jump system of `HLLP_{mq}`, replacing the outer mass fluxes in
the interface energy jump by the interfacial mass flux $\dot{m}^*$ in accordance with the
Rankine–Hugoniot energy jump across the phase interface. -/
@[expose]
def SatisfiesEnergyJump
    (mL eL uL pL qL mV eV uV pV qV mDotStar uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV
      eStarL eStarV qStarL : ℝ) : Prop :=
  mL * eL + uL * pL + qL = mL * eStarL + uStarL * pStarL + qStarL ∧
  mDotStar * eStarV + uStarV * pStarV + qStarV =
    mDotStar * eStarL + uStarL * pStarL + qStarL + sSharp * ΔpSigma ∧
  mV * eV + uV * pV + qV = mV * eStarV + uStarV * pStarV + qStarV

/-- Definitional unfolding of `SatisfiesEnergyJump`. -/
theorem satisfiesEnergyJump_def
    (mL eL uL pL qL mV eV uV pV qV mDotStar uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV
      eStarL eStarV qStarL : ℝ) :
    SatisfiesEnergyJump mL eL uL pL qL mV eV uV pV qV mDotStar uStarL pStarL uStarV pStarV
        sSharp ΔpSigma qStarV eStarL eStarV qStarL =
      (mL * eL + uL * pL + qL = mL * eStarL + uStarL * pStarL + qStarL ∧
      mDotStar * eStarV + uStarV * pStarV + qStarV =
        mDotStar * eStarL + uStarL * pStarL + qStarL + sSharp * ΔpSigma ∧
      mV * eV + uV * pV + qV = mV * eStarV + uStarV * pStarV + qStarV) := rfl

/-- Closed-form right star energy $e^*_v$ solving the right outer energy jump relation:
$e^*_v = (m_v e_v + u_v p_v + q_v - u^*_v p^*_v - q^*_v) / m_v$. -/
@[expose]
noncomputable def hllpMqStarEnergyRight (mV eV uV pV qV uStarV pStarV qStarV : ℝ) : ℝ :=
  (mV * eV + uV * pV + qV - uStarV * pStarV - qStarV) / mV

/-- Definitional unfolding of `hllpMqStarEnergyRight`. -/
theorem hllpMqStarEnergyRight_def (mV eV uV pV qV uStarV pStarV qStarV : ℝ) :
    hllpMqStarEnergyRight mV eV uV pV qV uStarV pStarV qStarV =
      (mV * eV + uV * pV + qV - uStarV * pStarV - qStarV) / mV := rfl

/-- Closed-form left star energy $e^*_l$ solving the coupled `HLLP_{mq}` energy jump system
when $\dot{m}_l \neq \dot{m}^*$:
$$e^*_l = \frac{(\dot{m}_l e_l + u_l p_l + q_l) - (\dot{m}^* e^*_v + u^*_v p^*_v + q^*_v
  - s^{\#}\Delta p_\sigma)}{\dot{m}_l - \dot{m}^*}.$$ -/
@[expose]
noncomputable def hllpMqStarEnergyLeft
    (mL eL uL pL qL mV eV uV pV qV mDotStar uStarV pStarV sSharp ΔpSigma qStarV : ℝ) : ℝ :=
  let eStarV := hllpMqStarEnergyRight mV eV uV pV qV uStarV pStarV qStarV
  (mL * eL + uL * pL + qL - (mDotStar * eStarV + uStarV * pStarV + qStarV - sSharp * ΔpSigma)) /
    (mL - mDotStar)

/-- Definitional unfolding of `hllpMqStarEnergyLeft`. -/
theorem hllpMqStarEnergyLeft_def
    (mL eL uL pL qL mV eV uV pV qV mDotStar uStarV pStarV sSharp ΔpSigma qStarV : ℝ) :
    hllpMqStarEnergyLeft mL eL uL pL qL mV eV uV pV qV mDotStar uStarV pStarV sSharp ΔpSigma
        qStarV =
      (mL * eL + uL * pL + qL -
        (mDotStar * hllpMqStarEnergyRight mV eV uV pV qV uStarV pStarV qStarV +
          uStarV * pStarV + qStarV - sSharp * ΔpSigma)) /
        (mL - mDotStar) := rfl

/-- Closed-form left star heat flux $q^*_l$ solving the left outer energy jump relation:
$q^*_l = m_l e_l + u_l p_l + q_l - m_l e^*_l - u^*_l p^*_l$. -/
@[expose]
def hllpMqStarHeatFluxLeft (mL eL uL pL qL uStarL pStarL eStarL : ℝ) : ℝ :=
  mL * eL + uL * pL + qL - mL * eStarL - uStarL * pStarL

/-- Definitional unfolding of `hllpMqStarHeatFluxLeft`. -/
theorem hllpMqStarHeatFluxLeft_def (mL eL uL pL qL uStarL pStarL eStarL : ℝ) :
    hllpMqStarHeatFluxLeft mL eL uL pL qL uStarL pStarL eStarL =
      mL * eL + uL * pL + qL - mL * eStarL - uStarL * pStarL := rfl

/-- Existence and uniqueness characterization of the corrected `HLLP_{mq}` energy jump system:
whenever $m_v \neq 0$ and $m_l \neq \dot{m}^*$, `SatisfiesEnergyJump` holds if and only if
$(e^*_l, e^*_v, q^*_l)$ equals the closed-form solver. -/
theorem satisfiesEnergyJump_iff
    {mL eL uL pL qL mV eV uV pV qV mDotStar uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV
      eStarL eStarV qStarL : ℝ}
    (hmV : mV ≠ 0) (hmL : mL ≠ mDotStar) :
    SatisfiesEnergyJump mL eL uL pL qL mV eV uV pV qV mDotStar uStarL pStarL uStarV pStarV
        sSharp ΔpSigma qStarV eStarL eStarV qStarL ↔
      (let eL' :=
        hllpMqStarEnergyLeft mL eL uL pL qL mV eV uV pV qV mDotStar uStarV pStarV sSharp ΔpSigma
          qStarV
       eStarL = eL' ∧
       eStarV = hllpMqStarEnergyRight mV eV uV pV qV uStarV pStarV qStarV ∧
       qStarL = hllpMqStarHeatFluxLeft mL eL uL pL qL uStarL pStarL eL') := by
  have hmL' : mL - mDotStar ≠ 0 := sub_ne_zero.mpr hmL
  constructor
  · rintro ⟨h1, h2, h3⟩
    have heV : eStarV = hllpMqStarEnergyRight mV eV uV pV qV uStarV pStarV qStarV := by
      rw [hllpMqStarEnergyRight_def]
      exact eq_div_of_mul_eq hmV (by linear_combination -h3)
    have heL : eStarL =
        hllpMqStarEnergyLeft mL eL uL pL qL mV eV uV pV qV mDotStar uStarV pStarV sSharp ΔpSigma
          qStarV := by
      rw [hllpMqStarEnergyLeft_def, ← heV]
      exact eq_div_of_mul_eq hmL' (by linear_combination -h1 + h2)
    have hqL : qStarL = hllpMqStarHeatFluxLeft mL eL uL pL qL uStarL pStarL eStarL := by
      rw [hllpMqStarHeatFluxLeft_def]
      linear_combination -h1
    rw [heL] at hqL
    exact ⟨heL, heV, hqL⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [satisfiesEnergyJump_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [hllpMqStarHeatFluxLeft_def]
      ring
    · rw [hllpMqStarHeatFluxLeft_def, hllpMqStarEnergyLeft_def]
      field_simp [hmL']
      ring
    · rw [hllpMqStarEnergyRight_def]
      field_simp [hmV]
      ring

/-- Uniform-state consistency of the `HLLP_{mq}` energy solver: on uniform data $(e, u, p, q)$
with $\Delta p_\sigma = 0$, $u^*_l = u^*_v = u$, $p^*_l = p^*_v = p$, and $q^*_v = q$, the
closed-form thermodynamic solver recovers $e^*_v = e$, $e^*_l = e$, and $q^*_l = q$. -/
theorem hllpMq_energy_self {mL mV e u p q mDotStar sSharp : ℝ}
    (hmV : mV ≠ 0) (hmL : mL ≠ mDotStar) :
    let eStarV := hllpMqStarEnergyRight mV e u p q u p q
    let eStarL := hllpMqStarEnergyLeft mL e u p q mV e u p q mDotStar u p sSharp 0 q
    eStarV = e ∧
      eStarL = e ∧
      hllpMqStarHeatFluxLeft mL e u p q u p eStarL = q := by
  dsimp only
  have heV : hllpMqStarEnergyRight mV e u p q u p q = e := by
    rw [hllpMqStarEnergyRight_def]
    have hnum : mV * e + u * p + q - u * p - q = mV * e := by ring
    rw [hnum, mul_div_cancel_left₀ _ hmV]
  have heL : hllpMqStarEnergyLeft mL e u p q mV e u p q mDotStar u p sSharp 0 q = e := by
    rw [hllpMqStarEnergyLeft_def, heV]
    have hnum : mL * e + u * p + q - (mDotStar * e + u * p + q - sSharp * 0) =
        (mL - mDotStar) * e := by ring
    rw [hnum, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hmL)]
  refine ⟨heV, heL, ?_⟩
  rw [heL, hllpMqStarHeatFluxLeft_def]
  ring

/-- Exact three-wave integral energy conservation across the two-phase Riemann fan: under the
outer mass-flux relations $\rho^*_l(u^*_l - s_l) = \dot{m}_l$,
$\rho^*_v(u^*_v - s_v) = \dot{m}_v$, interfacial mass relations
$\rho^*_l(u^*_l - s^{\#}) = \rho^*_v(u^*_v - s^{\#}) = \dot{m}^*$, and the corrected energy
jump system `SatisfiesEnergyJump`, the total energy weighted over $(s^{\#} - s_l)$ and
$(s_v - s^{\#})$ satisfies exact discrete conservation against the outer physical fluxes and the
interfacial surface-tension work $s^{\#} \Delta p_\sigma$. -/
theorem hllpMq_integral_energy_balance
    {ρL eL uL pL qL sL ρV eV uV pV qV sV mDotStar ΔpSigma
      ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp qStarV eStarL eStarV qStarL : ℝ}
    (hm1 : ρStarL * (uStarL - sL) = outerMassFluxLeft ρL uL sL)
    (hm2 : ρStarV * (uStarV - sV) = outerMassFluxRight ρV uV sV)
    (hm3 : ρStarL * (uStarL - sSharp) = mDotStar)
    (hm4 : ρStarV * (uStarV - sSharp) = mDotStar)
    (he : SatisfiesEnergyJump
      (outerMassFluxLeft ρL uL sL) eL uL pL qL
      (outerMassFluxRight ρV uV sV) eV uV pV qV
      mDotStar uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV eStarL eStarV qStarL) :
    (sSharp - sL) * (ρStarL * eStarL) + (sV - sSharp) * (ρStarV * eStarV) =
      sV * (ρV * eV) - sL * (ρL * eL) -
        (((ρV * eV + pV) * uV + qV) - ((ρL * eL + pL) * uL + qL) - sSharp * ΔpSigma) := by
  rcases he with ⟨he1, he2, he3⟩
  rw [outerMassFluxLeft_def] at hm1 he1
  rw [outerMassFluxRight_def] at hm2 he3
  linear_combination eStarL * (hm1 - hm3) - eStarV * (hm2 - hm4) - he1 + he2 + he3

/-- HLL-average form of three-wave integral energy conservation using `hllState` from
`NumericalAnalysis.FiniteVolume`: the weighted star total energy equals the HLL intermediate
energy plus the surface-tension work $s^{\#} \Delta p_\sigma$ (and coincides with
$(s_v - s_l) u^{\mathrm{HLL}}$ when $\Delta p_\sigma = 0$). -/
theorem hllpMq_integral_energy_balance_hllState
    {ρL eL uL pL qL sL ρV eV uV pV qV sV mDotStar ΔpSigma
      ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp qStarV eStarL eStarV qStarL : ℝ}
    (hs : sL ≠ sV)
    (hm1 : ρStarL * (uStarL - sL) = outerMassFluxLeft ρL uL sL)
    (hm2 : ρStarV * (uStarV - sV) = outerMassFluxRight ρV uV sV)
    (hm3 : ρStarL * (uStarL - sSharp) = mDotStar)
    (hm4 : ρStarV * (uStarV - sSharp) = mDotStar)
    (he : SatisfiesEnergyJump
      (outerMassFluxLeft ρL uL sL) eL uL pL qL
      (outerMassFluxRight ρV uV sV) eV uV pV qV
      mDotStar uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV eStarL eStarV qStarL) :
    (sSharp - sL) * (ρStarL * eStarL) + (sV - sSharp) * (ρStarV * eStarV) =
      (sV - sL) * hllState sL sV (ρL * eL) (ρV * eV)
          ((ρL * eL + pL) * uL + qL) ((ρV * eV + pV) * uV + qV) +
        sSharp * ΔpSigma := by
  have hsmul := smul_hllState hs (ρL * eL) (ρV * eV)
    ((ρL * eL + pL) * uL + qL) ((ρV * eV + pV) * uV + qV)
  simp only [smul_eq_mul] at hsmul
  rw [hsmul, hllpMq_integral_energy_balance hm1 hm2 hm3 hm4 he]
  ring

end EnergySystem

/-! ### Quadratic Temperature Solver, EOS Fallback & Star Thermal Impulse -/

section TemperatureSolver

/-- Discriminant of the corrected quadratic temperature equation in `HLLP_{mq}`:
$\Delta_T = (\dot{m} j + T)^2 - 4 \dot{m} q^* / \alpha^2$. -/
@[expose]
noncomputable def hllpTempDiscriminant (mDot j T α qStar : ℝ) : ℝ :=
  (mDot * j + T) ^ 2 - 4 * (mDot * qStar / α ^ 2)

/-- Definitional unfolding of `hllpTempDiscriminant`. -/
theorem hllpTempDiscriminant_def (mDot j T α qStar : ℝ) :
    hllpTempDiscriminant mDot j T α qStar =
      (mDot * j + T) ^ 2 - 4 * (mDot * qStar / α ^ 2) := rfl

/-- Physical (`+`) root of the corrected quadratic temperature equation in `HLLP_{mq}`:
$T^*_+ = \frac{1}{2}\bigl(\dot{m} j + T + \sqrt{\Delta_T}\bigr)$. -/
@[expose]
noncomputable def hllpTempPlusRoot (mDot j T α qStar : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (mDot * j + T + Real.sqrt (hllpTempDiscriminant mDot j T α qStar))

/-- Definitional unfolding of `hllpTempPlusRoot`. -/
theorem hllpTempPlusRoot_def (mDot j T α qStar : ℝ) :
    hllpTempPlusRoot mDot j T α qStar =
      (1 / 2 : ℝ) * (mDot * j + T + Real.sqrt (hllpTempDiscriminant mDot j T α qStar)) := rfl

/-- Secondary (`-`) root of the corrected quadratic temperature equation in `HLLP_{mq}`:
$T^*_- = \frac{1}{2}\bigl(\dot{m} j + T - \sqrt{\Delta_T}\bigr)$. -/
@[expose]
noncomputable def hllpTempMinusRoot (mDot j T α qStar : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (mDot * j + T - Real.sqrt (hllpTempDiscriminant mDot j T α qStar))

/-- Definitional unfolding of `hllpTempMinusRoot`. -/
theorem hllpTempMinusRoot_def (mDot j T α qStar : ℝ) :
    hllpTempMinusRoot mDot j T α qStar =
      (1 / 2 : ℝ) * (mDot * j + T - Real.sqrt (hllpTempDiscriminant mDot j T α qStar)) := rfl

/-- Literal printed `+`-branch formula for $T^*_1$, which retains $T^*$ in the denominator inside
the square root. -/
@[expose]
noncomputable def printedTempPlusFormula (mDot j T α qStar TStar : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (mDot * j + T + Real.sqrt ((mDot * j + T) ^ 2 - 4 * (mDot * qStar / (α ^ 2 * TStar))))

/-- Definitional unfolding of `printedTempPlusFormula`. -/
theorem printedTempPlusFormula_def (mDot j T α qStar TStar : ℝ) :
    printedTempPlusFormula mDot j T α qStar TStar =
      (1 / 2 : ℝ) *
        (mDot * j + T + Real.sqrt ((mDot * j + T) ^ 2 - 4 * (mDot * qStar / (α ^ 2 * TStar)))) :=
  rfl

/-- Concrete positive counterexample showing that the literal printed formula for $T^*_1$ does
not reproduce the solution $T^* = 3$ of $\dot{m} q^* / (\alpha^2 T^*) + T^* = \dot{m} j + T$ at
$(\dot{m}, j, T, \alpha, q^*, T^*) = (1, 1, 3, 1, 3, 3)$, where the printed formula evaluates to
$\frac{1}{2}(4 + \sqrt{12}) \neq 3$. -/
theorem printedQuadraticTempFormula_ne_solution :
    (1 : ℝ) * ((3 : ℝ) / ((1 : ℝ) ^ 2 * 3)) + 3 = 1 * 1 + 3 ∧
      printedTempPlusFormula 1 1 3 1 3 3 = (1 / 2 : ℝ) * (4 + Real.sqrt 12) ∧
      printedTempPlusFormula 1 1 3 1 3 3 ≠ 3 := by
  have heval : printedTempPlusFormula 1 1 3 1 3 3 = (1 / 2 : ℝ) * (4 + Real.sqrt 12) := by
    rw [printedTempPlusFormula_def]
    norm_num
  have hneq : (1 / 2 : ℝ) * (4 + Real.sqrt 12) ≠ 3 := by
    intro h
    have hsq : Real.sqrt 12 = 2 := by linarith
    have h12 : (Real.sqrt 12) ^ 2 = 4 := by rw [hsq]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at h12
    norm_num at h12
  exact ⟨by norm_num, heval, by rw [heval]; exact hneq⟩

/-- Exact equivalence between the quadratic thermal-impulse temperature equation
$\dot{m} q^* / (\alpha^2 T^*) + T^* = \dot{m} j + T$ and membership in
$\{T^*_+, T^*_-\}$ whenever $\alpha \neq 0$, $T^* \neq 0$, and the discriminant is
nonnegative. -/
theorem hllpTemp_quadratic_iff {mDot j T α qStar TStar : ℝ}
    (hα : α ≠ 0) (hTStar : TStar ≠ 0) (hdisc : 0 ≤ hllpTempDiscriminant mDot j T α qStar) :
    mDot * (qStar / (α ^ 2 * TStar)) + TStar = mDot * j + T ↔
      TStar = hllpTempPlusRoot mDot j T α qStar ∨
        TStar = hllpTempMinusRoot mDot j T α qStar := by
  have hden : α ^ 2 * TStar ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα) hTStar
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hsqrt : Real.sqrt (hllpTempDiscriminant mDot j T α qStar) ^ 2 =
      hllpTempDiscriminant mDot j T α qStar := Real.sq_sqrt hdisc
  have hfac : (2 * TStar - (mDot * j + T)) ^ 2 -
        (Real.sqrt (hllpTempDiscriminant mDot j T α qStar)) ^ 2 =
      4 * (TStar ^ 2 - (mDot * j + T) * TStar + mDot * qStar / α ^ 2) := by
    rw [hsqrt, hllpTempDiscriminant_def]
    ring
  have hmul : (mDot * (qStar / (α ^ 2 * TStar)) + TStar = mDot * j + T) ↔
      TStar ^ 2 - (mDot * j + T) * TStar + mDot * qStar / α ^ 2 = 0 := by
    constructor
    · intro h
      have h' : (mDot * qStar / α ^ 2 + TStar ^ 2 - (mDot * j + T) * TStar) / TStar = 0 := by
        field_simp [hα2, hTStar] at h ⊢
        linear_combination h
      exact (div_eq_zero_iff.mp h').resolve_right hTStar |> fun h0 ↦ by linear_combination h0
    · intro h
      field_simp [hden, hα2]
      field_simp [hα2] at h
      linear_combination h
  rw [hmul, hllpTempPlusRoot_def, hllpTempMinusRoot_def]
  constructor
  · intro hq
    have hdiff : (2 * TStar - (mDot * j + T) - Real.sqrt (hllpTempDiscriminant mDot j T α qStar)) *
        (2 * TStar - (mDot * j + T) + Real.sqrt (hllpTempDiscriminant mDot j T α qStar)) = 0 := by
      calc (2 * TStar - (mDot * j + T) - Real.sqrt (hllpTempDiscriminant mDot j T α qStar)) *
            (2 * TStar - (mDot * j + T) + Real.sqrt (hllpTempDiscriminant mDot j T α qStar))
        _ = (2 * TStar - (mDot * j + T)) ^ 2 -
            (Real.sqrt (hllpTempDiscriminant mDot j T α qStar)) ^ 2 := by ring
        _ = 4 * (TStar ^ 2 - (mDot * j + T) * TStar + mDot * qStar / α ^ 2) := hfac
        _ = 0 := by rw [hq, mul_zero]
    rcases mul_eq_zero.mp hdiff with hm | hp
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · have h1 : 2 * ((1 / 2 : ℝ) * (mDot * j + T +
          Real.sqrt (hllpTempDiscriminant mDot j T α qStar))) - (mDot * j + T) =
          Real.sqrt (hllpTempDiscriminant mDot j T α qStar) := by ring
      rw [h1, sub_self] at hfac
      linarith
    · have h1 : 2 * ((1 / 2 : ℝ) * (mDot * j + T -
          Real.sqrt (hllpTempDiscriminant mDot j T α qStar))) - (mDot * j + T) =
          -Real.sqrt (hllpTempDiscriminant mDot j T α qStar) := by ring
      rw [h1, neg_sq, sub_self] at hfac
      linarith

/-- Root-selection check at zero thermal impulse and zero heat flux ($j = 0$, $q^* = 0$, $0 < T$,
$\alpha \neq 0$): the `+` root recovers $T > 0$ identically. -/
theorem hllpTempPlusRoot_zero_flux {mDot α T : ℝ} (hα : α ≠ 0) (hT : 0 < T) :
    hllpTempPlusRoot mDot 0 T α 0 = T := by
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  rw [hllpTempPlusRoot_def, hllpTempDiscriminant_def]
  have harg : (mDot * 0 + T) ^ 2 - 4 * (mDot * 0 / α ^ 2) = T ^ 2 := by
    field_simp [hα2]
    ring
  rw [harg, Real.sqrt_sq hT.le]
  ring

/-- At zero thermal impulse and zero heat flux ($j = 0$, $q^* = 0$, $0 < T$, $\alpha \neq 0$), the
`-` root collapses to the unphysical value $0$. -/
theorem hllpTempMinusRoot_zero_flux {mDot α T : ℝ} (hα : α ≠ 0) (hT : 0 < T) :
    hllpTempMinusRoot mDot 0 T α 0 = 0 := by
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  rw [hllpTempMinusRoot_def, hllpTempDiscriminant_def]
  have harg : (mDot * 0 + T) ^ 2 - 4 * (mDot * 0 / α ^ 2) = T ^ 2 := by
    field_simp [hα2]
    ring
  rw [harg, Real.sqrt_sq hT.le]
  ring

/-- Analytical justification of the `+`-root selection on arbitrary constitutive heat-flux data
$q^* = \alpha^2 T j$ ($\alpha \neq 0$, $|\dot{m} j| < T$): the discriminant simplifies to
$(T - \dot{m} j)^2 \ge 0$ and the `+` root recovers the exact physical temperature $T > 0$. -/
theorem hllpTempPlusRoot_uniform_constitutive {mDot j T α qStar : ℝ}
    (hα : α ≠ 0) (hq : qStar = α ^ 2 * T * j) (hdom : |mDot * j| < T) :
    hllpTempDiscriminant mDot j T α qStar = (T - mDot * j) ^ 2 ∧
      0 ≤ hllpTempDiscriminant mDot j T α qStar ∧
      hllpTempPlusRoot mDot j T α qStar = T := by
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hdisc : hllpTempDiscriminant mDot j T α qStar = (T - mDot * j) ^ 2 := by
    rw [hllpTempDiscriminant_def, hq]
    field_simp [hα2]
    ring
  have hTmj : 0 < T - mDot * j := by linarith [(abs_lt.mp hdom).2]
  have hplus : hllpTempPlusRoot mDot j T α qStar = T := by
    rw [hllpTempPlusRoot_def, hdisc, Real.sqrt_sq hTmj.le]
    ring
  exact ⟨hdisc, hdisc ▸ sq_nonneg (T - mDot * j), hplus⟩

/-- Under the constitutive law $q^* = \alpha^2 T j$ ($\alpha \neq 0$, $|\dot{m} j| < T$), the `-`
root evaluates to $\dot{m} j$, explaining why only the `+` root is physically meaningful. -/
theorem hllpTempMinusRoot_uniform_constitutive {mDot j T α qStar : ℝ}
    (hα : α ≠ 0) (hq : qStar = α ^ 2 * T * j) (hdom : |mDot * j| < T) :
    hllpTempMinusRoot mDot j T α qStar = mDot * j := by
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hdisc : hllpTempDiscriminant mDot j T α qStar = (T - mDot * j) ^ 2 := by
    rw [hllpTempDiscriminant_def, hq]
    field_simp [hα2]
    ring
  have hTmj : 0 < T - mDot * j := by linarith [(abs_lt.mp hdom).2]
  rw [hllpTempMinusRoot_def, hdisc, Real.sqrt_sq hTmj.le]
  ring

/-- `HLLP_{mq}` temperature update with EOS fallback when the quadratic discriminant is negative:
returns `hllpTempPlusRoot` when $0 \le \Delta_T$, and otherwise evaluates the equilibrium EOS
`eosTemp ρStar (eStar - uStar ^ 2 / 2)` neglecting the mesoscopic thermal impulse energy
contribution. -/
@[expose]
noncomputable def hllpMqTempWithFallback
    (eosTemp : ℝ → ℝ → ℝ) (mDot j T α qStar ρStar eStar uStar : ℝ) : ℝ :=
  if 0 ≤ hllpTempDiscriminant mDot j T α qStar then
    hllpTempPlusRoot mDot j T α qStar
  else
    eosTemp ρStar (eStar - uStar ^ 2 / 2)

/-- Definitional unfolding of `hllpMqTempWithFallback`. -/
theorem hllpMqTempWithFallback_def
    (eosTemp : ℝ → ℝ → ℝ) (mDot j T α qStar ρStar eStar uStar : ℝ) :
    hllpMqTempWithFallback eosTemp mDot j T α qStar ρStar eStar uStar =
      (if 0 ≤ hllpTempDiscriminant mDot j T α qStar then
        hllpTempPlusRoot mDot j T α qStar
      else
        eosTemp ρStar (eStar - uStar ^ 2 / 2)) := rfl

/-- Star thermal impulse $j^*$ obtained from the outer thermal-impulse jump condition
$\dot{m} j + T = \dot{m} j^* + T^*$ once $T^*$ has been determined:
$j^* = j + (T - T^*) / \dot{m}$. -/
@[expose]
noncomputable def hllpStarThermalImpulse (mDot j T TStar : ℝ) : ℝ :=
  j + (T - TStar) / mDot

/-- Definitional unfolding of `hllpStarThermalImpulse`. -/
theorem hllpStarThermalImpulse_def (mDot j T TStar : ℝ) :
    hllpStarThermalImpulse mDot j T TStar = j + (T - TStar) / mDot := rfl

/-- Whenever $\dot{m} \neq 0$, `hllpStarThermalImpulse` satisfies the outer thermal-impulse jump
relation $\dot{m} j + T = \dot{m} j^* + T^*$. -/
theorem hllpStarThermalImpulse_outer_jump {mDot : ℝ} (hm : mDot ≠ 0) (j T TStar : ℝ) :
    mDot * hllpStarThermalImpulse mDot j T TStar + TStar = mDot * j + T := by
  rw [hllpStarThermalImpulse_def]
  field_simp [hm]
  ring

/-- Whenever $\dot{m} \neq 0$, $\alpha \neq 0$, $T^* \neq 0$, and $T^*$ solves the quadratic
temperature equation $\dot{m} q^* / (\alpha^2 T^*) + T^* = \dot{m} j + T$, the star thermal
impulse `hllpStarThermalImpulse` recovers the constitutive heat-flux relation
$q^* = \alpha^2 T^* j^*$. -/
theorem hllpStarThermalImpulse_constitutive {mDot j T α qStar TStar : ℝ}
    (hm : mDot ≠ 0) (hα : α ≠ 0) (hTStar : TStar ≠ 0)
    (hq : mDot * (qStar / (α ^ 2 * TStar)) + TStar = mDot * j + T) :
    α ^ 2 * TStar * hllpStarThermalImpulse mDot j T TStar = qStar := by
  have houter := hllpStarThermalImpulse_outer_jump hm j T TStar
  have h1 : mDot * hllpStarThermalImpulse mDot j T TStar =
      mDot * (qStar / (α ^ 2 * TStar)) := by linarith
  have h2 : hllpStarThermalImpulse mDot j T TStar = qStar / (α ^ 2 * TStar) :=
    mul_left_cancel₀ hm h1
  rw [h2]
  exact mul_div_cancel₀ qStar (mul_ne_zero (pow_ne_zero 2 hα) hTStar)

/-- Effective interfacial temperature jump $\Delta T$ induced by the corrected thermal-impulse
jump relation across the phase interface:
$\Delta T = (\dot{m}^* j^*_v + T^*_v) - (\dot{m}^* j^*_l + T^*_l)$. -/
@[expose]
def hllpEffectiveTempJump (mDotStar jStarL TStarL jStarV TStarV : ℝ) : ℝ :=
  (mDotStar * jStarV + TStarV) - (mDotStar * jStarL + TStarL)

/-- Definitional unfolding of `hllpEffectiveTempJump`. -/
theorem hllpEffectiveTempJump_def (mDotStar jStarL TStarL jStarV TStarV : ℝ) :
    hllpEffectiveTempJump mDotStar jStarL TStarL jStarV TStarV =
      (mDotStar * jStarV + TStarV) - (mDotStar * jStarL + TStarL) := rfl

/-- On equal left and right star states $(j^*, T^*)$, `hllpEffectiveTempJump` vanishes. -/
@[simp, grind =]
theorem hllpEffectiveTempJump_self (mDotStar jStar TStar : ℝ) :
    hllpEffectiveTempJump mDotStar jStar TStar jStar TStar = 0 := by
  rw [hllpEffectiveTempJump_def]
  ring

end TemperatureSolver

end Papers.arxiv_2403_01847
