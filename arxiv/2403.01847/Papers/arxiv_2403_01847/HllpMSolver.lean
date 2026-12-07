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

public import Papers.arxiv_2403_01847.ThermodynamicRiemann

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled `HLLP_{mq}` Witness and Simplified `HLLP_m` Riemann Solver (`arxiv-2403.01847`)

Formalization of the joint non-degenerate evaporating witness for the full coupled mechanical–
thermodynamic `HLLP_{mq}` system together with the simplified `HLLP_m` solver and its exact
residual analysis against `HLLP_{mq}`, corresponding to Section 3.4 of
Mossier–Jöns–Chiocchetti–Beck–Munz (`arXiv:2403.01847v1`).

## Main declarations

- **Joint coupled `HLLP_{mq}` witness**:
  `hllpMq_coupled_evaporating_witness`.
- **Simplified `HLLP_m` solver and comparison with `HLLP_{mq}`**:
  `hllpMInitEnergyLeft`, `hllpMInitEnergyRight`, `hllpMInitEnergy_satisfies_no_q_jumps`,
  `printedHllpMHeatFluxLeft`, `printedHllpMHeatFluxLeft_spurious_uniform`,
  `hllpMCorrHeatFluxLeft`, `hllpMCorrEnergyLeft`, `hllpMCorrEnergyRight`,
  `hllpMCorr_satisfies_outer_energy_jumps`, `hllpMCorr_eq_hllpMq_of_zero_massFlux`, and
  `hllpMCorr_interface_energy_residual`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`),
Section 3.4 ($\text{HLLP}_m$, Eqs. (62)–(64), lines 780–819).

## Formalization Notes

**`HLLP_m` heat-flux correction formula (Eq. (64), line 813)**:
the printed text writes the outer mass fluxes $\dot{m}_v, \dot{m}_l$ in place of $\dot{m}^*$.
`printedHllpMHeatFluxLeft_spurious_uniform` proves that the literal printed formula generates a
nonzero spurious heat flux $-(\rho_v c_{s,v} + \rho_l c_{s,l}) e \ne 0$ on uniform resting data,
whereas replacing $\dot{m}_v, \dot{m}_l$ by $\dot{m}^*$ in `hllpMCorrHeatFluxLeft` yields exact
coincidence with `HLLP_{mq}` at $\dot{m}^* = 0$ and characterizes the $O(\dot{m}^* q)$ interface
energy residual in general.
-/

public section

namespace Papers.arxiv_2403_01847

/-! ### 1. Coupled `HLLP_{mq}` Joint Evaporating Witness -/

section CoupledWitness

/-- **Coupled `HLLP_{mq}` Joint Evaporating Witness**: concrete non-degenerate evaporating
two-phase state ($\rho_l = 10, \rho_v = 1$, $c_{s,l} = 2, c_{s,v} = 4$, $\dot{m}^* = 2 > 0$,
$\Delta p_\sigma = 1 > 0$, $q^*_v = 1 \neq 0$) showing that the full coupled mechanical jump system,
positive star densities, corrected energy jump system, quadratic temperature `+` roots,
constitutive heat-flux relations $q^* = \alpha^2 T^* j^*$, and 3-wave integral energy balance are
all jointly inhabited with strictly positive intermediate densities and temperatures. -/
theorem hllpMq_coupled_evaporating_witness :
    let sL := davisWaveSpeedLeft 0 2
    let sV := davisWaveSpeedRight 0 4
    let mL := outerMassFluxLeft 10 0 sL
    let mV := outerMassFluxRight 1 0 sV
    let mDotStar : ℝ := 2
    let ΔpSigma : ℝ := 1
    let eL : ℝ := 2984 / 405
    let eV : ℝ := 1
    let TL : ℝ := 21
    let TV : ℝ := 3
    let qStarV : ℝ := 1
    let α : ℝ := 1
    let sSharp := hllpInterfaceSpeed 10 0 5 sL 1 0 2 sV mDotStar ΔpSigma
    let ρStarL := hllpStarDensityLeft 10 0 sL sSharp mDotStar
    let ρStarV := hllpStarDensityRight 1 0 sV sSharp mDotStar
    let uStarL := hllpStarVelocityLeft 10 0 sL sSharp mDotStar
    let uStarV := hllpStarVelocityRight 1 0 sV sSharp mDotStar
    let pStarL := hllpStarPressureLeft 10 0 5 sL uStarL
    let pStarV := hllpStarPressureRight 1 0 2 sV uStarV
    let eStarV := hllpMqStarEnergyRight mV eV 0 2 0 uStarV pStarV qStarV
    let eStarL := hllpMqStarEnergyLeft mL eL 0 5 0 mV eV 0 2 0 mDotStar uStarV pStarV sSharp
      ΔpSigma qStarV
    let qStarL := hllpMqStarHeatFluxLeft mL eL 0 5 0 uStarL pStarL eStarL
    let TStarL := hllpTempPlusRoot mL 0 TL α qStarL
    let TStarV := hllpTempPlusRoot mV 0 TV α qStarV
    let jStarL := hllpStarThermalImpulse mL 0 TL TStarL
    let jStarV := hllpStarThermalImpulse mV 0 TV TStarV
    SatisfiesMechanicalJump 10 0 5 sL 1 0 2 sV mDotStar ΔpSigma
        ρStarL ρStarV uStarL uStarV pStarL pStarV sSharp ∧
      0 < ρStarL ∧ 0 < ρStarV ∧ sL < sSharp ∧ sSharp < sV ∧
      SatisfiesEnergyJump mL eL 0 5 0 mV eV 0 2 0 mDotStar uStarL pStarL uStarV pStarV
        sSharp ΔpSigma qStarV eStarL eStarV qStarL ∧
      0 < TStarL ∧ 0 < TStarV ∧
      α ^ 2 * TStarL * jStarL = qStarL ∧ α ^ 2 * TStarV * jStarV = qStarV ∧
      (sSharp - sL) * (ρStarL * eStarL) + (sV - sSharp) * (ρStarV * eStarV) =
        sV * (1 * eV) - sL * (10 * eL) -
          (((1 * eV + 2) * 0 + 0) - ((10 * eL + 5) * 0 + 0) - sSharp * ΔpSigma) := by
  dsimp only
  set sL := davisWaveSpeedLeft 0 2
  set sV := davisWaveSpeedRight 0 4
  set mL := outerMassFluxLeft 10 0 sL
  set mV := outerMassFluxRight 1 0 sV
  have hsL_val : sL = -2 := by simp [sL, davisWaveSpeedLeft_def]
  have hsV_val : sV = 4 := by simp [sV, davisWaveSpeedRight_def]
  have hmL_val : mL = 20 := by simp [mL, sL, outerMassFluxLeft_davis]; norm_num
  have hmV_val : mV = -4 := by simp [mV, sV, outerMassFluxRight_davis]
  set sS := hllpInterfaceSpeed 10 0 5 sL 1 0 2 sV 2 1
  have hsS_val : sS = -1 / 3 := by
    rw [show sS = hllpInterfaceSpeed 10 0 5 sL 1 0 2 sV 2 1 from rfl, hllpInterfaceSpeed_def]
    change (5 - 2 + mL * 0 - mV * 0 + 1 + 2 * (sL - sV)) / (mL - mV) = -1 / 3
    rw [hmL_val, hmV_val, hsL_val, hsV_val]
    norm_num
  set ρSL := hllpStarDensityLeft 10 0 sL sS 2
  set ρSV := hllpStarDensityRight 1 0 sV sS 2
  set uSL := hllpStarVelocityLeft 10 0 sL sS 2
  set uSV := hllpStarVelocityRight 1 0 sV sS 2
  set pSL := hllpStarPressureLeft 10 0 5 sL uSL
  set pSV := hllpStarPressureRight 1 0 2 sV uSV
  have hmech : SatisfiesMechanicalJump 10 0 5 sL 1 0 2 sV 2 1
      ρSL ρSV uSL uSV pSL pSV sS := by
    refine (satisfiesMechanicalJump_iff ?_ ?_ ?_ ?_ ?_).mpr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · change mL ≠ mV; rw [hmL_val, hmV_val]; norm_num
    · change sS ≠ sL; rw [hsS_val, hsL_val]; norm_num
    · change sS ≠ sV; rw [hsS_val, hsV_val]; norm_num
    · change (2 : ℝ) ≠ mL; rw [hmL_val]; norm_num
    · change (2 : ℝ) ≠ mV; rw [hmV_val]; norm_num
  have hsL_lt : sL < sS := by rw [hsS_val, hsL_val]; norm_num
  have hsV_gt : sS < sV := by rw [hsS_val, hsV_val]; norm_num
  have hρL_pos : 0 < ρSL :=
    hllpStarDensityLeft_pos hsL_lt (by change (2 : ℝ) < mL; rw [hmL_val]; norm_num)
  have hρV_pos : 0 < ρSV :=
    hllpStarDensityRight_pos hsV_gt (by change mV < 2; rw [hmV_val]; norm_num)
  set eSV := hllpMqStarEnergyRight mV 1 0 2 0 uSV pSV 1
  set eSL := hllpMqStarEnergyLeft mL (2984 / 405) 0 5 0 mV 1 0 2 0 2 uSV pSV sS 1 1
  set qSL := hllpMqStarHeatFluxLeft mL (2984 / 405) 0 5 0 uSL pSL eSL
  have hene : SatisfiesEnergyJump mL (2984 / 405) 0 5 0 mV 1 0 2 0 2
      uSL pSL uSV pSV sS 1 1 eSL eSV qSL := by
    refine (satisfiesEnergyJump_iff (by rw [hmV_val]; norm_num) (by rw [hmL_val]; norm_num)).mpr
      ⟨rfl, rfl, rfl⟩
  have hqL_val : qSL = 1 := by
    simp only [qSL, eSL, uSL, uSV, pSL, pSV, hllpMqStarHeatFluxLeft_def,
      hllpMqStarEnergyLeft_def, hllpMqStarEnergyRight_def, hllpStarVelocityLeft_def,
      hllpStarVelocityRight_def, hllpStarPressureLeft_def, hllpStarPressureRight_def, hsS_val]
    change (mL * (2984 / 405) + 0 * 5 + 0 - mL * ((mL * (2984 / 405) + 0 * 5 + 0 -
      (2 * ((mV * 1 + 0 * 2 + 0 - (mV * (-1 / 3) - 2 * sV) / (mV - 2) *
        (2 + mV * (0 - (mV * (-1 / 3) - 2 * sV) / (mV - 2))) - 1) / mV) +
        (mV * (-1 / 3) - 2 * sV) / (mV - 2) *
        (2 + mV * (0 - (mV * (-1 / 3) - 2 * sV) / (mV - 2))) + 1 - (-1 / 3) * 1)) / (mL - 2)) -
      (mL * (-1 / 3) - 2 * sL) / (mL - 2) *
      (5 + mL * (0 - (mL * (-1 / 3) - 2 * sL) / (mL - 2)))) = 1
    rw [hmL_val, hmV_val, hsL_val, hsV_val]
    norm_num
  have hdiscL : hllpTempDiscriminant mL 0 21 1 1 = 19 ^ 2 := by
    rw [hllpTempDiscriminant_def, hmL_val]
    norm_num
  have hTL_val : hllpTempPlusRoot mL 0 21 1 1 = 20 := by
    rw [hllpTempPlusRoot_def, hdiscL, Real.sqrt_sq (by norm_num), hmL_val]
    norm_num
  have hdiscV : hllpTempDiscriminant mV 0 3 1 1 = 5 ^ 2 := by
    rw [hllpTempDiscriminant_def, hmV_val]
    norm_num
  have hTV_val : hllpTempPlusRoot mV 0 3 1 1 = 4 := by
    rw [hllpTempPlusRoot_def, hdiscV, Real.sqrt_sq (by norm_num), hmV_val]
    norm_num
  have hTL_pos : 0 < hllpTempPlusRoot mL 0 21 1 qSL := by
    rw [hqL_val, hTL_val]; norm_num
  have hTV_pos : 0 < hllpTempPlusRoot mV 0 3 1 1 := by
    rw [hTV_val]; norm_num
  have hconstL : 1 ^ 2 * hllpTempPlusRoot mL 0 21 1 1 *
      hllpStarThermalImpulse mL 0 21 (hllpTempPlusRoot mL 0 21 1 1) = 1 := by
    refine hllpStarThermalImpulse_constitutive (by rw [hmL_val]; norm_num) one_ne_zero
      (by rw [hTL_val]; norm_num) ?_
    exact (hllpTemp_quadratic_iff one_ne_zero (by rw [hTL_val]; norm_num)
      (by rw [hdiscL]; positivity)).mpr (Or.inl rfl)
  have hconstV : 1 ^ 2 * hllpTempPlusRoot mV 0 3 1 1 *
      hllpStarThermalImpulse mV 0 3 (hllpTempPlusRoot mV 0 3 1 1) = 1 := by
    refine hllpStarThermalImpulse_constitutive (by rw [hmV_val]; norm_num) one_ne_zero
      (by rw [hTV_val]; norm_num) ?_
    exact (hllpTemp_quadratic_iff one_ne_zero (by rw [hTV_val]; norm_num)
      (by rw [hdiscV]; positivity)).mpr (Or.inl rfl)
  have hm1 := hmech.1
  have hm2 := hmech.2.1
  have hm3 := hmech.2.2.1
  have hm4 := hmech.2.2.2.1
  have hbal := hllpMq_integral_energy_balance hm1 hm2 hm3 hm4 hene
  refine ⟨hmech, hρL_pos, hρV_pos, hsL_lt, hsV_gt, hene, hTL_pos, hTV_pos, ?_, hconstV, hbal⟩
  simpa only [hqL_val] using hconstL

end CoupledWitness

/-! ### 2. The Simplified `HLLP_m` Solver and Comparison with `HLLP_{mq}` -/

section HllpM

/-- Initial no-heat-flux left star energy
$e^*_{l,\mathrm{init}} = (\dot{m}_l e_l + u_l p_l - u^*_l p^*_l) / \dot{m}_l$
in the simplified `HLLP_m` solver. -/
@[expose]
noncomputable def hllpMInitEnergyLeft (mL eL uL pL uStarL pStarL : ℝ) : ℝ :=
  (mL * eL + uL * pL - uStarL * pStarL) / mL

/-- Definitional unfolding of `hllpMInitEnergyLeft`. -/
theorem hllpMInitEnergyLeft_def (mL eL uL pL uStarL pStarL : ℝ) :
    hllpMInitEnergyLeft mL eL uL pL uStarL pStarL =
      (mL * eL + uL * pL - uStarL * pStarL) / mL := rfl

/-- Initial no-heat-flux right star energy
$e^*_{v,\mathrm{init}} = (\dot{m}_v e_v + u_v p_v - u^*_v p^*_v) / \dot{m}_v$
in the simplified `HLLP_m` solver. -/
@[expose]
noncomputable def hllpMInitEnergyRight (mV eV uV pV uStarV pStarV : ℝ) : ℝ :=
  (mV * eV + uV * pV - uStarV * pStarV) / mV

/-- Definitional unfolding of `hllpMInitEnergyRight`. -/
theorem hllpMInitEnergyRight_def (mV eV uV pV uStarV pStarV : ℝ) :
    hllpMInitEnergyRight mV eV uV pV uStarV pStarV =
      (mV * eV + uV * pV - uStarV * pStarV) / mV := rfl

/-- Whenever $\dot{m}_l \neq 0$ and $\dot{m}_v \neq 0$, `hllpMInitEnergyLeft` and
`hllpMInitEnergyRight` satisfy the outer no-heat-flux energy jump equations. -/
theorem hllpMInitEnergy_satisfies_no_q_jumps
    {mL eL uL pL uStarL pStarL mV eV uV pV uStarV pStarV : ℝ}
    (hmL : mL ≠ 0) (hmV : mV ≠ 0) :
    mL * hllpMInitEnergyLeft mL eL uL pL uStarL pStarL + uStarL * pStarL = mL * eL + uL * pL ∧
      mV * hllpMInitEnergyRight mV eV uV pV uStarV pStarV + uStarV * pStarV =
        mV * eV + uV * pV := by
  rw [hllpMInitEnergyLeft_def, hllpMInitEnergyRight_def]
  constructor <;> [field_simp [hmL]; field_simp [hmV]] <;> ring

/-- Literal printed heat-flux correction formula using outer mass fluxes $\dot{m}_v, \dot{m}_l$ in
place of $\dot{m}^*$. -/
@[expose]
def printedHllpMHeatFluxLeft
    (mL mV eInitL eInitV uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV : ℝ) : ℝ :=
  mV * eInitV + uStarV * pStarV + qStarV - (mL * eInitL + uStarL * pStarL + sSharp * ΔpSigma)

/-- Definitional unfolding of `printedHllpMHeatFluxLeft`. -/
theorem printedHllpMHeatFluxLeft_def
    (mL mV eInitL eInitV uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV : ℝ) :
    printedHllpMHeatFluxLeft mL mV eInitL eInitV uStarL pStarL uStarV pStarV
        sSharp ΔpSigma qStarV =
      mV * eInitV + uStarV * pStarV + qStarV -
        (mL * eInitL + uStarL * pStarL + sSharp * ΔpSigma) := rfl

/-- On uniform resting data with $e > 0$ and positive Davis outer acoustic parameters
($\rho_l, c_{s,l}, \rho_v, c_{s,v} > 0$), the literal printed `HLLP_m` heat-flux formula produces
a nonzero spurious heat flux $-(\rho_v c_{s,v} + \rho_l c_{s,l}) e \neq 0$. -/
theorem printedHllpMHeatFluxLeft_spurious_uniform
    {ρL csL ρV csV e p sSharp : ℝ}
    (hρL : 0 < ρL) (hcsL : 0 < csL) (hρV : 0 < ρV) (hcsV : 0 < csV) (he : 0 < e) :
    let mL := outerMassFluxLeft ρL 0 (davisWaveSpeedLeft 0 csL)
    let mV := outerMassFluxRight ρV 0 (davisWaveSpeedRight 0 csV)
    let eInitL := hllpMInitEnergyLeft mL e 0 p 0 p
    let eInitV := hllpMInitEnergyRight mV e 0 p 0 p
    printedHllpMHeatFluxLeft mL mV eInitL eInitV 0 p 0 p sSharp 0 0 =
      -(ρV * csV + ρL * csL) * e ∧
      printedHllpMHeatFluxLeft mL mV eInitL eInitV 0 p 0 p sSharp 0 0 ≠ 0 := by
  dsimp only
  set mL := outerMassFluxLeft ρL 0 (davisWaveSpeedLeft 0 csL)
  set mV := outerMassFluxRight ρV 0 (davisWaveSpeedRight 0 csV)
  have hmL : mL ≠ 0 := (outerMassFluxLeft_davis_pos hρL hcsL 0).ne'
  have hmV : mV ≠ 0 := (outerMassFluxRight_davis_neg hρV hcsV 0).ne
  have hmL_val : mL = ρL * csL := outerMassFluxLeft_davis ρL 0 csL
  have hmV_val : mV = -(ρV * csV) := outerMassFluxRight_davis ρV 0 csV
  have heInitL : hllpMInitEnergyLeft mL e 0 p 0 p = e := by
    rw [hllpMInitEnergyLeft_def, zero_mul, sub_zero, add_zero, mul_div_cancel_left₀ _ hmL]
  have heInitV : hllpMInitEnergyRight mV e 0 p 0 p = e := by
    rw [hllpMInitEnergyRight_def, zero_mul, sub_zero, add_zero, mul_div_cancel_left₀ _ hmV]
  have hval : printedHllpMHeatFluxLeft mL mV (hllpMInitEnergyLeft mL e 0 p 0 p)
      (hllpMInitEnergyRight mV e 0 p 0 p) 0 p 0 p sSharp 0 0 = -(ρV * csV + ρL * csL) * e := by
    rw [printedHllpMHeatFluxLeft_def, heInitL, heInitV, hmL_val, hmV_val]
    ring
  have hpos : 0 < ρV * csV + ρL * csL := add_pos (mul_pos hρV hcsV) (mul_pos hρL hcsL)
  have hneq : -(ρV * csV + ρL * csL) * e ≠ 0 := by
    nlinarith
  exact ⟨hval, by rw [hval]; exact hneq⟩

/-- Repaired `HLLP_m` heat-flux correction formula for $q^*_l$ using the interfacial mass flux
$\dot{m}^*$:
$q^*_l = \dot{m}^* e^*_{v,\mathrm{init}} + u^*_v p^*_v + q^*_v
  - (\dot{m}^* e^*_{l,\mathrm{init}} + u^*_l p^*_l + s^{\#} \Delta p_\sigma)$. -/
@[expose]
def hllpMCorrHeatFluxLeft
    (mDotStar eInitL eInitV uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV : ℝ) : ℝ :=
  mDotStar * eInitV + uStarV * pStarV + qStarV -
    (mDotStar * eInitL + uStarL * pStarL + sSharp * ΔpSigma)

/-- Definitional unfolding of `hllpMCorrHeatFluxLeft`. -/
theorem hllpMCorrHeatFluxLeft_def
    (mDotStar eInitL eInitV uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV : ℝ) :
    hllpMCorrHeatFluxLeft mDotStar eInitL eInitV uStarL pStarL uStarV pStarV
        sSharp ΔpSigma qStarV =
      mDotStar * eInitV + uStarV * pStarV + qStarV -
        (mDotStar * eInitL + uStarL * pStarL + sSharp * ΔpSigma) := rfl

/-- Corrected left star energy $e^*_{l,\mathrm{corr}}$ in `HLLP_m` computed from the outer left
energy jump with the heat fluxes $(q_l, q^*_l)$ restored. -/
@[expose]
noncomputable def hllpMCorrEnergyLeft (mL eL uL pL qL uStarL pStarL qStarL : ℝ) : ℝ :=
  (mL * eL + uL * pL + qL - uStarL * pStarL - qStarL) / mL

/-- Definitional unfolding of `hllpMCorrEnergyLeft`. -/
theorem hllpMCorrEnergyLeft_def (mL eL uL pL qL uStarL pStarL qStarL : ℝ) :
    hllpMCorrEnergyLeft mL eL uL pL qL uStarL pStarL qStarL =
      (mL * eL + uL * pL + qL - uStarL * pStarL - qStarL) / mL := rfl

/-- Corrected right star energy $e^*_{v,\mathrm{corr}}$ in `HLLP_m` computed from the outer right
energy jump with the heat fluxes $(q_v, q^*_v)$ restored. -/
@[expose]
noncomputable def hllpMCorrEnergyRight (mV eV uV pV qV uStarV pStarV qStarV : ℝ) : ℝ :=
  (mV * eV + uV * pV + qV - uStarV * pStarV - qStarV) / mV

/-- Definitional unfolding of `hllpMCorrEnergyRight`. -/
theorem hllpMCorrEnergyRight_def (mV eV uV pV qV uStarV pStarV qStarV : ℝ) :
    hllpMCorrEnergyRight mV eV uV pV qV uStarV pStarV qStarV =
      (mV * eV + uV * pV + qV - uStarV * pStarV - qStarV) / mV := rfl

/-- Whenever $\dot{m}_l \neq 0$ and $\dot{m}_v \neq 0$, the corrected `HLLP_m` energies
`hllpMCorrEnergyLeft` and `hllpMCorrEnergyRight` satisfy both outer energy jump conditions. -/
theorem hllpMCorr_satisfies_outer_energy_jumps
    {mL eL uL pL qL uStarL pStarL qStarL mV eV uV pV qV uStarV pStarV qStarV : ℝ}
    (hmL : mL ≠ 0) (hmV : mV ≠ 0) :
    mL * hllpMCorrEnergyLeft mL eL uL pL qL uStarL pStarL qStarL + uStarL * pStarL + qStarL =
        mL * eL + uL * pL + qL ∧
      mV * hllpMCorrEnergyRight mV eV uV pV qV uStarV pStarV qStarV + uStarV * pStarV + qStarV =
        mV * eV + uV * pV + qV := by
  rw [hllpMCorrEnergyLeft_def, hllpMCorrEnergyRight_def]
  constructor <;> [field_simp [hmL]; field_simp [hmV]] <;> ring

/-- Exact coincidence of the corrected `HLLP_m` and `HLLP_{mq}` energy/heat-flux solutions at
zero interfacial mass flux ($\dot{m}^* = 0$, $\dot{m}_l \neq 0$, $\dot{m}_v \neq 0$). -/
theorem hllpMCorr_eq_hllpMq_of_zero_massFlux
    {mL eL uL pL qL mV eV uV pV qV uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV : ℝ}
    (hmL : mL ≠ 0) (hmV : mV ≠ 0) :
    let eInitL := hllpMInitEnergyLeft mL eL uL pL uStarL pStarL
    let eInitV := hllpMInitEnergyRight mV eV uV pV uStarV pStarV
    let qCorrL :=
      hllpMCorrHeatFluxLeft 0 eInitL eInitV uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV
    let eCorrL := hllpMCorrEnergyLeft mL eL uL pL qL uStarL pStarL qCorrL
    let eCorrV := hllpMCorrEnergyRight mV eV uV pV qV uStarV pStarV qStarV
    let eMqL :=
      hllpMqStarEnergyLeft mL eL uL pL qL mV eV uV pV qV 0 uStarV pStarV sSharp ΔpSigma qStarV
    let eMqV := hllpMqStarEnergyRight mV eV uV pV qV uStarV pStarV qStarV
    let qMqL := hllpMqStarHeatFluxLeft mL eL uL pL qL uStarL pStarL eMqL
    qCorrL = qMqL ∧ eCorrL = eMqL ∧ eCorrV = eMqV := by
  dsimp only
  have hmV' : mV ≠ 0 := hmV
  have heV : hllpMCorrEnergyRight mV eV uV pV qV uStarV pStarV qStarV =
      hllpMqStarEnergyRight mV eV uV pV qV uStarV pStarV qStarV := rfl
  have hq :
      hllpMCorrHeatFluxLeft 0 (hllpMInitEnergyLeft mL eL uL pL uStarL pStarL)
          (hllpMInitEnergyRight mV eV uV pV uStarV pStarV)
          uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV =
        hllpMqStarHeatFluxLeft mL eL uL pL qL uStarL pStarL
          (hllpMqStarEnergyLeft mL eL uL pL qL mV eV uV pV qV 0 uStarV pStarV sSharp ΔpSigma
            qStarV) := by
    rw [hllpMCorrHeatFluxLeft_def, hllpMqStarHeatFluxLeft_def, hllpMqStarEnergyLeft_def]
    field_simp [hmL, hmV']
    ring
  have heL :
      hllpMCorrEnergyLeft mL eL uL pL qL uStarL pStarL
          (hllpMCorrHeatFluxLeft 0 (hllpMInitEnergyLeft mL eL uL pL uStarL pStarL)
            (hllpMInitEnergyRight mV eV uV pV uStarV pStarV)
            uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV) =
        hllpMqStarEnergyLeft mL eL uL pL qL mV eV uV pV qV 0 uStarV pStarV sSharp ΔpSigma
          qStarV := by
    rw [hq, hllpMCorrEnergyLeft_def, hllpMqStarHeatFluxLeft_def, hllpMqStarEnergyLeft_def]
    field_simp [hmL, hmV']
    ring
  exact ⟨hq, heL, heV⟩

/-- Exact interface energy residual of the single-pass `HLLP_m` correction step for general
$\dot{m}^*$: when $\dot{m}_l \neq 0$ and $\dot{m}_v \neq 0$, the difference between the right and
left corrected interface energy fluxes equals
$\dot{m}^* \bigl((q_v - q^*_v) / \dot{m}_v - (q_l - q^*_l) / \dot{m}_l\bigr)$, which vanishes
at $\dot{m}^* = 0$ (recovering `HLLP_{mq}`) and quantifies the $O(\dot{m}^* q)$ discrepancy when
$\dot{m}^* \neq 0$. -/
theorem hllpMCorr_interface_energy_residual
    {mL eL uL pL qL mV eV uV pV qV mDotStar uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV : ℝ}
    (hmL : mL ≠ 0) (hmV : mV ≠ 0) :
    let eInitL := hllpMInitEnergyLeft mL eL uL pL uStarL pStarL
    let eInitV := hllpMInitEnergyRight mV eV uV pV uStarV pStarV
    let qCorrL :=
      hllpMCorrHeatFluxLeft mDotStar eInitL eInitV uStarL pStarL uStarV pStarV sSharp ΔpSigma qStarV
    let eCorrL := hllpMCorrEnergyLeft mL eL uL pL qL uStarL pStarL qCorrL
    let eCorrV := hllpMCorrEnergyRight mV eV uV pV qV uStarV pStarV qStarV
    (mDotStar * eCorrV + uStarV * pStarV + qStarV) -
        (mDotStar * eCorrL + uStarL * pStarL + qCorrL + sSharp * ΔpSigma) =
      mDotStar * ((qV - qStarV) / mV - (qL - qCorrL) / mL) := by
  dsimp only
  rw [hllpMCorrEnergyLeft_def, hllpMCorrEnergyRight_def, hllpMCorrHeatFluxLeft_def,
    hllpMInitEnergyLeft_def, hllpMInitEnergyRight_def]
  field_simp [hmL, hmV]
  ring

end HllpM

end Papers.arxiv_2403_01847
