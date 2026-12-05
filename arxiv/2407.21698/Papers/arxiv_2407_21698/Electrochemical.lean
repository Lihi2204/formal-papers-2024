

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun
   Xu, "Long-Term Energy Management for Microgrid with Hybrid Hydrogen-Battery Energy Storage: A
   Prediction-Free Coordinated Optimization Framework", arXiv:2407.21698v2,
   https://arxiv.org/abs/2407.21698v2, DOI: https://doi.org/10.1016/j.apenergy.2024.124485.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Semi-Empirical Alkaline Electrolyzer and PEMFC Electrochemical Equations

Formalizes the semi-empirical polarization, Faraday-efficiency, hydrogen-mass-flow, and
power-dependent conversion-efficiency models for alkaline water electrolyzers and proton exchange
membrane fuel cells (PEMFC) from Section 2.2 and Section 2.3 of Qi–Huang–Fan–Xu
(`arXiv:2407.21698`).

## Main declarations

- **Alkaline water electrolyzer**: `Papers.arxiv_2407_21698.ElectrolyzerParams`,
  `Papers.arxiv_2407_21698.electrolyzerCellVoltage`, `Papers.arxiv_2407_21698.faradayEfficiency`,
  `Papers.arxiv_2407_21698.hydrogenProductionRate`,
  `Papers.arxiv_2407_21698.electrolyzerStackPower`,
  `Papers.arxiv_2407_21698.electrolyzerChargeEfficiency`,
  `Papers.arxiv_2407_21698.electrolyzerChargeEfficiency_eq_prod_div_power`,
  `Papers.arxiv_2407_21698.faradayEfficiency_mem_Icc`,
  `Papers.arxiv_2407_21698.electrolyzerCellVoltage_pos`,
  `Papers.arxiv_2407_21698.strictMonoOn_electrolyzerCellVoltage`.
- **PEMFC**: `Papers.arxiv_2407_21698.PemfcParams`, `Papers.arxiv_2407_21698.pemfcNernstVoltage`,
  `Papers.arxiv_2407_21698.pemfcActivationLoss`, `Papers.arxiv_2407_21698.pemfcOhmicLoss`,
  `Papers.arxiv_2407_21698.pemfcConcentrationLoss`, `Papers.arxiv_2407_21698.pemfcCellVoltage`,
  `Papers.arxiv_2407_21698.hydrogenConsumptionRate`, `Papers.arxiv_2407_21698.pemfcStackPower`,
  `Papers.arxiv_2407_21698.pemfcDischargeEfficiency`,
  `Papers.arxiv_2407_21698.pemfcDischargeEfficiency_eq_power_div_cons`,
  `Papers.arxiv_2407_21698.pemfcConcentrationLoss_pos`,
  `Papers.arxiv_2407_21698.strictAntiOn_pemfcCellVoltage`.
- **Concrete physical benchmarks**: `Papers.arxiv_2407_21698.alkalineElectrolyzerBenchmark`,
  `Papers.arxiv_2407_21698.pemfcBenchmark`,
  `Papers.arxiv_2407_21698.alkalineElectrolyzerBenchmark_operating`,
  `Papers.arxiv_2407_21698.pemfcBenchmark_operating`.

## Source correspondence

From `LDES.tex` (Section 2, subsections 2.2–2.3):

- Eq. (1): `Papers.arxiv_2407_21698.electrolyzerCellVoltage`
- Eq. (2): `Papers.arxiv_2407_21698.faradayEfficiency`
- Eqs. (3a)–(3b): `Papers.arxiv_2407_21698.hydrogenProductionRate`,
  `Papers.arxiv_2407_21698.electrolyzerChargeEfficiency`,
  `Papers.arxiv_2407_21698.electrolyzerChargeEfficiency_eq_prod_div_power`
- Eq. (4) (Eqs. (4a)–(4e)): `Papers.arxiv_2407_21698.pemfcCellVoltage`,
  `Papers.arxiv_2407_21698.pemfcNernstVoltage`, `Papers.arxiv_2407_21698.pemfcActivationLoss`,
  `Papers.arxiv_2407_21698.pemfcOhmicLoss`, `Papers.arxiv_2407_21698.pemfcConcentrationLoss`
- Eqs. (5a)–(5b): `Papers.arxiv_2407_21698.hydrogenConsumptionRate`,
  `Papers.arxiv_2407_21698.pemfcDischargeEfficiency`,
  `Papers.arxiv_2407_21698.pemfcDischargeEfficiency_eq_power_div_cons`
-/

@[expose] public section

open Real Set

namespace Papers.arxiv_2407_21698

/-! ### Alkaline water electrolyzer model (Section 2.2) -/

/-- Parameter record for the Ulleberg–Sánchez semi-empirical alkaline water electrolyzer model. -/
@[ext]
structure ElectrolyzerParams where
  /-- Reversible cell voltage $U_{\mathrm{rev}}$ (V). -/
  uRev : ℝ
  /-- Ohmic resistance parameter $r_1$. -/
  r₁ : ℝ
  /-- Temperature ohmic coefficient $r_2$. -/
  r₂ : ℝ
  /-- Pressure ohmic parameter $d_1$. -/
  d₁ : ℝ
  /-- Pressure ohmic coefficient $d_2$. -/
  d₂ : ℝ
  /-- Overvoltage Tafel coefficient $s$. -/
  s : ℝ
  /-- Constant overvoltage coefficient $t_1$. -/
  t₁ : ℝ
  /-- Reciprocal-temperature overvoltage coefficient $t_2$. -/
  t₂ : ℝ
  /-- Inverse-quadratic-temperature overvoltage coefficient $t_3$. -/
  t₃ : ℝ
  /-- Effective electrode area $A$. -/
  area : ℝ
  /-- Faraday efficiency parameter $f_1$. -/
  f₁ : ℝ
  /-- Faraday efficiency temperature slope $f_2$. -/
  f₂ : ℝ
  /-- Faraday efficiency ceiling constant $f_3$. -/
  f₃ : ℝ
  /-- Faraday efficiency ceiling temperature slope $f_4$. -/
  f₄ : ℝ
  /-- Molar mass of hydrogen $M$ (kg/mol). -/
  molarMass : ℝ
  /-- Faraday constant $F$ (C/mol). -/
  faradayConst : ℝ
  /-- Number of series cells in the stack $N$. -/
  numCells : ℝ
  /-- Lower heating value $\mathrm{LHV}$ of hydrogen (kWh/kg). -/
  lhv : ℝ

/-- Alkaline electrolyzer polarization curve $U_{\mathrm{cell}}^E(i, \theta, P)$. -/
noncomputable def electrolyzerCellVoltage (p : ElectrolyzerParams) (i θ P : ℝ) : ℝ :=
  p.uRev + ((p.r₁ + p.d₁) + p.r₂ * θ + p.d₂ * P) * (i / p.area) +
    p.s * Real.log ((p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i / p.area) + 1)

theorem electrolyzerCellVoltage_def (p : ElectrolyzerParams) (i θ P : ℝ) :
    electrolyzerCellVoltage p i θ P =
      p.uRev + ((p.r₁ + p.d₁) + p.r₂ * θ + p.d₂ * P) * (i / p.area) +
        p.s * Real.log ((p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i / p.area) + 1) :=
  rfl

/-- Four-parameter Faraday efficiency $\eta_F(i, \theta)$. -/
noncomputable def faradayEfficiency (p : ElectrolyzerParams) (i θ : ℝ) : ℝ :=
  ((i / p.area) ^ 2 / (p.f₁ + p.f₂ * θ + (i / p.area) ^ 2)) * (p.f₃ + p.f₄ * θ)

theorem faradayEfficiency_def (p : ElectrolyzerParams) (i θ : ℝ) :
    faradayEfficiency p i θ =
      ((i / p.area) ^ 2 / (p.f₁ + p.f₂ * θ + (i / p.area) ^ 2)) * (p.f₃ + p.f₄ * θ) :=
  rfl

/-- Hourly hydrogen production rate $h^c$ from Faraday's law. -/
noncomputable def hydrogenProductionRate (p : ElectrolyzerParams) (i θ : ℝ) : ℝ :=
  3600 * (faradayEfficiency p i θ * p.molarMass * i * p.numCells) / (2 * p.faradayConst)

theorem hydrogenProductionRate_def (p : ElectrolyzerParams) (i θ : ℝ) :
    hydrogenProductionRate p i θ =
      3600 * (faradayEfficiency p i θ * p.molarMass * i * p.numCells) / (2 * p.faradayConst) :=
  rfl

/-- Electrical stack power $P_{\mathrm{Stack}} = N U_{\mathrm{cell}}^E i$. -/
noncomputable def electrolyzerStackPower (p : ElectrolyzerParams) (i θ P : ℝ) : ℝ :=
  p.numCells * electrolyzerCellVoltage p i θ P * i

theorem electrolyzerStackPower_def (p : ElectrolyzerParams) (i θ P : ℝ) :
    electrolyzerStackPower p i θ P = p.numCells * electrolyzerCellVoltage p i θ P * i :=
  rfl

/-- Alkaline electrolyzer charging efficiency $\eta^{H,c}$. -/
noncomputable def electrolyzerChargeEfficiency (p : ElectrolyzerParams) (i θ P : ℝ) : ℝ :=
  3600 * (faradayEfficiency p i θ * p.molarMass * p.lhv) /
    (2 * p.faradayConst * electrolyzerCellVoltage p i θ P)

theorem electrolyzerChargeEfficiency_def (p : ElectrolyzerParams) (i θ P : ℝ) :
    electrolyzerChargeEfficiency p i θ P =
      3600 * (faradayEfficiency p i θ * p.molarMass * p.lhv) /
        (2 * p.faradayConst * electrolyzerCellVoltage p i θ P) :=
  rfl

/-- Algebraic equivalence between the power-ratio and voltage-ratio forms of charging efficiency.
-/
theorem electrolyzerChargeEfficiency_eq_prod_div_power (p : ElectrolyzerParams) {i θ P : ℝ}
    (hi : i ≠ 0) (hN : p.numCells ≠ 0) (hF : p.faradayConst ≠ 0)
    (hU : electrolyzerCellVoltage p i θ P ≠ 0) :
    hydrogenProductionRate p i θ * p.lhv / electrolyzerStackPower p i θ P =
      electrolyzerChargeEfficiency p i θ P := by
  rw [hydrogenProductionRate_def, electrolyzerStackPower_def, electrolyzerChargeEfficiency_def]
  field_simp

/-- Physical range bound `0 ≤ faradayEfficiency p i θ ≤ 1`. -/
theorem faradayEfficiency_mem_Icc (p : ElectrolyzerParams) {i θ : ℝ}
    (hden : 0 < p.f₁ + p.f₂ * θ) (hceil0 : 0 ≤ p.f₃ + p.f₄ * θ)
    (hceil1 : p.f₃ + p.f₄ * θ ≤ 1) :
    faradayEfficiency p i θ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [faradayEfficiency_def]
  have hsq : 0 ≤ (i / p.area) ^ 2 := sq_nonneg _
  have hfrac0 : 0 ≤ (i / p.area) ^ 2 / (p.f₁ + p.f₂ * θ + (i / p.area) ^ 2) := by positivity
  have hfrac1 : (i / p.area) ^ 2 / (p.f₁ + p.f₂ * θ + (i / p.area) ^ 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  exact ⟨mul_nonneg hfrac0 hceil0,
    (mul_le_mul hfrac1 hceil1 hceil0 zero_le_one).trans_eq (one_mul _)⟩

/-- Strict positivity of `faradayEfficiency p i θ` when `i ≠ 0`, `area ≠ 0`, `0 < f₁ + f₂ * θ`,
and `0 < f₃ + f₄ * θ`. -/
theorem faradayEfficiency_pos (p : ElectrolyzerParams) {i θ : ℝ} (hi : i ≠ 0)
    (hA : p.area ≠ 0) (hden : 0 < p.f₁ + p.f₂ * θ) (hceil : 0 < p.f₃ + p.f₄ * θ) :
    0 < faradayEfficiency p i θ := by
  rw [faradayEfficiency_def]
  have hsq : 0 < (i / p.area) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hi hA)
  positivity

/-- Strict positivity of `electrolyzerCellVoltage` on the operating domain. -/
theorem electrolyzerCellVoltage_pos (p : ElectrolyzerParams) {i θ P : ℝ}
    (hu : 0 < p.uRev) (hA : 0 < p.area) (hi : 0 ≤ i)
    (hohm : 0 ≤ (p.r₁ + p.d₁) + p.r₂ * θ + p.d₂ * P)
    (hs : 0 ≤ p.s) (ht : 0 ≤ p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) :
    0 < electrolyzerCellVoltage p i θ P := by
  rw [electrolyzerCellVoltage_def]
  have h1 : 0 ≤ ((p.r₁ + p.d₁) + p.r₂ * θ + p.d₂ * P) * (i / p.area) := by positivity
  have harg : 1 ≤ (p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i / p.area) + 1 := by
    have : 0 ≤ (p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i / p.area) := by positivity
    linarith
  have hlog : 0 ≤ Real.log ((p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i / p.area) + 1) :=
    Real.log_nonneg harg
  have h2 : 0 ≤ p.s * Real.log ((p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i / p.area) + 1) :=
    mul_nonneg hs hlog
  linarith

/-- Strict monotonicity of the alkaline polarization curve in nonnegative current `i` (`0 ≤ i`)
when `0 < area`, `0 ≤ r₁ + d₁ + r₂ * θ + d₂ * P`, `0 < s`, and `0 < t₁ + t₂ / θ + t₃ / θ ^ 2`. -/
theorem strictMonoOn_electrolyzerCellVoltage (p : ElectrolyzerParams) (θ P : ℝ)
    (hA : 0 < p.area) (hohm : 0 ≤ (p.r₁ + p.d₁) + p.r₂ * θ + p.d₂ * P)
    (hs : 0 < p.s) (ht : 0 < p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) :
    StrictMonoOn (fun i ↦ electrolyzerCellVoltage p i θ P) (Set.Ici 0) := by
  intro i₁ hi₁ i₂ hi₂ hlt
  simp only [electrolyzerCellVoltage_def]
  have hdiv : i₁ / p.area < i₂ / p.area := div_lt_div_of_pos_right hlt hA
  have hlin : ((p.r₁ + p.d₁) + p.r₂ * θ + p.d₂ * P) * (i₁ / p.area) ≤
      ((p.r₁ + p.d₁) + p.r₂ * θ + p.d₂ * P) * (i₂ / p.area) :=
    mul_le_mul_of_nonneg_left hdiv.le hohm
  have harg1 : 0 < (p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i₁ / p.area) + 1 := by
    have : 0 ≤ i₁ / p.area := div_nonneg hi₁ hA.le
    positivity
  have harg_lt : (p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i₁ / p.area) + 1 <
      (p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i₂ / p.area) + 1 := by
    nlinarith
  have hlog_lt : p.s * Real.log ((p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i₁ / p.area) + 1) <
      p.s * Real.log ((p.t₁ + p.t₂ / θ + p.t₃ / θ ^ 2) * (i₂ / p.area) + 1) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log harg1 harg_lt) hs
  linarith

/-- Strict positivity of hydrogen production rate and charging efficiency on operating domain. -/
theorem hydrogenProductionRate_and_chargeEfficiency_pos (p : ElectrolyzerParams) {i θ P : ℝ}
    (hi : 0 < i) (hA : 0 < p.area) (hM : 0 < p.molarMass) (hN : 0 < p.numCells)
    (hF : 0 < p.faradayConst) (hlhv : 0 < p.lhv)
    (hden : 0 < p.f₁ + p.f₂ * θ) (hceil : 0 < p.f₃ + p.f₄ * θ)
    (hU : 0 < electrolyzerCellVoltage p i θ P) :
    0 < hydrogenProductionRate p i θ ∧ 0 < electrolyzerChargeEfficiency p i θ P := by
  have hfar : 0 < faradayEfficiency p i θ :=
    faradayEfficiency_pos p hi.ne' hA.ne' hden hceil
  rw [hydrogenProductionRate_def, electrolyzerChargeEfficiency_def]
  exact ⟨by positivity, by positivity⟩

/-! ### PEMFC model (Section 2.3) -/

/-- Parameter record for Amphlett's semi-empirical PEMFC polarization and consumption model. -/
@[ext]
structure PemfcParams where
  /-- Standard Gibbs free energy $\Delta G$. -/
  deltaG : ℝ
  /-- Standard entropy change $\Delta S$. -/
  deltaS : ℝ
  /-- Reference temperature $\theta_{\mathrm{ref}}$ (K). -/
  thetaRef : ℝ
  /-- Universal gas constant $R$ (J/(K$\cdot$mol)). -/
  gasConst : ℝ
  /-- Activation coefficient $a_1$. -/
  a₁ : ℝ
  /-- Activation temperature slope $a_2$. -/
  a₂ : ℝ
  /-- Oxygen-concentration activation coefficient $a_3$. -/
  a₃ : ℝ
  /-- Current activation coefficient $a_4$. -/
  a₄ : ℝ
  /-- Membrane resistivity $r_M$. -/
  rM : ℝ
  /-- Membrane thickness $l$. -/
  thickness : ℝ
  /-- Contact resistance $R_c$. -/
  rC : ℝ
  /-- Effective electrode area $A$. -/
  area : ℝ
  /-- Concentration overpotential coefficient $B$. -/
  coeffB : ℝ
  /-- Limiting current density $J_{\max}$. -/
  jMax : ℝ
  /-- Molar mass of hydrogen $M$ (kg/mol). -/
  molarMass : ℝ
  /-- Faraday constant $F$ (C/mol). -/
  faradayConst : ℝ
  /-- Number of cells $N$. -/
  numCells : ℝ
  /-- Higher heating value $\mathrm{HHV}$ of hydrogen (kWh/kg). -/
  hhv : ℝ

/-- PEMFC open-circuit Nernst voltage $E_{\mathrm{Nernst}}$. -/
noncomputable def pemfcNernstVoltage (p : PemfcParams) (θ pH₂ pO₂ : ℝ) : ℝ :=
  (p.deltaG - p.deltaS * (θ - p.thetaRef) +
    p.gasConst * θ * (Real.log pH₂ + Real.log pO₂ / 2)) / (2 * p.faradayConst)

theorem pemfcNernstVoltage_def (p : PemfcParams) (θ pH₂ pO₂ : ℝ) :
    pemfcNernstVoltage p θ pH₂ pO₂ =
      (p.deltaG - p.deltaS * (θ - p.thetaRef) +
        p.gasConst * θ * (Real.log pH₂ + Real.log pO₂ / 2)) / (2 * p.faradayConst) :=
  rfl

/-- PEMFC activation voltage loss $U_{\mathrm{act}}$. -/
noncomputable def pemfcActivationLoss (p : PemfcParams) (i θ cO₂ : ℝ) : ℝ :=
  p.a₁ + p.a₂ * θ + p.a₃ * θ * Real.log cO₂ + p.a₄ * θ * Real.log i

theorem pemfcActivationLoss_def (p : PemfcParams) (i θ cO₂ : ℝ) :
    pemfcActivationLoss p i θ cO₂ =
      p.a₁ + p.a₂ * θ + p.a₃ * θ * Real.log cO₂ + p.a₄ * θ * Real.log i :=
  rfl

/-- PEMFC ohmic voltage loss $U_{\mathrm{ohmic}}$. -/
noncomputable def pemfcOhmicLoss (p : PemfcParams) (i : ℝ) : ℝ :=
  i * (p.rM * p.thickness / p.area + p.rC)

theorem pemfcOhmicLoss_def (p : PemfcParams) (i : ℝ) :
    pemfcOhmicLoss p i = i * (p.rM * p.thickness / p.area + p.rC) :=
  rfl

/-- PEMFC concentration voltage loss $U_{\mathrm{con}}$. -/
noncomputable def pemfcConcentrationLoss (p : PemfcParams) (i : ℝ) : ℝ :=
  p.coeffB * Real.log (1 - (i / p.area) / p.jMax)

theorem pemfcConcentrationLoss_def (p : PemfcParams) (i : ℝ) :
    pemfcConcentrationLoss p i = p.coeffB * Real.log (1 - (i / p.area) / p.jMax) :=
  rfl

/-- PEMFC cell voltage $U_{\mathrm{cell}}^F$. -/
noncomputable def pemfcCellVoltage (p : PemfcParams) (i θ pH₂ pO₂ cO₂ : ℝ) : ℝ :=
  pemfcNernstVoltage p θ pH₂ pO₂ - pemfcActivationLoss p i θ cO₂ -
    pemfcOhmicLoss p i - pemfcConcentrationLoss p i

theorem pemfcCellVoltage_def (p : PemfcParams) (i θ pH₂ pO₂ cO₂ : ℝ) :
    pemfcCellVoltage p i θ pH₂ pO₂ cO₂ =
      pemfcNernstVoltage p θ pH₂ pO₂ - pemfcActivationLoss p i θ cO₂ -
        pemfcOhmicLoss p i - pemfcConcentrationLoss p i :=
  rfl

/-- Hourly hydrogen consumption rate $h^d$ from Faraday's law. -/
noncomputable def hydrogenConsumptionRate (p : PemfcParams) (i : ℝ) : ℝ :=
  3600 * (p.molarMass * i * p.numCells) / (2 * p.faradayConst)

theorem hydrogenConsumptionRate_def (p : PemfcParams) (i : ℝ) :
    hydrogenConsumptionRate p i =
      3600 * (p.molarMass * i * p.numCells) / (2 * p.faradayConst) :=
  rfl

/-- PEMFC electrical stack power $P_{\mathrm{Stack}} = N U_{\mathrm{cell}}^F i$. -/
noncomputable def pemfcStackPower (p : PemfcParams) (i θ pH₂ pO₂ cO₂ : ℝ) : ℝ :=
  p.numCells * pemfcCellVoltage p i θ pH₂ pO₂ cO₂ * i

theorem pemfcStackPower_def (p : PemfcParams) (i θ pH₂ pO₂ cO₂ : ℝ) :
    pemfcStackPower p i θ pH₂ pO₂ cO₂ = p.numCells * pemfcCellVoltage p i θ pH₂ pO₂ cO₂ * i :=
  rfl

/-- PEMFC discharging efficiency $\eta^{H,d}$. -/
noncomputable def pemfcDischargeEfficiency (p : PemfcParams) (i θ pH₂ pO₂ cO₂ : ℝ) : ℝ :=
  2 * p.faradayConst * pemfcCellVoltage p i θ pH₂ pO₂ cO₂ / (3600 * p.molarMass * p.hhv)

theorem pemfcDischargeEfficiency_def (p : PemfcParams) (i θ pH₂ pO₂ cO₂ : ℝ) :
    pemfcDischargeEfficiency p i θ pH₂ pO₂ cO₂ =
      2 * p.faradayConst * pemfcCellVoltage p i θ pH₂ pO₂ cO₂ / (3600 * p.molarMass * p.hhv) :=
  rfl

/-- Algebraic equivalence between the power-ratio and voltage-ratio forms of discharging efficiency.
-/
theorem pemfcDischargeEfficiency_eq_power_div_cons (p : PemfcParams) {i θ pH₂ pO₂ cO₂ : ℝ}
    (hi : i ≠ 0) (hM : p.molarMass ≠ 0) (hN : p.numCells ≠ 0)
    (hF : p.faradayConst ≠ 0) (hhhv : p.hhv ≠ 0) :
    pemfcStackPower p i θ pH₂ pO₂ cO₂ / (hydrogenConsumptionRate p i * p.hhv) =
      pemfcDischargeEfficiency p i θ pH₂ pO₂ cO₂ := by
  rw [pemfcStackPower_def, hydrogenConsumptionRate_def, pemfcDischargeEfficiency_def]
  field_simp

/-- When `B < 0` and `0 < i / A < J_max`, the concentration loss `U_con` is strictly positive. -/
theorem pemfcConcentrationLoss_pos (p : PemfcParams) {i : ℝ}
    (hB : p.coeffB < 0) (hA : 0 < p.area) (hJ : 0 < p.jMax)
    (hi0 : 0 < i) (hiMax : i / p.area < p.jMax) :
    0 < pemfcConcentrationLoss p i := by
  rw [pemfcConcentrationLoss_def]
  have hrat_pos : 0 < (i / p.area) / p.jMax := by positivity
  have hrat_lt : (i / p.area) / p.jMax < 1 := (div_lt_one hJ).mpr hiMax
  have hlog : Real.log (1 - (i / p.area) / p.jMax) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  exact mul_pos_of_neg_of_neg hB hlog

/-- Strict antitone decrease of PEMFC cell voltage on the open operating interval
`(0, A * J_max)` when `0 ≤ θ`, `0 ≤ a₄`, `0 < A`, `0 < J_max`, `0 < r_M * l / A + R_c`, and
`B ≤ 0`. -/
theorem strictAntiOn_pemfcCellVoltage (p : PemfcParams) (θ pH₂ pO₂ cO₂ : ℝ)
    (hθ : 0 ≤ θ) (ha₄ : 0 ≤ p.a₄) (hA : 0 < p.area) (hJ : 0 < p.jMax)
    (hohm : 0 < p.rM * p.thickness / p.area + p.rC) (hB : p.coeffB ≤ 0) :
    StrictAntiOn (fun i ↦ pemfcCellVoltage p i θ pH₂ pO₂ cO₂) (Set.Ioo 0 (p.area * p.jMax)) := by
  intro i₁ hi₁ i₂ hi₂ hlt
  simp only [pemfcCellVoltage_def, pemfcActivationLoss_def, pemfcOhmicLoss_def,
    pemfcConcentrationLoss_def]
  have hact : p.a₁ + p.a₂ * θ + p.a₃ * θ * Real.log cO₂ + p.a₄ * θ * Real.log i₁ ≤
      p.a₁ + p.a₂ * θ + p.a₃ * θ * Real.log cO₂ + p.a₄ * θ * Real.log i₂ := by
    have hlog := (Real.log_lt_log hi₁.1 hlt).le
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg ha₄ hθ)
    linarith
  have hohmic : i₁ * (p.rM * p.thickness / p.area + p.rC) <
      i₂ * (p.rM * p.thickness / p.area + p.rC) :=
    mul_lt_mul_of_pos_right hlt hohm
  have harg₂ : 0 < 1 - (i₂ / p.area) / p.jMax := by
    have : i₂ / p.area < p.jMax := (div_lt_iff₀ hA).mpr (by linarith [hi₂.2])
    have : (i₂ / p.area) / p.jMax < 1 := (div_lt_one hJ).mpr this
    linarith
  have harg_lt : 1 - (i₂ / p.area) / p.jMax < 1 - (i₁ / p.area) / p.jMax := by
    have h1 : i₁ / p.area < i₂ / p.area := div_lt_div_of_pos_right hlt hA
    have h2 : (i₁ / p.area) / p.jMax < (i₂ / p.area) / p.jMax :=
      div_lt_div_of_pos_right h1 hJ
    linarith
  have hcon : p.coeffB * Real.log (1 - (i₁ / p.area) / p.jMax) ≤
      p.coeffB * Real.log (1 - (i₂ / p.area) / p.jMax) := by
    have hlog_lt := Real.log_lt_log harg₂ harg_lt
    exact mul_le_mul_of_nonpos_left hlog_lt.le hB
  linarith

/-! ### Concrete non-degenerate physical parameter witnesses -/

/-- Benchmark alkaline water electrolyzer parameters (`F = 96485` C/mol, `LHV = 33.33` kWh/kg). -/
noncomputable def alkalineElectrolyzerBenchmark : ElectrolyzerParams where
  uRev := 1.23
  r₁ := 8.05e-5
  r₂ := -2.5e-7
  d₁ := 0
  d₂ := 0
  s := 0.185
  t₁ := 0.1
  t₂ := 8.42
  t₃ := 247.3
  area := 0.25
  f₁ := 120
  f₂ := 1
  f₃ := 0.96
  f₄ := 0
  molarMass := 0.002016
  faradayConst := 96485
  numCells := 20
  lhv := 33.33

/-- Verification that `alkalineElectrolyzerBenchmark` at `i = 100` A, `θ = 90` °C, `P = 10` bar
has strictly positive cell voltage, bounded Faraday efficiency in `(0, 1]`, positive hydrogen
production, and matching charging efficiency formula. -/
theorem alkalineElectrolyzerBenchmark_operating :
    let p := alkalineElectrolyzerBenchmark
    0 < electrolyzerCellVoltage p 100 90 10 ∧
      faradayEfficiency p 100 90 ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < hydrogenProductionRate p 100 90 ∧
      0 < electrolyzerChargeEfficiency p 100 90 10 ∧
      hydrogenProductionRate p 100 90 * p.lhv /
          electrolyzerStackPower p 100 90 10 =
        electrolyzerChargeEfficiency p 100 90 10 := by
  let p := alkalineElectrolyzerBenchmark
  have hU : 0 < electrolyzerCellVoltage p 100 90 10 := by
    refine electrolyzerCellVoltage_pos p (by norm_num [p, alkalineElectrolyzerBenchmark])
      (by norm_num [p, alkalineElectrolyzerBenchmark]) (by norm_num) ?_
      (by norm_num [p, alkalineElectrolyzerBenchmark]) ?_
    · norm_num [p, alkalineElectrolyzerBenchmark]
    · norm_num [p, alkalineElectrolyzerBenchmark]
  have hfar : faradayEfficiency p 100 90 ∈ Set.Icc (0 : ℝ) 1 :=
    faradayEfficiency_mem_Icc p (by norm_num [p, alkalineElectrolyzerBenchmark])
      (by norm_num [p, alkalineElectrolyzerBenchmark])
      (by norm_num [p, alkalineElectrolyzerBenchmark])
  obtain ⟨hh, heff⟩ := hydrogenProductionRate_and_chargeEfficiency_pos p
    (by norm_num) (by norm_num [p, alkalineElectrolyzerBenchmark])
    (by norm_num [p, alkalineElectrolyzerBenchmark])
    (by norm_num [p, alkalineElectrolyzerBenchmark])
    (by norm_num [p, alkalineElectrolyzerBenchmark])
    (by norm_num [p, alkalineElectrolyzerBenchmark])
    (by norm_num [p, alkalineElectrolyzerBenchmark])
    (by norm_num [p, alkalineElectrolyzerBenchmark]) hU
  have heq := electrolyzerChargeEfficiency_eq_prod_div_power p (by norm_num)
    (by norm_num [p, alkalineElectrolyzerBenchmark])
    (by norm_num [p, alkalineElectrolyzerBenchmark]) hU.ne'
  exact ⟨hU, hfar, hh, heff, heq⟩

/-- Benchmark PEMFC parameters (`R = 8.314`, `θ_ref = 298.15` K, `HHV = 39.4` kWh/kg). -/
noncomputable def pemfcBenchmark : PemfcParams where
  deltaG := 237130
  deltaS := 163.3
  thetaRef := 298.15
  gasConst := 8.314
  a₁ := 0.25
  a₂ := -0.0005
  a₃ := -0.00007
  a₄ := 0.0002
  rM := 0.02
  thickness := 0.0178
  rC := 0.0003
  area := 0.05
  coeffB := -0.016
  jMax := 15000
  molarMass := 0.002016
  faradayConst := 96485
  numCells := 30
  hhv := 39.4

/-- Verification that `pemfcBenchmark` has strictly positive concentration loss at `i = 100` A,
strictly antitone polarization voltage on `(0, A * J_max)`, and exact efficiency equivalence. -/
theorem pemfcBenchmark_operating :
    let p := pemfcBenchmark
    0 < pemfcConcentrationLoss p 100 ∧
      StrictAntiOn (fun i ↦ pemfcCellVoltage p i 333.15 2 1 0.5)
        (Set.Ioo 0 (p.area * p.jMax)) ∧
      pemfcStackPower p 100 333.15 2 1 0.5 / (hydrogenConsumptionRate p 100 * p.hhv) =
        pemfcDischargeEfficiency p 100 333.15 2 1 0.5 := by
  let p := pemfcBenchmark
  have hcon : 0 < pemfcConcentrationLoss p 100 :=
    pemfcConcentrationLoss_pos p (by norm_num [p, pemfcBenchmark])
      (by norm_num [p, pemfcBenchmark]) (by norm_num [p, pemfcBenchmark])
      (by norm_num) (by norm_num [p, pemfcBenchmark])
  have hanti : StrictAntiOn (fun i ↦ pemfcCellVoltage p i 333.15 2 1 0.5)
      (Set.Ioo 0 (p.area * p.jMax)) :=
    strictAntiOn_pemfcCellVoltage p 333.15 2 1 0.5 (by norm_num)
      (by norm_num [p, pemfcBenchmark]) (by norm_num [p, pemfcBenchmark])
      (by norm_num [p, pemfcBenchmark]) (by norm_num [p, pemfcBenchmark])
      (by norm_num [p, pemfcBenchmark])
  have heq := pemfcDischargeEfficiency_eq_power_div_cons p (i := 100) (θ := 333.15)
    (pH₂ := 2) (pO₂ := 1) (cO₂ := 0.5) (by norm_num)
    (by norm_num [p, pemfcBenchmark]) (by norm_num [p, pemfcBenchmark])
    (by norm_num [p, pemfcBenchmark]) (by norm_num [p, pemfcBenchmark])
  exact ⟨hcon, hanti, heq⟩

end Papers.arxiv_2407_21698
