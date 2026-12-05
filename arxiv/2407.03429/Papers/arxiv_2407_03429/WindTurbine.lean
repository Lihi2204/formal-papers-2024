module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Satish Vedula, Koto
   Omiloli, and Olugbenga Moses Anubi, "Fault-Ride-Through (FRT) Control of a grid-connected
   Fixed-Speed Wind Energy Conversion System using STATCOM", arXiv:2407.03429 (v1),
   https://arxiv.org/abs/2407.03429v1. Original paper copyright (c) 2024 Ayobami Olajube, Satish
   Vedula, Koto Omiloli, and Olugbenga Moses Anubi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Wind Turbine Aerodynamics, FRT Grid-Code Envelope, and Rated Parameters

This module formalizes the aerodynamic mechanical model of a horizontal-axis wind turbine, the
point-of-common-coupling (PCC) fault-ride-through (FRT) grid-code voltage envelope, and the rated
physical and simulation benchmark parameters for the grid-connected fixed-speed wind energy
conversion system studied in `arXiv:2407.03429v1` (all declarations in
`namespace Papers.arxiv_2407_03429`).

## Main declarations

* `tipSpeedRatio`: blade tip-speed ratio $\lambda = \omega_T L / \nu$.
* `windTurbinePower`: aerodynamic power $P_m = \frac{1}{2} \rho A_w \nu^3 C_P$.
* `windTurbineMechanicalPower`: turbine mechanical power with pitch- and
  tip-speed-dependent power coefficient $C_P(\lambda, \beta)$.
* `windTurbineTorque`: mechanical shaft torque $T_m = P_m / \omega_T$ and its tip-speed
  ratio representation `windTurbineTorque_eq_of_tipSpeedRatio`.
* `nominalPuVoltage`, `frtFaultFloorPu`, `frtRecoveryPu`, `MeetsFRTGridCodeOn`: per-unit PCC
  voltage thresholds and three-region FRT grid-code compliance predicate.
* `ratedTurbinePowerW`, `ratedWindSpeed`, `initialSimWindSpeed`, `ratedInertiaConst`,
  `ratedScigVoltage`, `ratedGridFreqHz`, `ratedGridAngularFreq`, `ratedStatorResistance`,
  `ratedRotorResistance`, `ratedStatorInductance`, `ratedRotorInductance`,
  `ratedMutualInductance`, `ratedPowerFactor`, `ratedStatcomMvar`, `ratedLineImpedancePerKm`,
  `ratedConstantLoadMva`, `simFaultStart`, `simFaultEnd`: rated electrical, mechanical, network,
  and fault-timing constants together with positivity, inductance-determinant
  (`ratedInductance_det_eq`, `ratedInductance_det_pos`), cubic wind-power scaling
  (`windTurbinePower_rated_vs_initial`), and reactive-margin
  (`ratedStatcomMvar_gt_loadReactive`) lemmas.

## Source correspondence

* Section I, FRT grid-code regions (`\label{lvrt}`, `main.tex` lines 89–95):
  `nominalPuVoltage`, `frtFaultFloorPu`, `frtRecoveryPu`, `frtFaultFloorPu_lt_frtRecoveryPu`,
  `MeetsFRTGridCodeOn`, `meetsFRTGridCodeOn_const_nominal`, `not_meetsFRTGridCodeOn_of_below_floor`.
* Section III, system description and rated parameters (`\label{sec:system}`,
  `main.tex` lines 152–177): `ratedTurbinePowerW` through `ratedConstantLoadMva`,
  `ratedGridAngularFreq_pos`, `ratedInductance_det_eq`, `ratedInductance_det_pos`, and
  `ratedStatcomMvar_gt_loadReactive`.
* Section IV-A, wind turbine aerodynamic model (`\label{sec:models}`,
  `main.tex` lines 181–197): `tipSpeedRatio`, `windTurbinePower`, `windTurbineMechanicalPower`,
  `windTurbineTorque`, and their scaling, monotonicity, and torque identities.
* Section VI, numerical simulation wind-speed step and fault window
  (`\label{sec:simulation results}`, `main.tex` line 287): `initialSimWindSpeed`, `simFaultStart`,
  `simFaultEnd`, `windTurbinePower_rated_vs_initial`, and `simFaultStart_lt_simFaultEnd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03429

/-! ### Wind turbine aerodynamics -/

/-- Blade tip-speed ratio $\lambda = \omega_T L / \nu$ of a wind turbine with rotor angular speed
`ωT` (in $\mathrm{rad\,s^{-1}}$), blade length `L` (in $\mathrm{m}$), and wind speed `ν`
(in $\mathrm{m\,s^{-1}}$). -/
noncomputable def tipSpeedRatio (ωT L ν : ℝ) : ℝ :=
  ωT * L / ν

lemma tipSpeedRatio_def (ωT L ν : ℝ) : tipSpeedRatio ωT L ν = ωT * L / ν := by
  rfl

@[simp, grind =]
lemma tipSpeedRatio_zero_left (L ν : ℝ) : tipSpeedRatio 0 L ν = 0 := by
  simp [tipSpeedRatio]

@[simp, grind =]
lemma tipSpeedRatio_zero_mid (ωT ν : ℝ) : tipSpeedRatio ωT 0 ν = 0 := by
  simp [tipSpeedRatio]

/-- For positive rotor speed, blade length, and wind speed, the tip-speed ratio is strictly
positive. -/
lemma tipSpeedRatio_pos {ωT L ν : ℝ} (hω : 0 < ωT) (hL : 0 < L) (hν : 0 < ν) :
    0 < tipSpeedRatio ωT L ν := by
  rw [tipSpeedRatio_def]
  positivity

/-- For nonzero rotor speed, blade length, and wind speed, the tip-speed ratio is nonzero. -/
lemma tipSpeedRatio_ne_zero {ωT L ν : ℝ} (hω : ωT ≠ 0) (hL : L ≠ 0) (hν : ν ≠ 0) :
    tipSpeedRatio ωT L ν ≠ 0 := by
  rw [tipSpeedRatio_def]
  exact div_ne_zero (mul_ne_zero hω hL) hν

/-- Multiplying the tip-speed ratio by a nonzero wind speed recovers the blade-tip linear speed
$\omega_T L$. -/
lemma tipSpeedRatio_mul_windSpeed {ωT L ν : ℝ} (hν : ν ≠ 0) :
    tipSpeedRatio ωT L ν * ν = ωT * L := by
  rw [tipSpeedRatio_def]
  exact div_mul_cancel₀ (ωT * L) hν

/-- Scaling both rotor angular speed and wind speed by the same nonzero factor leaves the
tip-speed ratio invariant. -/
lemma tipSpeedRatio_scale {c ωT L ν : ℝ} (hc : c ≠ 0) :
    tipSpeedRatio (c * ωT) L (c * ν) = tipSpeedRatio ωT L ν := by
  rw [tipSpeedRatio_def, tipSpeedRatio_def, mul_assoc]
  exact mul_div_mul_left (ωT * L) ν hc

/-- Aerodynamic mechanical power $P_m = \frac{1}{2} \rho A_w \nu^3 C_P$ extracted from the wind for
air density `ρ`, rotor swept area `Aw`, wind speed `ν`, and power coefficient `Cp`. -/
noncomputable def windTurbinePower (ρ Aw ν Cp : ℝ) : ℝ :=
  (1 / 2) * ρ * Aw * ν ^ 3 * Cp

lemma windTurbinePower_def (ρ Aw ν Cp : ℝ) :
    windTurbinePower ρ Aw ν Cp = (1 / 2) * ρ * Aw * ν ^ 3 * Cp := by
  rfl

@[simp, grind =]
lemma windTurbinePower_zero_density (Aw ν Cp : ℝ) : windTurbinePower 0 Aw ν Cp = 0 := by
  simp [windTurbinePower]

@[simp, grind =]
lemma windTurbinePower_zero_area (ρ ν Cp : ℝ) : windTurbinePower ρ 0 ν Cp = 0 := by
  simp [windTurbinePower]

@[simp, grind =]
lemma windTurbinePower_zero_wind (ρ Aw Cp : ℝ) : windTurbinePower ρ Aw 0 Cp = 0 := by
  simp [windTurbinePower]

@[simp, grind =]
lemma windTurbinePower_zero_cp (ρ Aw ν : ℝ) : windTurbinePower ρ Aw ν 0 = 0 := by
  simp [windTurbinePower]

/-- Aerodynamic wind turbine power is nonnegative when air density, swept area, wind speed, and
power coefficient are nonnegative. -/
lemma windTurbinePower_nonneg {ρ Aw ν Cp : ℝ}
    (hρ : 0 ≤ ρ) (hA : 0 ≤ Aw) (hν : 0 ≤ ν) (hCp : 0 ≤ Cp) :
    0 ≤ windTurbinePower ρ Aw ν Cp := by
  rw [windTurbinePower_def]
  positivity

/-- Aerodynamic wind turbine power is strictly positive when air density, swept area, wind speed,
and power coefficient are strictly positive. -/
lemma windTurbinePower_pos {ρ Aw ν Cp : ℝ}
    (hρ : 0 < ρ) (hA : 0 < Aw) (hν : 0 < ν) (hCp : 0 < Cp) :
    0 < windTurbinePower ρ Aw ν Cp := by
  rw [windTurbinePower_def]
  positivity

/-- Scaling the wind speed by `c` scales the extracted aerodynamic power by $c^3$. -/
lemma windTurbinePower_scale_wind (ρ Aw c ν Cp : ℝ) :
    windTurbinePower ρ Aw (c * ν) Cp = c ^ 3 * windTurbinePower ρ Aw ν Cp := by
  rw [windTurbinePower_def, windTurbinePower_def]
  ring

/-- For positive air density, swept area, and power coefficient, aerodynamic wind power is strictly
increasing with respect to nonnegative wind speed. -/
lemma windTurbinePower_strictMono_wind {ρ Aw Cp ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ) (hA : 0 < Aw) (hCp : 0 < Cp) (hν₁ : 0 ≤ ν₁) (hν : ν₁ < ν₂) :
    windTurbinePower ρ Aw ν₁ Cp < windTurbinePower ρ Aw ν₂ Cp := by
  rw [windTurbinePower_def, windTurbinePower_def]
  have hpow : ν₁ ^ 3 < ν₂ ^ 3 := pow_lt_pow_left₀ hν hν₁ (by decide)
  have hcoef : 0 < (1 / 2) * ρ * Aw := by positivity
  have hmul : (1 / 2) * ρ * Aw * ν₁ ^ 3 < (1 / 2) * ρ * Aw * ν₂ ^ 3 :=
    mul_lt_mul_of_pos_left hpow hcoef
  exact mul_lt_mul_of_pos_right hmul hCp

/-- For nonnegative air density, swept area, and wind speed, bounding the power coefficient `Cp`
above by `CpMax` bounds the extracted turbine power above accordingly. -/
lemma windTurbinePower_le_of_cp_le {ρ Aw ν Cp CpMax : ℝ}
    (hρ : 0 ≤ ρ) (hA : 0 ≤ Aw) (hν : 0 ≤ ν) (hCp : Cp ≤ CpMax) :
    windTurbinePower ρ Aw ν Cp ≤ windTurbinePower ρ Aw ν CpMax := by
  rw [windTurbinePower_def, windTurbinePower_def]
  have hcoef : 0 ≤ (1 / 2) * ρ * Aw * ν ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_left hCp hcoef

/-- Mechanical power $P_m = \frac{1}{2} \rho A_w \nu^3 C_P(\lambda, \beta)$ extracted by a wind
turbine with blade length `L`, power-coefficient surface `Cp`, rotor angular speed `ωT`, wind speed
`ν`, and blade pitch angle `β`. -/
noncomputable def windTurbineMechanicalPower (ρ Aw L : ℝ) (Cp : ℝ → ℝ → ℝ) (ωT ν β : ℝ) : ℝ :=
  windTurbinePower ρ Aw ν (Cp (tipSpeedRatio ωT L ν) β)

lemma windTurbineMechanicalPower_def (ρ Aw L : ℝ) (Cp : ℝ → ℝ → ℝ) (ωT ν β : ℝ) :
    windTurbineMechanicalPower ρ Aw L Cp ωT ν β =
      windTurbinePower ρ Aw ν (Cp (tipSpeedRatio ωT L ν) β) := by
  rfl

@[simp, grind =]
lemma windTurbineMechanicalPower_zero_density (Aw L : ℝ) (Cp : ℝ → ℝ → ℝ) (ωT ν β : ℝ) :
    windTurbineMechanicalPower 0 Aw L Cp ωT ν β = 0 := by
  simp [windTurbineMechanicalPower]

@[simp, grind =]
lemma windTurbineMechanicalPower_zero_area (ρ L : ℝ) (Cp : ℝ → ℝ → ℝ) (ωT ν β : ℝ) :
    windTurbineMechanicalPower ρ 0 L Cp ωT ν β = 0 := by
  simp [windTurbineMechanicalPower]

@[simp, grind =]
lemma windTurbineMechanicalPower_zero_wind (ρ Aw L : ℝ) (Cp : ℝ → ℝ → ℝ) (ωT β : ℝ) :
    windTurbineMechanicalPower ρ Aw L Cp ωT 0 β = 0 := by
  simp [windTurbineMechanicalPower]

/-- Mechanical turbine power is nonnegative when air density, swept area, wind speed, and the
evaluated power coefficient $C_P(\lambda, \beta)$ are nonnegative. -/
lemma windTurbineMechanicalPower_nonneg {ρ Aw L ωT ν β : ℝ} {Cp : ℝ → ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hA : 0 ≤ Aw) (hν : 0 ≤ ν)
    (hCp : 0 ≤ Cp (tipSpeedRatio ωT L ν) β) :
    0 ≤ windTurbineMechanicalPower ρ Aw L Cp ωT ν β := by
  rw [windTurbineMechanicalPower_def]
  exact windTurbinePower_nonneg hρ hA hν hCp

/-- Mechanical turbine power is strictly positive when air density, swept area, wind speed, and the
evaluated power coefficient $C_P(\lambda, \beta)$ are strictly positive. -/
lemma windTurbineMechanicalPower_pos {ρ Aw L ωT ν β : ℝ} {Cp : ℝ → ℝ → ℝ}
    (hρ : 0 < ρ) (hA : 0 < Aw) (hν : 0 < ν)
    (hCp : 0 < Cp (tipSpeedRatio ωT L ν) β) :
    0 < windTurbineMechanicalPower ρ Aw L Cp ωT ν β := by
  rw [windTurbineMechanicalPower_def]
  exact windTurbinePower_pos hρ hA hν hCp

/-- Mechanical shaft torque $T_m = P_m / \omega_T$ delivered by the wind turbine at rotor angular
speed `ωT`. -/
noncomputable def windTurbineTorque (ρ Aw ν Cp ωT : ℝ) : ℝ :=
  windTurbinePower ρ Aw ν Cp / ωT

lemma windTurbineTorque_def (ρ Aw ν Cp ωT : ℝ) :
    windTurbineTorque ρ Aw ν Cp ωT = windTurbinePower ρ Aw ν Cp / ωT := by
  rfl

@[simp, grind =]
lemma windTurbineTorque_zero_wind (ρ Aw Cp ωT : ℝ) : windTurbineTorque ρ Aw 0 Cp ωT = 0 := by
  simp [windTurbineTorque]

@[simp, grind =]
lemma windTurbineTorque_zero_cp (ρ Aw ν ωT : ℝ) : windTurbineTorque ρ Aw ν 0 ωT = 0 := by
  simp [windTurbineTorque]

/-- For nonnegative density, swept area, wind speed, and power coefficient and strictly positive
rotor speed, the mechanical shaft torque is nonnegative. -/
lemma windTurbineTorque_nonneg {ρ Aw ν Cp ωT : ℝ}
    (hρ : 0 ≤ ρ) (hA : 0 ≤ Aw) (hν : 0 ≤ ν) (hCp : 0 ≤ Cp) (hω : 0 < ωT) :
    0 ≤ windTurbineTorque ρ Aw ν Cp ωT := by
  rw [windTurbineTorque_def]
  exact div_nonneg (windTurbinePower_nonneg hρ hA hν hCp) hω.le

/-- For strictly positive density, swept area, wind speed, power coefficient, and rotor speed, the
mechanical shaft torque is strictly positive. -/
lemma windTurbineTorque_pos {ρ Aw ν Cp ωT : ℝ}
    (hρ : 0 < ρ) (hA : 0 < Aw) (hν : 0 < ν) (hCp : 0 < Cp) (hω : 0 < ωT) :
    0 < windTurbineTorque ρ Aw ν Cp ωT := by
  rw [windTurbineTorque_def]
  exact div_pos (windTurbinePower_pos hρ hA hν hCp) hω

/-- Multiplying the mechanical shaft torque by a nonzero rotor angular speed recovers the extracted
wind turbine power. -/
lemma windTurbineTorque_mul_speed {ρ Aw ν Cp ωT : ℝ} (hω : ωT ≠ 0) :
    windTurbineTorque ρ Aw ν Cp ωT * ωT = windTurbinePower ρ Aw ν Cp := by
  rw [windTurbineTorque_def]
  exact div_mul_cancel₀ (windTurbinePower ρ Aw ν Cp) hω

/-- Expresses the wind turbine mechanical torque in terms of the blade tip-speed ratio $\lambda$:
$T_m = \frac{1}{2 \lambda} \rho A_w L \nu^2 C_P$ whenever $\omega_T, L, \nu > 0$. -/
lemma windTurbineTorque_eq_of_tipSpeedRatio {ρ Aw L ν Cp ωT : ℝ}
    (hω : 0 < ωT) (hL : 0 < L) (hν : 0 < ν) :
    windTurbineTorque ρ Aw ν Cp ωT =
      (1 / (2 * tipSpeedRatio ωT L ν)) * ρ * Aw * L * ν ^ 2 * Cp := by
  have hω' : ωT ≠ 0 := hω.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hν' : ν ≠ 0 := hν.ne'
  rw [windTurbineTorque_def, windTurbinePower_def, tipSpeedRatio_def]
  field_simp

/-! ### Fault-ride-through (FRT) grid-code voltage envelope -/

/-- Nominal pre-fault per-unit PCC voltage ($1.0\,\mathrm{pu}$). -/
noncomputable def nominalPuVoltage : ℝ :=
  1

/-- Minimum permissible per-unit PCC voltage during the fault ride-through window
($0.15\,\mathrm{pu}$). -/
noncomputable def frtFaultFloorPu : ℝ :=
  15 / 100

/-- Post-fault recovery per-unit PCC voltage threshold ($0.8\,\mathrm{pu}$). -/
noncomputable def frtRecoveryPu : ℝ :=
  4 / 5

@[simp, grind =]
lemma nominalPuVoltage_eq : nominalPuVoltage = 1 := by
  rfl

@[simp, grind =]
lemma frtFaultFloorPu_eq : frtFaultFloorPu = 15 / 100 := by
  rfl

@[simp, grind =]
lemma frtRecoveryPu_eq : frtRecoveryPu = 4 / 5 := by
  rfl

/-- Strict ordering $0 < 0.15 < 0.8 < 1.0$ across the per-unit FRT voltage thresholds. -/
lemma frtFaultFloorPu_lt_frtRecoveryPu :
    0 < frtFaultFloorPu ∧ frtFaultFloorPu < frtRecoveryPu ∧ frtRecoveryPu < nominalPuVoltage := by
  norm_num [frtFaultFloorPu, frtRecoveryPu, nominalPuVoltage]

/-- Three-region fault-ride-through (FRT) grid-code specification on a per-unit PCC voltage profile
`vpcc` with fault inception `t0`, fault clearance `t1`, and post-fault recovery time `tRec`:
nominal operation ($1.0\,\mathrm{pu}$) prior to `t0`, voltage retention at or above
$0.15\,\mathrm{pu}$ throughout `[t0, t1]`, and restoration to at least $0.8\,\mathrm{pu}$ from
`tRec` onward. -/
def MeetsFRTGridCodeOn (t0 t1 tRec : ℝ) (vpcc : ℝ → ℝ) : Prop :=
  (∀ t < t0, vpcc t = nominalPuVoltage) ∧
    (∀ t, t0 ≤ t → t ≤ t1 → frtFaultFloorPu ≤ vpcc t) ∧
    (∀ t, tRec ≤ t → frtRecoveryPu ≤ vpcc t)

@[simp, grind =]
lemma meetsFRTGridCodeOn_iff {t0 t1 tRec : ℝ} {vpcc : ℝ → ℝ} :
    MeetsFRTGridCodeOn t0 t1 tRec vpcc ↔
      (∀ t < t0, vpcc t = nominalPuVoltage) ∧
        (∀ t, t0 ≤ t → t ≤ t1 → frtFaultFloorPu ≤ vpcc t) ∧
        (∀ t, tRec ≤ t → frtRecoveryPu ≤ vpcc t) := by
  rfl

/-- Ideal nominal voltage regulation (`vpcc t = 1.0` for all `t`) satisfies the FRT grid code for
every choice of fault and recovery timestamps. -/
lemma meetsFRTGridCodeOn_const_nominal (t0 t1 tRec : ℝ) :
    MeetsFRTGridCodeOn t0 t1 tRec (fun _ ↦ nominalPuVoltage) := by
  have hord := frtFaultFloorPu_lt_frtRecoveryPu
  refine ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ ?_, fun _ _ ↦ hord.2.2.le⟩
  exact (hord.2.1.trans hord.2.2).le

/-- Any PCC voltage sag strictly below the $0.15\,\mathrm{pu}$ fault floor during `[t0, t1]`
violates the FRT grid-code requirement (triggering generator disconnection). -/
lemma not_meetsFRTGridCodeOn_of_below_floor {t0 t1 tRec t : ℝ} {vpcc : ℝ → ℝ}
    (ht0 : t0 ≤ t) (ht1 : t ≤ t1) (hv : vpcc t < frtFaultFloorPu) :
    ¬ MeetsFRTGridCodeOn t0 t1 tRec vpcc := by
  intro h
  exact not_le_of_gt hv (h.2.1 t ht0 ht1)

/-- Failure to restore the PCC voltage to at least the $0.8\,\mathrm{pu}$ recovery threshold at any
time `t ≥ tRec` violates the FRT grid-code requirement. -/
lemma not_meetsFRTGridCodeOn_of_below_recovery {t0 t1 tRec t : ℝ} {vpcc : ℝ → ℝ}
    (ht : tRec ≤ t) (hv : vpcc t < frtRecoveryPu) :
    ¬ MeetsFRTGridCodeOn t0 t1 tRec vpcc := by
  intro h
  exact not_le_of_gt hv (h.2.2 t ht)

/-! ### Rated system parameters and simulation schedule -/

/-- Rated mechanical power capacity $P_{m,\mathrm{rated}} = 1.5\,\mathrm{MW} = 1.5 \times 10^6\,
\mathrm{W}$ of the wind turbine. -/
noncomputable def ratedTurbinePowerW : ℝ :=
  1500000

/-- Rated wind speed $\nu_{\mathrm{rated}} = 12\,\mathrm{m\,s^{-1}}$ at which the turbine attains
its rated power coefficient. -/
noncomputable def ratedWindSpeed : ℝ :=
  12

/-- Initial pre-step simulation wind speed $\nu_0 = 3\,\mathrm{m\,s^{-1}}$. -/
noncomputable def initialSimWindSpeed : ℝ :=
  3

/-- Generator inertia constant $H = 64\,\mathrm{s\,W/VA}$. -/
noncomputable def ratedInertiaConst : ℝ :=
  64

/-- Rated line voltage $v = 500\,\mathrm{V}$ of the squirrel-cage induction generator (SCIG). -/
noncomputable def ratedScigVoltage : ℝ :=
  500

/-- Nominal electrical grid frequency $f = 50\,\mathrm{Hz}$. -/
noncomputable def ratedGridFreqHz : ℝ :=
  50

/-- Nominal electrical angular frequency $\omega = 2 \pi f$ (in $\mathrm{rad\,s^{-1}}$) for a
$50\,\mathrm{Hz}$ grid. -/
noncomputable def ratedGridAngularFreq : ℝ :=
  2 * Real.pi * ratedGridFreqHz

/-- Rated SCIG stator winding resistance $r_s = 0.01\,\Omega$. -/
noncomputable def ratedStatorResistance : ℝ :=
  1 / 100

/-- Rated SCIG rotor winding resistance $r_r = 0.01\,\Omega$. -/
noncomputable def ratedRotorResistance : ℝ :=
  1 / 100

/-- Rated SCIG stator self-inductance $l_s = 0.041\,\mathrm{H}$. -/
noncomputable def ratedStatorInductance : ℝ :=
  41 / 1000

/-- Rated SCIG rotor self-inductance $l_r = 0.041\,\mathrm{H}$. -/
noncomputable def ratedRotorInductance : ℝ :=
  41 / 1000

/-- Rated SCIG magnetizing mutual inductance $l_m = 0.035\,\mathrm{H}$. -/
noncomputable def ratedMutualInductance : ℝ :=
  35 / 1000

/-- Rated SCIG power factor $\mathrm{pf} = 0.85$. -/
noncomputable def ratedPowerFactor : ℝ :=
  85 / 100

/-- Rated reactive power capacity $Q_{\mathrm{STATCOM}} = 25\,\mathrm{MVAr}$ of the shunt
48-pulse STATCOM. -/
noncomputable def ratedStatcomMvar : ℝ :=
  25

/-- Per-kilometer complex transmission line impedance $Z_t = (0.12 - j\,2.78)\,\Omega/\mathrm{km}$.
-/
noncomputable def ratedLineImpedancePerKm : ℂ :=
  ⟨12 / 100, -(278 / 100)⟩

/-- Complex apparent power $S_L = (80 + j\,10)\,\mathrm{MVA}$ of the three-phase constant-power
load at the PCC. -/
noncomputable def ratedConstantLoadMva : ℂ :=
  ⟨80, 10⟩

/-- Three-phase PCC fault inception time $t_0 = 0.8\,\mathrm{s}$ in the numerical simulation. -/
noncomputable def simFaultStart : ℝ :=
  4 / 5

/-- Three-phase PCC fault clearance time $t_1 = 0.82\,\mathrm{s}$ in the numerical simulation. -/
noncomputable def simFaultEnd : ℝ :=
  41 / 50

lemma ratedTurbinePowerW_def : ratedTurbinePowerW = 1500000 := by rfl

lemma ratedWindSpeed_def : ratedWindSpeed = 12 := by rfl

lemma initialSimWindSpeed_def : initialSimWindSpeed = 3 := by rfl

lemma ratedInertiaConst_def : ratedInertiaConst = 64 := by rfl

lemma ratedScigVoltage_def : ratedScigVoltage = 500 := by rfl

lemma ratedGridFreqHz_def : ratedGridFreqHz = 50 := by rfl

lemma ratedGridAngularFreq_def : ratedGridAngularFreq = 2 * Real.pi * ratedGridFreqHz := by rfl

lemma ratedStatorResistance_def : ratedStatorResistance = 1 / 100 := by rfl

lemma ratedRotorResistance_def : ratedRotorResistance = 1 / 100 := by rfl

lemma ratedStatorInductance_def : ratedStatorInductance = 41 / 1000 := by rfl

lemma ratedRotorInductance_def : ratedRotorInductance = 41 / 1000 := by rfl

lemma ratedMutualInductance_def : ratedMutualInductance = 35 / 1000 := by rfl

lemma ratedPowerFactor_def : ratedPowerFactor = 85 / 100 := by rfl

lemma ratedStatcomMvar_def : ratedStatcomMvar = 25 := by rfl

lemma ratedLineImpedancePerKm_def : ratedLineImpedancePerKm = ⟨12 / 100, -(278 / 100)⟩ := by rfl

@[simp, grind =]
lemma ratedLineImpedancePerKm_re : ratedLineImpedancePerKm.re = 12 / 100 := by rfl

@[simp, grind =]
lemma ratedLineImpedancePerKm_im : ratedLineImpedancePerKm.im = -(278 / 100) := by rfl

lemma ratedConstantLoadMva_def : ratedConstantLoadMva = ⟨80, 10⟩ := by rfl

@[simp, grind =]
lemma ratedConstantLoadMva_re : ratedConstantLoadMva.re = 80 := by rfl

@[simp, grind =]
lemma ratedConstantLoadMva_im : ratedConstantLoadMva.im = 10 := by rfl

lemma simFaultStart_def : simFaultStart = 4 / 5 := by rfl

lemma simFaultEnd_def : simFaultEnd = 41 / 50 := by rfl

/-- The rated turbine capacity ($1.5\,\mathrm{MW}$) is strictly positive. -/
lemma ratedTurbinePowerW_pos : 0 < ratedTurbinePowerW := by
  norm_num [ratedTurbinePowerW]

/-- The rated wind speed ($12\,\mathrm{m\,s^{-1}}$) is strictly positive. -/
lemma ratedWindSpeed_pos : 0 < ratedWindSpeed := by
  norm_num [ratedWindSpeed]

/-- The initial simulation wind speed ($3\,\mathrm{m\,s^{-1}}$) is strictly positive. -/
lemma initialSimWindSpeed_pos : 0 < initialSimWindSpeed := by
  norm_num [initialSimWindSpeed]

/-- The generator inertia constant ($64\,\mathrm{s\,W/VA}$) is strictly positive. -/
lemma ratedInertiaConst_pos : 0 < ratedInertiaConst := by
  norm_num [ratedInertiaConst]

/-- The rated SCIG voltage ($500\,\mathrm{V}$) is strictly positive. -/
lemma ratedScigVoltage_pos : 0 < ratedScigVoltage := by
  norm_num [ratedScigVoltage]

/-- The nominal grid frequency ($50\,\mathrm{Hz}$) is strictly positive. -/
lemma ratedGridFreqHz_pos : 0 < ratedGridFreqHz := by
  norm_num [ratedGridFreqHz]

/-- The nominal grid angular frequency $\omega = 2\pi \cdot 50\,\mathrm{rad\,s^{-1}}$ is strictly
positive. -/
lemma ratedGridAngularFreq_pos : 0 < ratedGridAngularFreq := by
  rw [ratedGridAngularFreq_def, ratedGridFreqHz_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- The rated SCIG stator resistance ($0.01\,\Omega$) is strictly positive. -/
lemma ratedStatorResistance_pos : 0 < ratedStatorResistance := by
  norm_num [ratedStatorResistance]

/-- The rated SCIG rotor resistance ($0.01\,\Omega$) is strictly positive. -/
lemma ratedRotorResistance_pos : 0 < ratedRotorResistance := by
  norm_num [ratedRotorResistance]

/-- The rated SCIG stator self-inductance ($0.041\,\mathrm{H}$) is strictly positive. -/
lemma ratedStatorInductance_pos : 0 < ratedStatorInductance := by
  norm_num [ratedStatorInductance]

/-- The rated SCIG rotor self-inductance ($0.041\,\mathrm{H}$) is strictly positive. -/
lemma ratedRotorInductance_pos : 0 < ratedRotorInductance := by
  norm_num [ratedRotorInductance]

/-- The rated SCIG mutual inductance ($0.035\,\mathrm{H}$) is strictly positive. -/
lemma ratedMutualInductance_pos : 0 < ratedMutualInductance := by
  norm_num [ratedMutualInductance]

/-- The rated SCIG power factor ($0.85$) lies strictly between $0$ and $1$. -/
lemma ratedPowerFactor_bounds : 0 < ratedPowerFactor ∧ ratedPowerFactor < 1 := by
  norm_num [ratedPowerFactor]

/-- The rated STATCOM reactive capacity ($25\,\mathrm{MVAr}$) is strictly positive. -/
lemma ratedStatcomMvar_pos : 0 < ratedStatcomMvar := by
  norm_num [ratedStatcomMvar]

/-- Exact value $l_s l_r - l_m^2 = 57 / 125000$ ($4.56 \times 10^{-4}\,\mathrm{H}^2$) of the single-
axis SCIG inductance determinant at the rated machine parameters. -/
lemma ratedInductance_det_eq :
    ratedStatorInductance * ratedRotorInductance - ratedMutualInductance ^ 2 = 57 / 125000 := by
  norm_num [ratedStatorInductance, ratedRotorInductance, ratedMutualInductance]

/-- Strict positivity $l_s l_r - l_m^2 > 0$ of the single-axis SCIG inductance determinant,
ensuring invertibility of the $4 \times 4$ stator-rotor flux-linkage matrix. -/
lemma ratedInductance_det_pos :
    0 < ratedStatorInductance * ratedRotorInductance - ratedMutualInductance ^ 2 := by
  rw [ratedInductance_det_eq]
  norm_num

/-- Stepping the wind speed from $3\,\mathrm{m\,s^{-1}}$ to the rated $12\,\mathrm{m\,s^{-1}}$ at
fixed air density, swept area, and power coefficient multiplies aerodynamic power by $4^3 = 64$. -/
lemma windTurbinePower_rated_vs_initial (ρ Aw Cp : ℝ) :
    windTurbinePower ρ Aw ratedWindSpeed Cp =
      64 * windTurbinePower ρ Aw initialSimWindSpeed Cp := by
  have hstep : ratedWindSpeed = 4 * initialSimWindSpeed := by
    norm_num [ratedWindSpeed, initialSimWindSpeed]
  rw [hstep, windTurbinePower_scale_wind]
  norm_num

/-- The simulated three-phase fault window $[0.8\,\mathrm{s}, 0.82\,\mathrm{s}]$ occurs at strictly
positive time and has positive duration. -/
lemma simFaultStart_lt_simFaultEnd : 0 < simFaultStart ∧ simFaultStart < simFaultEnd := by
  norm_num [simFaultStart, simFaultEnd]

/-- The $25\,\mathrm{MVAr}$ shunt STATCOM rating strictly exceeds the $10\,\mathrm{MVAr}$ reactive
power demand of the three-phase constant load at the PCC. -/
lemma ratedStatcomMvar_gt_loadReactive : ratedConstantLoadMva.im < ratedStatcomMvar := by
  norm_num [ratedConstantLoadMva, ratedStatcomMvar]

end Papers.arxiv_2407_03429

end
