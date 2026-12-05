module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Egger, Idoia Cortes Garcia,
   Vsevolod Shashkov, and Michael Wiesheu, "A magnetic oriented approach to the systematic
   coupling of field and circuit equations", arXiv:2404.15438 (2024-04-23),
   https://arxiv.org/abs/2404.15438. Original paper copyright (c) 2024 Herbert Egger,
   Idoia Cortes Garcia, Vsevolod Shashkov, and Michael Wiesheu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2404_15438.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Full-Wave Rectifier Benchmark and Implicit Midpoint Power Balance

This module formalizes the nonlinear-resistor field-circuit coupling extension, the implicit
midpoint time discretization and its exact discrete single-step and multi-step power balances, and
the concrete full-wave Graetz bridge rectifier benchmark with a two-winding magneto-quasistatic
transformer from Herbert Egger, Idoia Cortes Garcia, Vsevolod Shashkov, and Michael Wiesheu,
"A magnetic oriented approach to the systematic coupling of field and circuit equations"
(`arXiv:2404.15438v1`).

## Main declarations

* `Papers.arxiv_2404_15438.diodeCurrent`, `Papers.arxiv_2404_15438.rectifierDiodeCurrent`, and
  `Papers.arxiv_2404_15438.rectifierVoltageSrc`: the Shockley diode law with parallel shunt
  resistance $i_D(v_D) = I_s (\exp(v_D / V_{\mathrm{th}}) - 1) + v_D / R_{\mathrm{par}}$, its
  strict monotonicity (`Papers.arxiv_2404_15438.diodeCurrent_strictMono`), passivity
  (`Papers.arxiv_2404_15438.mul_diodeCurrent_nonneg`,
  `Papers.arxiv_2404_15438.mul_diodeCurrent_pos_of_ne_zero`), rectification asymmetry
  (`Papers.arxiv_2404_15438.diodeCurrent_add_neg_pos`), differentiability
  (`Papers.arxiv_2404_15438.hasDerivAt_diodeCurrent`,
  `Papers.arxiv_2404_15438.diodeDifferentialConductance_pos`), and benchmark parameters
  (`Papers.arxiv_2404_15438.rectifierIs`, `Papers.arxiv_2404_15438.rectifierVth`,
  `Papers.arxiv_2404_15438.rectifierRpar`, `Papers.arxiv_2404_15438.rectifierLoadR`).
* `Papers.arxiv_2404_15438.NonlinearCoupling`: coupled magneto-quasistatic field and MONA
  electric circuit with general voltage-controlled resistive constitutive map $g_R$, canonical
  embedding of linear systems
  (`Papers.arxiv_2404_15438.FieldCircuitCoupling.toNonlinearCoupling`), and continuous power
  balance (`Papers.arxiv_2404_15438.nonlinearCoupled_hasDerivAt_energy`).
* `Papers.arxiv_2404_15438.diffQuot`, `Papers.arxiv_2404_15438.midpointAvg`, and
  `Papers.arxiv_2404_15438.midpointTime`: implicit midpoint difference quotient
  $d_\tau y^{n-1/2} = \tau^{-1}(y^n - y^{n-1})$, state average
  $y^{n-1/2} = \frac{1}{2}(y^n + y^{n-1})$, and midpoint time
  $t^{n-1/2} = \frac{1}{2}(t^n + t^{n-1})$, together with single-step discrete power balances
  (`Papers.arxiv_2404_15438.nonlinearCoupled_midpoint_energy_balance`,
  `Papers.arxiv_2404_15438.coupled_midpoint_energy_balance`,
  `Papers.arxiv_2404_15438.rectifier_midpoint_power_balance`) and multi-step telescoping energy
  balances (`Papers.arxiv_2404_15438.nonlinearCoupled_midpoint_energy_telescoping`,
  `Papers.arxiv_2404_15438.coupled_midpoint_energy_telescoping`).
* `Papers.arxiv_2404_15438.bridgeRectifier` and `Papers.arxiv_2404_15438.sampleTransformer`:
  concrete five-vertex Graetz full-wave bridge rectifier graph built from
  `Papers.arxiv_2404_15438.reducedIncidenceMatrix` with four Shockley diodes, a $10\,\Omega$ load
  resistor, a $160 \sin(120\pi t)\,\mathrm{V}$ source, and a symmetric positive-definite
  two-winding transformer, with passive resistive dissipation
  (`Papers.arxiv_2404_15438.bridgeRectifier_dissipation_nonneg`), zero initial state consistency
  (`Papers.arxiv_2404_15438.bridgeRectifier_zero_consistent`), exact rectifier midpoint power
  balance (`Papers.arxiv_2404_15438.bridgeRectifier_midpoint_power_balance`), and existence of a
  nontrivial rectifying first midpoint step
  (`Papers.arxiv_2404_15438.exists_nontrivial_bridgeRectifier_midpoint_step`).

## Source correspondence

* Section 4, Figure `\label{shashkov:fig:rectifier}`, and Figure
  `\label{shashkov:fig:results}`:
  * Shockley diode law, load resistance, sinusoidal source, and nonlinear-resistor extension of the
    continuous power balance: `Papers.arxiv_2404_15438.diodeCurrent`,
    `Papers.arxiv_2404_15438.diodeCurrent_strictMono`,
    `Papers.arxiv_2404_15438.mul_diodeCurrent_nonneg`,
    `Papers.arxiv_2404_15438.rectifierDiodeCurrent`,
    `Papers.arxiv_2404_15438.rectifierVoltageSrc`, `Papers.arxiv_2404_15438.NonlinearCoupling`,
    and `Papers.arxiv_2404_15438.nonlinearCoupled_hasDerivAt_energy`.
  * Implicit midpoint scheme, zero initial state consistency, and discrete power balance:
    `Papers.arxiv_2404_15438.diffQuot`, `Papers.arxiv_2404_15438.midpointAvg`,
    `Papers.arxiv_2404_15438.midpointTime`,
    `Papers.arxiv_2404_15438.NonlinearCoupling.IsMidpointStepAt`,
    `Papers.arxiv_2404_15438.FieldCircuitCoupling.IsMidpointStepAt`,
    `Papers.arxiv_2404_15438.nonlinearCoupled_midpoint_energy_balance`,
    `Papers.arxiv_2404_15438.coupled_midpoint_energy_balance`,
    `Papers.arxiv_2404_15438.rectifier_midpoint_power_balance`,
    `Papers.arxiv_2404_15438.nonlinearCoupled_midpoint_energy_telescoping`,
    `Papers.arxiv_2404_15438.bridgeRectifier`,
    `Papers.arxiv_2404_15438.bridgeRectifier_zero_consistent`,
    `Papers.arxiv_2404_15438.bridgeRectifier_midpoint_power_balance`, and
    `Papers.arxiv_2404_15438.exists_nontrivial_bridgeRectifier_midpoint_step`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15438

open Matrix

/-! ### Shockley diode constitutive model and benchmark source parameters -/

section DiodeModel

/-- Current-voltage constitutive relation
$i_D(v) = I_s (\exp(v / V_{\mathrm{th}}) - 1) + v / R_{\mathrm{par}}$ of a Shockley diode with
saturation current $I_s$, thermal voltage $V_{\mathrm{th}}$, and parallel shunt resistance
$R_{\mathrm{par}}$. -/
noncomputable def diodeCurrent (Is Vth Rpar v : ℝ) : ℝ :=
  Is * (Real.exp (v / Vth) - 1) + v / Rpar

/-- Unfolding identity for `diodeCurrent`. -/
theorem diodeCurrent_def (Is Vth Rpar v : ℝ) :
    diodeCurrent Is Vth Rpar v = Is * (Real.exp (v / Vth) - 1) + v / Rpar := rfl

@[simp, grind =]
theorem diodeCurrent_zero (Is Vth Rpar : ℝ) : diodeCurrent Is Vth Rpar 0 = 0 := by
  simp [diodeCurrent_def]

/-- Strict monotonicity of the Shockley diode current with nonnegative saturation current, positive
thermal voltage, and positive parallel resistance. -/
theorem diodeCurrent_strictMono {Is Vth Rpar : ℝ} (hIs : 0 ≤ Is) (hVth : 0 < Vth)
    (hR : 0 < Rpar) : StrictMono (diodeCurrent Is Vth Rpar) := by
  intro u v huv
  rw [diodeCurrent_def, diodeCurrent_def]
  have hexp : Real.exp (u / Vth) < Real.exp (v / Vth) :=
    Real.exp_strictMono (div_lt_div_of_pos_right huv hVth)
  have hterm1 : Is * (Real.exp (u / Vth) - 1) ≤ Is * (Real.exp (v / Vth) - 1) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hexp.le 1) hIs
  have hterm2 : u / Rpar < v / Rpar := div_lt_div_of_pos_right huv hR
  linarith

/-- Monotonicity of the Shockley diode law in incremental product form. -/
theorem sub_mul_diodeCurrent_sub_nonneg {Is Vth Rpar : ℝ} (hIs : 0 ≤ Is) (hVth : 0 < Vth)
    (hR : 0 < Rpar) (u v : ℝ) :
    0 ≤ (u - v) * (diodeCurrent Is Vth Rpar u - diodeCurrent Is Vth Rpar v) := by
  have hmono := (diodeCurrent_strictMono hIs hVth hR).monotone
  rcases le_total v u with hvu | huv
  · exact mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr (hmono hvu))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv) (sub_nonpos.mpr (hmono huv))

/-- Instantaneous passivity of the Shockley diode with parallel conductance: dissipated power
$v \cdot i_D(v)$ is nonnegative for every branch voltage $v \in \mathbb{R}$. -/
theorem mul_diodeCurrent_nonneg {Is Vth Rpar : ℝ} (hIs : 0 ≤ Is) (hVth : 0 < Vth)
    (hR : 0 < Rpar) (v : ℝ) : 0 ≤ v * diodeCurrent Is Vth Rpar v := by
  simpa using sub_mul_diodeCurrent_sub_nonneg hIs hVth hR v 0

/-- Strict instantaneous power dissipation of the Shockley diode at every nonzero voltage. -/
theorem mul_diodeCurrent_pos_of_ne_zero {Is Vth Rpar : ℝ} (hIs : 0 ≤ Is) (hVth : 0 < Vth)
    (hR : 0 < Rpar) {v : ℝ} (hv : v ≠ 0) : 0 < v * diodeCurrent Is Vth Rpar v := by
  have hstrict := diodeCurrent_strictMono hIs hVth hR
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · exact mul_pos_of_neg_of_neg hneg (by simpa only [diodeCurrent_zero] using hstrict hneg)
  · exact mul_pos hpos (by simpa only [diodeCurrent_zero] using hstrict hpos)

private lemma diodeCurrent_add_neg_eq (Is Vth Rpar v : ℝ) :
    diodeCurrent Is Vth Rpar v + diodeCurrent Is Vth Rpar (-v) =
      Is * (Real.exp (-(v / Vth)) * (Real.exp (v / Vth) - 1) ^ 2) := by
  have hprod : Real.exp (-(v / Vth)) * Real.exp (v / Vth) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [diodeCurrent_def, neg_div]
  calc
    Is * (Real.exp (v / Vth) - 1) + v / Rpar +
        (Is * (Real.exp (-(v / Vth)) - 1) + -(v / Rpar))
        = Is * ((Real.exp (-(v / Vth)) * Real.exp (v / Vth)) * Real.exp (v / Vth) -
            2 * (Real.exp (-(v / Vth)) * Real.exp (v / Vth)) + Real.exp (-(v / Vth))) := by
          rw [hprod]; ring
    _ = Is * (Real.exp (-(v / Vth)) * (Real.exp (v / Vth) - 1) ^ 2) := by ring

/-- Nonnegative rectification bias $i_D(v) + i_D(-v) \ge 0$ of the Shockley diode law for
$I_s \ge 0$. -/
theorem diodeCurrent_add_neg_nonneg {Is Vth Rpar : ℝ} (hIs : 0 ≤ Is) (v : ℝ) :
    0 ≤ diodeCurrent Is Vth Rpar v + diodeCurrent Is Vth Rpar (-v) := by
  rw [diodeCurrent_add_neg_eq]
  exact mul_nonneg hIs (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-- Strict forward-over-reverse rectification asymmetry $i_D(v) + i_D(-v) > 0$ at every nonzero
voltage when $I_s > 0$ and $V_{\mathrm{th}} \ne 0$. -/
theorem diodeCurrent_add_neg_pos {Is Vth Rpar : ℝ} (hIs : 0 < Is) (hVth : Vth ≠ 0)
    {v : ℝ} (hv : v ≠ 0) :
    0 < diodeCurrent Is Vth Rpar v + diodeCurrent Is Vth Rpar (-v) := by
  rw [diodeCurrent_add_neg_eq]
  have hexp_ne : Real.exp (v / Vth) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h1 ↦ div_ne_zero hv hVth (Real.exp_injective (by rwa [Real.exp_zero]))
  exact mul_pos hIs (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hexp_ne))

/-- Exact differential conductance of `diodeCurrent` at voltage $v$. -/
theorem hasDerivAt_diodeCurrent (Is Vth Rpar v : ℝ) :
    HasDerivAt (diodeCurrent Is Vth Rpar)
      (Is * (Real.exp (v / Vth) / Vth) + 1 / Rpar) v := by
  have hlin1 : HasDerivAt (fun x : ℝ ↦ x / Vth) (1 / Vth) v := by
    simpa only [one_div] using (hasDerivAt_id' v).div_const Vth
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / Vth)) (Real.exp (v / Vth) / Vth) v := by
    convert hlin1.exp using 1
    ring
  have hsub : HasDerivAt (fun x : ℝ ↦ Real.exp (x / Vth) - 1) (Real.exp (v / Vth) / Vth) v := by
    simpa using hexp.sub_const 1
  have hlin2 : HasDerivAt (fun x : ℝ ↦ x / Rpar) (1 / Rpar) v := by
    simpa only [one_div] using (hasDerivAt_id' v).div_const Rpar
  exact (hsub.const_mul Is).add hlin2

/-- Strict positivity of the differential conductance of `diodeCurrent` across all voltages when
$I_s \ge 0$, $V_{\mathrm{th}} > 0$, and $R_{\mathrm{par}} > 0$. -/
theorem diodeDifferentialConductance_pos {Is Vth Rpar : ℝ} (hIs : 0 ≤ Is) (hVth : 0 < Vth)
    (hR : 0 < Rpar) (v : ℝ) :
    0 < Is * (Real.exp (v / Vth) / Vth) + 1 / Rpar := by
  have h1 : 0 ≤ Is * (Real.exp (v / Vth) / Vth) :=
    mul_nonneg hIs (div_nonneg (Real.exp_pos _).le hVth.le)
  have h2 : 0 < 1 / Rpar := one_div_pos.mpr hR
  linarith

/-- Continuity of `diodeCurrent` as a function of the branch voltage. -/
theorem continuous_diodeCurrent (Is Vth Rpar : ℝ) :
    Continuous (diodeCurrent Is Vth Rpar) :=
  (continuous_const.mul ((Real.continuous_exp.comp (continuous_id.div_const Vth)).sub
    continuous_const)).add (continuous_id.div_const Rpar)

/-- Benchmark diode saturation current $I_s = 10^{-14}\,\mathrm{A}$. -/
noncomputable def rectifierIs : ℝ := 1e-14

/-- Unfolding identity for `rectifierIs`. -/
theorem rectifierIs_def : rectifierIs = 1e-14 := rfl

/-- Strict positivity of `rectifierIs`. -/
theorem rectifierIs_pos : 0 < rectifierIs := by rw [rectifierIs_def]; norm_num

/-- Benchmark diode thermal voltage $V_{\mathrm{th}} = 2.5 \times 10^{-2}\,\mathrm{V}$. -/
noncomputable def rectifierVth : ℝ := 2.5e-2

/-- Unfolding identity for `rectifierVth`. -/
theorem rectifierVth_def : rectifierVth = 2.5e-2 := rfl

/-- Strict positivity of `rectifierVth`. -/
theorem rectifierVth_pos : 0 < rectifierVth := by rw [rectifierVth_def]; norm_num

/-- Benchmark diode parallel shunt resistance $R_{\mathrm{par}} = 10^{12}\,\Omega$. -/
noncomputable def rectifierRpar : ℝ := 1e12

/-- Unfolding identity for `rectifierRpar`. -/
theorem rectifierRpar_def : rectifierRpar = 1e12 := rfl

/-- Strict positivity of `rectifierRpar`. -/
theorem rectifierRpar_pos : 0 < rectifierRpar := by rw [rectifierRpar_def]; norm_num

/-- Benchmark DC load resistance $R = 10\,\Omega$. -/
noncomputable def rectifierLoadR : ℝ := 10

/-- Unfolding identity for `rectifierLoadR`. -/
theorem rectifierLoadR_def : rectifierLoadR = 10 := rfl

/-- Strict positivity of `rectifierLoadR`. -/
theorem rectifierLoadR_pos : 0 < rectifierLoadR := by rw [rectifierLoadR_def]; norm_num

/-- Voltage-current characteristic of each diode in the full-wave rectifier benchmark. -/
noncomputable def rectifierDiodeCurrent (v : ℝ) : ℝ :=
  diodeCurrent rectifierIs rectifierVth rectifierRpar v

/-- Unfolding identity for `rectifierDiodeCurrent`. -/
theorem rectifierDiodeCurrent_def (v : ℝ) :
    rectifierDiodeCurrent v = diodeCurrent rectifierIs rectifierVth rectifierRpar v := rfl

@[simp, grind =]
theorem rectifierDiodeCurrent_zero : rectifierDiodeCurrent 0 = 0 := by
  simp [rectifierDiodeCurrent_def]

/-- Strict monotonicity of `rectifierDiodeCurrent`. -/
theorem rectifierDiodeCurrent_strictMono : StrictMono rectifierDiodeCurrent :=
  diodeCurrent_strictMono rectifierIs_pos.le rectifierVth_pos rectifierRpar_pos

/-- Instantaneous passivity $v \cdot i_D(v) \ge 0$ of `rectifierDiodeCurrent`. -/
theorem mul_rectifierDiodeCurrent_nonneg (v : ℝ) : 0 ≤ v * rectifierDiodeCurrent v :=
  mul_diodeCurrent_nonneg rectifierIs_pos.le rectifierVth_pos rectifierRpar_pos v

/-- Strict forward-over-reverse rectification asymmetry of `rectifierDiodeCurrent` at nonzero
voltage. -/
theorem rectifierDiodeCurrent_add_neg_pos {v : ℝ} (hv : v ≠ 0) :
    0 < rectifierDiodeCurrent v + rectifierDiodeCurrent (-v) :=
  diodeCurrent_add_neg_pos rectifierIs_pos rectifierVth_pos.ne' hv

/-- Sinusoidal benchmark supply voltage $v_{\mathrm{src}}(t) = 160 \sin(120\pi t)$. -/
noncomputable def rectifierVoltageSrc (t : ℝ) : ℝ :=
  160 * Real.sin (120 * Real.pi * t)

/-- Unfolding identity for `rectifierVoltageSrc`. -/
theorem rectifierVoltageSrc_def (t : ℝ) :
    rectifierVoltageSrc t = 160 * Real.sin (120 * Real.pi * t) := rfl

@[simp, grind =]
theorem rectifierVoltageSrc_zero : rectifierVoltageSrc 0 = 0 := by
  simp [rectifierVoltageSrc_def]

/-- Exact $60\,\mathrm{Hz}$ periodicity $v_{\mathrm{src}}(t + 1/60) = v_{\mathrm{src}}(t)$ of the
benchmark AC supply voltage. -/
theorem rectifierVoltageSrc_add_period (t : ℝ) :
    rectifierVoltageSrc (t + 1 / 60) = rectifierVoltageSrc t := by
  rw [rectifierVoltageSrc_def, rectifierVoltageSrc_def]
  have harg : 120 * Real.pi * (t + 1 / 60) = 120 * Real.pi * t + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

end DiodeModel

/-! ### Coupled field-circuit model with nonlinear resistors and continuous power balance -/

/-- Coupled magneto-quasistatic field and MONA electric circuit with a general voltage-controlled
resistive branch constitutive map $g_R : \mathbb{R}^{n_R} \to \mathbb{R}^{n_R}$ alongside linear
capacitive, inductive, source, and magnetic-device subsystems. -/
@[ext]
structure NonlinearCoupling (nNode nR nC nL nV nI nM nA : Type*)
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] where
  /-- Reduced branch-to-node incidence matrix $A_R$ of resistive branches. -/
  AR : Matrix nNode nR ℝ
  /-- Reduced branch-to-node incidence matrix $A_C$ of capacitive branches. -/
  AC : Matrix nNode nC ℝ
  /-- Reduced branch-to-node incidence matrix $A_L$ of inductive branches. -/
  AL : Matrix nNode nL ℝ
  /-- Reduced branch-to-node incidence matrix $A_V$ of voltage-source branches. -/
  AV : Matrix nNode nV ℝ
  /-- Reduced branch-to-node incidence matrix $A_I$ of current-source branches. -/
  AI : Matrix nNode nI ℝ
  /-- Voltage-controlled resistive branch current map $g_R(v_R)$. -/
  gR : (nR → ℝ) → (nR → ℝ)
  /-- Invertible capacitance matrix unit $C$ of capacitive branches. -/
  C : (Matrix nC nC ℝ)ˣ
  /-- Invertible inductance matrix unit $L$ of inductive branches. -/
  L : (Matrix nL nL ℝ)ˣ
  /-- Magneto-quasistatic field device subsystem. -/
  dev : MagneticDevice nA nM
  /-- Reduced branch-to-node incidence matrix $A_M$ of the magnetic-device terminals. -/
  AM : Matrix nNode nM ℝ

namespace NonlinearCoupling

section Basic

variable {nNode nR nC nL nV nI nM nA : Type*}
  [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]

/-- Total magnetic and electric energy
$H(\psi, q_C, a) = \frac{1}{2}((A_L^\top \psi)^\top L^{-1} (A_L^\top \psi) +
q_C^\top C^{-1} q_C + a^\top K_\nu a)$ stored in a nonlinear-resistor coupled system. -/
noncomputable def energy [Fintype nNode] [Fintype nA]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) : ℝ :=
  (1 / 2 : ℝ) *
    (quadForm (↑nc.L⁻¹ : Matrix nL nL ℝ) (nc.ALᵀ *ᵥ y.ψ) +
      quadForm (↑nc.C⁻¹ : Matrix nC nC ℝ) y.qC +
      quadForm nc.dev.Kν y.a)

/-- Unfolding identity for `NonlinearCoupling.energy`. -/
theorem energy_def [Fintype nNode] [Fintype nA]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    nc.energy y =
      (1 / 2 : ℝ) *
        (quadForm (↑nc.L⁻¹ : Matrix nL nL ℝ) (nc.ALᵀ *ᵥ y.ψ) +
          quadForm (↑nc.C⁻¹ : Matrix nC nC ℝ) y.qC +
          quadForm nc.dev.Kν y.a) := rfl

@[simp, grind =]
theorem energy_zero [Fintype nNode] [Fintype nA]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) : nc.energy 0 = 0 := by
  simp [energy_def]

@[simp, grind =]
theorem energy_neg [Fintype nNode] [Fintype nA]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) : nc.energy (-y) = nc.energy y := by
  simp [energy_def, mulVec_neg]

/-- When the circuit contains neither capacitors nor lumped inductors, the stored energy reduces to
the magnetic device energy $\frac{1}{2} a^\top K_\nu a$. -/
theorem energy_eq_dev_energy_of_isEmpty [Fintype nNode] [Fintype nA] [IsEmpty nC] [IsEmpty nL]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    nc.energy y = nc.dev.energy y.a := by
  rw [energy_def, MagneticDevice.energy_def]
  have hL0 : quadForm (↑nc.L⁻¹ : Matrix nL nL ℝ) (nc.ALᵀ *ᵥ y.ψ) = 0 := by
    simp [quadForm_def, dotProduct]
  have hC0 : quadForm (↑nc.C⁻¹ : Matrix nC nC ℝ) y.qC = 0 := by
    simp [quadForm_def, dotProduct]
  rw [hL0, hC0, zero_add, zero_add]

/-- Total resistive power dissipation $d(v_R) = g_R(v_R) \cdot v_R$ across the resistive branches at
branch voltage vector $v_R$. -/
noncomputable def dissipation [Fintype nR]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) (vR : nR → ℝ) : ℝ :=
  nc.gR vR ⬝ᵥ vR

/-- Unfolding identity for `NonlinearCoupling.dissipation`. -/
theorem dissipation_def [Fintype nR]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) (vR : nR → ℝ) :
    nc.dissipation vR = nc.gR vR ⬝ᵥ vR := rfl

/-- If every resistive branch satisfies passivity $g_R(v_R)_e \, v_{R,e} \ge 0$, then total
resistive dissipation $d(v_R)$ is nonnegative. -/
theorem dissipation_nonneg_of_branch_nonneg [Fintype nR]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) (vR : nR → ℝ)
    (hpass : ∀ e : nR, 0 ≤ nc.gR vR e * vR e) :
    0 ≤ nc.dissipation vR :=
  Finset.sum_nonneg fun e _ ↦ hpass e

/-- Terminal voltage vector $v_I = A_I^\top \psi'$ across independent current-source branches. -/
noncomputable def terminalVoltageI [Fintype nNode]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) (ψ' : nNode → ℝ) : nI → ℝ :=
  nc.AIᵀ *ᵥ ψ'

/-- Unfolding identity for `NonlinearCoupling.terminalVoltageI`. -/
theorem terminalVoltageI_def [Fintype nNode]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) (ψ' : nNode → ℝ) :
    nc.terminalVoltageI ψ' = nc.AIᵀ *ᵥ ψ' := rfl

@[simp, grind =]
theorem terminalVoltageI_apply [Fintype nNode]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) (ψ' : nNode → ℝ) (k : nI) :
    nc.terminalVoltageI ψ' k = (nc.AIᵀ *ᵥ ψ') k := rfl

@[simp, grind =]
theorem terminalVoltageI_zero [Fintype nNode]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) :
    nc.terminalVoltageI 0 = 0 := by simp [terminalVoltageI_def]

/-- Instantaneous coupled field-circuit differential-algebraic equations with nonlinear resistive
constitutive relation $i_R = g_R(A_R^\top \psi')$. -/
def IsNonlinearSolutionAt [Fintype nNode] [Fintype nR] [Fintype nV] [Fintype nI] [Fintype nM]
    [Fintype nA]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (y y' : CoupledState nNode nC nV nM nA) (iSrc : nI → ℝ) (vSrc : nV → ℝ) : Prop :=
  (nc.AR *ᵥ nc.gR (nc.ARᵀ *ᵥ y'.ψ) + nc.AC *ᵥ y'.qC + nc.AV *ᵥ y'.qV +
      nc.AM *ᵥ y'.qM + (nc.AL * (↑nc.L⁻¹ : Matrix nL nL ℝ) * nc.ALᵀ) *ᵥ y.ψ =
      -(nc.AI *ᵥ iSrc)) ∧
    (-(nc.ACᵀ *ᵥ y'.ψ) + (↑nc.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC = 0) ∧
    (-(nc.AVᵀ *ᵥ y'.ψ) = -vSrc) ∧
    (-(nc.AMᵀ *ᵥ y'.ψ) + nc.dev.Xᵀ *ᵥ y'.a = 0) ∧
    (nc.dev.Mσ *ᵥ y'.a + nc.dev.Kν *ᵥ y.a - nc.dev.X *ᵥ y'.qM = 0)

/-- Unfolding identity for `NonlinearCoupling.IsNonlinearSolutionAt`. -/
theorem isNonlinearSolutionAt_def [Fintype nNode] [Fintype nR] [Fintype nV] [Fintype nI]
    [Fintype nM] [Fintype nA]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (y y' : CoupledState nNode nC nV nM nA) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    nc.IsNonlinearSolutionAt y y' iSrc vSrc =
      ((nc.AR *ᵥ nc.gR (nc.ARᵀ *ᵥ y'.ψ) + nc.AC *ᵥ y'.qC + nc.AV *ᵥ y'.qV +
          nc.AM *ᵥ y'.qM + (nc.AL * (↑nc.L⁻¹ : Matrix nL nL ℝ) * nc.ALᵀ) *ᵥ y.ψ =
          -(nc.AI *ᵥ iSrc)) ∧
        (-(nc.ACᵀ *ᵥ y'.ψ) + (↑nc.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC = 0) ∧
        (-(nc.AVᵀ *ᵥ y'.ψ) = -vSrc) ∧
        (-(nc.AMᵀ *ᵥ y'.ψ) + nc.dev.Xᵀ *ᵥ y'.a = 0) ∧
        (nc.dev.Mσ *ᵥ y'.a + nc.dev.Kν *ᵥ y.a - nc.dev.X *ᵥ y'.qM = 0)) := rfl

@[simp, grind =]
theorem isNonlinearSolutionAt_iff [Fintype nNode] [Fintype nR] [Fintype nV] [Fintype nI]
    [Fintype nM] [Fintype nA]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (y y' : CoupledState nNode nC nV nM nA) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    nc.IsNonlinearSolutionAt y y' iSrc vSrc ↔
      (nc.AR *ᵥ nc.gR (nc.ARᵀ *ᵥ y'.ψ) + nc.AC *ᵥ y'.qC + nc.AV *ᵥ y'.qV +
          nc.AM *ᵥ y'.qM + (nc.AL * (↑nc.L⁻¹ : Matrix nL nL ℝ) * nc.ALᵀ) *ᵥ y.ψ =
          -(nc.AI *ᵥ iSrc)) ∧
        (-(nc.ACᵀ *ᵥ y'.ψ) + (↑nc.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC = 0) ∧
        (-(nc.AVᵀ *ᵥ y'.ψ) = -vSrc) ∧
        (-(nc.AMᵀ *ᵥ y'.ψ) + nc.dev.Xᵀ *ᵥ y'.a = 0) ∧
        (nc.dev.Mσ *ᵥ y'.a + nc.dev.Kν *ᵥ y.a - nc.dev.X *ᵥ y'.qM = 0) := Iff.rfl

end Basic

end NonlinearCoupling

namespace FieldCircuitCoupling

section ToNonlinear

variable {nNode nR nC nL nV nI nM nA : Type*}
  [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]

/-- Embeds a linear `FieldCircuitCoupling` into `NonlinearCoupling` via $g_R(v_R) = G v_R$. -/
noncomputable def toNonlinearCoupling
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) :
    NonlinearCoupling nNode nR nC nL nV nI nM nA where
  AR := fc.cir.AR
  AC := fc.cir.AC
  AL := fc.cir.AL
  AV := fc.cir.AV
  AI := fc.cir.AI
  gR v := fc.cir.G *ᵥ v
  C := fc.cir.C
  L := fc.cir.L
  dev := fc.dev
  AM := fc.AM

/-- Unfolding identity for `FieldCircuitCoupling.toNonlinearCoupling`. -/
theorem toNonlinearCoupling_def (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) :
    fc.toNonlinearCoupling =
      { AR := fc.cir.AR, AC := fc.cir.AC, AL := fc.cir.AL, AV := fc.cir.AV, AI := fc.cir.AI
        gR := fun v ↦ fc.cir.G *ᵥ v, C := fc.cir.C, L := fc.cir.L, dev := fc.dev, AM := fc.AM } :=
  rfl

@[simp, grind =]
theorem toNonlinearCoupling_AR (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) :
    fc.toNonlinearCoupling.AR = fc.cir.AR := rfl

@[simp, grind =]
theorem toNonlinearCoupling_dev (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) :
    fc.toNonlinearCoupling.dev = fc.dev := rfl

@[simp, grind =]
theorem toNonlinearCoupling_energy [Fintype nNode] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    fc.toNonlinearCoupling.energy y = fc.energy y := rfl

@[simp, grind =]
theorem toNonlinearCoupling_dissipation
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) (vR : nR → ℝ) :
    fc.toNonlinearCoupling.dissipation vR = quadForm fc.cir.G vR := by
  rw [NonlinearCoupling.dissipation_def, toNonlinearCoupling_def, dotProduct_comm, quadForm_def]

@[simp, grind =]
theorem toNonlinearCoupling_terminalVoltageI [Fintype nNode]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) (ψ' : nNode → ℝ) :
    fc.toNonlinearCoupling.terminalVoltageI ψ' = fc.cir.terminalVoltageI ψ' := rfl

theorem isNonlinearSolutionAt_toNonlinearCoupling_iff
    [Fintype nNode] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y y' : CoupledState nNode nC nV nM nA) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    fc.toNonlinearCoupling.IsNonlinearSolutionAt y y' iSrc vSrc ↔
      fc.IsSolutionAt y y' iSrc vSrc := by
  rw [NonlinearCoupling.isNonlinearSolutionAt_iff, FieldCircuitCoupling.isSolutionAt_iff,
    toNonlinearCoupling_def]
  simp only [Matrix.mul_assoc, mulVec_mulVec]

end ToNonlinear

end FieldCircuitCoupling

/-- Core algebraic pairing identity testing the five coupled equations against `(y'.ψ, y'.qC,
y'.qV, y'.qM, y'.a)`. -/
private lemma nonlinearCoupled_gradient_pairing {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    {y y' : CoupledState nNode nC nV nM nA} {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hsol : nc.IsNonlinearSolutionAt y y' iSrc vSrc) :
    ((nc.AL * (↑nc.L⁻¹ : Matrix nL nL ℝ) * nc.ALᵀ) *ᵥ y.ψ) ⬝ᵥ y'.ψ +
        ((↑nc.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC) ⬝ᵥ y'.qC +
        (nc.dev.Kν *ᵥ y.a) ⬝ᵥ y'.a =
      -(nc.dissipation (nc.ARᵀ *ᵥ y'.ψ)) - quadForm nc.dev.Mσ y'.a -
        nc.terminalVoltageI y'.ψ ⬝ᵥ iSrc - vSrc ⬝ᵥ y'.qV := by
  rcases hsol with ⟨hkcl, hcap, hvol, hcouple, hfield⟩
  have hkcl_dot := congrArg (· ⬝ᵥ y'.ψ) hkcl
  simp only [add_dotProduct, neg_dotProduct] at hkcl_dot
  have hcap_eq : (↑nc.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC = nc.ACᵀ *ᵥ y'.ψ :=
    eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, add_comm] using hcap)
  have hcap_dot : ((↑nc.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC) ⬝ᵥ y'.qC = (nc.AC *ᵥ y'.qC) ⬝ᵥ y'.ψ := by
    rw [hcap_eq, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      dotProduct_comm]
  have hvol_eq : nc.AVᵀ *ᵥ y'.ψ = vSrc := neg_inj.mp hvol
  have hvol_dot : (nc.AV *ᵥ y'.qV) ⬝ᵥ y'.ψ = vSrc ⬝ᵥ y'.qV := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hvol_eq]
  have hcouple_eq : nc.AMᵀ *ᵥ y'.ψ = nc.dev.Xᵀ *ᵥ y'.a :=
    (sub_eq_zero.mp (by simpa only [sub_eq_add_neg, add_comm] using hcouple)).symm
  have hcouple_dot : (nc.AM *ᵥ y'.qM) ⬝ᵥ y'.ψ = (nc.dev.X *ᵥ y'.qM) ⬝ᵥ y'.a := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hcouple_eq,
      mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  have hfield_dot :
      (nc.dev.Mσ *ᵥ y'.a + nc.dev.Kν *ᵥ y.a - nc.dev.X *ᵥ y'.qM) ⬝ᵥ y'.a = 0 := by
    rw [hfield, zero_dotProduct]
  simp only [sub_dotProduct, add_dotProduct] at hfield_dot
  have hres_dot :
      (nc.AR *ᵥ nc.gR (nc.ARᵀ *ᵥ y'.ψ)) ⬝ᵥ y'.ψ = nc.dissipation (nc.ARᵀ *ᵥ y'.ψ) := by
    rw [NonlinearCoupling.dissipation_def, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, dotProduct_comm]
  have hisrc_dot : (nc.AI *ᵥ iSrc) ⬝ᵥ y'.ψ = nc.terminalVoltageI y'.ψ ⬝ᵥ iSrc := by
    rw [NonlinearCoupling.terminalVoltageI_def, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose]
  have hmσ_dot : (nc.dev.Mσ *ᵥ y'.a) ⬝ᵥ y'.a = quadForm nc.dev.Mσ y'.a := by
    rw [dotProduct_comm, quadForm_def]
  linarith

/-- Continuous power-balance identity for the coupled field-circuit equations with nonlinear
resistors, extending the linear power balance to general voltage-controlled resistive maps $g_R$. -/
theorem nonlinearCoupled_hasDerivAt_energy {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (hL : (nc.L : Matrix nL nL ℝ).IsSymm)
    (hC : (nc.C : Matrix nC nC ℝ).IsSymm)
    (hKν : nc.dev.Kν.IsSymm)
    {y : ℝ → CoupledState nNode nC nV nM nA}
    {y' : CoupledState nNode nC nV nM nA} {t : ℝ}
    {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hy : HasCoupledDerivAt y y' t)
    (hsol : nc.IsNonlinearSolutionAt (y t) y' iSrc vSrc) :
    HasDerivAt (fun s ↦ nc.energy (y s))
      (-(nc.dissipation (nc.ARᵀ *ᵥ y'.ψ)) - quadForm nc.dev.Mσ y'.a -
        nc.terminalVoltageI y'.ψ ⬝ᵥ iSrc - vSrc ⬝ᵥ y'.qV) t := by
  rcases hy with ⟨hψ, hqC, _, _, ha⟩
  have h1 := hasDerivAt_half_quadForm_transpose_mulVec nc.AL (isSymm_coe_inv hL) hψ
  have h2 := hasDerivAt_half_quadForm (isSymm_coe_inv hC) hqC
  have h3 := hasDerivAt_half_quadForm hKν ha
  have hsum := (h1.add h2).add h3
  have hfun : (fun s ↦ nc.energy (y s)) =
      fun s ↦ ((1 / 2 : ℝ) * quadForm (↑nc.L⁻¹ : Matrix nL nL ℝ) (nc.ALᵀ *ᵥ (y s).ψ) +
        (1 / 2 : ℝ) * quadForm (↑nc.C⁻¹ : Matrix nC nC ℝ) (y s).qC) +
        (1 / 2 : ℝ) * quadForm nc.dev.Kν (y s).a := by
    ext s; rw [NonlinearCoupling.energy_def]; ring
  rw [hfun, ← nonlinearCoupled_gradient_pairing nc hsol]
  exact hsum

/-! ### Implicit midpoint discretization and discrete power balance -/

section MidpointOperators

variable {nNode nC nV nM nA : Type*}

/-- Midpoint finite-difference quotient $d_\tau y^{n-1/2} = \tau^{-1} (y_{\mathrm{next}} -
y_{\mathrm{prev}})$ on `CoupledState`. -/
noncomputable def diffQuot (τ : ℝ) (yNext yPrev : CoupledState nNode nC nV nM nA) :
    CoupledState nNode nC nV nM nA :=
  τ⁻¹ • (yNext - yPrev)

/-- Unfolding identity for `diffQuot`. -/
theorem diffQuot_def (τ : ℝ) (yNext yPrev : CoupledState nNode nC nV nM nA) :
    diffQuot τ yNext yPrev = τ⁻¹ • (yNext - yPrev) := rfl

@[simp, grind =] theorem diffQuot_ψ (τ : ℝ) (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (diffQuot τ yNext yPrev).ψ = τ⁻¹ • (yNext.ψ - yPrev.ψ) := rfl

@[simp, grind =] theorem diffQuot_qC (τ : ℝ) (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (diffQuot τ yNext yPrev).qC = τ⁻¹ • (yNext.qC - yPrev.qC) := rfl

@[simp, grind =] theorem diffQuot_qV (τ : ℝ) (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (diffQuot τ yNext yPrev).qV = τ⁻¹ • (yNext.qV - yPrev.qV) := rfl

@[simp, grind =] theorem diffQuot_qM (τ : ℝ) (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (diffQuot τ yNext yPrev).qM = τ⁻¹ • (yNext.qM - yPrev.qM) := rfl

@[simp, grind =] theorem diffQuot_a (τ : ℝ) (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (diffQuot τ yNext yPrev).a = τ⁻¹ • (yNext.a - yPrev.a) := rfl

@[simp, grind =] theorem diffQuot_self (τ : ℝ) (y : CoupledState nNode nC nV nM nA) :
    diffQuot τ y y = 0 := by rw [diffQuot_def, sub_self, smul_zero]

/-- Midpoint state average $y^{n-1/2} = \frac{1}{2} (y_{\mathrm{next}} + y_{\mathrm{prev}})$ on
`CoupledState`. -/
noncomputable def midpointAvg (yNext yPrev : CoupledState nNode nC nV nM nA) :
    CoupledState nNode nC nV nM nA :=
  (1 / 2 : ℝ) • (yNext + yPrev)

/-- Unfolding identity for `midpointAvg`. -/
theorem midpointAvg_def (yNext yPrev : CoupledState nNode nC nV nM nA) :
    midpointAvg yNext yPrev = (1 / 2 : ℝ) • (yNext + yPrev) := rfl

@[simp, grind =] theorem midpointAvg_ψ (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (midpointAvg yNext yPrev).ψ = (1 / 2 : ℝ) • (yNext.ψ + yPrev.ψ) := rfl

@[simp, grind =] theorem midpointAvg_qC (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (midpointAvg yNext yPrev).qC = (1 / 2 : ℝ) • (yNext.qC + yPrev.qC) := rfl

@[simp, grind =] theorem midpointAvg_qV (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (midpointAvg yNext yPrev).qV = (1 / 2 : ℝ) • (yNext.qV + yPrev.qV) := rfl

@[simp, grind =] theorem midpointAvg_qM (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (midpointAvg yNext yPrev).qM = (1 / 2 : ℝ) • (yNext.qM + yPrev.qM) := rfl

@[simp, grind =] theorem midpointAvg_a (yNext yPrev : CoupledState nNode nC nV nM nA) :
    (midpointAvg yNext yPrev).a = (1 / 2 : ℝ) • (yNext.a + yPrev.a) := rfl

@[simp, grind =]
theorem midpointAvg_self (y : CoupledState nNode nC nV nM nA) :
    midpointAvg y y = y := by
  have h : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [midpointAvg_def, ← two_smul ℝ y, smul_smul, h, one_smul]

/-- Symmetry of the midpoint state average `midpointAvg`. -/
theorem midpointAvg_comm (yNext yPrev : CoupledState nNode nC nV nM nA) :
    midpointAvg yNext yPrev = midpointAvg yPrev yNext := by
  rw [midpointAvg_def, midpointAvg_def, add_comm]

/-- Midpoint time node $t^{n-1/2} = \frac{1}{2} (t_{\mathrm{next}} + t_{\mathrm{prev}})$. -/
noncomputable def midpointTime (tPrev tNext : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (tNext + tPrev)

/-- Unfolding identity for `midpointTime`. -/
theorem midpointTime_def (tPrev tNext : ℝ) :
    midpointTime tPrev tNext = (1 / 2 : ℝ) * (tNext + tPrev) := rfl

@[simp, grind =]
theorem midpointTime_self (t : ℝ) : midpointTime t t = t := by
  rw [midpointTime_def]; ring

/-- Symmetry of `midpointTime`. -/
theorem midpointTime_comm (tPrev tNext : ℝ) :
    midpointTime tPrev tNext = midpointTime tNext tPrev := by
  rw [midpointTime_def, midpointTime_def, add_comm]

/-- On a uniform time grid $t^n = n \tau$, the midpoint time between $n\tau$ and $(n+1)\tau$ equals
$(n + \frac{1}{2})\tau$. -/
theorem midpointTime_uniform_grid (τ : ℝ) (n : ℕ) :
    midpointTime ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) = ((n : ℝ) + 1 / 2) * τ := by
  rw [midpointTime_def, Nat.cast_add, Nat.cast_one]; ring

end MidpointOperators

section MidpointBalance

variable {nNode nR nC nL nV nI nM nA : Type*}
  [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
  [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]

/-- Single-step implicit midpoint discretization of a nonlinear-resistor coupled system over step
size $\tau$, evaluating states at `midpointAvg yNext yPrev` and rates at `diffQuot τ yNext yPrev`.
-/
def NonlinearCoupling.IsMidpointStepAt
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) (τ : ℝ)
    (yNext yPrev : CoupledState nNode nC nV nM nA)
    (iSrcMid : nI → ℝ) (vSrcMid : nV → ℝ) : Prop :=
  nc.IsNonlinearSolutionAt (midpointAvg yNext yPrev) (diffQuot τ yNext yPrev) iSrcMid vSrcMid

/-- Unfolding identity for `NonlinearCoupling.IsMidpointStepAt`. -/
theorem NonlinearCoupling.isMidpointStepAt_def
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) (τ : ℝ)
    (yNext yPrev : CoupledState nNode nC nV nM nA)
    (iSrcMid : nI → ℝ) (vSrcMid : nV → ℝ) :
    nc.IsMidpointStepAt τ yNext yPrev iSrcMid vSrcMid =
      nc.IsNonlinearSolutionAt (midpointAvg yNext yPrev) (diffQuot τ yNext yPrev)
        iSrcMid vSrcMid := rfl

@[simp, grind =]
theorem NonlinearCoupling.isMidpointStepAt_iff
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA) (τ : ℝ)
    (yNext yPrev : CoupledState nNode nC nV nM nA)
    (iSrcMid : nI → ℝ) (vSrcMid : nV → ℝ) :
    nc.IsMidpointStepAt τ yNext yPrev iSrcMid vSrcMid ↔
      nc.IsNonlinearSolutionAt (midpointAvg yNext yPrev) (diffQuot τ yNext yPrev)
        iSrcMid vSrcMid := Iff.rfl

/-- Single-step implicit midpoint discretization of a linear `FieldCircuitCoupling` over step size
$\tau$. -/
def FieldCircuitCoupling.IsMidpointStepAt
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) (τ : ℝ)
    (yNext yPrev : CoupledState nNode nC nV nM nA)
    (iSrcMid : nI → ℝ) (vSrcMid : nV → ℝ) : Prop :=
  fc.IsSolutionAt (midpointAvg yNext yPrev) (diffQuot τ yNext yPrev) iSrcMid vSrcMid

/-- Unfolding identity for `FieldCircuitCoupling.IsMidpointStepAt`. -/
theorem FieldCircuitCoupling.isMidpointStepAt_def
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) (τ : ℝ)
    (yNext yPrev : CoupledState nNode nC nV nM nA)
    (iSrcMid : nI → ℝ) (vSrcMid : nV → ℝ) :
    fc.IsMidpointStepAt τ yNext yPrev iSrcMid vSrcMid =
      fc.IsSolutionAt (midpointAvg yNext yPrev) (diffQuot τ yNext yPrev) iSrcMid vSrcMid := rfl

@[simp, grind =]
theorem FieldCircuitCoupling.isMidpointStepAt_iff
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) (τ : ℝ)
    (yNext yPrev : CoupledState nNode nC nV nM nA)
    (iSrcMid : nI → ℝ) (vSrcMid : nV → ℝ) :
    fc.IsMidpointStepAt τ yNext yPrev iSrcMid vSrcMid ↔
      fc.IsSolutionAt (midpointAvg yNext yPrev) (diffQuot τ yNext yPrev) iSrcMid vSrcMid := Iff.rfl

theorem FieldCircuitCoupling.isMidpointStepAt_toNonlinearCoupling_iff
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) (τ : ℝ)
    (yNext yPrev : CoupledState nNode nC nV nM nA)
    (iSrcMid : nI → ℝ) (vSrcMid : nV → ℝ) :
    fc.toNonlinearCoupling.IsMidpointStepAt τ yNext yPrev iSrcMid vSrcMid ↔
      fc.IsMidpointStepAt τ yNext yPrev iSrcMid vSrcMid := by
  rw [NonlinearCoupling.isMidpointStepAt_iff, FieldCircuitCoupling.isMidpointStepAt_iff,
    isNonlinearSolutionAt_toNonlinearCoupling_iff]

/-- Exact single-step discrete power balance of the implicit midpoint rule for a nonlinear-resistor
coupled field-circuit system with symmetric linear energy-storage matrices and $\tau \neq 0$. -/
theorem nonlinearCoupled_midpoint_energy_balance
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (hL : (nc.L : Matrix nL nL ℝ).IsSymm)
    (hC : (nc.C : Matrix nC nC ℝ).IsSymm)
    (hKν : nc.dev.Kν.IsSymm)
    {τ : ℝ} (hτ : τ ≠ 0)
    {yNext yPrev : CoupledState nNode nC nV nM nA}
    {iSrcMid : nI → ℝ} {vSrcMid : nV → ℝ}
    (hstep : nc.IsMidpointStepAt τ yNext yPrev iSrcMid vSrcMid) :
    (nc.energy yNext - nc.energy yPrev) / τ =
      -(nc.dissipation (nc.ARᵀ *ᵥ (diffQuot τ yNext yPrev).ψ)) -
        quadForm nc.dev.Mσ (diffQuot τ yNext yPrev).a -
        nc.terminalVoltageI (diffQuot τ yNext yPrev).ψ ⬝ᵥ iSrcMid -
        vSrcMid ⬝ᵥ (diffQuot τ yNext yPrev).qV := by
  rw [NonlinearCoupling.isMidpointStepAt_iff] at hstep
  have h1 := half_quadForm_transpose_sub_div_eq_midpoint nc.AL (isSymm_coe_inv hL) hτ
    yNext.ψ yPrev.ψ
  have h2 := half_quadForm_sub_div_eq_midpoint (isSymm_coe_inv hC) hτ yNext.qC yPrev.qC
  have h3 := half_quadForm_sub_div_eq_midpoint hKν hτ yNext.a yPrev.a
  rw [← midpointAvg_ψ, ← diffQuot_ψ] at h1
  rw [← midpointAvg_qC, ← diffQuot_qC] at h2
  rw [← midpointAvg_a, ← diffQuot_a] at h3
  have hsplit :
      (nc.energy yNext - nc.energy yPrev) / τ =
        ((1 / 2 : ℝ) * quadForm (↑nc.L⁻¹ : Matrix nL nL ℝ) (nc.ALᵀ *ᵥ yNext.ψ) -
            (1 / 2 : ℝ) * quadForm (↑nc.L⁻¹ : Matrix nL nL ℝ) (nc.ALᵀ *ᵥ yPrev.ψ)) / τ +
          ((1 / 2 : ℝ) * quadForm (↑nc.C⁻¹ : Matrix nC nC ℝ) yNext.qC -
            (1 / 2 : ℝ) * quadForm (↑nc.C⁻¹ : Matrix nC nC ℝ) yPrev.qC) / τ +
          ((1 / 2 : ℝ) * quadForm nc.dev.Kν yNext.a -
            (1 / 2 : ℝ) * quadForm nc.dev.Kν yPrev.a) / τ := by
    simp only [NonlinearCoupling.energy_def]; ring
  rw [hsplit, h1, h2, h3]
  exact nonlinearCoupled_gradient_pairing nc hstep

/-- Exact single-step discrete power balance of the implicit midpoint rule for a linear
`FieldCircuitCoupling` with symmetric $L$, $C$, and $K_\nu$ and step size $\tau \neq 0$. -/
theorem coupled_midpoint_energy_balance
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (hL : (fc.cir.L : Matrix nL nL ℝ).IsSymm)
    (hC : (fc.cir.C : Matrix nC nC ℝ).IsSymm)
    (hKν : fc.dev.Kν.IsSymm)
    {τ : ℝ} (hτ : τ ≠ 0)
    {yNext yPrev : CoupledState nNode nC nV nM nA}
    {iSrcMid : nI → ℝ} {vSrcMid : nV → ℝ}
    (hstep : fc.IsMidpointStepAt τ yNext yPrev iSrcMid vSrcMid) :
    (fc.energy yNext - fc.energy yPrev) / τ =
      -(quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ (diffQuot τ yNext yPrev).ψ)) -
        quadForm fc.dev.Mσ (diffQuot τ yNext yPrev).a -
        fc.cir.terminalVoltageI (diffQuot τ yNext yPrev).ψ ⬝ᵥ iSrcMid -
        vSrcMid ⬝ᵥ (diffQuot τ yNext yPrev).qV := by
  have hnl := (FieldCircuitCoupling.isMidpointStepAt_toNonlinearCoupling_iff
    fc τ yNext yPrev iSrcMid vSrcMid).mpr hstep
  have hbal := nonlinearCoupled_midpoint_energy_balance fc.toNonlinearCoupling hL hC hKν hτ hnl
  simpa only [FieldCircuitCoupling.toNonlinearCoupling_energy,
    FieldCircuitCoupling.toNonlinearCoupling_dissipation,
    FieldCircuitCoupling.toNonlinearCoupling_AR,
    FieldCircuitCoupling.toNonlinearCoupling_dev,
    FieldCircuitCoupling.toNonlinearCoupling_terminalVoltageI] using hbal

/-- Discrete midpoint power balance
$d_\tau H^{n-1/2} = -\|d_\tau a^{n-1/2}\|_{M_\sigma}^2 - d(A_R^\top d_\tau \psi^{n-1/2}) -
\langle v_{\mathrm{src}}, i_V^{n-1/2}\rangle$ when the magnetic device is the sole energy-storing
element and no independent current sources are present. -/
theorem rectifier_midpoint_power_balance [IsEmpty nC] [IsEmpty nL] [IsEmpty nI]
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (hKν : nc.dev.Kν.IsSymm) {τ : ℝ} (hτ : τ ≠ 0)
    {yNext yPrev : CoupledState nNode nC nV nM nA}
    {iSrcMid : nI → ℝ} {vSrcMid : nV → ℝ}
    (hstep : nc.IsMidpointStepAt τ yNext yPrev iSrcMid vSrcMid) :
    (nc.dev.energy yNext.a - nc.dev.energy yPrev.a) / τ =
      -quadForm nc.dev.Mσ (diffQuot τ yNext yPrev).a -
        nc.dissipation (nc.ARᵀ *ᵥ (diffQuot τ yNext yPrev).ψ) -
        vSrcMid ⬝ᵥ (diffQuot τ yNext yPrev).qV := by
  have hL : (nc.L : Matrix nL nL ℝ).IsSymm := Matrix.IsSymm.ext fun i ↦ isEmptyElim i
  have hC : (nc.C : Matrix nC nC ℝ).IsSymm := Matrix.IsSymm.ext fun i ↦ isEmptyElim i
  have hbal := nonlinearCoupled_midpoint_energy_balance nc hL hC hKν hτ hstep
  rw [nc.energy_eq_dev_energy_of_isEmpty yNext, nc.energy_eq_dev_energy_of_isEmpty yPrev] at hbal
  have hi0 : nc.terminalVoltageI (diffQuot τ yNext yPrev).ψ ⬝ᵥ iSrcMid = 0 := by
    simp [dotProduct]
  linarith

/-- Unconditional discrete energy dissipation of the implicit midpoint rule under zero external
sources, positive step size $\tau > 0$, positive semidefinite $M_\sigma$, and passive resistive
dissipation. -/
theorem nonlinearCoupled_midpoint_energy_le_of_zero_sources
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (hL : (nc.L : Matrix nL nL ℝ).IsSymm)
    (hC : (nc.C : Matrix nC nC ℝ).IsSymm)
    (hKν : nc.dev.Kν.IsSymm)
    (hMσ : nc.dev.Mσ.PosSemidef)
    {τ : ℝ} (hτ : 0 < τ)
    {yNext yPrev : CoupledState nNode nC nV nM nA}
    (hdiss : 0 ≤ nc.dissipation (nc.ARᵀ *ᵥ (diffQuot τ yNext yPrev).ψ))
    (hstep : nc.IsMidpointStepAt τ yNext yPrev 0 0) :
    nc.energy yNext ≤ nc.energy yPrev := by
  have hbal := nonlinearCoupled_midpoint_energy_balance nc hL hC hKν hτ.ne' hstep
  simp only [dotProduct_zero, zero_dotProduct, sub_zero] at hbal
  have hed : 0 ≤ quadForm nc.dev.Mσ (diffQuot τ yNext yPrev).a :=
    quadForm_nonneg_of_posSemidef hMσ _
  have hquot_nonpos : (nc.energy yNext - nc.energy yPrev) / τ ≤ 0 := by linarith
  have hsub_nonpos : nc.energy yNext - nc.energy yPrev ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hquot_nonpos hτ.le
    rwa [div_mul_cancel₀ _ hτ.ne'] at this
  linarith

/-- Exact multi-step telescoping energy balance $H(y^N) - H(y^0) = H_{\mathrm{supp}}^N -
H_{\mathrm{loss}}^N$ across $N$ implicit midpoint steps of a nonlinear-resistor coupled system. -/
theorem nonlinearCoupled_midpoint_energy_telescoping
    (nc : NonlinearCoupling nNode nR nC nL nV nI nM nA)
    (hL : (nc.L : Matrix nL nL ℝ).IsSymm)
    (hC : (nc.C : Matrix nC nC ℝ).IsSymm)
    (hKν : nc.dev.Kν.IsSymm)
    {τ : ℝ} (hτ : τ ≠ 0)
    (N : ℕ) (y : ℕ → CoupledState nNode nC nV nM nA)
    (iSrcMid : ℕ → nI → ℝ) (vSrcMid : ℕ → nV → ℝ)
    (hsteps : ∀ n < N, nc.IsMidpointStepAt τ (y (n + 1)) (y n) (iSrcMid n) (vSrcMid n)) :
    nc.energy (y N) - nc.energy (y 0) =
      (∑ n ∈ Finset.range N,
          τ * (-(nc.terminalVoltageI (diffQuot τ (y (n + 1)) (y n)).ψ ⬝ᵥ iSrcMid n) -
            vSrcMid n ⬝ᵥ (diffQuot τ (y (n + 1)) (y n)).qV)) -
        ∑ n ∈ Finset.range N,
          τ * (nc.dissipation (nc.ARᵀ *ᵥ (diffQuot τ (y (n + 1)) (y n)).ψ) +
            quadForm nc.dev.Mσ (diffQuot τ (y (n + 1)) (y n)).a) := by
  rw [← Finset.sum_range_sub (fun k ↦ nc.energy (y k)) N, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hbal := nonlinearCoupled_midpoint_energy_balance nc hL hC hKν hτ
    (hsteps n (Finset.mem_range.mp hn))
  have hmul : nc.energy (y (n + 1)) - nc.energy (y n) =
      τ * ((nc.energy (y (n + 1)) - nc.energy (y n)) / τ) := by
    rw [mul_div_cancel₀ _ hτ]
  rw [hmul, hbal]; ring

/-- Exact multi-step telescoping energy balance across $N$ implicit midpoint steps of a linear
`FieldCircuitCoupling`. -/
theorem coupled_midpoint_energy_telescoping
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (hL : (fc.cir.L : Matrix nL nL ℝ).IsSymm)
    (hC : (fc.cir.C : Matrix nC nC ℝ).IsSymm)
    (hKν : fc.dev.Kν.IsSymm)
    {τ : ℝ} (hτ : τ ≠ 0)
    (N : ℕ) (y : ℕ → CoupledState nNode nC nV nM nA)
    (iSrcMid : ℕ → nI → ℝ) (vSrcMid : ℕ → nV → ℝ)
    (hsteps : ∀ n < N, fc.IsMidpointStepAt τ (y (n + 1)) (y n) (iSrcMid n) (vSrcMid n)) :
    fc.energy (y N) - fc.energy (y 0) =
      (∑ n ∈ Finset.range N,
          τ * (-(fc.cir.terminalVoltageI (diffQuot τ (y (n + 1)) (y n)).ψ ⬝ᵥ iSrcMid n) -
            vSrcMid n ⬝ᵥ (diffQuot τ (y (n + 1)) (y n)).qV)) -
        ∑ n ∈ Finset.range N,
          τ * (quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ (diffQuot τ (y (n + 1)) (y n)).ψ) +
            quadForm fc.dev.Mσ (diffQuot τ (y (n + 1)) (y n)).a) := by
  have hnl : ∀ n < N,
      fc.toNonlinearCoupling.IsMidpointStepAt τ (y (n + 1)) (y n) (iSrcMid n) (vSrcMid n) :=
    fun n hn ↦ (FieldCircuitCoupling.isMidpointStepAt_toNonlinearCoupling_iff
      fc τ (y (n + 1)) (y n) (iSrcMid n) (vSrcMid n)).mpr (hsteps n hn)
  have htel := nonlinearCoupled_midpoint_energy_telescoping
    fc.toNonlinearCoupling hL hC hKν hτ N y iSrcMid vSrcMid hnl
  simpa only [FieldCircuitCoupling.toNonlinearCoupling_energy,
    FieldCircuitCoupling.toNonlinearCoupling_dissipation,
    FieldCircuitCoupling.toNonlinearCoupling_AR,
    FieldCircuitCoupling.toNonlinearCoupling_dev,
    FieldCircuitCoupling.toNonlinearCoupling_terminalVoltageI] using htel

end MidpointBalance

/-! ### Concrete full-wave Graetz bridge rectifier and midpoint step witness -/

/-- Singleton reference node set `{0}` of the five-vertex full-wave bridge rectifier graph. -/
def bridgeRefNodes : Finset (Fin 5) := {0}

/-- Unfolding identity for `bridgeRefNodes`. -/
theorem bridgeRefNodes_def : bridgeRefNodes = ({0} : Finset (Fin 5)) := rfl

/-- Non-reference circuit nodes `{1, 2, 3, 4}` of the five-vertex full-wave bridge rectifier. -/
abbrev BridgeNode : Type := {v : Fin 5 // v ∉ bridgeRefNodes}

/-- Primary-side hot node `1` of the bridge rectifier circuit. -/
def bridgeNode1 : BridgeNode := ⟨1, by decide⟩

/-- Unfolding identity for `bridgeNode1`. -/
theorem bridgeNode1_def : bridgeNode1 = ⟨1, by decide⟩ := rfl

/-- Upper AC secondary terminal node `2` of the bridge rectifier circuit. -/
def bridgeNode2 : BridgeNode := ⟨2, by decide⟩

/-- Unfolding identity for `bridgeNode2`. -/
theorem bridgeNode2_def : bridgeNode2 = ⟨2, by decide⟩ := rfl

/-- Lower AC secondary terminal node `3` of the bridge rectifier circuit. -/
def bridgeNode3 : BridgeNode := ⟨3, by decide⟩

/-- Unfolding identity for `bridgeNode3`. -/
theorem bridgeNode3_def : bridgeNode3 = ⟨3, by decide⟩ := rfl

/-- Rectified DC positive output node `4` across the load resistor. -/
def bridgeNode4 : BridgeNode := ⟨4, by decide⟩

/-- Unfolding identity for `bridgeNode4`. -/
theorem bridgeNode4_def : bridgeNode4 = ⟨4, by decide⟩ := rfl

private lemma bridgeNode_cases (v : BridgeNode) :
    v = bridgeNode1 ∨ v = bridgeNode2 ∨ v = bridgeNode3 ∨ v = bridgeNode4 := by
  rcases v with ⟨⟨val, hlt⟩, href⟩
  have hne0 : val ≠ 0 := fun h0 ↦ href (by subst h0; simp [bridgeRefNodes])
  interval_cases val
  · exact (hne0 rfl).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma sum_bridgeNode (f : BridgeNode → ℝ) :
    (∑ v : BridgeNode, f v) =
      f bridgeNode1 + f bridgeNode2 + f bridgeNode3 + f bridgeNode4 := by
  have huniv : (Finset.univ : Finset BridgeNode) =
      {bridgeNode1, bridgeNode2, bridgeNode3, bridgeNode4} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact bridgeNode_cases v
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Source endpoint map of the five resistive branches (`0..3`: four Graetz bridge diodes;
`4`: DC load resistor). -/
def bridgeSrcR : Fin 5 → Fin 5
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 0 | 4 => 4

/-- Unfolding identity for `bridgeSrcR`. -/
theorem bridgeSrcR_def (e : Fin 5) :
    bridgeSrcR e = match e with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 0 | 4 => 4 := rfl

/-- Destination endpoint map of the five resistive branches (`0..3`: four Graetz bridge diodes;
`4`: DC load resistor). -/
def bridgeDstR : Fin 5 → Fin 5
  | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 0

/-- Unfolding identity for `bridgeDstR`. -/
theorem bridgeDstR_def (e : Fin 5) :
    bridgeDstR e = match e with | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 0 := rfl

/-- Source endpoint map of the independent AC voltage source (`1 → 0`). -/
def bridgeSrcV : Unit → Fin 5 := fun _ ↦ 1

/-- Unfolding identity for `bridgeSrcV`. -/
theorem bridgeSrcV_def : bridgeSrcV = fun _ ↦ (1 : Fin 5) := rfl

/-- Destination endpoint map of the independent AC voltage source (`1 → 0`). -/
def bridgeDstV : Unit → Fin 5 := fun _ ↦ 0

/-- Unfolding identity for `bridgeDstV`. -/
theorem bridgeDstV_def : bridgeDstV = fun _ ↦ (0 : Fin 5) := rfl

/-- Source endpoint map of the two transformer windings (`0`: primary `1 → 0`;
`1`: secondary `2 → 3`). -/
def bridgeSrcM : Fin 2 → Fin 5
  | 0 => 1 | 1 => 2

/-- Unfolding identity for `bridgeSrcM`. -/
theorem bridgeSrcM_def (k : Fin 2) :
    bridgeSrcM k = match k with | 0 => 1 | 1 => 2 := rfl

/-- Destination endpoint map of the two transformer windings (`0`: primary `1 → 0`;
`1`: secondary `2 → 3`). -/
def bridgeDstM : Fin 2 → Fin 5
  | 0 => 0 | 1 => 3

/-- Unfolding identity for `bridgeDstM`. -/
theorem bridgeDstM_def (k : Fin 2) :
    bridgeDstM k = match k with | 0 => 0 | 1 => 3 := rfl

/-- Constitutive current map $g_R : \mathbb{R}^5 \to \mathbb{R}^5$ of the four Shockley bridge
diodes (`0..3`) and the linear $10\,\Omega$ load resistor (`4`). -/
noncomputable def bridgeResistorMap (v : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => rectifierDiodeCurrent (v 0)
  | 1 => rectifierDiodeCurrent (v 1)
  | 2 => rectifierDiodeCurrent (v 2)
  | 3 => rectifierDiodeCurrent (v 3)
  | 4 => v 4 / rectifierLoadR

/-- Unfolding identity for `bridgeResistorMap`. -/
theorem bridgeResistorMap_def (v : Fin 5 → ℝ) (e : Fin 5) :
    bridgeResistorMap v e =
      match e with
      | 0 => rectifierDiodeCurrent (v 0)
      | 1 => rectifierDiodeCurrent (v 1)
      | 2 => rectifierDiodeCurrent (v 2)
      | 3 => rectifierDiodeCurrent (v 3)
      | 4 => v 4 / rectifierLoadR := rfl

@[simp, grind =]
theorem bridgeResistorMap_zero : bridgeResistorMap 0 = 0 := by
  ext e; fin_cases e <;> simp [bridgeResistorMap_def]

private lemma sub_mul_rectifierDiodeCurrent_sub_nonneg (a b : ℝ) :
    0 ≤ (rectifierDiodeCurrent a - rectifierDiodeCurrent b) * (a - b) := by
  rw [mul_comm, rectifierDiodeCurrent_def, rectifierDiodeCurrent_def]
  exact sub_mul_diodeCurrent_sub_nonneg
    rectifierIs_pos.le rectifierVth_pos rectifierRpar_pos a b

private lemma sub_mul_rectifierDiodeCurrent_sub_pos {a b : ℝ} (hab : a ≠ b) :
    0 < (rectifierDiodeCurrent a - rectifierDiodeCurrent b) * (a - b) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (rectifierDiodeCurrent_strictMono hlt)) (sub_neg.mpr hlt)
  · exact mul_pos
      (sub_pos.mpr (rectifierDiodeCurrent_strictMono hgt)) (sub_pos.mpr hgt)

private lemma bridgeResistorMap_branch_mono (u v : Fin 5 → ℝ) (e : Fin 5) :
    0 ≤ (bridgeResistorMap u e - bridgeResistorMap v e) * (u e - v e) := by
  rcases e with ⟨val, hlt⟩
  interval_cases val
  · exact sub_mul_rectifierDiodeCurrent_sub_nonneg (u 0) (v 0)
  · exact sub_mul_rectifierDiodeCurrent_sub_nonneg (u 1) (v 1)
  · exact sub_mul_rectifierDiodeCurrent_sub_nonneg (u 2) (v 2)
  · exact sub_mul_rectifierDiodeCurrent_sub_nonneg (u 3) (v 3)
  · change 0 ≤ (u 4 / rectifierLoadR - v 4 / rectifierLoadR) * (u 4 - v 4)
    calc
      0 ≤ (u 4 - v 4) ^ 2 / rectifierLoadR := div_nonneg (sq_nonneg _) rectifierLoadR_pos.le
      _ = (u 4 / rectifierLoadR - v 4 / rectifierLoadR) * (u 4 - v 4) := by ring

/-- Monotonicity of the five-branch rectifier resistive operator `bridgeResistorMap` on
$\mathbb{R}^5$. -/
theorem bridgeResistorMap_monotone_dotProduct (u v : Fin 5 → ℝ) :
    0 ≤ (bridgeResistorMap u - bridgeResistorMap v) ⬝ᵥ (u - v) :=
  Finset.sum_nonneg fun e _ ↦ bridgeResistorMap_branch_mono u v e

/-- Nonnegativity of resistive power dissipation across the four Shockley diodes and load resistor
for every branch voltage vector $v \in \mathbb{R}^5$. -/
theorem bridgeResistorMap_dissipation_nonneg (v : Fin 5 → ℝ) :
    0 ≤ bridgeResistorMap v ⬝ᵥ v := by
  simpa using bridgeResistorMap_monotone_dotProduct v 0

/-- Strict monotonicity of `bridgeResistorMap` on $\mathbb{R}^5$: distinct voltage vectors yield a
strictly positive incremental inner product. -/
theorem bridgeResistorMap_strictMono_dotProduct {u v : Fin 5 → ℝ} (huv : u ≠ v) :
    0 < (bridgeResistorMap u - bridgeResistorMap v) ⬝ᵥ (u - v) := by
  have hex : ∃ e : Fin 5, u e ≠ v e := by
    by_contra hall; push Not at hall; exact huv (funext hall)
  rcases hex with ⟨⟨val, hlt⟩, he₀⟩
  refine Finset.sum_pos' (fun e _ ↦ bridgeResistorMap_branch_mono u v e)
    ⟨⟨val, hlt⟩, Finset.mem_univ _, ?_⟩
  interval_cases val
  · exact sub_mul_rectifierDiodeCurrent_sub_pos he₀
  · exact sub_mul_rectifierDiodeCurrent_sub_pos he₀
  · exact sub_mul_rectifierDiodeCurrent_sub_pos he₀
  · exact sub_mul_rectifierDiodeCurrent_sub_pos he₀
  · change 0 < (u 4 / rectifierLoadR - v 4 / rectifierLoadR) * (u 4 - v 4)
    have hsq_pos : 0 < (u 4 - v 4) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he₀)
    calc
      0 < (u 4 - v 4) ^ 2 / rectifierLoadR := div_pos hsq_pos rectifierLoadR_pos
      _ = (u 4 / rectifierLoadR - v 4 / rectifierLoadR) * (u 4 - v 4) := by ring

/-- Full-wave Graetz bridge rectifier coupled to a two-winding magneto-quasistatic transformer
`dev : MagneticDevice nA (Fin 2)` via reduced graph incidence matrices on `BridgeNode`. -/
noncomputable def bridgeRectifier {nA : Type*} (dev : MagneticDevice nA (Fin 2)) :
    NonlinearCoupling BridgeNode (Fin 5) Empty Empty Unit Empty (Fin 2) nA where
  AR := reducedIncidenceMatrix bridgeRefNodes bridgeSrcR bridgeDstR
  AC := reducedIncidenceMatrix bridgeRefNodes Empty.elim Empty.elim
  AL := reducedIncidenceMatrix bridgeRefNodes Empty.elim Empty.elim
  AV := reducedIncidenceMatrix bridgeRefNodes bridgeSrcV bridgeDstV
  AI := reducedIncidenceMatrix bridgeRefNodes Empty.elim Empty.elim
  gR := bridgeResistorMap
  C := 1
  L := 1
  dev := dev
  AM := reducedIncidenceMatrix bridgeRefNodes bridgeSrcM bridgeDstM

/-- Unfolding identity for `bridgeRectifier`. -/
theorem bridgeRectifier_def {nA : Type*} (dev : MagneticDevice nA (Fin 2)) :
    bridgeRectifier dev =
      { AR := reducedIncidenceMatrix bridgeRefNodes bridgeSrcR bridgeDstR
        AC := reducedIncidenceMatrix bridgeRefNodes Empty.elim Empty.elim
        AL := reducedIncidenceMatrix bridgeRefNodes Empty.elim Empty.elim
        AV := reducedIncidenceMatrix bridgeRefNodes bridgeSrcV bridgeDstV
        AI := reducedIncidenceMatrix bridgeRefNodes Empty.elim Empty.elim
        gR := bridgeResistorMap, C := 1, L := 1, dev := dev
        AM := reducedIncidenceMatrix bridgeRefNodes bridgeSrcM bridgeDstM } := rfl

@[simp, grind =]
theorem bridgeRectifier_energy {nA : Type*} [Fintype nA] (dev : MagneticDevice nA (Fin 2))
    (y : CoupledState BridgeNode Empty Unit (Fin 2) nA) :
    (bridgeRectifier dev).energy y = dev.energy y.a :=
  NonlinearCoupling.energy_eq_dev_energy_of_isEmpty (bridgeRectifier dev) y

/-- Nonnegativity of resistive dissipation $d(v) \ge 0$ in the load resistor and four Shockley
diodes of `bridgeRectifier`. -/
theorem bridgeRectifier_dissipation_nonneg {nA : Type*} (dev : MagneticDevice nA (Fin 2))
    (v : Fin 5 → ℝ) : 0 ≤ (bridgeRectifier dev).dissipation v :=
  bridgeResistorMap_dissipation_nonneg v

/-- The voltage across the DC load branch (`4 : Fin 5`) of `bridgeRectifier` equals the rectified
output node rate $\psi'_4$. -/
theorem bridgeRectifier_loadVoltage_eq {nA : Type*} (dev : MagneticDevice nA (Fin 2))
    (ψ' : BridgeNode → ℝ) :
    ((bridgeRectifier dev).ARᵀ *ᵥ ψ') 4 = ψ' bridgeNode4 := by
  rw [bridgeRectifier_def, mulVec_apply_eq_sum, sum_bridgeNode]
  simp [reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply, bridgeSrcR, bridgeDstR,
    bridgeNode1, bridgeNode2, bridgeNode3, bridgeNode4]

/-- The voltage across the primary transformer winding (`0 : Fin 2`) of `bridgeRectifier` equals
$\psi'_1$. -/
theorem bridgeRectifier_primaryVoltage_eq {nA : Type*} (dev : MagneticDevice nA (Fin 2))
    (ψ' : BridgeNode → ℝ) :
    ((bridgeRectifier dev).AMᵀ *ᵥ ψ') 0 = ψ' bridgeNode1 := by
  rw [bridgeRectifier_def, mulVec_apply_eq_sum, sum_bridgeNode]
  simp [reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply, bridgeSrcM, bridgeDstM,
    bridgeNode1, bridgeNode2, bridgeNode3, bridgeNode4]

/-- The voltage across the secondary transformer winding (`1 : Fin 2`) of `bridgeRectifier` equals
$\psi'_2 - \psi'_3$. -/
theorem bridgeRectifier_secondaryVoltage_eq {nA : Type*} (dev : MagneticDevice nA (Fin 2))
    (ψ' : BridgeNode → ℝ) :
    ((bridgeRectifier dev).AMᵀ *ᵥ ψ') 1 = ψ' bridgeNode2 - ψ' bridgeNode3 := by
  rw [bridgeRectifier_def, mulVec_apply_eq_sum, sum_bridgeNode]
  simp [reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply, bridgeSrcM, bridgeDstM,
    bridgeNode1, bridgeNode2, bridgeNode3, bridgeNode4]
  ring

private lemma empty_vec_eq_zero (f : Empty → ℝ) : f = 0 := funext isEmptyElim

/-- Consistency of the all-zero initial state and zero initial rate with all differential and
algebraic constraints of `bridgeRectifier` at $t = 0$. -/
theorem bridgeRectifier_zero_consistent {nA : Type*} [Fintype nA]
    (dev : MagneticDevice nA (Fin 2)) :
    (bridgeRectifier dev).IsNonlinearSolutionAt 0 0 Empty.elim
      (fun _ ↦ rectifierVoltageSrc 0) := by
  rw [NonlinearCoupling.isNonlinearSolutionAt_iff, empty_vec_eq_zero Empty.elim]
  have hfun0 : (fun _ : Unit ↦ (0 : ℝ)) = 0 := rfl
  simp [bridgeRectifier_def, hfun0]

/-- Exact single-step discrete midpoint power balance for `bridgeRectifier` driven by
`rectifierVoltageSrc` evaluated at `midpointTime tPrev tNext`. -/
theorem bridgeRectifier_midpoint_power_balance {nA : Type*} [Fintype nA]
    (dev : MagneticDevice nA (Fin 2)) (hKν : dev.Kν.IsSymm)
    {τ : ℝ} (hτ : τ ≠ 0)
    {yNext yPrev : CoupledState BridgeNode Empty Unit (Fin 2) nA}
    {tPrev tNext : ℝ}
    (hstep : (bridgeRectifier dev).IsMidpointStepAt τ yNext yPrev Empty.elim
      (fun _ ↦ rectifierVoltageSrc (midpointTime tPrev tNext))) :
    (dev.energy yNext.a - dev.energy yPrev.a) / τ =
      -quadForm dev.Mσ (diffQuot τ yNext yPrev).a -
        (bridgeRectifier dev).dissipation
          ((bridgeRectifier dev).ARᵀ *ᵥ (diffQuot τ yNext yPrev).ψ) -
        rectifierVoltageSrc (midpointTime tPrev tNext) *
          (diffQuot τ yNext yPrev).qV () := by
  have hbal := rectifier_midpoint_power_balance (bridgeRectifier dev) hKν hτ hstep
  have hv : (fun _ : Unit ↦ rectifierVoltageSrc (midpointTime tPrev tNext)) ⬝ᵥ
      (diffQuot τ yNext yPrev).qV =
        rectifierVoltageSrc (midpointTime tPrev tNext) * (diffQuot τ yNext yPrev).qV () := by
    simp [dotProduct]
  simpa only [bridgeRectifier_def, hv] using hbal

/-- Concrete symmetric positive-definite two-winding transformer model with nonzero mutual magnetic
reluctance coupling between primary and secondary windings. -/
noncomputable def sampleTransformer : MagneticDevice (Fin 2) (Fin 2) where
  Mσ := Matrix.of fun i j ↦ if i = j then 2 else 0
  Kν := Matrix.of fun i j ↦ if i = j then 4 else -2
  X := 1

/-- Unfolding identity for `sampleTransformer`. -/
theorem sampleTransformer_def :
    sampleTransformer =
      { Mσ := Matrix.of fun i j ↦ if i = j then 2 else 0
        Kν := Matrix.of fun i j ↦ if i = j then 4 else -2
        X := 1 } := rfl

/-- Symmetry of the conductivity mass matrix $M_\sigma$ of `sampleTransformer`. -/
theorem sampleTransformer_Mσ_isSymm : sampleTransformer.Mσ.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sampleTransformer_def]

/-- Symmetry of the magnetic reluctance stiffness matrix $K_\nu$ of `sampleTransformer`. -/
theorem sampleTransformer_Kν_isSymm : sampleTransformer.Kν.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sampleTransformer_def]

/-- Positive definiteness of $M_\sigma$ on `sampleTransformer`. -/
theorem sampleTransformer_Mσ_posDef : sampleTransformer.Mσ.PosDef := by
  have hHerm : sampleTransformer.Mσ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sampleTransformer_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
  have hcalc : star x ⬝ᵥ (sampleTransformer.Mσ *ᵥ x) = 2 * x 0 ^ 2 + 2 * x 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, sampleTransformer_def,
      of_apply]
    norm_num; ring
  rw [hcalc]
  rcases hne with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · linarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- Positive definiteness of $K_\nu$ on `sampleTransformer`. -/
theorem sampleTransformer_Kν_posDef : sampleTransformer.Kν.PosDef := by
  have hHerm : sampleTransformer.Kν.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sampleTransformer_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
  have hcalc : star x ⬝ᵥ (sampleTransformer.Kν *ᵥ x) =
      2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * (x 0 - x 1) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, sampleTransformer_def,
      of_apply]
    norm_num; ring
  rw [hcalc]
  rcases hne with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
  · linarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 - x 1)]

/-- Intermediate-value existence of the half-bridge operating point `(u2, u4)` solving node-4 DC
load KCL and secondary-winding KCL simultaneously with `0 < u4`. -/
private lemma exists_bridge_operating_point :
    ∃ u2 u4 : ℝ,
      0 < u4 ∧
        rectifierDiodeCurrent (u2 - u4) + rectifierDiodeCurrent (-u2) = u4 / rectifierLoadR ∧
        rectifierDiodeCurrent (-u2) - rectifierDiodeCurrent (u2 - u4) =
          -4 / 3 + (121 / 60) * (2 * u2 - u4) := by
  let u4Of : ℝ → ℝ := fun u2 ↦
    (-4 / 3 + 2 * (121 / 60) * u2 - 2 * rectifierDiodeCurrent (-u2)) / (23 / 12)
  let psiFun : ℝ → ℝ := fun u2 ↦
    rectifierDiodeCurrent (u2 - u4Of u2) + rectifierDiodeCurrent (-u2) -
      u4Of u2 / rectifierLoadR
  have hcont_g : Continuous rectifierDiodeCurrent :=
    continuous_diodeCurrent rectifierIs rectifierVth rectifierRpar
  have hcont_u4 : Continuous u4Of :=
    ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (hcont_g.comp continuous_neg))).div_const _
  have hcont_psi : Continuous psiFun :=
    ((hcont_g.comp (continuous_id.sub hcont_u4)).add (hcont_g.comp continuous_neg)).sub
      (hcont_u4.div_const _)
  have hu4_zero : u4Of 0 = -16 / 23 := by
    simp only [u4Of, neg_zero, rectifierDiodeCurrent_zero]; norm_num
  have hpsi_zero_pos : 0 < psiFun 0 := by
    simp only [psiFun, hu4_zero, neg_zero, rectifierDiodeCurrent_zero, rectifierLoadR_def]
    have harg : (0 : ℝ) - (-16 / 23) = 16 / 23 := by norm_num
    rw [harg]
    have hd_pos : 0 < rectifierDiodeCurrent (16 / 23) := by
      simpa only [rectifierDiodeCurrent_zero] using
        rectifierDiodeCurrent_strictMono (by norm_num : (0 : ℝ) < 16 / 23)
    linarith
  have hpsi_one_neg : psiFun 1 < 0 := by
    have hd_neg1 : rectifierDiodeCurrent (-1) < 0 := by
      simpa only [rectifierDiodeCurrent_zero] using
        rectifierDiodeCurrent_strictMono (by norm_num : (-1 : ℝ) < 0)
    have hu4_one_gt : 1 < u4Of 1 := by simp only [u4Of]; linarith
    have hd_diff_neg : rectifierDiodeCurrent (1 - u4Of 1) < 0 := by
      simpa only [rectifierDiodeCurrent_zero] using
        rectifierDiodeCurrent_strictMono (sub_neg.mpr hu4_one_gt)
    simp only [psiFun, rectifierLoadR_def]; linarith
  have hivt : (0 : ℝ) ∈ psiFun '' Set.Icc 0 1 :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont_psi.continuousOn
      ⟨hpsi_one_neg.le, hpsi_zero_pos.le⟩
  rcases hivt with ⟨u2, ⟨hu2_nonneg, _⟩, hroot⟩
  have hu2_pos : 0 < u2 := by
    rcases eq_or_lt_of_le hu2_nonneg with rfl | hpos
    · linarith
    · exact hpos
  set u4 := u4Of u2
  have hu4_pos : 0 < u4 := by
    by_contra hu4_nonpos; push Not at hu4_nonpos
    have hge : rectifierDiodeCurrent u2 ≤ rectifierDiodeCurrent (u2 - u4) :=
      rectifierDiodeCurrent_strictMono.monotone (by linarith)
    have hbias : 0 < rectifierDiodeCurrent u2 + rectifierDiodeCurrent (-u2) :=
      rectifierDiodeCurrent_add_neg_pos hu2_pos.ne'
    have hpsi_pos : 0 < psiFun u2 := by
      simp only [psiFun, rectifierLoadR_def]
      change 0 < rectifierDiodeCurrent (u2 - u4) + rectifierDiodeCurrent (-u2) - u4 / 10
      linarith
    linarith
  have hnode4_kcl :
      rectifierDiodeCurrent (u2 - u4) + rectifierDiodeCurrent (-u2) = u4 / rectifierLoadR := by
    have h0 : psiFun u2 = 0 := hroot
    simp only [psiFun] at h0
    change rectifierDiodeCurrent (u2 - u4) + rectifierDiodeCurrent (-u2) -
      u4 / rectifierLoadR = 0 at h0
    linarith
  have hu4_rel :
      (23 / 12 : ℝ) * u4 = -4 / 3 + 2 * (121 / 60) * u2 - 2 * rectifierDiodeCurrent (-u2) := by
    change (23 / 12 : ℝ) * u4Of u2 = _; simp only [u4Of]; ring
  have hsec_kcl :
      rectifierDiodeCurrent (-u2) - rectifierDiodeCurrent (u2 - u4) =
        -4 / 3 + (121 / 60) * (2 * u2 - u4) := by
    have hload := hnode4_kcl
    rw [rectifierLoadR_def] at hload
    linarith
  exact ⟨u2, u4, hu4_pos, hnode4_kcl, hsec_kcl⟩

/-- Existence of an exact, nontrivial first implicit midpoint step on
`bridgeRectifier sampleTransformer` starting from the consistent zero state $y^0 = 0$ over step
$\tau = 1 / 120$, producing strictly positive rectified output potential $\psi_4^1 > 0$, strictly
positive rectified load voltage $v_R^{1/2} > 0$, strictly positive stored magnetic energy, strictly
positive resistive dissipation, and exact discrete power balance. -/
theorem exists_nontrivial_bridgeRectifier_midpoint_step :
    ∃ y1 : CoupledState BridgeNode Empty Unit (Fin 2) (Fin 2),
      (bridgeRectifier sampleTransformer).IsMidpointStepAt (1 / 120) y1 0 Empty.elim
          (fun _ ↦ rectifierVoltageSrc (midpointTime 0 (1 / 120))) ∧
        0 < y1.ψ bridgeNode4 ∧
        0 < ((bridgeRectifier sampleTransformer).ARᵀ *ᵥ (diffQuot (1 / 120) y1 0).ψ) 4 ∧
        0 < sampleTransformer.energy y1.a ∧
        0 < (bridgeRectifier sampleTransformer).dissipation
            ((bridgeRectifier sampleTransformer).ARᵀ *ᵥ (diffQuot (1 / 120) y1 0).ψ) ∧
        (sampleTransformer.energy y1.a - sampleTransformer.energy (0 : Fin 2 → ℝ)) / (1 / 120) =
          -quadForm sampleTransformer.Mσ (diffQuot (1 / 120) y1 0).a -
            (bridgeRectifier sampleTransformer).dissipation
              ((bridgeRectifier sampleTransformer).ARᵀ *ᵥ (diffQuot (1 / 120) y1 0).ψ) -
            rectifierVoltageSrc (midpointTime 0 (1 / 120)) *
              (diffQuot (1 / 120) y1 0).qV () := by
  have hvsrc : rectifierVoltageSrc (midpointTime 0 (1 / 120)) = 160 := by
    rw [midpointTime_def, rectifierVoltageSrc_def]
    have hpi : 120 * Real.pi * ((1 / 2 : ℝ) * (1 / 120 + 0)) = Real.pi / 2 := by ring
    rw [hpi, Real.sin_pi_div_two]; ring
  rcases exists_bridge_operating_point with ⟨u2, u4, hu4_pos, hnode4_kcl, hsec_kcl⟩
  let a' : Fin 2 → ℝ := fun k ↦ match k with | 0 => 160 | 1 => 2 * u2 - u4
  let iM : Fin 2 → ℝ := fun k ↦
    match k with
    | 0 => (121 / 60) * 160 - (1 / 120) * (2 * u2 - u4)
    | 1 => -4 / 3 + (121 / 60) * (2 * u2 - u4)
  let uFull : Fin 5 → ℝ
    | 0 => 0 | 1 => 160 | 2 => u2 | 3 => u4 - u2 | 4 => u4
  have href : ∀ v ∈ bridgeRefNodes, uFull v = 0 := by
    intro v hv; simp only [bridgeRefNodes, Finset.mem_singleton] at hv; subst hv; rfl
  let τ : ℝ := 1 / 120
  let yRate : CoupledState BridgeNode Empty Unit (Fin 2) (Fin 2) :=
    { ψ := fun v ↦ uFull v.1, qC := 0, qV := fun _ ↦ -iM 0, qM := iM, a := a' }
  let y1 : CoupledState BridgeNode Empty Unit (Fin 2) (Fin 2) := τ • yRate
  have hτ_pos : 0 < τ := by norm_num [τ]
  have hτ_ne : τ ≠ 0 := hτ_pos.ne'
  have hdiff : diffQuot τ y1 0 = yRate := by
    rw [diffQuot_def, sub_zero, inv_smul_smul₀ hτ_ne]
  have havg : midpointAvg y1 0 = (τ / 2) • yRate := by
    rw [midpointAvg_def, add_zero, smul_smul]; congr 1; ring
  have hAR_u : (bridgeRectifier sampleTransformer).ARᵀ *ᵥ yRate.ψ =
      fun e : Fin 5 ↦
        match e with | 0 => u2 - u4 | 1 => -u2 | 2 => -u2 | 3 => u2 - u4 | 4 => u4 := by
    ext ⟨val, hlt⟩
    change ((reducedIncidenceMatrix bridgeRefNodes bridgeSrcR bridgeDstR)ᵀ *ᵥ
      (fun v : BridgeNode ↦ uFull v.1)) ⟨val, hlt⟩ = _
    rw [reducedIncidenceMatrix_transpose_mulVec_apply bridgeRefNodes bridgeSrcR bridgeDstR
      uFull href]
    interval_cases val
    · rfl
    · change (u4 - u2) - u4 = -u2; ring
    · change 0 - u2 = -u2; ring
    · change 0 - (u4 - u2) = u2 - u4; ring
    · change u4 - 0 = u4; ring
  have hAL_zero :
      ((bridgeRectifier sampleTransformer).AL *
          (↑(bridgeRectifier sampleTransformer).L⁻¹ : Matrix Empty Empty ℝ) *
          (bridgeRectifier sampleTransformer).ALᵀ) *ᵥ ((τ / 2) • yRate).ψ = 0 := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec]
    ext v; simp [mulVec, dotProduct]
  have hstep : (bridgeRectifier sampleTransformer).IsMidpointStepAt τ y1 0 Empty.elim
      (fun _ ↦ rectifierVoltageSrc (midpointTime 0 (1 / 120))) := by
    rw [NonlinearCoupling.isMidpointStepAt_iff, hdiff, havg, hvsrc,
      NonlinearCoupling.isNonlinearSolutionAt_iff, empty_vec_eq_zero Empty.elim]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [hAL_zero, add_zero, yRate, mulVec_zero, neg_zero]
      rw [show (bridgeRectifier sampleTransformer).ARᵀ *ᵥ (fun v : BridgeNode ↦ uFull v.1) =
          fun e : Fin 5 ↦ match e with | 0 => u2 - u4 | 1 => -u2 | 2 => -u2 | 3 => u2 - u4 | 4 => u4
        from hAR_u]
      ext v
      simp only [Pi.add_apply, Pi.zero_apply, bridgeRectifier_def,
        reducedIncidenceMatrix_mulVec_apply]
      rcases bridgeNode_cases v with rfl | rfl | rfl | rfl <;>
        simp [mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, branchIncidenceMatrix_apply,
          bridgeSrcR, bridgeDstR, bridgeSrcV, bridgeDstV, bridgeSrcM, bridgeDstM,
          bridgeResistorMap_def, iM, bridgeNode1, bridgeNode2, bridgeNode3, bridgeNode4] <;>
        linarith
    · ext e; exact isEmptyElim e
    · ext u; cases u
      simp only [Pi.neg_apply, neg_inj]
      change ((reducedIncidenceMatrix bridgeRefNodes bridgeSrcV bridgeDstV)ᵀ *ᵥ
        (fun v : BridgeNode ↦ uFull v.1)) () = 160
      rw [reducedIncidenceMatrix_transpose_mulVec_apply bridgeRefNodes bridgeSrcV bridgeDstV
        uFull href]
      change (160 : ℝ) - 0 = 160; ring
    · ext ⟨val, hlt⟩
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
      change -((reducedIncidenceMatrix bridgeRefNodes bridgeSrcM bridgeDstM)ᵀ *ᵥ
          (fun v : BridgeNode ↦ uFull v.1)) ⟨val, hlt⟩ +
        (sampleTransformer.Xᵀ *ᵥ a') ⟨val, hlt⟩ = 0
      rw [reducedIncidenceMatrix_transpose_mulVec_apply bridgeRefNodes bridgeSrcM bridgeDstM
        uFull href]
      interval_cases val
      · simp [sampleTransformer_def, bridgeSrcM, bridgeDstM, uFull, a']
      · simp [sampleTransformer_def, bridgeSrcM, bridgeDstM, uFull, a']; ring
    · ext ⟨val, hlt⟩
      interval_cases val <;>
        (simp [bridgeRectifier_def, sampleTransformer_def, mulVec, dotProduct,
          Fin.sum_univ_two, yRate, a', iM, τ]; ring)
  refine ⟨y1, hstep, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < τ * uFull 4; exact mul_pos hτ_pos hu4_pos
  · rw [hdiff, hAR_u]; exact hu4_pos
  · rw [MagneticDevice.energy_def, quadForm_def]
    have ha_ne : y1.a ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0; simp [y1, yRate, a', τ] at this
    have hpos := sampleTransformer_Kν_posDef.dotProduct_mulVec_pos ha_ne
    simp only [star_trivial] at hpos; linarith
  · rw [hdiff, hAR_u, bridgeRectifier_def, NonlinearCoupling.dissipation_def]
    have hv_ne : (fun e : Fin 5 ↦
        match e with | 0 => u2 - u4 | 1 => -u2 | 2 => -u2 | 3 => u2 - u4 | 4 => u4) ≠ 0 :=
      fun h0 ↦ by have := congrFun h0 4; simp at this; linarith
    simpa using bridgeResistorMap_strictMono_dotProduct (v := 0) hv_ne
  · exact bridgeRectifier_midpoint_power_balance sampleTransformer
      sampleTransformer_Kν_isSymm hτ_ne hstep

end Papers.arxiv_2404_15438
