module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Koto Omiloli, Satish
   Vedula, Olugbenga Moses Anubi, "Decentralized Droop-based Finite-Control-Set Model Predictive
   Control of Inverter-based Resources in Islanded AC Microgrid", arXiv:2407.07281,
   https://arxiv.org/abs/2407.07281. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07281.Prelims

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Decentralized Droop-based FCS-MPC: Section 4.1 Droop Control

This module formalizes Section 4.1 (Droop Control Development, equations `(7)`–`(13)`) of
`arXiv:2407.07281`: the exact nonlinear and small-angle linearized inductive transmission-line
power flow equations with rigorous truncation error bounds, the linear `Q - V` and `P - ω` droop
characteristics with monotonicity and difference identities, the instantaneous three-phase `dq`
active and reactive power bilinear forms and apparent-power norm identity, and steady-state
proportional active power and `d`-axis current sharing under frequency synchronization and regulated
`q`-axis voltage.

## Main declarations

* `exactInductiveActivePower`, `exactInductiveReactivePower`, `inductiveActivePower`,
  `inductiveReactivePower`, `abs_exactInductiveActivePower_sub_le`,
  `abs_exactInductiveReactivePower_sub_le`: exact AC power flow on a lossless inductive line,
  small-angle linearization, and rigorous cubic/quadratic error bounds.
* `droopVoltage`, `droopFrequency`, `droopVoltage_antitone`, `droopVoltage_strictAnti`,
  `droopFrequency_antitone`, `droopFrequency_strictAnti`, `droopVoltage_sub`,
  `droopFrequency_sub`: `Q - V` and `P - ω` droop laws, monotonicity, and deviation formulas.
* `activePower`, `reactivePower`, `activePower_eq`, `reactivePower_eq`,
  `activePower_sq_add_reactivePower_sq`, `abs_activePower_le`, `abs_reactivePower_le`:
  instantaneous `dq` active and reactive powers, coordinate expansions, bilinearity, and the
  apparent-power norm identity.
* `droop_mul_activePower_eq_of_freq_sync`, `activePower_eq_div_sum_inv`,
  `activePower_eq_div_sum_inv_of_freq_sync`, `activePower_div_eq_droop_ratio`,
  `activePower_div_eq_coord_ratio`, `activePower_dq_div_eq_droop_ratio`,
  `activePower_div_eq_dAxis_current_div`, `dAxis_current_div_eq_droop_ratio`,
  `dAxis_current_div_eq_droop_ratio_of_mul_eq`, `dAxis_current_div_eq_droop_ratio_of_freq_sync`,
  `activePower_eq_of_equal_droop`, `activePower_dq_eq_of_equal_droop`,
  `dAxis_current_eq_of_equal_droop`: steady-state proportional active power sharing and `d`-axis
  current sharing ratios under synchronized frequency and regulated `q`-axis voltage.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.07281`), Section IV-A
(lines 231–279):
* Small-angle inductive transmission-line power flow (equation `(7)`,
  lines 233–240): `exactInductiveActivePower`, `exactInductiveReactivePower`,
  `inductiveActivePower`, `inductiveReactivePower`, `abs_exactInductiveActivePower_sub_le`,
  `abs_exactInductiveReactivePower_sub_le`.
* Voltage and frequency droop equations (equation `(8)`, lines 244–248):
  `droopVoltage`, `droopFrequency`.
* Instantaneous `dq` active and reactive powers (equation `(9)`,
  lines 251–255): `activePower`, `reactivePower`, `activePower_eq`, `reactivePower_eq`,
  `activePower_sq_add_reactivePower_sq`.
* Proportional active power sharing and `d`-axis current ratios (equations `(10)`–`(13)`, Remark
  2 `\label{remark-2}`, lines 257–279):
  `droop_mul_activePower_eq_of_freq_sync`, `activePower_eq_div_sum_inv`,
  `activePower_div_eq_droop_ratio`, `dAxis_current_div_eq_droop_ratio`,
  `activePower_eq_of_equal_droop`, `dAxis_current_eq_of_equal_droop`.
-/

@[expose] public section

namespace Papers.arxiv_2407_07281

open scoped Matrix

/-! ### 1. Inductive transmission-line power flow -/

section InductiveLinePower

/-- Exact nonlinear active power transferred from inverter `i` (voltage magnitude `vi`) to
neighboring inverter `j` (voltage magnitude `vj`) across a lossless inductive line of reactance
`Xj` at phase-angle difference `δij`. -/
noncomputable def exactInductiveActivePower (vi vj Xj δij : ℝ) : ℝ :=
  (vi * vj / Xj) * Real.sin δij

/-- Definitional characterization of `Microgrid.exactInductiveActivePower`. -/
theorem exactInductiveActivePower_def :
    exactInductiveActivePower = fun vi vj Xj δij ↦ (vi * vj / Xj) * Real.sin δij :=
  rfl

/-- Evaluation formula for `Microgrid.exactInductiveActivePower`. -/
@[simp, grind =]
theorem exactInductiveActivePower_apply (vi vj Xj δij : ℝ) :
    exactInductiveActivePower vi vj Xj δij = (vi * vj / Xj) * Real.sin δij :=
  rfl

/-- Exact nonlinear reactive power transferred from inverter `i` (voltage magnitude `vi`) to
neighboring inverter `j` (voltage magnitude `vj`) across a lossless inductive line of reactance
`Xj` at phase-angle difference `δij`. -/
noncomputable def exactInductiveReactivePower (vi vj Xj δij : ℝ) : ℝ :=
  vj * ((vi * Real.cos δij - vj) / Xj)

/-- Definitional characterization of `Microgrid.exactInductiveReactivePower`. -/
theorem exactInductiveReactivePower_def :
    exactInductiveReactivePower =
      fun vi vj Xj δij ↦ vj * ((vi * Real.cos δij - vj) / Xj) :=
  rfl

/-- Evaluation formula for `Microgrid.exactInductiveReactivePower`. -/
@[simp, grind =]
theorem exactInductiveReactivePower_apply (vi vj Xj δij : ℝ) :
    exactInductiveReactivePower vi vj Xj δij = vj * ((vi * Real.cos δij - vj) / Xj) :=
  rfl

/-- Small-angle linearized inductive active power `(vi * vj / Xj) * δij`. -/
noncomputable def inductiveActivePower (vi vj Xj δij : ℝ) : ℝ :=
  (vi * vj / Xj) * δij

/-- Definitional characterization of `Microgrid.inductiveActivePower`. -/
theorem inductiveActivePower_def :
    inductiveActivePower = fun vi vj Xj δij ↦ (vi * vj / Xj) * δij :=
  rfl

/-- Evaluation formula for `Microgrid.inductiveActivePower`. -/
@[simp, grind =]
theorem inductiveActivePower_apply (vi vj Xj δij : ℝ) :
    inductiveActivePower vi vj Xj δij = (vi * vj / Xj) * δij :=
  rfl

/-- Small-angle linearized inductive reactive power `vj * ((vi - vj) / Xj)`. -/
noncomputable def inductiveReactivePower (vi vj Xj : ℝ) : ℝ :=
  vj * ((vi - vj) / Xj)

/-- Definitional characterization of `Microgrid.inductiveReactivePower`. -/
theorem inductiveReactivePower_def :
    inductiveReactivePower = fun vi vj Xj ↦ vj * ((vi - vj) / Xj) :=
  rfl

/-- Evaluation formula for `Microgrid.inductiveReactivePower`. -/
@[simp, grind =]
theorem inductiveReactivePower_apply (vi vj Xj : ℝ) :
    inductiveReactivePower vi vj Xj = vj * ((vi - vj) / Xj) :=
  rfl

/-- Exact inductive active power vanishes at zero phase-angle difference. -/
theorem exactInductiveActivePower_zero_angle (vi vj Xj : ℝ) :
    exactInductiveActivePower vi vj Xj 0 = 0 := by
  simp

/-- Linearized inductive active power vanishes at zero phase-angle difference. -/
theorem inductiveActivePower_zero_angle (vi vj Xj : ℝ) :
    inductiveActivePower vi vj Xj 0 = 0 := by
  simp

/-- At zero phase-angle difference, exact inductive reactive power equals the linearized form. -/
theorem exactInductiveReactivePower_zero_angle (vi vj Xj : ℝ) :
    exactInductiveReactivePower vi vj Xj 0 = inductiveReactivePower vi vj Xj := by
  simp

/-- Linearized inductive reactive power vanishes when `vi = vj`. -/
theorem inductiveReactivePower_self (v Xj : ℝ) : inductiveReactivePower v v Xj = 0 := by
  simp

/-- For nonzero receiving-end voltage `vj` and nonzero line reactance `Xj`, linearized inductive
reactive power vanishes if and only if `vi = vj`. -/
theorem inductiveReactivePower_eq_zero_iff {vi vj Xj : ℝ} (hvj : vj ≠ 0) (hXj : Xj ≠ 0) :
    inductiveReactivePower vi vj Xj = 0 ↔ vi = vj := by
  rw [inductiveReactivePower_apply, mul_eq_zero, div_eq_zero_iff, sub_eq_zero]
  simp [hvj, hXj]

/-- Small-angle error bound for inductive active power: for positive line reactance `Xj > 0`, the
difference between exact and linearized active power is at most
`(|vi| * |vj| / Xj) * (|δij| ^ 3 / 6)`. -/
theorem abs_exactInductiveActivePower_sub_le (vi vj : ℝ) {Xj : ℝ} (hXj : 0 < Xj) (δij : ℝ) :
    |exactInductiveActivePower vi vj Xj δij - inductiveActivePower vi vj Xj δij| ≤
      (|vi| * |vj| / Xj) * (|δij| ^ 3 / 6) := by
  have hdiff :
      exactInductiveActivePower vi vj Xj δij - inductiveActivePower vi vj Xj δij =
        (vi * vj / Xj) * (Real.sin δij - δij) := by
    rw [exactInductiveActivePower_apply, inductiveActivePower_apply]
    ring
  have hsin : |Real.sin δij - δij| ≤ |δij| ^ 3 / 6 := by
    rw [abs_sub_comm]
    exact Real.abs_sub_sin_le δij
  rw [hdiff, abs_mul, abs_div, abs_mul, abs_of_pos hXj]
  exact mul_le_mul_of_nonneg_left hsin (by positivity)

/-- Uniform small-angle active power approximation bound when `|δij| ≤ ε`. -/
theorem abs_exactInductiveActivePower_sub_le_of_abs_le (vi vj : ℝ) {Xj δij ε : ℝ}
    (hXj : 0 < Xj) (hδ : |δij| ≤ ε) :
    |exactInductiveActivePower vi vj Xj δij - inductiveActivePower vi vj Xj δij| ≤
      (|vi| * |vj| / Xj) * (ε ^ 3 / 6) := by
  refine (abs_exactInductiveActivePower_sub_le vi vj hXj δij).trans ?_
  have hpow : |δij| ^ 3 / 6 ≤ ε ^ 3 / 6 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hδ 3) (by norm_num)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Small-angle error bound for inductive reactive power: for positive line reactance `Xj > 0`, the
difference between exact and linearized reactive power is at most
`(|vi| * |vj| / Xj) * (δij ^ 2 / 2)`. -/
theorem abs_exactInductiveReactivePower_sub_le (vi vj : ℝ) {Xj : ℝ} (hXj : 0 < Xj) (δij : ℝ) :
    |exactInductiveReactivePower vi vj Xj δij - inductiveReactivePower vi vj Xj| ≤
      (|vi| * |vj| / Xj) * (δij ^ 2 / 2) := by
  have hdiff :
      exactInductiveReactivePower vi vj Xj δij - inductiveReactivePower vi vj Xj =
        -((vi * vj / Xj) * (1 - Real.cos δij)) := by
    rw [exactInductiveReactivePower_apply, inductiveReactivePower_apply]
    ring
  have hcos_nonneg : 0 ≤ 1 - Real.cos δij := sub_nonneg.mpr (Real.cos_le_one δij)
  have hcos_le : 1 - Real.cos δij ≤ δij ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := δij)]
  rw [hdiff, abs_neg, abs_mul, abs_div, abs_mul, abs_of_pos hXj, abs_of_nonneg hcos_nonneg]
  exact mul_le_mul_of_nonneg_left hcos_le (by positivity)

/-- Uniform small-angle reactive power approximation bound when `|δij| ≤ ε`. -/
theorem abs_exactInductiveReactivePower_sub_le_of_abs_le (vi vj : ℝ) {Xj δij ε : ℝ}
    (hXj : 0 < Xj) (hδ : |δij| ≤ ε) :
    |exactInductiveReactivePower vi vj Xj δij - inductiveReactivePower vi vj Xj| ≤
      (|vi| * |vj| / Xj) * (ε ^ 2 / 2) := by
  refine (abs_exactInductiveReactivePower_sub_le vi vj hXj δij).trans ?_
  have hsq : δij ^ 2 / 2 ≤ ε ^ 2 / 2 := by
    have h1 : |δij| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ 2
    rw [sq_abs] at h1
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

end InductiveLinePower

/-! ### 2. Voltage and frequency droop characteristics -/

section DroopLaws

/-- Reactive-power voltage droop characteristic `v_nom - n_q * Q`. -/
noncomputable def droopVoltage (vNom nq Q : ℝ) : ℝ :=
  vNom - nq * Q

/-- Definitional characterization of `Microgrid.droopVoltage`. -/
theorem droopVoltage_def : droopVoltage = fun vNom nq Q ↦ vNom - nq * Q :=
  rfl

/-- Evaluation formula for `Microgrid.droopVoltage`. -/
@[simp, grind =]
theorem droopVoltage_apply (vNom nq Q : ℝ) : droopVoltage vNom nq Q = vNom - nq * Q :=
  rfl

/-- Active-power frequency droop characteristic `ω_g - m_p * P`. -/
noncomputable def droopFrequency (ωg mp P : ℝ) : ℝ :=
  ωg - mp * P

/-- Definitional characterization of `Microgrid.droopFrequency`. -/
theorem droopFrequency_def : droopFrequency = fun ωg mp P ↦ ωg - mp * P :=
  rfl

/-- Evaluation formula for `Microgrid.droopFrequency`. -/
@[simp, grind =]
theorem droopFrequency_apply (ωg mp P : ℝ) : droopFrequency ωg mp P = ωg - mp * P :=
  rfl

/-- For nonnegative `Q - V` droop gain `nq ≥ 0`, `Microgrid.droopVoltage vNom nq` is
antitone in the reactive power `Q`. -/
theorem droopVoltage_antitone (vNom : ℝ) {nq : ℝ} (hnq : 0 ≤ nq) :
    Antitone (droopVoltage vNom nq) := by
  intro Q₁ Q₂ hQ
  rw [droopVoltage_apply, droopVoltage_apply]
  linarith [mul_le_mul_of_nonneg_left hQ hnq]

/-- For strictly positive `Q - V` droop gain `nq > 0`, `Microgrid.droopVoltage vNom nq` is
strictly antitone in the reactive power `Q`. -/
theorem droopVoltage_strictAnti (vNom : ℝ) {nq : ℝ} (hnq : 0 < nq) :
    StrictAnti (droopVoltage vNom nq) := by
  intro Q₁ Q₂ hQ
  rw [droopVoltage_apply, droopVoltage_apply]
  linarith [mul_lt_mul_of_pos_left hQ hnq]

/-- For nonnegative `P - ω` droop gain `mp ≥ 0`, `Microgrid.droopFrequency ωg mp` is
antitone in the active power `P`. -/
theorem droopFrequency_antitone (ωg : ℝ) {mp : ℝ} (hmp : 0 ≤ mp) :
    Antitone (droopFrequency ωg mp) := by
  intro P₁ P₂ hP
  rw [droopFrequency_apply, droopFrequency_apply]
  linarith [mul_le_mul_of_nonneg_left hP hmp]

/-- For strictly positive `P - ω` droop gain `mp > 0`, `Microgrid.droopFrequency ωg mp` is
strictly antitone in the active power `P`. -/
theorem droopFrequency_strictAnti (ωg : ℝ) {mp : ℝ} (hmp : 0 < mp) :
    StrictAnti (droopFrequency ωg mp) := by
  intro P₁ P₂ hP
  rw [droopFrequency_apply, droopFrequency_apply]
  linarith [mul_lt_mul_of_pos_left hP hmp]

/-- Difference formula for `Microgrid.droopVoltage` at two reactive power operating points. -/
theorem droopVoltage_sub (vNom nq Q₁ Q₂ : ℝ) :
    droopVoltage vNom nq Q₁ - droopVoltage vNom nq Q₂ = -nq * (Q₁ - Q₂) := by
  rw [droopVoltage_apply, droopVoltage_apply]
  ring

/-- Difference formula for `Microgrid.droopFrequency` at two active power operating points. -/
theorem droopFrequency_sub (ωg mp P₁ P₂ : ℝ) :
    droopFrequency ωg mp P₁ - droopFrequency ωg mp P₂ = -mp * (P₁ - P₂) := by
  rw [droopFrequency_apply, droopFrequency_apply]
  ring

/-- At zero reactive power, `Microgrid.droopVoltage` equals the nominal voltage `vNom`. -/
theorem droopVoltage_zero (vNom nq : ℝ) : droopVoltage vNom nq 0 = vNom := by
  simp

/-- At zero active power, `Microgrid.droopFrequency` equals the reference frequency `ωg`. -/
theorem droopFrequency_zero (ωg mp : ℝ) : droopFrequency ωg mp 0 = ωg := by
  simp

/-- Voltage deviation from nominal equals `nq * Q`. -/
theorem sub_droopVoltage (vNom nq Q : ℝ) : vNom - droopVoltage vNom nq Q = nq * Q := by
  rw [droopVoltage_apply]
  ring

/-- Frequency deviation from reference equals `mp * P`. -/
theorem sub_droopFrequency (ωg mp P : ℝ) : ωg - droopFrequency ωg mp P = mp * P := by
  rw [droopFrequency_apply]
  ring

end DroopLaws

/-! ### 3. Instantaneous `dq` active and reactive powers -/

section DqPowers

/-- Instantaneous three-phase `dq`-frame active power `(3 / 2) * (vᵀ i)` for voltage `v` and
current `i` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def activePower (v i : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 2 : ℝ) * (v.ofLp ⬝ᵥ i.ofLp)

/-- Definitional characterization of `Microgrid.activePower`. -/
theorem activePower_def :
    activePower = fun v i : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * (v.ofLp ⬝ᵥ i.ofLp) :=
  rfl

/-- Evaluation formula for `Microgrid.activePower`. -/
@[simp, grind =]
theorem activePower_apply (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower v i = (3 / 2 : ℝ) * (v.ofLp ⬝ᵥ i.ofLp) :=
  rfl

/-- Inner-product expression for `Microgrid.activePower`. -/
theorem activePower_eq_inner (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower v i = (3 / 2 : ℝ) * inner ℝ v i := by
  rw [activePower_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Coordinate formula `(3 / 2) * (v 0 * i 0 + v 1 * i 1)` for `Microgrid.activePower`. -/
theorem activePower_eq (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower v i = (3 / 2 : ℝ) * (v 0 * i 0 + v 1 * i 1) := by
  rw [activePower_apply, dotProduct, Fin.sum_univ_two]

/-- Symmetry of `Microgrid.activePower` in voltage and current. -/
theorem activePower_comm (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower v i = activePower i v := by
  rw [activePower_apply, activePower_apply, dotProduct_comm]

/-- Self-pairing `activePower v v` equals `(3 / 2) * ‖v‖ ^ 2`. -/
theorem activePower_self (v : EuclideanSpace ℝ (Fin 2)) :
    activePower v v = (3 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [activePower_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring

/-- Left vanishing of `Microgrid.activePower`. -/
theorem activePower_zero_left (i : EuclideanSpace ℝ (Fin 2)) : activePower 0 i = 0 := by
  simp

/-- Right vanishing of `Microgrid.activePower`. -/
theorem activePower_zero_right (v : EuclideanSpace ℝ (Fin 2)) : activePower v 0 = 0 := by
  simp

/-- Left negation of `Microgrid.activePower`. -/
theorem activePower_neg_left (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower (-v) i = -activePower v i := by
  rw [activePower_eq, activePower_eq]
  simp only [PiLp.neg_apply]
  ring

/-- Right negation of `Microgrid.activePower`. -/
theorem activePower_neg_right (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower v (-i) = -activePower v i := by
  rw [activePower_eq, activePower_eq]
  simp only [PiLp.neg_apply]
  ring

/-- Left additivity of `Microgrid.activePower`. -/
theorem activePower_add_left (v₁ v₂ i : EuclideanSpace ℝ (Fin 2)) :
    activePower (v₁ + v₂) i = activePower v₁ i + activePower v₂ i := by
  rw [activePower_eq, activePower_eq, activePower_eq]
  simp only [PiLp.add_apply]
  ring

/-- Right additivity of `Microgrid.activePower`. -/
theorem activePower_add_right (v i₁ i₂ : EuclideanSpace ℝ (Fin 2)) :
    activePower v (i₁ + i₂) = activePower v i₁ + activePower v i₂ := by
  rw [activePower_eq, activePower_eq, activePower_eq]
  simp only [PiLp.add_apply]
  ring

/-- Left subtraction linearity of `Microgrid.activePower`. -/
theorem activePower_sub_left (v₁ v₂ i : EuclideanSpace ℝ (Fin 2)) :
    activePower (v₁ - v₂) i = activePower v₁ i - activePower v₂ i := by
  rw [sub_eq_add_neg, activePower_add_left, activePower_neg_left, ← sub_eq_add_neg]

/-- Right subtraction linearity of `Microgrid.activePower`. -/
theorem activePower_sub_right (v i₁ i₂ : EuclideanSpace ℝ (Fin 2)) :
    activePower v (i₁ - i₂) = activePower v i₁ - activePower v i₂ := by
  rw [sub_eq_add_neg, activePower_add_right, activePower_neg_right, ← sub_eq_add_neg]

/-- Left scalar homogeneity of `Microgrid.activePower`. -/
theorem activePower_smul_left (c : ℝ) (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower (c • v) i = c * activePower v i := by
  rw [activePower_eq, activePower_eq]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Right scalar homogeneity of `Microgrid.activePower`. -/
theorem activePower_smul_right (c : ℝ) (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower v (c • i) = c * activePower v i := by
  rw [activePower_eq, activePower_eq]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Instantaneous three-phase `dq`-frame reactive power `(3 / 2) * (vᵀ J i)` for voltage `v` and
current `i` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reactivePower (v i : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 2 : ℝ) * (v.ofLp ⬝ᵥ (skewJ *ᵥ i.ofLp))

/-- Definitional characterization of `Microgrid.reactivePower`. -/
theorem reactivePower_def :
    reactivePower =
      fun v i : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * (v.ofLp ⬝ᵥ (skewJ *ᵥ i.ofLp)) :=
  rfl

/-- Evaluation formula for `Microgrid.reactivePower`. -/
@[simp, grind =]
theorem reactivePower_apply (v i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower v i = (3 / 2 : ℝ) * (v.ofLp ⬝ᵥ (skewJ *ᵥ i.ofLp)) :=
  rfl

/-- Coordinate formula `(3 / 2) * (v 0 * i 1 - v 1 * i 0)` for `Microgrid.reactivePower`. -/
theorem reactivePower_eq (v i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower v i = (3 / 2 : ℝ) * (v 0 * i 1 - v 1 * i 0) := by
  rw [reactivePower_apply, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, skewJ_apply]
  norm_num
  ring

/-- Antisymmetry of `Microgrid.reactivePower`. -/
theorem reactivePower_skew (v i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower i v = -reactivePower v i := by
  rw [reactivePower_eq, reactivePower_eq]
  ring

/-- Instantaneous reactive power vanishes when voltage and current vectors coincide. -/
theorem reactivePower_self (v : EuclideanSpace ℝ (Fin 2)) : reactivePower v v = 0 := by
  rw [reactivePower_apply, dotProduct_skewJ_mulVec_self, mul_zero]

/-- Left vanishing of `Microgrid.reactivePower`. -/
theorem reactivePower_zero_left (i : EuclideanSpace ℝ (Fin 2)) : reactivePower 0 i = 0 := by
  simp

/-- Right vanishing of `Microgrid.reactivePower`. -/
theorem reactivePower_zero_right (v : EuclideanSpace ℝ (Fin 2)) : reactivePower v 0 = 0 := by
  simp

/-- Left negation of `Microgrid.reactivePower`. -/
theorem reactivePower_neg_left (v i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower (-v) i = -reactivePower v i := by
  rw [reactivePower_eq, reactivePower_eq]
  simp only [PiLp.neg_apply]
  ring

/-- Right negation of `Microgrid.reactivePower`. -/
theorem reactivePower_neg_right (v i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower v (-i) = -reactivePower v i := by
  rw [reactivePower_eq, reactivePower_eq]
  simp only [PiLp.neg_apply]
  ring

/-- Left additivity of `Microgrid.reactivePower`. -/
theorem reactivePower_add_left (v₁ v₂ i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower (v₁ + v₂) i = reactivePower v₁ i + reactivePower v₂ i := by
  rw [reactivePower_eq, reactivePower_eq, reactivePower_eq]
  simp only [PiLp.add_apply]
  ring

/-- Right additivity of `Microgrid.reactivePower`. -/
theorem reactivePower_add_right (v i₁ i₂ : EuclideanSpace ℝ (Fin 2)) :
    reactivePower v (i₁ + i₂) = reactivePower v i₁ + reactivePower v i₂ := by
  rw [reactivePower_eq, reactivePower_eq, reactivePower_eq]
  simp only [PiLp.add_apply]
  ring

/-- Left subtraction linearity of `Microgrid.reactivePower`. -/
theorem reactivePower_sub_left (v₁ v₂ i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower (v₁ - v₂) i = reactivePower v₁ i - reactivePower v₂ i := by
  rw [sub_eq_add_neg, reactivePower_add_left, reactivePower_neg_left, ← sub_eq_add_neg]

/-- Right subtraction linearity of `Microgrid.reactivePower`. -/
theorem reactivePower_sub_right (v i₁ i₂ : EuclideanSpace ℝ (Fin 2)) :
    reactivePower v (i₁ - i₂) = reactivePower v i₁ - reactivePower v i₂ := by
  rw [sub_eq_add_neg, reactivePower_add_right, reactivePower_neg_right, ← sub_eq_add_neg]

/-- Left scalar homogeneity of `Microgrid.reactivePower`. -/
theorem reactivePower_smul_left (c : ℝ) (v i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower (c • v) i = c * reactivePower v i := by
  rw [reactivePower_eq, reactivePower_eq]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Right scalar homogeneity of `Microgrid.reactivePower`. -/
theorem reactivePower_smul_right (c : ℝ) (v i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower v (c • i) = c * reactivePower v i := by
  rw [reactivePower_eq, reactivePower_eq]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Apparent-power norm identity: `activePower v i ^ 2 + reactivePower v i ^ 2` equals
`(9 / 4) * ‖v‖ ^ 2 * ‖i‖ ^ 2`. -/
theorem activePower_sq_add_reactivePower_sq (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower v i ^ 2 + reactivePower v i ^ 2 = (9 / 4 : ℝ) * ‖v‖ ^ 2 * ‖i‖ ^ 2 := by
  rw [activePower_eq, reactivePower_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Apparent-power upper bound on instantaneous `dq` active power. -/
theorem abs_activePower_le (v i : EuclideanSpace ℝ (Fin 2)) :
    |activePower v i| ≤ (3 / 2 : ℝ) * ‖v‖ * ‖i‖ := by
  have hsq : |activePower v i| ^ 2 ≤ ((3 / 2 : ℝ) * ‖v‖ * ‖i‖) ^ 2 := by
    rw [sq_abs]
    have hid := activePower_sq_add_reactivePower_sq v i
    have hnonneg : 0 ≤ reactivePower v i ^ 2 := sq_nonneg _
    nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq

/-- Apparent-power upper bound on instantaneous `dq` reactive power. -/
theorem abs_reactivePower_le (v i : EuclideanSpace ℝ (Fin 2)) :
    |reactivePower v i| ≤ (3 / 2 : ℝ) * ‖v‖ * ‖i‖ := by
  have hsq : |reactivePower v i| ^ 2 ≤ ((3 / 2 : ℝ) * ‖v‖ * ‖i‖) ^ 2 := by
    rw [sq_abs]
    have hid := activePower_sq_add_reactivePower_sq v i
    have hnonneg : 0 ≤ activePower v i ^ 2 := sq_nonneg _
    nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq

end DqPowers

/-! ### 4. Proportional active power sharing and steady-state synchronization -/

section PowerSharing

/-- Under a common steady-state synchronized frequency (`droopFrequency ωg (mp i) (P i) =
droopFrequency ωg (mp j) (P j)`), the droop-weighted active powers `mp i * P i` and `mp j * P j`
are equal. -/
theorem droop_mul_activePower_eq_of_freq_sync {ι : Type*} (ωg : ℝ) (mp P : ι → ℝ) {i j : ι}
    (hsync : droopFrequency ωg (mp i) (P i) = droopFrequency ωg (mp j) (P j)) :
    mp i * P i = mp j * P j := by
  rw [droopFrequency_apply, droopFrequency_apply] at hsync
  linarith

/-- Proportional active power sharing formula across a finite nonempty collection of inverters:
if `∀ i, 0 < mp i`, `∀ i j, mp i * P i = mp j * P j`, and `∑ i, P i = Ptot`, then
`P i = (Ptot / mp i) / ∑ j, (1 / mp j)`. -/
theorem activePower_eq_div_sum_inv {ι : Type*} [Fintype ι] [Nonempty ι]
    {mp P : ι → ℝ} {Ptot : ℝ} (hmp : ∀ i, 0 < mp i)
    (hshare : ∀ i j, mp i * P i = mp j * P j) (hsum : ∑ i, P i = Ptot) (i : ι) :
    P i = (Ptot / mp i) / ∑ j, (1 / mp j) := by
  have hP : ∀ j, P j = (mp i * P i) * (1 / mp j) := by
    intro j
    have hmj : mp j ≠ 0 := (hmp j).ne'
    have heq : mp j * P j = mp i * P i := hshare j i
    field_simp [hmj]
    linarith
  have hPtot : Ptot = (mp i * P i) * ∑ j, (1 / mp j) := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hP j
  have hinv_pos : 0 < ∑ j, (1 / mp j) :=
    Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (hmp j)) Finset.univ_nonempty
  have hmi : mp i ≠ 0 := (hmp i).ne'
  have hsum_ne : ∑ j, (1 / mp j) ≠ 0 := hinv_pos.ne'
  rw [hPtot]
  field_simp [hmi, hsum_ne]

/-- Proportional active power sharing formula derived directly from steady-state frequency
synchronization `droopFrequency ωg (mp i) (P i) = droopFrequency ωg (mp j) (P j)`. -/
theorem activePower_eq_div_sum_inv_of_freq_sync {ι : Type*} [Fintype ι] [Nonempty ι]
    (ωg : ℝ) {mp P : ι → ℝ} {Ptot : ℝ} (hmp : ∀ i, 0 < mp i)
    (hsync : ∀ i j, droopFrequency ωg (mp i) (P i) = droopFrequency ωg (mp j) (P j))
    (hsum : ∑ i, P i = Ptot) (i : ι) :
    P i = (Ptot / mp i) / ∑ j, (1 / mp j) :=
  activePower_eq_div_sum_inv hmp
    (fun a b ↦ droop_mul_activePower_eq_of_freq_sync ωg mp P (hsync a b)) hsum i

/-- Active power ratio equals the inverse ratio of `P - ω` droop coefficients: if
`mp i * P i = mp j * P j` with `mp i ≠ 0` and `P j ≠ 0`, then `P i / P j = mp j / mp i`. -/
theorem activePower_div_eq_droop_ratio {ι : Type*} {mp P : ι → ℝ} {i j : ι}
    (hshare : mp i * P i = mp j * P j) (hmpi : mp i ≠ 0) (hPj : P j ≠ 0) :
    P i / P j = mp j / mp i := by
  rw [div_eq_div_iff hPj hmpi]
  linarith

/-- Coordinate expansion of the ratio of two instantaneous `dq` active powers, cancelling the
common `3 / 2` factor. -/
theorem activePower_div_eq_coord_ratio (vi ii vj ij : EuclideanSpace ℝ (Fin 2)) :
    activePower vi ii / activePower vj ij =
      (vi 0 * ii 0 + vi 1 * ii 1) / (vj 0 * ij 0 + vj 1 * ij 1) := by
  rw [activePower_eq, activePower_eq]
  exact mul_div_mul_left _ _ (by norm_num)

/-- Instantaneous `dq` active power ratio equals the inverse droop coefficient ratio under common
synchronized frequency `droopFrequency ωg (mp i) (activePower (v i) (iVec i)) =
droopFrequency ωg (mp j) (activePower (v j) (iVec j))`. -/
theorem activePower_dq_div_eq_droop_ratio {ι : Type*} (ωg : ℝ) (mp : ι → ℝ)
    (v iVec : ι → EuclideanSpace ℝ (Fin 2)) {i j : ι}
    (hsync : droopFrequency ωg (mp i) (activePower (v i) (iVec i)) =
      droopFrequency ωg (mp j) (activePower (v j) (iVec j)))
    (hmpi : mp i ≠ 0) (hPj : activePower (v j) (iVec j) ≠ 0) :
    activePower (v i) (iVec i) / activePower (v j) (iVec j) = mp j / mp i :=
  activePower_div_eq_droop_ratio (P := fun k ↦ activePower (v k) (iVec k))
    (droop_mul_activePower_eq_of_freq_sync ωg mp (fun k ↦ activePower (v k) (iVec k)) hsync)
    hmpi hPj

/-- Under regulated `q`-axis voltage (`v i 1 = 0`, `v j 1 = 0`) and equal nonzero `d`-axis
voltage (`v i 0 = v j 0`, `v j 0 ≠ 0`), the ratio of `dq` active powers simplifies to the ratio of
`d`-axis currents `iVec i 0 / iVec j 0`. -/
theorem activePower_div_eq_dAxis_current_div {ι : Type*}
    (v iVec : ι → EuclideanSpace ℝ (Fin 2)) {i j : ι}
    (hvi1 : v i 1 = 0) (hvj1 : v j 1 = 0) (hvd : v i 0 = v j 0) (hvj0 : v j 0 ≠ 0) :
    activePower (v i) (iVec i) / activePower (v j) (iVec j) = iVec i 0 / iVec j 0 := by
  rw [activePower_div_eq_coord_ratio, hvi1, hvj1, hvd]
  simp only [zero_mul, add_zero]
  exact mul_div_mul_left _ _ hvj0

/-- Under regulated `q`-axis voltage, equal nonzero `d`-axis voltage, and proportional active power
sharing `activePower (v i) (iVec i) / activePower (v j) (iVec j) = mp j / mp i`, the `d`-axis
currents share power inversely as the droop coefficients: `iVec i 0 / iVec j 0 = mp j / mp i`. -/
theorem dAxis_current_div_eq_droop_ratio {ι : Type*} (mp : ι → ℝ)
    (v iVec : ι → EuclideanSpace ℝ (Fin 2)) {i j : ι}
    (hvi1 : v i 1 = 0) (hvj1 : v j 1 = 0) (hvd : v i 0 = v j 0) (hvj0 : v j 0 ≠ 0)
    (hratio : activePower (v i) (iVec i) / activePower (v j) (iVec j) = mp j / mp i) :
    iVec i 0 / iVec j 0 = mp j / mp i := by
  rw [← activePower_div_eq_dAxis_current_div v iVec hvi1 hvj1 hvd hvj0, hratio]

/-- Under regulated `q`-axis voltage, equal nonzero `d`-axis voltage, equal droop-weighted active
powers `mp i * activePower (v i) (iVec i) = mp j * activePower (v j) (iVec j)`, and nonzero
`mp i` and `iVec j 0`, the `d`-axis current ratio equals `mp j / mp i`. -/
theorem dAxis_current_div_eq_droop_ratio_of_mul_eq {ι : Type*} (mp : ι → ℝ)
    (v iVec : ι → EuclideanSpace ℝ (Fin 2)) {i j : ι}
    (hshare : mp i * activePower (v i) (iVec i) = mp j * activePower (v j) (iVec j))
    (hvi1 : v i 1 = 0) (hvj1 : v j 1 = 0) (hvd : v i 0 = v j 0) (hvj0 : v j 0 ≠ 0)
    (hmpi : mp i ≠ 0) (hij0 : iVec j 0 ≠ 0) :
    iVec i 0 / iVec j 0 = mp j / mp i := by
  have hPj : activePower (v j) (iVec j) ≠ 0 := by
    rw [activePower_eq, hvj1, zero_mul, add_zero]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hvj0 hij0)
  have hratio : activePower (v i) (iVec i) / activePower (v j) (iVec j) = mp j / mp i :=
    activePower_div_eq_droop_ratio (P := fun k ↦ activePower (v k) (iVec k)) hshare hmpi hPj
  exact dAxis_current_div_eq_droop_ratio mp v iVec hvi1 hvj1 hvd hvj0 hratio

/-- End-to-end derivation of the `d`-axis current sharing ratio `iVec i 0 / iVec j 0 = mp j / mp i`
from steady-state frequency synchronization, regulated `q`-axis voltage, and equal nonzero
`d`-axis voltage. -/
theorem dAxis_current_div_eq_droop_ratio_of_freq_sync {ι : Type*} (ωg : ℝ) (mp : ι → ℝ)
    (v iVec : ι → EuclideanSpace ℝ (Fin 2)) {i j : ι}
    (hsync : droopFrequency ωg (mp i) (activePower (v i) (iVec i)) =
      droopFrequency ωg (mp j) (activePower (v j) (iVec j)))
    (hvi1 : v i 1 = 0) (hvj1 : v j 1 = 0) (hvd : v i 0 = v j 0) (hvj0 : v j 0 ≠ 0)
    (hmpi : mp i ≠ 0) (hij0 : iVec j 0 ≠ 0) :
    iVec i 0 / iVec j 0 = mp j / mp i :=
  dAxis_current_div_eq_droop_ratio_of_mul_eq mp v iVec
    (droop_mul_activePower_eq_of_freq_sync ωg mp (fun k ↦ activePower (v k) (iVec k)) hsync)
    hvi1 hvj1 hvd hvj0 hmpi hij0

/-- When all `n` inverters share an equal positive droop coefficient `mp i = m₀ > 0` and
satisfy `mp i * P i = mp j * P j`, the total active power `Ptot = ∑ i, P i` is divided equally:
`P i = Ptot / n`. -/
theorem activePower_eq_of_equal_droop {ι : Type*} [Fintype ι] {mp P : ι → ℝ} {m₀ Ptot : ℝ}
    {n : ℕ} (hm₀ : 0 < m₀) (hmp : ∀ i, mp i = m₀)
    (hshare : ∀ i j, mp i * P i = mp j * P j) (hsum : ∑ i, P i = Ptot)
    (hn : Fintype.card ι = n) (i : ι) :
    P i = Ptot / n := by
  have hP_eq : ∀ j, P j = P i := by
    intro j
    have hji := hshare j i
    rw [hmp j, hmp i] at hji
    exact mul_left_cancel₀ hm₀.ne' hji
  have hPtot : Ptot = (n : ℝ) * P i := by
    calc
      Ptot = ∑ j, P j := hsum.symm
      _ = ∑ _j : ι, P i := Finset.sum_congr rfl fun j _ ↦ hP_eq j
      _ = (Fintype.card ι : ℝ) * P i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (n : ℝ) * P i := by rw [hn]
  have hcard_pos : 0 < n := by
    rw [← hn]
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [hPtot, mul_div_cancel_left₀ _ hn_ne]

/-- Equal active power division `activePower (v i) (iVec i) = Ptot / n` under steady-state
frequency synchronization with equal positive droop coefficients `mp i = m₀ > 0`. -/
theorem activePower_dq_eq_of_equal_droop {ι : Type*} [Fintype ι] (ωg : ℝ) {mp : ι → ℝ}
    {m₀ Ptot : ℝ} {n : ℕ} (v iVec : ι → EuclideanSpace ℝ (Fin 2))
    (hm₀ : 0 < m₀) (hmp : ∀ i, mp i = m₀)
    (hsync : ∀ i j, droopFrequency ωg (mp i) (activePower (v i) (iVec i)) =
      droopFrequency ωg (mp j) (activePower (v j) (iVec j)))
    (hsum : ∑ i, activePower (v i) (iVec i) = Ptot) (hn : Fintype.card ι = n) (i : ι) :
    activePower (v i) (iVec i) = Ptot / n :=
  activePower_eq_of_equal_droop hm₀ hmp
    (fun a b ↦ droop_mul_activePower_eq_of_freq_sync ωg mp (fun k ↦ activePower (v k) (iVec k))
      (hsync a b))
    hsum hn i

/-- Under equal positive droop coefficients `mp i = m₀ > 0`, steady-state frequency
synchronization, regulated `q`-axis voltage, and equal nonzero `d`-axis voltage, the `d`-axis
currents are equal: `iVec i 0 = iVec j 0`. -/
theorem dAxis_current_eq_of_equal_droop {ι : Type*} (ωg : ℝ) {mp : ι → ℝ} {m₀ : ℝ}
    (v iVec : ι → EuclideanSpace ℝ (Fin 2)) {i j : ι}
    (hm₀ : 0 < m₀) (hmp : ∀ k, mp k = m₀)
    (hsync : droopFrequency ωg (mp i) (activePower (v i) (iVec i)) =
      droopFrequency ωg (mp j) (activePower (v j) (iVec j)))
    (hvi1 : v i 1 = 0) (hvj1 : v j 1 = 0) (hvd : v i 0 = v j 0) (hvj0 : v j 0 ≠ 0) :
    iVec i 0 = iVec j 0 := by
  have hmul :=
    droop_mul_activePower_eq_of_freq_sync ωg mp (fun k ↦ activePower (v k) (iVec k)) hsync
  rw [hmp i, hmp j] at hmul
  have hPeq : activePower (v i) (iVec i) = activePower (v j) (iVec j) :=
    mul_left_cancel₀ hm₀.ne' hmul
  rw [activePower_eq, activePower_eq, hvi1, hvj1, hvd] at hPeq
  simp only [zero_mul, add_zero] at hPeq
  exact mul_left_cancel₀ hvj0 (mul_left_cancel₀ (by norm_num : (3 / 2 : ℝ) ≠ 0) hPeq)

end PowerSharing

end Papers.arxiv_2407_07281
