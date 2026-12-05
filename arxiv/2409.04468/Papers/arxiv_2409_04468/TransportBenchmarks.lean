module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Buzhardt, Phanindra Tallapragada,
   "Controlled fluid transport by the collective motion of microrotors", arXiv:2409.04468,
   https://arxiv.org/abs/2409.04468. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Controlled fluid transport by the collective motion of microrotors
- Authors: Jake Buzhardt, Phanindra Tallapragada
- Source: arXiv:2409.04468 (v1), https://arxiv.org/abs/2409.04468
- Copyright © 2024 Jake Buzhardt and Phanindra Tallapragada, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  preprint; nothing herein implies endorsement by the original authors.
-/

public import Papers.arxiv_2409_04468.DifferentialDynamicProgramming
public import Papers.arxiv_2409_04468.LagrangianTransport
public import Papers.arxiv_2409_04468.RotletDynamics

/-!
# Controlled Microrotor Density-Transport Benchmarks

This module unifies the singularity fluid dynamics, Gaussian Hermite generalized polynomial chaos
(gPC) surrogates, Lagrangian transport diagnostics, and differential dynamic programming (DDP)
theory on the concrete fluid-particle density-steering benchmarks in Sections 4 and 6 of Jake
Buzhardt and Phanindra Tallapragada, *Controlled fluid transport by the collective motion of
microrotors*, `arXiv:2409.04468v1`, under standard Lean axioms:

1. **Benchmark geometry, initial Gaussian distribution, and four-rotor symmetry**: initial mean
   `Dynamics.benchmarkInitMean` (`(1, 1)`), variance `Dynamics.benchmarkInitVar` (`0.025`), target
   mean `Dynamics.benchmarkTargetMean` (`(-1, -1)`), target moments
   `Dynamics.benchmarkTargetMoments` (`[-1, -1, 0, 0]`), timestep `Dynamics.benchmarkDt` (`0.01`),
   torque scale `Dynamics.torqueWeightScaleAlpha` (`1 / 3`), and rotor circle
   `Dynamics.initialRotorCircle` of radius `Dynamics.benchmarkRotorRadius` (`0.2`). Proves exact
   radius, strict separation `2 < ‖x_{R,k} - (1, 1)‖`, pairwise rotor distinctness for all `n_r`,
   explicit `n_r = 4` coordinates, diagonal swap `Dynamics.fourRotorDiagSwap` (`0 ↔ 1` and `2 ↔ 3`
   under the counterclockwise numbering from right of `(-1, -1)` in Fig. 3), reflection
   equivariance, purely diagonal flow velocity along `y = x`, and planar Stokes PDE satisfaction.
2. **Velocity- and torque-control cost weights**: diagonal stage, terminal, and control weight
   matrices `Dynamics.velStageWeight`, `Dynamics.velTerminalWeight`, `Dynamics.velControlWeight`,
   `Dynamics.torqueStageWeight`, `Dynamics.torqueTerminalWeight`, and
   `Dynamics.torqueControlWeight`, symmetry and strict positive definiteness for all `n_r` and
   `α ≠ 0` (including `α = 1 / 3`), and control-norm evaluation via `Dynamics.velControlPack`.
3. **Coupled gPC microrotor surrogate dynamics and Bellman optimality**: degree-`3` planar Hermite
   initialization `Dynamics.benchmarkInitParticleGPC` (`10` modes) and zero-variance target state
   `Dynamics.targetParticleGPC`, coupled forward-Euler steps `Dynamics.velControlledGPCEulerStep`
   and `Dynamics.torqueControlledGPCEulerStep` combining `GPCBasis.galerkinRHS` of `rotletsVelField`
   with `velControlledRHS` and `torqueControlledRHS`, finite-horizon costs
   `Dynamics.velControlHorizonCost` and `Dynamics.torqueControlHorizonCost`, Bellman value functions
   `Dynamics.velControlBellmanValue` and `Dynamics.torqueControlBellmanValue`, nonnegativity,
   Bellman lower bounds, exact zero cost at target, single-rotor stationarity (`n_r = 1`), and
   convex DDP control-Hessian positive definiteness.
4. **End-to-end intended-domain joint non-vacuity**:
   `Dynamics.exists_intendedDomain_fourRotor_transport_benchmark` certifies all components together
   on `n_r = 4`, including area-preserving planar FTLE nonnegativity (`Dynamics.ftleOfJacobian`)
   and Appendix A.1 zero-target Hessian agreement vs. gradient failure.

## Main declarations

- `Dynamics.benchmarkInitMean`, `Dynamics.benchmarkTargetMean`, `Dynamics.benchmarkInitVar`,
  `Dynamics.benchmarkRotorRadius`, `Dynamics.benchmarkDt`, `Dynamics.benchmarkTargetMoments`,
  `Dynamics.torqueWeightScaleAlpha`, `Dynamics.initialRotorCircle`
- `Dynamics.norm_initialRotorCircle_sub_target`,
  `Dynamics.two_lt_norm_initialRotorCircle_sub_initMean`,
  `Dynamics.benchmarkInitMean_ne_initialRotorCircle`, `Dynamics.pairwise_ne_initialRotorCircle`,
  `Dynamics.initialRotorCircle_four_zero`, `Dynamics.initialRotorCircle_four_one`,
  `Dynamics.initialRotorCircle_four_two`, `Dynamics.initialRotorCircle_four_three`
- `Dynamics.fourRotorDiagSwap`, `Dynamics.initialRotorCircle_four_diagSwap`,
  `Dynamics.rotletsVelField_fourRotor_diagSwap_equivariant`,
  `Dynamics.rotletsVelField_fourRotor_diag_eq_and_stokes`,
  `Dynamics.rotletsVelField_initialRotorCircle_four_diag_eq_and_stokes`
- `Dynamics.velStageWeight`, `Dynamics.velTerminalWeight`, `Dynamics.velControlWeight`,
  `Dynamics.torqueStageWeight`, `Dynamics.torqueTerminalWeight`, `Dynamics.torqueControlWeight`,
  `Dynamics.velStageWeight_posDef`, `Dynamics.velTerminalWeight_posDef`,
  `Dynamics.velControlWeight_posDef`, `Dynamics.torqueStageWeight_posDef`,
  `Dynamics.torqueTerminalWeight_posDef`, `Dynamics.torqueControlWeight_posDef`,
  `Dynamics.torqueControlWeight_alpha_third_posDef`, `Dynamics.velControlPack`,
  `Dynamics.velControlUnpack`, `Dynamics.dotProduct_velControlWeight_velControlPack`
- `Dynamics.benchmarkInitParticleGPC`, `Dynamics.targetParticleGPC`,
  `Dynamics.planarGPCMomentMap_benchmarkInitParticleGPC`,
  `Dynamics.planarGPCMomentMap_targetParticleGPC`, `Dynamics.momentStageLoss_benchmarkInit_pos`,
  `Dynamics.momentLoss_targetParticleGPC_eq_zero`
- `Dynamics.CoupledRotorGPCState`, `Dynamics.coupledMomentMap`,
  `Dynamics.velControlledGPCEulerStep`, `Dynamics.torqueControlledGPCEulerStep`,
  `Dynamics.velControlHorizonCost`, `Dynamics.torqueControlHorizonCost`,
  `Dynamics.velControlBellmanValue`, `Dynamics.torqueControlBellmanValue`,
  `Dynamics.velControlBellmanValue_nonneg`, `Dynamics.velControlBellmanValue_zero_le_horizonCost`,
  `Dynamics.torqueControlBellmanValue_nonneg`,
  `Dynamics.torqueControlBellmanValue_zero_le_horizonCost`,
  `Dynamics.ddpQuu_zero_Fuu_posDef`, `Dynamics.exists_intendedDomain_fourRotor_transport_benchmark`

## Source correspondence

- `main.tex`:
  - `\label{sec:movingrotors}` (lines 402–458, Fig. 3 line 477): benchmark geometry, initial
    Gaussian, `n_r = 4` diagonal reflection symmetry, and Section 4 weights (Eqs. 17a–17c).
  - `\label{sec:torquecontrol}` (lines 577–631): Section 6 weights (Eqs. 23a–23c), scale
    `α = 1 / 3`, and single-rotor stationarity (`n_r = 1`).
  - `\label{sec:rotlet_models}`, `\label{eq:lXX}`: end-to-end
    integration in `Dynamics.exists_intendedDomain_fourRotor_transport_benchmark`.

## Formalization Notes

On the Section 4 and 6 benchmarks with zero target variances (`benchmarkTargetMoments = ![-1, -1, 0,
0]`), the printed expression in Appendix A.1 agrees identically with the exact
state Hessian (`Dynamics.secondPartial_momentStageLoss_benchmarkTargetMoments_eq`), whereas the
printed expression in `\label{eq:lX}` evaluates to `0.004 ≠ 0` at `Dynamics.targetParticleGPC`
(`Dynamics.printedDiagLossGradX_targetParticleGPC_ne`).
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_04468

open PaperLib.Dynamics

/-! ### 1. Benchmark Geometry, Initial Distribution, and Four-Rotor Symmetry -/

section BenchmarkGeometry

/-- Initial fluid-particle distribution mean `[1, 1]ᵀ` in Sections 4 and 6. -/
noncomputable def benchmarkInitMean : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
/-- Definitional formula for `benchmarkInitMean`. -/
theorem benchmarkInitMean_def : benchmarkInitMean = !₂[(1 : ℝ), 1] := rfl
/-- Coordinate evaluation of `benchmarkInitMean`. -/
@[simp, grind =] theorem benchmarkInitMean_apply (i : Fin 2) : benchmarkInitMean i = 1 := by
  fin_cases i <;> rfl

/-- Target fluid-particle distribution mean `(-1, -1)` in Sections 4 and 6. -/
noncomputable def benchmarkTargetMean : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
/-- Definitional formula for `benchmarkTargetMean`. -/
theorem benchmarkTargetMean_def : benchmarkTargetMean = !₂[(-1 : ℝ), -1] := rfl
/-- Coordinate evaluation of `benchmarkTargetMean`. -/
@[simp, grind =] theorem benchmarkTargetMean_apply (i : Fin 2) : benchmarkTargetMean i = -1 := by
  fin_cases i <;> rfl

/-- Isotropic initial variance `0.025 = 1 / 40` of `\mathcal{N}([1, 1], 0.025 I_2)`. -/
def benchmarkInitVar : ℝ := 0.025
/-- Definitional formula for `benchmarkInitVar`. -/
theorem benchmarkInitVar_def : benchmarkInitVar = 0.025 := rfl

/-- Initial rotor circle radius `0.2 = 1 / 5` centered at `benchmarkTargetMean`. -/
def benchmarkRotorRadius : ℝ := 0.2
/-- Definitional formula for `benchmarkRotorRadius`. -/
theorem benchmarkRotorRadius_def : benchmarkRotorRadius = 0.2 := rfl

/-- Discrete-time integration and cost-scaling step `Δt = 0.01 = 1 / 100`. -/
def benchmarkDt : ℝ := 0.01
/-- Definitional formula for `benchmarkDt`. -/
theorem benchmarkDt_def : benchmarkDt = 0.01 := rfl

/-- Target moment vector `y_{\mathrm{ref}} = [-1, -1, 0, 0]ᵀ`. -/
def benchmarkTargetMoments : Fin 4 → ℝ := ![-1, -1, 0, 0]
/-- Definitional formula for `benchmarkTargetMoments`. -/
theorem benchmarkTargetMoments_def : benchmarkTargetMoments = ![-1, -1, 0, 0] := rfl

/-- Torque-control effort scaling factor `α = 1 / 3` from Section 6 (Eq. 23c, line 593). -/
noncomputable def torqueWeightScaleAlpha : ℝ := 1 / 3
/-- Definitional formula for `torqueWeightScaleAlpha`. -/
theorem torqueWeightScaleAlpha_def : torqueWeightScaleAlpha = 1 / 3 := rfl

/-- Initial rotor placement evenly distributed counterclockwise along the circle of radius
`0.2` centered at `(-1, -1)`, starting directly right of the target at `k = 0`. -/
noncomputable def initialRotorCircle (nr : ℕ) (k : Fin nr) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-1 + benchmarkRotorRadius * Real.cos (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)),
    -1 + benchmarkRotorRadius * Real.sin (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ))]

/-- Definitional formula for `initialRotorCircle`. -/
theorem initialRotorCircle_def (nr : ℕ) (k : Fin nr) :
    initialRotorCircle nr k =
      !₂[-1 + benchmarkRotorRadius * Real.cos (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)),
        -1 + benchmarkRotorRadius * Real.sin (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ))] := rfl

private lemma euclid2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma euclid2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Every rotor in `initialRotorCircle nr` lies at exact Euclidean distance `benchmarkRotorRadius`
(`= 0.2`) from `benchmarkTargetMean = (-1, -1)`. -/
theorem norm_initialRotorCircle_sub_target (nr : ℕ) (k : Fin nr) :
    ‖initialRotorCircle nr k - benchmarkTargetMean‖ = benchmarkRotorRadius := by
  have hsq : ‖initialRotorCircle nr k - benchmarkTargetMean‖ ^ 2 = benchmarkRotorRadius ^ 2 := by
    rw [euclid2_norm_sq, initialRotorCircle_def, benchmarkTargetMean_def]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : -1 + benchmarkRotorRadius * Real.cos (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)) - -1 =
        benchmarkRotorRadius * Real.cos (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)) := by ring
    have h1 : -1 + benchmarkRotorRadius * Real.sin (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)) - -1 =
        benchmarkRotorRadius * Real.sin (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)) := by ring
    rw [h0, h1]
    calc
      (benchmarkRotorRadius * Real.cos (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ))) ^ 2 +
          (benchmarkRotorRadius * Real.sin (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ))) ^ 2
        = benchmarkRotorRadius ^ 2 *
            (Real.cos (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)) ^ 2 +
              Real.sin (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)) ^ 2) := by ring
      _ = benchmarkRotorRadius ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hr : 0 ≤ benchmarkRotorRadius := by norm_num [benchmarkRotorRadius_def]
  nlinarith [norm_nonneg (initialRotorCircle nr k - benchmarkTargetMean)]

/-- Strict separation `2 < ‖initialRotorCircle nr k - benchmarkInitMean‖` from `(1, 1)`. -/
theorem two_lt_norm_initialRotorCircle_sub_initMean (nr : ℕ) (k : Fin nr) :
    2 < ‖initialRotorCircle nr k - benchmarkInitMean‖ := by
  have hdiff_sq : ‖benchmarkInitMean - benchmarkTargetMean‖ ^ 2 = 8 := by
    rw [euclid2_norm_sq, benchmarkInitMean_def, benchmarkTargetMean_def]; norm_num
  have hdiff_gt : (22 / 10 : ℝ) < ‖benchmarkInitMean - benchmarkTargetMean‖ := by
    nlinarith [norm_nonneg (benchmarkInitMean - benchmarkTargetMean)]
  have htri : ‖benchmarkInitMean - benchmarkTargetMean‖ -
      ‖initialRotorCircle nr k - benchmarkTargetMean‖ ≤
      ‖(benchmarkInitMean - benchmarkTargetMean) -
        (initialRotorCircle nr k - benchmarkTargetMean)‖ :=
    norm_sub_norm_le _ _
  have hsub_eq : (benchmarkInitMean - benchmarkTargetMean) -
      (initialRotorCircle nr k - benchmarkTargetMean) =
      benchmarkInitMean - initialRotorCircle nr k := by abel
  rw [hsub_eq, norm_sub_rev benchmarkInitMean (initialRotorCircle nr k),
    norm_initialRotorCircle_sub_target, benchmarkRotorRadius_def] at htri
  linarith

/-- The initial fluid-particle mean `(1, 1)` never coincides with any initial rotor. -/
theorem benchmarkInitMean_ne_initialRotorCircle (nr : ℕ) (k : Fin nr) :
    benchmarkInitMean ≠ initialRotorCircle nr k := by
  intro heq
  have hlt := two_lt_norm_initialRotorCircle_sub_initMean nr k
  rw [← heq, sub_self, norm_zero] at hlt
  linarith

private lemma circle_angle_inj_aux {nr a b : ℕ} (ha : a < b) (hb : b < nr)
    (hcos : Real.cos (2 * Real.pi * (a : ℝ) / (nr : ℝ)) =
      Real.cos (2 * Real.pi * (b : ℝ) / (nr : ℝ)))
    (hsin : Real.sin (2 * Real.pi * (a : ℝ) / (nr : ℝ)) =
      Real.sin (2 * Real.pi * (b : ℝ) / (nr : ℝ))) : False := by
  set θa := 2 * Real.pi * (a : ℝ) / (nr : ℝ)
  set θb := 2 * Real.pi * (b : ℝ) / (nr : ℝ)
  set δ := θb - θa
  have hnr_pos : (0 : ℝ) < (nr : ℝ) := Nat.cast_pos.mpr (lt_trans (Nat.zero_le a |>.trans_lt ha) hb)
  have hdiff_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr ha)
  have hdiff_lt : (b : ℝ) - (a : ℝ) < (nr : ℝ) := by
    have hb_lt : (b : ℝ) < (nr : ℝ) := Nat.cast_lt.mpr hb
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    linarith
  have hδ_eq : δ = 2 * Real.pi * ((b : ℝ) - (a : ℝ)) / (nr : ℝ) := by dsimp only [δ, θb, θa]; ring
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]; exact div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hdiff_pos) hnr_pos
  have hδ_lt : δ < 2 * Real.pi := by rw [hδ_eq, div_lt_iff₀ hnr_pos]; nlinarith [Real.pi_pos]
  have hcos_one : Real.cos δ = 1 := by
    dsimp only [δ]; rw [Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hcos_lt : Real.cos δ < 1 := by
    by_cases hle : δ ≤ Real.pi
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hδ_pos.le, hle⟩ hδ_pos
    · have hgt : Real.pi < δ := lt_of_not_ge hle
      rw [← Real.cos_two_pi_sub, ← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨by linarith, by linarith⟩ (by linarith)
  linarith

/-- Pairwise distinctness of the `n_r` initial rotor positions on `initialRotorCircle nr`. -/
theorem pairwise_ne_initialRotorCircle (nr : ℕ) :
    Pairwise fun j k : Fin nr ↦ initialRotorCircle nr j ≠ initialRotorCircle nr k := by
  intro j k hjk heq
  have hr_ne : benchmarkRotorRadius ≠ 0 := by norm_num [benchmarkRotorRadius_def]
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  simp only [initialRotorCircle_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hcos := mul_left_cancel₀ hr_ne (by linarith :
    benchmarkRotorRadius * Real.cos (2 * Real.pi * (j.1 : ℝ) / (nr : ℝ)) =
      benchmarkRotorRadius * Real.cos (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)))
  have hsin := mul_left_cancel₀ hr_ne (by linarith :
    benchmarkRotorRadius * Real.sin (2 * Real.pi * (j.1 : ℝ) / (nr : ℝ)) =
      benchmarkRotorRadius * Real.sin (2 * Real.pi * (k.1 : ℝ) / (nr : ℝ)))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · exact circle_angle_inj_aux hlt k.2 hcos hsin
  · exact circle_angle_inj_aux hgt j.2 hcos.symm hsin.symm

/-- Explicit coordinates of rotor `0` in `initialRotorCircle 4`: `!₂[-0.8, -1]`. -/
@[simp, grind =] theorem initialRotorCircle_four_zero :
    initialRotorCircle 4 0 = !₂[-0.8, -1] := by
  rw [initialRotorCircle_def, benchmarkRotorRadius_def]
  refine euclid2_ext ?_ ?_ <;> norm_num

/-- Explicit coordinates of rotor `1` in `initialRotorCircle 4`: `!₂[-1, -0.8]`. -/
@[simp, grind =] theorem initialRotorCircle_four_one :
    initialRotorCircle 4 1 = !₂[-1, -0.8] := by
  rw [initialRotorCircle_def, benchmarkRotorRadius_def]
  have hθ : (2 * Real.pi * ((1 : Fin 4).1 : ℝ) / (4 : ℝ)) = Real.pi / 2 := by norm_num; ring
  refine euclid2_ext ?_ ?_
  · change -1 + (0.2 : ℝ) * Real.cos (2 * Real.pi * ((1 : Fin 4).1 : ℝ) / (4 : ℝ)) = -1
    rw [hθ, Real.cos_pi_div_two]; norm_num
  · change -1 + (0.2 : ℝ) * Real.sin (2 * Real.pi * ((1 : Fin 4).1 : ℝ) / (4 : ℝ)) = -0.8
    rw [hθ, Real.sin_pi_div_two]; norm_num

/-- Explicit coordinates of rotor `2` in `initialRotorCircle 4`: `!₂[-1.2, -1]`. -/
@[simp, grind =] theorem initialRotorCircle_four_two :
    initialRotorCircle 4 2 = !₂[-1.2, -1] := by
  rw [initialRotorCircle_def, benchmarkRotorRadius_def]
  have hθ : (2 * Real.pi * ((2 : Fin 4).1 : ℝ) / (4 : ℝ)) = Real.pi := by norm_num; ring
  refine euclid2_ext ?_ ?_
  · change -1 + (0.2 : ℝ) * Real.cos (2 * Real.pi * ((2 : Fin 4).1 : ℝ) / (4 : ℝ)) = -1.2
    rw [hθ, Real.cos_pi]; norm_num
  · change -1 + (0.2 : ℝ) * Real.sin (2 * Real.pi * ((2 : Fin 4).1 : ℝ) / (4 : ℝ)) = -1
    rw [hθ, Real.sin_pi]; norm_num

/-- Explicit coordinates of rotor `3` in `initialRotorCircle 4`: `!₂[-1, -1.2]`. -/
@[simp, grind =] theorem initialRotorCircle_four_three :
    initialRotorCircle 4 3 = !₂[-1, -1.2] := by
  rw [initialRotorCircle_def, benchmarkRotorRadius_def]
  have hθ : (2 * Real.pi * ((3 : Fin 4).1 : ℝ) / (4 : ℝ)) = Real.pi + Real.pi / 2 := by
    norm_num; ring
  refine euclid2_ext ?_ ?_
  · change -1 + (0.2 : ℝ) * Real.cos (2 * Real.pi * ((3 : Fin 4).1 : ℝ) / (4 : ℝ)) = -1
    rw [hθ, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]; norm_num
  · change -1 + (0.2 : ℝ) * Real.sin (2 * Real.pi * ((3 : Fin 4).1 : ℝ) / (4 : ℝ)) = -1.2
    rw [hθ, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_two]; norm_num

/-- Involution on `Fin 4` swapping the symmetric rotor pairs `0 ↔ 1` and `2 ↔ 3` across `y = x`.
-/
def fourRotorDiagSwap : Equiv.Perm (Fin 4) where
  toFun := ![1, 0, 3, 2]
  invFun := ![1, 0, 3, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `fourRotorDiagSwap` maps `0` to `1`. -/
@[simp, grind =] theorem fourRotorDiagSwap_zero : fourRotorDiagSwap 0 = 1 := rfl
/-- `fourRotorDiagSwap` maps `1` to `0`. -/
@[simp, grind =] theorem fourRotorDiagSwap_one : fourRotorDiagSwap 1 = 0 := rfl
/-- `fourRotorDiagSwap` maps `2` to `3`. -/
@[simp, grind =] theorem fourRotorDiagSwap_two : fourRotorDiagSwap 2 = 3 := rfl
/-- `fourRotorDiagSwap` maps `3` to `2`. -/
@[simp, grind =] theorem fourRotorDiagSwap_three : fourRotorDiagSwap 3 = 2 := rfl
/-- `fourRotorDiagSwap` is an involution on `Fin 4`. -/
@[simp, grind =] theorem fourRotorDiagSwap_invol (k : Fin 4) :
    fourRotorDiagSwap (fourRotorDiagSwap k) = k := by fin_cases k <;> rfl

/-- The initial four-rotor circle `initialRotorCircle 4` is symmetric across `y = x` under
`fourRotorDiagSwap` and `planarCoordSwap`. -/
theorem initialRotorCircle_four_diagSwap (k : Fin 4) :
    initialRotorCircle 4 (fourRotorDiagSwap k) = planarCoordSwap (initialRotorCircle 4 k) := by
  fin_cases k <;> simp [planarCoordSwap_def]

private noncomputable def diagUnitVec : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]

private lemma norm_diagUnitVec : ‖diagUnitVec‖ = 1 := by
  have hsq : ‖diagUnitVec‖ ^ 2 = 1 := by
    rw [euclid2_norm_sq, diagUnitVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg diagUnitVec]

private lemma planarLineRefl_diagUnitVec (v : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl diagUnitVec v = planarCoordSwap v := by
  rw [planarLineRefl_def, planarCoordSwap_def, PiLp.inner_apply, Fin.sum_univ_two]
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine euclid2_ext ?_ ?_ <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagUnitVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  · field_simp; rw [hsqrt2]; ring
  · field_simp; rw [hsqrt2]; ring

private lemma diag_smul_diagUnitVec (s : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) + (s * Real.sqrt 2) • diagUnitVec = !₂[s, s] := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine euclid2_ext ?_ ?_ <;> simp [diagUnitVec, hsqrt_ne]

private lemma fourRotor_diag_refl_hyps {γ : Fin 4 → ℝ}
    {xR : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hxR : ∀ k, xR (fourRotorDiagSwap k) = planarCoordSwap (xR k))
    (hγ01 : γ 1 = -γ 0) (hγ23 : γ 2 = -γ 3) :
    (∀ k, xR (fourRotorDiagSwap k) - 0 = planarLineRefl diagUnitVec (xR k - 0)) ∧
      (∀ k, γ (fourRotorDiagSwap k) = -γ k) := by
  refine ⟨fun k ↦ by rw [sub_zero, sub_zero, planarLineRefl_diagUnitVec, hxR k], fun k ↦ ?_⟩
  fin_cases k <;> simp [hγ01, hγ23]

/-- Reflection equivariance of the four-rotor velocity field across `y = x` for any
`planarCoordSwap`-symmetric rotor positions and antisymmetric strengths `γ 1 = -γ 0`,
`γ 2 = -γ 3`. -/
theorem rotletsVelField_fourRotor_diagSwap_equivariant {γ : Fin 4 → ℝ}
    {xR : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hxR : ∀ k, xR (fourRotorDiagSwap k) = planarCoordSwap (xR k))
    (hγ01 : γ 1 = -γ 0) (hγ23 : γ 2 = -γ 3) (y : EuclideanSpace ℝ (Fin 2)) :
    rotletsVelField γ xR (planarCoordSwap y) = planarCoordSwap (rotletsVelField γ xR y) := by
  obtain ⟨hxR', hγ'⟩ := fourRotor_diag_refl_hyps hxR hγ01 hγ23
  simpa only [zero_add, planarLineRefl_diagUnitVec] using
    rotletsVelField_planarLineRefl norm_diagUnitVec fourRotorDiagSwap hxR' hγ' y

/-- For any `planarCoordSwap`-symmetric four-rotor positions and antisymmetric torque profile
`γ 1 = -γ 0`, `γ 2 = -γ 3`, at every point `!₂[s, s]` along `y = x` away from the rotors, the
induced flow velocity is purely diagonal (`u_0 = u_1`) and solves the planar Stokes equations. -/
theorem rotletsVelField_fourRotor_diag_eq_and_stokes (μ : ℝ) {γ : Fin 4 → ℝ}
    {xR : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hxR : ∀ k, xR (fourRotorDiagSwap k) = planarCoordSwap (xR k))
    (hγ01 : γ 1 = -γ 0) (hγ23 : γ 2 = -γ 3) {s : ℝ} (hs : ∀ k, !₂[s, s] ≠ xR k) :
    (rotletsVelField γ xR !₂[s, s]) 0 = (rotletsVelField γ xR !₂[s, s]) 1 ∧
      SatisfiesPlanarStokesAt μ (fun _ ↦ 0) (rotletsVelField γ xR) !₂[s, s] := by
  obtain ⟨hxR', hγ'⟩ := fourRotor_diag_refl_hyps hxR hγ01 hγ23
  have hin := inner_rotletPerp_rotletsVelField_axis_eq_zero norm_diagUnitVec fourRotorDiagSwap
    hxR' hγ' (s * Real.sqrt 2)
  rw [diag_smul_diagUnitVec, PiLp.inner_apply, Fin.sum_univ_two] at hin
  simp only [rotletPerp_apply_zero, rotletPerp_apply_one, diagUnitVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at hin
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (rotletsVelField γ xR !₂[s, s]) 0 = (rotletsVelField γ xR !₂[s, s]) 1 := by
    have hmul := congrArg (fun t ↦ t * Real.sqrt 2) hin
    field_simp at hmul
    linarith
  exact ⟨heq, rotletsVelField_satisfiesPlanarStokesAt μ 0 γ hs⟩

/-- No point on the diagonal `y = x` coincides with any rotor in `initialRotorCircle 4`. -/
theorem diag_point_ne_initialRotorCircle_four (s : ℝ) (k : Fin 4) :
    !₂[s, s] ≠ initialRotorCircle 4 k := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  fin_cases k <;> simp at h0 h1 <;> linarith

/-- Specialization of `rotletsVelField_fourRotor_diag_eq_and_stokes` to `initialRotorCircle 4`
across the entire diagonal `y = x`. -/
theorem rotletsVelField_initialRotorCircle_four_diag_eq_and_stokes (μ : ℝ) {γ : Fin 4 → ℝ}
    (hγ01 : γ 1 = -γ 0) (hγ23 : γ 2 = -γ 3) (s : ℝ) :
    (rotletsVelField γ (initialRotorCircle 4) !₂[s, s]) 0 =
        (rotletsVelField γ (initialRotorCircle 4) !₂[s, s]) 1 ∧
      SatisfiesPlanarStokesAt μ (fun _ ↦ 0) (rotletsVelField γ (initialRotorCircle 4))
        !₂[s, s] :=
  rotletsVelField_fourRotor_diag_eq_and_stokes μ initialRotorCircle_four_diagSwap hγ01 hγ23
    (diag_point_ne_initialRotorCircle_four s)

end BenchmarkGeometry

/-! ### 2. Section 4 and Section 6 Weight Matrices and Positive Definiteness -/

section WeightMatrices

private lemma isSymm_diagonal_real {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal d).IsSymm :=
  Matrix.diagonal_transpose d

private lemma posDef_diagonal_of_pos {n : Type*} [Finite n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef := by
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  · simp only [star_trivial, dotProduct, mulVec_diagonal]
    obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    have hterm_pos : 0 < x i₀ * (d i₀ * x i₀) := by
      have : x i₀ * (d i₀ * x i₀) = d i₀ * x i₀ ^ 2 := by ring
      rw [this]; exact mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)
    have hterm_nn : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ x i * (d i * x i) := fun i _ ↦ by
      have : x i * (d i * x i) = d i * x i ^ 2 := by ring
      rw [this]; exact mul_nonneg (hd i).le (sq_nonneg _)
    exact Finset.sum_pos' hterm_nn ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩

/-- In-horizon moment error weight `S = \mathrm{diag}([0.1, 0.1, 0.1, 0.1]) \Delta t` (Eq. 17a). -/
def velStageWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun _ ↦ 0.1 * benchmarkDt)
/-- Definitional formula for `velStageWeight`. -/
theorem velStageWeight_def : velStageWeight = Matrix.diagonal (fun _ ↦ 0.1 * benchmarkDt) := rfl

/-- Terminal moment error weight `S_H = \mathrm{diag}([1000, 1000, 1000, 1000]) \Delta t`
(Eq. 17b). -/
def velTerminalWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun _ ↦ 1000 * benchmarkDt)
/-- Definitional formula for `velTerminalWeight`. -/
theorem velTerminalWeight_def :
    velTerminalWeight = Matrix.diagonal (fun _ ↦ 1000 * benchmarkDt) := rfl

/-- Velocity-control effort weight `R` of size `3 n_r` (Eq. 17c). -/
def velControlWeight (nr : ℕ) : Matrix (Fin (3 * nr)) (Fin (3 * nr)) ℝ :=
  Matrix.diagonal (fun idx ↦ (if idx.1 < nr then (1 : ℝ) else 0.1) * benchmarkDt)
/-- Definitional formula for `velControlWeight`. -/
theorem velControlWeight_def (nr : ℕ) :
    velControlWeight nr =
      Matrix.diagonal (fun idx ↦ (if idx.1 < nr then (1 : ℝ) else 0.1) * benchmarkDt) := rfl

/-- In-horizon moment error weight `S = \mathrm{diag}([0.1, 0.1, 0.1, 0.1]) \Delta t` (Eq. 23a). -/
def torqueStageWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun _ ↦ 0.1 * benchmarkDt)
/-- Definitional formula for `torqueStageWeight`. -/
theorem torqueStageWeight_def :
    torqueStageWeight = Matrix.diagonal (fun _ ↦ 0.1 * benchmarkDt) := rfl

/-- Terminal moment error weight `S_H = \mathrm{diag}([500, 500, 500, 500]) \Delta t` (Eq. 23b).
-/
def torqueTerminalWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun _ ↦ 500 * benchmarkDt)
/-- Definitional formula for `torqueTerminalWeight`. -/
theorem torqueTerminalWeight_def :
    torqueTerminalWeight = Matrix.diagonal (fun _ ↦ 500 * benchmarkDt) := rfl

/-- Torque-control effort weight `R = \mathrm{diag}([1,\dots,1]) \alpha^2 \Delta t` of size `n_r`
(Eq. 23c). -/
def torqueControlWeight (nr : ℕ) (α : ℝ) : Matrix (Fin nr) (Fin nr) ℝ :=
  Matrix.diagonal (fun _ ↦ α ^ 2 * benchmarkDt)
/-- Definitional formula for `torqueControlWeight`. -/
theorem torqueControlWeight_def (nr : ℕ) (α : ℝ) :
    torqueControlWeight nr α = Matrix.diagonal (fun _ ↦ α ^ 2 * benchmarkDt) := rfl

/-- `velStageWeight` is symmetric. -/
theorem velStageWeight_isSymm : velStageWeight.IsSymm := isSymm_diagonal_real _
/-- `velStageWeight` is strictly positive definite. -/
theorem velStageWeight_posDef : velStageWeight.PosDef :=
  posDef_diagonal_of_pos fun _ ↦ by norm_num [benchmarkDt_def]

/-- `velTerminalWeight` is symmetric. -/
theorem velTerminalWeight_isSymm : velTerminalWeight.IsSymm := isSymm_diagonal_real _
/-- `velTerminalWeight` is strictly positive definite. -/
theorem velTerminalWeight_posDef : velTerminalWeight.PosDef :=
  posDef_diagonal_of_pos fun _ ↦ by norm_num [benchmarkDt_def]

/-- `velControlWeight nr` is symmetric for every `nr : ℕ`. -/
theorem velControlWeight_isSymm (nr : ℕ) : (velControlWeight nr).IsSymm := isSymm_diagonal_real _
/-- `velControlWeight nr` is strictly positive definite for every `nr : ℕ`. -/
theorem velControlWeight_posDef (nr : ℕ) : (velControlWeight nr).PosDef :=
  posDef_diagonal_of_pos fun idx ↦ by split_ifs <;> norm_num [benchmarkDt_def]

/-- `torqueStageWeight` is symmetric. -/
theorem torqueStageWeight_isSymm : torqueStageWeight.IsSymm := isSymm_diagonal_real _
/-- `torqueStageWeight` is strictly positive definite. -/
theorem torqueStageWeight_posDef : torqueStageWeight.PosDef :=
  posDef_diagonal_of_pos fun _ ↦ by norm_num [benchmarkDt_def]

/-- `torqueTerminalWeight` is symmetric. -/
theorem torqueTerminalWeight_isSymm : torqueTerminalWeight.IsSymm := isSymm_diagonal_real _
/-- `torqueTerminalWeight` is strictly positive definite. -/
theorem torqueTerminalWeight_posDef : torqueTerminalWeight.PosDef :=
  posDef_diagonal_of_pos fun _ ↦ by norm_num [benchmarkDt_def]

/-- `torqueControlWeight nr α` is symmetric for all `nr : ℕ` and `α : ℝ`. -/
theorem torqueControlWeight_isSymm (nr : ℕ) (α : ℝ) : (torqueControlWeight nr α).IsSymm :=
  isSymm_diagonal_real _
/-- `torqueControlWeight nr α` is strictly positive definite whenever `α ≠ 0`. -/
theorem torqueControlWeight_posDef (nr : ℕ) {α : ℝ} (hα : α ≠ 0) :
    (torqueControlWeight nr α).PosDef :=
  posDef_diagonal_of_pos fun _ ↦
    mul_pos (sq_pos_of_ne_zero hα) (by norm_num [benchmarkDt_def])

/-- At `α = torqueWeightScaleAlpha = 1 / 3`, `torqueControlWeight nr torqueWeightScaleAlpha` is
strictly positive definite for every `nr : ℕ`. -/
theorem torqueControlWeight_alpha_third_posDef (nr : ℕ) :
    (torqueControlWeight nr torqueWeightScaleAlpha).PosDef :=
  torqueControlWeight_posDef nr (by norm_num [torqueWeightScaleAlpha_def])

/-- For every `nr : ℕ` and `α : ℝ`, `torqueControlWeight nr α` is positive semidefinite. -/
theorem torqueControlWeight_posSemidef (nr : ℕ) (α : ℝ) :
    (torqueControlWeight nr α).PosSemidef := by
  by_cases hα : α = 0
  · subst hα
    have hzero : torqueControlWeight nr 0 = 0 := by ext i j; simp [torqueControlWeight_def]
    rw [hzero]
    exact Matrix.PosSemidef.zero
  · exact (torqueControlWeight_posDef nr hα).posSemidef

/-- Packs `(γ, v) : VelControl nr` into `Fin (3 * nr) → ℝ`. -/
def velControlPack {nr : ℕ} (u : VelControl nr) (idx : Fin (3 * nr)) : ℝ :=
  if h1 : idx.1 < nr then u.1 ⟨idx.1, h1⟩
  else if h2 : idx.1 < 2 * nr then (u.2 ⟨idx.1 - nr, by omega⟩) 0
  else (u.2 ⟨idx.1 - 2 * nr, by omega⟩) 1

/-- Definitional formula for `velControlPack`. -/
theorem velControlPack_def {nr : ℕ} (u : VelControl nr) (idx : Fin (3 * nr)) :
    velControlPack u idx =
      if h1 : idx.1 < nr then u.1 ⟨idx.1, h1⟩
      else if h2 : idx.1 < 2 * nr then (u.2 ⟨idx.1 - nr, by omega⟩) 0
      else (u.2 ⟨idx.1 - 2 * nr, by omega⟩) 1 := rfl

/-- Unpacks `v : Fin (3 * nr) → ℝ` into `VelControl nr`. -/
noncomputable def velControlUnpack {nr : ℕ} (v : Fin (3 * nr) → ℝ) : VelControl nr :=
  (fun i ↦ v ⟨i.1, by omega⟩,
   fun i ↦ !₂[v ⟨nr + i.1, by omega⟩, v ⟨2 * nr + i.1, by omega⟩])

/-- Definitional formula for `velControlUnpack`. -/
theorem velControlUnpack_def {nr : ℕ} (v : Fin (3 * nr) → ℝ) :
    velControlUnpack v =
      (fun i ↦ v ⟨i.1, by omega⟩,
       fun i ↦ !₂[v ⟨nr + i.1, by omega⟩, v ⟨2 * nr + i.1, by omega⟩]) := rfl

/-- `velControlPack` maps `0 : VelControl nr` to `0`. -/
@[simp, grind =] theorem velControlPack_zero {nr : ℕ} : velControlPack (0 : VelControl nr) = 0 := by
  ext idx; simp [velControlPack_def]

/-- `velControlUnpack` maps `0 : Fin (3 * nr) → ℝ` to `0`. -/
@[simp, grind =] theorem velControlUnpack_zero {nr : ℕ} :
    velControlUnpack (0 : Fin (3 * nr) → ℝ) = 0 := by
  refine Prod.ext (funext fun _ ↦ rfl) (funext fun i ↦ euclid2_ext ?_ ?_) <;>
    simp [velControlUnpack_def]

/-- Left inverse `velControlUnpack (velControlPack u) = u`. -/
@[simp, grind =] theorem velControlUnpack_velControlPack {nr : ℕ} (u : VelControl nr) :
    velControlUnpack (velControlPack u) = u := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ euclid2_ext ?_ ?_)
  · simp [velControlUnpack_def, velControlPack_def]
  · have h1 : ¬ nr + i.1 < nr := by omega
    have h2 : nr + i.1 < 2 * nr := by omega
    simp [velControlUnpack_def, velControlPack_def, h2]
  · have h1 : ¬ 2 * nr + i.1 < nr := by omega
    have h2 : ¬ 2 * nr + i.1 < 2 * nr := by omega
    simp [velControlUnpack_def, velControlPack_def, h1]

/-- Right inverse `velControlPack (velControlUnpack v) = v`. -/
@[simp, grind =] theorem velControlPack_velControlUnpack {nr : ℕ} (v : Fin (3 * nr) → ℝ) :
    velControlPack (velControlUnpack v) = v := by
  ext idx
  rw [velControlPack_def, velControlUnpack_def]
  split_ifs with h1 h2
  · simp
  · have heq : nr + (idx.1 - nr) = idx.1 := by omega
    simp [heq]
  · have heq : 2 * nr + (idx.1 - 2 * nr) = idx.1 := by omega
    simp [heq]

private def velIdxEquiv (nr : ℕ) : Fin 3 × Fin nr ≃ Fin (3 * nr) where
  toFun p := ⟨p.1.1 * nr + p.2.1, by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    have hle : a ≤ 2 := by omega
    have hmul : a * nr ≤ 2 * nr := Nat.mul_le_mul_right nr hle
    dsimp; omega⟩
  invFun idx :=
    if h1 : idx.1 < nr then (0, ⟨idx.1, h1⟩)
    else if h2 : idx.1 < 2 * nr then (1, ⟨idx.1 - nr, by omega⟩)
    else (2, ⟨idx.1 - 2 * nr, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    dsimp only
    interval_cases a
    · simp [hb]
    · have h1 : ¬ nr + b < nr := by omega
      have h2 : nr + b < 2 * nr := by omega
      simp [h1, h2]
    · have h1 : ¬ 2 * nr + b < nr := by omega
      have h2 : ¬ 2 * nr + b < 2 * nr := by omega
      simp [h1, h2]
  right_inv idx := by
    dsimp only
    split_ifs <;> exact Fin.ext (by dsimp; omega)

/-- Exact quadratic control penalty evaluation under `velControlWeight nr`:
`uᵀ R u = (∑ i, γ_i² + 0.1 ∑ i, ‖v_i‖²) Δt`. -/
theorem dotProduct_velControlWeight_velControlPack {nr : ℕ} (u : VelControl nr) :
    dotProduct (velControlPack u) (velControlWeight nr *ᵥ velControlPack u) =
      (∑ i : Fin nr, u.1 i ^ 2 + 0.1 * ∑ i : Fin nr, ‖u.2 i‖ ^ 2) * benchmarkDt := by
  rw [dotProduct, velControlWeight_def]
  simp only [mulVec_diagonal]
  rw [← Equiv.sum_comp (velIdxEquiv nr), Fintype.sum_prod_type, Fin.sum_univ_three]
  have hv0 : ∀ i : Fin nr, (velIdxEquiv nr (0, i)).1 = i.1 := fun i ↦ by simp [velIdxEquiv]
  have hv1 : ∀ i : Fin nr, (velIdxEquiv nr (1, i)).1 = nr + i.1 := fun i ↦ by simp [velIdxEquiv]
  have hv2 : ∀ i : Fin nr, (velIdxEquiv nr (2, i)).1 = 2 * nr + i.1 := fun i ↦ by
    simp [velIdxEquiv]
  have hs0 : ∑ i : Fin nr, velControlPack u (velIdxEquiv nr (0, i)) *
      ((if (velIdxEquiv nr (0, i)).1 < nr then (1 : ℝ) else 0.1) * benchmarkDt *
        velControlPack u (velIdxEquiv nr (0, i))) =
      ∑ i : Fin nr, u.1 i ^ 2 * benchmarkDt :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [velControlPack_def, hv0]
      split_ifs <;> try (exfalso; omega)
      have hi : (⟨i.1, by omega⟩ : Fin nr) = i := Fin.ext rfl
      rw [hi]; ring
  have hs1 : ∑ i : Fin nr, velControlPack u (velIdxEquiv nr (1, i)) *
      ((if (velIdxEquiv nr (1, i)).1 < nr then (1 : ℝ) else 0.1) * benchmarkDt *
        velControlPack u (velIdxEquiv nr (1, i))) =
      ∑ i : Fin nr, (0.1 * (u.2 i 0) ^ 2) * benchmarkDt :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [velControlPack_def, hv1]
      split_ifs <;> try (exfalso; omega)
      have hi : (⟨nr + i.1 - nr, by omega⟩ : Fin nr) = i := Fin.ext (by dsimp; omega)
      rw [hi]; ring
  have hs2 : ∑ i : Fin nr, velControlPack u (velIdxEquiv nr (2, i)) *
      ((if (velIdxEquiv nr (2, i)).1 < nr then (1 : ℝ) else 0.1) * benchmarkDt *
        velControlPack u (velIdxEquiv nr (2, i))) =
      ∑ i : Fin nr, (0.1 * (u.2 i 1) ^ 2) * benchmarkDt :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [velControlPack_def, hv2]
      split_ifs <;> try (exfalso; omega)
      have hi : (⟨2 * nr + i.1 - 2 * nr, by omega⟩ : Fin nr) = i := Fin.ext (by dsimp; omega)
      rw [hi]; ring
  rw [hs0, hs1, hs2]
  have hnorm_sum : ∑ i : Fin nr, ‖u.2 i‖ ^ 2 =
      (∑ i : Fin nr, (u.2 i 0) ^ 2) + (∑ i : Fin nr, (u.2 i 1) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ euclid2_norm_sq _
  rw [hnorm_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  ring

end WeightMatrices

/-! ### 3. Coupled gPC Microrotor Surrogate Dynamics and Bellman Optimality -/

section CoupledSurrogateAndBellman

/-- Exact `10`-mode cardinality of `BoundedMultiIndex 2 3`. -/
theorem card_boundedMultiIndex_two_three :
    Fintype.card (BoundedMultiIndex 2 3) = 10 := by
  rw [card_boundedMultiIndex]; decide

/-- Degree-`3` bivariate Gaussian Hermite gPC coefficient matrix encoding
`\mathcal{N}([1, 1], 0.025 I_2)`. -/
noncomputable def benchmarkInitParticleGPC : Fin 2 → BoundedMultiIndex 2 3 → ℝ :=
  isotropicGaussianStateCoeffs (d := 2) (r := 3) (Nat.le_add_left 1 2)
    (fun _ ↦ 1) (Real.sqrt benchmarkInitVar)

/-- Definitional formula for `benchmarkInitParticleGPC`. -/
theorem benchmarkInitParticleGPC_def :
    benchmarkInitParticleGPC =
      isotropicGaussianStateCoeffs (d := 2) (r := 3) (Nat.le_add_left 1 2)
        (fun _ ↦ 1) (Real.sqrt benchmarkInitVar) := rfl

/-- Zero-variance degree-`3` Gaussian Hermite gPC coefficient matrix at `(-1, -1)`. -/
noncomputable def targetParticleGPC : Fin 2 → BoundedMultiIndex 2 3 → ℝ :=
  isotropicGaussianStateCoeffs (d := 2) (r := 3) (Nat.le_add_left 1 2) ![-1, -1] 0

/-- Definitional formula for `targetParticleGPC`. -/
theorem targetParticleGPC_def :
    targetParticleGPC =
      isotropicGaussianStateCoeffs (d := 2) (r := 3) (Nat.le_add_left 1 2) ![-1, -1] 0 := rfl

/-- Exact moment evaluation of `benchmarkInitParticleGPC`: `![1, 1, 0.025, 0.025]`. -/
theorem planarGPCMomentMap_benchmarkInitParticleGPC :
    planarGPCMomentMap (gaussianHermiteGPCBasis 2 3) (Function.uncurry benchmarkInitParticleGPC) =
      ![1, 1, benchmarkInitVar, benchmarkInitVar] := by
  rw [planarGPCMomentMap_def, benchmarkInitParticleGPC_def, Function.curry_uncurry,
    mean_isotropicGaussianStateCoeffs, cov_isotropicGaussianStateCoeffs,
    Real.sq_sqrt (by norm_num [benchmarkInitVar_def])]
  ext k; fin_cases k <;> simp

/-- Exact moment evaluation of `targetParticleGPC`: `benchmarkTargetMoments = ![-1, -1, 0, 0]`. -/
theorem planarGPCMomentMap_targetParticleGPC :
    planarGPCMomentMap (gaussianHermiteGPCBasis 2 3) (Function.uncurry targetParticleGPC) =
      benchmarkTargetMoments := by
  rw [planarGPCMomentMap_def, targetParticleGPC_def, benchmarkTargetMoments_def,
    Function.curry_uncurry, mean_isotropicGaussianStateCoeffs, cov_isotropicGaussianStateCoeffs]
  ext k; fin_cases k <;> simp

/-- At `benchmarkInitParticleGPC` and zero control, the Section 4 stage loss is strictly positive.
-/
theorem momentStageLoss_benchmarkInit_pos (nr : ℕ) :
    0 < momentStageLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3)) benchmarkTargetMoments
      velStageWeight (velControlWeight nr) (Function.uncurry benchmarkInitParticleGPC) 0 := by
  rw [momentStageLoss_zero_control]
  refine lt_of_le_of_ne (momentTerminalLoss_nonneg velStageWeight_posDef.posSemidef _) ?_
  intro h0
  have heq := (momentTerminalLoss_eq_zero_iff velStageWeight_posDef _).mp h0.symm
  rw [planarGPCMomentMap_benchmarkInitParticleGPC, benchmarkTargetMoments_def] at heq
  have h0' := congrFun heq 0
  norm_num at h0'

/-- At `targetParticleGPC` and zero control, both stage and terminal moment losses vanish under
Section 4 and Section 6 weight matrices. -/
theorem momentLoss_targetParticleGPC_eq_zero (nr : ℕ) (α : ℝ) :
    momentStageLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3)) benchmarkTargetMoments
        velStageWeight (velControlWeight nr) (Function.uncurry targetParticleGPC) 0 = 0 ∧
      momentTerminalLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3)) benchmarkTargetMoments
        velTerminalWeight (Function.uncurry targetParticleGPC) = 0 ∧
      momentStageLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3)) benchmarkTargetMoments
        torqueStageWeight (torqueControlWeight nr α) (Function.uncurry targetParticleGPC) 0 = 0 ∧
      momentTerminalLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3)) benchmarkTargetMoments
        torqueTerminalWeight (Function.uncurry targetParticleGPC) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [momentStageLoss_zero_control]
    exact (momentTerminalLoss_eq_zero_iff velStageWeight_posDef _).mpr
      planarGPCMomentMap_targetParticleGPC
  · exact (momentTerminalLoss_eq_zero_iff velTerminalWeight_posDef _).mpr
      planarGPCMomentMap_targetParticleGPC
  · rw [momentStageLoss_zero_control]
    exact (momentTerminalLoss_eq_zero_iff torqueStageWeight_posDef _).mpr
      planarGPCMomentMap_targetParticleGPC
  · exact (momentTerminalLoss_eq_zero_iff torqueTerminalWeight_posDef _).mpr
      planarGPCMomentMap_targetParticleGPC

/-- Coupled particle-rotor state `(X_p, x_R)` pairing the fluid particle gPC coefficient matrix
`X_p : Fin 2 → κ → ℝ` with deterministic rotor positions `x_R : Fin nr → ℝ²`. -/
abbrev CoupledRotorGPCState (κ : Type*) (nr : ℕ) :=
  (Fin 2 → κ → ℝ) × (Fin nr → EuclideanSpace ℝ (Fin 2))

/-- Four-component moment readout `[\mu_1, \mu_2, \sigma_{11}, \sigma_{22}]^T` on
`CoupledRotorGPCState κ nr`. -/
noncomputable def coupledMomentMap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ)
    (state : CoupledRotorGPCState κ nr) : Fin 4 → ℝ :=
  planarGPCMomentMap B (Function.uncurry state.1)

/-- Definitional formula for `coupledMomentMap`. -/
theorem coupledMomentMap_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ)
    (state : CoupledRotorGPCState κ nr) :
    coupledMomentMap B nr state = planarGPCMomentMap B (Function.uncurry state.1) := rfl

/-- Forward-Euler step for velocity-controlled microrotor gPC dynamics combining `B.galerkinRHS`
with `velControlledRHS`. -/
noncomputable def velControlledGPCEulerStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ nr) (u : VelControl nr) : CoupledRotorGPCState κ nr :=
  (fun i k ↦ state.1 i k +
    Δt * B.galerkinRHS
      (fun x (p : VelControl nr × (Fin nr → EuclideanSpace ℝ (Fin 2))) _ _ m ↦
        (velControlledRHS (WithLp.toLp 2 x, p.2) p.1).1 m)
      (fun _ : Empty ↦ 0) state.1 (u, state.2) 0 i k,
   fun j ↦ state.2 j + Δt • (velControlledRHS (0, state.2) u).2 j)

/-- Definitional formula for `velControlledGPCEulerStep`. -/
theorem velControlledGPCEulerStep_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ nr) (u : VelControl nr) :
    velControlledGPCEulerStep B nr Δt state u =
      (fun i k ↦ state.1 i k +
        Δt * B.galerkinRHS
          (fun x (p : VelControl nr × (Fin nr → EuclideanSpace ℝ (Fin 2))) _ _ m ↦
            (velControlledRHS (WithLp.toLp 2 x, p.2) p.1).1 m)
          (fun _ : Empty ↦ 0) state.1 (u, state.2) 0 i k,
       fun j ↦ state.2 j + Δt • (velControlledRHS (0, state.2) u).2 j) := rfl

/-- Explicit `rotletsVelField` form of `velControlledGPCEulerStep`. -/
theorem velControlledGPCEulerStep_eq_rotletsVelField {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ nr) (u : VelControl nr) :
    velControlledGPCEulerStep B nr Δt state u =
      (fun i k ↦ state.1 i k +
        Δt * B.galerkinRHS
          (fun x (p : (Fin nr → ℝ) × (Fin nr → EuclideanSpace ℝ (Fin 2))) _ _ m ↦
            rotletsVelField p.1 p.2 (WithLp.toLp 2 x) m)
          (fun _ : Empty ↦ 0) state.1 (u.1, state.2) 0 i k,
       fun j ↦ state.2 j + Δt • u.2 j) := by
  rw [velControlledGPCEulerStep_def]
  simp only [velControlledRHS_fst, velControlledRHS_snd]
  rfl

/-- Forward-Euler step for torque-controlled advected microrotor gPC dynamics combining
`B.galerkinRHS` with `torqueControlledRHS`. -/
noncomputable def torqueControlledGPCEulerStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ nr) (γ : TorqueControl nr) : CoupledRotorGPCState κ nr :=
  (fun i k ↦ state.1 i k +
    Δt * B.galerkinRHS
      (fun x (p : TorqueControl nr × (Fin nr → EuclideanSpace ℝ (Fin 2))) _ _ m ↦
        (torqueControlledRHS (WithLp.toLp 2 x, p.2) p.1).1 m)
      (fun _ : Empty ↦ 0) state.1 (γ, state.2) 0 i k,
   fun j ↦ state.2 j + Δt • (torqueControlledRHS (0, state.2) γ).2 j)

/-- Definitional formula for `torqueControlledGPCEulerStep`. -/
theorem torqueControlledGPCEulerStep_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ nr) (γ : TorqueControl nr) :
    torqueControlledGPCEulerStep B nr Δt state γ =
      (fun i k ↦ state.1 i k +
        Δt * B.galerkinRHS
          (fun x (p : TorqueControl nr × (Fin nr → EuclideanSpace ℝ (Fin 2))) _ _ m ↦
            (torqueControlledRHS (WithLp.toLp 2 x, p.2) p.1).1 m)
          (fun _ : Empty ↦ 0) state.1 (γ, state.2) 0 i k,
       fun j ↦ state.2 j + Δt • (torqueControlledRHS (0, state.2) γ).2 j) := rfl

/-- Explicit `rotletsVelField` and `torqueRotorVel` form of `torqueControlledGPCEulerStep`. -/
theorem torqueControlledGPCEulerStep_eq_rotletsVelField {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ nr) (γ : TorqueControl nr) :
    torqueControlledGPCEulerStep B nr Δt state γ =
      (fun i k ↦ state.1 i k +
        Δt * B.galerkinRHS
          (fun x (p : TorqueControl nr × (Fin nr → EuclideanSpace ℝ (Fin 2))) _ _ m ↦
            rotletsVelField p.1 p.2 (WithLp.toLp 2 x) m)
          (fun _ : Empty ↦ 0) state.1 (γ, state.2) 0 i k,
       fun j ↦ state.2 j + Δt • torqueRotorVel γ state.2 j) := by
  rw [torqueControlledGPCEulerStep_def]
  simp only [torqueControlledRHS_fst, torqueControlledRHS_snd]

/-- Under zero control, `velControlledGPCEulerStep` leaves the coupled state invariant. -/
@[simp] theorem velControlledGPCEulerStep_zero_control {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ nr) :
    velControlledGPCEulerStep B nr Δt state 0 = state := by
  rw [velControlledGPCEulerStep_eq_rotletsVelField]
  ext i k
  · simp [GPCBasis.galerkinRHS_def]
  · simp

/-- Under zero rotor strengths, `torqueControlledGPCEulerStep` leaves the coupled state invariant.
-/
@[simp] theorem torqueControlledGPCEulerStep_zero_control {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ nr) :
    torqueControlledGPCEulerStep B nr Δt state 0 = state := by
  rw [torqueControlledGPCEulerStep_eq_rotletsVelField]
  ext i k
  · simp [GPCBasis.galerkinRHS_def]
  · simp [torqueRotorVel_def]

/-- Single-rotor discrete-time stationarity (`n_r = 1`) in `torqueControlledGPCEulerStep`. -/
@[simp] theorem torqueControlledGPCEulerStep_fin_one_rotor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ 1) (γ : TorqueControl 1) :
    (torqueControlledGPCEulerStep B 1 Δt state γ).2 0 = state.2 0 := by
  rw [torqueControlledGPCEulerStep_eq_rotletsVelField]; simp

/-- Discrete-time Kirchhoff linear vorticity impulse balance in `torqueControlledGPCEulerStep`. -/
theorem torqueControlledGPCEulerStep_impulse_balance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ)
    (state : CoupledRotorGPCState κ nr) (γ : TorqueControl nr) :
    ∑ j : Fin nr, γ j • ((torqueControlledGPCEulerStep B nr Δt state γ).2 j - state.2 j) = 0 := by
  rw [torqueControlledGPCEulerStep_eq_rotletsVelField]
  have hterm : ∀ j : Fin nr,
      γ j • (state.2 j + Δt • torqueRotorVel γ state.2 j - state.2 j) =
        Δt • (γ j • torqueRotorVel γ state.2 j) := fun j ↦ by
    rw [add_sub_cancel_left, smul_comm]
  simp_rw [hterm, ← Finset.smul_sum, sum_strength_smul_torqueRotorVel_eq_zero, smul_zero]

/-- Section 4 finite-horizon moment-tracking objective along the forward-Euler gPC rollout. -/
noncomputable def velControlHorizonCost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ) (H : ℕ)
    (X₀ : CoupledRotorGPCState κ nr) (u : ℕ → Fin (3 * nr) → ℝ) : ℝ :=
  horizonStageSum
    (fun _ state uVec ↦ velControlledGPCEulerStep B nr Δt state (velControlUnpack uVec))
    (fun _ state uVec ↦ momentStageLoss (coupledMomentMap B nr) benchmarkTargetMoments
      velStageWeight (velControlWeight nr) state uVec)
    (momentTerminalLoss (coupledMomentMap B nr) benchmarkTargetMoments velTerminalWeight) H X₀ u

/-- Definitional formula for `velControlHorizonCost`. -/
theorem velControlHorizonCost_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ) (H : ℕ)
    (X₀ : CoupledRotorGPCState κ nr) (u : ℕ → Fin (3 * nr) → ℝ) :
    velControlHorizonCost B nr Δt H X₀ u =
      horizonStageSum
        (fun _ state uVec ↦ velControlledGPCEulerStep B nr Δt state (velControlUnpack uVec))
        (fun _ state uVec ↦ momentStageLoss (coupledMomentMap B nr) benchmarkTargetMoments
          velStageWeight (velControlWeight nr) state uVec)
        (momentTerminalLoss (coupledMomentMap B nr) benchmarkTargetMoments velTerminalWeight)
        H X₀ u := rfl

/-- Backward Bellman value function `V_t(X)` for the velocity-controlled gPC problem. -/
noncomputable def velControlBellmanValue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ) (H t : ℕ)
    (state : CoupledRotorGPCState κ nr) : ℝ :=
  bellmanCostToGo
    (fun _ state uVec ↦ velControlledGPCEulerStep B nr Δt state (velControlUnpack uVec))
    (fun _ state uVec ↦ momentStageLoss (coupledMomentMap B nr) benchmarkTargetMoments
      velStageWeight (velControlWeight nr) state uVec)
    (momentTerminalLoss (coupledMomentMap B nr) benchmarkTargetMoments velTerminalWeight)
    H t state

/-- Definitional formula for `velControlBellmanValue`. -/
theorem velControlBellmanValue_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ) (H t : ℕ)
    (state : CoupledRotorGPCState κ nr) :
    velControlBellmanValue B nr Δt H t state =
      bellmanCostToGo
        (fun _ state uVec ↦ velControlledGPCEulerStep B nr Δt state (velControlUnpack uVec))
        (fun _ state uVec ↦ momentStageLoss (coupledMomentMap B nr) benchmarkTargetMoments
          velStageWeight (velControlWeight nr) state uVec)
        (momentTerminalLoss (coupledMomentMap B nr) benchmarkTargetMoments velTerminalWeight)
        H t state := rfl

/-- Nonnegativity of `velControlBellmanValue`. -/
theorem velControlBellmanValue_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ) (H t : ℕ)
    (state : CoupledRotorGPCState κ nr) :
    0 ≤ velControlBellmanValue B nr Δt H t state := by
  rw [velControlBellmanValue_def]
  exact bellmanCostToGo_nonneg _
    (fun _ X u ↦ momentStageLoss_nonneg velStageWeight_posDef.posSemidef
      (velControlWeight_posDef nr).posSemidef X u)
    (fun X ↦ momentTerminalLoss_nonneg velTerminalWeight_posDef.posSemidef X) H t state

/-- Bellman dynamic programming optimality lower bound for `velControlHorizonCost`. -/
theorem velControlBellmanValue_zero_le_horizonCost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt : ℝ) (H : ℕ)
    (X₀ : CoupledRotorGPCState κ nr) (u : ℕ → Fin (3 * nr) → ℝ) :
    velControlBellmanValue B nr Δt H 0 X₀ ≤ velControlHorizonCost B nr Δt H X₀ u := by
  rw [velControlBellmanValue_def, velControlHorizonCost_def]
  exact bellmanCostToGo_zero_le_horizonStageSum_of_nonneg _
    (fun _ X v ↦ momentStageLoss_nonneg velStageWeight_posDef.posSemidef
      (velControlWeight_posDef nr).posSemidef X v)
    (fun X ↦ momentTerminalLoss_nonneg velTerminalWeight_posDef.posSemidef X) H X₀ u

/-- Section 6 finite-horizon moment-tracking objective along the forward-Euler gPC rollout. -/
noncomputable def torqueControlHorizonCost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt α : ℝ) (H : ℕ)
    (X₀ : CoupledRotorGPCState κ nr) (γ : ℕ → TorqueControl nr) : ℝ :=
  horizonStageSum (fun _ ↦ torqueControlledGPCEulerStep B nr Δt)
    (fun _ state γt ↦ momentStageLoss (coupledMomentMap B nr) benchmarkTargetMoments
      torqueStageWeight (torqueControlWeight nr α) state γt)
    (momentTerminalLoss (coupledMomentMap B nr) benchmarkTargetMoments torqueTerminalWeight)
    H X₀ γ

/-- Definitional formula for `torqueControlHorizonCost`. -/
theorem torqueControlHorizonCost_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt α : ℝ) (H : ℕ)
    (X₀ : CoupledRotorGPCState κ nr) (γ : ℕ → TorqueControl nr) :
    torqueControlHorizonCost B nr Δt α H X₀ γ =
      horizonStageSum (fun _ ↦ torqueControlledGPCEulerStep B nr Δt)
        (fun _ state γt ↦ momentStageLoss (coupledMomentMap B nr) benchmarkTargetMoments
          torqueStageWeight (torqueControlWeight nr α) state γt)
        (momentTerminalLoss (coupledMomentMap B nr) benchmarkTargetMoments torqueTerminalWeight)
        H X₀ γ := rfl

/-- Backward Bellman value function `V_t(X)` for the torque-controlled gPC problem. -/
noncomputable def torqueControlBellmanValue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt α : ℝ) (H t : ℕ)
    (state : CoupledRotorGPCState κ nr) : ℝ :=
  bellmanCostToGo (fun _ ↦ torqueControlledGPCEulerStep B nr Δt)
    (fun _ state γt ↦ momentStageLoss (coupledMomentMap B nr) benchmarkTargetMoments
      torqueStageWeight (torqueControlWeight nr α) state γt)
    (momentTerminalLoss (coupledMomentMap B nr) benchmarkTargetMoments torqueTerminalWeight)
    H t state

/-- Definitional formula for `torqueControlBellmanValue`. -/
theorem torqueControlBellmanValue_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt α : ℝ) (H t : ℕ)
    (state : CoupledRotorGPCState κ nr) :
    torqueControlBellmanValue B nr Δt α H t state =
      bellmanCostToGo (fun _ ↦ torqueControlledGPCEulerStep B nr Δt)
        (fun _ state γt ↦ momentStageLoss (coupledMomentMap B nr) benchmarkTargetMoments
          torqueStageWeight (torqueControlWeight nr α) state γt)
        (momentTerminalLoss (coupledMomentMap B nr) benchmarkTargetMoments torqueTerminalWeight)
        H t state := rfl

/-- Nonnegativity of `torqueControlBellmanValue` for all `α : ℝ`. -/
theorem torqueControlBellmanValue_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt α : ℝ) (H t : ℕ)
    (state : CoupledRotorGPCState κ nr) :
    0 ≤ torqueControlBellmanValue B nr Δt α H t state := by
  rw [torqueControlBellmanValue_def]
  exact bellmanCostToGo_nonneg _
    (fun _ X u ↦ momentStageLoss_nonneg torqueStageWeight_posDef.posSemidef
      (torqueControlWeight_posSemidef nr α) X u)
    (fun X ↦ momentTerminalLoss_nonneg torqueTerminalWeight_posDef.posSemidef X) H t state

/-- Bellman dynamic programming optimality lower bound for `torqueControlHorizonCost`. -/
theorem torqueControlBellmanValue_zero_le_horizonCost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (nr : ℕ) (Δt α : ℝ) (H : ℕ)
    (X₀ : CoupledRotorGPCState κ nr) (γ : ℕ → TorqueControl nr) :
    torqueControlBellmanValue B nr Δt α H 0 X₀ ≤ torqueControlHorizonCost B nr Δt α H X₀ γ := by
  rw [torqueControlBellmanValue_def, torqueControlHorizonCost_def]
  exact bellmanCostToGo_zero_le_horizonStageSum_of_nonneg _
    (fun _ X u ↦ momentStageLoss_nonneg torqueStageWeight_posDef.posSemidef
      (torqueControlWeight_posSemidef nr α) X u)
    (fun X ↦ momentTerminalLoss_nonneg torqueTerminalWeight_posDef.posSemidef X) H X₀ γ

/-- Exact zero Bellman optimal cost at the zero-variance target state `(targetParticleGPC, xR)`. -/
theorem bellmanValue_at_targetParticleGPC_eq_zero (nr : ℕ) (Δt α : ℝ) (H : ℕ)
    (xR : Fin nr → EuclideanSpace ℝ (Fin 2)) :
    velControlBellmanValue (gaussianHermiteGPCBasis 2 3) nr Δt H 0 (targetParticleGPC, xR) = 0 ∧
      torqueControlBellmanValue (gaussianHermiteGPCBasis 2 3) nr Δt α H 0
        (targetParticleGPC, xR) = 0 := by
  have hvel_roll : ∀ k : ℕ,
      stateRollout
        (fun _ state uVec ↦
          velControlledGPCEulerStep (gaussianHermiteGPCBasis 2 3) nr Δt state
            (velControlUnpack uVec))
        (targetParticleGPC, xR) 0 k = (targetParticleGPC, xR) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stateRollout_succ, ih]
      change velControlledGPCEulerStep (gaussianHermiteGPCBasis 2 3) nr Δt
        (targetParticleGPC, xR) (velControlUnpack 0) = _
      rw [velControlUnpack_zero, velControlledGPCEulerStep_zero_control]
  have htorq_roll : ∀ k : ℕ,
      stateRollout (fun _ ↦ torqueControlledGPCEulerStep (gaussianHermiteGPCBasis 2 3) nr Δt)
        (targetParticleGPC, xR) 0 k = (targetParticleGPC, xR) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stateRollout_succ, ih]
      exact torqueControlledGPCEulerStep_zero_control _ _ _ _
  have hlosses := momentLoss_targetParticleGPC_eq_zero nr α
  have hvs : momentStageLoss (coupledMomentMap (gaussianHermiteGPCBasis 2 3) nr)
      benchmarkTargetMoments velStageWeight (velControlWeight nr) (targetParticleGPC, xR) 0 = 0 :=
    hlosses.1
  have hvt : momentTerminalLoss (coupledMomentMap (gaussianHermiteGPCBasis 2 3) nr)
      benchmarkTargetMoments velTerminalWeight (targetParticleGPC, xR) = 0 := hlosses.2.1
  have hts : momentStageLoss (coupledMomentMap (gaussianHermiteGPCBasis 2 3) nr)
      benchmarkTargetMoments torqueStageWeight (torqueControlWeight nr α)
      (targetParticleGPC, xR) 0 = 0 := hlosses.2.2.1
  have htt : momentTerminalLoss (coupledMomentMap (gaussianHermiteGPCBasis 2 3) nr)
      benchmarkTargetMoments torqueTerminalWeight (targetParticleGPC, xR) = 0 := hlosses.2.2.2
  have hvel_cost :
      velControlHorizonCost (gaussianHermiteGPCBasis 2 3) nr Δt H (targetParticleGPC, xR) 0 =
        0 := by
    rw [velControlHorizonCost_def, horizonStageSum_def]
    simp [hvel_roll, hvs, hvt]
  have htorq_cost :
      torqueControlHorizonCost (gaussianHermiteGPCBasis 2 3) nr Δt α H
        (targetParticleGPC, xR) 0 = 0 := by
    rw [torqueControlHorizonCost_def, horizonStageSum_def]
    simp [htorq_roll, hts, htt]
  exact ⟨le_antisymm
    ((velControlBellmanValue_zero_le_horizonCost _ nr Δt H _ 0).trans_eq hvel_cost)
    (velControlBellmanValue_nonneg _ nr Δt H 0 _),
    le_antisymm
    ((torqueControlBellmanValue_zero_le_horizonCost _ nr Δt α H _ 0).trans_eq htorq_cost)
    (torqueControlBellmanValue_nonneg _ nr Δt α H 0 _)⟩

end CoupledSurrogateAndBellman

/-! ### 4. Convex DDP Subproblems, Appendix A.1 Agreement, and Joint Non-Vacuity -/

section DDPSubproblemsAndJointNonVacuity

private lemma posDef_two_smul {n : Type*} {A : Matrix n n ℝ} (hA : A.PosDef) :
    ((2 : ℝ) • A).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.isHermitian.eq]
  · simp only [Matrix.smul_apply, smul_eq_mul, star_trivial]
    have hmul : (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * (2 * A i j) * xj) =
        2 * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) := by
      simp only [star_trivial, Finsupp.mul_sum]
      exact Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ by ring
    rw [hmul]
    exact mul_pos zero_lt_two (hA.2 hx)

private lemma posSemidef_transpose_mul_mul_same {n nc : Type*} [Fintype n]
    (F : Matrix n nc ℝ) {V : Matrix n n ℝ} (hV : V.PosSemidef) :
    (Fᵀ * V * F).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul F hV.isHermitian
  · let y : n → ℝ := fun k ↦ ∑ i ∈ x.support, F k i * x i
    have hy : 0 ≤ star y ⬝ᵥ V *ᵥ y := hV.dotProduct_mulVec_nonneg y
    have hrhs : star y ⬝ᵥ V *ᵥ y =
        ∑ l : n, ∑ k : n, ∑ i ∈ x.support, ∑ j ∈ x.support,
          x i * (F l i * V l k * F k j) * x j := by
      simp only [star_trivial, dotProduct, mulVec, y]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hlhs : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Fᵀ * V * F) i j * xj) =
        ∑ l : n, ∑ k : n, ∑ i ∈ x.support, ∑ j ∈ x.support,
          x i * (F l i * V l k * F k j) * x j := by
      simp only [Finsupp.sum, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
      have hterm : ∀ i j : nc,
          x i * (∑ k : n, (∑ l : n, F l i * V l k) * F k j) * x j =
            ∑ l : n, ∑ k : n, x i * (F l i * V l k * F k j) * x j := fun i j ↦ by
        calc
          x i * (∑ k : n, (∑ l : n, F l i * V l k) * F k j) * x j
            = ∑ k : n, x i * ((∑ l : n, F l i * V l k) * F k j) * x j := by
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ k : n, ∑ l : n, x i * (F l i * V l k * F k j) * x j :=
                Finset.sum_congr rfl fun k _ ↦ by
                  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          _ = ∑ l : n, ∑ k : n, x i * (F l i * V l k * F k j) * x j := Finset.sum_comm
      calc
        ∑ i ∈ x.support, ∑ j ∈ x.support, x i * (∑ k : n, (∑ l : n, F l i * V l k) * F k j) * x j
          = ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ l : n, ∑ k : n,
              x i * (F l i * V l k * F k j) * x j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
        _ = ∑ i ∈ x.support, ∑ l : n, ∑ j ∈ x.support, ∑ k : n,
              x i * (F l i * V l k * F k j) * x j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ l : n, ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ k : n,
              x i * (F l i * V l k * F k j) * x j := Finset.sum_comm
        _ = ∑ l : n, ∑ k : n, ∑ i ∈ x.support, ∑ j ∈ x.support,
              x i * (F l i * V l k * F k j) * x j := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hswap : (∑ i ∈ x.support, ∑ j ∈ x.support, ∑ k : n,
                  x i * (F l i * V l k * F k j) * x j) =
                ∑ i ∈ x.support, ∑ k : n, ∑ j ∈ x.support,
                  x i * (F l i * V l k * F k j) * x j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            rw [hswap, Finset.sum_comm]
    rw [hlhs, ← hrhs]
    exact hy

/-- Any DDP control-Hessian block `ddpQuu (2 • R) Fu VnextXX VnextX 0` with `R.PosDef` and
`VnextXX.PosSemidef` is strictly positive definite (`PosDef`). -/
theorem ddpQuu_zero_Fuu_posDef {n nc : Type*} [Fintype n]
    {R : Matrix nc nc ℝ} (hR : R.PosDef) (Fu : Matrix n nc ℝ)
    {VnextXX : Matrix n n ℝ} (hV : VnextXX.PosSemidef) (VnextX : n → ℝ) :
    (ddpQuu ((2 : ℝ) • R) Fu VnextXX VnextX 0).PosDef := by
  have hzero : ddpQuu ((2 : ℝ) • R) Fu VnextXX VnextX 0 =
      (2 : ℝ) • R + Fuᵀ * VnextXX * Fu := by
    ext g h
    simp only [ddpQuu_apply, Pi.zero_apply, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.add_apply]
  rw [hzero]
  exact (posDef_two_smul hR).add_posSemidef (posSemidef_transpose_mul_mul_same Fu hV)

private def coordProjReal {α : Type*} (k : α) : (α → ℝ) →L[ℝ] ℝ where
  toFun y := y k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply k

private lemma contDiff_planarGPCMomentMap_bench {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (k : Fin 4) :
    ContDiff ℝ 2 (fun Y : Fin 2 × κ → ℝ ↦ planarGPCMomentMap B Y k) := by
  classical
  have hmean : ∀ i : Fin 2, ContDiff ℝ 2 (fun Y : Fin 2 × κ → ℝ ↦ B.mean (Function.curry Y) i) :=
    fun i ↦ by
      have heq : (fun Y : Fin 2 × κ → ℝ ↦ B.mean (Function.curry Y) i) =
          coordProjReal (i, B.zeroIdx) := funext fun Y ↦ B.mean_def (Function.curry Y) i
      rw [heq]; exact (coordProjReal (i, B.zeroIdx)).contDiff
  have hcov : ∀ p : Fin 2,
      ContDiff ℝ 2 (fun Y : Fin 2 × κ → ℝ ↦ B.cov (Function.curry Y) p p) := fun p ↦ by
    have heq : (fun Y : Fin 2 × κ → ℝ ↦ B.cov (Function.curry Y) p p) =
        fun Y ↦ ∑ m ∈ Finset.univ.erase B.zeroIdx, Y (p, m) * Y (p, m) * B.normSq m :=
      funext fun Y ↦ B.cov_eq_sum_erase (Function.curry Y) p p
    rw [heq]
    exact ContDiff.sum fun m _ ↦
      (((coordProjReal (p, m)).contDiff).mul ((coordProjReal (p, m)).contDiff)).mul contDiff_const
  fin_cases k
  · simpa [planarGPCMomentMap_def] using hmean 0
  · simpa [planarGPCMomentMap_def] using hmean 1
  · simpa [planarGPCMomentMap_def] using hcov 0
  · simpa [planarGPCMomentMap_def] using hcov 1

private lemma secondPartial_mean_eq_zero_bench {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] [DecidableEq κ] (B : GPCBasis μ κ) (X : Fin 2 × κ → ℝ)
    (i : Fin 2) (a b : Fin 2 × κ) :
    secondPartial (fun Y ↦ B.mean (Function.curry Y) i) X a b = 0 := by
  rw [secondPartial_def]
  rcases a with ⟨a₁, a₂⟩
  have hconst : (fun η ↦ firstPartial (fun Y ↦ B.mean (Function.curry Y) i)
      (Function.update X b η) (a₁, a₂)) =
      fun _ ↦ if i = a₁ ∧ a₂ = B.zeroIdx then (1 : ℝ) else 0 := by
    ext η
    rw [firstPartial_def]
    have hfun : (fun ξ ↦
          B.mean (Function.curry (Function.update (Function.update X b η) (a₁, a₂) ξ)) i) =
        fun ξ ↦ B.mean (updateGPCState (Function.curry (Function.update X b η)) a₁ a₂ ξ) i := by
      ext ξ; congr 1; ext p q
      by_cases hp : p = a₁ <;> by_cases hq : q = a₂ <;>
        simp [Function.curry, Function.update, hp, hq]
    rw [hfun]
    exact (B.hasDerivAt_mean_updateGPCState (Function.curry (Function.update X b η))
      i a₁ a₂).deriv
  rw [hconst, deriv_const]

/-- Exact Appendix A.1 Hessian agreement at `benchmarkTargetMoments = ![-1, -1, 0, 0]`. -/
theorem secondPartial_momentStageLoss_benchmarkTargetMoments_eq {nc : Type*} [Fintype nc]
    (R : Matrix nc nc ℝ) (X : Fin 2 × BoundedMultiIndex 2 3 → ℝ) (u : nc → ℝ)
    (i j : Fin 2 × BoundedMultiIndex 2 3) :
    secondPartial
        (fun Y ↦ momentStageLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
          benchmarkTargetMoments velStageWeight R Y u) X i j =
      printedDiagLossHessXX (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
        (fun _ ↦ 0.1 * benchmarkDt) X i j := by
  rw [velStageWeight_def]
  refine secondPartial_momentStageLoss_eq_printedDiagLossHessXX_of_zero_or_linear
    benchmarkTargetMoments (fun _ ↦ 0.1 * benchmarkDt) R
    (contDiff_planarGPCMomentMap_bench (gaussianHermiteGPCBasis 2 3)) X u i j fun k ↦ ?_
  fin_cases k
  · right; simpa [planarGPCMomentMap_def] using
      secondPartial_mean_eq_zero_bench (gaussianHermiteGPCBasis 2 3) X 0 i j
  · right; simpa [planarGPCMomentMap_def] using
      secondPartial_mean_eq_zero_bench (gaussianHermiteGPCBasis 2 3) X 1 i j
  · left; simp [benchmarkTargetMoments_def]
  · left; simp [benchmarkTargetMoments_def]

/-- Strict failure of the printed Appendix A.1 gradient formula at
`targetParticleGPC` (`0 ≠ 0.004`). -/
theorem printedDiagLossGradX_targetParticleGPC_ne :
    let B := gaussianHermiteGPCBasis 2 3
    let M := planarGPCMomentMap B
    let X := Function.uncurry targetParticleGPC
    firstPartial (fun Y ↦ momentStageLoss M benchmarkTargetMoments velStageWeight
        (velControlWeight 4) Y 0) X (0, B.zeroIdx) = 0 ∧
      printedDiagLossGradX M benchmarkTargetMoments (fun _ ↦ 0.1 * benchmarkDt) X
        (0, B.zeroIdx) = 0.004 ∧
      firstPartial (fun Y ↦ momentStageLoss M benchmarkTargetMoments velStageWeight
          (velControlWeight 4) Y 0) X (0, B.zeroIdx) ≠
        printedDiagLossGradX M benchmarkTargetMoments (fun _ ↦ 0.1 * benchmarkDt) X
          (0, B.zeroIdx) := by
  intro B M X
  have hdis := disproof_printed_eq_lX_on_gaussianHermite 0 (0 : Fin 1 → ℝ)
  dsimp only at hdis
  rcases hdis with ⟨_, htrue1, hprint1, _⟩
  have hs_eq : (fun _ : Fin 4 ↦ (0.1 : ℝ) * benchmarkDt) = ![0.001, 0.001, 0.001, 0.001] := by
    ext k; fin_cases k <;> norm_num [benchmarkDt_def]
  have hy_eq : benchmarkTargetMoments = ![-1, -1, 0, 0] := benchmarkTargetMoments_def
  have hX_eq : X = Function.uncurry (isotropicGaussianStateCoeffs (d := 2) (r := 3)
      (by decide) ![-1, -1] 0) := by
    dsimp only [X, targetParticleGPC_def]
  have hloss_eq : (fun Y ↦ momentStageLoss M benchmarkTargetMoments velStageWeight
      (velControlWeight 4) Y 0) =
      fun Y ↦ momentStageLoss M ![-1, -1, 0, 0]
        (Matrix.diagonal ![0.001, 0.001, 0.001, 0.001]) (1 : Matrix (Fin 1) (Fin 1) ℝ) Y 0 := by
    ext Y
    rw [momentStageLoss_zero_control, momentStageLoss_zero_control, velStageWeight_def, hs_eq,
      hy_eq]
  have htrue : firstPartial (fun Y ↦ momentStageLoss M benchmarkTargetMoments velStageWeight
      (velControlWeight 4) Y 0) X (0, B.zeroIdx) = 0 := by
    rw [hloss_eq, hX_eq]; exact htrue1
  have hprint : printedDiagLossGradX M benchmarkTargetMoments (fun _ ↦ 0.1 * benchmarkDt) X
      (0, B.zeroIdx) = 0.004 := by
    rw [hs_eq, hy_eq, hX_eq]; exact hprint1
  refine ⟨htrue, hprint, ?_⟩
  rw [htrue, hprint]; norm_num

/-- **End-to-end intended-domain joint non-vacuity theorem** unifying all four upstream modules on
the concrete non-degenerate `n_r = 4` planar microrotor density-transport benchmarks (Sections 4
and 6). -/
theorem exists_intendedDomain_fourRotor_transport_benchmark :
    ∃ (xR : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (X₀ Xstar : Fin 2 → BoundedMultiIndex 2 3 → ℝ),
      xR = initialRotorCircle 4 ∧
      X₀ = benchmarkInitParticleGPC ∧
      Xstar = targetParticleGPC ∧
      (Pairwise fun j k : Fin 4 ↦ xR j ≠ xR k) ∧
      (∀ k : Fin 4,
        ‖xR k - benchmarkTargetMean‖ = benchmarkRotorRadius ∧
        2 < ‖xR k - benchmarkInitMean‖ ∧
        benchmarkInitMean ≠ xR k) ∧
      (∀ (μ : ℝ) (γ : Fin 4 → ℝ), γ 1 = -γ 0 → γ 2 = -γ 3 → ∀ s : ℝ,
        (rotletsVelField γ xR !₂[s, s]) 0 = (rotletsVelField γ xR !₂[s, s]) 1 ∧
        SatisfiesPlanarStokesAt μ (fun _ ↦ 0) (rotletsVelField γ xR) !₂[s, s]) ∧
      (Fintype.card (BoundedMultiIndex 2 3) = 10 ∧
        planarGPCMomentMap (gaussianHermiteGPCBasis 2 3) (Function.uncurry X₀) =
          ![1, 1, benchmarkInitVar, benchmarkInitVar] ∧
        0 < momentStageLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
          benchmarkTargetMoments velStageWeight (velControlWeight 4) (Function.uncurry X₀) 0 ∧
        momentStageLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
          benchmarkTargetMoments velStageWeight (velControlWeight 4)
          (Function.uncurry Xstar) 0 = 0 ∧
        momentTerminalLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
          benchmarkTargetMoments velTerminalWeight (Function.uncurry Xstar) = 0) ∧
      (Module.finrank ℝ (VelControl 4) = 12 ∧
        Module.finrank ℝ (TorqueControl 4) = 4 ∧
        velStageWeight.PosDef ∧
        velTerminalWeight.PosDef ∧
        (velControlWeight 4).PosDef ∧
        torqueStageWeight.PosDef ∧
        torqueTerminalWeight.PosDef ∧
        (torqueControlWeight 4 torqueWeightScaleAlpha).PosDef ∧
        (∀ {n : Type} [Fintype n] (Fu : Matrix n (Fin 12) ℝ) (VnextXX : Matrix n n ℝ)
          (VnextX : n → ℝ), VnextXX.PosSemidef →
          let Quu := ddpQuu ((2 : ℝ) • velControlWeight 4) Fu VnextXX VnextX 0
          Quu.PosDef ∧
          (∀ (QX : n → ℝ) (Qu : Fin 12 → ℝ) (QXX : Matrix n n ℝ) (QXu : Matrix n (Fin 12) ℝ)
            (δX : n → ℝ) {δu : Fin 12 → ℝ}, δu ≠ ddpOptimalDeltaU Qu Quu QXu δX →
            ddpQuadModel QX Qu QXX Quu QXu δX (ddpOptimalDeltaU Qu Quu QXu δX) <
              ddpQuadModel QX Qu QXX Quu QXu δX δu) ∧
          (∀ {αls : ℝ}, αls ∈ Set.Ioo (0 : ℝ) 2 → ∀ (u Qu : Fin 12 → ℝ) (QX : n → ℝ)
            (QXX : Matrix n n ℝ) (QXu : Matrix n (Fin 12) ℝ), Qu ≠ 0 →
            ddpQuadModel QX Qu QXX Quu QXu 0 (ddpLineSearchControl αls u Qu Quu QXu 0 - u) < 0)) ∧
        (∀ {n : Type} [Fintype n] (Fu : Matrix n (Fin 4) ℝ) (VnextXX : Matrix n n ℝ)
          (VnextX : n → ℝ), VnextXX.PosSemidef →
          let Quu := ddpQuu ((2 : ℝ) • torqueControlWeight 4 torqueWeightScaleAlpha)
            Fu VnextXX VnextX 0
          Quu.PosDef ∧
          (∀ (QX : n → ℝ) (Qu : Fin 4 → ℝ) (QXX : Matrix n n ℝ) (QXu : Matrix n (Fin 4) ℝ)
            (δX : n → ℝ) {δu : Fin 4 → ℝ}, δu ≠ ddpOptimalDeltaU Qu Quu QXu δX →
            ddpQuadModel QX Qu QXX Quu QXu δX (ddpOptimalDeltaU Qu Quu QXu δX) <
              ddpQuadModel QX Qu QXX Quu QXu δX δu) ∧
          (∀ {αls : ℝ}, αls ∈ Set.Ioo (0 : ℝ) 2 → ∀ (u Qu : Fin 4 → ℝ) (QX : n → ℝ)
            (QXX : Matrix n n ℝ) (QXu : Matrix n (Fin 4) ℝ), Qu ≠ 0 →
            ddpQuadModel QX Qu QXX Quu QXu 0 (ddpLineSearchControl αls u Qu Quu QXu 0 - u) < 0)) ∧
        (∀ (H : ℕ) (u : ℕ → Fin (3 * 4) → ℝ) (γ : ℕ → TorqueControl 4),
          0 ≤ velControlBellmanValue (gaussianHermiteGPCBasis 2 3) 4 benchmarkDt H 0 (X₀, xR) ∧
          velControlBellmanValue (gaussianHermiteGPCBasis 2 3) 4 benchmarkDt H 0 (X₀, xR) ≤
            velControlHorizonCost (gaussianHermiteGPCBasis 2 3) 4 benchmarkDt H (X₀, xR) u ∧
          0 ≤ torqueControlBellmanValue (gaussianHermiteGPCBasis 2 3) 4 benchmarkDt
            torqueWeightScaleAlpha H 0 (X₀, xR) ∧
          torqueControlBellmanValue (gaussianHermiteGPCBasis 2 3) 4 benchmarkDt
            torqueWeightScaleAlpha H 0 (X₀, xR) ≤
            torqueControlHorizonCost (gaussianHermiteGPCBasis 2 3) 4 benchmarkDt
              torqueWeightScaleAlpha H (X₀, xR) γ)) ∧
      ((∀ (τ : ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ), |J.det| = 1 → 0 ≤ ftleOfJacobian τ J) ∧
        flowFTLE (saddleFlowMap 1) 0 1.5 !₂[0, 0] = 1 ∧
        flowFTLE (saddleFlowMap 1) 0 (-1.5) !₂[0, 0] = 1) ∧
      ((∀ (X : Fin 2 × BoundedMultiIndex 2 3 → ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
          (u : Fin 4 → ℝ) (i j : Fin 2 × BoundedMultiIndex 2 3),
          secondPartial (fun Y ↦ momentStageLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
            benchmarkTargetMoments velStageWeight R Y u) X i j =
          printedDiagLossHessXX (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
            (fun _ ↦ 0.1 * benchmarkDt) X i j) ∧
        firstPartial (fun Y ↦ momentStageLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
          benchmarkTargetMoments velStageWeight (velControlWeight 4) Y 0)
          (Function.uncurry Xstar) (0, (gaussianHermiteGPCBasis 2 3).zeroIdx) = 0 ∧
        printedDiagLossGradX (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
          benchmarkTargetMoments (fun _ ↦ 0.1 * benchmarkDt) (Function.uncurry Xstar)
          (0, (gaussianHermiteGPCBasis 2 3).zeroIdx) = 0.004 ∧
        firstPartial (fun Y ↦ momentStageLoss (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
          benchmarkTargetMoments velStageWeight (velControlWeight 4) Y 0)
          (Function.uncurry Xstar) (0, (gaussianHermiteGPCBasis 2 3).zeroIdx) ≠
        printedDiagLossGradX (planarGPCMomentMap (gaussianHermiteGPCBasis 2 3))
          benchmarkTargetMoments (fun _ ↦ 0.1 * benchmarkDt) (Function.uncurry Xstar)
          (0, (gaussianHermiteGPCBasis 2 3).zeroIdx)) := by
  refine ⟨initialRotorCircle 4, benchmarkInitParticleGPC, targetParticleGPC, rfl, rfl, rfl,
    pairwise_ne_initialRotorCircle 4, fun k ↦ ?_, fun μ γ h01 h23 s ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨norm_initialRotorCircle_sub_target 4 k,
      two_lt_norm_initialRotorCircle_sub_initMean 4 k,
      benchmarkInitMean_ne_initialRotorCircle 4 k⟩
  · exact rotletsVelField_initialRotorCircle_four_diag_eq_and_stokes μ h01 h23 s
  · refine ⟨card_boundedMultiIndex_two_three, planarGPCMomentMap_benchmarkInitParticleGPC,
      momentStageLoss_benchmarkInit_pos 4, (momentLoss_targetParticleGPC_eq_zero 4 0).1,
      (momentLoss_targetParticleGPC_eq_zero 4 0).2.1⟩
  · refine ⟨by simpa using finrank_velControl 4, finrank_torqueControl 4,
      velStageWeight_posDef, velTerminalWeight_posDef, velControlWeight_posDef 4,
      torqueStageWeight_posDef, torqueTerminalWeight_posDef,
      torqueControlWeight_alpha_third_posDef 4, ?_, ?_, ?_⟩
    · intro n _ Fu VnextXX VnextX hV
      have hQuu := ddpQuu_zero_Fuu_posDef (velControlWeight_posDef 4) Fu hV VnextX
      exact ⟨hQuu,
        fun QX Qu QXX QXu δX _ hne ↦ ddpQuadModel_optimal_lt_of_ne QX Qu QXX hQuu QXu δX hne,
        fun hα u Qu QX QXX QXu hQu ↦ ddpQuadModel_lineSearch_zero_neg hα u QX hQu QXX hQuu QXu⟩
    · intro n _ Fu VnextXX VnextX hV
      have hQuu := ddpQuu_zero_Fuu_posDef (torqueControlWeight_alpha_third_posDef 4) Fu hV VnextX
      exact ⟨hQuu,
        fun QX Qu QXX QXu δX _ hne ↦ ddpQuadModel_optimal_lt_of_ne QX Qu QXX hQuu QXu δX hne,
        fun hα u Qu QX QXX QXu hQu ↦ ddpQuadModel_lineSearch_zero_neg hα u QX hQu QXX hQuu QXu⟩
    · intro H u γ
      exact ⟨velControlBellmanValue_nonneg _ 4 benchmarkDt H 0 _,
        velControlBellmanValue_zero_le_horizonCost _ 4 benchmarkDt H _ u,
        torqueControlBellmanValue_nonneg _ 4 benchmarkDt torqueWeightScaleAlpha H 0 _,
        torqueControlBellmanValue_zero_le_horizonCost _ 4 benchmarkDt torqueWeightScaleAlpha H _ γ⟩
  · exact ⟨fun τ J hdet ↦ ftleOfJacobian_nonneg_of_abs_det_eq_one hdet τ,
      flowFTLE_saddleFlowMap (by norm_num) 0 (by norm_num) !₂[0, 0],
      flowFTLE_saddleFlowMap (by norm_num) 0 (by norm_num) !₂[0, 0]⟩
  · refine ⟨fun X R u i j ↦ secondPartial_momentStageLoss_benchmarkTargetMoments_eq R X u i j, ?_⟩
    exact printedDiagLossGradX_targetParticleGPC_ne

end DDPSubproblemsAndJointNonVacuity

end Papers.arxiv_2409_04468

