/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Dan, Hongjiang Lei, Ki-Hong Park,
   Weijia Lei, Gaofeng Pan, "Proactive Eavesdropping in Relay Systems via Trajectory and Power
   Optimization", arXiv:2407.07314 (v1), https://arxiv.org/abs/2407.07314v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07314.Defs
public import Papers.arxiv_2407_07314.Problem2D

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint 3D Trajectory and Jamming Power Optimization (`P_2`, `Hor3D`, and `P_{2.1}`–`P_{2.2}`)

This module formalizes Section V (`Joint Optimization 3D Trajectory and Jamming Power of E`) of
`arXiv:2407.07314v1`, extending the fixed-altitude 2D trajectory and jamming power formulation to
varying UAV flight altitudes `z_E[n]`, vertical velocity and acceleration kinematics, rotary-wing
vertical propulsion power, the varying-altitude horizontal trajectory subproblem, and Subproblem 3
(Section V-A, vertical trajectory subproblems `P_{2.1}` and `P_{2.2}`).

## Main declarations

* `Papers.arxiv_2407_07314.HasVerticalKinematics`, `Papers.arxiv_2407_07314.avgVerPower`,
  `Papers.arxiv_2407_07314.convexOn_avgVerPower`, `Papers.arxiv_2407_07314.IsFeasibleP2`,
  `Papers.arxiv_2407_07314.isFeasibleP2_const_zE_iff`: discrete vertical UAV kinematics, average
  vertical propulsion power and its convexity, feasibility of the joint 3D trajectory and jamming
  power problem `P_2`, and equivalence with `IsFeasibleP1` at constant altitude.
* `Papers.arxiv_2407_07314.IsFeasibleHor3Db`,
  `Papers.arxiv_2407_07314.IsFeasibleHor3DcRepaired`,
  `Papers.arxiv_2407_07314.isFeasibleHor3DcRepaired_to_Hor3Db`,
  `Papers.arxiv_2407_07314.isFeasibleHor3Db_to_Hor3DcRepaired_self`,
  `Papers.arxiv_2407_07314.isFeasibleP2_to_Hor3Db`,
  `Papers.arxiv_2407_07314.isFeasibleHor3Db_to_P2_of_tight`: varying-altitude horizontal
  trajectory subproblems and feasibility bridges for Algorithm 2.
* `Papers.arxiv_2407_07314.tildeDistSqED`, `Papers.arxiv_2407_07314.tildeDistSqSE`,
  `Papers.arxiv_2407_07314.tildeDistSqRE`, `Papers.arxiv_2407_07314.tildeRateD`,
  `Papers.arxiv_2407_07314.tildeRateE1`, `Papers.arxiv_2407_07314.tildeRateE2`,
  `Papers.arxiv_2407_07314.avgSlackObjective3D`, `Papers.arxiv_2407_07314.IsFeasibleP2_1`,
  `Papers.arxiv_2407_07314.IsFeasibleP2_2`, `Papers.arxiv_2407_07314.isFeasibleP2_1_to_P2_2`,
  `Papers.arxiv_2407_07314.isFeasibleP2_2_to_P2_1_of_tight`: vertical-slack distance and rate
  functions, vertical subproblems `P_{2.1}` and `P_{2.2}`, and exact tightness equivalence.

## Source correspondence

Read against `double0629.tex` (`arXiv:2407.07314v1`, Section V):

* Problem `P_2` (Eqs. `(32b)`–`(32h)`): `HasVerticalKinematics`, `avgVerPower`,
  `convexOn_avgVerPower`, `IsFeasibleP2`, `isFeasibleP2_const_zE_iff`.
* Subproblem 3, `P_{2.1}` and `P_{2.2}` (Section V-A,
  Eqs. `(33)`–`(34g)`): `tildeDistSqED`, `tildeDistSqSE`, `tildeDistSqRE`, `tildeRateD`,
  `tildeRateE1`, `tildeRateE2`, `avgSlackObjective3D`, `IsFeasibleP2_1`, `IsFeasibleP2_2`,
  `isFeasibleP2_1_to_P2_2`, `isFeasibleP2_2_to_P2_1_of_tight`.

## Formalization Notes

* In `P_{2.1}` (`double0629.tex:823`), the printed `\max` subscript lists `Q, P` alongside
  `Z, v_z, a_z` with objective `Θ_2` even though `Q, P` are fixed (`double0629.tex:820`);
  `IsFeasibleP2_1` holds `Q` and `P` fixed.
* See `VerticalSurrogates.lean` and `BCDAlgorithms.lean` for discrepancies in `P_{2.3}` and
  trajectory initialization.
-/

public section

open Filter Finset Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_07314

section PrivateHelpers

private theorem distSqSE_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    distSqSE net qE zE = ‖qE - net.qS‖ ^ 2 + zE ^ 2 := rfl

private theorem distSqSR_eq (net : RelayNetwork) :
    distSqSR net = ‖net.qR - net.qS‖ ^ 2 + net.zR ^ 2 := rfl

private theorem distSqRE_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    distSqRE net qE zE = ‖qE - net.qR‖ ^ 2 + (zE - net.zR) ^ 2 := rfl

private theorem distSqED_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    distSqED net qE zE = ‖qE - net.qD‖ ^ 2 + zE ^ 2 := rfl

private theorem gainSqED_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    gainSqED net qE zE = net.beta0 / distSqED net qE zE := rfl

private theorem snrD_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) :
    snrD net qE zE PE = (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE) := rfl

private theorem hatRateD_distSqED (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zE PE : ℝ) :
    hatRateD net PE (distSqED net qE zE) = rateD net qE zE PE := by
  rw [hatRateD_def, rateD_def, snrD_eq, gainSqED_eq]
  congr 2
  ring

private theorem hatRateE1_distSq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    hatRateE1 net (distSqSE net qE zE) (distSqRE net qE zE) = rateE1 net qE zE := by
  rw [hatRateE1_def, rateE1_def, rateE1Term_def]

private theorem hatRateE2_distSq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    hatRateE2 net (distSqRE net qE zE) = rateE2 net qE zE := by
  rw [hatRateE2_def, rateE2_def]

private theorem hatRateD_le_rateD {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE PE dHatED : ℝ} (hz0 : zE ≠ 0) (hPE : 0 ≤ PE)
    (hdPos : 0 < dHatED) (hdLe : dHatED ≤ distSqED net qE zE) :
    hatRateD net PE dHatED ≤ rateD net qE zE PE := by
  rw [← hatRateD_distSqED net qE zE PE, hatRateD_def, hatRateD_def]
  have hdED : 0 < distSqED net qE zE := distSqED_pos net qE hz0
  have hK2 : 0 < relayAmpSq net := relayAmpSq_pos h
  have hSR : 0 < gainSqSR net := gainSqSR_pos h
  have hRD : 0 < gainSqRD net := gainSqRD_pos h
  have hbeta : 0 < net.beta0 := h.beta0_pos
  have hPS : 0 < net.PS := h.PS_pos
  have hsig : 0 < net.sigmaSq := h.sigmaSq_pos
  refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
  · positivity
  · gcongr

private theorem hatRateE1_le_rateE1 {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE dHatSE dHatRE : ℝ} (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR)
    (hdSE_le : distSqSE net qE zE ≤ dHatSE) (hdRE_le : distSqRE net qE zE ≤ dHatRE) :
    hatRateE1 net dHatSE dHatRE ≤ rateE1 net qE zE := by
  have hdSE : 0 < distSqSE net qE zE := distSqSE_pos net qE hz0
  have hdSR : 0 < distSqSR net := distSqSR_pos h
  have hdRE : 0 < distSqRE net qE zE := distSqRE_pos net qE hzR
  have hK2 : 0 < relayAmpSq net := relayAmpSq_pos h
  have hbeta : 0 < net.beta0 := h.beta0_pos
  have hrho : 0 < net.rhoS := RelayNetwork.rhoS_pos h
  have hdSE' : 0 < dHatSE := hdSE.trans_le hdSE_le
  have hdRE' : 0 < dHatRE := hdRE.trans_le hdRE_le
  rw [hatRateE1_def, rateE1_def, rateE1Term_def]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  gcongr

private theorem horPower_of_propulsionRelaxed {net : RelayNetwork} (h : net.IsWellFormed)
    {plan : FlightPlan2D net.N} {upsilon tau tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hprop : IsPropulsionRelaxed net plan upsilon tau tau0 upsilon0)
    (hups : ∀ n : Fin (net.N + 1), upsilon n = ‖plan.vXY n‖) :
    (1 / (net.N : ℝ)) * ∑ n : Fin net.N, horizontalPower net ‖plan.vXY n.succ‖ ≤ net.PhorAve := by
  have hslot : ∀ n : Fin (net.N + 1),
      horizontalPower net ‖plan.vXY n‖ ≤ relaxedSlotHorPower net (upsilon n) (tau n) := by
    intro n
    have hinv : 1 / tau n ^ 2 ≤ tau n ^ 2 + upsilon n ^ 2 / net.v0 ^ 2 :=
      (hprop.inv_tau_sq_le n).trans (phiTauLb_le h (tau0 n) (upsilon0 n) (tau n) (upsilon n))
    have hsq := (inv_tau_sq_le_iff h.v0_pos (hprop.tau_pos n) (upsilon n)).mp hinv
    have hsqrt :
        Real.sqrt (Real.sqrt (1 + upsilon n ^ 4 / (4 * net.v0 ^ 4)) -
          upsilon n ^ 2 / (2 * net.v0 ^ 2)) ≤ tau n :=
      Real.sqrt_le_iff.mpr ⟨(hprop.tau_pos n).le, hsq⟩
    rw [horizontalPower_def, relaxedSlotHorPower_def, ← hups n]
    linarith [mul_le_mul_of_nonneg_left hsqrt h.Pi_pos.le]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hslot n.succ)
    (by positivity)).trans hprop.horPower_le

end PrivateHelpers

section ProblemP2

/-- Discrete vertical kinematic constraints for the UAV altitude, vertical velocity, and vertical
acceleration: fixed initial and final altitudes, constant-acceleration altitude and velocity updates
over each slot, altitude box bounds `[H_min, H_max]`, periodic boundary vertical velocity, and
per-slot speed and acceleration limits. -/
structure HasVerticalKinematics (net : RelayNetwork) (plan : FlightPlan3D net.N) : Prop where
  /-- Initial altitude constraint `z_E[0] = H_I`. -/
  zE_init : plan.zE 0 = net.HI
  /-- Final altitude constraint `z_E[N] = H_F`. -/
  zE_final : plan.zE (Fin.last net.N) = net.HF
  /-- Discrete-time vertical altitude update across each slot. -/
  zE_step : ∀ n : Fin net.N, plan.zE n.succ =
    plan.zE (Fin.castSucc n) + plan.vZ (Fin.castSucc n) * net.dt +
      (1 / 2 : ℝ) * plan.aZ (Fin.castSucc n) * net.dt ^ 2
  /-- Per-slot minimum flight altitude constraint `H_min ≤ z_E[n]`. -/
  zE_ge_min : ∀ n : Fin (net.N + 1), net.Hmin ≤ plan.zE n
  /-- Per-slot maximum flight altitude constraint `z_E[n] ≤ H_max`. -/
  zE_le_max : ∀ n : Fin (net.N + 1), plan.zE n ≤ net.Hmax
  /-- Discrete-time vertical velocity update across each slot. -/
  vZ_step : ∀ n : Fin net.N,
    plan.vZ n.succ = plan.vZ (Fin.castSucc n) + plan.aZ (Fin.castSucc n) * net.dt
  /-- Periodic vertical velocity constraint `v_z[0] = v_z[N]`. -/
  vZ_periodic : plan.vZ 0 = plan.vZ (Fin.last net.N)
  /-- Per-slot maximum vertical speed constraint `|v_z[n]| ≤ v_z^{max}`. -/
  abs_vZ_le : ∀ n : Fin (net.N + 1), |plan.vZ n| ≤ net.vMaxZ
  /-- Per-slot maximum vertical acceleration constraint `|a_z[n]| ≤ a_z^{max}`. -/
  abs_aZ_le : ∀ n : Fin (net.N + 1), |plan.aZ n| ≤ net.aMaxZ

namespace HasVerticalKinematics

/-- Strict positivity of UAV altitude `0 < z_E[n]` under `HasVerticalKinematics`. -/
theorem zE_pos {net : RelayNetwork} (h : net.IsWellFormed) {plan : FlightPlan3D net.N}
    (hkin : HasVerticalKinematics net plan) (n : Fin (net.N + 1)) : 0 < plan.zE n :=
  h.zR_pos.trans (h.zR_lt_Hmin.trans_le (hkin.zE_ge_min n))

/-- Nonvanishing of UAV altitude `z_E[n] ≠ 0` under `HasVerticalKinematics`. -/
theorem zE_ne_zero {net : RelayNetwork} (h : net.IsWellFormed) {plan : FlightPlan3D net.N}
    (hkin : HasVerticalKinematics net plan) (n : Fin (net.N + 1)) : plan.zE n ≠ 0 :=
  (hkin.zE_pos h n).ne'

/-- Strict separation `z_E[n] ≠ z_R` under `HasVerticalKinematics`. -/
theorem zE_ne_zR {net : RelayNetwork} (h : net.IsWellFormed) {plan : FlightPlan3D net.N}
    (hkin : HasVerticalKinematics net plan) (n : Fin (net.N + 1)) : plan.zE n ≠ net.zR :=
  (h.zR_lt_Hmin.trans_le (hkin.zE_ge_min n)).ne'

end HasVerticalKinematics

/-- Average vertical propulsion power `(1 / N) ∑_{n=1}^N P_{ver}(|v_z[n]|)` over the flight
period. -/
noncomputable def avgVerPower (net : RelayNetwork) (vZ : Fin (net.N + 1) → ℝ) : ℝ :=
  (1 / (net.N : ℝ)) * ∑ n : Fin net.N, verticalPower net |vZ n.succ|

theorem avgVerPower_def (net : RelayNetwork) (vZ : Fin (net.N + 1) → ℝ) :
    avgVerPower net vZ =
      (1 / (net.N : ℝ)) * ∑ n : Fin net.N, verticalPower net |vZ n.succ| := by rfl

/-- Exact expansion of `avgVerPower` in terms of `W` and vertical speed magnitudes `|v_z[n]|`. -/
theorem avgVerPower_eq_sum_mul (net : RelayNetwork) (vZ : Fin (net.N + 1) → ℝ) :
    avgVerPower net vZ = (1 / (net.N : ℝ)) * ∑ n : Fin net.N, net.W * |vZ n.succ| := by
  simp only [avgVerPower_def, verticalPower_abs]

/-- Convexity of the average vertical propulsion power `v_z ↦ avgVerPower net v_z`. -/
theorem convexOn_avgVerPower {net : RelayNetwork} (h : net.IsWellFormed) :
    ConvexOn ℝ Set.univ (avgVerPower net) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [avgVerPower_eq_sum_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ n : Fin net.N, net.W * |a * x n.succ + b * y n.succ| ≤
      ∑ n : Fin net.N, (a * (net.W * |x n.succ|) + b * (net.W * |y n.succ|)) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have habs : |a * x n.succ + b * y n.succ| ≤ a * |x n.succ| + b * |y n.succ| := by
      calc |a * x n.succ + b * y n.succ| ≤ |a * x n.succ| + |b * y n.succ| := abs_add_le _ _
        _ = a * |x n.succ| + b * |y n.succ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc net.W * |a * x n.succ + b * y n.succ|
        ≤ net.W * (a * |x n.succ| + b * |y n.succ|) := mul_le_mul_of_nonneg_left habs h.W_nonneg
      _ = a * (net.W * |x n.succ|) + b * (net.W * |y n.succ|) := by ring
  calc (1 / (net.N : ℝ)) * ∑ n : Fin net.N, net.W * |a * x n.succ + b * y n.succ|
      ≤ (1 / (net.N : ℝ)) *
          ∑ n : Fin net.N, (a * (net.W * |x n.succ|) + b * (net.W * |y n.succ|)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = a * ((1 / (net.N : ℝ)) * ∑ n : Fin net.N, net.W * |x n.succ|) +
          b * ((1 / (net.N : ℝ)) * ∑ n : Fin net.N, net.W * |y n.succ|) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Feasibility predicate for the joint 3D trajectory and jamming power optimization problem `P_2`.
-/
structure IsFeasibleP2 (net : RelayNetwork) (plan : FlightPlan3D net.N) : Prop where
  /-- Successful eavesdropping constraint `R_D[n] ≤ R_E[n]` in every slot. -/
  eavesdrop : ∀ n : Fin (net.N + 1),
    rateD net (plan.plan2.qE n) (plan.zE n) (plan.plan2.PE n) ≤
      rateE net (plan.plan2.qE n) (plan.zE n)
  /-- Horizontal trajectory, velocity, and acceleration kinematics. -/
  horKinematics : HasHorizontalKinematics net plan.plan2
  /-- Average horizontal propulsion power budget over slots `1, ..., N`. -/
  horPower :
    (1 / (net.N : ℝ)) * ∑ n : Fin net.N, horizontalPower net ‖plan.plan2.vXY n.succ‖ ≤ net.PhorAve
  /-- Peak and nonnegativity constraints on the jamming power profile. -/
  jamming : HasJammingPowerBounds net plan.plan2.PE
  /-- Vertical trajectory, velocity, and acceleration kinematics. -/
  verKinematics : HasVerticalKinematics net plan
  /-- Average vertical propulsion power budget over slots `1, ..., N`. -/
  verPower : avgVerPower net plan.vZ ≤ net.PverAve

namespace IsFeasibleP2

/-- Strict positivity of UAV altitude `0 < z_E[n]` for `P_2`-feasible plans. -/
theorem zE_pos {net : RelayNetwork} (h : net.IsWellFormed) {plan : FlightPlan3D net.N}
    (hfeas : IsFeasibleP2 net plan) (n : Fin (net.N + 1)) : 0 < plan.zE n :=
  hfeas.verKinematics.zE_pos h n

/-- Nonvanishing of UAV altitude `z_E[n] ≠ 0` for `P_2`-feasible plans. -/
theorem zE_ne_zero {net : RelayNetwork} (h : net.IsWellFormed) {plan : FlightPlan3D net.N}
    (hfeas : IsFeasibleP2 net plan) (n : Fin (net.N + 1)) : plan.zE n ≠ 0 :=
  hfeas.verKinematics.zE_ne_zero h n

/-- Strict separation `z_E[n] ≠ z_R` for `P_2`-feasible plans. -/
theorem zE_ne_zR {net : RelayNetwork} (h : net.IsWellFormed) {plan : FlightPlan3D net.N}
    (hfeas : IsFeasibleP2 net plan) (n : Fin (net.N + 1)) : plan.zE n ≠ net.zR :=
  hfeas.verKinematics.zE_ne_zR h n

end IsFeasibleP2

/-- Equivalence between `P_2` feasibility at constant altitude `z_E[n] = z_0` (`v_z = 0`, `a_z = 0`,
`H_I = H_F = z_0 ∈ [H_min, H_max]`, `0 ≤ P_ver^{ave}`) and `P_1` feasibility of the underlying 2D
flight plan. -/
theorem isFeasibleP2_const_zE_iff {net : RelayNetwork} (z0 : ℝ) (hHI : net.HI = z0)
    (hHF : net.HF = z0) (hmin : net.Hmin ≤ z0) (hmax : z0 ≤ net.Hmax)
    (hv : 0 ≤ net.vMaxZ) (ha : 0 ≤ net.aMaxZ) (hpver : 0 ≤ net.PverAve)
    (plan2 : FlightPlan2D net.N) :
    IsFeasibleP2 net
      { plan2 := plan2, zE := fun _ ↦ z0, vZ := fun _ ↦ 0, aZ := fun _ ↦ 0 } ↔
      IsFeasibleP1 net z0 plan2 := by
  refine ⟨fun h ↦ ⟨h.eavesdrop, h.horKinematics, h.horPower, h.jamming⟩,
    fun h ↦ ⟨h.eavesdrop, h.kinematics, h.horPower, h.jamming, ?_, ?_⟩⟩
  · exact ⟨hHI.symm, hHF.symm, fun _ ↦ by ring, fun _ ↦ hmin, fun _ ↦ hmax,
      fun _ ↦ by ring, rfl, fun _ ↦ by simpa using hv, fun _ ↦ by simpa using ha⟩
  · rw [avgVerPower_eq_sum_mul]; simpa using hpver

end ProblemP2

section Horizontal3DSubproblem

/-- Feasibility predicate for the varying-altitude horizontal trajectory subproblem used in Step 1
of Algorithm 2 when the vertical altitude profile `z_E` is held fixed. -/
structure IsFeasibleHor3Db (net : RelayNetwork) (zE : Fin (net.N + 1) → ℝ)
    (traj : SlackTrajectory2D net.N) (tau0 upsilon0 : Fin (net.N + 1) → ℝ) : Prop where
  /-- Epigraph lower bound `S_1[n] ≤ R̂_D[n]`. -/
  S1_le_hatRateD : ∀ n : Fin (net.N + 1), traj.S1 n ≤ hatRateD net (traj.plan.PE n) (traj.dHatED n)
  /-- Epigraph lower bound `S_2[n] ≤ R̂_{E1}[n]`. -/
  S2_le_hatRateE1 : ∀ n : Fin (net.N + 1), traj.S2 n ≤ hatRateE1 net (traj.dHatSE n) (traj.dHatRE n)
  /-- Epigraph upper bound `S_3[n] ≥ R̂_{E2}[n]`. -/
  hatRateE2_le_S3 : ∀ n : Fin (net.N + 1), hatRateE2 net (traj.dHatRE n) ≤ traj.S3 n
  /-- Difference-of-convex eavesdropping coupling `S_1[n] ≤ S_2[n] - S_3[n]`. -/
  S1_le_S2_sub_S3 : ∀ n : Fin (net.N + 1), traj.S1 n ≤ traj.S2 n - traj.S3 n
  /-- Upper distance slack `d̂_{SE}[n] ≥ d_{SE}[n]`. -/
  distSqSE_le_dHatSE : ∀ n : Fin (net.N + 1), distSqSE net (traj.plan.qE n) (zE n) ≤ traj.dHatSE n
  /-- Upper distance slack `d̂_{RE}[n] ≥ d_{RE}[n]`. -/
  distSqRE_le_dHatRE : ∀ n : Fin (net.N + 1), distSqRE net (traj.plan.qE n) (zE n) ≤ traj.dHatRE n
  /-- Lower distance slack `d̂_{ED}[n] ≤ d_{ED}[n]`. -/
  dHatED_le_distSqED : ∀ n : Fin (net.N + 1), traj.dHatED n ≤ distSqED net (traj.plan.qE n) (zE n)
  /-- Strict positivity of the destination distance slack `d̂_{ED}[n] > 0`. -/
  dHatED_pos : ∀ n : Fin (net.N + 1), 0 < traj.dHatED n
  /-- Horizontal trajectory, velocity, and acceleration kinematics. -/
  kinematics : HasHorizontalKinematics net traj.plan
  /-- Relaxed horizontal propulsion power constraints. -/
  propulsion : IsPropulsionRelaxed net traj.plan traj.upsilon traj.tau tau0 upsilon0
  /-- Peak and nonnegativity constraints on the jamming power profile. -/
  jamming : HasJammingPowerBounds net traj.plan.PE

/-- Feasibility predicate for the repaired convex inner-approximating varying-altitude horizontal
trajectory subproblem using inverse-distance convex surrogates `phiRDLbInv` and `phiRE2UbInv`. -/
structure IsFeasibleHor3DcRepaired (net : RelayNetwork) (zE : Fin (net.N + 1) → ℝ)
    (traj : SlackTrajectory2D net.N) (q0 : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2))
    (dSE0 dRE0 dED0 tau0 upsilon0 : Fin (net.N + 1) → ℝ) : Prop where
  /-- Convex minorant constraint `S_1[n] ≤ φ_{RD}^{lb,inv}[n]`. -/
  S1_le_phiRDLbInv : ∀ n : Fin (net.N + 1),
    traj.S1 n ≤ phiRDLbInv net (traj.plan.PE n) (dED0 n) (traj.dHatED n)
  /-- Tangent lower-bound constraint `S_2[n] ≤ φ_{RE1}^{lb}[n]`. -/
  S2_le_phiRE1Lb : ∀ n : Fin (net.N + 1),
    traj.S2 n ≤ phiRE1Lb net (dSE0 n) (dRE0 n) (traj.dHatSE n) (traj.dHatRE n)
  /-- Convex majorant constraint `φ_{RE2}^{ub,inv}[n] ≤ S_3[n]`. -/
  phiRE2UbInv_le_S3 : ∀ n : Fin (net.N + 1),
    phiRE2UbInv net (dRE0 n) (traj.dHatRE n) ≤ traj.S3 n
  /-- Difference-of-convex eavesdropping coupling `S_1[n] ≤ S_2[n] - S_3[n]`. -/
  S1_le_S2_sub_S3 : ∀ n : Fin (net.N + 1), traj.S1 n ≤ traj.S2 n - traj.S3 n
  /-- Upper distance slack `d̂_{SE}[n] ≥ d_{SE}[n]`. -/
  distSqSE_le_dHatSE : ∀ n : Fin (net.N + 1), distSqSE net (traj.plan.qE n) (zE n) ≤ traj.dHatSE n
  /-- Upper distance slack `d̂_{RE}[n] ≥ d_{RE}[n]`. -/
  distSqRE_le_dHatRE : ∀ n : Fin (net.N + 1), distSqRE net (traj.plan.qE n) (zE n) ≤ traj.dHatRE n
  /-- Linearized lower distance slack `d̂_{ED}[n] ≤ φ_{ued}^{lb}[n]`. -/
  dHatED_le_phiUedLb : ∀ n : Fin (net.N + 1),
    traj.dHatED n ≤ phiUedLb net (q0 n) (zE n) (traj.plan.qE n)
  /-- Strict positivity of the destination distance slack `d̂_{ED}[n] > 0`. -/
  dHatED_pos : ∀ n : Fin (net.N + 1), 0 < traj.dHatED n
  /-- Horizontal trajectory, velocity, and acceleration kinematics. -/
  kinematics : HasHorizontalKinematics net traj.plan
  /-- Relaxed horizontal propulsion power constraints. -/
  propulsion : IsPropulsionRelaxed net traj.plan traj.upsilon traj.tau tau0 upsilon0
  /-- Peak and nonnegativity constraints on the jamming power profile. -/
  jamming : HasJammingPowerBounds net traj.plan.PE

/-- Inner-approximation soundness for the varying-altitude horizontal SCA subproblem: any point
feasible for `IsFeasibleHor3DcRepaired` is feasible for `IsFeasibleHor3Db`. -/
theorem isFeasibleHor3DcRepaired_to_Hor3Db {net : RelayNetwork} (h : net.IsWellFormed)
    {zE : Fin (net.N + 1) → ℝ} (hz0 : ∀ n : Fin (net.N + 1), zE n ≠ 0)
    (hzR : ∀ n : Fin (net.N + 1), zE n ≠ net.zR)
    {traj : SlackTrajectory2D net.N} {q0 : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)}
    {dSE0 dRE0 dED0 tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hdSE0 : ∀ n : Fin (net.N + 1), 0 < dSE0 n) (hdRE0 : ∀ n : Fin (net.N + 1), 0 < dRE0 n)
    (hdED0 : ∀ n : Fin (net.N + 1), 0 < dED0 n)
    (hfeas : IsFeasibleHor3DcRepaired net zE traj q0 dSE0 dRE0 dED0 tau0 upsilon0) :
    IsFeasibleHor3Db net zE traj tau0 upsilon0 := by
  have hdSE_pos : ∀ n : Fin (net.N + 1), 0 < traj.dHatSE n := fun n ↦
    (distSqSE_pos net (traj.plan.qE n) (hz0 n)).trans_le (hfeas.distSqSE_le_dHatSE n)
  have hdRE_pos : ∀ n : Fin (net.N + 1), 0 < traj.dHatRE n := fun n ↦
    (distSqRE_pos net (traj.plan.qE n) (hzR n)).trans_le (hfeas.distSqRE_le_dHatRE n)
  refine ⟨?_, ?_, ?_, hfeas.S1_le_S2_sub_S3, hfeas.distSqSE_le_dHatSE, hfeas.distSqRE_le_dHatRE,
    ?_, hfeas.dHatED_pos, hfeas.kinematics, hfeas.propulsion, hfeas.jamming⟩
  · exact fun n ↦ (hfeas.S1_le_phiRDLbInv n).trans
      (phiRDLbInv_le_hatRateD h (hfeas.jamming.nonneg n) (hdED0 n) (hfeas.dHatED_pos n))
  · exact fun n ↦ (hfeas.S2_le_phiRE1Lb n).trans
      (phiRE1Lb_le_hatRateE1 h (hdSE0 n) (hdRE0 n) (hdSE_pos n) (hdRE_pos n))
  · exact fun n ↦ (hatRateE2_le_phiRE2UbInv h (hdRE0 n) (hdRE_pos n)).trans
      (hfeas.phiRE2UbInv_le_S3 n)
  · exact fun n ↦ (hfeas.dHatED_le_phiUedLb n).trans
      (phiUedLb_le_distSqED net (q0 n) (zE n) (traj.plan.qE n))

/-- Self-tightness of the repaired varying-altitude horizontal SCA subproblem: any feasible point
of `IsFeasibleHor3Db` is feasible for `IsFeasibleHor3DcRepaired` when expanded around itself. -/
theorem isFeasibleHor3Db_to_Hor3DcRepaired_self {net : RelayNetwork}
    {zE : Fin (net.N + 1) → ℝ} {traj : SlackTrajectory2D net.N}
    {tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hfeas : IsFeasibleHor3Db net zE traj tau0 upsilon0) :
    IsFeasibleHor3DcRepaired net zE traj traj.plan.qE
      traj.dHatSE traj.dHatRE traj.dHatED tau0 upsilon0 := by
  refine ⟨?_, ?_, ?_, hfeas.S1_le_S2_sub_S3, hfeas.distSqSE_le_dHatSE, hfeas.distSqRE_le_dHatRE,
    ?_, hfeas.dHatED_pos, hfeas.kinematics, hfeas.propulsion, hfeas.jamming⟩
  · intro n; rw [phiRDLbInv_self]; exact hfeas.S1_le_hatRateD n
  · intro n; rw [phiRE1Lb_self]; exact hfeas.S2_le_hatRateE1 n
  · intro n; rw [phiRE2UbInv_self]; exact hfeas.hatRateE2_le_S3 n
  · intro n; rw [phiUedLb_self]; exact hfeas.dHatED_le_distSqED n

/-- Any 3D flight plan feasible for `P_2` lifts to a feasible point of the varying-altitude
horizontal subproblem with equal objective value. -/
theorem isFeasibleP2_to_Hor3Db {net : RelayNetwork} (h : net.IsWellFormed)
    {plan : FlightPlan3D net.N} (hfeas : IsFeasibleP2 net plan) :
    ∃ (traj : SlackTrajectory2D net.N) (tau0 upsilon0 : Fin (net.N + 1) → ℝ),
      traj.plan = plan.plan2 ∧
        IsFeasibleHor3Db net plan.zE traj tau0 upsilon0 ∧
          avgSlackObjective2D net traj =
            avgEavesdropRate net plan.plan2.qE plan.zE plan.plan2.PE := by
  obtain ⟨upsilon, tau, hprop⟩ := propulsionRelaxed_of_horPower h hfeas.horPower
  let traj : SlackTrajectory2D net.N :=
    { plan := plan.plan2
      S1 := fun n ↦ rateD net (plan.plan2.qE n) (plan.zE n) (plan.plan2.PE n)
      S2 := fun n ↦ rateE1 net (plan.plan2.qE n) (plan.zE n)
      S3 := fun n ↦ rateE2 net (plan.plan2.qE n) (plan.zE n)
      dHatSE := fun n ↦ distSqSE net (plan.plan2.qE n) (plan.zE n)
      dHatRE := fun n ↦ distSqRE net (plan.plan2.qE n) (plan.zE n)
      dHatED := fun n ↦ distSqED net (plan.plan2.qE n) (plan.zE n)
      upsilon := upsilon, tau := tau }
  refine ⟨traj, tau, upsilon, rfl, ⟨?_, ?_, ?_, ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun n ↦ distSqED_pos net (plan.plan2.qE n) (hfeas.zE_ne_zero h n),
    hfeas.horKinematics, hprop, hfeas.jamming⟩,
    by rw [avgSlackObjective2D_def, avgEavesdropRate_def]⟩
  · intro n; rw [hatRateD_distSqED]
  · intro n; rw [hatRateE1_distSq]
  · intro n; rw [hatRateE2_distSq]
  · intro n
    have hev := hfeas.eavesdrop n
    rw [rateE_eq_sub h (plan.plan2.qE n) (hfeas.zE_ne_zero h n) (hfeas.zE_ne_zR h n)] at hev
    exact hev

/-- A feasible point of the varying-altitude horizontal subproblem yields a `P_2`-feasible 3D
flight plan when paired with feasible vertical kinematics and power and tight epigraph,
destination-distance, relay-distance, and horizontal-speed slacks. -/
theorem isFeasibleHor3Db_to_P2_of_tight {net : RelayNetwork} (h : net.IsWellFormed)
    {zE vZ aZ : Fin (net.N + 1) → ℝ} {traj : SlackTrajectory2D net.N}
    {tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hfeas : IsFeasibleHor3Db net zE traj tau0 upsilon0)
    (hverKin : HasVerticalKinematics net { plan2 := traj.plan, zE := zE, vZ := vZ, aZ := aZ })
    (hverPow : avgVerPower net vZ ≤ net.PverAve)
    (hS1 : ∀ n : Fin (net.N + 1), traj.S1 n = hatRateD net (traj.plan.PE n) (traj.dHatED n))
    (hdED : ∀ n : Fin (net.N + 1), traj.dHatED n = distSqED net (traj.plan.qE n) (zE n))
    (hdRE : ∀ n : Fin (net.N + 1), traj.dHatRE n = distSqRE net (traj.plan.qE n) (zE n))
    (hups : ∀ n : Fin (net.N + 1), traj.upsilon n = ‖traj.plan.vXY n‖) :
    IsFeasibleP2 net { plan2 := traj.plan, zE := zE, vZ := vZ, aZ := aZ } := by
  refine ⟨?_, hfeas.kinematics, horPower_of_propulsionRelaxed h hfeas.propulsion hups,
    hfeas.jamming, hverKin, hverPow⟩
  intro n
  have hz0 : zE n ≠ 0 := hverKin.zE_ne_zero h n
  have hzR : zE n ≠ net.zR := hverKin.zE_ne_zR h n
  have hRD : rateD net (traj.plan.qE n) (zE n) (traj.plan.PE n) = traj.S1 n := by
    rw [hS1 n, hdED n, hatRateD_distSqED]
  have hRE1 : traj.S2 n ≤ rateE1 net (traj.plan.qE n) (zE n) :=
    (hfeas.S2_le_hatRateE1 n).trans (hatRateE1_le_rateE1 h (traj.plan.qE n) hz0 hzR
      (hfeas.distSqSE_le_dHatSE n) (hfeas.distSqRE_le_dHatRE n))
  have hRE2 : rateE2 net (traj.plan.qE n) (zE n) ≤ traj.S3 n := by
    have hle := hfeas.hatRateE2_le_S3 n; rw [hdRE n, hatRateE2_distSq] at hle; exact hle
  rw [rateE_eq_sub h (traj.plan.qE n) hz0 hzR]
  linarith [hfeas.S1_le_S2_sub_S3 n]

end Horizontal3DSubproblem

section SubproblemP2_12

/-- Vertical-slack squared distance `d̃_{ED}(q_E, z_h) = ‖q_E - q_D‖² + z_h`. -/
noncomputable def tildeDistSqED (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh : ℝ) :
    ℝ :=
  ‖qE - net.qD‖ ^ 2 + zh

theorem tildeDistSqED_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh : ℝ) :
    tildeDistSqED net qE zh = ‖qE - net.qD‖ ^ 2 + zh := by rfl

@[simp, grind =]
theorem tildeDistSqED_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh : ℝ) :
    tildeDistSqED net qE zh = ‖qE - net.qD‖ ^ 2 + zh := by rfl

/-- Vertical-slack squared distance `d̃_{SE}(q_E, z_h) = ‖q_E - q_S‖² + z_h`. -/
noncomputable def tildeDistSqSE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh : ℝ) :
    ℝ :=
  ‖qE - net.qS‖ ^ 2 + zh

theorem tildeDistSqSE_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh : ℝ) :
    tildeDistSqSE net qE zh = ‖qE - net.qS‖ ^ 2 + zh := by rfl

@[simp, grind =]
theorem tildeDistSqSE_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh : ℝ) :
    tildeDistSqSE net qE zh = ‖qE - net.qS‖ ^ 2 + zh := by rfl

/-- Vertical-slack squared distance `d̃_{RE}(q_E, z_{ER}) = ‖q_E - q_R‖² + z_{ER}`. -/
noncomputable def tildeDistSqRE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zER : ℝ) :
    ℝ :=
  ‖qE - net.qR‖ ^ 2 + zER

theorem tildeDistSqRE_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zER : ℝ) :
    tildeDistSqRE net qE zER = ‖qE - net.qR‖ ^ 2 + zER := by rfl

@[simp, grind =]
theorem tildeDistSqRE_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zER : ℝ) :
    tildeDistSqRE net qE zER = ‖qE - net.qR‖ ^ 2 + zER := by rfl

/-- Vertical-slack destination achievable rate `R̃_D(q_E, z_h, P_E)`. -/
noncomputable def tildeRateD (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh PE : ℝ) :
    ℝ :=
  hatRateD net PE (tildeDistSqED net qE zh)

theorem tildeRateD_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh PE : ℝ) :
    tildeRateD net qE zh PE =
      Real.logb 2
        (1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
          ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq +
            PE * net.beta0 / (‖qE - net.qD‖ ^ 2 + zh))) := by
  rw [tildeRateD, hatRateD_def, tildeDistSqED_apply]

@[simp, grind =]
theorem tildeRateD_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh PE : ℝ) :
    tildeRateD net qE zh PE =
      Real.logb 2
        (1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
          ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq +
            PE * net.beta0 / (‖qE - net.qD‖ ^ 2 + zh))) :=
  tildeRateD_def net qE zh PE

/-- Vertical-slack convex eavesdropper rate component `R̃_{E1}(q_E, z_h, z_{ER})`. -/
noncomputable def tildeRateE1 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh zER : ℝ) :
    ℝ :=
  hatRateE1 net (tildeDistSqSE net qE zh) (tildeDistSqRE net qE zER)

theorem tildeRateE1_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh zER : ℝ) :
    tildeRateE1 net qE zh zER =
      Real.logb 2
        (1 + net.beta0 * relayAmpSq net / (‖qE - net.qR‖ ^ 2 + zER) +
          net.rhoS *
            (Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
              ((‖qE - net.qS‖ ^ 2 + zh) * distSqSR net * (‖qE - net.qR‖ ^ 2 + zER))) +
              net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * (‖qE - net.qR‖ ^ 2 + zER)) +
              net.beta0 / (‖qE - net.qS‖ ^ 2 + zh))) := by
  rw [tildeRateE1, hatRateE1_def, tildeDistSqSE_apply, tildeDistSqRE_apply]

@[simp, grind =]
theorem tildeRateE1_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zh zER : ℝ) :
    tildeRateE1 net qE zh zER =
      Real.logb 2
        (1 + net.beta0 * relayAmpSq net / (‖qE - net.qR‖ ^ 2 + zER) +
          net.rhoS *
            (Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
              ((‖qE - net.qS‖ ^ 2 + zh) * distSqSR net * (‖qE - net.qR‖ ^ 2 + zER))) +
              net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * (‖qE - net.qR‖ ^ 2 + zER)) +
              net.beta0 / (‖qE - net.qS‖ ^ 2 + zh))) :=
  tildeRateE1_def net qE zh zER

/-- Vertical-slack eavesdropper rate component `R̃_{E2}(q_E, z_{ER})`. -/
noncomputable def tildeRateE2 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zER : ℝ) :
    ℝ :=
  hatRateE2 net (tildeDistSqRE net qE zER)

theorem tildeRateE2_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zER : ℝ) :
    tildeRateE2 net qE zER =
      Real.logb 2 (1 + net.beta0 * relayAmpSq net / (‖qE - net.qR‖ ^ 2 + zER)) := by
  rw [tildeRateE2, hatRateE2_def, tildeDistSqRE_apply]

@[simp, grind =]
theorem tildeRateE2_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zER : ℝ) :
    tildeRateE2 net qE zER =
      Real.logb 2 (1 + net.beta0 * relayAmpSq net / (‖qE - net.qR‖ ^ 2 + zER)) :=
  tildeRateE2_def net qE zER

private theorem tildeRateD_eq_hatRateD (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zh PE : ℝ) :
    tildeRateD net qE zh PE = hatRateD net PE (tildeDistSqED net qE zh) := rfl

private theorem tildeRateE1_eq_hatRateE1 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zh zER : ℝ) :
    tildeRateE1 net qE zh zER =
      hatRateE1 net (tildeDistSqSE net qE zh) (tildeDistSqRE net qE zER) := rfl

private theorem tildeRateE2_eq_hatRateE2 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zER : ℝ) :
    tildeRateE2 net qE zER = hatRateE2 net (tildeDistSqRE net qE zER) := rfl

private theorem tildeDistSqED_sq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    tildeDistSqED net qE (zE ^ 2) = distSqED net qE zE := rfl

private theorem tildeDistSqSE_sq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    tildeDistSqSE net qE (zE ^ 2) = distSqSE net qE zE := rfl

private theorem tildeDistSqRE_sq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    tildeDistSqRE net qE ((zE - net.zR) ^ 2) = distSqRE net qE zE := rfl

/-- Average epigraph slack objective `Θ_2 = (1 / N) ∑_{n=0}^N S_4[n]` for vertical trajectory
Subproblem 3 (`P_{2.1}`, `P_{2.2}`, and `P_{2.3}`). -/
noncomputable def avgSlackObjective3D (net : RelayNetwork) (traj : SlackTrajectory3D net.N) : ℝ :=
  (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), traj.S4 n

theorem avgSlackObjective3D_def (net : RelayNetwork) (traj : SlackTrajectory3D net.N) :
    avgSlackObjective3D net traj = (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), traj.S4 n := by rfl

@[simp, grind =]
theorem avgSlackObjective3D_apply (net : RelayNetwork) (traj : SlackTrajectory3D net.N) :
    avgSlackObjective3D net traj = (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), traj.S4 n := by rfl

/-- Feasibility predicate for vertical trajectory Subproblem `P_{2.1}` with fixed horizontal
trajectory `q_E` and jamming power `P_E`. -/
structure IsFeasibleP2_1 (net : RelayNetwork) (plan : FlightPlan3D net.N) : Prop where
  /-- Successful eavesdropping constraint `R_D[n] ≤ R_E[n]` in every slot. -/
  eavesdrop : ∀ n : Fin (net.N + 1),
    rateD net (plan.plan2.qE n) (plan.zE n) (plan.plan2.PE n) ≤
      rateE net (plan.plan2.qE n) (plan.zE n)
  /-- Vertical trajectory, velocity, and acceleration kinematics. -/
  verKinematics : HasVerticalKinematics net plan
  /-- Average vertical propulsion power budget over slots `1, ..., N`. -/
  verPower : avgVerPower net plan.vZ ≤ net.PverAve

/-- Any `P_2`-feasible 3D flight plan is feasible for Subproblem `P_{2.1}`. -/
theorem isFeasibleP2_to_P2_1 {net : RelayNetwork} {plan : FlightPlan3D net.N}
    (hfeas : IsFeasibleP2 net plan) : IsFeasibleP2_1 net plan :=
  ⟨hfeas.eavesdrop, hfeas.verKinematics, hfeas.verPower⟩

/-- Feasibility predicate for the slack-variable vertical trajectory subproblem `P_{2.2}`. -/
structure IsFeasibleP2_2 (net : RelayNetwork) (traj : SlackTrajectory3D net.N) : Prop where
  /-- Epigraph lower bound `S_4[n] ≤ R̃_D[n]`. -/
  S4_le_tildeRateD : ∀ n : Fin (net.N + 1),
    traj.S4 n ≤ tildeRateD net (traj.plan3.plan2.qE n) (traj.zh n) (traj.plan3.plan2.PE n)
  /-- Epigraph lower bound `S_5[n] ≤ R̃_{E1}[n]`. -/
  S5_le_tildeRateE1 : ∀ n : Fin (net.N + 1),
    traj.S5 n ≤ tildeRateE1 net (traj.plan3.plan2.qE n) (traj.zh n) (traj.zER n)
  /-- Epigraph upper bound `S_6[n] ≥ R̃_{E2}[n]`. -/
  tildeRateE2_le_S6 : ∀ n : Fin (net.N + 1),
    tildeRateE2 net (traj.plan3.plan2.qE n) (traj.zER n) ≤ traj.S6 n
  /-- Difference-of-convex eavesdropping coupling `S_4[n] ≤ S_5[n] - S_6[n]`. -/
  S4_le_S5_sub_S6 : ∀ n : Fin (net.N + 1), traj.S4 n ≤ traj.S5 n - traj.S6 n
  /-- Altitude-squared lower slack `z_h[n] ≤ z_E[n]^2`. -/
  zh_le_zE_sq : ∀ n : Fin (net.N + 1), traj.zh n ≤ traj.plan3.zE n ^ 2
  /-- Relative-height-squared upper slack `(z_E[n] - z_R)^2 ≤ z_{ER}[n]`. -/
  zER_ge_sub_sq : ∀ n : Fin (net.N + 1), (traj.plan3.zE n - net.zR) ^ 2 ≤ traj.zER n
  /-- Strict positivity of the altitude-squared slack `z_h[n] > 0`. -/
  zh_pos : ∀ n : Fin (net.N + 1), 0 < traj.zh n
  /-- Vertical trajectory, velocity, and acceleration kinematics. -/
  verKinematics : HasVerticalKinematics net traj.plan3
  /-- Average vertical propulsion power budget over slots `1, ..., N`. -/
  verPower : avgVerPower net traj.plan3.vZ ≤ net.PverAve

/-- Any `P_{2.1}`-feasible 3D flight plan lifts to a feasible point of `P_{2.2}` with equal
objective value. -/
theorem isFeasibleP2_1_to_P2_2 {net : RelayNetwork} (h : net.IsWellFormed)
    {plan : FlightPlan3D net.N} (hfeas : IsFeasibleP2_1 net plan) :
    ∃ traj : SlackTrajectory3D net.N,
      traj.plan3 = plan ∧
        IsFeasibleP2_2 net traj ∧
          avgSlackObjective3D net traj =
            avgEavesdropRate net plan.plan2.qE plan.zE plan.plan2.PE := by
  let traj : SlackTrajectory3D net.N :=
    { plan3 := plan
      S4 := fun n ↦ rateD net (plan.plan2.qE n) (plan.zE n) (plan.plan2.PE n)
      S5 := fun n ↦ rateE1 net (plan.plan2.qE n) (plan.zE n)
      S6 := fun n ↦ rateE2 net (plan.plan2.qE n) (plan.zE n)
      zh := fun n ↦ plan.zE n ^ 2
      zER := fun n ↦ (plan.zE n - net.zR) ^ 2 }
  refine ⟨traj, rfl, ⟨?_, ?_, ?_, ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun n ↦ sq_pos_of_ne_zero (hfeas.verKinematics.zE_ne_zero h n),
    hfeas.verKinematics, hfeas.verPower⟩,
    by rw [avgSlackObjective3D_def, avgEavesdropRate_def]⟩
  · intro n; rw [tildeRateD_eq_hatRateD, tildeDistSqED_sq, hatRateD_distSqED]
  · intro n; rw [tildeRateE1_eq_hatRateE1, tildeDistSqSE_sq, tildeDistSqRE_sq, hatRateE1_distSq]
  · intro n; rw [tildeRateE2_eq_hatRateE2, tildeDistSqRE_sq, hatRateE2_distSq]
  · intro n
    have hev := hfeas.eavesdrop n
    rw [rateE_eq_sub h (plan.plan2.qE n) (hfeas.verKinematics.zE_ne_zero h n)
      (hfeas.verKinematics.zE_ne_zR h n)] at hev
    exact hev

/-- A `P_{2.2}`-feasible slack trajectory projects to a `P_{2.1}`-feasible 3D flight plan whenever
the `S_4`, `z_h`, and `z_{ER}` slack constraints are tight in every slot. -/
theorem isFeasibleP2_2_to_P2_1_of_tight {net : RelayNetwork} (h : net.IsWellFormed)
    {traj : SlackTrajectory3D net.N} (hfeas : IsFeasibleP2_2 net traj)
    (hS4 : ∀ n : Fin (net.N + 1),
      traj.S4 n = tildeRateD net (traj.plan3.plan2.qE n) (traj.zh n) (traj.plan3.plan2.PE n))
    (hzh : ∀ n : Fin (net.N + 1), traj.zh n = traj.plan3.zE n ^ 2)
    (hzER : ∀ n : Fin (net.N + 1), traj.zER n = (traj.plan3.zE n - net.zR) ^ 2) :
    IsFeasibleP2_1 net traj.plan3 := by
  refine ⟨?_, hfeas.verKinematics, hfeas.verPower⟩
  intro n
  have hz0 := hfeas.verKinematics.zE_ne_zero h n
  have hzR := hfeas.verKinematics.zE_ne_zR h n
  have hRD : rateD net (traj.plan3.plan2.qE n) (traj.plan3.zE n) (traj.plan3.plan2.PE n) =
      traj.S4 n := by rw [hS4 n, hzh n, tildeRateD_eq_hatRateD, tildeDistSqED_sq, hatRateD_distSqED]
  have hRE1 : traj.S5 n ≤ rateE1 net (traj.plan3.plan2.qE n) (traj.plan3.zE n) := by
    have hle := hfeas.S5_le_tildeRateE1 n
    rw [hzh n, hzER n, tildeRateE1_eq_hatRateE1, tildeDistSqSE_sq, tildeDistSqRE_sq,
      hatRateE1_distSq] at hle; exact hle
  have hRE2 : rateE2 net (traj.plan3.plan2.qE n) (traj.plan3.zE n) ≤ traj.S6 n := by
    have hle := hfeas.tildeRateE2_le_S6 n
    rw [hzER n, tildeRateE2_eq_hatRateE2, tildeDistSqRE_sq, hatRateE2_distSq] at hle; exact hle
  rw [rateE_eq_sub h (traj.plan3.plan2.qE n) hz0 hzR]
  linarith [hfeas.S4_le_S5_sub_S6 n]

end SubproblemP2_12

end Papers.arxiv_2407_07314
