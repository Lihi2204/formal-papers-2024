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
public import Papers.arxiv_2407_07314.PowerSubproblem
public import Papers.arxiv_2407_07314.Problem2D
public import Papers.arxiv_2407_07314.Problem3D
public import Papers.arxiv_2407_07314.VerticalSurrogates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Coordinate Descent Algorithms, Non-Vacuity Witnesses, and Discrepancy Counterexamples

This module formalizes the joint alternating / block coordinate descent (BCD) successive convex
approximation (SCA) iteration frameworks of **Algorithm 1** (2D trajectory + jamming power,
Section IV-B) and **Algorithm 2** (3D trajectory + jamming power, Section V), proves monotone
ascent and convergence of the average eavesdropping rate `Θ` along both algorithms, verifies joint
feasibility of all problem formulations on a concrete multi-slot 3D relay network, and provides
genuine-carrier counterexamples witnessing every source discrepancy recorded in
`Papers/arxiv_2407_07314/README.md` (`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2407_07314.IsAlgorithm1Step`,
  `Papers.arxiv_2407_07314.isFeasibleP1_of_algorithm1`,
  `Papers.arxiv_2407_07314.avgEavesdropRate_monotone_algorithm1`,
  `Papers.arxiv_2407_07314.avgEavesdropRate_tendsto_algorithm1`:
  two-block alternating SCA step predicate for Algorithm 1 (repaired convex horizontal trajectory
  step `IsFeasibleP1_1cRepaired` followed by convex jamming power step `IsFeasibleP1_2a`),
  inductive `P_1` feasibility preservation, monotone AER ascent, and AER convergence.
* `Papers.arxiv_2407_07314.IsAlgorithm2Step`,
  `Papers.arxiv_2407_07314.isFeasibleP2_of_algorithm2`,
  `Papers.arxiv_2407_07314.avgEavesdropRate_monotone_algorithm2`,
  `Papers.arxiv_2407_07314.avgEavesdropRate_tendsto_algorithm2`:
  three-block BCD-SCA step predicate for Algorithm 2 (repaired convex horizontal step
  `IsFeasibleHor3DcRepaired`, repaired convex vertical step `IsFeasibleP2_3Repaired`, and convex
  jamming power step `IsFeasibleP1_2a`), inductive `P_2` feasibility preservation, monotone AER
  ascent, and AER convergence.
* `Papers.arxiv_2407_07314.benchmark3DNetwork`,
  `Papers.arxiv_2407_07314.benchmark3DNetwork_wellFormed`,
  `Papers.arxiv_2407_07314.benchmark2DNetwork_feasible`,
  `Papers.arxiv_2407_07314.benchmark3DNetwork_feasible`:
  concrete non-degenerate multi-slot relay network witnesses verifying joint feasibility of `P_1`,
  `P_{1.1a}`, `P_{1.1b}`, `P_{1.1c}^{\mathrm{rep}}`, `IsAlgorithm1Step`, `P_2`, `P_{2.1}`,
  `P_{2.2}`, `P_{2.3}^{\mathrm{rep}}`, `Hor3Db`, `Hor3Dc^{\mathrm{rep}}`, and `IsAlgorithm2Step`.
* `Papers.arxiv_2407_07314.errata_power_tau_paper_exponent_counterexample`,
  `Papers.arxiv_2407_07314.errata_phiTauLb_missing_sq_counterexample`,
  `Papers.arxiv_2407_07314.errata_phiRE1Lb_paper_not_minorant_counterexample`,
  `Papers.arxiv_2407_07314.errata_P1_1c_paper_not_inner_approx_counterexample`,
  `Papers.arxiv_2407_07314.errata_varsigmaRE1Lb_paper_not_minorant_counterexample`,
  `Papers.arxiv_2407_07314.errata_P2_3_paper_not_inner_approx_counterexample`,
  `Papers.arxiv_2407_07314.errata_initLinear_paper_denom_counterexample`,
  `Papers.arxiv_2407_07314.errata_hatRateE1_paper_rhoS_counterexample`,
  `Papers.arxiv_2407_07314.errata_speed_slack_loose_counterexample`:
  machine-checked counterexamples on `benchmark3DNetwork` and `benchmarkPowerNetwork` witnessing
  each mathematical discrepancy in `arXiv:2407.07314v1`.

## Source correspondence

Read against `double0629.tex` (`arXiv:2407.07314v1`):

* Algorithm 1 (Section IV-B, lines 767–781): `IsAlgorithm1Step`,
  `isFeasibleP1_of_algorithm1`, `avgEavesdropRate_monotone_algorithm1`,
  `avgEavesdropRate_tendsto_algorithm1`.
* Algorithm 2 and BCD-SCA convergence (Section V-A, lines 913–948): `IsAlgorithm2Step`,
  `isFeasibleP2_of_algorithm2`, `avgEavesdropRate_monotone_algorithm2`,
  `avgEavesdropRate_tendsto_algorithm2`.

## Formalization Notes

See `Papers/arxiv_2407_07314/README.md` (`## Formalization Notes`) and the `ErrataCounterexamples`
section below.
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

private theorem distSqRD_eq (net : RelayNetwork) :
    distSqRD net = ‖net.qR - net.qD‖ ^ 2 + net.zR ^ 2 := rfl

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

private theorem avgSlackObjective2D_le_avgEavesdropRate {net : RelayNetwork} (h : net.IsWellFormed)
    {zE : Fin (net.N + 1) → ℝ} (hz0 : ∀ n : Fin (net.N + 1), zE n ≠ 0)
    {traj : SlackTrajectory2D net.N} {tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hfeas : IsFeasibleHor3Db net zE traj tau0 upsilon0) :
    avgSlackObjective2D net traj ≤
      avgEavesdropRate net traj.plan.qE zE traj.plan.PE := by
  rw [avgSlackObjective2D_def, avgEavesdropRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
  exact (hfeas.S1_le_hatRateD n).trans
    (hatRateD_le_rateD h (traj.plan.qE n) (hz0 n) (hfeas.jamming.nonneg n)
      (hfeas.dHatED_pos n) (hfeas.dHatED_le_distSqED n))

private theorem tildeRateD_eq_hatRateD (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zh PE : ℝ) :
    tildeRateD net qE zh PE = hatRateD net PE (tildeDistSqED net qE zh) := by
  rw [tildeRateD_def, hatRateD_def, tildeDistSqED_apply]

private theorem tildeRateE1_eq_hatRateE1 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zh zER : ℝ) :
    tildeRateE1 net qE zh zER =
      hatRateE1 net (tildeDistSqSE net qE zh) (tildeDistSqRE net qE zER) := by
  rw [tildeRateE1_def, hatRateE1_def, tildeDistSqSE_apply, tildeDistSqRE_apply]

private theorem tildeRateE2_eq_hatRateE2 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zER : ℝ) :
    tildeRateE2 net qE zER = hatRateE2 net (tildeDistSqRE net qE zER) := by
  rw [tildeRateE2_def, hatRateE2_def, tildeDistSqRE_apply]

private theorem avgSlackObjective3D_le_avgEavesdropRate {net : RelayNetwork} (h : net.IsWellFormed)
    {traj : SlackTrajectory3D net.N}
    (hPE : ∀ n : Fin (net.N + 1), 0 ≤ traj.plan3.plan2.PE n)
    (hfeas : IsFeasibleP2_2 net traj) :
    avgSlackObjective3D net traj ≤
      avgEavesdropRate net traj.plan3.plan2.qE traj.plan3.zE traj.plan3.plan2.PE := by
  rw [avgSlackObjective3D_def, avgEavesdropRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
  have hz0 := hfeas.verKinematics.zE_ne_zero h n
  have hdPos : 0 < tildeDistSqED net (traj.plan3.plan2.qE n) (traj.zh n) := by
    rw [tildeDistSqED_apply]; linarith [sq_nonneg ‖traj.plan3.plan2.qE n - net.qD‖, hfeas.zh_pos n]
  have hdLe : tildeDistSqED net (traj.plan3.plan2.qE n) (traj.zh n) ≤
      distSqED net (traj.plan3.plan2.qE n) (traj.plan3.zE n) := by
    rw [tildeDistSqED_apply, distSqED_eq]; linarith [hfeas.zh_le_zE_sq n]
  have h1 := hfeas.S4_le_tildeRateD n
  rw [tildeRateD_eq_hatRateD] at h1
  exact h1.trans (hatRateD_le_rateD h (traj.plan3.plan2.qE n) hz0 (hPE n) hdPos hdLe)

end PrivateHelpers

section Algorithm1AndAlgorithm2

/-- Single alternating optimization step of **Algorithm 1** at fixed altitude `zE`:
1. Given current feasible `plan`, lift to `traj0` at `plan` and obtain an updated horizontal
   trajectory `traj1` with fixed jamming power `traj1.plan.PE = plan.PE` feasible for the repaired
   convex SCA subproblem `IsFeasibleP1_1cRepaired` (with tight speed slack `υ_n = ‖v_{xy}[n]‖` so
   exact horizontal propulsion power is preserved) that does not decrease `Θ_1`.
2. Given the updated horizontal trajectory `traj1.plan.qE`, obtain an updated jamming power
   schedule `plan'.PE` feasible for `IsFeasibleP1_2a` that does not decrease `Θ^{lb}`, keeping the
   horizontal kinematics `(qE, vXY, aXY)` from `traj1.plan`. -/
def IsAlgorithm1Step (net : RelayNetwork) (zE : ℝ)
    (plan plan' : FlightPlan2D net.N) : Prop :=
  ∃ (traj0 traj1 : SlackTrajectory2D net.N) (tau0 upsilon0 : Fin (net.N + 1) → ℝ),
    traj0.plan = plan ∧
    IsFeasibleP1_1b net zE traj0 tau0 upsilon0 ∧
    avgSlackObjective2D net traj0 = avgEavesdropRate net plan.qE (fun _ ↦ zE) plan.PE ∧
    traj1.plan.PE = plan.PE ∧
    IsFeasibleP1_1cRepaired net zE traj1 traj0.plan.qE
      traj0.dHatSE traj0.dHatRE traj0.dHatED tau0 upsilon0 ∧
    (∀ n : Fin (net.N + 1), traj1.upsilon n = ‖traj1.plan.vXY n‖) ∧
    avgSlackObjective2D net traj0 ≤ avgSlackObjective2D net traj1 ∧
    plan'.qE = traj1.plan.qE ∧
    plan'.vXY = traj1.plan.vXY ∧
    plan'.aXY = traj1.plan.aXY ∧
    IsFeasibleP1_2a net traj1.plan.qE (fun _ ↦ zE) plan.PE plan'.PE ∧
    avgRateDLb net traj1.plan.qE (fun _ ↦ zE) plan.PE plan.PE ≤
      avgRateDLb net traj1.plan.qE (fun _ ↦ zE) plan.PE plan'.PE

/-- Definitional characterization of `IsAlgorithm1Step`. -/
theorem isAlgorithm1Step_def (net : RelayNetwork) (zE : ℝ)
    (plan plan' : FlightPlan2D net.N) :
    IsAlgorithm1Step net zE plan plan' ↔
      ∃ (traj0 traj1 : SlackTrajectory2D net.N) (tau0 upsilon0 : Fin (net.N + 1) → ℝ),
        traj0.plan = plan ∧
        IsFeasibleP1_1b net zE traj0 tau0 upsilon0 ∧
        avgSlackObjective2D net traj0 = avgEavesdropRate net plan.qE (fun _ ↦ zE) plan.PE ∧
        traj1.plan.PE = plan.PE ∧
        IsFeasibleP1_1cRepaired net zE traj1 traj0.plan.qE
          traj0.dHatSE traj0.dHatRE traj0.dHatED tau0 upsilon0 ∧
        (∀ n : Fin (net.N + 1), traj1.upsilon n = ‖traj1.plan.vXY n‖) ∧
        avgSlackObjective2D net traj0 ≤ avgSlackObjective2D net traj1 ∧
        plan'.qE = traj1.plan.qE ∧
        plan'.vXY = traj1.plan.vXY ∧
        plan'.aXY = traj1.plan.aXY ∧
        IsFeasibleP1_2a net traj1.plan.qE (fun _ ↦ zE) plan.PE plan'.PE ∧
        avgRateDLb net traj1.plan.qE (fun _ ↦ zE) plan.PE plan.PE ≤
          avgRateDLb net traj1.plan.qE (fun _ ↦ zE) plan.PE plan'.PE := by rfl

/-- Every iterate of **Algorithm 1** starting from a `P_1`-feasible 2D flight plan remains
`P_1`-feasible. -/
theorem isFeasibleP1_of_algorithm1 {net : RelayNetwork} (h : net.IsWellFormed) {zE : ℝ}
    (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR) {seq : ℕ → FlightPlan2D net.N}
    (h0 : IsFeasibleP1 net zE (seq 0))
    (hstep : ∀ k, IsAlgorithm1Step net zE (seq k) (seq (k + 1))) :
    ∀ k, IsFeasibleP1 net zE (seq k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨traj0, traj1, tau0, upsilon0, _, h0b, _, _, h1c, hups, _,
      hq, hv, ha, hp12a, _⟩ := hstep k
    have h1b : IsFeasibleP1_1b net zE traj1 tau0 upsilon0 :=
      isFeasibleP1_1cRepaired_to_P1_1b h hz0 hzR
        (fun n ↦ (distSqSE_pos net _ hz0).trans_le (h0b.distSqSE_le_dHatSE n))
        (fun n ↦ (distSqRE_pos net _ hzR).trans_le (h0b.distSqRE_le_dHatRE n))
        h0b.dHatED_pos h1c
    have hp12 : IsFeasibleP1_2 net traj1.plan.qE (fun _ ↦ zE) (seq (k + 1)).PE :=
      isFeasibleP1_2a_to_P1_2 h ih.jamming.nonneg hp12a
    have hkin' : HasHorizontalKinematics net (seq (k + 1)) := by
      rcases h1b.kinematics with ⟨hqi, hqf, hqs, hvp, hvs, hvl, hal⟩
      exact ⟨by simpa [hq] using hqi, by simpa [hq] using hqf,
        by intro n; simpa [hq, hv, ha] using hqs n,
        by simpa [hv] using hvp, by intro n; simpa [hv, ha] using hvs n,
        by intro n; simpa [hv] using hvl n, by intro n; simpa [ha] using hal n⟩
    have hhor' : (1 / (net.N : ℝ)) *
        ∑ n : Fin net.N, horizontalPower net ‖(seq (k + 1)).vXY n.succ‖ ≤ net.PhorAve := by
      simpa [hv] using horPower_of_propulsionRelaxed h h1b.propulsion hups
    exact ⟨fun n ↦ by simpa [hq] using hp12.rateD_le_rateE n, hkin', hhor',
      ⟨hp12.PE_nonneg, hp12.PE_le_PEmax⟩⟩

/-- Monotone ascent of the true average eavesdropping rate `Θ` along **Algorithm 1**. -/
theorem avgEavesdropRate_monotone_algorithm1 {net : RelayNetwork} (h : net.IsWellFormed) {zE : ℝ}
    (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR) {seq : ℕ → FlightPlan2D net.N}
    (h0 : IsFeasibleP1 net zE (seq 0))
    (hstep : ∀ k, IsAlgorithm1Step net zE (seq k) (seq (k + 1))) :
    Monotone (fun k ↦ avgEavesdropRate net (seq k).qE (fun _ ↦ zE) (seq k).PE) := by
  have hfeas := isFeasibleP1_of_algorithm1 h hz0 hzR h0 hstep
  refine monotone_nat_of_le_succ fun k ↦ ?_
  obtain ⟨traj0, traj1, tau0, upsilon0, _, h0b, hobj0, hPE1, h1c, _, himp1,
    hq, _, _, hp12a, himp2⟩ := hstep k
  have h1b : IsFeasibleP1_1b net zE traj1 tau0 upsilon0 :=
    isFeasibleP1_1cRepaired_to_P1_1b h hz0 hzR
      (fun n ↦ (distSqSE_pos net _ hz0).trans_le (h0b.distSqSE_le_dHatSE n))
      (fun n ↦ (distSqRE_pos net _ hzR).trans_le (h0b.distSqRE_le_dHatRE n))
      h0b.dHatED_pos h1c
  have hstep1 : avgEavesdropRate net (seq k).qE (fun _ ↦ zE) (seq k).PE ≤
      avgEavesdropRate net traj1.plan.qE (fun _ ↦ zE) (seq k).PE := by
    calc avgEavesdropRate net (seq k).qE (fun _ ↦ zE) (seq k).PE
        = avgSlackObjective2D net traj0 := hobj0.symm
      _ ≤ avgSlackObjective2D net traj1 := himp1
      _ ≤ avgEavesdropRate net traj1.plan.qE (fun _ ↦ zE) traj1.plan.PE := by
          rw [avgSlackObjective2D_def, avgEavesdropRate_def]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
            (h1b.S1_le_hatRateD n).trans (hatRateD_le_rateD h _ hz0 (h1b.jamming.nonneg n)
              (h1b.dHatED_pos n) (h1b.dHatED_le_distSqED n))) (by positivity)
      _ = avgEavesdropRate net traj1.plan.qE (fun _ ↦ zE) (seq k).PE := by rw [hPE1]
  have hstep2 : avgEavesdropRate net traj1.plan.qE (fun _ ↦ zE) (seq k).PE ≤
      avgEavesdropRate net (seq (k + 1)).qE (fun _ ↦ zE) (seq (k + 1)).PE := by
    rw [hq]
    exact avgEavesdropRate_mono_P1_2a h (hfeas k).jamming.nonneg hp12a himp2
  exact hstep1.trans hstep2

/-- Convergence of the average eavesdropping rate sequence along **Algorithm 1**. -/
theorem avgEavesdropRate_tendsto_algorithm1 {net : RelayNetwork} (h : net.IsWellFormed) {zE : ℝ}
    (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR) {seq : ℕ → FlightPlan2D net.N}
    (h0 : IsFeasibleP1 net zE (seq 0))
    (hstep : ∀ k, IsAlgorithm1Step net zE (seq k) (seq (k + 1))) :
    ∃ L : ℝ, Tendsto (fun k ↦ avgEavesdropRate net (seq k).qE (fun _ ↦ zE) (seq k).PE)
      atTop (𝓝 L) := by
  have hfeas := isFeasibleP1_of_algorithm1 h hz0 hzR h0 hstep
  have hmono := avgEavesdropRate_monotone_algorithm1 h hz0 hzR h0 hstep
  refine ⟨_, tendsto_atTop_ciSup hmono ⟨((net.N + 1 : ℝ) / (net.N : ℝ)) *
    Real.logb 2 (1 + (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq)), ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  exact avgEavesdropRate_le_upper h (seq k).qE (fun _ ↦ zE) (hfeas k).jamming.nonneg

/-- Single three-block BCD-SCA iteration of **Algorithm 2** for joint 3D trajectory and jamming
power optimization:
1. **Horizontal block**: lift `(plan.plan2, plan.zE)` to `hor0` and obtain `hor1` feasible for
   `IsFeasibleHor3DcRepaired` (with tight speed slack) with `Θ_1(hor0) ≤ Θ_1(hor1)`.
2. **Vertical block**: with horizontal trajectory `hor1.plan` and jamming power `plan.plan2.PE`,
   update the vertical altitude profile via `IsFeasibleP2_3Repaired` to `ver1` with
   `Θ(hor1.plan.qE, plan.zE, plan.plan2.PE) ≤ Θ_2(ver1)`.
3. **Jamming power block**: with updated 3D trajectory `(hor1.plan.qE, ver1.plan3.zE)`, obtain
   `plan'.plan2.PE` feasible for `IsFeasibleP1_2a` with `Θ^{lb}` ascent. -/
def IsAlgorithm2Step (net : RelayNetwork) (plan plan' : FlightPlan3D net.N) : Prop :=
  ∃ (hor0 hor1 : SlackTrajectory2D net.N) (tau0 upsilon0 : Fin (net.N + 1) → ℝ)
    (ver0 ver1 : SlackTrajectory3D net.N),
    hor0.plan = plan.plan2 ∧
    IsFeasibleHor3Db net plan.zE hor0 tau0 upsilon0 ∧
    avgSlackObjective2D net hor0 = avgEavesdropRate net plan.plan2.qE plan.zE plan.plan2.PE ∧
    hor1.plan.PE = plan.plan2.PE ∧
    IsFeasibleHor3DcRepaired net plan.zE hor1 hor0.plan.qE
      hor0.dHatSE hor0.dHatRE hor0.dHatED tau0 upsilon0 ∧
    (∀ n : Fin (net.N + 1), hor1.upsilon n = ‖hor1.plan.vXY n‖) ∧
    avgSlackObjective2D net hor0 ≤ avgSlackObjective2D net hor1 ∧
    ver0.plan3.plan2 = hor1.plan ∧
    ver0.plan3.zE = plan.zE ∧
    (∀ n : Fin (net.N + 1), 0 < ver0.zh n ∧ 0 < ver0.zER n) ∧
    ver1.plan3.plan2 = hor1.plan ∧
    IsFeasibleP2_3Repaired net ver1 ver0.plan3.zE ver0.zh ver0.zER ∧
    avgEavesdropRate net hor1.plan.qE plan.zE plan.plan2.PE ≤ avgSlackObjective3D net ver1 ∧
    plan'.plan2.qE = hor1.plan.qE ∧
    plan'.plan2.vXY = hor1.plan.vXY ∧
    plan'.plan2.aXY = hor1.plan.aXY ∧
    plan'.zE = ver1.plan3.zE ∧
    plan'.vZ = ver1.plan3.vZ ∧
    plan'.aZ = ver1.plan3.aZ ∧
    IsFeasibleP1_2a net hor1.plan.qE ver1.plan3.zE plan.plan2.PE plan'.plan2.PE ∧
    avgRateDLb net hor1.plan.qE ver1.plan3.zE plan.plan2.PE plan.plan2.PE ≤
      avgRateDLb net hor1.plan.qE ver1.plan3.zE plan.plan2.PE plan'.plan2.PE

/-- Definitional characterization of `IsAlgorithm2Step`. -/
theorem isAlgorithm2Step_def (net : RelayNetwork) (plan plan' : FlightPlan3D net.N) :
    IsAlgorithm2Step net plan plan' ↔
      ∃ (hor0 hor1 : SlackTrajectory2D net.N) (tau0 upsilon0 : Fin (net.N + 1) → ℝ)
        (ver0 ver1 : SlackTrajectory3D net.N),
        hor0.plan = plan.plan2 ∧
        IsFeasibleHor3Db net plan.zE hor0 tau0 upsilon0 ∧
        avgSlackObjective2D net hor0 = avgEavesdropRate net plan.plan2.qE plan.zE plan.plan2.PE ∧
        hor1.plan.PE = plan.plan2.PE ∧
        IsFeasibleHor3DcRepaired net plan.zE hor1 hor0.plan.qE
          hor0.dHatSE hor0.dHatRE hor0.dHatED tau0 upsilon0 ∧
        (∀ n : Fin (net.N + 1), hor1.upsilon n = ‖hor1.plan.vXY n‖) ∧
        avgSlackObjective2D net hor0 ≤ avgSlackObjective2D net hor1 ∧
        ver0.plan3.plan2 = hor1.plan ∧
        ver0.plan3.zE = plan.zE ∧
        (∀ n : Fin (net.N + 1), 0 < ver0.zh n ∧ 0 < ver0.zER n) ∧
        ver1.plan3.plan2 = hor1.plan ∧
        IsFeasibleP2_3Repaired net ver1 ver0.plan3.zE ver0.zh ver0.zER ∧
        avgEavesdropRate net hor1.plan.qE plan.zE plan.plan2.PE ≤ avgSlackObjective3D net ver1 ∧
        plan'.plan2.qE = hor1.plan.qE ∧
        plan'.plan2.vXY = hor1.plan.vXY ∧
        plan'.plan2.aXY = hor1.plan.aXY ∧
        plan'.zE = ver1.plan3.zE ∧
        plan'.vZ = ver1.plan3.vZ ∧
        plan'.aZ = ver1.plan3.aZ ∧
        IsFeasibleP1_2a net hor1.plan.qE ver1.plan3.zE plan.plan2.PE plan'.plan2.PE ∧
        avgRateDLb net hor1.plan.qE ver1.plan3.zE plan.plan2.PE plan.plan2.PE ≤
          avgRateDLb net hor1.plan.qE ver1.plan3.zE plan.plan2.PE plan'.plan2.PE := by rfl

/-- Every iterate of **Algorithm 2** starting from a `P_2`-feasible 3D flight plan remains
`P_2`-feasible. -/
theorem isFeasibleP2_of_algorithm2 {net : RelayNetwork} (h : net.IsWellFormed)
    {seq : ℕ → FlightPlan3D net.N} (h0 : IsFeasibleP2 net (seq 0))
    (hstep : ∀ k, IsAlgorithm2Step net (seq k) (seq (k + 1))) :
    ∀ k, IsFeasibleP2 net (seq k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨hor0, hor1, tau0, upsilon0, ver0, ver1, _, hhor0b, _, hPE1, hhor1c, hups, _,
      _, _, hver0pos, hver1p2, hver1c, _, hq, hvx, hax, hz, hvz, haz, hp12a, _⟩ := hstep k
    have hz0 : ∀ n, (seq k).zE n ≠ 0 := ih.zE_ne_zero h
    have hzR : ∀ n, (seq k).zE n ≠ net.zR := ih.zE_ne_zR h
    have hhor1b : IsFeasibleHor3Db net (seq k).zE hor1 tau0 upsilon0 :=
      isFeasibleHor3DcRepaired_to_Hor3Db h hz0 hzR
        (fun n ↦ (distSqSE_pos net _ (hz0 n)).trans_le (hhor0b.distSqSE_le_dHatSE n))
        (fun n ↦ (distSqRE_pos net _ (hzR n)).trans_le (hhor0b.distSqRE_le_dHatRE n))
        hhor0b.dHatED_pos hhor1c
    have hver1_2 : IsFeasibleP2_2 net ver1 :=
      isFeasibleP2_3Repaired_to_P2_2 h
        (fun n ↦ by rw [hver1p2, hPE1]; exact ih.jamming.nonneg n)
        (fun n ↦ (hver0pos n).1) (fun n ↦ (hver0pos n).2) hver1c
    have hp12 : IsFeasibleP1_2 net hor1.plan.qE ver1.plan3.zE (seq (k + 1)).plan2.PE :=
      isFeasibleP1_2a_to_P1_2 h ih.jamming.nonneg hp12a
    have hhorKin : HasHorizontalKinematics net (seq (k + 1)).plan2 := by
      rcases hhor1b.kinematics with ⟨hqi, hqf, hqs, hvp, hvs, hvl, hal⟩
      exact ⟨by simpa [hq] using hqi, by simpa [hq] using hqf,
        by intro n; simpa [hq, hvx, hax] using hqs n,
        by simpa [hvx] using hvp, by intro n; simpa [hvx, hax] using hvs n,
        by intro n; simpa [hvx] using hvl n, by intro n; simpa [hax] using hal n⟩
    have hhorPow : (1 / (net.N : ℝ)) *
        ∑ n : Fin net.N, horizontalPower net ‖(seq (k + 1)).plan2.vXY n.succ‖ ≤ net.PhorAve := by
      simpa [hvx] using horPower_of_propulsionRelaxed h hhor1b.propulsion hups
    have hverKin : HasVerticalKinematics net (seq (k + 1)) := by
      rcases hver1_2.verKinematics with ⟨hzi, hzf, hzs, hzmin, hzmax, hvzs, hvzp, hvzl, hazl⟩
      exact ⟨by simpa [hz] using hzi, by simpa [hz] using hzf,
        by intro n; simpa [hz, hvz, haz] using hzs n,
        by intro n; simpa [hz] using hzmin n, by intro n; simpa [hz] using hzmax n,
        by intro n; simpa [hvz, haz] using hvzs n, by simpa [hvz] using hvzp,
        by intro n; simpa [hvz] using hvzl n, by intro n; simpa [haz] using hazl n⟩
    have hverPow : avgVerPower net (seq (k + 1)).vZ ≤ net.PverAve := by
      simpa [hvz] using hver1_2.verPower
    exact ⟨fun n ↦ by simpa [hq, hz] using hp12.rateD_le_rateE n,
      hhorKin, hhorPow, ⟨hp12.PE_nonneg, hp12.PE_le_PEmax⟩, hverKin, hverPow⟩

/-- Monotone ascent of the true average eavesdropping rate `Θ` along **Algorithm 2**. -/
theorem avgEavesdropRate_monotone_algorithm2 {net : RelayNetwork} (h : net.IsWellFormed)
    {seq : ℕ → FlightPlan3D net.N} (h0 : IsFeasibleP2 net (seq 0))
    (hstep : ∀ k, IsAlgorithm2Step net (seq k) (seq (k + 1))) :
    Monotone (fun k ↦ avgEavesdropRate net (seq k).plan2.qE (seq k).zE (seq k).plan2.PE) := by
  have hfeas := isFeasibleP2_of_algorithm2 h h0 hstep
  refine monotone_nat_of_le_succ fun k ↦ ?_
  obtain ⟨hor0, hor1, tau0, upsilon0, ver0, ver1, _, hhor0b, hobj0, hPE1, hhor1c, _, himp1,
    _, _, hver0pos, hver1p2, hver1c, himp2, hq, _, _, hz, _, _, hp12a, himp3⟩ := hstep k
  have hz0 : ∀ n, (seq k).zE n ≠ 0 := (hfeas k).zE_ne_zero h
  have hzR : ∀ n, (seq k).zE n ≠ net.zR := (hfeas k).zE_ne_zR h
  have hhor1b : IsFeasibleHor3Db net (seq k).zE hor1 tau0 upsilon0 :=
    isFeasibleHor3DcRepaired_to_Hor3Db h hz0 hzR
      (fun n ↦ (distSqSE_pos net _ (hz0 n)).trans_le (hhor0b.distSqSE_le_dHatSE n))
      (fun n ↦ (distSqRE_pos net _ (hzR n)).trans_le (hhor0b.distSqRE_le_dHatRE n))
      hhor0b.dHatED_pos hhor1c
  have hver1_2 : IsFeasibleP2_2 net ver1 :=
    isFeasibleP2_3Repaired_to_P2_2 h
      (fun n ↦ by rw [hver1p2, hPE1]; exact (hfeas k).jamming.nonneg n)
      (fun n ↦ (hver0pos n).1) (fun n ↦ (hver0pos n).2) hver1c
  have h1 : avgEavesdropRate net (seq k).plan2.qE (seq k).zE (seq k).plan2.PE ≤
      avgEavesdropRate net hor1.plan.qE (seq k).zE (seq k).plan2.PE := by
    calc avgEavesdropRate net (seq k).plan2.qE (seq k).zE (seq k).plan2.PE
        = avgSlackObjective2D net hor0 := hobj0.symm
      _ ≤ avgSlackObjective2D net hor1 := himp1
      _ ≤ avgEavesdropRate net hor1.plan.qE (seq k).zE hor1.plan.PE :=
            avgSlackObjective2D_le_avgEavesdropRate h hz0 hhor1b
      _ = avgEavesdropRate net hor1.plan.qE (seq k).zE (seq k).plan2.PE := by rw [hPE1]
  have h2 : avgEavesdropRate net hor1.plan.qE (seq k).zE (seq k).plan2.PE ≤
      avgEavesdropRate net hor1.plan.qE ver1.plan3.zE (seq k).plan2.PE := by
    calc avgEavesdropRate net hor1.plan.qE (seq k).zE (seq k).plan2.PE
        ≤ avgSlackObjective3D net ver1 := himp2
      _ ≤ avgEavesdropRate net ver1.plan3.plan2.qE ver1.plan3.zE ver1.plan3.plan2.PE :=
            avgSlackObjective3D_le_avgEavesdropRate h
              (fun n ↦ by rw [hver1p2, hPE1]; exact (hfeas k).jamming.nonneg n) hver1_2
      _ = avgEavesdropRate net hor1.plan.qE ver1.plan3.zE (seq k).plan2.PE := by
            rw [hver1p2, hPE1]
  have h3 : avgEavesdropRate net hor1.plan.qE ver1.plan3.zE (seq k).plan2.PE ≤
      avgEavesdropRate net (seq (k + 1)).plan2.qE (seq (k + 1)).zE (seq (k + 1)).plan2.PE := by
    rw [hq, hz]
    exact avgEavesdropRate_mono_P1_2a h (hfeas k).jamming.nonneg hp12a himp3
  exact (h1.trans h2).trans h3

/-- Convergence of the average eavesdropping rate sequence along **Algorithm 2**. -/
theorem avgEavesdropRate_tendsto_algorithm2 {net : RelayNetwork} (h : net.IsWellFormed)
    {seq : ℕ → FlightPlan3D net.N} (h0 : IsFeasibleP2 net (seq 0))
    (hstep : ∀ k, IsAlgorithm2Step net (seq k) (seq (k + 1))) :
    ∃ L : ℝ, Tendsto
      (fun k ↦ avgEavesdropRate net (seq k).plan2.qE (seq k).zE (seq k).plan2.PE)
      atTop (𝓝 L) := by
  have hfeas := isFeasibleP2_of_algorithm2 h h0 hstep
  have hmono := avgEavesdropRate_monotone_algorithm2 h h0 hstep
  refine ⟨_, tendsto_atTop_ciSup hmono ⟨((net.N + 1 : ℝ) / (net.N : ℝ)) *
    Real.logb 2 (1 + (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq)), ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  exact avgEavesdropRate_le_upper h (seq k).plan2.qE (seq k).zE (hfeas k).jamming.nonneg

end Algorithm1AndAlgorithm2

section Witnesses

/-- Concrete non-degenerate 3D multi-slot ascending and moving relay network witness for
jointly verifying `IsFeasibleP2`, `IsFeasibleP2_1`, `IsFeasibleP2_2`, `IsFeasibleP2_3Repaired`,
`IsFeasibleHor3Db`, `IsFeasibleHor3DcRepaired`, and `IsAlgorithm2Step`. -/
@[expose] noncomputable def benchmark3DNetwork : RelayNetwork where
  qS := !₂[(0 : ℝ), 0]; qD := !₂[(10 : ℝ), 0]; qR := !₂[(10 : ℝ), 0]
  qI := !₂[(0 : ℝ), 0]; qF := !₂[(2 : ℝ), 0]
  zR := 1; HI := 2; HF := 4; Hmin := 2; Hmax := 10
  vMaxXY := 10; aMaxXY := 5; vMaxZ := 5; aMaxZ := 3
  sigmaSq := 1; beta0 := 1; PS := 1; PR := 1; PEmax := 1000
  P0 := 1; Pi := 1; v0 := 1; Utip := 10; d0 := 0; rho := 1; s := 1; A := 1
  PhorAve := 10; PverAve := 20; W := 10; N := 2; T := 2

/-- `benchmark3DNetwork` satisfies all physical well-formedness assumptions. -/
theorem benchmark3DNetwork_wellFormed : benchmark3DNetwork.IsWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;> norm_num [benchmark3DNetwork]

private theorem benchmark3D_norm_sq (a b : ℝ) :
    ‖(!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[(b : ℝ), 0]‖ ^ 2 = (a - b) ^ 2 := by
  have hsub : (!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[(b : ℝ), 0] = !₂[a - b, 0] := by
    ext i; fin_cases i <;> simp
  rw [hsub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private theorem benchmark3D_qE_eq (n : Fin (benchmark3DNetwork.N + 1)) :
    initLinearQ benchmark3DNetwork n = !₂[((n : ℝ) : ℝ), 0] := by
  rw [initLinearQ_apply]
  ext i; fin_cases i
  · simp [benchmark3DNetwork]
  · simp [benchmark3DNetwork]

private theorem benchmark3D_zE_eq (n : Fin (benchmark3DNetwork.N + 1)) :
    initLinearZ benchmark3DNetwork n = 2 + (n : ℝ) := by
  rw [initLinearZ_apply]
  change (2 : ℝ) + (n : ℝ) / (2 : ℝ) * ((4 : ℝ) - 2) = 2 + (n : ℝ)
  ring

private theorem benchmark3D_gainSqSR : gainSqSR benchmark3DNetwork = 1 / 101 := by
  change benchmark3DNetwork.beta0 / distSqSR benchmark3DNetwork = 1 / 101
  rw [distSqSR_eq]; simp only [benchmark3DNetwork, benchmark3D_norm_sq]; norm_num

private theorem benchmark3D_gainSqRD : gainSqRD benchmark3DNetwork = 1 := by
  change benchmark3DNetwork.beta0 / distSqRD benchmark3DNetwork = 1
  rw [distSqRD_eq]
  simp only [benchmark3DNetwork, sub_self, norm_zero]
  norm_num

private theorem benchmark3D_relayAmpSq : relayAmpSq benchmark3DNetwork = 101 / 102 := by
  change benchmark3DNetwork.PR /
    (benchmark3DNetwork.sigmaSq + benchmark3DNetwork.PS * gainSqSR benchmark3DNetwork) = 101 / 102
  rw [benchmark3D_gainSqSR]; simp only [benchmark3DNetwork]; norm_num

private theorem benchmark3D_horPower_le :
    let plan := initFlightPlan3D benchmark3DNetwork (fun _ ↦ 1000)
    (1 / (benchmark3DNetwork.N : ℝ)) *
      ∑ n : Fin benchmark3DNetwork.N, horizontalPower benchmark3DNetwork ‖plan.plan2.vXY n.succ‖ ≤
      benchmark3DNetwork.PhorAve := by
  intro plan
  have hvnorm : ∀ n : Fin (benchmark3DNetwork.N + 1), ‖plan.plan2.vXY n‖ = 1 := fun n ↦
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      change ‖(1 / benchmark3DNetwork.T) • (benchmark3DNetwork.qF - benchmark3DNetwork.qI)‖ ^ 2 =
        1 ^ 2
      rw [show benchmark3DNetwork.qF - benchmark3DNetwork.qI = !₂[(2 : ℝ), 0] - !₂[0, 0] from rfl,
        norm_smul, mul_pow, benchmark3D_norm_sq]
      simp only [benchmark3DNetwork]; norm_num)
  have hslot : ∀ n : Fin benchmark3DNetwork.N,
      horizontalPower benchmark3DNetwork ‖plan.plan2.vXY n.succ‖ ≤ 4 := by
    intro n; rw [hvnorm n.succ, horizontalPower_def]
    have h1 : Real.sqrt (1 + (1 : ℝ) ^ 4 / (4 * benchmark3DNetwork.v0 ^ 4)) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by simp only [benchmark3DNetwork]; norm_num⟩
    have h2 : Real.sqrt (Real.sqrt (1 + (1 : ℝ) ^ 4 / (4 * benchmark3DNetwork.v0 ^ 4)) -
        (1 : ℝ) ^ 2 / (2 * benchmark3DNetwork.v0 ^ 2)) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by
        simp only [benchmark3DNetwork] at h1 ⊢; norm_num at h1 ⊢; linarith⟩
    have hbase : benchmark3DNetwork.P0 * (1 + 3 * (1 : ℝ) ^ 2 / benchmark3DNetwork.Utip ^ 2) +
        (1 / 2 : ℝ) * benchmark3DNetwork.d0 * benchmark3DNetwork.rho *
          benchmark3DNetwork.s * benchmark3DNetwork.A * (1 : ℝ) ^ 3 = 103 / 100 := by
      simp only [benchmark3DNetwork]; norm_num
    rw [hbase, show benchmark3DNetwork.Pi = 1 from rfl, one_mul]; linarith
  calc (1 / (benchmark3DNetwork.N : ℝ)) *
        ∑ n : Fin benchmark3DNetwork.N, horizontalPower benchmark3DNetwork ‖plan.plan2.vXY n.succ‖
      ≤ (1 / (benchmark3DNetwork.N : ℝ)) * ∑ _n : Fin benchmark3DNetwork.N, (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hslot n)
            (by simp only [benchmark3DNetwork]; norm_num)
    _ ≤ benchmark3DNetwork.PhorAve := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [benchmark3DNetwork]
          norm_num

private theorem snrE_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    snrE net qE zE =
      (net.PS * (gainSE net qE zE + relayAmp net * gainSR net * gainRE net qE zE) ^ 2) /
        ((1 + relayAmpSq net * gainSqRE net qE zE) * net.sigmaSq) := rfl

private theorem benchmark3D_snrD_le (n : Fin (benchmark3DNetwork.N + 1))
    (hz0 : initLinearZ benchmark3DNetwork n ≠ 0) :
    snrD benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
      (initLinearZ benchmark3DNetwork n) 1000 ≤ 1 / 500 := by
  have hn_le : (n : ℝ) ≤ 2 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.isLt)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdED_le :
      distSqED benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
        (initLinearZ benchmark3DNetwork n) ≤ 116 := by
    rw [distSqED_eq, benchmark3D_qE_eq, benchmark3D_zE_eq]
    simp only [benchmark3DNetwork, benchmark3D_norm_sq]; nlinarith
  have hged :
      1 / 116 ≤ benchmark3DNetwork.beta0 /
        distSqED benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
          (initLinearZ benchmark3DNetwork n) := by
    rw [show benchmark3DNetwork.beta0 = 1 from rfl]
    exact one_div_le_one_div_of_le (distSqED_pos _ _ hz0) hdED_le
  rw [snrD_eq, gainSqED_eq, benchmark3D_relayAmpSq, benchmark3D_gainSqRD, benchmark3D_gainSqSR,
    show benchmark3DNetwork.PS = 1 from rfl, show benchmark3DNetwork.sigmaSq = 1 from rfl]
  have hden :
      (1000 : ℝ) * (1 / 116) ≤ (1 + 101 / 102 * 1) * 1 +
        1000 * (benchmark3DNetwork.beta0 /
          distSqED benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
            (initLinearZ benchmark3DNetwork n)) := by linarith
  exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 * (101 / 102) * (1 / 101) * 1)
    (by norm_num) hden).trans (by norm_num)

private theorem benchmark3D_snrE_ge (hw : benchmark3DNetwork.IsWellFormed)
    (n : Fin (benchmark3DNetwork.N + 1)) (hz0 : initLinearZ benchmark3DNetwork n ≠ 0)
    (hzR : initLinearZ benchmark3DNetwork n ≠ benchmark3DNetwork.zR) :
    (1 / 40 : ℝ) ≤
      snrE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
        (initLinearZ benchmark3DNetwork n) := by
  have hn_le : (n : ℝ) ≤ 2 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.isLt)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdSE_le :
      distSqSE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
        (initLinearZ benchmark3DNetwork n) ≤ 20 := by
    rw [distSqSE_eq, benchmark3D_qE_eq, benchmark3D_zE_eq]
    simp only [benchmark3DNetwork, benchmark3D_norm_sq]; nlinarith
  have hdRE_ge :
      1 ≤ distSqRE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
        (initLinearZ benchmark3DNetwork n) := by
    rw [distSqRE_eq, benchmark3D_qE_eq, benchmark3D_zE_eq]
    simp only [benchmark3DNetwork, benchmark3D_norm_sq]
    nlinarith [sq_nonneg ((n : ℝ) - 10)]
  rw [snrE_eq]
  have hnum :
      (1 / 20 : ℝ) ≤
        benchmark3DNetwork.PS *
          (gainSE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
              (initLinearZ benchmark3DNetwork n) +
            relayAmp benchmark3DNetwork * gainSR benchmark3DNetwork *
              gainRE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
                (initLinearZ benchmark3DNetwork n)) ^ 2 := by
    have hse :
        0 ≤ gainSE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
          (initLinearZ benchmark3DNetwork n) := Real.sqrt_nonneg _
    have hprod :
        0 ≤ relayAmp benchmark3DNetwork * gainSR benchmark3DNetwork *
          gainRE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
            (initLinearZ benchmark3DNetwork n) :=
      mul_nonneg (mul_nonneg (relayAmp_pos hw).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hsq :
        gainSqSE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
            (initLinearZ benchmark3DNetwork n) ≤
          (gainSE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
              (initLinearZ benchmark3DNetwork n) +
            relayAmp benchmark3DNetwork * gainSR benchmark3DNetwork *
              gainRE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
                (initLinearZ benchmark3DNetwork n)) ^ 2 := by
      rw [← gainSE_sq hw _ hz0]; nlinarith
    have hgse :
        (1 / 20 : ℝ) ≤ gainSqSE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
          (initLinearZ benchmark3DNetwork n) := by
      change (1 / 20 : ℝ) ≤ benchmark3DNetwork.beta0 /
        distSqSE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
          (initLinearZ benchmark3DNetwork n)
      rw [show benchmark3DNetwork.beta0 = 1 from rfl]
      exact (by norm_num : (1 / 20 : ℝ) ≤ 1 / 20).trans
        (one_div_le_one_div_of_le (distSqSE_pos _ _ hz0) hdSE_le)
    rw [show benchmark3DNetwork.PS = 1 from rfl, one_mul]; exact hgse.trans hsq
  have hden :
      (1 + relayAmpSq benchmark3DNetwork *
        gainSqRE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
          (initLinearZ benchmark3DNetwork n)) * benchmark3DNetwork.sigmaSq ≤ 2 := by
    have hgre :
        gainSqRE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
          (initLinearZ benchmark3DNetwork n) ≤ 1 := by
      change benchmark3DNetwork.beta0 /
        distSqRE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
          (initLinearZ benchmark3DNetwork n) ≤ 1
      rw [show benchmark3DNetwork.beta0 = 1 from rfl]
      exact div_le_one_of_le₀ hdRE_ge (by positivity)
    have hgre_nonneg :
        0 ≤ gainSqRE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
          (initLinearZ benchmark3DNetwork n) := (gainSqRE_pos hw _ hzR).le
    rw [benchmark3D_relayAmpSq, show benchmark3DNetwork.sigmaSq = 1 from rfl, mul_one]; nlinarith
  have hden_pos :
      0 < (1 + relayAmpSq benchmark3DNetwork *
        gainSqRE benchmark3DNetwork (initLinearQ benchmark3DNetwork n)
          (initLinearZ benchmark3DNetwork n)) * benchmark3DNetwork.sigmaSq :=
    mul_pos (add_pos zero_lt_one (mul_pos (relayAmpSq_pos hw) (gainSqRE_pos hw _ hzR)))
      hw.sigmaSq_pos
  exact (by norm_num : (1 / 40 : ℝ) = (1 / 20) / 2).le.trans
    (div_le_div₀ ((by norm_num : (0 : ℝ) ≤ 1 / 20).trans hnum) hnum hden_pos hden)

/-- Joint feasibility witness on `benchmark3DNetwork` at fixed altitude `z_E = 2`: the
straight-line 2D flight plan with `P_E = 1000` is feasible for `P_1`, `P_{1.1a}`, `P_{1.1b}`,
`P_{1.1c}^{\mathrm{rep}}`, and `IsAlgorithm1Step`, with strictly positive average eavesdropping
rate. -/
theorem benchmark2DNetwork_feasible :
    let plan := initFlightPlan2D benchmark3DNetwork (fun _ ↦ 1000)
    IsFeasibleP1 benchmark3DNetwork 2 plan ∧
      (∃ (trajA trajB : SlackTrajectory2D benchmark3DNetwork.N)
          (tau0 upsilon0 : Fin (benchmark3DNetwork.N + 1) → ℝ),
        IsFeasibleP1_1a benchmark3DNetwork 2 trajA tau0 upsilon0 ∧
        IsFeasibleP1_1b benchmark3DNetwork 2 trajB tau0 upsilon0 ∧
        IsFeasibleP1_1cRepaired benchmark3DNetwork 2 trajB trajB.plan.qE
          trajB.dHatSE trajB.dHatRE trajB.dHatED tau0 upsilon0) ∧
      IsAlgorithm1Step benchmark3DNetwork 2 plan plan ∧
      0 < avgEavesdropRate benchmark3DNetwork plan.qE (fun _ ↦ 2) plan.PE := by
  intro plan
  have hw := benchmark3DNetwork_wellFormed
  have hhorKin : HasHorizontalKinematics benchmark3DNetwork plan := by
    refine hasHorizontalKinematics_initFlightPlan2D hw (fun _ ↦ 1000) ?_
    have hnorm : ‖benchmark3DNetwork.qF - benchmark3DNetwork.qI‖ = 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by
        rw [show benchmark3DNetwork.qF - benchmark3DNetwork.qI = !₂[(2 : ℝ), 0] - !₂[0, 0] from rfl,
          benchmark3D_norm_sq]; norm_num)
    rw [hnorm]; simp only [benchmark3DNetwork]; norm_num
  have hjam : HasJammingPowerBounds benchmark3DNetwork plan.PE :=
    ⟨fun _ ↦ by change (0 : ℝ) ≤ 1000; norm_num,
     fun _ ↦ by
       change (1000 : ℝ) ≤ benchmark3DNetwork.PEmax
       simp only [benchmark3DNetwork]; norm_num⟩
  have hz0 : (2 : ℝ) ≠ 0 := by norm_num
  have hzR : (2 : ℝ) ≠ benchmark3DNetwork.zR := by simp only [benchmark3DNetwork]; norm_num
  have heav : ∀ n : Fin (benchmark3DNetwork.N + 1),
      rateD benchmark3DNetwork (plan.qE n) 2 (plan.PE n) ≤
        rateE benchmark3DNetwork (plan.qE n) 2 := by
    intro n
    rw [rateD_le_rateE_iff_snrD_le_snrE hw _ hz0 hzR (hjam.nonneg n)]
    have hn_le : (n : ℝ) ≤ 2 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.isLt)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hq_eq : plan.qE n = initLinearQ benchmark3DNetwork n := rfl
    have hsnrD : snrD benchmark3DNetwork (plan.qE n) 2 1000 ≤ 1 / 500 := by
      have hdED_le : distSqED benchmark3DNetwork (plan.qE n) 2 ≤ 104 := by
        rw [distSqED_eq, hq_eq, benchmark3D_qE_eq]
        simp only [benchmark3DNetwork, benchmark3D_norm_sq]; nlinarith
      have hged : 1 / 104 ≤ benchmark3DNetwork.beta0 / distSqED benchmark3DNetwork (plan.qE n) 2 :=
        by
          rw [show benchmark3DNetwork.beta0 = 1 from rfl]
          exact one_div_le_one_div_of_le (distSqED_pos _ _ hz0) hdED_le
      rw [snrD_eq, gainSqED_eq, benchmark3D_relayAmpSq, benchmark3D_gainSqRD, benchmark3D_gainSqSR,
        show benchmark3DNetwork.PS = 1 from rfl, show benchmark3DNetwork.sigmaSq = 1 from rfl]
      have hden : (1000 : ℝ) * (1 / 104) ≤ (1 + 101 / 102 * 1) * 1 +
          1000 * (benchmark3DNetwork.beta0 / distSqED benchmark3DNetwork (plan.qE n) 2) := by
        linarith
      exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 * (101 / 102) * (1 / 101) * 1)
        (by norm_num) hden).trans (by norm_num)
    have hsnrE : (1 / 40 : ℝ) ≤ snrE benchmark3DNetwork (plan.qE n) 2 := by
      have hdSE_le : distSqSE benchmark3DNetwork (plan.qE n) 2 ≤ 8 := by
        rw [distSqSE_eq, hq_eq, benchmark3D_qE_eq]
        simp only [benchmark3DNetwork, benchmark3D_norm_sq]; nlinarith
      have hdRE_ge : 1 ≤ distSqRE benchmark3DNetwork (plan.qE n) 2 := by
        rw [distSqRE_eq, hq_eq, benchmark3D_qE_eq]
        simp only [benchmark3DNetwork, benchmark3D_norm_sq]
        nlinarith [sq_nonneg ((n : ℝ) - 10)]
      rw [snrE_eq]
      have hnum : (1 / 20 : ℝ) ≤
          benchmark3DNetwork.PS * (gainSE benchmark3DNetwork (plan.qE n) 2 +
            relayAmp benchmark3DNetwork * gainSR benchmark3DNetwork *
              gainRE benchmark3DNetwork (plan.qE n) 2) ^ 2 := by
        have hse : 0 ≤ gainSE benchmark3DNetwork (plan.qE n) 2 := Real.sqrt_nonneg _
        have hprod : 0 ≤ relayAmp benchmark3DNetwork * gainSR benchmark3DNetwork *
            gainRE benchmark3DNetwork (plan.qE n) 2 :=
          mul_nonneg (mul_nonneg (relayAmp_pos hw).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        have hsq : gainSqSE benchmark3DNetwork (plan.qE n) 2 ≤
            (gainSE benchmark3DNetwork (plan.qE n) 2 +
              relayAmp benchmark3DNetwork * gainSR benchmark3DNetwork *
                gainRE benchmark3DNetwork (plan.qE n) 2) ^ 2 := by
          rw [← gainSE_sq hw (plan.qE n) hz0]; nlinarith
        have hgse : (1 / 20 : ℝ) ≤ gainSqSE benchmark3DNetwork (plan.qE n) 2 := by
          change (1 / 20 : ℝ) ≤ benchmark3DNetwork.beta0 / distSqSE benchmark3DNetwork (plan.qE n) 2
          rw [show benchmark3DNetwork.beta0 = 1 from rfl]
          exact (by norm_num : (1 / 20 : ℝ) ≤ 1 / 8).trans
            (one_div_le_one_div_of_le (distSqSE_pos _ _ hz0) hdSE_le)
        rw [show benchmark3DNetwork.PS = 1 from rfl, one_mul]; exact hgse.trans hsq
      have hden : (1 + relayAmpSq benchmark3DNetwork *
            gainSqRE benchmark3DNetwork (plan.qE n) 2) * benchmark3DNetwork.sigmaSq ≤ 2 := by
        have hgre : gainSqRE benchmark3DNetwork (plan.qE n) 2 ≤ 1 := by
          change benchmark3DNetwork.beta0 / distSqRE benchmark3DNetwork (plan.qE n) 2 ≤ 1
          rw [show benchmark3DNetwork.beta0 = 1 from rfl]
          exact div_le_one_of_le₀ hdRE_ge (by positivity)
        have hgre_nonneg : 0 ≤ gainSqRE benchmark3DNetwork (plan.qE n) 2 :=
          (gainSqRE_pos hw (plan.qE n) hzR).le
        rw [benchmark3D_relayAmpSq, show benchmark3DNetwork.sigmaSq = 1 from rfl, mul_one]
        nlinarith
      have hden_pos :
          0 < (1 + relayAmpSq benchmark3DNetwork *
            gainSqRE benchmark3DNetwork (plan.qE n) 2) * benchmark3DNetwork.sigmaSq :=
        mul_pos (add_pos zero_lt_one (mul_pos (relayAmpSq_pos hw) (gainSqRE_pos hw _ hzR)))
          hw.sigmaSq_pos
      exact (by norm_num : (1 / 40 : ℝ) = (1 / 20) / 2).le.trans
        (div_le_div₀ ((by norm_num : (0 : ℝ) ≤ 1 / 20).trans hnum) hnum hden_pos hden)
    exact hsnrD.trans ((by norm_num : (1 / 500 : ℝ) ≤ 1 / 40).trans hsnrE)
  have hp1 : IsFeasibleP1 benchmark3DNetwork 2 plan :=
    ⟨heav, hhorKin, benchmark3D_horPower_le, hjam⟩
  let traj0 : SlackTrajectory2D benchmark3DNetwork.N :=
    { plan := plan
      S1 := fun n ↦ rateD benchmark3DNetwork (plan.qE n) 2 (plan.PE n)
      S2 := fun n ↦ rateE1 benchmark3DNetwork (plan.qE n) 2
      S3 := fun n ↦ rateE2 benchmark3DNetwork (plan.qE n) 2
      dHatSE := fun n ↦ distSqSE benchmark3DNetwork (plan.qE n) 2
      dHatRE := fun n ↦ distSqRE benchmark3DNetwork (plan.qE n) 2
      dHatED := fun n ↦ distSqED benchmark3DNetwork (plan.qE n) 2
      upsilon := fun n ↦ ‖plan.vXY n‖
      tau := fun n ↦ Real.sqrt (Real.sqrt (1 + ‖plan.vXY n‖ ^ 4 /
        (4 * benchmark3DNetwork.v0 ^ 4)) - ‖plan.vXY n‖ ^ 2 /
        (2 * benchmark3DNetwork.v0 ^ 2)) }
  have htau_pos : ∀ n : Fin (benchmark3DNetwork.N + 1), 0 < traj0.tau n := fun n ↦
    Real.sqrt_pos.mpr (horizontalPower_radicand_pos hw ‖plan.vXY n‖)
  have hprop0 : IsPropulsionRelaxed benchmark3DNetwork plan
      traj0.upsilon traj0.tau traj0.tau traj0.upsilon := by
    refine ⟨htau_pos, le_trans (le_of_eq ?_) hp1.horPower, ?_, fun _ ↦ le_rfl⟩
    · congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [relaxedSlotHorPower_def, horizontalPower_def]; dsimp [traj0]; ring
    · intro n; rw [phiTauLb_self, inv_tau_sq_le_iff hw.v0_pos (htau_pos n)]
      exact le_of_eq (Real.sq_sqrt (horizontalPower_radicand_pos hw ‖plan.vXY n‖).le).symm
  have hp1a : IsFeasibleP1_1a benchmark3DNetwork 2 traj0 traj0.tau traj0.upsilon := by
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_, hhorKin, hprop0, hjam⟩
    intro n
    have hev := heav n
    rw [rateE_eq_sub hw _ hz0 hzR] at hev
    exact hev
  have hp1b : IsFeasibleP1_1b benchmark3DNetwork 2 traj0 traj0.tau traj0.upsilon := by
    refine ⟨?_, ?_, ?_, hp1a.S1_le_S2_sub_S3, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun _ ↦ distSqED_pos _ _ hz0, hhorKin, hprop0, hjam⟩
    · intro n; change rateD _ _ _ _ ≤ hatRateD _ _ _; rw [hatRateD_distSqED]
    · intro n; change rateE1 _ _ _ ≤ hatRateE1 _ _ _; rw [hatRateE1_def, rateE1_def, rateE1Term_def]
    · intro n; change hatRateE2 _ _ ≤ rateE2 _ _ _; rw [hatRateE2_def, rateE2_def]
  have hp12_self : IsFeasibleP1_2 benchmark3DNetwork plan.qE (fun _ ↦ 2) plan.PE :=
    (isFeasibleP1_2_def _ _ _ _).mpr fun n ↦ ⟨heav n, hjam.nonneg n, hjam.le_max n⟩
  have halg1 : IsAlgorithm1Step benchmark3DNetwork 2 plan plan :=
    ⟨traj0, traj0, traj0.tau, traj0.upsilon, rfl, hp1b,
      by rw [avgSlackObjective2D_def, avgEavesdropRate_def], rfl,
      isFeasibleP1_1b_to_P1_1cRepaired_self hp1b, fun _ ↦ rfl, le_rfl, rfl, rfl, rfl,
      (isFeasibleP1_2_to_P1_2a_self hw hp12_self).1, le_rfl⟩
  refine ⟨hp1, ⟨traj0, traj0, traj0.tau, traj0.upsilon, hp1a, hp1b,
    isFeasibleP1_1b_to_P1_1cRepaired_self hp1b⟩, halg1, ?_⟩
  rw [avgEavesdropRate_def]
  exact mul_pos (by simp only [benchmark3DNetwork]; norm_num)
    (Finset.sum_pos (fun n _ ↦ rateD_pos hw (plan.qE n) hz0 (hjam.nonneg n)) ⟨0, Finset.mem_univ 0⟩)

/-- Joint feasibility witness on `benchmark3DNetwork`: the straight-line ascending 3D flight plan
with `P_E = 1000` is feasible for `P_2`, `P_{2.1}`, `P_{2.2}`, `P_{2.3}^{\mathrm{rep}}`,
`Hor3Db`, `Hor3Dc^{\mathrm{rep}}`, and `IsAlgorithm2Step`, with strictly positive vertical
propulsion power and average eavesdropping rate. -/
theorem benchmark3DNetwork_feasible :
    let plan := initFlightPlan3D benchmark3DNetwork (fun _ ↦ 1000)
    IsFeasibleP2 benchmark3DNetwork plan ∧
      IsFeasibleP2_1 benchmark3DNetwork plan ∧
      (∃ traj3 : SlackTrajectory3D benchmark3DNetwork.N,
        IsFeasibleP2_2 benchmark3DNetwork traj3 ∧
        IsFeasibleP2_3Repaired benchmark3DNetwork traj3 traj3.plan3.zE traj3.zh traj3.zER) ∧
      (∃ (traj2 : SlackTrajectory2D benchmark3DNetwork.N)
          (tau0 upsilon0 : Fin (benchmark3DNetwork.N + 1) → ℝ),
        IsFeasibleHor3Db benchmark3DNetwork plan.zE traj2 tau0 upsilon0 ∧
        IsFeasibleHor3DcRepaired benchmark3DNetwork plan.zE traj2 traj2.plan.qE
          traj2.dHatSE traj2.dHatRE traj2.dHatED tau0 upsilon0) ∧
      IsAlgorithm2Step benchmark3DNetwork plan plan ∧
      0 < avgVerPower benchmark3DNetwork plan.vZ ∧
      0 < avgEavesdropRate benchmark3DNetwork plan.plan2.qE plan.zE plan.plan2.PE := by
  intro plan
  have hw := benchmark3DNetwork_wellFormed
  have hhorKin : HasHorizontalKinematics benchmark3DNetwork plan.plan2 := by
    refine hasHorizontalKinematics_initFlightPlan2D hw (fun _ ↦ 1000) ?_
    have hnorm : ‖benchmark3DNetwork.qF - benchmark3DNetwork.qI‖ = 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by
        rw [show benchmark3DNetwork.qF - benchmark3DNetwork.qI = !₂[(2 : ℝ), 0] - !₂[0, 0] from rfl,
          benchmark3D_norm_sq]; norm_num)
    rw [hnorm]; simp only [benchmark3DNetwork]; norm_num
  have hverKin : HasVerticalKinematics benchmark3DNetwork plan :=
    hasVerticalKinematics_initFlightPlan3D hw (fun _ ↦ 1000)
      (by simp only [benchmark3DNetwork]; norm_num)
      (by simp only [benchmark3DNetwork]; norm_num)
      (by simp only [benchmark3DNetwork]; norm_num)
      (by simp only [benchmark3DNetwork]; norm_num)
      (by simp only [benchmark3DNetwork]; norm_num)
  have hverPow : avgVerPower benchmark3DNetwork plan.vZ ≤ benchmark3DNetwork.PverAve := by
    rw [show plan.vZ = (initFlightPlan3D benchmark3DNetwork (fun _ ↦ 1000)).vZ from rfl,
      avgVerPower_initFlightPlan3D hw (fun _ ↦ 1000)]
    simp only [benchmark3DNetwork]; norm_num
  have hjam : HasJammingPowerBounds benchmark3DNetwork plan.plan2.PE :=
    ⟨fun _ ↦ by change (0 : ℝ) ≤ 1000; norm_num,
     fun _ ↦ by
       change (1000 : ℝ) ≤ benchmark3DNetwork.PEmax
       simp only [benchmark3DNetwork]; norm_num⟩
  have heav : ∀ n : Fin (benchmark3DNetwork.N + 1),
      rateD benchmark3DNetwork (plan.plan2.qE n) (plan.zE n) (plan.plan2.PE n) ≤
        rateE benchmark3DNetwork (plan.plan2.qE n) (plan.zE n) := by
    intro n
    have hz0 := hverKin.zE_ne_zero hw n
    have hzR := hverKin.zE_ne_zR hw n
    rw [rateD_le_rateE_iff_snrD_le_snrE hw _ hz0 hzR (hjam.nonneg n)]
    exact (benchmark3D_snrD_le n hz0).trans
      ((by norm_num : (1 / 500 : ℝ) ≤ 1 / 40).trans (benchmark3D_snrE_ge hw n hz0 hzR))
  have hp2 : IsFeasibleP2 benchmark3DNetwork plan :=
    ⟨heav, hhorKin, benchmark3D_horPower_le, hjam, hverKin, hverPow⟩
  have hp21 : IsFeasibleP2_1 benchmark3DNetwork plan := isFeasibleP2_to_P2_1 hp2
  let hor0 : SlackTrajectory2D benchmark3DNetwork.N :=
    { plan := plan.plan2
      S1 := fun n ↦ rateD benchmark3DNetwork (plan.plan2.qE n) (plan.zE n) (plan.plan2.PE n)
      S2 := fun n ↦ rateE1 benchmark3DNetwork (plan.plan2.qE n) (plan.zE n)
      S3 := fun n ↦ rateE2 benchmark3DNetwork (plan.plan2.qE n) (plan.zE n)
      dHatSE := fun n ↦ distSqSE benchmark3DNetwork (plan.plan2.qE n) (plan.zE n)
      dHatRE := fun n ↦ distSqRE benchmark3DNetwork (plan.plan2.qE n) (plan.zE n)
      dHatED := fun n ↦ distSqED benchmark3DNetwork (plan.plan2.qE n) (plan.zE n)
      upsilon := fun n ↦ ‖plan.plan2.vXY n‖
      tau := fun n ↦ Real.sqrt (Real.sqrt (1 + ‖plan.plan2.vXY n‖ ^ 4 /
        (4 * benchmark3DNetwork.v0 ^ 4)) - ‖plan.plan2.vXY n‖ ^ 2 /
        (2 * benchmark3DNetwork.v0 ^ 2)) }
  have htau_pos : ∀ n : Fin (benchmark3DNetwork.N + 1), 0 < hor0.tau n := fun n ↦
    Real.sqrt_pos.mpr (horizontalPower_radicand_pos hw ‖plan.plan2.vXY n‖)
  have hprop0 : IsPropulsionRelaxed benchmark3DNetwork plan.plan2
      hor0.upsilon hor0.tau hor0.tau hor0.upsilon := by
    refine ⟨htau_pos, le_trans (le_of_eq ?_) hp2.horPower, ?_, fun _ ↦ le_rfl⟩
    · congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [relaxedSlotHorPower_def, horizontalPower_def]; dsimp [hor0]; ring
    · intro n; rw [phiTauLb_self, inv_tau_sq_le_iff hw.v0_pos (htau_pos n)]
      exact le_of_eq (Real.sq_sqrt (horizontalPower_radicand_pos hw ‖plan.plan2.vXY n‖).le).symm
  have hhor0b : IsFeasibleHor3Db benchmark3DNetwork plan.zE hor0 hor0.tau hor0.upsilon := by
    refine ⟨?_, ?_, ?_, ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun n ↦ distSqED_pos _ _ (hp2.zE_ne_zero hw n), hp2.horKinematics, hprop0, hp2.jamming⟩
    · intro n; change rateD _ _ _ _ ≤ hatRateD _ _ _; rw [hatRateD_distSqED]
    · intro n; change rateE1 _ _ _ ≤ hatRateE1 _ _ _; rw [hatRateE1_def, rateE1_def, rateE1Term_def]
    · intro n; change hatRateE2 _ _ ≤ rateE2 _ _ _; rw [hatRateE2_def, rateE2_def]
    · intro n
      have hev := hp2.eavesdrop n
      rw [rateE_eq_sub hw _ (hp2.zE_ne_zero hw n) (hp2.zE_ne_zR hw n)] at hev
      exact hev
  let ver0 : SlackTrajectory3D benchmark3DNetwork.N :=
    { plan3 := plan
      S4 := fun n ↦ rateD benchmark3DNetwork (plan.plan2.qE n) (plan.zE n) (plan.plan2.PE n)
      S5 := fun n ↦ rateE1 benchmark3DNetwork (plan.plan2.qE n) (plan.zE n)
      S6 := fun n ↦ rateE2 benchmark3DNetwork (plan.plan2.qE n) (plan.zE n)
      zh := fun n ↦ plan.zE n ^ 2
      zER := fun n ↦ (plan.zE n - benchmark3DNetwork.zR) ^ 2 }
  have hver0_2 : IsFeasibleP2_2 benchmark3DNetwork ver0 := by
    refine ⟨?_, ?_, ?_, ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun n ↦ sq_pos_of_ne_zero (hp2.zE_ne_zero hw n), hp2.verKinematics, hp2.verPower⟩
    · intro n
      rw [tildeRateD_eq_hatRateD]
      dsimp only [ver0]
      rw [tildeDistSqED_apply, ← distSqED_eq, hatRateD_distSqED]
    · intro n
      rw [tildeRateE1_eq_hatRateE1]
      dsimp only [ver0]
      rw [tildeDistSqSE_apply, tildeDistSqRE_apply, ← distSqSE_eq, ← distSqRE_eq,
        hatRateE1_def, rateE1_def, rateE1Term_def]
    · intro n
      rw [tildeRateE2_eq_hatRateE2]
      dsimp only [ver0]
      rw [tildeDistSqRE_apply, ← distSqRE_eq, hatRateE2_def, rateE2_def]
    · intro n
      have hev := hp2.eavesdrop n
      rw [rateE_eq_sub hw _ (hp2.zE_ne_zero hw n) (hp2.zE_ne_zR hw n)] at hev
      exact hev
  have hp12_self : IsFeasibleP1_2 benchmark3DNetwork plan.plan2.qE plan.zE plan.plan2.PE :=
    (isFeasibleP1_2_def _ _ _ _).mpr fun n ↦ ⟨heav n, hjam.nonneg n, hjam.le_max n⟩
  have halg2 : IsAlgorithm2Step benchmark3DNetwork plan plan := by
    refine ⟨hor0, hor0, hor0.tau, hor0.upsilon, ver0, ver0, rfl, hhor0b,
      by rw [avgSlackObjective2D_def, avgEavesdropRate_def], rfl,
      isFeasibleHor3Db_to_Hor3DcRepaired_self hhor0b, fun _ ↦ rfl, le_rfl, rfl, rfl,
      fun n ↦ ⟨hver0_2.zh_pos n, sq_pos_of_ne_zero (sub_ne_zero.mpr (hp2.zE_ne_zR hw n))⟩,
      rfl, isFeasibleP2_2_to_P2_3Repaired_self hver0_2,
      by rw [avgEavesdropRate_def, avgSlackObjective3D_def], rfl, rfl, rfl, rfl, rfl, rfl,
      (isFeasibleP1_2_to_P1_2a_self hw hp12_self).1, le_rfl⟩
  refine ⟨hp2, hp21, ⟨ver0, hver0_2, isFeasibleP2_2_to_P2_3Repaired_self hver0_2⟩,
    ⟨hor0, hor0.tau, hor0.upsilon, hhor0b, isFeasibleHor3Db_to_Hor3DcRepaired_self hhor0b⟩,
    halg2, ?_, ?_⟩
  · rw [show plan.vZ = (initFlightPlan3D benchmark3DNetwork (fun _ ↦ 1000)).vZ from rfl,
      avgVerPower_initFlightPlan3D hw (fun _ ↦ 1000)]; simp only [benchmark3DNetwork]; norm_num
  · rw [avgEavesdropRate_def]
    exact mul_pos (by simp only [benchmark3DNetwork]; norm_num)
      (Finset.sum_pos (fun n _ ↦ rateD_pos hw (plan.plan2.qE n) (hverKin.zE_ne_zero hw n)
        (hjam.nonneg n)) ⟨0, Finset.mem_univ 0⟩)

end Witnesses

section ErrataCounterexamples

/-- **Discrepancy 1**: on the well-formed `benchmark3DNetwork` (`v_0 = 1`),
at `υ = 2` and `τ = 1/3 > 0`, the paper's printed inequality `1 / τ^2 ≤ τ^2 + υ^4 / v_0^2` holds
(`9 ≤ 145/9`), whereas the induced-power inequality
`√(1 + υ^4 / (4 v_0^4)) - υ^2 / (2 v_0^2) ≤ τ^2` (`√5 - 2 ≤ 1/9`) is false. -/
theorem errata_power_tau_paper_exponent_counterexample :
    let net := benchmark3DNetwork
    net.IsWellFormed ∧ (0 : ℝ) < 1 / 3 ∧
      1 / (1 / 3 : ℝ) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 + (2 : ℝ) ^ 4 / net.v0 ^ 2 ∧
      ¬ (Real.sqrt (1 + (2 : ℝ) ^ 4 / (4 * net.v0 ^ 4)) - (2 : ℝ) ^ 2 / (2 * net.v0 ^ 2) ≤
          (1 / 3 : ℝ) ^ 2) := by
  refine ⟨benchmark3DNetwork_wellFormed, by norm_num,
    by simp only [benchmark3DNetwork]; norm_num, ?_⟩
  intro hle
  simp only [benchmark3DNetwork] at hle
  norm_num at hle
  rw [Real.sqrt_le_iff] at hle
  norm_num at hle

/-- **Discrepancy 2 (Eq. (16), `double0629.tex:593`)**: omitting the zero-order term `(τ_n^{(j)})^2`
in the tangent expansion of `τ_n^2 + υ_n^2 / v_0^2` violates expansion-point tightness: at
`τ_0 = 1, υ_0 = 1` on `benchmark3DNetwork`, the printed formula evaluates to `1` while
`τ_0^2 + υ_0^2 / v_0^2 = 2`. -/
theorem errata_phiTauLb_missing_sq_counterexample :
    let net := benchmark3DNetwork
    let τ0 : ℝ := 1
    let υ0 : ℝ := 1
    net.IsWellFormed ∧
      2 * τ0 * (τ0 - τ0) + υ0 ^ 2 / net.v0 ^ 2 + (2 * υ0 / net.v0 ^ 2) * (υ0 - υ0) ≠
        τ0 ^ 2 + υ0 ^ 2 / net.v0 ^ 2 := by
  refine ⟨benchmark3DNetwork_wellFormed, ?_⟩
  simp only [benchmark3DNetwork]; norm_num

/-- **Discrepancy 3**: in Eq. `(22)` of `arXiv:2407.07314v1`, omitting the `1/2`
factor on the cross-derivative radical in `B_1` and `C_1` and writing `(d̂_{SE}^{(j)})^2` instead of
`(d̂_{SE}^{(j)})^3` makes the printed linear expression strictly exceed `R̂_{E1}` at
`dSE0 = 1, dRE0 = 2/51, dSE = 81/100, dRE = 2/51` on `benchmark3DNetwork`, refuting the claimed
global lower bound `R̂_{E1} ≥ φ_{RE1}^{lb}`. -/
theorem errata_phiRE1Lb_paper_not_minorant_counterexample :
    let net := benchmark3DNetwork
    let dSE0 : ℝ := 1
    let dRE0 : ℝ := 2 / 51
    let dSE : ℝ := 81 / 100
    let dRE : ℝ := 2 / 51
    let A1 := 1 + net.beta0 * relayAmpSq net / dRE0 + net.rhoS * net.beta0 / dSE0 +
      net.rhoS * net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dRE0) +
      net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dSE0 * dRE0))
    let B1_paper := -net.beta0 * relayAmpSq net / dRE0 ^ 2 -
      net.beta0 ^ 2 * relayAmpSq net * net.rhoS / (distSqSR net * dRE0 ^ 2) -
      net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dSE0 * distSqSR net * dRE0 ^ 3))
    let C1_paper := -net.beta0 * net.rhoS / dSE0 ^ 2 -
      net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dRE0 * dSE0 ^ 2))
    net.IsWellFormed ∧ 0 < dSE0 ∧ 0 < dRE0 ∧ 0 < dSE ∧ 0 < dRE ∧
      hatRateE1 net dSE dRE <
        Real.logb 2 A1 + (B1_paper / (Real.log 2 * A1)) * (dRE - dRE0) +
          (C1_paper / (Real.log 2 * A1)) * (dSE - dSE0) := by
  refine ⟨benchmark3DNetwork_wellFormed, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hdSR : distSqSR benchmark3DNetwork = 101 := by
    rw [distSqSR_eq]; simp only [benchmark3DNetwork]; rw [benchmark3D_norm_sq]; norm_num
  have hrho : benchmark3DNetwork.rhoS = 1 := by
    rw [RelayNetwork.rhoS_def]; simp only [benchmark3DNetwork]; norm_num
  have hsqrt1 : Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * relayAmpSq benchmark3DNetwork /
      (distSqSR benchmark3DNetwork * (1 : ℝ) * (2 / 51))) = 1 := by
    rw [benchmark3D_relayAmpSq, hdSR]
    have hval : (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
        (101 * (1 : ℝ) * (2 / 51)) : ℝ) = 1 := by simp only [benchmark3DNetwork]; norm_num
    rw [hval]; exact Real.sqrt_one
  have hsqrt2 : Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * relayAmpSq benchmark3DNetwork /
      ((81 / 100 : ℝ) * distSqSR benchmark3DNetwork * (2 / 51))) = 10 / 9 := by
    rw [benchmark3D_relayAmpSq, hdSR]
    have hval : (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
        ((81 / 100 : ℝ) * 101 * (2 / 51)) : ℝ) = (10 / 9) ^ 2 := by
      simp only [benchmark3DNetwork]; norm_num
    rw [hval]; exact Real.sqrt_sq (by norm_num)
  have hsqrt3 : Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * relayAmpSq benchmark3DNetwork /
      (distSqSR benchmark3DNetwork * (2 / 51 : ℝ) * (1 : ℝ) ^ 2)) = 1 := by
    rw [benchmark3D_relayAmpSq, hdSR]
    have hval : (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
        (101 * (2 / 51 : ℝ) * (1 : ℝ) ^ 2) : ℝ) = 1 := by simp only [benchmark3DNetwork]; norm_num
    rw [hval]; exact Real.sqrt_one
  have hA1 :
      (1 + benchmark3DNetwork.beta0 * (101 / 102) / (2 / 51) +
        1 * benchmark3DNetwork.beta0 / 1 +
        1 * benchmark3DNetwork.beta0 ^ 2 * (101 / 102) / (101 * (2 / 51)) + 1 * 1 : ℝ) =
        57 / 2 := by
    simp only [benchmark3DNetwork]; norm_num
  have hA : (1 + benchmark3DNetwork.beta0 * (101 / 102) / (2 / 51) +
      1 * (10 / 9 + benchmark3DNetwork.beta0 ^ 2 * (101 / 102) / (101 * (2 / 51)) +
        benchmark3DNetwork.beta0 / (81 / 100)) : ℝ) = 4673 / 162 := by
    simp only [benchmark3DNetwork]; norm_num
  have hC : ((-benchmark3DNetwork.beta0 * 1 / 1 ^ 2 - 1 * 1) / (Real.log 2 * (57 / 2)) *
      (81 / 100 - 1) : ℝ) = (1 / 75) / Real.log 2 := by
    simp only [benchmark3DNetwork]; norm_num; ring
  rw [hatRateE1_def, hsqrt1, hsqrt2, hsqrt3, hdSR, hrho, benchmark3D_relayAmpSq, hA1, hA]
  simp only [sub_self, mul_zero, add_zero]
  rw [hC, ← Real.log_div_log, ← Real.log_div_log]
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_diff : Real.log (4673 / 162 : ℝ) - Real.log (57 / 2 : ℝ) < 1 / 75 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have hle := Real.log_le_sub_one_of_pos (x := (4673 / 162 : ℝ) / (57 / 2)) (by norm_num)
    linarith [show (4673 / 162 : ℝ) / (57 / 2) - 1 < 1 / 75 by norm_num]
  have hdiv : (Real.log (4673 / 162 : ℝ) - Real.log (57 / 2 : ℝ)) / Real.log 2 <
      (1 / 75) / Real.log 2 := div_lt_div_of_pos_right hlog_diff hln2
  linarith [sub_div (Real.log (4673 / 162 : ℝ)) (Real.log (57 / 2 : ℝ)) (Real.log 2)]

/-- **Discrepancy 4 (Eqs. (26b) & (26d))**: the paper's `P_{1.1c}` constraints
`S_1 ≤ φ_{RD}^{ub}` and `S_3 ≥ φ_{RE2}^{lb}` do **not** inner-approximate `P_{1.1b}` away from the
expansion point: on `benchmark3DNetwork` at altitude `z_E = 2`, there exists a 2D slack trajectory
satisfying `IsFeasibleP1_1c` (setting `S_3[n] = φ_{RE2}^{lb}(1, d̂_{RE}[n])`) that strictly violates
`IsFeasibleP1_1b` (`S_3[0] < R̂_{E2}[0]`). -/
theorem errata_P1_1c_paper_not_inner_approx_counterexample :
    let net := benchmark3DNetwork
    ∃ (traj : SlackTrajectory2D net.N) (q0 : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2))
      (dSE0 dRE0 dED0 tau0 upsilon0 : Fin (net.N + 1) → ℝ),
      net.IsWellFormed ∧ (∀ n, 0 < dSE0 n) ∧ (∀ n, 0 < dRE0 n) ∧ (∀ n, 0 < dED0 n) ∧
        IsFeasibleP1_1c net 2 traj q0 dSE0 dRE0 dED0 tau0 upsilon0 ∧
        ¬ IsFeasibleP1_1b net 2 traj tau0 upsilon0 := by
  intro net
  have hw := benchmark3DNetwork_wellFormed
  obtain ⟨_, ⟨_, trajB, tau0, upsilon0, _, hp1b, _⟩, _, _⟩ := benchmark2DNetwork_feasible
  let dRE0 : Fin (net.N + 1) → ℝ := fun _ ↦ 1
  let traj : SlackTrajectory2D net.N :=
    { trajB with
      S2 := fun n ↦ phiRE1Lb net (trajB.dHatSE n) 1 (trajB.dHatSE n) (trajB.dHatRE n)
      S3 := fun n ↦ phiRE2Lb net 1 (trajB.dHatRE n)
      S1 := fun n ↦ min (trajB.S1 n)
        (phiRE1Lb net (trajB.dHatSE n) 1 (trajB.dHatSE n) (trajB.dHatRE n) -
          phiRE2Lb net 1 (trajB.dHatRE n)) }
  refine ⟨traj, trajB.plan.qE, trajB.dHatSE, dRE0, trajB.dHatED, tau0, upsilon0, hw,
    fun n ↦ (distSqSE_pos net _ (by norm_num)).trans_le (hp1b.distSqSE_le_dHatSE n),
    fun _ ↦ by norm_num [dRE0], hp1b.dHatED_pos, ?_, ?_⟩
  · refine ⟨?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_, hp1b.distSqSE_le_dHatSE,
      hp1b.distSqRE_le_dHatRE, ?_, hp1b.dHatED_pos, hp1b.kinematics, hp1b.propulsion, hp1b.jamming⟩
    · intro n
      rw [phiRDUb_self]; exact (min_le_left _ _).trans (hp1b.S1_le_hatRateD n)
    · intro n; exact min_le_right _ _
    · intro n
      rw [phiUedLb_self]; exact hp1b.dHatED_le_distSqED n
  · intro hp1b'
    have hle : hatRateE2 net (trajB.dHatRE 0) ≤ phiRE2Lb net 1 (trajB.dHatRE 0) :=
      hp1b'.hatRateE2_le_S3 0
    have hdRE0_ge : 101 ≤ trajB.dHatRE 0 := by
      have hq0 : trajB.plan.qE 0 = net.qI := hp1b.kinematics.qE_init
      have hd0 : distSqRE net (trajB.plan.qE 0) 2 = 101 := by
        rw [hq0, distSqRE_eq]; simp only [net, benchmark3DNetwork]
        rw [benchmark3D_norm_sq]; norm_num
      linarith [hp1b.distSqRE_le_dHatRE 0]
    have hpos : 0 < hatRateE2 net (trajB.dHatRE 0) := by
      rw [hatRateE2_def, benchmark3D_relayAmpSq]
      refine Real.logb_pos (by norm_num) ?_
      have hdiv : 0 < net.beta0 * (101 / 102) / trajB.dHatRE 0 :=
        div_pos (by simp only [net, benchmark3DNetwork]; norm_num) (by linarith)
      linarith
    have hneg : phiRE2Lb net 1 (trajB.dHatRE 0) < 0 := by
      rw [phiRE2Lb_def, benchmark3D_relayAmpSq]
      have hA2 : (1 + net.beta0 * (101 / 102) / 1 : ℝ) = 203 / 102 := by
        simp only [net, benchmark3DNetwork]; norm_num
      have hB2 : (-(net.beta0 * (101 / 102)) / 1 ^ 2 : ℝ) = -101 / 102 := by
        simp only [net, benchmark3DNetwork]; norm_num
      dsimp only
      rw [hA2, hB2, ← Real.log_div_log]
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog : Real.log (203 / 102 : ℝ) < 1 := by
        have h1 := Real.log_le_sub_one_of_pos (x := (203 / 102 : ℝ)) (by norm_num)
        linarith
      have hterm : (-101 / 102 : ℝ) / (Real.log 2 * (203 / 102)) * (trajB.dHatRE 0 - 1) ≤
          (-10100 / 203) / Real.log 2 := by
        have h1 : 100 ≤ trajB.dHatRE 0 - 1 := by linarith
        have h2 : (-101 / 102 : ℝ) / (Real.log 2 * (203 / 102)) = (-101 / 203) / Real.log 2 := by
          field_simp
        rw [h2, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hln2.le
      have hsum : Real.log (203 / 102 : ℝ) / Real.log 2 + (-10100 / 203) / Real.log 2 < 0 := by
        rw [← add_div]
        exact div_neg_of_neg_of_pos (by linarith) hln2
      linarith
    linarith

/-- **Discrepancy 5**: in Eq. `(35)` of `arXiv:2407.07314v1`, swapping `d̃_{SE}`
and `d̃_{RE}` between `B_4` and `C_4` and omitting the `1/2` factor on the radical makes the printed
linear expression strictly exceed `R̃_{E1}` on `benchmark3DNetwork` at `q_E = (10, 0)`,
`zh0 = 1, zER0 = 2/51, zh = 1, zER = 1` (`d̃_{SE}^{(j)} = 101, d̃_{RE}^{(j)} = 2/51`), refuting the
claimed global lower bound `R̃_{E1} ≥ ς_{RE1}^{lb}`. -/
theorem errata_varsigmaRE1Lb_paper_not_minorant_counterexample :
    let net := benchmark3DNetwork
    let qE : EuclideanSpace ℝ (Fin 2) := !₂[(10 : ℝ), 0]
    let zh0 : ℝ := 1
    let zER0 : ℝ := 2 / 51
    let zh : ℝ := 1
    let zER : ℝ := 1
    let dSE0 := tildeDistSqSE net qE zh0
    let dRE0 := tildeDistSqRE net qE zER0
    let A4 := 1 + net.beta0 * relayAmpSq net / dRE0 + net.rhoS * net.beta0 / dSE0 +
      net.rhoS * net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dRE0) +
      net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dSE0 * dRE0))
    let B4_paper := -net.beta0 * relayAmpSq net / dRE0 ^ 2 -
      net.beta0 ^ 2 * relayAmpSq net * net.rhoS / (distSqSR net * dRE0 ^ 2) -
      net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dSE0 * distSqSR net * dRE0 ^ 3))
    let C4_paper := -net.beta0 * net.rhoS / dSE0 ^ 2 -
      net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dSE0 ^ 3 * dRE0))
    net.IsWellFormed ∧ 0 < dSE0 ∧ 0 < dRE0 ∧
      tildeRateE1 net qE zh zER <
        Real.logb 2 A4 + (B4_paper / (Real.log 2 * A4)) * (zh - zh0) +
          (C4_paper / (Real.log 2 * A4)) * (zER - zER0) := by
  have hdSE0 : tildeDistSqSE benchmark3DNetwork !₂[(10 : ℝ), 0] 1 = 101 := by
    rw [tildeDistSqSE_apply]; simp only [benchmark3DNetwork]; rw [benchmark3D_norm_sq]; norm_num
  have hdRE0 : tildeDistSqRE benchmark3DNetwork !₂[(10 : ℝ), 0] (2 / 51) = 2 / 51 := by
    rw [tildeDistSqRE_apply]; simp only [benchmark3DNetwork]; rw [benchmark3D_norm_sq]; norm_num
  have hdRE : tildeDistSqRE benchmark3DNetwork !₂[(10 : ℝ), 0] 1 = 1 := by
    rw [tildeDistSqRE_apply]; simp only [benchmark3DNetwork]; rw [benchmark3D_norm_sq]; norm_num
  refine ⟨benchmark3DNetwork_wellFormed, by rw [hdSE0]; norm_num, by rw [hdRE0]; norm_num, ?_⟩
  have hdSR : distSqSR benchmark3DNetwork = 101 := by
    rw [distSqSR_eq]; simp only [benchmark3DNetwork]; rw [benchmark3D_norm_sq]; norm_num
  have hrho : benchmark3DNetwork.rhoS = 1 := by
    rw [RelayNetwork.rhoS_def]; simp only [benchmark3DNetwork]; norm_num
  rw [tildeRateE1_eq_hatRateE1, hatRateE1_def, hdSE0, hdRE0, hdRE, hdSR, hrho,
    benchmark3D_relayAmpSq]
  simp only [sub_self, mul_zero, add_zero]
  have harg_le :
      1 + benchmark3DNetwork.beta0 * (101 / 102) / 1 +
        1 * (Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) / (101 * 101 * 1)) +
          benchmark3DNetwork.beta0 ^ 2 * (101 / 102) / (101 * 1) +
          benchmark3DNetwork.beta0 / 101) ≤ 4 := by
    have hs : Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) / (101 * 101 * 1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by simp only [benchmark3DNetwork]; norm_num⟩
    simp only [benchmark3DNetwork] at hs ⊢; norm_num at hs ⊢; linarith
  have harg_pos :
      0 < 1 + benchmark3DNetwork.beta0 * (101 / 102) / 1 +
        1 * (Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) / (101 * 101 * 1)) +
          benchmark3DNetwork.beta0 ^ 2 * (101 / 102) / (101 * 1) +
          benchmark3DNetwork.beta0 / 101) := by
    have hs : 0 ≤ Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) / (101 * 101 * 1)) :=
      Real.sqrt_nonneg _
    simp only [benchmark3DNetwork] at hs ⊢; norm_num at hs ⊢; linarith
  have hlhs : Real.logb 2 (1 + benchmark3DNetwork.beta0 * (101 / 102) / 1 +
      1 * (Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) / (101 * 101 * 1)) +
        benchmark3DNetwork.beta0 ^ 2 * (101 / 102) / (101 * 1) +
        benchmark3DNetwork.beta0 / 101)) ≤ 2 := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) harg_pos harg_le
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  have hA4_ge :
      (16 : ℝ) <
        1 + benchmark3DNetwork.beta0 * (101 / 102) / (2 / 51) +
          1 * benchmark3DNetwork.beta0 / 101 +
          1 * benchmark3DNetwork.beta0 ^ 2 * (101 / 102) / (101 * (2 / 51)) +
          1 * Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
            (101 * 101 * (2 / 51))) := by
    simp only [benchmark3DNetwork]; norm_num
    have hpos : (0 : ℝ) ≤ (Real.sqrt 101)⁻¹ := by positivity
    linarith
  have hrhs_gt :
      3 < Real.logb 2 (1 + benchmark3DNetwork.beta0 * (101 / 102) / (2 / 51) +
            1 * benchmark3DNetwork.beta0 / 101 +
            1 * benchmark3DNetwork.beta0 ^ 2 * (101 / 102) / (101 * (2 / 51)) +
            1 * Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
              (101 * 101 * (2 / 51)))) +
          (-benchmark3DNetwork.beta0 * 1 / 101 ^ 2 -
            1 * Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
              (101 * 101 ^ 3 * (2 / 51)))) /
          (Real.log 2 * (1 + benchmark3DNetwork.beta0 * (101 / 102) / (2 / 51) +
            1 * benchmark3DNetwork.beta0 / 101 +
            1 * benchmark3DNetwork.beta0 ^ 2 * (101 / 102) / (101 * (2 / 51)) +
            1 * Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
              (101 * 101 * (2 / 51))))) * (1 - 2 / 51) := by
    set A4v := 1 + benchmark3DNetwork.beta0 * (101 / 102) / (2 / 51) +
      1 * benchmark3DNetwork.beta0 / 101 +
      1 * benchmark3DNetwork.beta0 ^ 2 * (101 / 102) / (101 * (2 / 51)) +
      1 * Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) / (101 * 101 * (2 / 51)))
    have hlog16 : 4 < Real.logb 2 A4v := by
      have h16 : Real.logb 2 (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      rw [← h16]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) hA4_ge
    have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h1
      norm_num at h1
      linarith
    have hs2_le : Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
        (101 * 101 ^ 3 * (2 / 51))) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by simp only [benchmark3DNetwork]; norm_num⟩
    have hs2_nonneg : 0 ≤ Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
        (101 * 101 ^ 3 * (2 / 51))) := Real.sqrt_nonneg _
    have hnum_ge : (-2 : ℝ) ≤ (-benchmark3DNetwork.beta0 * 1 / 101 ^ 2 -
        1 * Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
          (101 * 101 ^ 3 * (2 / 51)))) * (1 - 2 / 51) := by
      simp only [benchmark3DNetwork] at hs2_le ⊢; norm_num at hs2_le ⊢; linarith
    have hden_gt : (8 : ℝ) < Real.log 2 * A4v := by nlinarith
    have hpen : (-1 : ℝ) < ((-benchmark3DNetwork.beta0 * 1 / 101 ^ 2 -
        1 * Real.sqrt (4 * benchmark3DNetwork.beta0 ^ 3 * (101 / 102) /
          (101 * 101 ^ 3 * (2 / 51)))) / (Real.log 2 * A4v)) * (1 - 2 / 51) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
      linarith
    linarith
  linarith

/-- **Discrepancy 6 (`P_{2.3}`, `double0629.tex:878-908`)**: replacing `R̃_{E2}` by its tangent
minorant `ς_{RE2}^{lb}` in `S_6 ≥ ς_{RE2}^{lb}` relaxes rather than inner-approximates `P_{2.2}`: on
`benchmark3DNetwork`, there exists a 3D slack trajectory satisfying `IsFeasibleP2_3` (setting
`S_6[n] = ς_{RE2}^{lb}(1, z_{ER}[n])` on a plan with `q_E = q_R`) that strictly violates
`IsFeasibleP2_2` (`S_6[0] < R̃_{E2}[0]`). -/
theorem errata_P2_3_paper_not_inner_approx_counterexample :
    let net := benchmark3DNetwork
    ∃ (traj : SlackTrajectory3D net.N) (zE0 zh0 zER0 : Fin (net.N + 1) → ℝ),
      net.IsWellFormed ∧ (∀ n, 0 < zh0 n) ∧ (∀ n, 0 < zER0 n) ∧
        IsFeasibleP2_3 net traj zE0 zh0 zER0 ∧
        ¬ IsFeasibleP2_2 net traj := by
  intro net
  have hw := benchmark3DNetwork_wellFormed
  let plan3 : FlightPlan3D net.N :=
    { plan2 := { qE := fun _ ↦ net.qR, vXY := fun _ ↦ 0, aXY := fun _ ↦ 0, PE := fun _ ↦ 0 }
      zE := initLinearZ net
      vZ := fun _ ↦ (net.HF - net.HI) / net.T
      aZ := fun _ ↦ 0 }
  have hverKin : HasVerticalKinematics net plan3 :=
    { zE_init := initLinearZ_zero net
      zE_final := initLinearZ_last hw.N_pos
      zE_step := fun n ↦ by
        dsimp only [plan3]
        rw [initLinearZ_apply, initLinearZ_apply, RelayNetwork.dt_def]
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        have hN : (net.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.N_pos.ne'
        have hT : net.T ≠ 0 := hw.T_pos.ne'
        field_simp; ring
      zE_ge_min := initLinearZ_ge_Hmin net (by simp only [net, benchmark3DNetwork]; norm_num)
        (by simp only [net, benchmark3DNetwork]; norm_num)
      zE_le_max := initLinearZ_le_Hmax net (by simp only [net, benchmark3DNetwork]; norm_num)
        (by simp only [net, benchmark3DNetwork]; norm_num)
      vZ_step := fun _ ↦ by dsimp only [plan3]; ring
      vZ_periodic := rfl
      abs_vZ_le := fun _ ↦ by simp only [net, benchmark3DNetwork, plan3]; norm_num
      abs_aZ_le := fun _ ↦ by simp only [net, benchmark3DNetwork, plan3]; norm_num }
  have hverPow : avgVerPower net plan3.vZ ≤ net.PverAve := by
    rw [avgVerPower_eq_sum_mul]
    dsimp only [plan3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [net, benchmark3DNetwork]
    norm_num
  let zE0 : Fin (net.N + 1) → ℝ := plan3.zE
  let zh0 : Fin (net.N + 1) → ℝ := fun n ↦ plan3.zE n ^ 2
  let zER0 : Fin (net.N + 1) → ℝ := fun _ ↦ 1
  let zER : Fin (net.N + 1) → ℝ := fun _ ↦ 101
  let traj : SlackTrajectory3D net.N :=
    { plan3 := plan3
      S5 := fun n ↦ varsigmaRE1Lb net net.qR (zh0 n) 1 (zh0 n) 101
      S6 := fun _ ↦ varsigmaRE2Lb net net.qR 1 101
      S4 := fun n ↦ min (varsigmaRDUb net net.qR 0 (zh0 n) (zh0 n))
        (varsigmaRE1Lb net net.qR (zh0 n) 1 (zh0 n) 101 - varsigmaRE2Lb net net.qR 1 101)
      zh := zh0
      zER := zER }
  have hzh0_pos : ∀ n, 0 < zh0 n := fun n ↦ sq_pos_of_ne_zero (hverKin.zE_ne_zero hw n)
  refine ⟨traj, zE0, zh0, zER0, hw, hzh0_pos, fun _ ↦ by norm_num [zER0], ?_, ?_⟩
  · refine ⟨?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_, ?_, ?_, hzh0_pos, hverKin, hverPow⟩
    · intro n; exact min_le_left _ _
    · intro n; exact min_le_right _ _
    · intro n; change zh0 n ≤ varsigmaHLb (zE0 n) (plan3.zE n); rw [varsigmaHLb_self]
    · intro n
      dsimp [traj, zER, plan3]
      rw [initLinearZ_apply]
      have hn_le : (n : ℝ) ≤ 2 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.isLt)
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      simp only [net, benchmark3DNetwork] at *
      nlinarith
  · intro hp22
    have hle : tildeRateE2 net net.qR 101 ≤ varsigmaRE2Lb net net.qR 1 101 :=
      hp22.tildeRateE2_le_S6 0
    have hd101 : tildeDistSqRE net net.qR 101 = 101 := by
      rw [tildeDistSqRE_apply, sub_self, norm_zero]; norm_num
    have hd1 : tildeDistSqRE net net.qR 1 = 1 := by
      rw [tildeDistSqRE_apply, sub_self, norm_zero]; norm_num
    have hpos : 0 < tildeRateE2 net net.qR 101 := by
      rw [tildeRateE2_eq_hatRateE2, hd101, hatRateE2_def, benchmark3D_relayAmpSq]
      refine Real.logb_pos (by norm_num) ?_
      simp only [net, benchmark3DNetwork]; norm_num
    have hneg : varsigmaRE2Lb net net.qR 1 101 < 0 := by
      rw [varsigmaRE2Lb_def, sub_self, norm_zero, zero_pow (by norm_num), zero_add,
        benchmark3D_relayAmpSq]
      have hA2 : (1 + net.beta0 * (101 / 102) / 1 : ℝ) = 203 / 102 := by
        simp only [net, benchmark3DNetwork]; norm_num
      have hB2 : (-(net.beta0 * (101 / 102)) / 1 ^ 2 : ℝ) = -101 / 102 := by
        simp only [net, benchmark3DNetwork]; norm_num
      dsimp only
      rw [hA2, hB2, ← Real.log_div_log]
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog : Real.log (203 / 102 : ℝ) < 1 := by
        have h1 := Real.log_le_sub_one_of_pos (x := (203 / 102 : ℝ)) (by norm_num)
        linarith
      have hterm : (-101 / 102 : ℝ) / (Real.log 2 * (203 / 102)) * (101 - 1) =
          (-10100 / 203) / Real.log 2 := by field_simp; ring
      rw [hterm, ← add_div]
      exact div_neg_of_neg_of_pos (by linarith) hln2
    linarith

/-- **Discrepancy 7 (Eq. (40), `double0629.tex:933-935`)**: dividing by `N + 1` instead of `N` in
the straight-line trajectory initialization causes the terminal horizontal position `q_E[N]` and
terminal altitude `z_E[N]` to miss `q_F` and `H_F` on `benchmark3DNetwork`. -/
theorem errata_initLinear_paper_denom_counterexample :
    let net := benchmark3DNetwork
    let nLast : Fin (net.N + 1) := Fin.last net.N
    net.IsWellFormed ∧
      net.qI + ((nLast : ℝ) / ((net.N : ℝ) + 1)) • (net.qF - net.qI) ≠ net.qF ∧
      net.HI + ((nLast : ℝ) / ((net.N : ℝ) + 1)) * (net.HF - net.HI) ≠ net.HF := by
  refine ⟨benchmark3DNetwork_wellFormed, ?_, ?_⟩
  · intro hq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hq
    simp [benchmark3DNetwork] at h0
    norm_num at h0
  · simp only [benchmark3DNetwork]; norm_num

/-- **Discrepancy 8 (`double0629.tex:636`)**: the printed formula for `R̂_{E1}[n]` places `ρ_S`
only in front of the square-root term, omitting `ρ_S` from `β_0 / d̂_{SE}[n]` and
`β_0^2 K^2 / (d_{SR} d̂_{RE}[n])`. On `benchmarkPowerNetwork` (`ρ_S = 25 / 24 ≠ 1`) at
`q_E = (28, 0), z_E = 36`, the printed formula evaluated at `(d_{SE}, d_{RE})` strictly differs
from `R_{E1}(q_E, z_E)`, whereas `hatRateE1` agrees with `R_{E1}(q_E, z_E)`. -/
theorem errata_hatRateE1_paper_rhoS_counterexample :
    let net := benchmarkPowerNetwork
    let qE : EuclideanSpace ℝ (Fin 2) := !₂[(28 : ℝ), 0]
    let zE : ℝ := 36
    let dSE := distSqSE net qE zE
    let dRE := distSqRE net qE zE
    let hatRateE1_paper := Real.logb 2 (1 +
      net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dSE * distSqSR net * dRE)) +
      net.beta0 / dSE + net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dRE) +
      net.beta0 * relayAmpSq net / dRE)
    net.IsWellFormed ∧
      hatRateE1_paper < rateE1 net qE zE ∧
      hatRateE1 net dSE dRE = rateE1 net qE zE := by
  refine ⟨benchmarkPowerNetwork_wellFormed, ?_, by rw [hatRateE1_def, rateE1_def, rateE1Term_def]⟩
  set net := benchmarkPowerNetwork
  set qE : EuclideanSpace ℝ (Fin 2) := !₂[(28 : ℝ), 0]
  have hw := benchmarkPowerNetwork_wellFormed
  have hdSE : 0 < distSqSE net qE 36 := distSqSE_pos _ _ (by norm_num)
  have hdRE : 0 < distSqRE net qE 36 :=
    distSqRE_pos _ _ (by rw [show net.zR = 4 from rfl]; norm_num)
  have hdSR : 0 < distSqSR net := distSqSR_pos hw
  have hK2 : 0 < relayAmpSq net := relayAmpSq_pos hw
  have hrho_gt : 1 < net.rhoS := by
    rw [RelayNetwork.rhoS_def, show net.PS = 1 from rfl, show net.sigmaSq = 24 / 25 from rfl]
    norm_num
  have hterm_pos : 0 < net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * distSqRE net qE 36) +
      net.beta0 / distSqSE net qE 36 :=
    add_pos (div_pos (mul_pos (pow_pos hw.beta0_pos 2) hK2) (mul_pos hdSR hdRE))
      (div_pos hw.beta0_pos hdSE)
  have hmul := mul_lt_mul_of_pos_right hrho_gt hterm_pos
  have harg_pos : 0 < 1 + net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
      (distSqSE net qE 36 * distSqSR net * distSqRE net qE 36)) +
      net.beta0 / distSqSE net qE 36 +
      net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * distSqRE net qE 36) +
      net.beta0 * relayAmpSq net / distSqRE net qE 36 := by
    have h1 := hw.beta0_pos; have h2 := RelayNetwork.rhoS_pos hw; positivity
  rw [rateE1_def]
  exact Real.logb_lt_logb (by norm_num) harg_pos (by rw [rateE1Term_def]; linarith)

/-- **Discrepancy 9 (`double0629.tex:580, 601`)**: because rotary-wing induced power decreases in
speed, a loose speed slack `υ > ‖v_{xy}‖` can strictly underestimate `P_{hor}(‖v_{xy}‖)`. On
`benchmark3DNetwork` at `v_{xy} = 0`, taking `υ = 1 ≥ ‖0‖` and exact induced-power slack `τ` gives
`1 / τ^2 ≤ τ^2 + υ^2 / v_0^2` yet `relaxedSlotHorPower net 1 τ < horizontalPower net ‖0‖`. -/
theorem errata_speed_slack_loose_counterexample :
    let net := benchmark3DNetwork
    let vXY : EuclideanSpace ℝ (Fin 2) := 0
    let υ : ℝ := 1
    let τ : ℝ := Real.sqrt (Real.sqrt (1 + υ ^ 4 / (4 * net.v0 ^ 4)) - υ ^ 2 / (2 * net.v0 ^ 2))
    net.IsWellFormed ∧ ‖vXY‖ ≤ υ ∧ 0 < τ ∧ 1 / τ ^ 2 ≤ τ ^ 2 + υ ^ 2 / net.v0 ^ 2 ∧
      relaxedSlotHorPower net υ τ < horizontalPower net ‖vXY‖ := by
  have hw := benchmark3DNetwork_wellFormed
  let υ : ℝ := 1
  let τ : ℝ := Real.sqrt (Real.sqrt (1 + υ ^ 4 / (4 * benchmark3DNetwork.v0 ^ 4)) -
    υ ^ 2 / (2 * benchmark3DNetwork.v0 ^ 2))
  have htau_pos : 0 < τ := Real.sqrt_pos.mpr (horizontalPower_radicand_pos hw υ)
  refine ⟨hw, by simp, htau_pos, ?_, ?_⟩
  · rw [inv_tau_sq_le_iff hw.v0_pos htau_pos]
    exact le_of_eq (Real.sq_sqrt (horizontalPower_radicand_pos hw υ).le).symm
  · have hhor : horizontalPower benchmark3DNetwork ‖(0 : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      rw [horizontalPower_def]; simp [benchmark3DNetwork]; norm_num
    have hrad : Real.sqrt (1 + υ ^ 4 / (4 * benchmark3DNetwork.v0 ^ 4)) < 9 / 8 := by
      rw [Real.sqrt_lt' (by norm_num)]; simp [benchmark3DNetwork, υ]; norm_num
    have hsq : τ ^ 2 = Real.sqrt (1 + υ ^ 4 / (4 * benchmark3DNetwork.v0 ^ 4)) -
        υ ^ 2 / (2 * benchmark3DNetwork.v0 ^ 2) :=
      Real.sq_sqrt (horizontalPower_radicand_pos hw υ).le
    have hhalf : υ ^ 2 / (2 * benchmark3DNetwork.v0 ^ 2) = 1 / 2 := by
      simp [benchmark3DNetwork, υ]
    have htau_lt : τ < 9 / 10 := by nlinarith
    have hrel : relaxedSlotHorPower benchmark3DNetwork υ τ = 103 / 100 + τ := by
      rw [relaxedSlotHorPower_def]; simp only [benchmark3DNetwork, υ]; ring
    change relaxedSlotHorPower benchmark3DNetwork υ τ <
      horizontalPower benchmark3DNetwork ‖(0 : EuclideanSpace ℝ (Fin 2))‖
    rw [hrel, hhor]
    linarith

end ErrataCounterexamples

end Papers.arxiv_2407_07314
