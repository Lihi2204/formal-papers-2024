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

public import PaperLib.Analysis.Convex.Posynomial
public import Papers.arxiv_2407_07314.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Fixed-Altitude 2D Trajectory and Power Optimization Subproblems

This module formalizes the fixed-altitude 2D trajectory and artificial-noise jamming power
optimization problem, its difference-of-convex (DC) eavesdropping rate decomposition, the
rotary-wing propulsion slack reformulation, the distance-slack epigraph subproblems, and the
successive convex approximation (SCA) surrogates for `arXiv:2407.07314v1`.

## Main declarations

* `Papers.arxiv_2407_07314.HasHorizontalKinematics`,
  `Papers.arxiv_2407_07314.HasJammingPowerBounds`,
  `Papers.arxiv_2407_07314.IsFeasibleP1`: feasibility of the fixed-altitude 2D trajectory and
  jamming power problem.
* `Papers.arxiv_2407_07314.rateE1Term`, `Papers.arxiv_2407_07314.rateE1`,
  `Papers.arxiv_2407_07314.rateE2`, `Papers.arxiv_2407_07314.rateE_eq_sub`: DC
  decomposition of the aerial eavesdropping rate `R_E = R_{E1} - R_{E2}`.
* `Papers.arxiv_2407_07314.inv_tau_sq_le_iff`, `Papers.arxiv_2407_07314.phiTauLb`,
  `Papers.arxiv_2407_07314.phiTauLb_le`, `Papers.arxiv_2407_07314.phiTauLb_self`,
  `Papers.arxiv_2407_07314.relaxedSlotHorPower`,
  `Papers.arxiv_2407_07314.IsPropulsionRelaxed`,
  `Papers.arxiv_2407_07314.convexOn_relaxedSlotHorPower`,
  `Papers.arxiv_2407_07314.convexOn_inv_sq_Ioi`,
  `Papers.arxiv_2407_07314.propulsionRelaxed_of_horPower`: rotary-wing induced-power slack
  equivalence and convexity.
* `Papers.arxiv_2407_07314.hatRateD`, `Papers.arxiv_2407_07314.hatRateE1`,
  `Papers.arxiv_2407_07314.hatRateE2`, `Papers.arxiv_2407_07314.avgSlackObjective2D`,
  `Papers.arxiv_2407_07314.IsFeasibleP1_1a`, `Papers.arxiv_2407_07314.IsFeasibleP1_1b`,
  `Papers.arxiv_2407_07314.isFeasibleP1_to_P1_1a`,
  `Papers.arxiv_2407_07314.isFeasibleP1_1a_to_P1_1b`,
  `Papers.arxiv_2407_07314.isFeasibleP1_1a_to_P1_of_eavesdrop`,
  `Papers.arxiv_2407_07314.isFeasibleP1_1b_to_P1_1a_of_tight`: slack reformulations and
  feasibility bridges for the horizontal trajectory subproblem.
* `Papers.arxiv_2407_07314.lemma1_convexOn_log2_posynomial`,
  `Papers.arxiv_2407_07314.convexOn_hatRateE1`,
  `Papers.arxiv_2407_07314.concaveOn_hatRateD`,
  `Papers.arxiv_2407_07314.convexOn_hatRateE2`: convexity and concavity of slack-variable
  rate functions.
* `Papers.arxiv_2407_07314.phiRE1Lb`, `Papers.arxiv_2407_07314.phiUedLb`,
  `Papers.arxiv_2407_07314.phiRDUb`, `Papers.arxiv_2407_07314.phiRE2Lb`,
  `Papers.arxiv_2407_07314.phiRDLbInv`, `Papers.arxiv_2407_07314.phiRE2UbInv`,
  `Papers.arxiv_2407_07314.IsFeasibleP1_1c`,
  `Papers.arxiv_2407_07314.IsFeasibleP1_1cRepaired`,
  `Papers.arxiv_2407_07314.isFeasibleP1_1cRepaired_to_P1_1b`,
  `Papers.arxiv_2407_07314.isFeasibleP1_1b_to_P1_1cRepaired_self`: first-order tangent
  surrogates, inverse-distance convex SCA surrogates, and inner-approximation soundness.

## Source correspondence

Read against `double0629.tex` (`arXiv:2407.07314v1`, Section III
and Section IV-A):

* Problem `P_1` (`\label{p1b}`–`\label{p1i}`): `HasHorizontalKinematics`,
  `HasJammingPowerBounds`, `IsFeasibleP1`.
* DC decomposition of `R_E`: `rateE1Term`, `rateE1`, `rateE2`, `rateE_eq_sub`.
* Propulsion slack reformulation (`\label{power_tau}`, `\label{power_hor2}`–`\label{power_hor4}`):
  `inv_tau_sq_le_iff`, `phiTauLb`, `phiTauLb_le`, `phiTauLb_self`, `relaxedSlotHorPower`,
  `IsPropulsionRelaxed`, `convexOn_relaxedSlotHorPower`, `convexOn_inv_sq_Ioi`,
  `propulsionRelaxed_of_horPower`.
* Epigraph and distance-slack subproblems `P_{1.1a}` (`\label{p12b}`–`\label{p12e}`) and
  `P_{1.1b}` (`\label{p13b}`–`\label{p13h}`): `hatRateD`, `hatRateE1`, `hatRateE2`,
  `avgSlackObjective2D`, `IsFeasibleP1_1a`, `IsFeasibleP1_1b`, `isFeasibleP1_to_P1_1a`,
  `isFeasibleP1_1a_to_P1_1b`, `isFeasibleP1_1a_to_P1_of_eavesdrop`,
  `isFeasibleP1_1b_to_P1_1a_of_tight`.
* Lemma 1, SCA tangent surrogates (`\label{hatRE1}`–`\label{hatRE2}`),
  and convexified subproblem `P_{1.1c}` (`\label{p11ca}`–`\label{p11ch}`):
  `lemma1_convexOn_log2_posynomial`, `convexOn_hatRateE1`, `concaveOn_hatRateD`,
  `convexOn_hatRateE2`, `phiRE1Lb`, `phiUedLb`, `phiRDUb`, `phiRE2Lb`, `phiRDLbInv`,
  `phiRE2UbInv`, `IsFeasibleP1_1c`, `IsFeasibleP1_1cRepaired`,
  `isFeasibleP1_1cRepaired_to_P1_1b`, `isFeasibleP1_1b_to_P1_1cRepaired_self`.

## Formalization Notes

* In `\label{power_tau}` of `arXiv:2407.07314v1`, the speed term on the right-hand side is
  written `υ_n^4 / v_0^2` instead of `υ_n^2 / v_0^2`; `inv_tau_sq_le_iff` formalizes the
  exact equivalence `1 / τ^2 ≤ τ^2 + υ^2 / v_0^2 ↔ √(1 + υ^4 / (4 v_0^4)) - υ^2 / (2 v_0^2) ≤ τ^2`.
* In the tangent lower bound for `τ_n^2 + υ_n^2 / v_0^2`, the zero-order term `(τ_n^{(j)})^2` is
  omitted; `phiTauLb` restores `tau0 ^ 2`.
* In `\label{hatRE1}`, `B_1` and `C_1` omit the `1/2` factor on the cross-derivative term and
  `C_1` writes `(d̂_{SE}^{(j)})^2` instead of `(d̂_{SE}^{(j)})^3` inside the radical; `phiRE1Lb`
  uses the exact partial derivatives.
* In `\label{RHSof13}`, the linear term writes `2 ‖q^{(j)} - q_D‖ (q_E - q^{(j)})` (norm times
  vector); `phiUedLb` uses the inner product `2 ⟪q0 - net.qD, qE - q0⟫_ℝ`.
* In `P_{1.1c}` (`\label{p11cb}` and `\label{p11cd}`), `R̂_D` (concave in `d̂_{ED}`) is
  replaced by its tangent upper bound `φ_{RD}^{ub}` and `R̂_{E2}` (convex in `d̂_{RE}`) is
  replaced by its tangent lower bound `φ_{RE2}^{lb}`, both of which relax rather than
  inner-approximate `P_{1.1b}`; `IsFeasibleP1_1c` records the paper formulation while
  `IsFeasibleP1_1cRepaired` uses the convex inner-approximating inverse-distance tangent
  surrogates `phiRDLbInv` and `phiRE2UbInv`.
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_07314

section ProblemP1

/-- Discrete horizontal kinematic constraints for the UAV trajectory, velocity, and acceleration:
fixed initial and final positions, constant-acceleration position and velocity updates over each
time slot, periodic boundary velocity, and per-slot speed and acceleration magnitude limits. -/
structure HasHorizontalKinematics (net : RelayNetwork) (plan : FlightPlan2D net.N) : Prop where
  /-- Initial horizontal position constraint `q_E[0] = q_I`. -/
  qE_init : plan.qE 0 = net.qI
  /-- Final horizontal position constraint `q_E[N] = q_F`. -/
  qE_final : plan.qE (Fin.last net.N) = net.qF
  /-- Discrete-time horizontal position update across each slot. -/
  qE_step : ∀ n : Fin net.N,
    plan.qE n.succ = plan.qE (Fin.castSucc n) + net.dt • plan.vXY (Fin.castSucc n) +
      ((1 / 2 : ℝ) * net.dt ^ 2) • plan.aXY (Fin.castSucc n)
  /-- Periodic horizontal velocity constraint `v_{xy}[0] = v_{xy}[N]`. -/
  vXY_periodic : plan.vXY 0 = plan.vXY (Fin.last net.N)
  /-- Discrete-time horizontal velocity update across each slot. -/
  vXY_step : ∀ n : Fin net.N,
    plan.vXY n.succ = plan.vXY (Fin.castSucc n) + net.dt • plan.aXY (Fin.castSucc n)
  /-- Per-slot maximum horizontal speed constraint `‖v_{xy}[n]‖ ≤ v_{xy}^{max}`. -/
  vXY_le : ∀ n : Fin (net.N + 1), ‖plan.vXY n‖ ≤ net.vMaxXY
  /-- Per-slot maximum horizontal acceleration constraint `‖a_{xy}[n]‖ ≤ a_{xy}^{max}`. -/
  aXY_le : ∀ n : Fin (net.N + 1), ‖plan.aXY n‖ ≤ net.aMaxXY

/-- Per-slot artificial-noise jamming power box constraints `0 ≤ P_E[n] ≤ P_E^{max}`. -/
structure HasJammingPowerBounds (net : RelayNetwork) (PE : Fin (net.N + 1) → ℝ) : Prop where
  /-- Nonnegativity of jamming power in every time slot. -/
  nonneg : ∀ n : Fin (net.N + 1), 0 ≤ PE n
  /-- Peak jamming power limit in every time slot. -/
  le_max : ∀ n : Fin (net.N + 1), PE n ≤ net.PEmax

/-- Feasibility predicate for the fixed-altitude 2D trajectory and jamming power optimization
problem at constant UAV altitude `zE`. -/
structure IsFeasibleP1 (net : RelayNetwork) (zE : ℝ) (plan : FlightPlan2D net.N) : Prop where
  /-- Successful eavesdropping constraint `R_D[n] ≤ R_E[n]` in every slot. -/
  eavesdrop : ∀ n : Fin (net.N + 1),
    rateD net (plan.qE n) zE (plan.PE n) ≤ rateE net (plan.qE n) zE
  /-- Horizontal trajectory, velocity, and acceleration kinematics. -/
  kinematics : HasHorizontalKinematics net plan
  /-- Average horizontal propulsion power budget over slots `1, ..., N`. -/
  horPower :
    (1 / (net.N : ℝ)) * ∑ n : Fin net.N, horizontalPower net ‖plan.vXY n.succ‖ ≤ net.PhorAve
  /-- Peak and nonnegativity constraints on the jamming power profile. -/
  jamming : HasJammingPowerBounds net plan.PE

end ProblemP1

section DCDecomposition

/-- Argument of the convex base-2 logarithm term `R_{E1}` in the DC decomposition of `R_E`. -/
noncomputable def rateE1Term (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  1 + net.beta0 * relayAmpSq net / distSqRE net qE zE +
    net.rhoS *
      (Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
        (distSqSE net qE zE * distSqSR net * distSqRE net qE zE)) +
        net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * distSqRE net qE zE) +
        net.beta0 / distSqSE net qE zE)

@[simp, grind =]
theorem rateE1Term_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    rateE1Term net qE zE =
      1 + net.beta0 * relayAmpSq net / distSqRE net qE zE +
        net.rhoS *
          (Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
            (distSqSE net qE zE * distSqSR net * distSqRE net qE zE)) +
            net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * distSqRE net qE zE) +
            net.beta0 / distSqSE net qE zE) :=
  rfl

/-- First DC component `R_{E1}` of the aerial eavesdropping rate `R_E`. -/
noncomputable def rateE1 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  Real.logb 2 (rateE1Term net qE zE)

@[simp, grind =]
theorem rateE1_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    rateE1 net qE zE = Real.logb 2 (rateE1Term net qE zE) :=
  rfl

/-- Second DC component `R_{E2} = log_2(1 + β_0 K^2 / d_{RE})` of the aerial eavesdropping
rate `R_E`. -/
noncomputable def rateE2 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  Real.logb 2 (1 + net.beta0 * relayAmpSq net / distSqRE net qE zE)

@[simp, grind =]
theorem rateE2_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    rateE2 net qE zE = Real.logb 2 (1 + net.beta0 * relayAmpSq net / distSqRE net qE zE) :=
  rfl

private lemma snrE_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    snrE net qE zE =
      (net.PS * (gainSE net qE zE + relayAmp net * gainSR net * gainRE net qE zE) ^ 2) /
        ((1 + relayAmpSq net * gainSqRE net qE zE) * net.sigmaSq) :=
  rfl

private lemma gainSq_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    gainSqSE net qE zE = net.beta0 / distSqSE net qE zE ∧
      gainSqSR net = net.beta0 / distSqSR net ∧
      gainSqRE net qE zE = net.beta0 / distSqRE net qE zE :=
  ⟨rfl, rfl, rfl⟩

private lemma gain_eq_sqrt (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    gainSE net qE zE = Real.sqrt (gainSqSE net qE zE) ∧
      gainSR net = Real.sqrt (gainSqSR net) ∧
      gainRE net qE zE = Real.sqrt (gainSqRE net qE zE) ∧
      relayAmp net = Real.sqrt (relayAmpSq net) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact difference-of-logarithms identity `R_E = R_{E1} - R_{E2}` for the eavesdropper rate. -/
theorem rateE_eq_sub {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ} (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR) :
    rateE net qE zE = rateE1 net qE zE - rateE2 net qE zE := by
  have hdSE : 0 < distSqSE net qE zE := distSqSE_pos net qE hz0
  have hdSR : 0 < distSqSR net := distSqSR_pos h
  have hdRE : 0 < distSqRE net qE zE := distSqRE_pos net qE hzR
  have hK2 : 0 < relayAmpSq net := relayAmpSq_pos h
  have hrho : 0 < net.rhoS := RelayNetwork.rhoS_pos h
  have hSE2 : gainSE net qE zE ^ 2 = gainSqSE net qE zE := gainSE_sq h qE hz0
  have hSR2 : gainSR net ^ 2 = gainSqSR net := gainSR_sq h
  have hRE2 : gainRE net qE zE ^ 2 = gainSqRE net qE zE := gainRE_sq h qE hzR
  have hK_sq : relayAmp net ^ 2 = relayAmpSq net := relayAmp_sq h
  obtain ⟨hgsSE, hgsSR, hgsRE⟩ := gainSq_eq net qE zE
  obtain ⟨hgSE, hgSR, hgRE, hgK⟩ := gain_eq_sqrt net qE zE
  have hcross :
      2 * (gainSE net qE zE * (relayAmp net * gainSR net * gainRE net qE zE)) =
        Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
          (distSqSE net qE zE * distSqSR net * distSqRE net qE zE)) := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    rw [hgSE, hgSR, hgRE, hgK, h2,
      ← Real.sqrt_mul hK2.le,
      ← Real.sqrt_mul (mul_nonneg hK2.le (gainSqSR_pos h).le),
      ← Real.sqrt_mul (gainSqSE_pos h qE hz0).le,
      ← Real.sqrt_mul h4, hgsSE, hgsSR, hgsRE]
    congr 1
    ring
  set den : ℝ := 1 + net.beta0 * relayAmpSq net / distSqRE net qE zE
  have hden_pos : 0 < den := by
    dsimp [den]
    have hterm : 0 ≤ net.beta0 * relayAmpSq net / distSqRE net qE zE :=
      div_nonneg (mul_nonneg h.beta0_pos.le hK2.le) hdRE.le
    linarith
  have hnum_pos : 0 < rateE1Term net qE zE := by
    rw [rateE1Term_def]
    have h1 : 0 ≤ net.beta0 * relayAmpSq net / distSqRE net qE zE :=
      div_nonneg (mul_nonneg h.beta0_pos.le hK2.le) hdRE.le
    have h2 : 0 ≤ Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
        (distSqSE net qE zE * distSqSR net * distSqRE net qE zE)) := Real.sqrt_nonneg _
    have h3 : 0 ≤ net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * distSqRE net qE zE) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hK2.le) (mul_nonneg hdSR.le hdRE.le)
    have h4 : 0 ≤ net.beta0 / distSqSE net qE zE := div_nonneg h.beta0_pos.le hdSE.le
    have h5 : 0 ≤ net.rhoS * (Real.sqrt _ + _ + _) :=
      mul_nonneg hrho.le (add_nonneg (add_nonneg h2 h3) h4)
    linarith
  have hratio : 1 + snrE net qE zE = rateE1Term net qE zE / den := by
    rw [snrE_eq, rateE1Term_def, RelayNetwork.rhoS_def]
    have hden_eq : (1 + relayAmpSq net * gainSqRE net qE zE) * net.sigmaSq = den * net.sigmaSq := by
      dsimp [den]
      rw [hgsRE]
      ring
    rw [hden_eq]
    have hsq_exp :
        (gainSE net qE zE + relayAmp net * gainSR net * gainRE net qE zE) ^ 2 =
          net.beta0 / distSqSE net qE zE +
            Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
              (distSqSE net qE zE * distSqSR net * distSqRE net qE zE)) +
            net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * distSqRE net qE zE) := by
      calc
        (gainSE net qE zE + relayAmp net * gainSR net * gainRE net qE zE) ^ 2
          = gainSE net qE zE ^ 2 +
              2 * (gainSE net qE zE * (relayAmp net * gainSR net * gainRE net qE zE)) +
              relayAmp net ^ 2 * gainSR net ^ 2 * gainRE net qE zE ^ 2 := by ring
        _ = net.beta0 / distSqSE net qE zE +
              Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
                (distSqSE net qE zE * distSqSR net * distSqRE net qE zE)) +
              net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * distSqRE net qE zE) := by
            rw [hSE2, hcross, hK_sq, hSR2, hRE2, hgsSE, hgsSR, hgsRE]
            ring
    rw [hsq_exp]
    have hsig : net.sigmaSq ≠ 0 := h.sigmaSq_pos.ne'
    have hden_ne : den ≠ 0 := hden_pos.ne'
    have hdSE_ne : distSqSE net qE zE ≠ 0 := hdSE.ne'
    have hdSR_ne : distSqSR net ≠ 0 := hdSR.ne'
    have hdRE_ne : distSqRE net qE zE ≠ 0 := hdRE.ne'
    have hdRE_sum : distSqRE net qE zE + net.beta0 * relayAmpSq net ≠ 0 := by
      have hpos : 0 < distSqRE net qE zE + net.beta0 * relayAmpSq net :=
        add_pos_of_pos_of_nonneg hdRE (mul_nonneg h.beta0_pos.le hK2.le)
      exact hpos.ne'
    dsimp [den] at hden_ne ⊢
    field_simp
    ring
  rw [rateE_def, hratio, Real.logb_div hnum_pos.ne' hden_pos.ne', rateE1_def, rateE2_def]

end DCDecomposition

section PropulsionSlack

/-- Exact algebraic equivalence between the reciprocal-square induced-power slack inequality
`1 / τ^2 ≤ τ^2 + υ^2 / v_0^2` and `√(1 + υ^4 / (4 v_0^4)) - υ^2 / (2 v_0^2) ≤ τ^2`. -/
theorem inv_tau_sq_le_iff {v0 tau : ℝ} (hv0 : 0 < v0) (htau : 0 < tau) (upsilon : ℝ) :
    1 / tau ^ 2 ≤ tau ^ 2 + upsilon ^ 2 / v0 ^ 2 ↔
      Real.sqrt (1 + upsilon ^ 4 / (4 * v0 ^ 4)) - upsilon ^ 2 / (2 * v0 ^ 2) ≤ tau ^ 2 := by
  set s : ℝ := upsilon ^ 2 / (2 * v0 ^ 2)
  have hs_nonneg : 0 ≤ s := by positivity
  have hs_sq : s ^ 2 = upsilon ^ 4 / (4 * v0 ^ 4) := by
    dsimp [s]
    field_simp
    ring
  have h2s : upsilon ^ 2 / v0 ^ 2 = 2 * s := by
    dsimp [s]
    ring
  have htau2_pos : 0 < tau ^ 2 := sq_pos_of_pos htau
  rw [h2s, ← hs_sq, div_le_iff₀ htau2_pos]
  have hprod : (tau ^ 2 + 2 * s) * tau ^ 2 = (tau ^ 2 + s) ^ 2 - s ^ 2 := by ring
  rw [hprod, le_sub_iff_add_le]
  have hsum_nonneg : 0 ≤ tau ^ 2 + s := by positivity
  rw [← Real.sqrt_le_left hsum_nonneg, sub_le_iff_le_add]

/-- First-order tangent lower bound for `τ^2 + υ^2 / v_0^2` around `(tau0, upsilon0)`. -/
noncomputable def phiTauLb (net : RelayNetwork) (tau0 upsilon0 tau upsilon : ℝ) : ℝ :=
  tau0 ^ 2 + 2 * tau0 * (tau - tau0) + upsilon0 ^ 2 / net.v0 ^ 2 +
    (2 * upsilon0 / net.v0 ^ 2) * (upsilon - upsilon0)

@[simp, grind =]
theorem phiTauLb_def (net : RelayNetwork) (tau0 upsilon0 tau upsilon : ℝ) :
    phiTauLb net tau0 upsilon0 tau upsilon =
      tau0 ^ 2 + 2 * tau0 * (tau - tau0) + upsilon0 ^ 2 / net.v0 ^ 2 +
        (2 * upsilon0 / net.v0 ^ 2) * (upsilon - upsilon0) :=
  rfl

/-- `phiTauLb` minorizes `τ^2 + υ^2 / v_0^2` globally. -/
theorem phiTauLb_le {net : RelayNetwork} (h : net.IsWellFormed)
    (tau0 upsilon0 tau upsilon : ℝ) :
    phiTauLb net tau0 upsilon0 tau upsilon ≤ tau ^ 2 + upsilon ^ 2 / net.v0 ^ 2 := by
  have hv0 : net.v0 ≠ 0 := h.v0_pos.ne'
  have hdiff :
      tau ^ 2 + upsilon ^ 2 / net.v0 ^ 2 - phiTauLb net tau0 upsilon0 tau upsilon =
        (tau - tau0) ^ 2 + (upsilon - upsilon0) ^ 2 / net.v0 ^ 2 := by
    rw [phiTauLb_def]
    field_simp
    ring
  have hnonneg : 0 ≤ (tau - tau0) ^ 2 + (upsilon - upsilon0) ^ 2 / net.v0 ^ 2 := by positivity
  linarith

/-- `phiTauLb` equals `τ_0^2 + υ_0^2 / v_0^2` at the expansion point `(tau0, upsilon0)`. -/
theorem phiTauLb_self (net : RelayNetwork) (tau0 upsilon0 : ℝ) :
    phiTauLb net tau0 upsilon0 tau0 upsilon0 = tau0 ^ 2 + upsilon0 ^ 2 / net.v0 ^ 2 := by
  rw [phiTauLb_def]
  ring

/-- Convexified per-slot rotary-wing horizontal propulsion power in `(upsilon, tau)`. -/
noncomputable def relaxedSlotHorPower (net : RelayNetwork) (upsilon tau : ℝ) : ℝ :=
  net.P0 * (1 + 3 * upsilon ^ 2 / net.Utip ^ 2) + net.Pi * tau +
    (1 / 2 : ℝ) * net.d0 * net.rho * net.s * net.A * upsilon ^ 3

@[simp, grind =]
theorem relaxedSlotHorPower_def (net : RelayNetwork) (upsilon tau : ℝ) :
    relaxedSlotHorPower net upsilon tau =
      net.P0 * (1 + 3 * upsilon ^ 2 / net.Utip ^ 2) + net.Pi * tau +
        (1 / 2 : ℝ) * net.d0 * net.rho * net.s * net.A * upsilon ^ 3 :=
  rfl

/-- Relaxed and tangent-minorized horizontal propulsion power constraints with speed slack
`upsilon`, induced-power slack `tau`, and base point `(tau0, upsilon0)`. -/
structure IsPropulsionRelaxed (net : RelayNetwork) (plan : FlightPlan2D net.N)
    (upsilon tau tau0 upsilon0 : Fin (net.N + 1) → ℝ) : Prop where
  /-- Strict positivity of the induced-power slack `τ_n > 0` in every slot. -/
  tau_pos : ∀ n : Fin (net.N + 1), 0 < tau n
  /-- Average relaxed horizontal propulsion power budget over slots `1, ..., N`. -/
  horPower_le :
    (1 / (net.N : ℝ)) *
      ∑ n : Fin net.N, relaxedSlotHorPower net (upsilon n.succ) (tau n.succ) ≤ net.PhorAve
  /-- Tangent-minorized induced-power slack constraint `1 / τ_n^2 ≤ φ_{τ_n}^{lb}`. -/
  inv_tau_sq_le : ∀ n : Fin (net.N + 1),
    1 / tau n ^ 2 ≤ phiTauLb net (tau0 n) (upsilon0 n) (tau n) (upsilon n)
  /-- Horizontal speed upper-bound slack `‖v_{xy}[n]‖ ≤ υ_n`. -/
  norm_vXY_le : ∀ n : Fin (net.N + 1), ‖plan.vXY n‖ ≤ upsilon n

/-- Joint convexity of `relaxedSlotHorPower` in `(upsilon, tau)` on `[0, ∞) × ℝ`. -/
theorem convexOn_relaxedSlotHorPower {net : RelayNetwork} (h : net.IsWellFormed) :
    ConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.univ)
      (fun z : ℝ × ℝ ↦ relaxedSlotHorPower net z.1 z.2) := by
  set S : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.univ
  have hS : Convex ℝ S := (convex_Ici 0).prod convex_univ
  have hpre : (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Ici (0 : ℝ) = S := by
    ext z
    simp [S]
  have hpow2 : ConvexOn ℝ S (fun z : ℝ × ℝ ↦ z.1 ^ 2) := by
    have h2 := (convexOn_pow 2).comp_linearMap (LinearMap.fst ℝ ℝ ℝ)
    rwa [hpre] at h2
  have hpow3 : ConvexOn ℝ S (fun z : ℝ × ℝ ↦ z.1 ^ 3) := by
    have h3 := (convexOn_pow 3).comp_linearMap (LinearMap.fst ℝ ℝ ℝ)
    rwa [hpre] at h3
  have hc0 : ConvexOn ℝ S (fun _ : ℝ × ℝ ↦ net.P0) := convexOn_const net.P0 hS
  have hc2 : ConvexOn ℝ S (fun z : ℝ × ℝ ↦ (3 * net.P0 / net.Utip ^ 2) * z.1 ^ 2) :=
    hpow2.smul (div_nonneg (mul_nonneg (by norm_num) h.P0_pos.le) (sq_nonneg _))
  have hc1 : ConvexOn ℝ S (fun z : ℝ × ℝ ↦ net.Pi * z.2) := by
    simpa [smul_eq_mul] using ((LinearMap.snd ℝ ℝ ℝ).convexOn hS).smul h.Pi_pos.le
  have hpar_nonneg : 0 ≤ (1 / 2 : ℝ) * net.d0 * net.rho * net.s * net.A :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.d0_nonneg) h.rho_nonneg)
      h.s_nonneg) h.A_nonneg
  have hc3 : ConvexOn ℝ S
      (fun z : ℝ × ℝ ↦ ((1 / 2 : ℝ) * net.d0 * net.rho * net.s * net.A) * z.1 ^ 3) :=
    hpow3.smul hpar_nonneg
  refine (((hc0.add hc2).add hc1).add hc3).congr fun z _ ↦ ?_
  simp only [Pi.add_apply, relaxedSlotHorPower_def]
  ring

private lemma convexOn_inv_pow_Ioi (k : ℕ) (hk : 1 ≤ k) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ 1 / t ^ k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let g : ℝ → ℝ := fun t ↦ -(k : ℝ) / t ^ (k + 1)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ 1 / x ^ k) (g t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hd :
        HasDerivAt (fun x : ℝ ↦ (x ^ k)⁻¹) (-((k : ℝ) * t ^ (k - 1)) / (t ^ k) ^ 2) t :=
      (hasDerivAt_pow k t).inv (pow_ne_zero k ht0)
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 / x ^ k) (-((k : ℝ) * t ^ (k - 1)) / (t ^ k) ^ 2) t := by
      simpa only [one_div] using hd
    refine hd1.congr_deriv ?_
    simp only [g]
    have hpow : (t ^ k) ^ 2 = t ^ (k + 1) * t ^ (k - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hpow]
    have hne : t ^ (k - 1) ≠ 0 := pow_ne_zero _ ht0
    field_simp
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / t ^ k) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div (continuous_pow k).continuousOn fun t ht ↦ pow_ne_zero k ht.ne'
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ 1 / t ^ k) (Set.Ioi (0 : ℝ)) := fun t ht ↦
    (hderiv t ht).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (fun t : ℝ ↦ 1 / t ^ k)) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    simp only [g, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hk_pos.le (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy _)
  exact MonotoneOn.convexOn_of_deriv (convex_Ioi 0) hcont
    (hdiff.mono interior_subset) (hmono.mono interior_subset)

/-- Convexity of `t ↦ 1 / t^2` on `(0, ∞)`. -/
theorem convexOn_inv_sq_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ 1 / t ^ 2) :=
  convexOn_inv_pow_Ioi 2 (by norm_num)

/-- Any flight plan satisfying the average horizontal propulsion power constraint admits valid
slack variables `(upsilon, tau)` satisfying `IsPropulsionRelaxed` at `(tau, upsilon)`. -/
theorem propulsionRelaxed_of_horPower {net : RelayNetwork} (h : net.IsWellFormed)
    {plan : FlightPlan2D net.N}
    (hhor :
      (1 / (net.N : ℝ)) * ∑ n : Fin net.N, horizontalPower net ‖plan.vXY n.succ‖ ≤ net.PhorAve) :
    ∃ upsilon tau : Fin (net.N + 1) → ℝ,
      IsPropulsionRelaxed net plan upsilon tau tau upsilon := by
  let upsilon : Fin (net.N + 1) → ℝ := fun n ↦ ‖plan.vXY n‖
  let tau : Fin (net.N + 1) → ℝ := fun n ↦
    Real.sqrt (Real.sqrt (1 + ‖plan.vXY n‖ ^ 4 / (4 * net.v0 ^ 4)) -
      ‖plan.vXY n‖ ^ 2 / (2 * net.v0 ^ 2))
  have htau_pos : ∀ n : Fin (net.N + 1), 0 < tau n := fun n ↦
    Real.sqrt_pos.mpr (horizontalPower_radicand_pos h ‖plan.vXY n‖)
  refine ⟨upsilon, tau, htau_pos, ?_, ?_, fun _ ↦ le_rfl⟩
  · refine le_trans (le_of_eq ?_) hhor
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [relaxedSlotHorPower_def, horizontalPower_def]
    dsimp [upsilon, tau]
    ring
  · intro n
    rw [phiTauLb_self, inv_tau_sq_le_iff h.v0_pos (htau_pos n)]
    exact le_of_eq (Real.sq_sqrt (horizontalPower_radicand_pos h ‖plan.vXY n‖).le).symm

private lemma horPower_of_propulsionRelaxed {net : RelayNetwork} (h : net.IsWellFormed)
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
    have hpi :
        net.Pi * Real.sqrt (Real.sqrt (1 + upsilon n ^ 4 / (4 * net.v0 ^ 4)) -
          upsilon n ^ 2 / (2 * net.v0 ^ 2)) ≤ net.Pi * tau n :=
      mul_le_mul_of_nonneg_left hsqrt h.Pi_pos.le
    linarith
  have hsum :
      (1 / (net.N : ℝ)) * ∑ n : Fin net.N, horizontalPower net ‖plan.vXY n.succ‖ ≤
        (1 / (net.N : ℝ)) *
          ∑ n : Fin net.N, relaxedSlotHorPower net (upsilon n.succ) (tau n.succ) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hslot n.succ) ?_
    positivity
  exact hsum.trans hprop.horPower_le

end PropulsionSlack

section SubproblemsP1_1ab

/-- Slack-variable destination achievable rate `R̂_D(P_E, d̂_{ED})`. -/
noncomputable def hatRateD (net : RelayNetwork) (PE dHatED : ℝ) : ℝ :=
  Real.logb 2
    (1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dHatED))

@[simp, grind =]
theorem hatRateD_def (net : RelayNetwork) (PE dHatED : ℝ) :
    hatRateD net PE dHatED =
      Real.logb 2
        (1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
          ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dHatED)) :=
  rfl

/-- Slack-variable convex eavesdropper rate component `R̂_{E1}(d̂_{SE}, d̂_{RE})`. -/
noncomputable def hatRateE1 (net : RelayNetwork) (dHatSE dHatRE : ℝ) : ℝ :=
  1 + net.beta0 * relayAmpSq net / dHatRE +
    net.rhoS *
      (Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dHatSE * distSqSR net * dHatRE)) +
        net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dHatRE) +
        net.beta0 / dHatSE) |> Real.logb 2

@[simp, grind =]
theorem hatRateE1_def (net : RelayNetwork) (dHatSE dHatRE : ℝ) :
    hatRateE1 net dHatSE dHatRE =
      Real.logb 2
        (1 + net.beta0 * relayAmpSq net / dHatRE +
          net.rhoS *
            (Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dHatSE * distSqSR net * dHatRE)) +
              net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dHatRE) +
              net.beta0 / dHatSE)) :=
  rfl

/-- Slack-variable eavesdropper rate component `R̂_{E2}(d̂_{RE}) = log_2(1 + β_0 K^2 / d̂_{RE})`. -/
noncomputable def hatRateE2 (net : RelayNetwork) (dHatRE : ℝ) : ℝ :=
  Real.logb 2 (1 + net.beta0 * relayAmpSq net / dHatRE)

@[simp, grind =]
theorem hatRateE2_def (net : RelayNetwork) (dHatRE : ℝ) :
    hatRateE2 net dHatRE = Real.logb 2 (1 + net.beta0 * relayAmpSq net / dHatRE) :=
  rfl

/-- Average epigraph slack objective `Θ_1 = (1 / N) ∑_{n=0}^N S_1[n]` for the 2D trajectory
subproblems. -/
noncomputable def avgSlackObjective2D (net : RelayNetwork) (traj : SlackTrajectory2D net.N) : ℝ :=
  (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), traj.S1 n

@[simp, grind =]
theorem avgSlackObjective2D_def (net : RelayNetwork) (traj : SlackTrajectory2D net.N) :
    avgSlackObjective2D net traj = (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), traj.S1 n :=
  rfl

private lemma snrD_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) :
    snrD net qE zE PE =
      (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
        ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE) :=
  rfl

private lemma hatRateD_distSqED (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zE PE : ℝ) :
    hatRateD net PE (distSqED net qE zE) = rateD net qE zE PE := by
  rw [hatRateD_def, rateD_def, snrD_eq]
  have hED : gainSqED net qE zE = net.beta0 / distSqED net qE zE := rfl
  rw [hED]
  congr 2
  ring

private lemma hatRateD_le_rateD {net : RelayNetwork} (h : net.IsWellFormed)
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
  have hnum : 0 ≤ relayAmpSq net * gainSqSR net * gainSqRD net * net.PS := by positivity
  have hden_true_pos :
      0 < (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / distSqED net qE zE :=
    add_pos_of_pos_of_nonneg (mul_pos (add_pos zero_lt_one (mul_pos hK2 hRD)) h.sigmaSq_pos)
      (div_nonneg (mul_nonneg hPE h.beta0_pos.le) hdED.le)
  have hden_le :
      (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / distSqED net qE zE ≤
        (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dHatED :=
    add_le_add_right (div_le_div_of_nonneg_left (mul_nonneg hPE h.beta0_pos.le) hdPos hdLe) _
  have harg_pos :
      0 < 1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
        ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dHatED) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hnum (hden_true_pos.trans_le hden_le).le)
  have harg_le :
      1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
        ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dHatED) ≤
      1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
        ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq +
          PE * net.beta0 / distSqED net qE zE) :=
    add_le_add_right (div_le_div_of_nonneg_left hnum hden_true_pos hden_le) 1
  exact Real.logb_le_logb_of_le (by norm_num) harg_pos harg_le

private lemma hatRateE1_le_rateE1 {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE dHatSE dHatRE : ℝ} (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR)
    (hdSE_le : distSqSE net qE zE ≤ dHatSE) (hdRE_le : distSqRE net qE zE ≤ dHatRE) :
    hatRateE1 net dHatSE dHatRE ≤ rateE1 net qE zE := by
  have hdSE : 0 < distSqSE net qE zE := distSqSE_pos net qE hz0
  have hdSR : 0 < distSqSR net := distSqSR_pos h
  have hdRE : 0 < distSqRE net qE zE := distSqRE_pos net qE hzR
  have hK2 : 0 < relayAmpSq net := relayAmpSq_pos h
  have hbeta : 0 < net.beta0 := h.beta0_pos
  have hrho : 0 < net.rhoS := RelayNetwork.rhoS_pos h
  rw [hatRateE1_def, rateE1_def, rateE1Term_def]
  have h1 : net.beta0 * relayAmpSq net / dHatRE ≤ net.beta0 * relayAmpSq net / distSqRE net qE zE :=
    div_le_div_of_nonneg_left (mul_nonneg h.beta0_pos.le hK2.le) hdRE hdRE_le
  have h2 :
      Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dHatSE * distSqSR net * dHatRE)) ≤
        Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
          (distSqSE net qE zE * distSqSR net * distSqRE net qE zE)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ?_ ?_ ?_)
    · positivity
    · exact mul_pos (mul_pos hdSE hdSR) hdRE
    · exact mul_le_mul (mul_le_mul hdSE_le le_rfl hdSR.le (hdSE.trans_le hdSE_le).le)
        hdRE_le hdRE.le (mul_nonneg (hdSE.trans_le hdSE_le).le hdSR.le)
  have h3 :
      net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dHatRE) ≤
        net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * distSqRE net qE zE) :=
    div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hK2.le) (mul_pos hdSR hdRE)
      (mul_le_mul_of_nonneg_left hdRE_le hdSR.le)
  have h4 : net.beta0 / dHatSE ≤ net.beta0 / distSqSE net qE zE :=
    div_le_div_of_nonneg_left h.beta0_pos.le hdSE hdSE_le
  have harg_pos :
      0 < 1 + net.beta0 * relayAmpSq net / dHatRE +
        net.rhoS *
          (Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dHatSE * distSqSR net * dHatRE)) +
            net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dHatRE) +
            net.beta0 / dHatSE) := by
    have hdSE' : 0 < dHatSE := hdSE.trans_le hdSE_le
    have hdRE' : 0 < dHatRE := hdRE.trans_le hdRE_le
    have ha : 0 ≤ net.beta0 * relayAmpSq net / dHatRE :=
      div_nonneg (mul_nonneg h.beta0_pos.le hK2.le) hdRE'.le
    have hb : 0 ≤ Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
        (dHatSE * distSqSR net * dHatRE)) := Real.sqrt_nonneg _
    have hc : 0 ≤ net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dHatRE) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hK2.le) (mul_nonneg hdSR.le hdRE'.le)
    have hd : 0 ≤ net.beta0 / dHatSE := div_nonneg h.beta0_pos.le hdSE'.le
    have he : 0 ≤ net.rhoS * (Real.sqrt _ + _ + _) :=
      mul_nonneg hrho.le (add_nonneg (add_nonneg hb hc) hd)
    linarith
  refine Real.logb_le_logb_of_le (by norm_num) harg_pos ?_
  have hmul :
      net.rhoS *
          (Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dHatSE * distSqSR net * dHatRE)) +
            net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dHatRE) +
            net.beta0 / dHatSE) ≤
        net.rhoS *
          (Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
            (distSqSE net qE zE * distSqSR net * distSqRE net qE zE)) +
            net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * distSqRE net qE zE) +
            net.beta0 / distSqSE net qE zE) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2 h3) h4) hrho.le
  linarith

/-- Feasibility predicate for the epigraph-slack horizontal trajectory subproblem `P_{1.1a}`. -/
structure IsFeasibleP1_1a (net : RelayNetwork) (zE : ℝ) (traj : SlackTrajectory2D net.N)
    (tau0 upsilon0 : Fin (net.N + 1) → ℝ) : Prop where
  /-- Epigraph lower bound `S_1[n] ≤ R_D[n]`. -/
  S1_le_rateD : ∀ n : Fin (net.N + 1),
    traj.S1 n ≤ rateD net (traj.plan.qE n) zE (traj.plan.PE n)
  /-- Epigraph lower bound `S_2[n] ≤ R_{E1}[n]`. -/
  S2_le_rateE1 : ∀ n : Fin (net.N + 1),
    traj.S2 n ≤ rateE1 net (traj.plan.qE n) zE
  /-- Epigraph upper bound `S_3[n] ≥ R_{E2}[n]`. -/
  rateE2_le_S3 : ∀ n : Fin (net.N + 1),
    rateE2 net (traj.plan.qE n) zE ≤ traj.S3 n
  /-- Difference-of-convex eavesdropping coupling `S_1[n] ≤ S_2[n] - S_3[n]`. -/
  S1_le_S2_sub_S3 : ∀ n : Fin (net.N + 1),
    traj.S1 n ≤ traj.S2 n - traj.S3 n
  /-- Horizontal trajectory, velocity, and acceleration kinematics. -/
  kinematics : HasHorizontalKinematics net traj.plan
  /-- Relaxed horizontal propulsion power constraints. -/
  propulsion : IsPropulsionRelaxed net traj.plan traj.upsilon traj.tau tau0 upsilon0
  /-- Peak and nonnegativity constraints on the jamming power profile. -/
  jamming : HasJammingPowerBounds net traj.plan.PE

/-- Feasibility predicate for the distance-slack horizontal trajectory subproblem `P_{1.1b}`. -/
structure IsFeasibleP1_1b (net : RelayNetwork) (zE : ℝ) (traj : SlackTrajectory2D net.N)
    (tau0 upsilon0 : Fin (net.N + 1) → ℝ) : Prop where
  /-- Epigraph lower bound `S_1[n] ≤ R̂_D[n]`. -/
  S1_le_hatRateD : ∀ n : Fin (net.N + 1),
    traj.S1 n ≤ hatRateD net (traj.plan.PE n) (traj.dHatED n)
  /-- Epigraph lower bound `S_2[n] ≤ R̂_{E1}[n]`. -/
  S2_le_hatRateE1 : ∀ n : Fin (net.N + 1),
    traj.S2 n ≤ hatRateE1 net (traj.dHatSE n) (traj.dHatRE n)
  /-- Epigraph upper bound `S_3[n] ≥ R̂_{E2}[n]`. -/
  hatRateE2_le_S3 : ∀ n : Fin (net.N + 1),
    hatRateE2 net (traj.dHatRE n) ≤ traj.S3 n
  /-- Difference-of-convex eavesdropping coupling `S_1[n] ≤ S_2[n] - S_3[n]`. -/
  S1_le_S2_sub_S3 : ∀ n : Fin (net.N + 1),
    traj.S1 n ≤ traj.S2 n - traj.S3 n
  /-- Upper distance slack `d̂_{SE}[n] ≥ d_{SE}[n]`. -/
  distSqSE_le_dHatSE : ∀ n : Fin (net.N + 1),
    distSqSE net (traj.plan.qE n) zE ≤ traj.dHatSE n
  /-- Upper distance slack `d̂_{RE}[n] ≥ d_{RE}[n]`. -/
  distSqRE_le_dHatRE : ∀ n : Fin (net.N + 1),
    distSqRE net (traj.plan.qE n) zE ≤ traj.dHatRE n
  /-- Lower distance slack `d̂_{ED}[n] ≤ d_{ED}[n]`. -/
  dHatED_le_distSqED : ∀ n : Fin (net.N + 1),
    traj.dHatED n ≤ distSqED net (traj.plan.qE n) zE
  /-- Strict positivity of the destination distance slack `d̂_{ED}[n] > 0`. -/
  dHatED_pos : ∀ n : Fin (net.N + 1), 0 < traj.dHatED n
  /-- Horizontal trajectory, velocity, and acceleration kinematics. -/
  kinematics : HasHorizontalKinematics net traj.plan
  /-- Relaxed horizontal propulsion power constraints. -/
  propulsion : IsPropulsionRelaxed net traj.plan traj.upsilon traj.tau tau0 upsilon0
  /-- Peak and nonnegativity constraints on the jamming power profile. -/
  jamming : HasJammingPowerBounds net traj.plan.PE

/-- Any feasible 2D flight plan lifts to a feasible point of the epigraph subproblem with equal
objective value. -/
theorem isFeasibleP1_to_P1_1a {net : RelayNetwork} (h : net.IsWellFormed) {zE : ℝ}
    (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR) {plan : FlightPlan2D net.N}
    (hfeas : IsFeasibleP1 net zE plan) :
    ∃ (traj : SlackTrajectory2D net.N) (tau0 upsilon0 : Fin (net.N + 1) → ℝ),
      traj.plan = plan ∧ IsFeasibleP1_1a net zE traj tau0 upsilon0 ∧
        avgSlackObjective2D net traj = avgEavesdropRate net plan.qE (fun _ ↦ zE) plan.PE := by
  obtain ⟨upsilon, tau, hprop⟩ := propulsionRelaxed_of_horPower h hfeas.horPower
  let traj : SlackTrajectory2D net.N :=
    { plan := plan
      S1 := fun n ↦ rateD net (plan.qE n) zE (plan.PE n)
      S2 := fun n ↦ rateE1 net (plan.qE n) zE
      S3 := fun n ↦ rateE2 net (plan.qE n) zE
      dHatSE := fun n ↦ distSqSE net (plan.qE n) zE
      dHatRE := fun n ↦ distSqRE net (plan.qE n) zE
      dHatED := fun n ↦ distSqED net (plan.qE n) zE
      upsilon := upsilon
      tau := tau }
  refine ⟨traj, tau, upsilon, rfl, ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_,
    hfeas.kinematics, hprop, hfeas.jamming⟩, ?_⟩
  · intro n
    have hev := hfeas.eavesdrop n
    rw [rateE_eq_sub h (plan.qE n) hz0 hzR] at hev
    exact hev
  · rw [avgSlackObjective2D_def, avgEavesdropRate_def]

/-- Any feasible point of the epigraph subproblem lifts to a feasible point of the distance-slack
subproblem with equal objective value. -/
theorem isFeasibleP1_1a_to_P1_1b {net : RelayNetwork} {zE : ℝ} (hz0 : zE ≠ 0)
    {traj : SlackTrajectory2D net.N} {tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hfeas : IsFeasibleP1_1a net zE traj tau0 upsilon0) :
    ∃ traj' : SlackTrajectory2D net.N,
      traj'.plan = traj.plan ∧ IsFeasibleP1_1b net zE traj' tau0 upsilon0 ∧
        avgSlackObjective2D net traj' = avgSlackObjective2D net traj := by
  let traj' : SlackTrajectory2D net.N :=
    { traj with
      dHatSE := fun n ↦ distSqSE net (traj.plan.qE n) zE
      dHatRE := fun n ↦ distSqRE net (traj.plan.qE n) zE
      dHatED := fun n ↦ distSqED net (traj.plan.qE n) zE }
  refine ⟨traj', rfl, ⟨?_, ?_, ?_, hfeas.S1_le_S2_sub_S3, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun n ↦ distSqED_pos net (traj.plan.qE n) hz0, hfeas.kinematics,
    hfeas.propulsion, hfeas.jamming⟩, rfl⟩
  · intro n
    rw [hatRateD_distSqED]
    exact hfeas.S1_le_rateD n
  · intro n
    exact hfeas.S2_le_rateE1 n
  · intro n
    exact hfeas.rateE2_le_S3 n

/-- A feasible point of the epigraph subproblem yields a feasible 2D flight plan whenever the
successful eavesdropping condition and speed-slack tightness hold in every slot. -/
theorem isFeasibleP1_1a_to_P1_of_eavesdrop {net : RelayNetwork} (h : net.IsWellFormed) {zE : ℝ}
    {traj : SlackTrajectory2D net.N} {tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hfeas : IsFeasibleP1_1a net zE traj tau0 upsilon0)
    (heav : ∀ n : Fin (net.N + 1),
      rateD net (traj.plan.qE n) zE (traj.plan.PE n) ≤ rateE net (traj.plan.qE n) zE)
    (hups : ∀ n : Fin (net.N + 1), traj.upsilon n = ‖traj.plan.vXY n‖) :
    IsFeasibleP1 net zE traj.plan :=
  ⟨heav, hfeas.kinematics, horPower_of_propulsionRelaxed h hfeas.propulsion hups, hfeas.jamming⟩

/-- A feasible point of the distance-slack subproblem is feasible for the epigraph subproblem
whenever the relay-eavesdropper distance slack is tight in every slot. -/
theorem isFeasibleP1_1b_to_P1_1a_of_tight {net : RelayNetwork} (h : net.IsWellFormed) {zE : ℝ}
    (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR)
    {traj : SlackTrajectory2D net.N} {tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hfeas : IsFeasibleP1_1b net zE traj tau0 upsilon0)
    (htight : ∀ n : Fin (net.N + 1), traj.dHatRE n = distSqRE net (traj.plan.qE n) zE) :
    IsFeasibleP1_1a net zE traj tau0 upsilon0 := by
  refine ⟨?_, ?_, ?_, hfeas.S1_le_S2_sub_S3, hfeas.kinematics, hfeas.propulsion, hfeas.jamming⟩
  · intro n
    exact (hfeas.S1_le_hatRateD n).trans
      (hatRateD_le_rateD h (traj.plan.qE n) hz0 (hfeas.jamming.nonneg n)
        (hfeas.dHatED_pos n) (hfeas.dHatED_le_distSqED n))
  · intro n
    exact (hfeas.S2_le_hatRateE1 n).trans
      (hatRateE1_le_rateE1 h (traj.plan.qE n) hz0 hzR
        (hfeas.distSqSE_le_dHatSE n) (hfeas.distSqRE_le_dHatRE n))
  · intro n
    have hle := hfeas.hatRateE2_le_S3 n
    rw [htight n] at hle
    exact hle

end SubproblemsP1_1ab

section ConvexityAndSurrogates

private noncomputable def fourTermPosynomial (c₁ c₂ c₃ c₄ : ℝ) (z : ℝ × ℝ) : ℝ :=
  c₁ + c₂ * z.1⁻¹ + c₃ * z.2⁻¹ + c₄ * z.1 ^ (-1 / 2 : ℝ) * z.2 ^ (-1 / 2 : ℝ)

private lemma convexOn_logb_fourTermPosynomial {b c₁ c₂ c₃ c₄ : ℝ} (hb : 1 < b)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hsum : 0 < c₁ + c₂ + c₃ + c₄) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun z : ℝ × ℝ ↦ Real.logb b (fourTermPosynomial c₁ c₂ c₃ c₄ z)) := by
  let e : ℝ × ℝ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun z ↦ ![z.1, z.2],
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl,
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let c : Fin 4 → ℝ := ![c₁, c₂, c₃, c₄]
  let p : Fin 4 → Fin 2 → ℝ :=
    ![![(0 : ℝ), 0], ![(-1 : ℝ), 0], ![0, (-1 : ℝ)], ![(-1 / 2 : ℝ), (-1 / 2 : ℝ)]]
  have h := (PaperLib.Convex.convexOn_logb_posynomial_sum (I := Finset.univ) (J := Finset.univ) hb
    (c := c) (fun k _ ↦ by fin_cases k <;> simpa [c]) (by simp [c, Fin.sum_univ_four]; linarith)
    (p := p) (fun k _ i _ ↦ by fin_cases k <;> fin_cases i <;> norm_num [p])).comp_linearMap e
  refine (h.subset (fun z (hz : z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) i _ ↦
      match i with | 0 => hz.1 | 1 => hz.2)
    ((convex_Ioi 0).prod (convex_Ioi 0))).congr fun z _ ↦ ?_
  simp [Function.comp, e, c, p, Fin.sum_univ_four, Fin.prod_univ_two, fourTermPosynomial,
    Real.rpow_neg_one]; congr 1; ring

private lemma logb_fourTermPosynomial_tangent_le {b c₁ c₂ c₃ c₄ x₀ y₀ x y : ℝ} (hb : 1 < b)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hsum : 0 < c₁ + c₂ + c₃ + c₄)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx : 0 < x) (hy : 0 < y) :
    let A := fourTermPosynomial c₁ c₂ c₃ c₄ (x₀, y₀)
    let dx := -c₂ * x₀ ^ (-2 : ℝ) - (1 / 2 : ℝ) * c₄ * x₀ ^ (-3 / 2 : ℝ) * y₀ ^ (-1 / 2 : ℝ)
    let dy := -c₃ * y₀ ^ (-2 : ℝ) - (1 / 2 : ℝ) * c₄ * x₀ ^ (-1 / 2 : ℝ) * y₀ ^ (-3 / 2 : ℝ)
    Real.logb b A + (dx / (Real.log b * A)) * (x - x₀) + (dy / (Real.log b * A)) * (y - y₀) ≤
      Real.logb b (fourTermPosynomial c₁ c₂ c₃ c₄ (x, y)) := by
  let c : Fin 4 → ℝ := ![c₁, c₂, c₃, c₄]
  let p : Fin 4 → Fin 2 → ℝ :=
    ![![(0 : ℝ), 0], ![(-1 : ℝ), 0], ![0, (-1 : ℝ)], ![(-1 / 2 : ℝ), (-1 / 2 : ℝ)]]
  have htan := PaperLib.Convex.logb_posynomial_sum_tangent_le (I := (Finset.univ : Finset (Fin 4)))
    hb (c := c) (fun k _ ↦ by fin_cases k <;> simpa [c]) (by simp [c, Fin.sum_univ_four]; linarith)
    (p := p) (fun k _ i ↦ by fin_cases k <;> fin_cases i <;> norm_num [p])
    (x₀ := ![x₀, y₀]) (x := ![x, y])
    (fun i _ ↦ by fin_cases i <;> simpa) (fun i _ ↦ by fin_cases i <;> simpa)
  have hA : ∑ k : Fin 4, c k * ∏ i : Fin 2, (![x₀, y₀] i) ^ p k i =
      fourTermPosynomial c₁ c₂ c₃ c₄ (x₀, y₀) := by
    simp [c, p, Fin.sum_univ_four, Fin.prod_univ_two, fourTermPosynomial, Real.rpow_neg_one]; ring
  have hAx : ∑ k : Fin 4, c k * ∏ i : Fin 2, (![x, y] i) ^ p k i =
      fourTermPosynomial c₁ c₂ c₃ c₄ (x, y) := by
    simp [c, p, Fin.sum_univ_four, Fin.prod_univ_two, fourTermPosynomial, Real.rpow_neg_one]; ring
  have hrsub : ∀ {u a : ℝ}, 0 < u → u ^ (a - 1) = u ^ a * u⁻¹ := fun hu ↦ by
    rw [Real.rpow_sub hu, Real.rpow_one, div_eq_mul_inv]
  have hd0 : ∑ k : Fin 4, c k * (p k 0 / ![x₀, y₀] 0) * ∏ j : Fin 2, (![x₀, y₀] j) ^ p k j =
      -c₂ * x₀ ^ (-2 : ℝ) - (1 / 2 : ℝ) * c₄ * x₀ ^ (-3 / 2 : ℝ) * y₀ ^ (-1 / 2 : ℝ) := by
    have h1 : x₀ ^ (-2 : ℝ) = x₀⁻¹ * x₀⁻¹ := by
      simpa [show (-2 : ℝ) = (-1 : ℝ) - 1 by norm_num, Real.rpow_neg_one] using
        hrsub (a := (-1 : ℝ)) hx₀
    have h2 : x₀ ^ (-3 / 2 : ℝ) = x₀ ^ (-1 / 2 : ℝ) * x₀⁻¹ := by
      simpa [show (-3 / 2 : ℝ) = (-1 / 2 : ℝ) - 1 by norm_num] using
        hrsub (a := (-1 / 2 : ℝ)) hx₀
    rw [h1, h2]; simp [c, p, Fin.sum_univ_four, Fin.prod_univ_two, Real.rpow_neg_one]; ring
  have hd1 : ∑ k : Fin 4, c k * (p k 1 / ![x₀, y₀] 1) * ∏ j : Fin 2, (![x₀, y₀] j) ^ p k j =
      -c₃ * y₀ ^ (-2 : ℝ) - (1 / 2 : ℝ) * c₄ * x₀ ^ (-1 / 2 : ℝ) * y₀ ^ (-3 / 2 : ℝ) := by
    have h1 : y₀ ^ (-2 : ℝ) = y₀⁻¹ * y₀⁻¹ := by
      simpa [show (-2 : ℝ) = (-1 : ℝ) - 1 by norm_num, Real.rpow_neg_one] using
        hrsub (a := (-1 : ℝ)) hy₀
    have h2 : y₀ ^ (-3 / 2 : ℝ) = y₀ ^ (-1 / 2 : ℝ) * y₀⁻¹ := by
      simpa [show (-3 / 2 : ℝ) = (-1 / 2 : ℝ) - 1 by norm_num] using
        hrsub (a := (-1 / 2 : ℝ)) hy₀
    rw [h1, h2]; simp [c, p, Fin.sum_univ_four, Fin.prod_univ_two, Real.rpow_neg_one]; ring
  dsimp only at htan ⊢; rw [Fin.sum_univ_two, hA, hAx, hd0, hd1] at htan
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, add_assoc] using htan

/-- Posynomial log-convexity: for `c_1, c_2, c_3, c_4 > 0`,
`(x, y) ↦ log_2(c_1 + c_2 x^{-1} + c_3 y^{-1} + c_4 x^{-1/2} y^{-1/2})` is convex on
`(0, ∞) × (0, ∞)`. -/
theorem lemma1_convexOn_log2_posynomial {c1 c2 c3 c4 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun z : ℝ × ℝ ↦
        Real.logb 2 (c1 + c2 * z.1⁻¹ + c3 * z.2⁻¹ +
          c4 * z.1 ^ (-1 / 2 : ℝ) * z.2 ^ (-1 / 2 : ℝ))) :=
  (convexOn_logb_fourTermPosynomial (b := 2) (by norm_num) hc1.le hc2.le hc3.le hc4.le
    (by linarith)).congr fun _ _ ↦ rfl

private lemma rpow_neg_half_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]

private lemma rpow_neg_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-3 / 2 : ℝ) = (Real.sqrt (x ^ 3))⁻¹ := by
  have hsq : Real.sqrt (x ^ 3) = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
    norm_num
  rw [hsq, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le]

private lemma sqrt_div_mul_three {a x y z : ℝ} (hay : 0 ≤ a / y) (hx : 0 ≤ x) :
    Real.sqrt (a / (x * y * z)) = Real.sqrt (a / y) * (Real.sqrt x)⁻¹ * (Real.sqrt z)⁻¹ := by
  have hsplit : a / (x * y * z) = (a / y) * x⁻¹ * z⁻¹ := by ring
  rw [hsplit, Real.sqrt_mul (mul_nonneg hay (inv_nonneg.mpr hx)),
    Real.sqrt_mul hay, Real.sqrt_inv, Real.sqrt_inv]

private lemma hatRateD_coeff_bounds {net : RelayNetwork} (h : net.IsWellFormed) {PE : ℝ}
    (hPE : 0 ≤ PE) :
    0 ≤ relayAmpSq net * gainSqSR net * gainSqRD net * net.PS ∧
      0 < (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq ∧
      0 ≤ PE * net.beta0 :=
  ⟨mul_nonneg (mul_nonneg (mul_nonneg (relayAmpSq_pos h).le (gainSqSR_pos h).le)
      (gainSqRD_pos h).le) h.PS_pos.le,
    mul_pos (add_pos zero_lt_one (mul_pos (relayAmpSq_pos h) (gainSqRD_pos h))) h.sigmaSq_pos,
    mul_nonneg hPE h.beta0_pos.le⟩

private lemma hatRateE1_eq_fourTermPosynomial {net : RelayNetwork} (h : net.IsWellFormed)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let c2 := net.rhoS * net.beta0
    let c3 := net.beta0 * relayAmpSq net + net.rhoS * net.beta0 ^ 2 * relayAmpSq net / distSqSR net
    let c4 := net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / distSqSR net)
    hatRateE1 net x y = Real.logb 2 (fourTermPosynomial 1 c2 c3 c4 (x, y)) := by
  intro c2 c3 c4
  have hdSR : 0 < distSqSR net := distSqSR_pos h
  have hK2 : 0 < relayAmpSq net := relayAmpSq_pos h
  have hbeta : 0 < net.beta0 := h.beta0_pos
  have hconst : 0 ≤ 4 * net.beta0 ^ 3 * relayAmpSq net / distSqSR net := by positivity
  rw [hatRateE1_def, fourTermPosynomial,
    sqrt_div_mul_three hconst hx.le, rpow_neg_half_eq hx, rpow_neg_half_eq hy]
  dsimp [c2, c3, c4]
  congr 1
  ring

/-- Joint convexity of `hatRateE1` in `(dHatSE, dHatRE)` on `(0, ∞) × (0, ∞)`. -/
theorem convexOn_hatRateE1 {net : RelayNetwork} (h : net.IsWellFormed) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun z : ℝ × ℝ ↦ hatRateE1 net z.1 z.2) := by
  have hdSR : 0 < distSqSR net := distSqSR_pos h
  have hK2 : 0 < relayAmpSq net := relayAmpSq_pos h
  have hbeta : 0 < net.beta0 := h.beta0_pos
  have hrho : 0 < net.rhoS := RelayNetwork.rhoS_pos h
  let c2 := net.rhoS * net.beta0
  let c3 := net.beta0 * relayAmpSq net + net.rhoS * net.beta0 ^ 2 * relayAmpSq net / distSqSR net
  let c4 := net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / distSqSR net)
  have hc2 : 0 < c2 := mul_pos hrho hbeta
  have hc3 : 0 < c3 := add_pos (mul_pos hbeta hK2) (by positivity)
  have hc4 : 0 < c4 := mul_pos hrho (Real.sqrt_pos.mpr (by positivity))
  refine (lemma1_convexOn_log2_posynomial zero_lt_one hc2 hc3 hc4).congr fun z hz ↦ ?_
  rw [hatRateE1_eq_fourTermPosynomial h hz.1 hz.2, fourTermPosynomial]

/-- Concavity of `dHatED ↦ hatRateD net PE dHatED` on `(0, ∞)` for `0 ≤ PE`. -/
theorem concaveOn_hatRateD {net : RelayNetwork} (h : net.IsWellFormed) {PE : ℝ} (hPE : 0 ≤ PE) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun dHatED : ℝ ↦ hatRateD net PE dHatED) := by
  obtain ⟨halpha, ha, hbeta⟩ := hatRateD_coeff_bounds h hPE
  refine (PaperLib.Convex.concaveOn_logb_add_div_inv (b := 2) (by norm_num) zero_lt_one
    halpha ha hbeta).congr fun x _ ↦ ?_
  dsimp only
  rw [hatRateD_def]

/-- Convexity of `dHatRE ↦ hatRateE2 net dHatRE` on `(0, ∞)`. -/
theorem convexOn_hatRateE2 {net : RelayNetwork} (h : net.IsWellFormed) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun dHatRE : ℝ ↦ hatRateE2 net dHatRE) := by
  have hc_pos : 0 < net.beta0 * relayAmpSq net := mul_pos h.beta0_pos (relayAmpSq_pos h)
  set c : ℝ := net.beta0 * relayAmpSq net
  have hlim : ∀ t : ℝ, 0 < t →
      Tendsto (fun a : ℝ ↦ Real.logb 2 (1 + c / (a + t))) (𝓝[>] 0)
        (𝓝 (Real.logb 2 (1 + c / t))) := by
    intro t ht
    have hcont_add : ContinuousAt (fun a : ℝ ↦ a + t) 0 := continuousAt_id.add continuousAt_const
    have hcont_inv : ContinuousAt (fun a : ℝ ↦ (a + t)⁻¹) 0 := by
      refine hcont_add.inv₀ ?_
      simpa using ht.ne'
    have hcont_arg : ContinuousAt (fun a : ℝ ↦ 1 + c / (a + t)) 0 := by
      simp only [div_eq_mul_inv]
      exact continuousAt_const.add (continuousAt_const.mul hcont_inv)
    have harg_pos : 1 + c / (0 + t) ≠ 0 := by
      rw [zero_add]
      exact (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hc_pos.le ht.le)).ne'
    have hcont_log : ContinuousAt (fun a : ℝ ↦ Real.logb 2 (1 + c / (a + t))) 0 := by
      simp only [Real.logb]
      exact (hcont_arg.log harg_pos).div_const (Real.log 2)
    simpa using hcont_log.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hxy : 0 < u • x + v • y := convex_Ioi 0 hx hy hu hv huv
  have hev : ∀ᶠ a : ℝ in 𝓝[>] 0,
      Real.logb 2 (1 + c / (a + 1 * (u • x + v • y))) ≤
        u • Real.logb 2 (1 + c / (a + 1 * x)) + v • Real.logb 2 (1 + c / (a + 1 * y)) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hconv := PaperLib.Convex.convexOn_logb_add_div (b := 2) (c := 1) (α := c) (a := a)
      (β := 1) (by norm_num) zero_lt_one hc_pos.le ha zero_le_one
    exact hconv.2 hx.le hy.le hu hv huv
  have hL :
      Tendsto (fun a : ℝ ↦ Real.logb 2 (1 + c / (a + 1 * (u • x + v • y)))) (𝓝[>] 0)
        (𝓝 (hatRateE2 net (u • x + v • y))) := by
    simpa only [one_mul, hatRateE2_def] using hlim (u • x + v • y) hxy
  have hR :
      Tendsto (fun a : ℝ ↦
          u • Real.logb 2 (1 + c / (a + 1 * x)) + v • Real.logb 2 (1 + c / (a + 1 * y)))
        (𝓝[>] 0) (𝓝 (u • hatRateE2 net x + v • hatRateE2 net y)) := by
    simpa only [one_mul, hatRateE2_def] using
      ((hlim x hx).const_smul u).add ((hlim y hy).const_smul v)
  exact le_of_tendsto_of_tendsto hL hR hev

/-- First-order tangent lower bound `φ_{RE1}^{lb}` for `R̂_{E1}(d̂_{SE}, d̂_{RE})` around
`(dSE0, dRE0)`. -/
noncomputable def phiRE1Lb (net : RelayNetwork) (dSE0 dRE0 dSE dRE : ℝ) : ℝ :=
  let A1 := 1 + net.beta0 * relayAmpSq net / dRE0 + net.rhoS * net.beta0 / dSE0 +
    net.rhoS * net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dRE0) +
    net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dSE0 * dRE0))
  let B1 := -net.beta0 * relayAmpSq net / dRE0 ^ 2 -
    net.beta0 ^ 2 * relayAmpSq net * net.rhoS / (distSqSR net * dRE0 ^ 2) -
    (1 / 2 : ℝ) * net.rhoS *
      Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dSE0 * distSqSR net * dRE0 ^ 3))
  let C1 := -net.beta0 * net.rhoS / dSE0 ^ 2 -
    (1 / 2 : ℝ) * net.rhoS *
      Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dRE0 * dSE0 ^ 3))
  Real.logb 2 A1 + (B1 / (Real.log 2 * A1)) * (dRE - dRE0) +
    (C1 / (Real.log 2 * A1)) * (dSE - dSE0)

@[simp, grind =]
theorem phiRE1Lb_def (net : RelayNetwork) (dSE0 dRE0 dSE dRE : ℝ) :
    phiRE1Lb net dSE0 dRE0 dSE dRE =
      let A1 := 1 + net.beta0 * relayAmpSq net / dRE0 + net.rhoS * net.beta0 / dSE0 +
        net.rhoS * net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dRE0) +
        net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dSE0 * dRE0))
      let B1 := -net.beta0 * relayAmpSq net / dRE0 ^ 2 -
        net.beta0 ^ 2 * relayAmpSq net * net.rhoS / (distSqSR net * dRE0 ^ 2) -
        (1 / 2 : ℝ) * net.rhoS *
          Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dSE0 * distSqSR net * dRE0 ^ 3))
      let C1 := -net.beta0 * net.rhoS / dSE0 ^ 2 -
        (1 / 2 : ℝ) * net.rhoS *
          Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dRE0 * dSE0 ^ 3))
      Real.logb 2 A1 + (B1 / (Real.log 2 * A1)) * (dRE - dRE0) +
        (C1 / (Real.log 2 * A1)) * (dSE - dSE0) :=
  rfl

/-- `phiRE1Lb` minorizes `hatRateE1` on `(0, ∞) × (0, ∞)`. -/
theorem phiRE1Lb_le_hatRateE1 {net : RelayNetwork} (h : net.IsWellFormed)
    {dSE0 dRE0 dSE dRE : ℝ} (hdSE0 : 0 < dSE0) (hdRE0 : 0 < dRE0)
    (hdSE : 0 < dSE) (hdRE : 0 < dRE) :
    phiRE1Lb net dSE0 dRE0 dSE dRE ≤ hatRateE1 net dSE dRE := by
  have hdSR : 0 < distSqSR net := distSqSR_pos h
  have hK2 : 0 < relayAmpSq net := relayAmpSq_pos h
  have hbeta : 0 < net.beta0 := h.beta0_pos
  have hrho : 0 < net.rhoS := RelayNetwork.rhoS_pos h
  let c2 := net.rhoS * net.beta0
  let c3 := net.beta0 * relayAmpSq net + net.rhoS * net.beta0 ^ 2 * relayAmpSq net / distSqSR net
  let c4 := net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / distSqSR net)
  have hc2 : 0 ≤ c2 := (mul_pos hrho hbeta).le
  have hc3 : 0 ≤ c3 := (add_pos (mul_pos hbeta hK2) (by positivity)).le
  have hc4 : 0 ≤ c4 := (mul_pos hrho (Real.sqrt_pos.mpr (by positivity))).le
  have hsum : 0 < 1 + c2 + c3 + c4 := by linarith
  have htan := logb_fourTermPosynomial_tangent_le (b := 2) (c₁ := 1)
    (c₂ := c2) (c₃ := c3) (c₄ := c4) (by norm_num) zero_le_one hc2 hc3 hc4 hsum
    hdSE0 hdRE0 hdSE hdRE
  rw [← hatRateE1_eq_fourTermPosynomial h hdSE hdRE] at htan
  have hconst : 0 ≤ 4 * net.beta0 ^ 3 * relayAmpSq net / distSqSR net := by positivity
  have hm2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
  have hA :
      fourTermPosynomial 1 c2 c3 c4 (dSE0, dRE0) =
        1 + net.beta0 * relayAmpSq net / dRE0 + net.rhoS * net.beta0 / dSE0 +
          net.rhoS * net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dRE0) +
          net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net /
            (distSqSR net * dSE0 * dRE0)) := by
    rw [fourTermPosynomial, rpow_neg_half_eq hdSE0, rpow_neg_half_eq hdRE0,
      show distSqSR net * dSE0 * dRE0 = dSE0 * distSqSR net * dRE0 by ring,
      sqrt_div_mul_three hconst hdSE0.le]
    dsimp [c2, c3, c4]
    ring
  have hdx :
      -c2 * dSE0 ^ (-2 : ℝ) - (1 / 2 : ℝ) * c4 * dSE0 ^ (-3 / 2 : ℝ) * dRE0 ^ (-1 / 2 : ℝ) =
        -net.beta0 * net.rhoS / dSE0 ^ 2 - (1 / 2 : ℝ) * net.rhoS *
          Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dRE0 * dSE0 ^ 3)) := by
    rw [hm2, Real.rpow_neg hdSE0.le, Real.rpow_natCast,
      rpow_neg_three_halves_eq hdSE0, rpow_neg_half_eq hdRE0,
      show distSqSR net * dRE0 * dSE0 ^ 3 = dSE0 ^ 3 * distSqSR net * dRE0 by ring,
      sqrt_div_mul_three hconst (pow_pos hdSE0 3).le]
    dsimp [c2, c4]
    ring
  have hdy :
      -c3 * dRE0 ^ (-2 : ℝ) - (1 / 2 : ℝ) * c4 * dSE0 ^ (-1 / 2 : ℝ) * dRE0 ^ (-3 / 2 : ℝ) =
        -net.beta0 * relayAmpSq net / dRE0 ^ 2 -
          net.beta0 ^ 2 * relayAmpSq net * net.rhoS / (distSqSR net * dRE0 ^ 2) -
          (1 / 2 : ℝ) * net.rhoS *
            Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dSE0 * distSqSR net * dRE0 ^ 3)) := by
    rw [hm2, Real.rpow_neg hdRE0.le, Real.rpow_natCast,
      rpow_neg_half_eq hdSE0, rpow_neg_three_halves_eq hdRE0,
      sqrt_div_mul_three hconst hdSE0.le]
    dsimp [c3, c4]
    ring
  refine le_trans (le_of_eq ?_) htan
  rw [phiRE1Lb_def]
  dsimp only
  rw [← hA, ← hdx, ← hdy]
  ring

/-- `phiRE1Lb` agrees with `hatRateE1` at `(dSE0, dRE0)`. -/
theorem phiRE1Lb_self (net : RelayNetwork) (dSE0 dRE0 : ℝ) :
    phiRE1Lb net dSE0 dRE0 dSE0 dRE0 = hatRateE1 net dSE0 dRE0 := by
  rw [phiRE1Lb_def, hatRateE1_def]
  simp only [sub_self, mul_zero, add_zero]
  have hmul : distSqSR net * dSE0 * dRE0 = dSE0 * distSqSR net * dRE0 := by ring
  rw [hmul]
  congr 1
  ring

/-- First-order tangent lower bound `φ_{ued}^{lb}` for `d_{ED}(q_E, z_E) = ‖q_E - q_D‖^2 + z_E^2`
around `q0`. -/
noncomputable def phiUedLb (net : RelayNetwork) (q0 : EuclideanSpace ℝ (Fin 2)) (zE : ℝ)
    (qE : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖q0 - net.qD‖ ^ 2 + zE ^ 2 + 2 * ⟪q0 - net.qD, qE - q0⟫_ℝ

@[simp, grind =]
theorem phiUedLb_def (net : RelayNetwork) (q0 : EuclideanSpace ℝ (Fin 2)) (zE : ℝ)
    (qE : EuclideanSpace ℝ (Fin 2)) :
    phiUedLb net q0 zE qE = ‖q0 - net.qD‖ ^ 2 + zE ^ 2 + 2 * ⟪q0 - net.qD, qE - q0⟫_ℝ :=
  rfl

private lemma distSqED_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    distSqED net qE zE = ‖qE - net.qD‖ ^ 2 + zE ^ 2 :=
  rfl

/-- `phiUedLb` minorizes `distSqED` globally on `ℝ^2`. -/
theorem phiUedLb_le_distSqED (net : RelayNetwork) (q0 : EuclideanSpace ℝ (Fin 2)) (zE : ℝ)
    (qE : EuclideanSpace ℝ (Fin 2)) :
    phiUedLb net q0 zE qE ≤ distSqED net qE zE := by
  rw [phiUedLb_def, distSqED_eq]
  have hsplit : qE - net.qD = (q0 - net.qD) + (qE - q0) := by abel
  rw [hsplit, norm_add_sq_real]
  linarith [sq_nonneg ‖qE - q0‖]

/-- `phiUedLb` equals `distSqED` at the expansion point `q0`. -/
theorem phiUedLb_self (net : RelayNetwork) (q0 : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    phiUedLb net q0 zE q0 = distSqED net q0 zE := by
  rw [phiUedLb_def, distSqED_eq, sub_self, inner_zero_right, mul_zero, add_zero]

/-- First-order tangent upper bound `φ_{RD}^{ub}` for `R̂_D(P_E, d̂_{ED})` around `dED0`. -/
noncomputable def phiRDUb (net : RelayNetwork) (PE dED0 dED : ℝ) : ℝ :=
  let A0 := 1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
    ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dED0)
  let B0 :=
    (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS * (PE * net.beta0 / dED0 ^ 2)) /
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dED0) ^ 2
  Real.logb 2 A0 + (B0 / (Real.log 2 * A0)) * (dED - dED0)

@[simp, grind =]
theorem phiRDUb_def (net : RelayNetwork) (PE dED0 dED : ℝ) :
    phiRDUb net PE dED0 dED =
      let A0 := 1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
        ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dED0)
      let B0 :=
        (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS * (PE * net.beta0 / dED0 ^ 2)) /
          ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dED0) ^ 2
      Real.logb 2 A0 + (B0 / (Real.log 2 * A0)) * (dED - dED0) :=
  rfl

/-- `phiRDUb` majorizes `hatRateD` on `(0, ∞)` when `0 ≤ PE`. -/
theorem hatRateD_le_phiRDUb {net : RelayNetwork} (h : net.IsWellFormed) {PE dED0 dED : ℝ}
    (hPE : 0 ≤ PE) (hd0 : 0 < dED0) (hd : 0 < dED) :
    hatRateD net PE dED ≤ phiRDUb net PE dED0 dED := by
  obtain ⟨halpha, ha, hbeta⟩ := hatRateD_coeff_bounds h hPE
  have htan := PaperLib.Convex.logb_add_div_inv_le_tangent (b := 2) (c := 1)
    (α := relayAmpSq net * gainSqSR net * gainSqRD net * net.PS)
    (a := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq)
    (β := PE * net.beta0) (by norm_num) zero_lt_one halpha ha hbeta hd0 hd
  have hB :
      (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS * (PE * net.beta0)) /
          (((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dED0) ^ 2 *
            dED0 ^ 2) =
        (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS * (PE * net.beta0 / dED0 ^ 2)) /
          ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dED0) ^ 2 := by
    have hd0_ne : dED0 ≠ 0 := hd0.ne'
    field_simp
  rw [hatRateD_def, phiRDUb_def]
  dsimp only at htan ⊢
  rw [← hB]
  simpa only [mul_div_assoc] using htan

/-- `phiRDUb` equals `hatRateD` at the expansion point `dED0`. -/
theorem phiRDUb_self (net : RelayNetwork) (PE dED0 : ℝ) :
    phiRDUb net PE dED0 dED0 = hatRateD net PE dED0 := by
  rw [phiRDUb_def, hatRateD_def]
  simp

/-- First-order tangent lower bound `φ_{RE2}^{lb}` for `R̂_{E2}(d̂_{RE})` around `dRE0`. -/
noncomputable def phiRE2Lb (net : RelayNetwork) (dRE0 dRE : ℝ) : ℝ :=
  let A2 := 1 + net.beta0 * relayAmpSq net / dRE0
  let B2 := -(net.beta0 * relayAmpSq net) / dRE0 ^ 2
  Real.logb 2 A2 + (B2 / (Real.log 2 * A2)) * (dRE - dRE0)

@[simp, grind =]
theorem phiRE2Lb_def (net : RelayNetwork) (dRE0 dRE : ℝ) :
    phiRE2Lb net dRE0 dRE =
      let A2 := 1 + net.beta0 * relayAmpSq net / dRE0
      let B2 := -(net.beta0 * relayAmpSq net) / dRE0 ^ 2
      Real.logb 2 A2 + (B2 / (Real.log 2 * A2)) * (dRE - dRE0) :=
  rfl

/-- `phiRE2Lb` minorizes `hatRateE2` on `(0, ∞)`. -/
theorem phiRE2Lb_le_hatRateE2 {net : RelayNetwork} (h : net.IsWellFormed) {dRE0 dRE : ℝ}
    (hd0 : 0 < dRE0) (hd : 0 < dRE) :
    phiRE2Lb net dRE0 dRE ≤ hatRateE2 net dRE := by
  have hK2 : 0 < relayAmpSq net := relayAmpSq_pos h
  have hc_pos : 0 < net.beta0 * relayAmpSq net := mul_pos h.beta0_pos hK2
  set c : ℝ := net.beta0 * relayAmpSq net
  set A2 : ℝ := 1 + c / dRE0
  set B2 : ℝ := -c / dRE0 ^ 2
  have hA2_pos : 0 < A2 := add_pos zero_lt_one (div_pos hc_pos hd0)
  have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 + c / t) B2 dRE0 := by
    have h1 := ((hasDerivAt_inv hd0.ne').const_mul c).const_add 1
    refine h1.congr_deriv ?_
    simp only [B2]
    ring
  have hd_log : HasDerivAt (fun t : ℝ ↦ hatRateE2 net t) (B2 / (Real.log 2 * A2)) dRE0 := by
    have h1 := ((Real.hasDerivAt_log hA2_pos.ne').comp dRE0 hd_inv).div_const (Real.log 2)
    refine h1.congr_deriv ?_
    simp only [div_eq_inv_mul, mul_inv]
    ring
  have htan := PaperLib.Convex.convexOn_tangent_le_of_hasDerivAt (convexOn_hatRateE2 h) hd0
    hd_log dRE hd
  rw [phiRE2Lb_def]
  exact htan

/-- `phiRE2Lb` equals `hatRateE2` at the expansion point `dRE0`. -/
theorem phiRE2Lb_self (net : RelayNetwork) (dRE0 : ℝ) :
    phiRE2Lb net dRE0 dRE0 = hatRateE2 net dRE0 := by
  rw [phiRE2Lb_def, hatRateE2_def]
  simp

/-- Inverse-distance convex minorant `φ_{RD}^{lb,inv}` for `R̂_D(P_E, d̂_{ED})` around `dED0`. -/
noncomputable def phiRDLbInv (net : RelayNetwork) (PE dED0 dED : ℝ) : ℝ :=
  let alpha := relayAmpSq net * gainSqSR net * gainSqRD net * net.PS
  let a := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq
  let beta := PE * net.beta0
  let A0 := 1 + alpha / (a + beta / dED0)
  let B0 := -(alpha * beta) / (a + beta / dED0) ^ 2
  Real.logb 2 A0 + (B0 / (Real.log 2 * A0)) * (dED⁻¹ - dED0⁻¹)

@[simp, grind =]
theorem phiRDLbInv_def (net : RelayNetwork) (PE dED0 dED : ℝ) :
    phiRDLbInv net PE dED0 dED =
      let alpha := relayAmpSq net * gainSqSR net * gainSqRD net * net.PS
      let a := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq
      let beta := PE * net.beta0
      let A0 := 1 + alpha / (a + beta / dED0)
      let B0 := -(alpha * beta) / (a + beta / dED0) ^ 2
      Real.logb 2 A0 + (B0 / (Real.log 2 * A0)) * (dED⁻¹ - dED0⁻¹) :=
  rfl

/-- `phiRDLbInv` minorizes `hatRateD` on `(0, ∞)` when `0 ≤ PE`. -/
theorem phiRDLbInv_le_hatRateD {net : RelayNetwork} (h : net.IsWellFormed) {PE dED0 dED : ℝ}
    (hPE : 0 ≤ PE) (hd0 : 0 < dED0) (hd : 0 < dED) :
    phiRDLbInv net PE dED0 dED ≤ hatRateD net PE dED := by
  obtain ⟨halpha, ha, hbeta⟩ := hatRateD_coeff_bounds h hPE
  have htan := PaperLib.Convex.logb_add_div_tangent_le (b := 2) (c := 1)
    (α := relayAmpSq net * gainSqSR net * gainSqRD net * net.PS)
    (a := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq)
    (β := PE * net.beta0) (by norm_num) zero_lt_one halpha ha hbeta
    (inv_nonneg.mpr hd0.le) (inv_nonneg.mpr hd.le)
  rw [phiRDLbInv_def, hatRateD_def]
  dsimp only at htan ⊢
  simpa only [div_eq_mul_inv] using htan

/-- `phiRDLbInv` equals `hatRateD` at the expansion point `dED0`. -/
theorem phiRDLbInv_self (net : RelayNetwork) (PE dED0 : ℝ) :
    phiRDLbInv net PE dED0 dED0 = hatRateD net PE dED0 := by
  rw [phiRDLbInv_def, hatRateD_def]
  simp

/-- Inverse-distance convex majorant `φ_{RE2}^{ub,inv}` for `R̂_{E2}(d̂_{RE})` around `dRE0`. -/
noncomputable def phiRE2UbInv (net : RelayNetwork) (dRE0 dRE : ℝ) : ℝ :=
  let c := net.beta0 * relayAmpSq net
  let A2 := 1 + c / dRE0
  Real.logb 2 A2 + (c / (Real.log 2 * A2)) * (dRE⁻¹ - dRE0⁻¹)

@[simp, grind =]
theorem phiRE2UbInv_def (net : RelayNetwork) (dRE0 dRE : ℝ) :
    phiRE2UbInv net dRE0 dRE =
      let c := net.beta0 * relayAmpSq net
      let A2 := 1 + c / dRE0
      Real.logb 2 A2 + (c / (Real.log 2 * A2)) * (dRE⁻¹ - dRE0⁻¹) :=
  rfl

/-- `phiRE2UbInv` majorizes `hatRateE2` on `(0, ∞)`. -/
theorem hatRateE2_le_phiRE2UbInv {net : RelayNetwork} (h : net.IsWellFormed) {dRE0 dRE : ℝ}
    (hd0 : 0 < dRE0) (hd : 0 < dRE) :
    hatRateE2 net dRE ≤ phiRE2UbInv net dRE0 dRE := by
  have hc_nonneg : 0 ≤ net.beta0 * relayAmpSq net :=
    mul_nonneg h.beta0_pos.le (relayAmpSq_pos h).le
  have htan := PaperLib.Convex.logb_add_mul_le_tangent (b := 2) (a := 1)
    (c := net.beta0 * relayAmpSq net) (by norm_num) zero_lt_one hc_nonneg
    (inv_nonneg.mpr hd0.le) (inv_nonneg.mpr hd.le)
  rw [hatRateE2_def, phiRE2UbInv_def]
  dsimp only at htan ⊢
  simpa only [div_eq_mul_inv] using htan

/-- `phiRE2UbInv` equals `hatRateE2` at the expansion point `dRE0`. -/
theorem phiRE2UbInv_self (net : RelayNetwork) (dRE0 : ℝ) :
    phiRE2UbInv net dRE0 dRE0 = hatRateE2 net dRE0 := by
  rw [phiRE2UbInv_def, hatRateE2_def]
  simp

private lemma convexOn_const_add_mul_inv_Ioi (a b : ℝ) (hb : 0 ≤ b) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ a + b * x⁻¹) := by
  refine ((convexOn_const a (convex_Ioi 0)).add ((convexOn_inv_pow_Ioi 1 le_rfl).smul hb)).congr
    fun x _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul, pow_one, one_div]

/-- Convexity of `dHatED ↦ -phiRDLbInv net PE dED0 dHatED` on `(0, ∞)` when `0 ≤ PE`. -/
theorem convexOn_neg_phiRDLbInv {net : RelayNetwork} (h : net.IsWellFormed) {PE dED0 : ℝ}
    (hPE : 0 ≤ PE) (hd0 : 0 < dED0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun dED : ℝ ↦ -phiRDLbInv net PE dED0 dED) := by
  obtain ⟨halpha, ha, hbeta⟩ := hatRateD_coeff_bounds h hPE
  let alpha := relayAmpSq net * gainSqSR net * gainSqRD net * net.PS
  let a := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq
  let beta := PE * net.beta0
  let A0 := 1 + alpha / (a + beta / dED0)
  have hden0 : 0 < a + beta / dED0 := add_pos_of_pos_of_nonneg ha (div_nonneg hbeta hd0.le)
  have hA0 : 0 < A0 := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg halpha hden0.le)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let slope : ℝ := (alpha * beta / (a + beta / dED0) ^ 2) / (Real.log 2 * A0)
  have hslope : 0 ≤ slope :=
    div_nonneg (div_nonneg (mul_nonneg halpha hbeta) (sq_nonneg _)) (mul_pos hlog2 hA0).le
  refine (convexOn_const_add_mul_inv_Ioi
    (-Real.logb 2 A0 - slope * dED0⁻¹) slope hslope).congr fun x _ ↦ ?_
  rw [phiRDLbInv_def]
  dsimp only [alpha, a, beta, A0, slope]
  ring

/-- Convexity of `dHatRE ↦ phiRE2UbInv net dRE0 dHatRE` on `(0, ∞)`. -/
theorem convexOn_phiRE2UbInv {net : RelayNetwork} (h : net.IsWellFormed) {dRE0 : ℝ}
    (hd0 : 0 < dRE0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun dRE : ℝ ↦ phiRE2UbInv net dRE0 dRE) := by
  let c := net.beta0 * relayAmpSq net
  let A2 := 1 + c / dRE0
  have hc : 0 ≤ c := mul_nonneg h.beta0_pos.le (relayAmpSq_pos h).le
  have hA2 : 0 < A2 := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hc hd0.le)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let slope : ℝ := c / (Real.log 2 * A2)
  have hslope : 0 ≤ slope := div_nonneg hc (mul_pos hlog2 hA2).le
  refine (convexOn_const_add_mul_inv_Ioi
    (Real.logb 2 A2 - slope * dRE0⁻¹) slope hslope).congr fun x _ ↦ ?_
  rw [phiRE2UbInv_def]
  dsimp only [c, A2, slope]
  ring

/-- Feasibility predicate for the convexified horizontal trajectory subproblem `P_{1.1c}` using
the paper's tangent surrogates. -/
structure IsFeasibleP1_1c (net : RelayNetwork) (zE : ℝ) (traj : SlackTrajectory2D net.N)
    (q0 : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2))
    (dSE0 dRE0 dED0 tau0 upsilon0 : Fin (net.N + 1) → ℝ) : Prop where
  /-- Tangent upper-bound constraint `S_1[n] ≤ φ_{RD}^{ub}[n]`. -/
  S1_le_phiRDUb : ∀ n : Fin (net.N + 1),
    traj.S1 n ≤ phiRDUb net (traj.plan.PE n) (dED0 n) (traj.dHatED n)
  /-- Tangent lower-bound constraint `S_2[n] ≤ φ_{RE1}^{lb}[n]`. -/
  S2_le_phiRE1Lb : ∀ n : Fin (net.N + 1),
    traj.S2 n ≤ phiRE1Lb net (dSE0 n) (dRE0 n) (traj.dHatSE n) (traj.dHatRE n)
  /-- Tangent lower-bound constraint `φ_{RE2}^{lb}[n] ≤ S_3[n]`. -/
  phiRE2Lb_le_S3 : ∀ n : Fin (net.N + 1),
    phiRE2Lb net (dRE0 n) (traj.dHatRE n) ≤ traj.S3 n
  /-- Difference-of-convex eavesdropping coupling `S_1[n] ≤ S_2[n] - S_3[n]`. -/
  S1_le_S2_sub_S3 : ∀ n : Fin (net.N + 1),
    traj.S1 n ≤ traj.S2 n - traj.S3 n
  /-- Upper distance slack `d̂_{SE}[n] ≥ d_{SE}[n]`. -/
  distSqSE_le_dHatSE : ∀ n : Fin (net.N + 1),
    distSqSE net (traj.plan.qE n) zE ≤ traj.dHatSE n
  /-- Upper distance slack `d̂_{RE}[n] ≥ d_{RE}[n]`. -/
  distSqRE_le_dHatRE : ∀ n : Fin (net.N + 1),
    distSqRE net (traj.plan.qE n) zE ≤ traj.dHatRE n
  /-- Linearized lower distance slack `d̂_{ED}[n] ≤ φ_{ued}^{lb}[n]`. -/
  dHatED_le_phiUedLb : ∀ n : Fin (net.N + 1),
    traj.dHatED n ≤ phiUedLb net (q0 n) zE (traj.plan.qE n)
  /-- Strict positivity of the destination distance slack `d̂_{ED}[n] > 0`. -/
  dHatED_pos : ∀ n : Fin (net.N + 1), 0 < traj.dHatED n
  /-- Horizontal trajectory, velocity, and acceleration kinematics. -/
  kinematics : HasHorizontalKinematics net traj.plan
  /-- Relaxed horizontal propulsion power constraints. -/
  propulsion : IsPropulsionRelaxed net traj.plan traj.upsilon traj.tau tau0 upsilon0
  /-- Peak and nonnegativity constraints on the jamming power profile. -/
  jamming : HasJammingPowerBounds net traj.plan.PE

/-- Feasibility predicate for the repaired convex inner-approximating SCA subproblem using
inverse-distance convex surrogates `phiRDLbInv` and `phiRE2UbInv`. -/
structure IsFeasibleP1_1cRepaired (net : RelayNetwork) (zE : ℝ) (traj : SlackTrajectory2D net.N)
    (q0 : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2))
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
  S1_le_S2_sub_S3 : ∀ n : Fin (net.N + 1),
    traj.S1 n ≤ traj.S2 n - traj.S3 n
  /-- Upper distance slack `d̂_{SE}[n] ≥ d_{SE}[n]`. -/
  distSqSE_le_dHatSE : ∀ n : Fin (net.N + 1),
    distSqSE net (traj.plan.qE n) zE ≤ traj.dHatSE n
  /-- Upper distance slack `d̂_{RE}[n] ≥ d_{RE}[n]`. -/
  distSqRE_le_dHatRE : ∀ n : Fin (net.N + 1),
    distSqRE net (traj.plan.qE n) zE ≤ traj.dHatRE n
  /-- Linearized lower distance slack `d̂_{ED}[n] ≤ φ_{ued}^{lb}[n]`. -/
  dHatED_le_phiUedLb : ∀ n : Fin (net.N + 1),
    traj.dHatED n ≤ phiUedLb net (q0 n) zE (traj.plan.qE n)
  /-- Strict positivity of the destination distance slack `d̂_{ED}[n] > 0`. -/
  dHatED_pos : ∀ n : Fin (net.N + 1), 0 < traj.dHatED n
  /-- Horizontal trajectory, velocity, and acceleration kinematics. -/
  kinematics : HasHorizontalKinematics net traj.plan
  /-- Relaxed horizontal propulsion power constraints. -/
  propulsion : IsPropulsionRelaxed net traj.plan traj.upsilon traj.tau tau0 upsilon0
  /-- Peak and nonnegativity constraints on the jamming power profile. -/
  jamming : HasJammingPowerBounds net traj.plan.PE

/-- Soundness of the repaired convex SCA subproblem: every feasible point of
`IsFeasibleP1_1cRepaired` is feasible for `IsFeasibleP1_1b`. -/
theorem isFeasibleP1_1cRepaired_to_P1_1b {net : RelayNetwork} (h : net.IsWellFormed) {zE : ℝ}
    (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR)
    {traj : SlackTrajectory2D net.N}
    {q0 : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)}
    {dSE0 dRE0 dED0 tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hdSE0 : ∀ n : Fin (net.N + 1), 0 < dSE0 n)
    (hdRE0 : ∀ n : Fin (net.N + 1), 0 < dRE0 n)
    (hdED0 : ∀ n : Fin (net.N + 1), 0 < dED0 n)
    (hfeas : IsFeasibleP1_1cRepaired net zE traj q0 dSE0 dRE0 dED0 tau0 upsilon0) :
    IsFeasibleP1_1b net zE traj tau0 upsilon0 := by
  have hdSE_pos : ∀ n : Fin (net.N + 1), 0 < traj.dHatSE n := fun n ↦
    (distSqSE_pos net (traj.plan.qE n) hz0).trans_le (hfeas.distSqSE_le_dHatSE n)
  have hdRE_pos : ∀ n : Fin (net.N + 1), 0 < traj.dHatRE n := fun n ↦
    (distSqRE_pos net (traj.plan.qE n) hzR).trans_le (hfeas.distSqRE_le_dHatRE n)
  refine ⟨?_, ?_, ?_, hfeas.S1_le_S2_sub_S3, hfeas.distSqSE_le_dHatSE, hfeas.distSqRE_le_dHatRE,
    ?_, hfeas.dHatED_pos, hfeas.kinematics, hfeas.propulsion, hfeas.jamming⟩
  · intro n
    exact (hfeas.S1_le_phiRDLbInv n).trans
      (phiRDLbInv_le_hatRateD h (hfeas.jamming.nonneg n) (hdED0 n) (hfeas.dHatED_pos n))
  · intro n
    exact (hfeas.S2_le_phiRE1Lb n).trans
      (phiRE1Lb_le_hatRateE1 h (hdSE0 n) (hdRE0 n) (hdSE_pos n) (hdRE_pos n))
  · intro n
    exact (hatRateE2_le_phiRE2UbInv h (hdRE0 n) (hdRE_pos n)).trans
      (hfeas.phiRE2UbInv_le_S3 n)
  · intro n
    exact (hfeas.dHatED_le_phiUedLb n).trans (phiUedLb_le_distSqED net (q0 n) zE (traj.plan.qE n))

/-- Self-tightness of the repaired convex SCA subproblem: any feasible point of `IsFeasibleP1_1b`
is feasible for `IsFeasibleP1_1cRepaired` when expanded around itself. -/
theorem isFeasibleP1_1b_to_P1_1cRepaired_self {net : RelayNetwork}
    {zE : ℝ} {traj : SlackTrajectory2D net.N} {tau0 upsilon0 : Fin (net.N + 1) → ℝ}
    (hfeas : IsFeasibleP1_1b net zE traj tau0 upsilon0) :
    IsFeasibleP1_1cRepaired net zE traj traj.plan.qE
      traj.dHatSE traj.dHatRE traj.dHatED tau0 upsilon0 := by
  refine ⟨?_, ?_, ?_, hfeas.S1_le_S2_sub_S3, hfeas.distSqSE_le_dHatSE, hfeas.distSqRE_le_dHatRE,
    ?_, hfeas.dHatED_pos, hfeas.kinematics, hfeas.propulsion, hfeas.jamming⟩
  · intro n
    rw [phiRDLbInv_self]
    exact hfeas.S1_le_hatRateD n
  · intro n
    rw [phiRE1Lb_self]
    exact hfeas.S2_le_hatRateE1 n
  · intro n
    rw [phiRE2UbInv_self]
    exact hfeas.hatRateE2_le_S3 n
  · intro n
    rw [phiUedLb_self]
    exact hfeas.dHatED_le_distSqED n

end ConvexityAndSurrogates

end Papers.arxiv_2407_07314
