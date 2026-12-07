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
public import Papers.arxiv_2407_07314.Problem3D

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical SCA Surrogates, Subproblem `P_{2.3}`, and Trajectory Initialization

This module formalizes the vertical convexity and concavity properties, first-order tangent and
inverse-distance successive convex approximation (SCA) surrogates (`ς_{RE1}^{lb}`, `ς_H^{lb}`,
`ς_{RD}^{ub}`, `ς_{RE2}^{lb}`, `ς_{RD}^{lb,inv}`, and `ς_{RE2}^{ub,inv}`), vertical trajectory
subproblem `P_{2.3}` and its inner-approximating repair `P_{2.3}^{\mathrm{rep}}`, and the
straight-line 2D and 3D trajectory initializations of `arXiv:2407.07314v1` (Section V-A).

## Main declarations

* `Papers.arxiv_2407_07314.convexOn_tildeRateE1`,
  `Papers.arxiv_2407_07314.convexOn_tildeRateE1_Ioi`,
  `Papers.arxiv_2407_07314.concaveOn_tildeRateD`,
  `Papers.arxiv_2407_07314.concaveOn_tildeRateD_Ioi`,
  `Papers.arxiv_2407_07314.convexOn_tildeRateE2`,
  `Papers.arxiv_2407_07314.convexOn_tildeRateE2_Ioi`:
  convexity and concavity of the vertical-slack rate components in `(z_h, z_{ER})`.
* `Papers.arxiv_2407_07314.varsigmaRE1Lb`,
  `Papers.arxiv_2407_07314.varsigmaRE1Lb_le_tildeRateE1`,
  `Papers.arxiv_2407_07314.varsigmaRE1Lb_self`,
  `Papers.arxiv_2407_07314.varsigmaHLb`,
  `Papers.arxiv_2407_07314.varsigmaHLb_le_sq`,
  `Papers.arxiv_2407_07314.varsigmaHLb_self`,
  `Papers.arxiv_2407_07314.varsigmaRDUb`,
  `Papers.arxiv_2407_07314.tildeRateD_le_varsigmaRDUb`,
  `Papers.arxiv_2407_07314.varsigmaRDUb_self`,
  `Papers.arxiv_2407_07314.varsigmaRE2Lb`,
  `Papers.arxiv_2407_07314.varsigmaRE2Lb_le_tildeRateE2`,
  `Papers.arxiv_2407_07314.varsigmaRE2Lb_self`,
  `Papers.arxiv_2407_07314.varsigmaRDLbInv`,
  `Papers.arxiv_2407_07314.varsigmaRDLbInv_le_tildeRateD`,
  `Papers.arxiv_2407_07314.varsigmaRDLbInv_self`,
  `Papers.arxiv_2407_07314.varsigmaRE2UbInv`,
  `Papers.arxiv_2407_07314.tildeRateE2_le_varsigmaRE2UbInv`,
  `Papers.arxiv_2407_07314.varsigmaRE2UbInv_self`:
  first-order tangent and inverse-distance convex SCA surrogates for vertical optimization.
* `Papers.arxiv_2407_07314.convexOn_neg_varsigmaRDLbInv`,
  `Papers.arxiv_2407_07314.convexOn_neg_varsigmaRDLbInv_Ioi`,
  `Papers.arxiv_2407_07314.convexOn_varsigmaRE2UbInv`,
  `Papers.arxiv_2407_07314.convexOn_varsigmaRE2UbInv_Ioi`:
  convexity of the repaired vertical SCA surrogate constraints.
* `Papers.arxiv_2407_07314.IsFeasibleP2_3`,
  `Papers.arxiv_2407_07314.IsFeasibleP2_3Repaired`,
  `Papers.arxiv_2407_07314.isFeasibleP2_3Repaired_to_P2_2`,
  `Papers.arxiv_2407_07314.isFeasibleP2_2_to_P2_3Repaired_self`:
  feasibility predicates for `P_{2.3}` and `P_{2.3}^{\mathrm{rep}}`, inner-approximation
  soundness, and expansion-point tightness.
* `Papers.arxiv_2407_07314.initLinearQ`, `Papers.arxiv_2407_07314.initLinearZ`,
  `Papers.arxiv_2407_07314.initFlightPlan2D`, `Papers.arxiv_2407_07314.initFlightPlan3D`,
  `Papers.arxiv_2407_07314.hasHorizontalKinematics_initFlightPlan2D`,
  `Papers.arxiv_2407_07314.hasVerticalKinematics_initFlightPlan3D`,
  `Papers.arxiv_2407_07314.avgVerPower_initFlightPlan3D`:
  repaired straight-line 2D and 3D trajectory initializations, endpoint identities, altitude
  interval bounds, and kinematic feasibility proofs.

## Source correspondence

Read against `double0629.tex` (`arXiv:2407.07314v1`, Section V-A):

* Vertical SCA surrogates and `P_{2.3}`:
  `convexOn_tildeRateE1`, `concaveOn_tildeRateD`, `convexOn_tildeRateE2`, `varsigmaRE1Lb`,
  `varsigmaHLb`, `varsigmaRDUb`, `varsigmaRE2Lb`, `varsigmaRDLbInv`, `varsigmaRE2UbInv`,
  `IsFeasibleP2_3`, `IsFeasibleP2_3Repaired`, `isFeasibleP2_3Repaired_to_P2_2`,
  `isFeasibleP2_2_to_P2_3Repaired_self`.
* Straight-line trajectory initialization: `initLinearQ`, `initLinearZ`,
  `initFlightPlan2D`, `initFlightPlan3D`, `hasHorizontalKinematics_initFlightPlan2D`,
  `hasVerticalKinematics_initFlightPlan3D`, `avgVerPower_initFlightPlan3D`.

## Formalization Notes

* In Eq. `(35)` (`double0629.tex:858-868`) of `arXiv:2407.07314v1`, the partial derivative
  coefficients `B_4[n]` (multiplying `z_h[n] - z_h^{(j)}[n]`) and `C_4[n]` (multiplying
  `z_{ER}[n] - z_{ER}^{(j)}[n]`) are swapped between `d̃_{SE}^{(j)}[n]` and `d̃_{RE}^{(j)}[n]`,
  and both omit the `1/2` factor on the radical term; `varsigmaRE1Lb` uses the exact partial
  derivatives.
* In `P_{2.3}` (Eqs. `(37)`–`(39)`, `double0629.tex:878-908`), `R̃_D[n]` (concave in `z_h`) is
  replaced by its tangent upper bound `ς_{RD}^{ub}[n]` and `R̃_{E2}[n]` (convex in `z_{ER}`) is
  replaced by its tangent lower bound `ς_{RE2}^{lb}[n]`, relaxing rather than inner-approximating
  `P_{2.2}`; `IsFeasibleP2_3` records the paper formulation while `IsFeasibleP2_3Repaired` uses the
  convex inner-approximating inverse-distance surrogates `varsigmaRDLbInv` and `varsigmaRE2UbInv`.
* In Eq. `(40)` (`double0629.tex:933-935`), the straight-line initialization divides by `N + 1`
  instead of `N`, causing `q_E[N] ≠ q_F` and `z_E[N] ≠ H_F` whenever `q_F ≠ q_I` or `H_F ≠ H_I`;
  `initLinearQ` and `initLinearZ` divide by `N`.
-/

public section

open Filter Finset Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_07314

section PrivateHelpers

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

private theorem tildeDistSqED_pos (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    {zh : ℝ} (hzh : 0 < zh) : 0 < tildeDistSqED net qE zh := by rw [tildeDistSqED_apply]; positivity

private theorem tildeDistSqSE_pos (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    {zh : ℝ} (hzh : 0 < zh) : 0 < tildeDistSqSE net qE zh := by rw [tildeDistSqSE_apply]; positivity

private theorem tildeDistSqRE_pos (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    {zER : ℝ} (hzER : 0 < zER) : 0 < tildeDistSqRE net qE zER := by
  rw [tildeDistSqRE_apply]; positivity

private theorem convexOn_comp_add_left (c : ℝ) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) : ConvexOn ℝ (Set.Ioi (-c)) (fun x : ℝ ↦ f (c + x)) := by
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : c + (a • x + b • y) = a • (c + x) + b • (c + y) := by
    simp only [smul_eq_mul]; linear_combination -c * hab
  simpa only [hcomb] using hf.2 (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx]))
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hy])) ha hb hab

private theorem concaveOn_comp_add_left (c : ℝ) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) f) : ConcaveOn ℝ (Set.Ioi (-c)) (fun x : ℝ ↦ f (c + x)) :=
  neg_convexOn_iff.mp (convexOn_comp_add_left c hf.neg)

private theorem convexOn_Ioi_of_neg_sq (c : ℝ) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi (-c ^ 2)) f) : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
  hf.subset (fun _ hx ↦ lt_of_le_of_lt (neg_nonpos.mpr (sq_nonneg c)) hx) (convex_Ioi 0)

private theorem concaveOn_Ioi_of_neg_sq (c : ℝ) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ioi (-c ^ 2)) f) : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) f :=
  hf.subset (fun _ hx ↦ lt_of_le_of_lt (neg_nonpos.mpr (sq_nonneg c)) hx) (convex_Ioi 0)

end PrivateHelpers

section VerticalConvexityAndSurrogates

/-- Joint convexity of `(z_h, z_{ER}) ↦ R̃_{E1}(q_E, z_h, z_{ER})` on
`(-‖q_E - q_S‖², ∞) × (-‖q_E - q_R‖², ∞)`. -/
theorem convexOn_tildeRateE1 {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ (Set.Ioi (-(‖qE - net.qS‖ ^ 2)) ×ˢ Set.Ioi (-(‖qE - net.qR‖ ^ 2)))
      (fun z : ℝ × ℝ ↦ tildeRateE1 net qE z.1 z.2) := by
  refine ⟨(convex_Ioi _).prod (convex_Ioi _), fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hu1 : -(‖qE - net.qS‖ ^ 2) < u.1 := hu.1
  have hu2 : -(‖qE - net.qR‖ ^ 2) < u.2 := hu.2
  have hv1 : -(‖qE - net.qS‖ ^ 2) < v.1 := hv.1
  have hv2 : -(‖qE - net.qR‖ ^ 2) < v.2 := hv.2
  have hu' : (tildeDistSqSE net qE u.1, tildeDistSqRE net qE u.2) ∈
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨Set.mem_Ioi.mpr (by rw [tildeDistSqSE_apply]; linarith),
     Set.mem_Ioi.mpr (by rw [tildeDistSqRE_apply]; linarith)⟩
  have hv' : (tildeDistSqSE net qE v.1, tildeDistSqRE net qE v.2) ∈
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨Set.mem_Ioi.mpr (by rw [tildeDistSqSE_apply]; linarith),
     Set.mem_Ioi.mpr (by rw [tildeDistSqRE_apply]; linarith)⟩
  have h1 : tildeDistSqSE net qE (a * u.1 + b * v.1) =
      a * tildeDistSqSE net qE u.1 + b * tildeDistSqSE net qE v.1 := by
    simp only [tildeDistSqSE_apply]; linear_combination -(‖qE - net.qS‖ ^ 2) * hab
  have h2 : tildeDistSqRE net qE (a * u.2 + b * v.2) =
      a * tildeDistSqRE net qE u.2 + b * tildeDistSqRE net qE v.2 := by
    simp only [tildeDistSqRE_apply]; linear_combination -(‖qE - net.qR‖ ^ 2) * hab
  have hconv := (convexOn_hatRateE1 h).2 hu' hv' ha hb hab
  simp only [tildeRateE1_eq_hatRateE1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hconv ⊢
  rwa [h1, h2]

/-- Joint convexity of `(z_h, z_{ER}) ↦ R̃_{E1}(q_E, z_h, z_{ER})` on `(0, ∞) × (0, ∞)`. -/
theorem convexOn_tildeRateE1_Ioi {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun z : ℝ × ℝ ↦ tildeRateE1 net qE z.1 z.2) :=
  (convexOn_tildeRateE1 h qE).subset
    (fun _ hu ↦ ⟨lt_of_le_of_lt (neg_nonpos.mpr (sq_nonneg _)) hu.1,
      lt_of_le_of_lt (neg_nonpos.mpr (sq_nonneg _)) hu.2⟩)
    ((convex_Ioi 0).prod (convex_Ioi 0))

/-- Concavity of `z_h ↦ R̃_D(q_E, z_h, P_E)` on `(-‖q_E - q_D‖², ∞)` when `0 ≤ P_E`. -/
theorem concaveOn_tildeRateD {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {PE : ℝ} (hPE : 0 ≤ PE) :
    ConcaveOn ℝ (Set.Ioi (-(‖qE - net.qD‖ ^ 2))) (fun zh : ℝ ↦ tildeRateD net qE zh PE) := by
  simpa only [tildeRateD_eq_hatRateD, tildeDistSqED_apply] using
    concaveOn_comp_add_left (‖qE - net.qD‖ ^ 2) (concaveOn_hatRateD h hPE)

/-- Concavity of `z_h ↦ R̃_D(q_E, z_h, P_E)` on `(0, ∞)` when `0 ≤ P_E`. -/
theorem concaveOn_tildeRateD_Ioi {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {PE : ℝ} (hPE : 0 ≤ PE) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun zh : ℝ ↦ tildeRateD net qE zh PE) :=
  concaveOn_Ioi_of_neg_sq ‖qE - net.qD‖ (concaveOn_tildeRateD h qE hPE)

/-- Convexity of `z_{ER} ↦ R̃_{E2}(q_E, z_{ER})` on `(-‖q_E - q_R‖², ∞)`. -/
theorem convexOn_tildeRateE2 {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ (Set.Ioi (-(‖qE - net.qR‖ ^ 2))) (fun zER : ℝ ↦ tildeRateE2 net qE zER) := by
  simpa only [tildeRateE2_eq_hatRateE2, tildeDistSqRE_apply] using
    convexOn_comp_add_left (‖qE - net.qR‖ ^ 2) (convexOn_hatRateE2 h)

/-- Convexity of `z_{ER} ↦ R̃_{E2}(q_E, z_{ER})` on `(0, ∞)`. -/
theorem convexOn_tildeRateE2_Ioi {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun zER : ℝ ↦ tildeRateE2 net qE zER) :=
  convexOn_Ioi_of_neg_sq ‖qE - net.qR‖ (convexOn_tildeRateE2 h qE)

/-- First-order tangent lower bound `ς_{RE1}^{lb}` for `R̃_{E1}(q_E, z_h, z_{ER})` around
`(zh0, zER0)`, using the exact partial derivatives with respect to `z_h` (`B_4`) and `z_{ER}`
(`C_4`) including the `1/2` factor on the radical terms. -/
noncomputable def varsigmaRE1Lb (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zh0 zER0 zh zER : ℝ) : ℝ :=
  phiRE1Lb net (tildeDistSqSE net qE zh0) (tildeDistSqRE net qE zER0)
    (tildeDistSqSE net qE zh) (tildeDistSqRE net qE zER)

@[grind =]
theorem varsigmaRE1Lb_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zh0 zER0 zh zER : ℝ) :
    varsigmaRE1Lb net qE zh0 zER0 zh zER =
      let dSE0 := ‖qE - net.qS‖ ^ 2 + zh0
      let dRE0 := ‖qE - net.qR‖ ^ 2 + zER0
      let A4 := 1 + net.beta0 * relayAmpSq net / dRE0 + net.rhoS * net.beta0 / dSE0 +
        net.rhoS * net.beta0 ^ 2 * relayAmpSq net / (distSqSR net * dRE0) +
        net.rhoS * Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dSE0 * dRE0))
      let B4 := -net.beta0 * net.rhoS / dSE0 ^ 2 -
        (1 / 2 : ℝ) * net.rhoS *
          Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (distSqSR net * dRE0 * dSE0 ^ 3))
      let C4 := -net.beta0 * relayAmpSq net / dRE0 ^ 2 -
        net.beta0 ^ 2 * relayAmpSq net * net.rhoS / (distSqSR net * dRE0 ^ 2) -
        (1 / 2 : ℝ) * net.rhoS *
          Real.sqrt (4 * net.beta0 ^ 3 * relayAmpSq net / (dSE0 * distSqSR net * dRE0 ^ 3))
      Real.logb 2 A4 + (B4 / (Real.log 2 * A4)) * (zh - zh0) +
        (C4 / (Real.log 2 * A4)) * (zER - zER0) := by
  rw [varsigmaRE1Lb, phiRE1Lb_def, tildeDistSqSE_apply, tildeDistSqSE_apply,
    tildeDistSqRE_apply, tildeDistSqRE_apply]
  have h1 : (‖qE - net.qS‖ ^ 2 + zh) - (‖qE - net.qS‖ ^ 2 + zh0) = zh - zh0 := by ring
  have h2 : (‖qE - net.qR‖ ^ 2 + zER) - (‖qE - net.qR‖ ^ 2 + zER0) = zER - zER0 := by ring
  rw [h1, h2]
  ring

private theorem varsigmaRE1Lb_eq_phiRE1Lb (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zh0 zER0 zh zER : ℝ) :
    varsigmaRE1Lb net qE zh0 zER0 zh zER =
      phiRE1Lb net (tildeDistSqSE net qE zh0) (tildeDistSqRE net qE zER0)
        (tildeDistSqSE net qE zh) (tildeDistSqRE net qE zER) := rfl

/-- `varsigmaRE1Lb` minorizes `tildeRateE1` whenever the vertical-slack squared link distances are
strictly positive. -/
theorem varsigmaRE1Lb_le_tildeRateE1 {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zh0 zER0 zh zER : ℝ}
    (hzh0 : 0 < tildeDistSqSE net qE zh0) (hzER0 : 0 < tildeDistSqRE net qE zER0)
    (hzh : 0 < tildeDistSqSE net qE zh) (hzER : 0 < tildeDistSqRE net qE zER) :
    varsigmaRE1Lb net qE zh0 zER0 zh zER ≤ tildeRateE1 net qE zh zER := by
  rw [varsigmaRE1Lb_eq_phiRE1Lb, tildeRateE1_eq_hatRateE1]
  exact phiRE1Lb_le_hatRateE1 h hzh0 hzER0 hzh hzER

/-- `varsigmaRE1Lb` agrees with `tildeRateE1` at the expansion point `(zh0, zER0)`. -/
theorem varsigmaRE1Lb_self (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zh0 zER0 : ℝ) :
    varsigmaRE1Lb net qE zh0 zER0 zh0 zER0 = tildeRateE1 net qE zh0 zER0 := by
  rw [varsigmaRE1Lb_eq_phiRE1Lb, phiRE1Lb_self, tildeRateE1_eq_hatRateE1]

/-- First-order tangent lower bound `ς_H^{lb}(z_E^{(j)}, z_E) = (z_E^{(j)})^2 +`
`2 z_E^{(j)} (z_E - z_E^{(j)})` for `z_E^2`. -/
noncomputable def varsigmaHLb (zE0 zE : ℝ) : ℝ :=
  zE0 ^ 2 + 2 * zE0 * (zE - zE0)

@[grind =]
theorem varsigmaHLb_def (zE0 zE : ℝ) :
    varsigmaHLb zE0 zE = zE0 ^ 2 + 2 * zE0 * (zE - zE0) := by rfl

/-- `varsigmaHLb` minorizes `z_E^2` globally on `ℝ`. -/
theorem varsigmaHLb_le_sq (zE0 zE : ℝ) : varsigmaHLb zE0 zE ≤ zE ^ 2 := by
  rw [varsigmaHLb_def]; nlinarith [sq_nonneg (zE - zE0)]

/-- `varsigmaHLb` equals `z_E^{(j)2}` at the expansion point `zE0`. -/
theorem varsigmaHLb_self (zE0 : ℝ) : varsigmaHLb zE0 zE0 = zE0 ^ 2 := by
  rw [varsigmaHLb_def]; ring

/-- First-order tangent upper bound `ς_{RD}^{ub}` for `R̃_D(q_E, z_h, P_E)` around `zh0`. -/
noncomputable def varsigmaRDUb (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (PE zh0 zh : ℝ) : ℝ :=
  phiRDUb net PE (tildeDistSqED net qE zh0) (tildeDistSqED net qE zh)

@[grind =]
theorem varsigmaRDUb_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (PE zh0 zh : ℝ) :
    varsigmaRDUb net qE PE zh0 zh =
      let dED0 := ‖qE - net.qD‖ ^ 2 + zh0
      let A5 := 1 + (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) /
        ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dED0)
      let B5 :=
        (relayAmpSq net * gainSqSR net * gainSqRD net * net.PS * (PE * net.beta0 / dED0 ^ 2)) /
          ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * net.beta0 / dED0) ^ 2
      Real.logb 2 A5 + (B5 / (Real.log 2 * A5)) * (zh - zh0) := by
  rw [varsigmaRDUb, phiRDUb_def, tildeDistSqED_apply, tildeDistSqED_apply]
  have hsub : (‖qE - net.qD‖ ^ 2 + zh) - (‖qE - net.qD‖ ^ 2 + zh0) = zh - zh0 := by ring
  rw [hsub]

/-- `varsigmaRDUb` majorizes `tildeRateD` when `0 ≤ P_E` and `d̃_{ED}` is strictly positive. -/
theorem tildeRateD_le_varsigmaRDUb {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {PE zh0 zh : ℝ} (hPE : 0 ≤ PE)
    (hzh0 : 0 < tildeDistSqED net qE zh0) (hzh : 0 < tildeDistSqED net qE zh) :
    tildeRateD net qE zh PE ≤ varsigmaRDUb net qE PE zh0 zh := by
  rw [tildeRateD_eq_hatRateD, varsigmaRDUb]
  exact hatRateD_le_phiRDUb h hPE hzh0 hzh

/-- `varsigmaRDUb` equals `tildeRateD` at the expansion point `zh0`. -/
theorem varsigmaRDUb_self (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (PE zh0 : ℝ) :
    varsigmaRDUb net qE PE zh0 zh0 = tildeRateD net qE zh0 PE := by
  rw [varsigmaRDUb, phiRDUb_self, tildeRateD_eq_hatRateD]

/-- First-order tangent lower bound `ς_{RE2}^{lb}` for `R̃_{E2}(q_E, z_{ER})` around `zER0`. -/
noncomputable def varsigmaRE2Lb (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zER0 zER : ℝ) : ℝ :=
  phiRE2Lb net (tildeDistSqRE net qE zER0) (tildeDistSqRE net qE zER)

@[grind =]
theorem varsigmaRE2Lb_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zER0 zER : ℝ) :
    varsigmaRE2Lb net qE zER0 zER =
      let dRE0 := ‖qE - net.qR‖ ^ 2 + zER0
      let A6 := 1 + net.beta0 * relayAmpSq net / dRE0
      let B6 := -(net.beta0 * relayAmpSq net) / dRE0 ^ 2
      Real.logb 2 A6 + (B6 / (Real.log 2 * A6)) * (zER - zER0) := by
  rw [varsigmaRE2Lb, phiRE2Lb_def, tildeDistSqRE_apply, tildeDistSqRE_apply]
  have hsub : (‖qE - net.qR‖ ^ 2 + zER) - (‖qE - net.qR‖ ^ 2 + zER0) = zER - zER0 := by ring
  rw [hsub]

/-- `varsigmaRE2Lb` minorizes `tildeRateE2` when `d̃_{RE}` is strictly positive. -/
theorem varsigmaRE2Lb_le_tildeRateE2 {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zER0 zER : ℝ}
    (hzER0 : 0 < tildeDistSqRE net qE zER0) (hzER : 0 < tildeDistSqRE net qE zER) :
    varsigmaRE2Lb net qE zER0 zER ≤ tildeRateE2 net qE zER := by
  rw [varsigmaRE2Lb, tildeRateE2_eq_hatRateE2]
  exact phiRE2Lb_le_hatRateE2 h hzER0 hzER

/-- `varsigmaRE2Lb` equals `tildeRateE2` at the expansion point `zER0`. -/
theorem varsigmaRE2Lb_self (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zER0 : ℝ) :
    varsigmaRE2Lb net qE zER0 zER0 = tildeRateE2 net qE zER0 := by
  rw [varsigmaRE2Lb, phiRE2Lb_self, tildeRateE2_eq_hatRateE2]

/-- Inverse-distance convex minorant `ς_{RD}^{lb,inv}` for `R̃_D(q_E, z_h, P_E)` around `zh0`. -/
noncomputable def varsigmaRDLbInv (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (PE zh0 zh : ℝ) : ℝ :=
  phiRDLbInv net PE (tildeDistSqED net qE zh0) (tildeDistSqED net qE zh)

@[grind =]
theorem varsigmaRDLbInv_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (PE zh0 zh : ℝ) :
    varsigmaRDLbInv net qE PE zh0 zh =
      let dED0 := ‖qE - net.qD‖ ^ 2 + zh0
      let dED := ‖qE - net.qD‖ ^ 2 + zh
      let alpha := relayAmpSq net * gainSqSR net * gainSqRD net * net.PS
      let a := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq
      let beta := PE * net.beta0
      let A5 := 1 + alpha / (a + beta / dED0)
      let B5 := -(alpha * beta) / (a + beta / dED0) ^ 2
      Real.logb 2 A5 + (B5 / (Real.log 2 * A5)) * (dED⁻¹ - dED0⁻¹) := by
  rw [varsigmaRDLbInv, phiRDLbInv_def, tildeDistSqED_apply, tildeDistSqED_apply]

/-- `varsigmaRDLbInv` minorizes `tildeRateD` when `0 ≤ P_E` and `d̃_{ED}` is strictly positive. -/
theorem varsigmaRDLbInv_le_tildeRateD {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {PE zh0 zh : ℝ} (hPE : 0 ≤ PE)
    (hzh0 : 0 < tildeDistSqED net qE zh0) (hzh : 0 < tildeDistSqED net qE zh) :
    varsigmaRDLbInv net qE PE zh0 zh ≤ tildeRateD net qE zh PE := by
  rw [varsigmaRDLbInv, tildeRateD_eq_hatRateD]
  exact phiRDLbInv_le_hatRateD h hPE hzh0 hzh

/-- `varsigmaRDLbInv` equals `tildeRateD` at the expansion point `zh0`. -/
theorem varsigmaRDLbInv_self (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (PE zh0 : ℝ) :
    varsigmaRDLbInv net qE PE zh0 zh0 = tildeRateD net qE zh0 PE := by
  rw [varsigmaRDLbInv, phiRDLbInv_self, tildeRateD_eq_hatRateD]

/-- Inverse-distance convex majorant `ς_{RE2}^{ub,inv}` for `R̃_{E2}(q_E, z_{ER})` around `zER0`.
-/
noncomputable def varsigmaRE2UbInv (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zER0 zER : ℝ) : ℝ :=
  phiRE2UbInv net (tildeDistSqRE net qE zER0) (tildeDistSqRE net qE zER)

@[grind =]
theorem varsigmaRE2UbInv_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zER0 zER : ℝ) :
    varsigmaRE2UbInv net qE zER0 zER =
      let dRE0 := ‖qE - net.qR‖ ^ 2 + zER0
      let dRE := ‖qE - net.qR‖ ^ 2 + zER
      let c := net.beta0 * relayAmpSq net
      let A6 := 1 + c / dRE0
      Real.logb 2 A6 + (c / (Real.log 2 * A6)) * (dRE⁻¹ - dRE0⁻¹) := by
  rw [varsigmaRE2UbInv, phiRE2UbInv_def, tildeDistSqRE_apply, tildeDistSqRE_apply]

/-- `varsigmaRE2UbInv` majorizes `tildeRateE2` when `d̃_{RE}` is strictly positive. -/
theorem tildeRateE2_le_varsigmaRE2UbInv {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zER0 zER : ℝ}
    (hzER0 : 0 < tildeDistSqRE net qE zER0) (hzER : 0 < tildeDistSqRE net qE zER) :
    tildeRateE2 net qE zER ≤ varsigmaRE2UbInv net qE zER0 zER := by
  rw [tildeRateE2_eq_hatRateE2, varsigmaRE2UbInv]
  exact hatRateE2_le_phiRE2UbInv h hzER0 hzER

/-- `varsigmaRE2UbInv` equals `tildeRateE2` at the expansion point `zER0`. -/
theorem varsigmaRE2UbInv_self (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zER0 : ℝ) :
    varsigmaRE2UbInv net qE zER0 zER0 = tildeRateE2 net qE zER0 := by
  rw [varsigmaRE2UbInv, phiRE2UbInv_self, tildeRateE2_eq_hatRateE2]

/-- Convexity of `z_h ↦ -varsigmaRDLbInv net qE P_E zh0 z_h` on `(-‖q_E - q_D‖², ∞)` when
`0 ≤ P_E` and `0 < d̃_{ED}(q_E, zh0)`. -/
theorem convexOn_neg_varsigmaRDLbInv {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {PE zh0 : ℝ} (hPE : 0 ≤ PE)
    (hzh0 : 0 < tildeDistSqED net qE zh0) :
    ConvexOn ℝ (Set.Ioi (-(‖qE - net.qD‖ ^ 2)))
      (fun zh : ℝ ↦ -varsigmaRDLbInv net qE PE zh0 zh) := by
  simpa only [varsigmaRDLbInv, tildeDistSqED_apply] using
    convexOn_comp_add_left (‖qE - net.qD‖ ^ 2) (convexOn_neg_phiRDLbInv h hPE hzh0)

/-- Convexity of `z_h ↦ -varsigmaRDLbInv net qE P_E zh0 z_h` on `(0, ∞)` when `0 ≤ P_E` and
`0 < zh0`. -/
theorem convexOn_neg_varsigmaRDLbInv_Ioi {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {PE zh0 : ℝ} (hPE : 0 ≤ PE) (hzh0 : 0 < zh0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun zh : ℝ ↦ -varsigmaRDLbInv net qE PE zh0 zh) :=
  convexOn_Ioi_of_neg_sq ‖qE - net.qD‖
    (convexOn_neg_varsigmaRDLbInv h qE hPE (tildeDistSqED_pos net qE hzh0))

/-- Convexity of `z_{ER} ↦ varsigmaRE2UbInv net qE zER0 z_{ER}` on `(-‖q_E - q_R‖², ∞)` when
`0 < d̃_{RE}(q_E, zER0)`. -/
theorem convexOn_varsigmaRE2UbInv {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zER0 : ℝ} (hzER0 : 0 < tildeDistSqRE net qE zER0) :
    ConvexOn ℝ (Set.Ioi (-(‖qE - net.qR‖ ^ 2)))
      (fun zER : ℝ ↦ varsigmaRE2UbInv net qE zER0 zER) := by
  simpa only [varsigmaRE2UbInv, tildeDistSqRE_apply] using
    convexOn_comp_add_left (‖qE - net.qR‖ ^ 2) (convexOn_phiRE2UbInv h hzER0)

/-- Convexity of `z_{ER} ↦ varsigmaRE2UbInv net qE zER0 z_{ER}` on `(0, ∞)` when `0 < zER0`. -/
theorem convexOn_varsigmaRE2UbInv_Ioi {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zER0 : ℝ} (hzER0 : 0 < zER0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun zER : ℝ ↦ varsigmaRE2UbInv net qE zER0 zER) :=
  convexOn_Ioi_of_neg_sq ‖qE - net.qR‖
    (convexOn_varsigmaRE2UbInv h qE (tildeDistSqRE_pos net qE hzER0))

/-- Feasibility predicate for the convexified vertical trajectory subproblem `P_{2.3}` using the
paper's tangent surrogates. -/
structure IsFeasibleP2_3 (net : RelayNetwork) (traj : SlackTrajectory3D net.N)
    (zE0 zh0 zER0 : Fin (net.N + 1) → ℝ) : Prop where
  /-- Tangent upper-bound constraint `S_4[n] ≤ ς_{RD}^{ub}[n]`. -/
  S4_le_varsigmaRDUb : ∀ n : Fin (net.N + 1),
    traj.S4 n ≤ varsigmaRDUb net (traj.plan3.plan2.qE n) (traj.plan3.plan2.PE n) (zh0 n) (traj.zh n)
  /-- Tangent lower-bound constraint `S_5[n] ≤ ς_{RE1}^{lb}[n]`. -/
  S5_le_varsigmaRE1Lb : ∀ n : Fin (net.N + 1),
    traj.S5 n ≤ varsigmaRE1Lb net (traj.plan3.plan2.qE n) (zh0 n) (zER0 n) (traj.zh n) (traj.zER n)
  /-- Tangent lower-bound constraint `ς_{RE2}^{lb}[n] ≤ S_6[n]`. -/
  varsigmaRE2Lb_le_S6 : ∀ n : Fin (net.N + 1),
    varsigmaRE2Lb net (traj.plan3.plan2.qE n) (zER0 n) (traj.zER n) ≤ traj.S6 n
  /-- Difference-of-convex eavesdropping coupling `S_4[n] ≤ S_5[n] - S_6[n]`. -/
  S4_le_S5_sub_S6 : ∀ n : Fin (net.N + 1), traj.S4 n ≤ traj.S5 n - traj.S6 n
  /-- Linearized altitude-squared lower slack `z_h[n] ≤ ς_H^{lb}[n]`. -/
  zh_le_varsigmaHLb : ∀ n : Fin (net.N + 1), traj.zh n ≤ varsigmaHLb (zE0 n) (traj.plan3.zE n)
  /-- Relative-height-squared upper slack `(z_E[n] - z_R)^2 ≤ z_{ER}[n]`. -/
  zER_ge_sub_sq : ∀ n : Fin (net.N + 1), (traj.plan3.zE n - net.zR) ^ 2 ≤ traj.zER n
  /-- Strict positivity of the altitude-squared slack `z_h[n] > 0`. -/
  zh_pos : ∀ n : Fin (net.N + 1), 0 < traj.zh n
  /-- Vertical trajectory, velocity, and acceleration kinematics. -/
  verKinematics : HasVerticalKinematics net traj.plan3
  /-- Average vertical propulsion power budget over slots `1, ..., N`. -/
  verPower : avgVerPower net traj.plan3.vZ ≤ net.PverAve

/-- Feasibility predicate for the repaired convex inner-approximating vertical trajectory SCA
subproblem using inverse-distance convex surrogates `varsigmaRDLbInv` and `varsigmaRE2UbInv`. -/
structure IsFeasibleP2_3Repaired (net : RelayNetwork) (traj : SlackTrajectory3D net.N)
    (zE0 zh0 zER0 : Fin (net.N + 1) → ℝ) : Prop where
  /-- Convex minorant constraint `S_4[n] ≤ ς_{RD}^{lb,inv}[n]`. -/
  S4_le_varsigmaRDLbInv : ∀ n : Fin (net.N + 1),
    traj.S4 n ≤ varsigmaRDLbInv net (traj.plan3.plan2.qE n) (traj.plan3.plan2.PE n)
      (zh0 n) (traj.zh n)
  /-- Tangent lower-bound constraint `S_5[n] ≤ ς_{RE1}^{lb}[n]`. -/
  S5_le_varsigmaRE1Lb : ∀ n : Fin (net.N + 1),
    traj.S5 n ≤ varsigmaRE1Lb net (traj.plan3.plan2.qE n) (zh0 n) (zER0 n) (traj.zh n) (traj.zER n)
  /-- Convex majorant constraint `ς_{RE2}^{ub,inv}[n] ≤ S_6[n]`. -/
  varsigmaRE2UbInv_le_S6 : ∀ n : Fin (net.N + 1),
    varsigmaRE2UbInv net (traj.plan3.plan2.qE n) (zER0 n) (traj.zER n) ≤ traj.S6 n
  /-- Difference-of-convex eavesdropping coupling `S_4[n] ≤ S_5[n] - S_6[n]`. -/
  S4_le_S5_sub_S6 : ∀ n : Fin (net.N + 1), traj.S4 n ≤ traj.S5 n - traj.S6 n
  /-- Linearized altitude-squared lower slack `z_h[n] ≤ ς_H^{lb}[n]`. -/
  zh_le_varsigmaHLb : ∀ n : Fin (net.N + 1), traj.zh n ≤ varsigmaHLb (zE0 n) (traj.plan3.zE n)
  /-- Relative-height-squared upper slack `(z_E[n] - z_R)^2 ≤ z_{ER}[n]`. -/
  zER_ge_sub_sq : ∀ n : Fin (net.N + 1), (traj.plan3.zE n - net.zR) ^ 2 ≤ traj.zER n
  /-- Strict positivity of the altitude-squared slack `z_h[n] > 0`. -/
  zh_pos : ∀ n : Fin (net.N + 1), 0 < traj.zh n
  /-- Vertical trajectory, velocity, and acceleration kinematics. -/
  verKinematics : HasVerticalKinematics net traj.plan3
  /-- Average vertical propulsion power budget over slots `1, ..., N`. -/
  verPower : avgVerPower net traj.plan3.vZ ≤ net.PverAve

/-- Inner-approximation soundness for the repaired vertical SCA subproblem: every point feasible
for `IsFeasibleP2_3Repaired` is feasible for `IsFeasibleP2_2`. -/
theorem isFeasibleP2_3Repaired_to_P2_2 {net : RelayNetwork} (h : net.IsWellFormed)
    {traj : SlackTrajectory3D net.N} {zE0 zh0 zER0 : Fin (net.N + 1) → ℝ}
    (hPE : ∀ n : Fin (net.N + 1), 0 ≤ traj.plan3.plan2.PE n)
    (hzh0 : ∀ n : Fin (net.N + 1), 0 < zh0 n) (hzER0 : ∀ n : Fin (net.N + 1), 0 < zER0 n)
    (hfeas : IsFeasibleP2_3Repaired net traj zE0 zh0 zER0) :
    IsFeasibleP2_2 net traj := by
  have hzER_pos : ∀ n : Fin (net.N + 1), 0 < traj.zER n := fun n ↦
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (hfeas.verKinematics.zE_ne_zR h n))).trans_le
      (hfeas.zER_ge_sub_sq n)
  refine ⟨?_, ?_, ?_, hfeas.S4_le_S5_sub_S6, ?_, hfeas.zER_ge_sub_sq, hfeas.zh_pos,
    hfeas.verKinematics, hfeas.verPower⟩
  · exact fun n ↦ (hfeas.S4_le_varsigmaRDLbInv n).trans
      (varsigmaRDLbInv_le_tildeRateD h (traj.plan3.plan2.qE n) (hPE n)
        (tildeDistSqED_pos net (traj.plan3.plan2.qE n) (hzh0 n))
        (tildeDistSqED_pos net (traj.plan3.plan2.qE n) (hfeas.zh_pos n)))
  · exact fun n ↦ (hfeas.S5_le_varsigmaRE1Lb n).trans
      (varsigmaRE1Lb_le_tildeRateE1 h (traj.plan3.plan2.qE n)
        (tildeDistSqSE_pos net (traj.plan3.plan2.qE n) (hzh0 n))
        (tildeDistSqRE_pos net (traj.plan3.plan2.qE n) (hzER0 n))
        (tildeDistSqSE_pos net (traj.plan3.plan2.qE n) (hfeas.zh_pos n))
        (tildeDistSqRE_pos net (traj.plan3.plan2.qE n) (hzER_pos n)))
  · exact fun n ↦ (tildeRateE2_le_varsigmaRE2UbInv h (traj.plan3.plan2.qE n)
      (tildeDistSqRE_pos net (traj.plan3.plan2.qE n) (hzER0 n))
      (tildeDistSqRE_pos net (traj.plan3.plan2.qE n) (hzER_pos n))).trans
      (hfeas.varsigmaRE2UbInv_le_S6 n)
  · exact fun n ↦ (hfeas.zh_le_varsigmaHLb n).trans (varsigmaHLb_le_sq (zE0 n) (traj.plan3.zE n))

/-- Self-tightness of the repaired vertical SCA subproblem: any feasible point of `IsFeasibleP2_2`
is feasible for `IsFeasibleP2_3Repaired` when expanded around itself. -/
theorem isFeasibleP2_2_to_P2_3Repaired_self {net : RelayNetwork}
    {traj : SlackTrajectory3D net.N} (hfeas : IsFeasibleP2_2 net traj) :
    IsFeasibleP2_3Repaired net traj traj.plan3.zE traj.zh traj.zER := by
  refine ⟨?_, ?_, ?_, hfeas.S4_le_S5_sub_S6, ?_, hfeas.zER_ge_sub_sq, hfeas.zh_pos,
    hfeas.verKinematics, hfeas.verPower⟩
  · intro n; rw [varsigmaRDLbInv_self]; exact hfeas.S4_le_tildeRateD n
  · intro n; rw [varsigmaRE1Lb_self]; exact hfeas.S5_le_tildeRateE1 n
  · intro n; rw [varsigmaRE2UbInv_self]; exact hfeas.tildeRateE2_le_S6 n
  · intro n; rw [varsigmaHLb_self]; exact hfeas.zh_le_zE_sq n

end VerticalConvexityAndSurrogates

section TrajectoryInitialization

/-- Repaired straight-line horizontal trajectory initialization
`q_E[n] = q_I + (n / N) (q_F - q_I)` for `n = 0, ..., N` (with denominator `N` rather than
`N + 1` so that `q_E[N] = q_F`). -/
noncomputable def initLinearQ (net : RelayNetwork) (n : Fin (net.N + 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  net.qI + ((n : ℝ) / (net.N : ℝ)) • (net.qF - net.qI)

theorem initLinearQ_def (net : RelayNetwork) (n : Fin (net.N + 1)) :
    initLinearQ net n = net.qI + ((n : ℝ) / (net.N : ℝ)) • (net.qF - net.qI) := by rfl

@[simp, grind =]
theorem initLinearQ_apply (net : RelayNetwork) (n : Fin (net.N + 1)) :
    initLinearQ net n = net.qI + ((n : ℝ) / (net.N : ℝ)) • (net.qF - net.qI) := by rfl

/-- Initial horizontal position identity `initLinearQ net 0 = q_I`. -/
theorem initLinearQ_zero (net : RelayNetwork) : initLinearQ net 0 = net.qI := by
  simp [initLinearQ_apply]

/-- Final horizontal position identity `initLinearQ net (Fin.last N) = q_F` for `0 < N`. -/
theorem initLinearQ_last {net : RelayNetwork} (hN : 0 < net.N) :
    initLinearQ net (Fin.last net.N) = net.qF := by
  have hN0 : (net.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [initLinearQ_apply, div_self hN0]

/-- Repaired straight-line vertical altitude initialization
`z_E[n] = H_I + (n / N) (H_F - H_I)` for `n = 0, ..., N` (with denominator `N` rather than
`N + 1` so that `z_E[N] = H_F`). -/
noncomputable def initLinearZ (net : RelayNetwork) (n : Fin (net.N + 1)) : ℝ :=
  net.HI + ((n : ℝ) / (net.N : ℝ)) * (net.HF - net.HI)

theorem initLinearZ_def (net : RelayNetwork) (n : Fin (net.N + 1)) :
    initLinearZ net n = net.HI + ((n : ℝ) / (net.N : ℝ)) * (net.HF - net.HI) := by rfl

@[simp, grind =]
theorem initLinearZ_apply (net : RelayNetwork) (n : Fin (net.N + 1)) :
    initLinearZ net n = net.HI + ((n : ℝ) / (net.N : ℝ)) * (net.HF - net.HI) := by rfl

/-- Initial altitude identity `initLinearZ net 0 = H_I`. -/
theorem initLinearZ_zero (net : RelayNetwork) : initLinearZ net 0 = net.HI := by
  simp [initLinearZ_apply]

/-- Final altitude identity `initLinearZ net (Fin.last N) = H_F` for `0 < N`. -/
theorem initLinearZ_last {net : RelayNetwork} (hN : 0 < net.N) :
    initLinearZ net (Fin.last net.N) = net.HF := by
  have hN0 : (net.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [initLinearZ_apply, div_self hN0]

private theorem slotRatio_mem_Icc (N : ℕ) (n : Fin (N + 1)) :
    0 ≤ (n : ℝ) / (N : ℝ) ∧ (n : ℝ) / (N : ℝ) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Fin.eq_zero n]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.isLt)) (Nat.cast_nonneg N)

/-- Lower altitude box bound `H_min ≤ initLinearZ net n` whenever `H_min ≤ H_I` and `H_min ≤ H_F`.
-/
theorem initLinearZ_ge_Hmin (net : RelayNetwork)
    (hHI : net.Hmin ≤ net.HI) (hHF : net.Hmin ≤ net.HF) (n : Fin (net.N + 1)) :
    net.Hmin ≤ initLinearZ net n := by
  obtain ⟨ht0, ht1⟩ := slotRatio_mem_Icc net.N n
  set t : ℝ := (n : ℝ) / (net.N : ℝ)
  have h1 : (1 - t) * net.Hmin ≤ (1 - t) * net.HI :=
    mul_le_mul_of_nonneg_left hHI (sub_nonneg.mpr ht1)
  have h2 : t * net.Hmin ≤ t * net.HF := mul_le_mul_of_nonneg_left hHF ht0
  rw [initLinearZ_apply]; linarith

/-- Upper altitude box bound `initLinearZ net n ≤ H_max` whenever `H_I ≤ H_max` and `H_F ≤ H_max`.
-/
theorem initLinearZ_le_Hmax (net : RelayNetwork)
    (hHI : net.HI ≤ net.Hmax) (hHF : net.HF ≤ net.Hmax) (n : Fin (net.N + 1)) :
    initLinearZ net n ≤ net.Hmax := by
  obtain ⟨ht0, ht1⟩ := slotRatio_mem_Icc net.N n
  set t : ℝ := (n : ℝ) / (net.N : ℝ)
  have h1 : (1 - t) * net.HI ≤ (1 - t) * net.Hmax :=
    mul_le_mul_of_nonneg_left hHI (sub_nonneg.mpr ht1)
  have h2 : t * net.HF ≤ t * net.Hmax := mul_le_mul_of_nonneg_left hHF ht0
  rw [initLinearZ_apply]; linarith

/-- Uniform-velocity straight-line 2D flight plan initialization with jamming schedule `PE`. -/
@[expose] noncomputable def initFlightPlan2D (net : RelayNetwork)
    (PE : Fin (net.N + 1) → ℝ := fun _ ↦ 0) : FlightPlan2D net.N where
  qE := initLinearQ net; vXY := fun _ ↦ (1 / net.T) • (net.qF - net.qI); aXY := fun _ ↦ 0; PE := PE

/-- Uniform-velocity straight-line 3D flight plan initialization with jamming schedule `PE`. -/
@[expose] noncomputable def initFlightPlan3D (net : RelayNetwork)
    (PE : Fin (net.N + 1) → ℝ := fun _ ↦ 0) : FlightPlan3D net.N where
  plan2 := initFlightPlan2D net PE; zE := initLinearZ net
  vZ := fun _ ↦ (net.HF - net.HI) / net.T; aZ := fun _ ↦ 0

/-- The straight-line 2D flight plan initialization satisfies all horizontal kinematic constraints
whenever `‖q_F - q_I‖ ≤ v_{xy}^{max} T`. -/
theorem hasHorizontalKinematics_initFlightPlan2D {net : RelayNetwork} (h : net.IsWellFormed)
    (PE : Fin (net.N + 1) → ℝ := fun _ ↦ 0)
    (hv : ‖net.qF - net.qI‖ ≤ net.vMaxXY * net.T) :
    HasHorizontalKinematics net (initFlightPlan2D net PE) := by
  refine ⟨initLinearQ_zero net, initLinearQ_last h.N_pos, ?_, rfl, ?_, ?_, ?_⟩
  · intro n
    dsimp only [initFlightPlan2D, initLinearQ]
    rw [RelayNetwork.dt_def, smul_zero, add_zero, smul_smul, add_assoc, ← add_smul]
    congr 2
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    have hN : (net.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.N_pos.ne'
    have hT : net.T ≠ 0 := h.T_pos.ne'
    field_simp
  · intro n; simp [initFlightPlan2D]
  · intro n
    dsimp only [initFlightPlan2D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr h.T_pos),
      one_div_mul_eq_div, div_le_iff₀ h.T_pos]
    exact hv
  · intro n; simp [initFlightPlan2D, h.aMaxXY_nonneg]

/-- The straight-line 3D flight plan initialization satisfies all vertical kinematic constraints
whenever `H_I, H_F ∈ [H_min, H_max]` and `|H_F - H_I| ≤ v_z^{max} T`. -/
theorem hasVerticalKinematics_initFlightPlan3D {net : RelayNetwork} (h : net.IsWellFormed)
    (PE : Fin (net.N + 1) → ℝ := fun _ ↦ 0)
    (hHI_min : net.Hmin ≤ net.HI) (hHI_max : net.HI ≤ net.Hmax)
    (hHF_min : net.Hmin ≤ net.HF) (hHF_max : net.HF ≤ net.Hmax)
    (hv : |net.HF - net.HI| ≤ net.vMaxZ * net.T) :
    HasVerticalKinematics net (initFlightPlan3D net PE) := by
  refine ⟨initLinearZ_zero net, initLinearZ_last h.N_pos, ?_,
    initLinearZ_ge_Hmin net hHI_min hHF_min, initLinearZ_le_Hmax net hHI_max hHF_max,
    ?_, rfl, ?_, ?_⟩
  · intro n
    dsimp only [initFlightPlan3D, initLinearZ]
    rw [RelayNetwork.dt_def]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    have hN : (net.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.N_pos.ne'
    have hT : net.T ≠ 0 := h.T_pos.ne'
    field_simp; ring
  · intro n; dsimp only [initFlightPlan3D]; ring
  · intro n
    dsimp only [initFlightPlan3D]
    rw [abs_div, abs_of_pos h.T_pos, div_le_iff₀ h.T_pos]
    exact hv
  · intro n; simp [initFlightPlan3D, h.aMaxZ_nonneg]

/-- Average vertical propulsion power of the uniform-velocity straight-line 3D initialization. -/
theorem avgVerPower_initFlightPlan3D {net : RelayNetwork} (h : net.IsWellFormed)
    (PE : Fin (net.N + 1) → ℝ := fun _ ↦ 0) :
    avgVerPower net (initFlightPlan3D net PE).vZ = net.W * |(net.HF - net.HI) / net.T| := by
  rw [avgVerPower_eq_sum_mul]
  simp only [initFlightPlan3D, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN : (net.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.N_pos.ne'
  field_simp

end TrajectoryInitialization

end Papers.arxiv_2407_07314
