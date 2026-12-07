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

import PaperLib.Analysis.Convex.Posynomial

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jamming Power Optimization Subproblem (`P_{1.2}` and `P_{1.2a}`)

This module formalizes Section IV-B (`Subproblem 2: Optimizing Jamming Power`) of
`arXiv:2407.07314v1`. Given a fixed UAV flight trajectory `(q_E[n], z_E[n])`, the aerial
proactive eavesdropper optimizes its artificial-noise (AN) jamming power schedule
`P_E[n] ∈ [0, P_E^max]` to maximize the average eavesdropping rate (AER) `Θ` subject to the
per-slot successful eavesdropping requirement `R_D[n] ≤ R_E[n]`.

## Main declarations

* `Papers.arxiv_2407_07314.IsFeasibleP1_2`, `Papers.arxiv_2407_07314.isFeasibleP1_2_def`,
  `Papers.arxiv_2407_07314.rateD_le_rateE_iff_snrD_le_snrE`,
  `Papers.arxiv_2407_07314.rateD_antitone_power`,
  `Papers.arxiv_2407_07314.isFeasibleP1_2_upward_power`,
  `Papers.arxiv_2407_07314.exists_isFeasibleP1_2_iff_PEmax`:
  feasibility predicate for Subproblem `P_{1.2}`, SNR characterization, antitonicity of `R_D` in
  jamming power, and upward feasibility closure in `P_E`.
* `Papers.arxiv_2407_07314.convexOn_rateD_power`, `Papers.arxiv_2407_07314.phiDLb`,
  `Papers.arxiv_2407_07314.phiDLb_def`, `Papers.arxiv_2407_07314.phiDLb_apply`,
  `Papers.arxiv_2407_07314.phiDLb_le_rateD`, `Papers.arxiv_2407_07314.phiDLb_self`,
  `Papers.arxiv_2407_07314.concaveOn_phiDLb`:
  convexity of `P_E ↦ R_D(q_E, z_E, P_E)` on `[0, ∞)` and its first-order Taylor tangent lower
  bound `φ_D^{lb}[n]`.
* `Papers.arxiv_2407_07314.rateD1`, `Papers.arxiv_2407_07314.rateD2`,
  `Papers.arxiv_2407_07314.rateD_eq_sub`, `Papers.arxiv_2407_07314.concaveOn_rateD1`,
  `Papers.arxiv_2407_07314.concaveOn_rateD2`, `Papers.arxiv_2407_07314.phiD1Ub`,
  `Papers.arxiv_2407_07314.rateD1_le_phiD1Ub`, `Papers.arxiv_2407_07314.phiD1Ub_self`,
  `Papers.arxiv_2407_07314.convexOn_subproblem2_lhs`:
  difference-of-concave (DC) decomposition `R_D = R_{D1} - R_{D2}`, concavity of both components,
  first-order tangent upper bound `φ_{D1}^{ub}[n]`, and convexity of the surrogate constraint
  left-hand side `φ_{D1}^{ub}[n] - R_{D2}[n]`.
* `Papers.arxiv_2407_07314.avgRateDLb`, `Papers.arxiv_2407_07314.IsFeasibleP1_2a`,
  `Papers.arxiv_2407_07314.convex_feasibleSetP1_2a`,
  `Papers.arxiv_2407_07314.isFeasibleP1_2a_to_P1_2`,
  `Papers.arxiv_2407_07314.isFeasibleP1_2_to_P1_2a_self`,
  `Papers.arxiv_2407_07314.avgEavesdropRate_mono_P1_2a`,
  `Papers.arxiv_2407_07314.rateD_le_upper`, `Papers.arxiv_2407_07314.avgEavesdropRate_le_upper`,
  `Papers.arxiv_2407_07314.avgEavesdropRate_monotone_of_sca`,
  `Papers.arxiv_2407_07314.avgEavesdropRate_tendsto_of_sca`:
  convexified subproblem `P_{1.2a}`, convexity of its feasible set, inner-approximation
  soundness, expansion-point tightness, monotone ascent, global rate upper bound, and convergence
  of successive convex approximation (SCA) iterations.
* `Papers.arxiv_2407_07314.benchmarkPowerNetwork`,
  `Papers.arxiv_2407_07314.benchmarkPowerNetwork_wellFormed`,
  `Papers.arxiv_2407_07314.benchmarkPowerNetwork_not_feasible_zero`,
  `Papers.arxiv_2407_07314.benchmarkPowerNetwork_feasible_pos`:
  non-degenerate benchmark network witnessing that positive jamming power is necessary and
  sufficient for feasible proactive eavesdropping.

## Source correspondence

Read against `double0629.tex` (`arXiv:2407.07314v1`, Section IV-B):

* Problem `(\mathcal{P}_{1.2})` (Eqs. `(27a)`–`(27b)`):
  `IsFeasibleP1_2`, `rateD_antitone_power`, `isFeasibleP1_2_upward_power`.
* Eq. `(28)`: `convexOn_rateD_power`, `phiDLb`, `phiDLb_le_rateD`, `phiDLb_self`.
* Eqs. `(29)`–`(30)`: `rateD1`, `rateD2`, `rateD_eq_sub`,
  `concaveOn_rateD1`, `concaveOn_rateD2`, `phiD1Ub`, `rateD1_le_phiD1Ub`, `phiD1Ub_self`,
  `convexOn_subproblem2_lhs`.
* Problem `(\mathcal{P}_{1.2a})` (Eqs. `(31a)`–`(31b)`): `avgRateDLb`,
  `IsFeasibleP1_2a`, `convex_feasibleSetP1_2a`, `isFeasibleP1_2a_to_P1_2`,
  `isFeasibleP1_2_to_P1_2a_self`, `avgEavesdropRate_mono_P1_2a`, `avgEavesdropRate_le_upper`,
  `avgEavesdropRate_monotone_of_sca`, `avgEavesdropRate_tendsto_of_sca`.

## Formalization Notes

None in Section IV-B.
-/

public section

namespace Papers.arxiv_2407_07314

section PrivateHelpers

private theorem snrD_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) :
    snrD net qE zE PE = (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE) := rfl

private theorem snrE_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    snrE net qE zE =
      (net.PS * (gainSE net qE zE + relayAmp net * gainSR net * gainRE net qE zE) ^ 2) /
        ((1 + relayAmpSq net * gainSqRE net qE zE) * net.sigmaSq) := rfl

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

private theorem gainSqSE_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    gainSqSE net qE zE = net.beta0 / distSqSE net qE zE := rfl

private theorem gainSqSR_eq (net : RelayNetwork) : gainSqSR net = net.beta0 / distSqSR net := rfl

private theorem gainSqRE_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    gainSqRE net qE zE = net.beta0 / distSqRE net qE zE := rfl

private theorem gainSqRD_eq (net : RelayNetwork) : gainSqRD net = net.beta0 / distSqRD net := rfl

private theorem gainSqED_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    gainSqED net qE zE = net.beta0 / distSqED net qE zE := rfl

private theorem gainSE_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    gainSE net qE zE = Real.sqrt (gainSqSE net qE zE) := rfl

private theorem gainSR_eq (net : RelayNetwork) : gainSR net = Real.sqrt (gainSqSR net) := rfl

private theorem gainRE_eq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    gainRE net qE zE = Real.sqrt (gainSqRE net qE zE) := rfl

private theorem relayAmpSq_eq (net : RelayNetwork) :
    relayAmpSq net = net.PR / (net.sigmaSq + net.PS * gainSqSR net) := rfl

private theorem relayAmp_eq (net : RelayNetwork) :
    relayAmp net = Real.sqrt (relayAmpSq net) := rfl

private theorem snrD_num_pos {net : RelayNetwork} (h : net.IsWellFormed) :
    0 < net.PS * relayAmpSq net * gainSqSR net * gainSqRD net :=
  mul_pos (mul_pos (mul_pos h.PS_pos (relayAmpSq_pos h)) (gainSqSR_pos h)) (gainSqRD_pos h)

private theorem snrD_baseDen_pos {net : RelayNetwork} (h : net.IsWellFormed) :
    0 < (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq :=
  mul_pos (add_pos zero_lt_one (mul_pos (relayAmpSq_pos h) (gainSqRD_pos h))) h.sigmaSq_pos

private theorem gainSqED_nonneg {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : 0 ≤ gainSqED net qE zE := by
  rw [gainSqED_eq, distSqED_eq]
  exact div_nonneg h.beta0_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma logb2_le_logb2_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.logb 2 x ≤ Real.logb 2 y ↔ x ≤ y := by
  rw [Real.logb, Real.logb, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num)),
    Real.log_le_log_iff hx hy]

private lemma convexOn_affine (s : Set ℝ) (hs : Convex ℝ s) (c m : ℝ) :
    ConvexOn ℝ s (fun x : ℝ ↦ c + m * x) := by
  refine ⟨hs, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination -c * hab)

end PrivateHelpers

section Subproblem1_2

/-- Feasibility predicate for the jamming power optimization subproblem: in every discrete time
slot `n`, the destination rate `R_D[n]` does not exceed the eavesdropping rate `R_E[n]`
(successful eavesdropping), and the artificial-noise jamming power `P_E[n]` satisfies
`0 ≤ P_E[n] ≤ P_E^max`. -/
def IsFeasibleP1_2 (net : RelayNetwork) (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2))
    (zE PE : Fin (net.N + 1) → ℝ) : Prop :=
  ∀ n : Fin (net.N + 1),
    rateD net (qE n) (zE n) (PE n) ≤ rateE net (qE n) (zE n) ∧ 0 ≤ PE n ∧ PE n ≤ net.PEmax

/-- Definitional characterization of `IsFeasibleP1_2`. -/
@[grind =]
theorem isFeasibleP1_2_def (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE PE : Fin (net.N + 1) → ℝ) :
    IsFeasibleP1_2 net qE zE PE ↔ ∀ n : Fin (net.N + 1),
      rateD net (qE n) (zE n) (PE n) ≤ rateE net (qE n) (zE n) ∧
        0 ≤ PE n ∧ PE n ≤ net.PEmax := by rfl

namespace IsFeasibleP1_2

/-- Successful eavesdropping constraint `R_D[n] ≤ R_E[n]` extracted from `IsFeasibleP1_2`. -/
theorem rateD_le_rateE {net : RelayNetwork} {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)}
    {zE PE : Fin (net.N + 1) → ℝ} (hfeas : IsFeasibleP1_2 net qE zE PE) (n : Fin (net.N + 1)) :
    rateD net (qE n) (zE n) (PE n) ≤ rateE net (qE n) (zE n) := (hfeas n).1

/-- Nonnegativity of jamming power `0 ≤ P_E[n]` extracted from `IsFeasibleP1_2`. -/
theorem PE_nonneg {net : RelayNetwork} {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)}
    {zE PE : Fin (net.N + 1) → ℝ} (hfeas : IsFeasibleP1_2 net qE zE PE) (n : Fin (net.N + 1)) :
    0 ≤ PE n := (hfeas n).2.1

/-- Peak jamming power bound `P_E[n] ≤ P_E^max` extracted from `IsFeasibleP1_2`. -/
theorem PE_le_PEmax {net : RelayNetwork} {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)}
    {zE PE : Fin (net.N + 1) → ℝ} (hfeas : IsFeasibleP1_2 net qE zE PE) (n : Fin (net.N + 1)) :
    PE n ≤ net.PEmax := (hfeas n).2.2

/-- On any schedule feasible for `P_{1.2}`, `avgEavesdropRate` coincides with the time average of
the piecewise eavesdropping rate `eavesdropRate`. -/
theorem avgEavesdropRate_eq {net : RelayNetwork} {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)}
    {zE PE : Fin (net.N + 1) → ℝ} (hfeas : IsFeasibleP1_2 net qE zE PE) :
    avgEavesdropRate net qE zE PE =
      (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), eavesdropRate net (qE n) (zE n) (PE n) :=
  avgEavesdropRate_eq_eavesdropRate net qE zE PE hfeas.rateD_le_rateE

end IsFeasibleP1_2

/-- For `zE ≠ 0`, `zE ≠ zR`, and `0 ≤ PE`, the successful eavesdropping rate inequality
`R_D ≤ R_E` is equivalent to the SNR inequality `γ_D ≤ γ_E`. -/
theorem rateD_le_rateE_iff_snrD_le_snrE {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE PE : ℝ} (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR)
    (hPE : 0 ≤ PE) :
    rateD net qE zE PE ≤ rateE net qE zE ↔ snrD net qE zE PE ≤ snrE net qE zE := by
  rw [rateD_def, rateE_def, logb2_le_logb2_iff
    (zero_lt_one.trans (lt_add_of_pos_right 1 (snrD_pos h qE hz0 hPE)))
    (zero_lt_one.trans (lt_add_of_pos_right 1 (snrE_pos h qE hz0 hzR)))]
  exact add_le_add_iff_left 1

/-- Increasing jamming power `P_E ≥ 0` decreases the destination rate `R_D`: for `0 ≤ PE₁ ≤ PE₂`,
`R_D(qE, zE, PE₂) ≤ R_D(qE, zE, PE₁)`. -/
theorem rateD_antitone_power {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) {PE₁ PE₂ : ℝ} (hPE₁ : 0 ≤ PE₁) (hle : PE₁ ≤ PE₂) :
    rateD net qE zE PE₂ ≤ rateD net qE zE PE₁ := by
  have hbase := snrD_baseDen_pos h
  have hnum := snrD_num_pos h
  have hed := gainSqED_nonneg h qE zE
  have hden₁ := add_pos_of_pos_of_nonneg hbase (mul_nonneg hPE₁ hed)
  have hden₂ := add_pos_of_pos_of_nonneg hbase (mul_nonneg (hPE₁.trans hle) hed)
  have hsnr : snrD net qE zE PE₂ ≤ snrD net qE zE PE₁ := by
    rw [snrD_eq, snrD_eq]
    refine div_le_div_of_nonneg_left hnum.le hden₁ ?_
    gcongr
  rw [rateD_def, rateD_def, logb2_le_logb2_iff
    (add_pos_of_pos_of_nonneg zero_lt_one (by rw [snrD_eq]; exact div_nonneg hnum.le hden₂.le))
    (add_pos_of_pos_of_nonneg zero_lt_one (by rw [snrD_eq]; exact div_nonneg hnum.le hden₁.le))]
  exact add_le_add_iff_left 1 |>.mpr hsnr

/-- Upward feasibility closure in jamming power: if `PE₁` is feasible for `P_{1.2}` and
`PE₁ n ≤ PE₂ n ≤ P_E^max` for every slot `n`, then `PE₂` is also feasible for `P_{1.2}`. -/
theorem isFeasibleP1_2_upward_power {net : RelayNetwork} (h : net.IsWellFormed)
    {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)} {zE PE₁ PE₂ : Fin (net.N + 1) → ℝ}
    (hfeas : IsFeasibleP1_2 net qE zE PE₁) (hle : ∀ n, PE₁ n ≤ PE₂ n)
    (hmax : ∀ n, PE₂ n ≤ net.PEmax) : IsFeasibleP1_2 net qE zE PE₂ := fun n ↦
  ⟨(rateD_antitone_power h (qE n) (zE n) (hfeas.PE_nonneg n) (hle n)).trans
    (hfeas.rateD_le_rateE n), (hfeas.PE_nonneg n).trans (hle n), hmax n⟩

/-- Given a fixed trajectory `(qE, zE)`, there exists a jamming power schedule feasible for
`P_{1.2}` if and only if the constant maximum-power schedule `fun _ ↦ P_E^max` satisfies the
successful eavesdropping constraint `R_D[n] ≤ R_E[n]` in every slot. -/
theorem exists_isFeasibleP1_2_iff_PEmax {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE : Fin (net.N + 1) → ℝ) :
    (∃ PE, IsFeasibleP1_2 net qE zE PE) ↔
      ∀ n : Fin (net.N + 1), rateD net (qE n) (zE n) net.PEmax ≤ rateE net (qE n) (zE n) := by
  constructor
  · rintro ⟨PE, hfeas⟩ n
    exact (rateD_antitone_power h (qE n) (zE n) (hfeas.PE_nonneg n)
      (hfeas.PE_le_PEmax n)).trans (hfeas.rateD_le_rateE n)
  · exact fun hmax ↦ ⟨fun _ ↦ net.PEmax, fun n ↦ ⟨hmax n, h.PEmax_nonneg, le_rfl⟩⟩

end Subproblem1_2

section RateDConvexityAndTangent

/-- For any fixed UAV location `(qE, zE)`, the destination achievable rate `P_E ↦ R_D(qE, zE, P_E)`
is convex with respect to the jamming power `P_E` on `[0, ∞)`. -/
theorem convexOn_rateD_power {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ConvexOn ℝ (Set.Ici (0 : ℝ)) (rateD net qE zE) := by
  have hconv := PaperLib.Convex.convexOn_logb_add_div (b := 2) (c := 1) (by norm_num)
    zero_lt_one (snrD_num_pos h).le (snrD_baseDen_pos h) (gainSqED_nonneg h qE zE)
  refine hconv.congr fun PE _ ↦ ?_
  dsimp only
  rw [rateD_def, snrD_eq, mul_comm (gainSqED net qE zE) PE]

/-- First-order Taylor tangent lower bound `φ_D^{lb}` of the destination rate `R_D` with respect
to jamming power `P_E` at expansion point `PE0`, evaluated at `PE`. -/
noncomputable def phiDLb (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zE PE0 PE : ℝ) : ℝ :=
  let den := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 * gainSqED net qE zE
  let num := net.PS * relayAmpSq net * gainSqSR net * gainSqRD net
  Real.logb 2 (1 + num / den) +
    ((-(num * gainSqED net qE zE) / den ^ 2) / (Real.log 2 * (1 + num / den))) * (PE - PE0)

/-- Definitional expansion of `phiDLb`. -/
theorem phiDLb_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE0 : ℝ) :
    phiDLb net qE zE PE0 = fun PE ↦
      let den := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 * gainSqED net qE zE
      let num := net.PS * relayAmpSq net * gainSqSR net * gainSqRD net
      Real.logb 2 (1 + num / den) +
        ((-(num * gainSqED net qE zE) / den ^ 2) / (Real.log 2 * (1 + num / den))) *
          (PE - PE0) := by rfl

@[grind =]
theorem phiDLb_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE0 PE : ℝ) :
    phiDLb net qE zE PE0 PE =
      let den := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 * gainSqED net qE zE
      let num := net.PS * relayAmpSq net * gainSqSR net * gainSqRD net
      Real.logb 2 (1 + num / den) +
        ((-(num * gainSqED net qE zE) / den ^ 2) / (Real.log 2 * (1 + num / den))) *
          (PE - PE0) := by rfl

/-- At the expansion point `PE = PE0`, the tangent lower bound `φ_D^{lb}` agrees with `R_D`. -/
@[simp]
theorem phiDLb_self (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE0 : ℝ) :
    phiDLb net qE zE PE0 PE0 = rateD net qE zE PE0 := by
  simp only [phiDLb_apply, sub_self, mul_zero, add_zero, rateD_def, snrD_eq]

/-- First-order tangent lower bound inequality: for any `0 ≤ PE0` and `0 ≤ PE`,
`φ_D^{lb}(PE0; PE) ≤ R_D(PE)`. -/
theorem phiDLb_le_rateD {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) {PE0 PE : ℝ} (hPE0 : 0 ≤ PE0) (hPE : 0 ≤ PE) :
    phiDLb net qE zE PE0 PE ≤ rateD net qE zE PE := by
  have htan := PaperLib.Convex.logb_add_div_tangent_le (b := 2) (c := 1) (by norm_num)
    zero_lt_one (snrD_num_pos h).le (snrD_baseDen_pos h) (gainSqED_nonneg h qE zE) hPE0 hPE
  simpa only [phiDLb_apply, rateD_def, snrD_eq, mul_comm (gainSqED net qE zE) PE0,
    mul_comm (gainSqED net qE zE) PE] using htan

/-- The tangent lower bound `P_E ↦ φ_D^{lb}(PE0; P_E)` is concave on `[0, ∞)`. -/
theorem concaveOn_phiDLb (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE0 : ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (phiDLb net qE zE PE0) := by
  rw [← neg_convexOn_iff]
  let den := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 * gainSqED net qE zE
  let num := net.PS * relayAmpSq net * gainSqSR net * gainSqRD net
  let A2 := 1 + num / den
  let B2 := -(num * gainSqED net qE zE) / den ^ 2
  refine (convexOn_affine (Set.Ici 0) (convex_Ici 0)
    (-Real.logb 2 A2 + (B2 / (Real.log 2 * A2)) * PE0)
    (-(B2 / (Real.log 2 * A2)))).congr fun PE _ ↦ ?_
  rw [Pi.neg_apply, phiDLb_apply]
  ring

end RateDConvexityAndTangent

section RateDDCDecomposition

/-- First concave DC component `R_{D1}` of the destination rate with respect to jamming power
`P_E`: `log₂((1 + K² h_{RD}²) σ² + P_E h_{ED}² + K² h_{SR}² h_{RD}² P_S)`. -/
noncomputable def rateD1 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) : ℝ :=
  Real.logb 2 ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE +
    relayAmpSq net * gainSqSR net * gainSqRD net * net.PS)

/-- Definitional expansion of `rateD1`. -/
theorem rateD1_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) :
    rateD1 net qE zE PE = Real.logb 2 ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq +
      PE * gainSqED net qE zE + relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) := by rfl

@[grind =]
theorem rateD1_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) :
    rateD1 net qE zE PE = Real.logb 2 ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq +
      PE * gainSqED net qE zE + relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) := by rfl

/-- Second concave DC component `R_{D2}` of the destination rate with respect to jamming power
`P_E`: `log₂((1 + K² h_{RD}²) σ² + P_E h_{ED}²)`. -/
noncomputable def rateD2 (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) : ℝ :=
  Real.logb 2 ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE)

/-- Definitional expansion of `rateD2`. -/
theorem rateD2_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) :
    rateD2 net qE zE PE = Real.logb 2
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE) := by rfl

@[grind =]
theorem rateD2_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) :
    rateD2 net qE zE PE = Real.logb 2
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE) := by rfl

/-- Difference-of-concave (DC) decomposition of the destination achievable rate with respect to
jamming power: `R_D = R_{D1} - R_{D2}` for `0 ≤ PE`. -/
theorem rateD_eq_sub {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) {PE : ℝ} (hPE : 0 ≤ PE) :
    rateD net qE zE PE = rateD1 net qE zE PE - rateD2 net qE zE PE := by
  have hden := add_pos_of_pos_of_nonneg (snrD_baseDen_pos h)
    (mul_nonneg hPE (gainSqED_nonneg h qE zE))
  have hnum := snrD_num_pos h
  have hsum : 0 < (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE +
      relayAmpSq net * gainSqSR net * gainSqRD net * net.PS := by linarith
  rw [rateD_def, snrD_eq, rateD1_apply, rateD2_apply, ← Real.logb_div hsum.ne' hden.ne']
  congr 1
  field_simp [hden.ne']

/-- Concavity of the first DC component `P_E ↦ R_{D1}(qE, zE, P_E)` on `[0, ∞)`. -/
theorem concaveOn_rateD1 {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (rateD1 net qE zE) := by
  have hnum : 0 < relayAmpSq net * gainSqSR net * gainSqRD net * net.PS :=
    mul_pos (mul_pos (mul_pos (relayAmpSq_pos h) (gainSqSR_pos h)) (gainSqRD_pos h)) h.PS_pos
  have hconc := PaperLib.Convex.concaveOn_logb_add_mul (b := 2) (by norm_num)
    (add_pos (snrD_baseDen_pos h) hnum) (gainSqED_nonneg h qE zE)
  refine hconc.congr fun PE _ ↦ ?_
  dsimp only
  rw [rateD1_apply]
  congr 1
  ring

/-- Concavity of the second DC component `P_E ↦ R_{D2}(qE, zE, P_E)` on `[0, ∞)`. -/
theorem concaveOn_rateD2 {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (rateD2 net qE zE) := by
  have hconc := PaperLib.Convex.concaveOn_logb_add_mul (b := 2) (by norm_num)
    (snrD_baseDen_pos h) (gainSqED_nonneg h qE zE)
  refine hconc.congr fun PE _ ↦ ?_
  dsimp only
  rw [rateD2_apply, mul_comm (gainSqED net qE zE) PE]

/-- First-order Taylor tangent upper bound `φ_{D1}^{ub}` of the concave component `R_{D1}` at
expansion point `PE0`, evaluated at `PE`. -/
noncomputable def phiD1Ub (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zE PE0 PE : ℝ) : ℝ :=
  let A3 := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 * gainSqED net qE zE +
    relayAmpSq net * gainSqSR net * gainSqRD net * net.PS
  Real.logb 2 A3 + (gainSqED net qE zE / (Real.log 2 * A3)) * (PE - PE0)

/-- Definitional expansion of `phiD1Ub`. -/
theorem phiD1Ub_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE0 : ℝ) :
    phiD1Ub net qE zE PE0 = fun PE ↦
      let A3 := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 * gainSqED net qE zE +
        relayAmpSq net * gainSqSR net * gainSqRD net * net.PS
      Real.logb 2 A3 + (gainSqED net qE zE / (Real.log 2 * A3)) * (PE - PE0) := by rfl

@[grind =]
theorem phiD1Ub_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE0 PE : ℝ) :
    phiD1Ub net qE zE PE0 PE =
      let A3 := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 * gainSqED net qE zE +
        relayAmpSq net * gainSqSR net * gainSqRD net * net.PS
      Real.logb 2 A3 + (gainSqED net qE zE / (Real.log 2 * A3)) * (PE - PE0) := by rfl

/-- At the expansion point `PE = PE0`, the tangent upper bound `φ_{D1}^{ub}` agrees with
`R_{D1}`. -/
@[simp]
theorem phiD1Ub_self (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE0 : ℝ) :
    phiD1Ub net qE zE PE0 PE0 = rateD1 net qE zE PE0 := by
  simp only [phiD1Ub_apply, sub_self, mul_zero, add_zero, rateD1_apply]

/-- First-order tangent upper bound inequality: for any `0 ≤ PE0` and `0 ≤ PE`,
`R_{D1}(PE) ≤ φ_{D1}^{ub}(PE0; PE)`. -/
theorem rateD1_le_phiD1Ub {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) {PE0 PE : ℝ} (hPE0 : 0 ≤ PE0) (hPE : 0 ≤ PE) :
    rateD1 net qE zE PE ≤ phiD1Ub net qE zE PE0 PE := by
  have hnum : 0 < relayAmpSq net * gainSqSR net * gainSqRD net * net.PS :=
    mul_pos (mul_pos (mul_pos (relayAmpSq_pos h) (gainSqSR_pos h)) (gainSqRD_pos h)) h.PS_pos
  have htan := PaperLib.Convex.logb_add_mul_le_tangent (b := 2) (by norm_num)
    (add_pos (snrD_baseDen_pos h) hnum) (gainSqED_nonneg h qE zE) hPE0 hPE
  have hA : ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq +
      relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) + gainSqED net qE zE * PE0 =
      (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 * gainSqED net qE zE +
        relayAmpSq net * gainSqSR net * gainSqRD net * net.PS := by ring
  have harg : ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq +
      relayAmpSq net * gainSqSR net * gainSqRD net * net.PS) + gainSqED net qE zE * PE =
      (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE +
        relayAmpSq net * gainSqSR net * gainSqRD net * net.PS := by ring
  rw [rateD1_apply, phiD1Ub_apply]
  simpa only [hA, harg] using htan

/-- Convexity of the surrogate constraint left-hand side
`P_E ↦ φ_{D1}^{ub}(PE0; P_E) - R_{D2}(P_E)` on `[0, ∞)`. -/
theorem convexOn_subproblem2_lhs {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE PE0 : ℝ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun PE ↦ phiD1Ub net qE zE PE0 PE - rateD2 net qE zE PE) := by
  let A3 := (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 * gainSqED net qE zE +
    relayAmpSq net * gainSqSR net * gainSqRD net * net.PS
  let B3 := gainSqED net qE zE
  have haff : ConvexOn ℝ (Set.Ici (0 : ℝ)) (phiD1Ub net qE zE PE0) := by
    refine (convexOn_affine (Set.Ici 0) (convex_Ici 0)
      (Real.logb 2 A3 - (B3 / (Real.log 2 * A3)) * PE0)
      (B3 / (Real.log 2 * A3))).congr fun PE _ ↦ ?_
    rw [phiD1Ub_apply]
    ring
  have hneg : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun PE ↦ -rateD2 net qE zE PE) :=
    (concaveOn_rateD2 h qE zE).neg
  refine (haff.add hneg).congr fun PE _ ↦ ?_
  rw [Pi.add_apply, sub_eq_add_neg]

end RateDDCDecomposition

section ApproximateSubproblemP1_2a

/-- First-order tangent lower-bound objective `Θ^{lb} = (1 / N) ∑_{n=0}^N φ_D^{lb}[n]` for the
approximate jamming power subproblem expanded at `PE0` and evaluated at `PE`. -/
noncomputable def avgRateDLb (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE PE0 PE : Fin (net.N + 1) → ℝ) : ℝ :=
  (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), phiDLb net (qE n) (zE n) (PE0 n) (PE n)

/-- Definitional expansion of `avgRateDLb`. -/
theorem avgRateDLb_def (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE PE0 PE : Fin (net.N + 1) → ℝ) :
    avgRateDLb net qE zE PE0 PE =
      (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), phiDLb net (qE n) (zE n) (PE0 n) (PE n) := by rfl

/-- At the expansion schedule `PE = PE0`, the surrogate objective `Θ^{lb}` agrees with `Θ`. -/
@[simp]
theorem avgRateDLb_self (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE PE0 : Fin (net.N + 1) → ℝ) :
    avgRateDLb net qE zE PE0 PE0 = avgEavesdropRate net qE zE PE0 := by
  simp only [avgRateDLb_def, avgEavesdropRate_def, phiDLb_self]

/-- Global minorant property of the surrogate objective: `Θ^{lb}(PE0; PE) ≤ Θ(PE)` whenever
`0 ≤ PE0 n` and `0 ≤ PE n` for all `n`. -/
theorem avgRateDLb_le_avgEavesdropRate {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE : Fin (net.N + 1) → ℝ)
    {PE0 PE : Fin (net.N + 1) → ℝ} (hPE0 : ∀ n, 0 ≤ PE0 n) (hPE : ∀ n, 0 ≤ PE n) :
    avgRateDLb net qE zE PE0 PE ≤ avgEavesdropRate net qE zE PE := by
  rw [avgRateDLb_def, avgEavesdropRate_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun n _ ↦ phiDLb_le_rateD h (qE n) (zE n) (hPE0 n) (hPE n))
    (by positivity)

/-- Concavity of the surrogate objective `PE ↦ Θ^{lb}(PE0; PE)` on the space of jamming power
schedules. -/
theorem concaveOn_avgRateDLb (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE PE0 : Fin (net.N + 1) → ℝ) :
    ConcaveOn ℝ Set.univ (avgRateDLb net qE zE PE0) := by
  refine ⟨convex_univ, fun PE₁ _ PE₂ _ a b _ _ hab ↦ ?_⟩
  simp only [avgRateDLb_def, smul_eq_mul]
  have hterm : ∀ n : Fin (net.N + 1),
      phiDLb net (qE n) (zE n) (PE0 n) ((a • PE₁ + b • PE₂) n) =
        a * phiDLb net (qE n) (zE n) (PE0 n) (PE₁ n) +
          b * phiDLb net (qE n) (zE n) (PE0 n) (PE₂ n) := by
    intro n
    simp only [phiDLb_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set L := Real.logb 2 (1 + (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE0 n * gainSqED net (qE n) (zE n)))
    have hsub : a * PE₁ n + b * PE₂ n - PE0 n = a * (PE₁ n - PE0 n) + b * (PE₂ n - PE0 n) := by
      linear_combination PE0 n * hab
    rw [hsub]
    linear_combination -L * hab
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact ge_of_eq (by ring)

/-- Feasibility predicate for the convexified jamming power subproblem expanded at `PE0`: in
every discrete time slot `n`, the DC upper-bound surrogate `φ_{D1}^{ub}[n] - R_{D2}[n]` does not
exceed `R_E[n]`, and `0 ≤ P_E[n] ≤ P_E^max`. -/
structure IsFeasibleP1_2a (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE PE0 PE : Fin (net.N + 1) → ℝ) : Prop where
  /-- Surrogate eavesdropping constraint `φ_{D1}^{ub}[n] - R_{D2}[n] ≤ R_E[n]`. -/
  surrogateBound : ∀ n : Fin (net.N + 1),
    phiD1Ub net (qE n) (zE n) (PE0 n) (PE n) - rateD2 net (qE n) (zE n) (PE n) ≤
      rateE net (qE n) (zE n)
  /-- Nonnegativity of jamming power `0 ≤ P_E[n]`. -/
  nonneg : ∀ n : Fin (net.N + 1), 0 ≤ PE n
  /-- Peak jamming power bound `P_E[n] ≤ P_E^max`. -/
  leMax : ∀ n : Fin (net.N + 1), PE n ≤ net.PEmax

/-- Definitional characterization of `IsFeasibleP1_2a`. -/
@[grind =]
theorem isFeasibleP1_2a_def (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE PE0 PE : Fin (net.N + 1) → ℝ) :
    IsFeasibleP1_2a net qE zE PE0 PE ↔ ∀ n : Fin (net.N + 1),
      phiD1Ub net (qE n) (zE n) (PE0 n) (PE n) - rateD2 net (qE n) (zE n) (PE n) ≤
        rateE net (qE n) (zE n) ∧ 0 ≤ PE n ∧ PE n ≤ net.PEmax :=
  ⟨fun h n ↦ ⟨h.surrogateBound n, h.nonneg n, h.leMax n⟩,
   fun h ↦ ⟨fun n ↦ (h n).1, fun n ↦ (h n).2.1, fun n ↦ (h n).2.2⟩⟩

namespace IsFeasibleP1_2a

/-- Surrogate eavesdropping constraint `φ_{D1}^{ub}[n] - R_{D2}[n] ≤ R_E[n]` extracted from
`IsFeasibleP1_2a`. -/
theorem surrogate_le_rateE {net : RelayNetwork} {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)}
    {zE PE0 PE : Fin (net.N + 1) → ℝ} (hfeas : IsFeasibleP1_2a net qE zE PE0 PE)
    (n : Fin (net.N + 1)) :
    phiD1Ub net (qE n) (zE n) (PE0 n) (PE n) - rateD2 net (qE n) (zE n) (PE n) ≤
      rateE net (qE n) (zE n) := hfeas.surrogateBound n

/-- Nonnegativity of jamming power `0 ≤ P_E[n]` extracted from `IsFeasibleP1_2a`. -/
theorem PE_nonneg {net : RelayNetwork} {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)}
    {zE PE0 PE : Fin (net.N + 1) → ℝ} (hfeas : IsFeasibleP1_2a net qE zE PE0 PE)
    (n : Fin (net.N + 1)) : 0 ≤ PE n := hfeas.nonneg n

/-- Peak jamming power bound `P_E[n] ≤ P_E^max` extracted from `IsFeasibleP1_2a`. -/
theorem PE_le_PEmax {net : RelayNetwork} {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)}
    {zE PE0 PE : Fin (net.N + 1) → ℝ} (hfeas : IsFeasibleP1_2a net qE zE PE0 PE)
    (n : Fin (net.N + 1)) : PE n ≤ net.PEmax := hfeas.leMax n

end IsFeasibleP1_2a

/-- Convexity of the feasible set `{PE | IsFeasibleP1_2a net qE zE PE0 PE}` of the approximate
jamming power subproblem `P_{1.2a}`. -/
theorem convex_feasibleSetP1_2a {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE PE0 : Fin (net.N + 1) → ℝ) :
    Convex ℝ {PE : Fin (net.N + 1) → ℝ | IsFeasibleP1_2a net qE zE PE0 PE} := by
  intro PE₁ hPE₁ PE₂ hPE₂ a b ha hb hab
  refine ⟨fun n ↦ ?_, fun n ↦ add_nonneg (mul_nonneg ha (hPE₁.PE_nonneg n))
      (mul_nonneg hb (hPE₂.PE_nonneg n)), fun n ↦ ?_⟩
  · have hconv := (convexOn_subproblem2_lhs h (qE n) (zE n) (PE0 n)).2
      (hPE₁.PE_nonneg n) (hPE₂.PE_nonneg n) ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconv ⊢
    calc
      phiD1Ub net (qE n) (zE n) (PE0 n) (a * PE₁ n + b * PE₂ n) -
          rateD2 net (qE n) (zE n) (a * PE₁ n + b * PE₂ n)
        ≤ a * (phiD1Ub net (qE n) (zE n) (PE0 n) (PE₁ n) - rateD2 net (qE n) (zE n) (PE₁ n)) +
          b * (phiD1Ub net (qE n) (zE n) (PE0 n) (PE₂ n) -
            rateD2 net (qE n) (zE n) (PE₂ n)) := hconv
      _ ≤ a * rateE net (qE n) (zE n) + b * rateE net (qE n) (zE n) :=
          add_le_add (mul_le_mul_of_nonneg_left (hPE₁.surrogate_le_rateE n) ha)
            (mul_le_mul_of_nonneg_left (hPE₂.surrogate_le_rateE n) hb)
      _ = rateE net (qE n) (zE n) := by linear_combination rateE net (qE n) (zE n) * hab
  · calc
      a * PE₁ n + b * PE₂ n
        ≤ a * net.PEmax + b * net.PEmax :=
          add_le_add (mul_le_mul_of_nonneg_left (hPE₁.PE_le_PEmax n) ha)
            (mul_le_mul_of_nonneg_left (hPE₂.PE_le_PEmax n) hb)
      _ = net.PEmax := by linear_combination net.PEmax * hab

/-- Inner-approximation feasibility soundness: every jamming power schedule `PE` feasible for the
convexified subproblem expanded at a nonnegative point `PE0` is also feasible for the original
jamming power subproblem. -/
theorem isFeasibleP1_2a_to_P1_2 {net : RelayNetwork} (h : net.IsWellFormed)
    {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)} {zE PE0 PE : Fin (net.N + 1) → ℝ}
    (hPE0 : ∀ n, 0 ≤ PE0 n) (hfeas : IsFeasibleP1_2a net qE zE PE0 PE) :
    IsFeasibleP1_2 net qE zE PE := by
  intro n
  have hnonneg := hfeas.PE_nonneg n
  refine ⟨?_, hnonneg, hfeas.PE_le_PEmax n⟩
  calc
    rateD net (qE n) (zE n) (PE n)
      = rateD1 net (qE n) (zE n) (PE n) - rateD2 net (qE n) (zE n) (PE n) :=
          rateD_eq_sub h (qE n) (zE n) hnonneg
    _ ≤ phiD1Ub net (qE n) (zE n) (PE0 n) (PE n) - rateD2 net (qE n) (zE n) (PE n) :=
          sub_le_sub_right (rateD1_le_phiD1Ub h (qE n) (zE n) (hPE0 n) hnonneg) _
    _ ≤ rateE net (qE n) (zE n) := hfeas.surrogate_le_rateE n

/-- Expansion-point feasibility and objective tightness: any jamming power schedule `PE0` feasible
for the original subproblem is feasible for the convexified subproblem expanded at `PE0` itself,
and the surrogate objective `Θ^{lb}` agrees with `Θ` at `PE0`. -/
theorem isFeasibleP1_2_to_P1_2a_self {net : RelayNetwork} (h : net.IsWellFormed)
    {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)} {zE PE0 : Fin (net.N + 1) → ℝ}
    (hfeas : IsFeasibleP1_2 net qE zE PE0) :
    IsFeasibleP1_2a net qE zE PE0 PE0 ∧
      avgRateDLb net qE zE PE0 PE0 = avgEavesdropRate net qE zE PE0 := by
  refine ⟨⟨fun n ↦ ?_, hfeas.PE_nonneg, hfeas.PE_le_PEmax⟩, avgRateDLb_self net qE zE PE0⟩
  have hnonneg := hfeas.PE_nonneg n
  rw [phiD1Ub_self, ← rateD_eq_sub h (qE n) (zE n) hnonneg]
  exact hfeas.rateD_le_rateE n

/-- Single-step monotone ascent of the true average eavesdropping rate `Θ`: if `PE1` is feasible
for the convexified subproblem expanded at `0 ≤ PE0` and improves the surrogate objective `Θ^{lb}`,
then `Θ(PE0) ≤ Θ(PE1)`. -/
theorem avgEavesdropRate_mono_P1_2a {net : RelayNetwork} (h : net.IsWellFormed)
    {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)} {zE PE0 PE1 : Fin (net.N + 1) → ℝ}
    (hPE0 : ∀ n, 0 ≤ PE0 n) (hfeas1 : IsFeasibleP1_2a net qE zE PE0 PE1)
    (himprove : avgRateDLb net qE zE PE0 PE0 ≤ avgRateDLb net qE zE PE0 PE1) :
    avgEavesdropRate net qE zE PE0 ≤ avgEavesdropRate net qE zE PE1 := by
  calc
    avgEavesdropRate net qE zE PE0
      = avgRateDLb net qE zE PE0 PE0 := (avgRateDLb_self net qE zE PE0).symm
    _ ≤ avgRateDLb net qE zE PE0 PE1 := himprove
    _ ≤ avgEavesdropRate net qE zE PE1 :=
          avgRateDLb_le_avgEavesdropRate h qE zE hPE0 hfeas1.PE_nonneg

/-- For any UAV location `(qE, zE)` and nonnegative jamming power `0 ≤ PE`, the destination
achievable rate `R_D` is bounded above by the zero-jamming rate
`log₂(1 + P_S K² h_{SR}² h_{RD}² / ((1 + K² h_{RD}²) σ²))`. -/
theorem rateD_le_upper {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) {PE : ℝ} (hPE : 0 ≤ PE) :
    rateD net qE zE PE ≤
      Real.logb 2 (1 + (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
        ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq)) := by
  have hbase := snrD_baseDen_pos h
  have hnum := snrD_num_pos h
  have hden := add_pos_of_pos_of_nonneg hbase (mul_nonneg hPE (gainSqED_nonneg h qE zE))
  have hsnr : snrD net qE zE PE ≤ (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq) := by
    rw [snrD_eq]
    exact div_le_div_of_nonneg_left hnum.le hbase
      (le_add_of_nonneg_right (mul_nonneg hPE (gainSqED_nonneg h qE zE)))
  rw [rateD_def, logb2_le_logb2_iff
    (add_pos_of_pos_of_nonneg zero_lt_one (by rw [snrD_eq]; exact div_nonneg hnum.le hden.le))
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hnum.le hbase.le))]
  exact add_le_add_iff_left 1 |>.mpr hsnr

/-- Global upper bound on the average eavesdropping rate `Θ` across all horizontal trajectories
`qE`, vertical trajectories `zE`, and nonnegative jamming power schedules `0 ≤ PE`:
`Θ ≤ ((N + 1) / N) * log₂(1 + P_S K² h_{SR}² h_{RD}² / ((1 + K² h_{RD}²) σ²))`. -/
theorem avgEavesdropRate_le_upper {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE : Fin (net.N + 1) → ℝ)
    {PE : Fin (net.N + 1) → ℝ} (hPE : ∀ n, 0 ≤ PE n) :
    avgEavesdropRate net qE zE PE ≤
      ((net.N + 1 : ℝ) / (net.N : ℝ)) *
        Real.logb 2 (1 + (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
          ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq)) := by
  rw [avgEavesdropRate_def]
  set U := Real.logb 2 (1 + (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
    ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq))
  have hsum : ∑ n : Fin (net.N + 1), rateD net (qE n) (zE n) (PE n) ≤
      ((net.N + 1 : ℝ)) * U := by
    calc
      ∑ n : Fin (net.N + 1), rateD net (qE n) (zE n) (PE n)
        ≤ ∑ _n : Fin (net.N + 1), U := Finset.sum_le_sum fun n _ ↦
            rateD_le_upper h (qE n) (zE n) (hPE n)
      _ = ((net.N + 1 : ℝ)) * U := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), rateD net (qE n) (zE n) (PE n)
      ≤ (1 / (net.N : ℝ)) * (((net.N + 1 : ℝ)) * U) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((net.N + 1 : ℝ) / (net.N : ℝ)) * U := by ring

/-- Boundedness above of `avgEavesdropRate` over all nonnegative jamming power schedules. -/
theorem bddAbove_avgEavesdropRate {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)) (zE : Fin (net.N + 1) → ℝ) :
    BddAbove (avgEavesdropRate net qE zE '' {PE : Fin (net.N + 1) → ℝ | ∀ n, 0 ≤ PE n}) := by
  refine ⟨((net.N + 1 : ℝ) / (net.N : ℝ)) *
    Real.logb 2 (1 + (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq)), ?_⟩
  rintro _ ⟨PE, hPE, rfl⟩
  exact avgEavesdropRate_le_upper h qE zE hPE

/-- Every iterate of a successive convex approximation sequence for `P_{1.2a}` starting from a
`P_{1.2}`-feasible schedule remains feasible for `P_{1.2}`. -/
theorem isFeasibleP1_2_of_sca {net : RelayNetwork} (h : net.IsWellFormed)
    {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)} {zE : Fin (net.N + 1) → ℝ}
    {PE : ℕ → Fin (net.N + 1) → ℝ} (h0 : IsFeasibleP1_2 net qE zE (PE 0))
    (hstep : ∀ k, IsFeasibleP1_2a net qE zE (PE k) (PE (k + 1))) :
    ∀ k, IsFeasibleP1_2 net qE zE (PE k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => exact isFeasibleP1_2a_to_P1_2 h ih.PE_nonneg (hstep k)

/-- Monotone ascent of the true average eavesdropping rate `Θ` along any successive convex
approximation sequence for Subproblem `P_{1.2a}`. -/
theorem avgEavesdropRate_monotone_of_sca {net : RelayNetwork} (h : net.IsWellFormed)
    {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)} {zE : Fin (net.N + 1) → ℝ}
    {PE : ℕ → Fin (net.N + 1) → ℝ} (h0 : IsFeasibleP1_2 net qE zE (PE 0))
    (hstep : ∀ k, IsFeasibleP1_2a net qE zE (PE k) (PE (k + 1)) ∧
      avgRateDLb net qE zE (PE k) (PE k) ≤ avgRateDLb net qE zE (PE k) (PE (k + 1))) :
    Monotone (fun k ↦ avgEavesdropRate net qE zE (PE k)) := by
  have hfeas := isFeasibleP1_2_of_sca h h0 (fun k ↦ (hstep k).1)
  refine PaperLib.Convex.monotone_of_sca_surrogate
    (S := {P : Fin (net.N + 1) → ℝ | ∀ n, 0 ≤ P n})
    (G := fun k ↦ avgRateDLb net qE zE (PE k)) h0.PE_nonneg fun k ↦ ?_
  exact ⟨(hstep k).1.PE_nonneg, avgRateDLb_self net qE zE (PE k),
    fun y hy ↦ avgRateDLb_le_avgEavesdropRate h qE zE (hfeas k).PE_nonneg hy, (hstep k).2⟩

/-- Convergence of the average eavesdropping rate sequence along any successive convex
approximation sequence for Subproblem `P_{1.2a}`. -/
theorem avgEavesdropRate_tendsto_of_sca {net : RelayNetwork} (h : net.IsWellFormed)
    {qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2)} {zE : Fin (net.N + 1) → ℝ}
    {PE : ℕ → Fin (net.N + 1) → ℝ} (h0 : IsFeasibleP1_2 net qE zE (PE 0))
    (hstep : ∀ k, IsFeasibleP1_2a net qE zE (PE k) (PE (k + 1)) ∧
      avgRateDLb net qE zE (PE k) (PE k) ≤ avgRateDLb net qE zE (PE k) (PE (k + 1))) :
    ∃ L : ℝ, Filter.Tendsto (fun k ↦ avgEavesdropRate net qE zE (PE k))
      Filter.atTop (nhds L) := by
  have hfeas := isFeasibleP1_2_of_sca h h0 (fun k ↦ (hstep k).1)
  refine PaperLib.Convex.tendsto_of_bounded_sca_surrogate
    (S := {P : Fin (net.N + 1) → ℝ | ∀ n, 0 ≤ P n})
    (G := fun k ↦ avgRateDLb net qE zE (PE k)) h0.PE_nonneg (fun k ↦ ?_)
    (bddAbove_avgEavesdropRate h qE zE)
  exact ⟨(hstep k).1.PE_nonneg, avgRateDLb_self net qE zE (PE k),
    fun y hy ↦ avgRateDLb_le_avgEavesdropRate h qE zE (hfeas k).PE_nonneg hy, (hstep k).2⟩

end ApproximateSubproblemP1_2a

section Witnesses

/-- Concrete non-degenerate relay network benchmark with Pythagorean link distances for verifying
joint feasibility of `IsFeasibleP1_2` and `IsFeasibleP1_2a`. -/
@[expose] noncomputable def benchmarkPowerNetwork : RelayNetwork where
  qS := !₂[(1 : ℝ), 0]; qD := !₂[(4 : ℝ), 0]; qR := !₂[(4 : ℝ), 0]
  qI := !₂[(28 : ℝ), 0]; qF := !₂[(28 : ℝ), 0]
  zR := 4; HI := 36; HF := 36; Hmin := 10; Hmax := 50
  vMaxXY := 40; aMaxXY := 5; vMaxZ := 30; aMaxZ := 3
  sigmaSq := 24 / 25; beta0 := 1; PS := 1; PR := 1; PEmax := 10000
  P0 := 59; Pi := 124; v0 := 4; Utip := 200; d0 := 1; rho := 1; s := 1; A := 1
  PhorAve := 600; PverAve := 300; W := 20; N := 1; T := 1

/-- The benchmark relay network satisfies all physical well-formedness assumptions. -/
theorem benchmarkPowerNetwork_wellFormed : benchmarkPowerNetwork.IsWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;> norm_num [benchmarkPowerNetwork]

private lemma benchmark_norm_sq (a b : ℝ) :
    ‖(!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[(b : ℝ), 0]‖ ^ 2 = (a - b) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma benchmark_snrE :
    snrE benchmarkPowerNetwork !₂[(28 : ℝ), 0] 36 = 2401 / 3112344 := by
  rw [snrE_eq, gainSE_eq, gainSR_eq, gainRE_eq, relayAmp_eq, relayAmpSq_eq,
    gainSqSE_eq, gainSqSR_eq, gainSqRE_eq, distSqSE_eq, distSqSR_eq, distSqRE_eq]
  simp only [benchmarkPowerNetwork, benchmark_norm_sq]
  rw [show (1 / ((4 - 1 : ℝ) ^ 2 + 4 ^ 2)) = (1 / 5) ^ 2 by norm_num,
    show (1 / ((28 - 1 : ℝ) ^ 2 + 36 ^ 2)) = (1 / 45) ^ 2 by norm_num,
    show (1 / ((28 - 4 : ℝ) ^ 2 + (36 - 4) ^ 2)) = (1 / 40) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num),
    show (1 / (24 / 25 + 1 * (1 / 5) ^ 2)) = (1 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq zero_le_one]
  norm_num

private lemma benchmark_snrD (PE : ℝ) :
    snrD benchmarkPowerNetwork !₂[(28 : ℝ), 0] 36 PE = (1 / 400) / (51 / 50 + PE / 1872) := by
  rw [snrD_eq, relayAmpSq_eq, gainSqSR_eq, gainSqRD_eq, gainSqED_eq,
    distSqSR_eq, distSqRD_eq, distSqED_eq]
  simp only [benchmarkPowerNetwork, benchmark_norm_sq]
  norm_num
  ring

/-- Non-vacuity and necessity of positive jamming power: on `benchmarkPowerNetwork` with UAV
hovering at `(28, 0)` and altitude `36`, zero jamming power (`P_E = 0`) fails the successful
eavesdropping constraint `R_D ≤ R_E`. -/
theorem benchmarkPowerNetwork_not_feasible_zero :
    ¬ IsFeasibleP1_2 benchmarkPowerNetwork (fun _ ↦ !₂[(28 : ℝ), 0]) (fun _ ↦ 36)
      (fun _ ↦ 0) := by
  intro hfeas
  have hrate := hfeas.rateD_le_rateE 0
  rw [rateD_le_rateE_iff_snrD_le_snrE benchmarkPowerNetwork_wellFormed _
    (by norm_num) (by norm_num [benchmarkPowerNetwork]) le_rfl,
    benchmark_snrD 0, benchmark_snrE] at hrate
  norm_num at hrate

/-- Joint feasibility witness for `P_{1.2}` and `P_{1.2a}`: on `benchmarkPowerNetwork`, a
positive jamming power `P_E = 5000 ≤ 10000` satisfies `IsFeasibleP1_2` and `IsFeasibleP1_2a`, and
yields a strictly positive average eavesdropping rate obeying the global upper bound. -/
theorem benchmarkPowerNetwork_feasible_pos :
    let qE : Fin (benchmarkPowerNetwork.N + 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ !₂[(28 : ℝ), 0]
    let zE : Fin (benchmarkPowerNetwork.N + 1) → ℝ := fun _ ↦ 36
    let PE : Fin (benchmarkPowerNetwork.N + 1) → ℝ := fun _ ↦ 5000
    IsFeasibleP1_2 benchmarkPowerNetwork qE zE PE ∧
      IsFeasibleP1_2a benchmarkPowerNetwork qE zE PE PE ∧
      0 < avgEavesdropRate benchmarkPowerNetwork qE zE PE := by
  intro qE zE PE
  have hfeas : IsFeasibleP1_2 benchmarkPowerNetwork qE zE PE := by
    intro n
    refine ⟨?_, by norm_num [PE], by norm_num [PE, benchmarkPowerNetwork]⟩
    rw [rateD_le_rateE_iff_snrD_le_snrE benchmarkPowerNetwork_wellFormed _
      (by norm_num [zE]) (by norm_num [zE, benchmarkPowerNetwork]) (by norm_num [PE]),
      benchmark_snrD 5000, benchmark_snrE]
    norm_num
  refine ⟨hfeas, (isFeasibleP1_2_to_P1_2a_self benchmarkPowerNetwork_wellFormed hfeas).1, ?_⟩
  rw [avgEavesdropRate_def]
  refine mul_pos (by norm_num [benchmarkPowerNetwork]) (Finset.sum_pos (fun n _ ↦ ?_)
    ⟨0, Finset.mem_univ 0⟩)
  exact rateD_pos benchmarkPowerNetwork_wellFormed (qE n) (by norm_num [zE]) (by norm_num [PE])

end Witnesses

end Papers.arxiv_2407_07314
