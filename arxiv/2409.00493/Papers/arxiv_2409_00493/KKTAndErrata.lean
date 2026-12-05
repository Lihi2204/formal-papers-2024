module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amir Noori, Babak Tavassoli, and Alireza
Fereidunian, "Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed
Contextual Stochastic Optimization Approach", arXiv:2409.00493 (v1),
https://arxiv.org/abs/2409.00493. Original paper copyright (c) 2024 Amir Noori, Babak Tavassoli,
Alireza Fereidunian, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.BigM.Complementarity
public import Papers.arxiv_2409_00493.ProsumerModel

/-!
# Lower-Level KKT Optimality Conditions, Big-$M$ MILP Linearization, and Appendix Errata

Formalization of Appendix A.1 of Amir Noori, Babak Tavassoli, and Alireza Fereidunian,
*Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed Contextual
Stochastic Optimization Approach* (`arXiv:2409.00493v1`) in `namespace Papers.arxiv_2409_00493`:

1. **Lower-level KKT system & global optimality**: `LowerLevelMultipliers`,
   `LowerLevelMultipliers.IsDualFeasible`, `LowerLevelMultipliers.IsComplementary`,
   `lowerLevelLagrangian`, `lowerLevelLagrangian_def`, `IsLowerLevelStationary`, `IsLowerLevelKKT`,
   `lowerLevelLagrangian_le_prosumerTotalCost`, `lowerLevelLagrangian_eq_prosumerTotalCost`,
   `lowerLevelLagrangian_sub_eq_quad`, `lowerLevelLagrangian_le_of_stationary`,
   `IsLowerLevelKKT.isMinOn_prosumerTotalCost`, and `IsLowerLevelKKT.isMinOn_communityTotalCost`.
2. **Exact Big-$M$ MILP complementarity linearization**: `ProsumerBigMBounds`,
   `ProsumerComplBinaries`, `SatisfiesProsumerComplBigM`,
   `exists_binary_satisfiesProsumerComplBigM_iff`, and valid binary clique cuts `bLo + bHi ≤ 1`
   (`satisfiesProsumerComplBigM_{da,rt,p2p,soc,bess,shift}_binary_add_le_one`).
3. **Source discrepancy counterexample**: `PrintedAppendixSocBigM` and
   `printedAppendixSocBigM_counterexample` showing that the printed Appendix A.1 Big-$M$ display
   equations (`-μ_lo ≤ M z`, `x + x_hi ≤ M(1 - z)`, `x - x_hi ≤ M(1 - z)`) admit strictly positive
   multipliers `(1, 1)` at an interior state `e = 50 ∈ (10, 200)` with binary `(z5, z6) = (0, 1)`
   while violating complementary slackness (`40 ≠ 0`, `150 ≠ 0`).
-/

public section

namespace Papers.arxiv_2409_00493

open Optimization

section LowerLevelKKT

variable {N : Type*} {T : ℕ}

/-- Lagrange multipliers for the lower-level single-prosumer optimization problem: three equality
multiplier families (`muBalance`, `muShiftEnergy`, `lambdaRecip`) and twelve nonnegative
inequality multiplier families across grid, P2P anti-arbitrage, BESS SoC, BESS power, and
shiftable-load power bounds. -/
@[ext]
structure LowerLevelMultipliers (N : Type*) (T : ℕ) where
  /-- Equality multiplier `μ_p(t)` for nodal power balance across periods. -/
  muBalance : Fin T → ℝ
  /-- Equality multiplier for total shiftable-load energy conservation over the horizon. -/
  muShiftEnergy : ℝ
  /-- Coupling multiplier `λ_{nm}(t)` for bilateral P2P reciprocity across neighbors and periods. -/
  lambdaRecip : N → Fin T → ℝ
  /-- Nonnegative multiplier for lower day-ahead main-grid import bound across periods. -/
  muDaLo : Fin T → ℝ
  /-- Nonnegative multiplier for upper day-ahead main-grid import bound across periods. -/
  muDaHi : Fin T → ℝ
  /-- Nonnegative multiplier for lower real-time main-grid import bound across periods. -/
  muRtLo : Fin T → ℝ
  /-- Nonnegative multiplier for upper real-time main-grid import bound across periods. -/
  muRtHi : Fin T → ℝ
  /-- Nonnegative multiplier for lower P2P anti-arbitrage bound across neighbors and periods. -/
  muP2pLo : N → Fin T → ℝ
  /-- Nonnegative multiplier for upper P2P anti-arbitrage bound across neighbors and periods. -/
  muP2pHi : N → Fin T → ℝ
  /-- Nonnegative multiplier for minimum battery state-of-charge bound across periods. -/
  muSocLo : Fin T → ℝ
  /-- Nonnegative multiplier for maximum battery state-of-charge bound across periods. -/
  muSocHi : Fin T → ℝ
  /-- Nonnegative multiplier for zero lower battery charging power bound across periods. -/
  muBessLo : Fin T → ℝ
  /-- Nonnegative multiplier for maximum battery charging power bound across periods. -/
  muBessHi : Fin T → ℝ
  /-- Nonnegative multiplier for lower shiftable-load power bound across periods. -/
  muShiftLo : Fin T → ℝ
  /-- Nonnegative multiplier for upper shiftable-load power bound across periods. -/
  muShiftHi : Fin T → ℝ

/-- Dual feasibility: nonnegativity of all twelve inequality multiplier families on `neighbors`. -/
def LowerLevelMultipliers.IsDualFeasible (mul : LowerLevelMultipliers N T)
    (neighbors : Finset N) : Prop :=
  (∀ t : Fin T, 0 ≤ mul.muDaLo t ∧ 0 ≤ mul.muDaHi t) ∧
    (∀ t : Fin T, 0 ≤ mul.muRtLo t ∧ 0 ≤ mul.muRtHi t) ∧
    (∀ m ∈ neighbors, ∀ t : Fin T, 0 ≤ mul.muP2pLo m t ∧ 0 ≤ mul.muP2pHi m t) ∧
    (∀ t : Fin T, 0 ≤ mul.muSocLo t ∧ 0 ≤ mul.muSocHi t) ∧
    (∀ t : Fin T, 0 ≤ mul.muBessLo t ∧ 0 ≤ mul.muBessHi t) ∧
    (∀ t : Fin T, 0 ≤ mul.muShiftLo t ∧ 0 ≤ mul.muShiftHi t)

/-- Complementary slackness conditions across all twelve inequality constraint pairs. -/
def LowerLevelMultipliers.IsComplementary (mul : LowerLevelMultipliers N T)
    (P : ProsumerParams N T) (z : ProsumerSchedule N T) : Prop :=
  (∀ t : Fin T, mul.muDaLo t * (P.minDayAheadGrid t - z.dayAheadGrid t) = 0 ∧
      mul.muDaHi t * (z.dayAheadGrid t - P.maxDayAheadGrid t) = 0) ∧
    (∀ t : Fin T, mul.muRtLo t * (P.minRealTimeGrid t - z.realTimeGrid t) = 0 ∧
      mul.muRtHi t * (z.realTimeGrid t - P.maxRealTimeGrid t) = 0) ∧
    (∀ m ∈ P.neighbors, ∀ t : Fin T, mul.muP2pLo m t * (-P.pvGen t - z.p2pTrade m t) = 0 ∧
      mul.muP2pHi m t * (z.p2pTrade m t - (z.bessPower t + z.shiftPower t)) = 0) ∧
    (∀ t : Fin T, mul.muSocLo t * (P.minSoC - bessSoC P z.bessPower t.succ) = 0 ∧
      mul.muSocHi t * (bessSoC P z.bessPower t.succ - P.maxSoC) = 0) ∧
    (∀ t : Fin T, mul.muBessLo t * (0 - z.bessPower t) = 0 ∧
      mul.muBessHi t * (z.bessPower t - P.maxBessPower) = 0) ∧
    (∀ t : Fin T, mul.muShiftLo t * (-P.maxShiftPower - z.shiftPower t) = 0 ∧
      mul.muShiftHi t * (z.shiftPower t - P.maxShiftPower) = 0)

/-- Lower-level Lagrangian `L(z; mul)` combining `prosumerTotalCost P Y z` with the nodal power
balance, shiftable-load energy conservation, P2P coupling, and twelve inequality pairings. -/
@[expose] noncomputable def lowerLevelLagrangian (P : ProsumerParams N T) (Y : PriceScenario N T)
    (mul : LowerLevelMultipliers N T) (z : ProsumerSchedule N T) : ℝ :=
  prosumerTotalCost P Y z +
    (∑ t : Fin T, mul.muBalance t *
      (P.mustRunLoad t + z.bessPower t + z.shiftPower t -
        (z.dayAheadGrid t + z.realTimeGrid t + P.pvGen t + totalP2PTrade P.neighbors z t))) +
    mul.muShiftEnergy * ((∑ t : Fin T, z.shiftPower t * P.timeStep) - P.totalShiftEnergy) +
    (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.lambdaRecip m t * z.p2pTrade m t) +
    (∑ t : Fin T, mul.muDaLo t * (P.minDayAheadGrid t - z.dayAheadGrid t)) +
    (∑ t : Fin T, mul.muDaHi t * (z.dayAheadGrid t - P.maxDayAheadGrid t)) +
    (∑ t : Fin T, mul.muRtLo t * (P.minRealTimeGrid t - z.realTimeGrid t)) +
    (∑ t : Fin T, mul.muRtHi t * (z.realTimeGrid t - P.maxRealTimeGrid t)) +
    (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pLo m t * (-P.pvGen t - z.p2pTrade m t)) +
    (∑ m ∈ P.neighbors, ∑ t : Fin T,
      mul.muP2pHi m t * (z.p2pTrade m t - (z.bessPower t + z.shiftPower t))) +
    (∑ t : Fin T, mul.muSocLo t * (P.minSoC - bessSoC P z.bessPower t.succ)) +
    (∑ t : Fin T, mul.muSocHi t * (bessSoC P z.bessPower t.succ - P.maxSoC)) +
    (∑ t : Fin T, mul.muBessLo t * (0 - z.bessPower t)) +
    (∑ t : Fin T, mul.muBessHi t * (z.bessPower t - P.maxBessPower)) +
    (∑ t : Fin T, mul.muShiftLo t * (-P.maxShiftPower - z.shiftPower t)) +
    (∑ t : Fin T, mul.muShiftHi t * (z.shiftPower t - P.maxShiftPower))

/-- Unfolding lemma for `lowerLevelLagrangian`. -/
theorem lowerLevelLagrangian_def (P : ProsumerParams N T) (Y : PriceScenario N T)
    (mul : LowerLevelMultipliers N T) (z : ProsumerSchedule N T) :
    lowerLevelLagrangian P Y mul z =
      prosumerTotalCost P Y z +
        (∑ t : Fin T, mul.muBalance t *
          (P.mustRunLoad t + z.bessPower t + z.shiftPower t -
            (z.dayAheadGrid t + z.realTimeGrid t + P.pvGen t + totalP2PTrade P.neighbors z t))) +
        mul.muShiftEnergy * ((∑ t : Fin T, z.shiftPower t * P.timeStep) - P.totalShiftEnergy) +
        (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.lambdaRecip m t * z.p2pTrade m t) +
        (∑ t : Fin T, mul.muDaLo t * (P.minDayAheadGrid t - z.dayAheadGrid t)) +
        (∑ t : Fin T, mul.muDaHi t * (z.dayAheadGrid t - P.maxDayAheadGrid t)) +
        (∑ t : Fin T, mul.muRtLo t * (P.minRealTimeGrid t - z.realTimeGrid t)) +
        (∑ t : Fin T, mul.muRtHi t * (z.realTimeGrid t - P.maxRealTimeGrid t)) +
        (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pLo m t * (-P.pvGen t - z.p2pTrade m t)) +
        (∑ m ∈ P.neighbors, ∑ t : Fin T,
          mul.muP2pHi m t * (z.p2pTrade m t - (z.bessPower t + z.shiftPower t))) +
        (∑ t : Fin T, mul.muSocLo t * (P.minSoC - bessSoC P z.bessPower t.succ)) +
        (∑ t : Fin T, mul.muSocHi t * (bessSoC P z.bessPower t.succ - P.maxSoC)) +
        (∑ t : Fin T, mul.muBessLo t * (0 - z.bessPower t)) +
        (∑ t : Fin T, mul.muBessHi t * (z.bessPower t - P.maxBessPower)) +
        (∑ t : Fin T, mul.muShiftLo t * (-P.maxShiftPower - z.shiftPower t)) +
        (∑ t : Fin T, mul.muShiftHi t * (z.shiftPower t - P.maxShiftPower)) := rfl

/-- Exact first-order stationarity `∇_z L(z; mul) = 0` of `lowerLevelLagrangian` with respect to
`dayAheadGrid`, `realTimeGrid`, `p2pTrade`, `bessPower`, and `shiftPower`. -/
def IsLowerLevelStationary (P : ProsumerParams N T) (Y : PriceScenario N T)
    (mul : LowerLevelMultipliers N T) (z : ProsumerSchedule N T) : Prop :=
  (∀ t : Fin T, Y.dayAheadPrice t - mul.muBalance t - mul.muDaLo t + mul.muDaHi t = 0) ∧
    (∀ t : Fin T, Y.realTimePrice t - mul.muBalance t - mul.muRtLo t + mul.muRtHi t = 0) ∧
    (∀ m ∈ P.neighbors, ∀ t : Fin T, Y.p2pPrice m t - mul.muBalance t - mul.muP2pLo m t +
      mul.muP2pHi m t + mul.lambdaRecip m t = 0) ∧
    (∀ t : Fin T, 2 * P.bessWeight * z.bessPower t + mul.muBalance t -
      (∑ m ∈ P.neighbors, mul.muP2pHi m t) +
      (∑ s : Fin T with t ≤ s, P.bessEff * (mul.muSocHi s - mul.muSocLo s)) -
      mul.muBessLo t + mul.muBessHi t = 0) ∧
    (∀ t : Fin T, (∑ s : Fin T with t ≤ s, 2 * P.shiftWeight * shiftState P z.shiftPower s.succ) +
      mul.muBalance t + mul.muShiftEnergy * P.timeStep -
      (∑ m ∈ P.neighbors, mul.muP2pHi m t) - mul.muShiftLo t + mul.muShiftHi t = 0)

/-- Complete Karush-Kuhn-Tucker (KKT) optimality conditions for the lower-level prosumer
problem: primal feasibility, dual feasibility, complementary slackness, and stationarity. -/
def IsLowerLevelKKT (P : ProsumerParams N T) (Y : PriceScenario N T)
    (mul : LowerLevelMultipliers N T) (z : ProsumerSchedule N T) : Prop :=
  IsProsumerFeasible P z ∧ mul.IsDualFeasible P.neighbors ∧ mul.IsComplementary P z ∧
    IsLowerLevelStationary P Y mul z

@[simp, grind =]
theorem isLowerLevelKKT_iff {P : ProsumerParams N T} {Y : PriceScenario N T}
    {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T} :
    IsLowerLevelKKT P Y mul z ↔
      IsProsumerFeasible P z ∧ mul.IsDualFeasible P.neighbors ∧ mul.IsComplementary P z ∧
        IsLowerLevelStationary P Y mul z := Iff.rfl

private lemma sum_le_swap (a b : Fin T → ℝ) :
    (∑ s : Fin T, a s * ∑ t : Fin T with t ≤ s, b t) =
      ∑ t : Fin T, (∑ s : Fin T with t ≤ s, a s) * b t := by
  classical
  have h1 : ∀ s : Fin T, a s * (∑ t : Fin T with t ≤ s, b t) =
      ∑ t : Fin T, if t ≤ s then a s * b t else 0 := fun s ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter]
  have h2 : ∀ t : Fin T, (∑ s : Fin T with t ≤ s, a s) * b t =
      ∑ s : Fin T, if t ≤ s then a s * b t else 0 := fun t ↦ by
    rw [Finset.sum_mul, ← Finset.sum_filter]
  simp_rw [h1, h2]; exact Finset.sum_comm

/-- Lagrangian weak-duality bound with P2P coupling term: for every `z ∈ localFeasibleSet P` and
dual-feasible `mul`, `lowerLevelLagrangian P Y mul z` is bounded above by `prosumerTotalCost P Y z`
plus the P2P reciprocity coupling pairing. -/
theorem lowerLevelLagrangian_le_prosumerTotalCost_add_recip {P : ProsumerParams N T}
    {Y : PriceScenario N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    (hz : z ∈ localFeasibleSet P) (hdual : mul.IsDualFeasible P.neighbors) :
    lowerLevelLagrangian P Y mul z ≤
      prosumerTotalCost P Y z +
        ∑ m ∈ P.neighbors, ∑ t : Fin T, mul.lambdaRecip m t * z.p2pTrade m t := by
  rw [mem_localFeasibleSet_iff, isProsumerFeasible_iff] at hz
  rcases hz with ⟨hbal, ⟨hsoc, hpb⟩, ⟨hse, hps⟩, harb, hda, hrt, _⟩
  rcases hdual with ⟨hmda, hmrt, hmp2p, hmsoc, hmbess, hmshift⟩
  have hbal0 : (∑ t : Fin T, mul.muBalance t *
      (P.mustRunLoad t + z.bessPower t + z.shiftPower t -
        (z.dayAheadGrid t + z.realTimeGrid t + P.pvGen t + totalP2PTrade P.neighbors z t))) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hbal t, sub_self, mul_zero]
  have hse0 : mul.muShiftEnergy *
      ((∑ t : Fin T, z.shiftPower t * P.timeStep) - P.totalShiftEnergy) = 0 := by
    rw [hse, sub_self, mul_zero]
  have np {μ x : ℝ} (hμ : 0 ≤ μ) (hx : x ≤ 0) : μ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ hx
  have h1 : (∑ t : Fin T, mul.muDaLo t * (P.minDayAheadGrid t - z.dayAheadGrid t)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmda t).1 (by linarith [(hda t).1])
  have h2 : (∑ t : Fin T, mul.muDaHi t * (z.dayAheadGrid t - P.maxDayAheadGrid t)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmda t).2 (by linarith [(hda t).2])
  have h3 : (∑ t : Fin T, mul.muRtLo t * (P.minRealTimeGrid t - z.realTimeGrid t)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmrt t).1 (by linarith [(hrt t).1])
  have h4 : (∑ t : Fin T, mul.muRtHi t * (z.realTimeGrid t - P.maxRealTimeGrid t)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmrt t).2 (by linarith [(hrt t).2])
  have h5 : (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pLo m t * (-P.pvGen t - z.p2pTrade m t)) ≤ 0 :=
    Finset.sum_nonpos fun m hm ↦ Finset.sum_nonpos fun t _ ↦
      np (hmp2p m hm t).1 (by linarith [(harb m hm t).1])
  have h6 : (∑ m ∈ P.neighbors, ∑ t : Fin T,
      mul.muP2pHi m t * (z.p2pTrade m t - (z.bessPower t + z.shiftPower t))) ≤ 0 :=
    Finset.sum_nonpos fun m hm ↦ Finset.sum_nonpos fun t _ ↦
      np (hmp2p m hm t).2 (by linarith [(harb m hm t).2])
  have h7 : (∑ t : Fin T, mul.muSocLo t * (P.minSoC - bessSoC P z.bessPower t.succ)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmsoc t).1 (by linarith [(hsoc t).1])
  have h8 : (∑ t : Fin T, mul.muSocHi t * (bessSoC P z.bessPower t.succ - P.maxSoC)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmsoc t).2 (by linarith [(hsoc t).2])
  have h9 : (∑ t : Fin T, mul.muBessLo t * (0 - z.bessPower t)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmbess t).1 (by linarith [(hpb t).1])
  have h10 : (∑ t : Fin T, mul.muBessHi t * (z.bessPower t - P.maxBessPower)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmbess t).2 (by linarith [(hpb t).2])
  have h11 : (∑ t : Fin T, mul.muShiftLo t * (-P.maxShiftPower - z.shiftPower t)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmshift t).1 (by linarith [(hps t).1])
  have h12 : (∑ t : Fin T, mul.muShiftHi t * (z.shiftPower t - P.maxShiftPower)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ np (hmshift t).2 (by linarith [(hps t).2])
  rw [lowerLevelLagrangian_def, hbal0, hse0]; linarith

/-- Lagrangian weak-duality bound for the single-prosumer problem when `mul.lambdaRecip = 0` on
`P.neighbors`. -/
theorem lowerLevelLagrangian_le_prosumerTotalCost {P : ProsumerParams N T}
    {Y : PriceScenario N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    (hz : z ∈ localFeasibleSet P) (hdual : mul.IsDualFeasible P.neighbors)
    (hrecip : ∀ m ∈ P.neighbors, ∀ t : Fin T, mul.lambdaRecip m t = 0) :
    lowerLevelLagrangian P Y mul z ≤ prosumerTotalCost P Y z := by
  have h0 : (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.lambdaRecip m t * z.p2pTrade m t) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun t _ ↦ by rw [hrecip m hm t, zero_mul]
  linarith [lowerLevelLagrangian_le_prosumerTotalCost_add_recip (Y := Y) hz hdual]

/-- Lagrangian exactness with P2P coupling term at any primal-feasible and complementary `z`. -/
theorem lowerLevelLagrangian_eq_prosumerTotalCost_add_recip {P : ProsumerParams N T}
    {Y : PriceScenario N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    (hfeas : IsProsumerFeasible P z) (hcomp : mul.IsComplementary P z) :
    lowerLevelLagrangian P Y mul z =
      prosumerTotalCost P Y z +
        ∑ m ∈ P.neighbors, ∑ t : Fin T, mul.lambdaRecip m t * z.p2pTrade m t := by
  rcases hfeas with ⟨hbal, _, ⟨hse, _⟩, _, _⟩
  rcases hcomp with ⟨hcda, hcrt, hcp2p, hcsoc, hcbess, hcshift⟩
  have hbal0 : (∑ t : Fin T, mul.muBalance t *
      (P.mustRunLoad t + z.bessPower t + z.shiftPower t -
        (z.dayAheadGrid t + z.realTimeGrid t + P.pvGen t + totalP2PTrade P.neighbors z t))) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hbal t, sub_self, mul_zero]
  have hse0 : mul.muShiftEnergy *
      ((∑ t : Fin T, z.shiftPower t * P.timeStep) - P.totalShiftEnergy) = 0 := by
    rw [hse, sub_self, mul_zero]
  rw [lowerLevelLagrangian_def, hbal0, hse0,
    Finset.sum_eq_zero fun t _ ↦ (hcda t).1, Finset.sum_eq_zero fun t _ ↦ (hcda t).2,
    Finset.sum_eq_zero fun t _ ↦ (hcrt t).1, Finset.sum_eq_zero fun t _ ↦ (hcrt t).2,
    Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun t _ ↦ (hcp2p m hm t).1,
    Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun t _ ↦ (hcp2p m hm t).2,
    Finset.sum_eq_zero fun t _ ↦ (hcsoc t).1, Finset.sum_eq_zero fun t _ ↦ (hcsoc t).2,
    Finset.sum_eq_zero fun t _ ↦ (hcbess t).1, Finset.sum_eq_zero fun t _ ↦ (hcbess t).2,
    Finset.sum_eq_zero fun t _ ↦ (hcshift t).1, Finset.sum_eq_zero fun t _ ↦ (hcshift t).2]
  ring

/-- Lagrangian exactness at a single-prosumer KKT point when `mul.lambdaRecip = 0` on
`P.neighbors`. -/
theorem lowerLevelLagrangian_eq_prosumerTotalCost {P : ProsumerParams N T}
    {Y : PriceScenario N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    (hfeas : IsProsumerFeasible P z) (hcomp : mul.IsComplementary P z)
    (hrecip : ∀ m ∈ P.neighbors, ∀ t : Fin T, mul.lambdaRecip m t = 0) :
    lowerLevelLagrangian P Y mul z = prosumerTotalCost P Y z := by
  have h0 : (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.lambdaRecip m t * z.p2pTrade m t) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun t _ ↦ by rw [hrecip m hm t, zero_mul]
  linarith [lowerLevelLagrangian_eq_prosumerTotalCost_add_recip (Y := Y) hfeas hcomp]

private lemma bessCost_sub_eq (P : ProsumerParams N T) (pB pBStar : Fin T → ℝ) :
    P.bessWeight * ∑ t : Fin T, (pB t) ^ 2 - P.bessWeight * ∑ t : Fin T, (pBStar t) ^ 2 =
      (∑ t : Fin T, (2 * P.bessWeight * pBStar t) * (pB t - pBStar t)) +
        P.bessWeight * ∑ t : Fin T, (pB t - pBStar t) ^ 2 := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; ring

private lemma shiftCost_sub_eq (P : ProsumerParams N T) (pS pSStar : Fin T → ℝ) :
    P.shiftWeight * ∑ s : Fin T, (shiftState P pS s.succ) ^ 2 -
      P.shiftWeight * ∑ s : Fin T, (shiftState P pSStar s.succ) ^ 2 =
      (∑ t : Fin T,
        (∑ s : Fin T with t ≤ s, 2 * P.shiftWeight * shiftState P pSStar s.succ) *
          (pS t - pSStar t)) +
        P.shiftWeight * ∑ s : Fin T,
          (shiftState P pS s.succ - shiftState P pSStar s.succ) ^ 2 := by
  have hdiff : ∀ s : Fin T, shiftState P pS s.succ - shiftState P pSStar s.succ =
      ∑ t : Fin T with t ≤ s, (pS t - pSStar t) := fun s ↦ by
    rw [shiftState_def, shiftState_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hsplit : P.shiftWeight * ∑ s : Fin T, (shiftState P pS s.succ) ^ 2 -
      P.shiftWeight * ∑ s : Fin T, (shiftState P pSStar s.succ) ^ 2 =
      (∑ s : Fin T, (2 * P.shiftWeight * shiftState P pSStar s.succ) *
        (shiftState P pS s.succ - shiftState P pSStar s.succ)) +
        P.shiftWeight * ∑ s : Fin T,
          (shiftState P pS s.succ - shiftState P pSStar s.succ) ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; ring
  rw [hsplit]; simp_rw [hdiff]; rw [sum_le_swap]

private lemma socLag_sub_eq (P : ProsumerParams N T) (mul : LowerLevelMultipliers N T)
    (pB pBStar : Fin T → ℝ) :
    (∑ s : Fin T, mul.muSocLo s * (P.minSoC - bessSoC P pB s.succ)) -
      (∑ s : Fin T, mul.muSocLo s * (P.minSoC - bessSoC P pBStar s.succ)) +
      ((∑ s : Fin T, mul.muSocHi s * (bessSoC P pB s.succ - P.maxSoC)) -
        (∑ s : Fin T, mul.muSocHi s * (bessSoC P pBStar s.succ - P.maxSoC))) =
      ∑ t : Fin T,
        (∑ s : Fin T with t ≤ s, P.bessEff * (mul.muSocHi s - mul.muSocLo s)) *
          (pB t - pBStar t) := by
  have hdiff : ∀ s : Fin T, bessSoC P pB s.succ - bessSoC P pBStar s.succ =
      P.bessEff * ∑ t : Fin T with t ≤ s, (pB t - pBStar t) := fun s ↦ by
    rw [bessSoC_def, bessSoC_def, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    rfl
  rw [← sum_le_swap]; simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hd := hdiff s; linear_combination (mul.muSocHi s - mul.muSocLo s) * hd

private lemma lag_nonquad_sub_eq (P : ProsumerParams N T) (Y : PriceScenario N T)
    (mul : LowerLevelMultipliers N T) (z zStar : ProsumerSchedule N T) :
    (lowerLevelLagrangian P Y mul z -
      P.bessWeight * ∑ t : Fin T, (z.bessPower t) ^ 2 -
      P.shiftWeight * ∑ s : Fin T, (shiftState P z.shiftPower s.succ) ^ 2) -
    (lowerLevelLagrangian P Y mul zStar -
      P.bessWeight * ∑ t : Fin T, (zStar.bessPower t) ^ 2 -
      P.shiftWeight * ∑ s : Fin T, (shiftState P zStar.shiftPower s.succ) ^ 2) =
      (∑ t : Fin T, (Y.dayAheadPrice t - mul.muBalance t - mul.muDaLo t + mul.muDaHi t) *
        (z.dayAheadGrid t - zStar.dayAheadGrid t)) +
      (∑ t : Fin T, (Y.realTimePrice t - mul.muBalance t - mul.muRtLo t + mul.muRtHi t) *
        (z.realTimeGrid t - zStar.realTimeGrid t)) +
      (∑ m ∈ P.neighbors, ∑ t : Fin T,
        (Y.p2pPrice m t - mul.muBalance t - mul.muP2pLo m t + mul.muP2pHi m t +
          mul.lambdaRecip m t) * (z.p2pTrade m t - zStar.p2pTrade m t)) +
      (∑ t : Fin T, (mul.muBalance t - (∑ m ∈ P.neighbors, mul.muP2pHi m t) +
        (∑ s : Fin T with t ≤ s, P.bessEff * (mul.muSocHi s - mul.muSocLo s)) -
        mul.muBessLo t + mul.muBessHi t) * (z.bessPower t - zStar.bessPower t)) +
      (∑ t : Fin T, (mul.muBalance t + mul.muShiftEnergy * P.timeStep -
        (∑ m ∈ P.neighbors, mul.muP2pHi m t) - mul.muShiftLo t + mul.muShiftHi t) *
        (z.shiftPower t - zStar.shiftPower t)) := by
  have hbal_p2p : (∑ t : Fin T, mul.muBalance t * ∑ m ∈ P.neighbors, z.p2pTrade m t) -
      (∑ t : Fin T, mul.muBalance t * ∑ m ∈ P.neighbors, zStar.p2pTrade m t) =
      ∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muBalance t * (z.p2pTrade m t - zStar.p2pTrade m t) := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∀ t : Fin T, mul.muBalance t * (∑ m ∈ P.neighbors, z.p2pTrade m t) -
        mul.muBalance t * (∑ m ∈ P.neighbors, zStar.p2pTrade m t) =
        ∑ m ∈ P.neighbors, mul.muBalance t * (z.p2pTrade m t - zStar.p2pTrade m t) := fun t ↦ by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [h1]; exact Finset.sum_comm
  have hp2p_hi :
      (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pHi m t * (z.bessPower t + z.shiftPower t)) -
      (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pHi m t * (zStar.bessPower t + zStar.shiftPower t)) =
      (∑ t : Fin T, (∑ m ∈ P.neighbors, mul.muP2pHi m t) * (z.bessPower t - zStar.bessPower t)) +
        (∑ t : Fin T, (∑ m ∈ P.neighbors, mul.muP2pHi m t) *
          (z.shiftPower t - zStar.shiftPower t)) := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∀ m ∈ P.neighbors,
        (∑ t : Fin T, mul.muP2pHi m t * (z.bessPower t + z.shiftPower t)) -
          (∑ t : Fin T, mul.muP2pHi m t * (zStar.bessPower t + zStar.shiftPower t)) =
        ∑ t : Fin T, (mul.muP2pHi m t * (z.bessPower t - zStar.bessPower t) +
          mul.muP2pHi m t * (z.shiftPower t - zStar.shiftPower t)) := fun m _ ↦ by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  have hda :
      (∑ t : Fin T, Y.dayAheadPrice t * z.dayAheadGrid t) -
        (∑ t : Fin T, Y.dayAheadPrice t * zStar.dayAheadGrid t) -
        ((∑ t : Fin T, mul.muBalance t * z.dayAheadGrid t) -
          (∑ t : Fin T, mul.muBalance t * zStar.dayAheadGrid t)) +
        ((∑ t : Fin T, mul.muDaLo t * (P.minDayAheadGrid t - z.dayAheadGrid t)) -
          (∑ t : Fin T, mul.muDaLo t * (P.minDayAheadGrid t - zStar.dayAheadGrid t))) +
        ((∑ t : Fin T, mul.muDaHi t * (z.dayAheadGrid t - P.maxDayAheadGrid t)) -
          (∑ t : Fin T, mul.muDaHi t * (zStar.dayAheadGrid t - P.maxDayAheadGrid t))) =
        ∑ t : Fin T, (Y.dayAheadPrice t - mul.muBalance t - mul.muDaLo t + mul.muDaHi t) *
          (z.dayAheadGrid t - zStar.dayAheadGrid t) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
  have hrt :
      (∑ t : Fin T, Y.realTimePrice t * z.realTimeGrid t) -
        (∑ t : Fin T, Y.realTimePrice t * zStar.realTimeGrid t) -
        ((∑ t : Fin T, mul.muBalance t * z.realTimeGrid t) -
          (∑ t : Fin T, mul.muBalance t * zStar.realTimeGrid t)) +
        ((∑ t : Fin T, mul.muRtLo t * (P.minRealTimeGrid t - z.realTimeGrid t)) -
          (∑ t : Fin T, mul.muRtLo t * (P.minRealTimeGrid t - zStar.realTimeGrid t))) +
        ((∑ t : Fin T, mul.muRtHi t * (z.realTimeGrid t - P.maxRealTimeGrid t)) -
          (∑ t : Fin T, mul.muRtHi t * (zStar.realTimeGrid t - P.maxRealTimeGrid t))) =
        ∑ t : Fin T, (Y.realTimePrice t - mul.muBalance t - mul.muRtLo t + mul.muRtHi t) *
          (z.realTimeGrid t - zStar.realTimeGrid t) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
  have hp2p :
      (∑ m ∈ P.neighbors, ∑ t : Fin T, Y.p2pPrice m t * z.p2pTrade m t) -
        (∑ m ∈ P.neighbors, ∑ t : Fin T, Y.p2pPrice m t * zStar.p2pTrade m t) -
        ((∑ t : Fin T, mul.muBalance t * ∑ m ∈ P.neighbors, z.p2pTrade m t) -
          (∑ t : Fin T, mul.muBalance t * ∑ m ∈ P.neighbors, zStar.p2pTrade m t)) +
        ((∑ m ∈ P.neighbors, ∑ t : Fin T, mul.lambdaRecip m t * z.p2pTrade m t) -
          (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.lambdaRecip m t * zStar.p2pTrade m t)) +
        ((∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pLo m t * (-P.pvGen t - z.p2pTrade m t)) -
          (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pLo m t * (-P.pvGen t - zStar.p2pTrade m t))) +
        ((∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pHi m t * z.p2pTrade m t) -
          (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pHi m t * zStar.p2pTrade m t)) =
        ∑ m ∈ P.neighbors, ∑ t : Fin T,
          (Y.p2pPrice m t - mul.muBalance t - mul.muP2pLo m t + mul.muP2pHi m t +
            mul.lambdaRecip m t) * (z.p2pTrade m t - zStar.p2pTrade m t) := by
    rw [hbal_p2p]; simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_; ring
  have hbess :
      (∑ t : Fin T, mul.muBalance t * z.bessPower t) -
        (∑ t : Fin T, mul.muBalance t * zStar.bessPower t) -
        (∑ t : Fin T, (∑ m ∈ P.neighbors, mul.muP2pHi m t) * (z.bessPower t - zStar.bessPower t)) +
        (∑ t : Fin T, (∑ s : Fin T with t ≤ s, P.bessEff * (mul.muSocHi s - mul.muSocLo s)) *
          (z.bessPower t - zStar.bessPower t)) +
        ((∑ t : Fin T, mul.muBessLo t * (0 - z.bessPower t)) -
          (∑ t : Fin T, mul.muBessLo t * (0 - zStar.bessPower t))) +
        ((∑ t : Fin T, mul.muBessHi t * (z.bessPower t - P.maxBessPower)) -
          (∑ t : Fin T, mul.muBessHi t * (zStar.bessPower t - P.maxBessPower))) =
        ∑ t : Fin T, (mul.muBalance t - (∑ m ∈ P.neighbors, mul.muP2pHi m t) +
          (∑ s : Fin T with t ≤ s, P.bessEff * (mul.muSocHi s - mul.muSocLo s)) -
          mul.muBessLo t + mul.muBessHi t) * (z.bessPower t - zStar.bessPower t) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
  have hshift :
      (∑ t : Fin T, mul.muBalance t * z.shiftPower t) -
        (∑ t : Fin T, mul.muBalance t * zStar.shiftPower t) +
        (mul.muShiftEnergy * ((∑ t : Fin T, z.shiftPower t * P.timeStep) - P.totalShiftEnergy) -
          mul.muShiftEnergy *
            ((∑ t : Fin T, zStar.shiftPower t * P.timeStep) - P.totalShiftEnergy)) -
        (∑ t : Fin T,
          (∑ m ∈ P.neighbors, mul.muP2pHi m t) * (z.shiftPower t - zStar.shiftPower t)) +
        ((∑ t : Fin T, mul.muShiftLo t * (-P.maxShiftPower - z.shiftPower t)) -
          (∑ t : Fin T, mul.muShiftLo t * (-P.maxShiftPower - zStar.shiftPower t))) +
        ((∑ t : Fin T, mul.muShiftHi t * (z.shiftPower t - P.maxShiftPower)) -
          (∑ t : Fin T, mul.muShiftHi t * (zStar.shiftPower t - P.maxShiftPower))) =
        ∑ t : Fin T, (mul.muBalance t + mul.muShiftEnergy * P.timeStep -
          (∑ m ∈ P.neighbors, mul.muP2pHi m t) - mul.muShiftLo t + mul.muShiftHi t) *
          (z.shiftPower t - zStar.shiftPower t) := by
    rw [← mul_sub, sub_sub_sub_cancel_right]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
  have hbal_split (w : ProsumerSchedule N T) :
      (∑ t : Fin T, mul.muBalance t *
        (P.mustRunLoad t + w.bessPower t + w.shiftPower t -
          (w.dayAheadGrid t + w.realTimeGrid t + P.pvGen t + totalP2PTrade P.neighbors w t))) =
        (∑ t : Fin T, mul.muBalance t * (P.mustRunLoad t - P.pvGen t)) +
          (∑ t : Fin T, mul.muBalance t * w.bessPower t) +
          (∑ t : Fin T, mul.muBalance t * w.shiftPower t) -
          (∑ t : Fin T, mul.muBalance t * w.dayAheadGrid t) -
          (∑ t : Fin T, mul.muBalance t * w.realTimeGrid t) -
          (∑ t : Fin T, mul.muBalance t * ∑ m ∈ P.neighbors, w.p2pTrade m t) := by
    simp only [totalP2PTrade_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
  have hp2p_split (w : ProsumerSchedule N T) :
      (∑ m ∈ P.neighbors, ∑ t : Fin T,
        mul.muP2pHi m t * (w.p2pTrade m t - (w.bessPower t + w.shiftPower t))) =
        (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pHi m t * w.p2pTrade m t) -
          (∑ m ∈ P.neighbors, ∑ t : Fin T, mul.muP2pHi m t * (w.bessPower t + w.shiftPower t)) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_; ring
  simp only [lowerLevelLagrangian_def, prosumerTotalCost_def, energyTradingCost_eq_sum,
    bessDegradationCost_eq_sum, shiftDiscomfortCost_eq_sum]
  rw [hbal_split z, hbal_split zStar, hp2p_split z, hp2p_split zStar]
  linarith [hda, hrt, hp2p, hbess, hshift, hp2p_hi, socLag_sub_eq P mul z.bessPower zStar.bessPower]

/-- Exact quadratic Bregman identity for `lowerLevelLagrangian` at any stationary schedule
`zStar`: all linear terms cancel identically, leaving only the nonnegative weighted quadratic
BESS and shiftable-load state residuals. -/
theorem lowerLevelLagrangian_sub_eq_quad {P : ProsumerParams N T} {Y : PriceScenario N T}
    {mul : LowerLevelMultipliers N T} {zStar : ProsumerSchedule N T}
    (hstat : IsLowerLevelStationary P Y mul zStar) (z : ProsumerSchedule N T) :
    lowerLevelLagrangian P Y mul z - lowerLevelLagrangian P Y mul zStar =
      P.bessWeight * ∑ t : Fin T, (z.bessPower t - zStar.bessPower t) ^ 2 +
        P.shiftWeight * ∑ s : Fin T,
          (shiftState P z.shiftPower s.succ - shiftState P zStar.shiftPower s.succ) ^ 2 := by
  rcases hstat with ⟨hda_st, hrt_st, hp2p_st, hbess_st, hshift_st⟩
  have hda0 : (∑ t : Fin T, (Y.dayAheadPrice t - mul.muBalance t - mul.muDaLo t + mul.muDaHi t) *
      (z.dayAheadGrid t - zStar.dayAheadGrid t)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hda_st t, zero_mul]
  have hrt0 : (∑ t : Fin T, (Y.realTimePrice t - mul.muBalance t - mul.muRtLo t + mul.muRtHi t) *
      (z.realTimeGrid t - zStar.realTimeGrid t)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hrt_st t, zero_mul]
  have hp2p0 : (∑ m ∈ P.neighbors, ∑ t : Fin T,
      (Y.p2pPrice m t - mul.muBalance t - mul.muP2pLo m t + mul.muP2pHi m t +
        mul.lambdaRecip m t) * (z.p2pTrade m t - zStar.p2pTrade m t)) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun t _ ↦ by rw [hp2p_st m hm t, zero_mul]
  have hbess0 : (∑ t : Fin T, (mul.muBalance t - (∑ m ∈ P.neighbors, mul.muP2pHi m t) +
      (∑ s : Fin T with t ≤ s, P.bessEff * (mul.muSocHi s - mul.muSocLo s)) -
      mul.muBessLo t + mul.muBessHi t) * (z.bessPower t - zStar.bessPower t)) +
      (∑ t : Fin T, (2 * P.bessWeight * zStar.bessPower t) *
        (z.bessPower t - zStar.bessPower t)) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    linear_combination hbess_st t * (z.bessPower t - zStar.bessPower t)
  have hshift0 : (∑ t : Fin T, (mul.muBalance t + mul.muShiftEnergy * P.timeStep -
      (∑ m ∈ P.neighbors, mul.muP2pHi m t) - mul.muShiftLo t + mul.muShiftHi t) *
      (z.shiftPower t - zStar.shiftPower t)) +
      (∑ t : Fin T,
        (∑ s : Fin T with t ≤ s, 2 * P.shiftWeight * shiftState P zStar.shiftPower s.succ) *
          (z.shiftPower t - zStar.shiftPower t)) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    linear_combination hshift_st t * (z.shiftPower t - zStar.shiftPower t)
  linarith [lag_nonquad_sub_eq P Y mul z zStar, bessCost_sub_eq P z.bessPower zStar.bessPower,
    shiftCost_sub_eq P z.shiftPower zStar.shiftPower, hda0, hrt0, hp2p0, hbess0, hshift0]

/-- Convexity of the lower-level Lagrangian at any stationary schedule `zStar`. -/
theorem lowerLevelLagrangian_le_of_stationary {P : ProsumerParams N T} {Y : PriceScenario N T}
    {mul : LowerLevelMultipliers N T} {zStar : ProsumerSchedule N T}
    (hstat : IsLowerLevelStationary P Y mul zStar) (hb_wt : 0 ≤ P.bessWeight)
    (hs_wt : 0 ≤ P.shiftWeight) (z : ProsumerSchedule N T) :
    lowerLevelLagrangian P Y mul zStar ≤ lowerLevelLagrangian P Y mul z := by
  have hquad := lowerLevelLagrangian_sub_eq_quad hstat z
  have h1 : 0 ≤ P.bessWeight * ∑ t : Fin T, (z.bessPower t - zStar.bessPower t) ^ 2 :=
    mul_nonneg hb_wt (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
  have h2 : 0 ≤ P.shiftWeight * ∑ s : Fin T,
      (shiftState P z.shiftPower s.succ - shiftState P zStar.shiftPower s.succ) ^ 2 :=
    mul_nonneg hs_wt (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)
  linarith

/-- KKT Global Optimality Theorem (single prosumer): under convex degradation and discomfort
weights (`0 ≤ P.bessWeight`, `0 ≤ P.shiftWeight`), any KKT point `(zStar, mul)` with vanishing
coupling multipliers `mul.lambdaRecip` on `P.neighbors` is a global minimizer of
`prosumerTotalCost P Y` over `localFeasibleSet P`. -/
theorem IsLowerLevelKKT.isMinOn_prosumerTotalCost {P : ProsumerParams N T} {Y : PriceScenario N T}
    {mul : LowerLevelMultipliers N T} {zStar : ProsumerSchedule N T}
    (hkkt : IsLowerLevelKKT P Y mul zStar) (hb_wt : 0 ≤ P.bessWeight)
    (hs_wt : 0 ≤ P.shiftWeight)
    (hrecip : ∀ m ∈ P.neighbors, ∀ t : Fin T, mul.lambdaRecip m t = 0) :
    IsMinOn (prosumerTotalCost P Y) (localFeasibleSet P) zStar := by
  intro z hz; rcases hkkt with ⟨hfeas, hdual, hcomp, hstat⟩
  calc prosumerTotalCost P Y zStar
      = lowerLevelLagrangian P Y mul zStar :=
        (lowerLevelLagrangian_eq_prosumerTotalCost hfeas hcomp hrecip).symm
    _ ≤ lowerLevelLagrangian P Y mul z :=
        lowerLevelLagrangian_le_of_stationary hstat hb_wt hs_wt z
    _ ≤ prosumerTotalCost P Y z :=
        lowerLevelLagrangian_le_prosumerTotalCost hz hdual hrecip

private lemma community_coupling_sum_eq_zero [Fintype N] (C : CommunityNetwork N T)
    {mul : N → LowerLevelMultipliers N T} {z : N → ProsumerSchedule N T}
    (hrec : IsReciprocalTrade C.params z)
    (hrecip_symm : ∀ n : N, ∀ m ∈ (C.params n).neighbors, ∀ t : Fin T,
      (mul n).lambdaRecip m t = (mul m).lambdaRecip n t) :
    (∑ n : N, ∑ m ∈ (C.params n).neighbors, ∑ t : Fin T,
      (mul n).lambdaRecip m t * (z n).p2pTrade m t) = 0 := by
  classical
  have hind : ∀ n : N, (∑ m ∈ (C.params n).neighbors, ∑ t : Fin T,
      (mul n).lambdaRecip m t * (z n).p2pTrade m t) =
      ∑ m : N, ∑ t : Fin T,
        if m ∈ (C.params n).neighbors then (mul n).lambdaRecip m t * (z n).p2pTrade m t else 0 :=
    fun n ↦ by
      have hf : ((Finset.univ : Finset N).filter (· ∈ (C.params n).neighbors)) =
          (C.params n).neighbors := by ext m; simp
      conv_lhs => rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp
  simp_rw [hind]
  have hdouble :
      (∑ n : N, ∑ m : N, ∑ t : Fin T,
        if m ∈ (C.params n).neighbors then (mul n).lambdaRecip m t * (z n).p2pTrade m t else 0) +
        (∑ n : N, ∑ m : N, ∑ t : Fin T,
          if m ∈ (C.params n).neighbors then
            (mul n).lambdaRecip m t * (z n).p2pTrade m t else 0) = 0 := by
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hmn : m ∈ (C.params n).neighbors
    · have hnm : n ∈ (C.params m).neighbors := (C.symm_neighbors n m).mp hmn
      simp only [hmn, hnm, ↓reduceIte, hrecip_symm n m hmn t]
      linear_combination (mul m).lambdaRecip n t * hrec n m hmn t
    · have hnm : n ∉ (C.params m).neighbors := fun h ↦ hmn ((C.symm_neighbors n m).mpr h)
      simp [hmn, hnm]
  linarith

/-- KKT Global Optimality Theorem (coupled community): if every prosumer satisfies
`IsLowerLevelKKT` with symmetric P2P coupling multipliers
`(mul n).lambdaRecip m t = (mul m).lambdaRecip n t` and `zStar` satisfies bilateral reciprocity,
then `zStar` is a global social-cost minimizer over `coupledFeasibleSet C.params`. -/
theorem IsLowerLevelKKT.isMinOn_communityTotalCost [Fintype N] (C : CommunityNetwork N T)
    {Y : N → PriceScenario N T} {mul : N → LowerLevelMultipliers N T}
    {zStar : N → ProsumerSchedule N T}
    (hkkt : ∀ n : N, IsLowerLevelKKT (C.params n) (Y n) (mul n) (zStar n))
    (hrecStar : IsReciprocalTrade C.params zStar)
    (hb_wt : ∀ n : N, 0 ≤ (C.params n).bessWeight)
    (hs_wt : ∀ n : N, 0 ≤ (C.params n).shiftWeight)
    (hrecip_symm : ∀ n : N, ∀ m ∈ (C.params n).neighbors, ∀ t : Fin T,
      (mul n).lambdaRecip m t = (mul m).lambdaRecip n t) :
    IsMinOn (communityTotalCost C.params Y) (coupledFeasibleSet C.params) zStar := by
  intro z hz; rw [mem_coupledFeasibleSet_iff] at hz
  have heq_star : communityTotalCost C.params Y zStar =
      ∑ n : N, lowerLevelLagrangian (C.params n) (Y n) (mul n) (zStar n) := by
    rw [communityTotalCost_def]
    have hsum : (∑ n : N, prosumerTotalCost (C.params n) (Y n) (zStar n)) +
        (∑ n : N, ∑ m ∈ (C.params n).neighbors, ∑ t : Fin T,
          (mul n).lambdaRecip m t * (zStar n).p2pTrade m t) =
        ∑ n : N, lowerLevelLagrangian (C.params n) (Y n) (mul n) (zStar n) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ (lowerLevelLagrangian_eq_prosumerTotalCost_add_recip
        (Y := Y n) (hkkt n).1 (hkkt n).2.2.1).symm
    linarith [community_coupling_sum_eq_zero C hrecStar hrecip_symm]
  have hle_z : (∑ n : N, lowerLevelLagrangian (C.params n) (Y n) (mul n) (z n)) ≤
      communityTotalCost C.params Y z := by
    rw [communityTotalCost_def]
    have hsum : (∑ n : N, lowerLevelLagrangian (C.params n) (Y n) (mul n) (z n)) ≤
        (∑ n : N, prosumerTotalCost (C.params n) (Y n) (z n)) +
          (∑ n : N, ∑ m ∈ (C.params n).neighbors, ∑ t : Fin T,
            (mul n).lambdaRecip m t * (z n).p2pTrade m t) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦
        lowerLevelLagrangian_le_prosumerTotalCost_add_recip (Y := Y n) (hz.1 n) (hkkt n).2.1
    linarith [community_coupling_sum_eq_zero C hz.2 hrecip_symm]
  calc communityTotalCost C.params Y zStar
      = ∑ n : N, lowerLevelLagrangian (C.params n) (Y n) (mul n) (zStar n) := heq_star
    _ ≤ ∑ n : N, lowerLevelLagrangian (C.params n) (Y n) (mul n) (z n) :=
        Finset.sum_le_sum fun n _ ↦
          lowerLevelLagrangian_le_of_stationary (hkkt n).2.2.2 (hb_wt n) (hs_wt n) (z n)
    _ ≤ communityTotalCost C.params Y z := hle_z

end LowerLevelKKT

section BigMLinearization

variable {N : Type*} {T : ℕ}

/-- Big-$M$ upper bounds `M_μ ≥ 0` on all twelve inequality dual multiplier families. -/
@[ext]
structure ProsumerBigMBounds (N : Type*) (T : ℕ) where
  /-- Dual Big-$M$ bound for lower day-ahead main-grid import multiplier. -/
  mDaLo : Fin T → ℝ
  /-- Dual Big-$M$ bound for upper day-ahead main-grid import multiplier. -/
  mDaHi : Fin T → ℝ
  /-- Dual Big-$M$ bound for lower real-time main-grid import multiplier. -/
  mRtLo : Fin T → ℝ
  /-- Dual Big-$M$ bound for upper real-time main-grid import multiplier. -/
  mRtHi : Fin T → ℝ
  /-- Dual Big-$M$ bound for lower P2P anti-arbitrage multiplier. -/
  mP2pLo : N → Fin T → ℝ
  /-- Dual Big-$M$ bound for upper P2P anti-arbitrage multiplier. -/
  mP2pHi : N → Fin T → ℝ
  /-- Dual Big-$M$ bound for minimum battery state-of-charge multiplier. -/
  mSocLo : Fin T → ℝ
  /-- Dual Big-$M$ bound for maximum battery state-of-charge multiplier. -/
  mSocHi : Fin T → ℝ
  /-- Dual Big-$M$ bound for lower battery charging power multiplier. -/
  mBessLo : Fin T → ℝ
  /-- Dual Big-$M$ bound for upper battery charging power multiplier. -/
  mBessHi : Fin T → ℝ
  /-- Dual Big-$M$ bound for lower shiftable-load power multiplier. -/
  mShiftLo : Fin T → ℝ
  /-- Dual Big-$M$ bound for upper shiftable-load power multiplier. -/
  mShiftHi : Fin T → ℝ

/-- Nonnegativity of all twelve dual multiplier Big-$M$ upper bounds. -/
def ProsumerBigMBounds.IsNonneg (M : ProsumerBigMBounds N T) : Prop :=
  (∀ t : Fin T, 0 ≤ M.mDaLo t ∧ 0 ≤ M.mDaHi t) ∧
    (∀ t : Fin T, 0 ≤ M.mRtLo t ∧ 0 ≤ M.mRtHi t) ∧
    (∀ m : N, ∀ t : Fin T, 0 ≤ M.mP2pLo m t ∧ 0 ≤ M.mP2pHi m t) ∧
    (∀ t : Fin T, 0 ≤ M.mSocLo t ∧ 0 ≤ M.mSocHi t) ∧
    (∀ t : Fin T, 0 ≤ M.mBessLo t ∧ 0 ≤ M.mBessHi t) ∧
    (∀ t : Fin T, 0 ≤ M.mShiftLo t ∧ 0 ≤ M.mShiftHi t)

/-- Dual multiplier upper-bound validity `μ ≤ M_μ` across all twelve inequality multiplier
families on `neighbors`. -/
def ProsumerBigMBounds.BoundsMultipliers (M : ProsumerBigMBounds N T) (neighbors : Finset N)
    (mul : LowerLevelMultipliers N T) : Prop :=
  (∀ t : Fin T, mul.muDaLo t ≤ M.mDaLo t ∧ mul.muDaHi t ≤ M.mDaHi t) ∧
    (∀ t : Fin T, mul.muRtLo t ≤ M.mRtLo t ∧ mul.muRtHi t ≤ M.mRtHi t) ∧
    (∀ m ∈ neighbors, ∀ t : Fin T,
      mul.muP2pLo m t ≤ M.mP2pLo m t ∧ mul.muP2pHi m t ≤ M.mP2pHi m t) ∧
    (∀ t : Fin T, mul.muSocLo t ≤ M.mSocLo t ∧ mul.muSocHi t ≤ M.mSocHi t) ∧
    (∀ t : Fin T, mul.muBessLo t ≤ M.mBessLo t ∧ mul.muBessHi t ≤ M.mBessHi t) ∧
    (∀ t : Fin T, mul.muShiftLo t ≤ M.mShiftLo t ∧ mul.muShiftHi t ≤ M.mShiftHi t)

/-- Binary MILP disjunction indicator variables for all twelve complementarity pairs. -/
@[ext]
structure ProsumerComplBinaries (N : Type*) (T : ℕ) where
  /-- Binary indicator for lower day-ahead main-grid import complementarity. -/
  bDaLo : Fin T → ℝ
  /-- Binary indicator for upper day-ahead main-grid import complementarity. -/
  bDaHi : Fin T → ℝ
  /-- Binary indicator for lower real-time main-grid import complementarity. -/
  bRtLo : Fin T → ℝ
  /-- Binary indicator for upper real-time main-grid import complementarity. -/
  bRtHi : Fin T → ℝ
  /-- Binary indicator for lower P2P anti-arbitrage complementarity. -/
  bP2pLo : N → Fin T → ℝ
  /-- Binary indicator for upper P2P anti-arbitrage complementarity. -/
  bP2pHi : N → Fin T → ℝ
  /-- Binary indicator for minimum battery state-of-charge complementarity. -/
  bSocLo : Fin T → ℝ
  /-- Binary indicator for maximum battery state-of-charge complementarity. -/
  bSocHi : Fin T → ℝ
  /-- Binary indicator for lower battery charging power complementarity. -/
  bBessLo : Fin T → ℝ
  /-- Binary indicator for upper battery charging power complementarity. -/
  bBessHi : Fin T → ℝ
  /-- Binary indicator for lower shiftable-load power complementarity. -/
  bShiftLo : Fin T → ℝ
  /-- Binary indicator for upper shiftable-load power complementarity. -/
  bShiftHi : Fin T → ℝ

/-- Binary integrality `b ∈ {0, 1}` across all twelve indicator families. -/
def ProsumerComplBinaries.IsBinary (b : ProsumerComplBinaries N T) (neighbors : Finset N) : Prop :=
  (∀ t : Fin T, Optimization.IsBinary (b.bDaLo t) ∧ Optimization.IsBinary (b.bDaHi t)) ∧
    (∀ t : Fin T, Optimization.IsBinary (b.bRtLo t) ∧ Optimization.IsBinary (b.bRtHi t)) ∧
    (∀ m ∈ neighbors, ∀ t : Fin T,
      Optimization.IsBinary (b.bP2pLo m t) ∧ Optimization.IsBinary (b.bP2pHi m t)) ∧
    (∀ t : Fin T, Optimization.IsBinary (b.bSocLo t) ∧ Optimization.IsBinary (b.bSocHi t)) ∧
    (∀ t : Fin T, Optimization.IsBinary (b.bBessLo t) ∧ Optimization.IsBinary (b.bBessHi t)) ∧
    (∀ t : Fin T, Optimization.IsBinary (b.bShiftLo t) ∧ Optimization.IsBinary (b.bShiftHi t))

/-- Exact Fortuny-Amat--McCarl Big-$M$ MILP linearization of all twelve lower-level prosumer
complementarity conditions using `Optimization.SatisfiesComplBigM` and exact primal interval
widths. -/
def SatisfiesProsumerComplBigM (P : ProsumerParams N T) (M : ProsumerBigMBounds N T)
    (mul : LowerLevelMultipliers N T) (z : ProsumerSchedule N T)
    (b : ProsumerComplBinaries N T) : Prop :=
  (∀ t : Fin T,
      SatisfiesComplBigM (M.mDaLo t) (P.maxDayAheadGrid t - P.minDayAheadGrid t)
        (mul.muDaLo t) (z.dayAheadGrid t - P.minDayAheadGrid t) (b.bDaLo t) ∧
      SatisfiesComplBigM (M.mDaHi t) (P.maxDayAheadGrid t - P.minDayAheadGrid t)
        (mul.muDaHi t) (P.maxDayAheadGrid t - z.dayAheadGrid t) (b.bDaHi t)) ∧
    (∀ t : Fin T,
      SatisfiesComplBigM (M.mRtLo t) (P.maxRealTimeGrid t - P.minRealTimeGrid t)
        (mul.muRtLo t) (z.realTimeGrid t - P.minRealTimeGrid t) (b.bRtLo t) ∧
      SatisfiesComplBigM (M.mRtHi t) (P.maxRealTimeGrid t - P.minRealTimeGrid t)
        (mul.muRtHi t) (P.maxRealTimeGrid t - z.realTimeGrid t) (b.bRtHi t)) ∧
    (∀ m ∈ P.neighbors, ∀ t : Fin T,
      SatisfiesComplBigM (M.mP2pLo m t) (P.pvGen t + P.maxBessPower + P.maxShiftPower)
        (mul.muP2pLo m t) (z.p2pTrade m t + P.pvGen t) (b.bP2pLo m t) ∧
      SatisfiesComplBigM (M.mP2pHi m t) (P.pvGen t + P.maxBessPower + P.maxShiftPower)
        (mul.muP2pHi m t) (z.bessPower t + z.shiftPower t - z.p2pTrade m t) (b.bP2pHi m t)) ∧
    (∀ t : Fin T,
      SatisfiesComplBigM (M.mSocLo t) (P.maxSoC - P.minSoC)
        (mul.muSocLo t) (bessSoC P z.bessPower t.succ - P.minSoC) (b.bSocLo t) ∧
      SatisfiesComplBigM (M.mSocHi t) (P.maxSoC - P.minSoC)
        (mul.muSocHi t) (P.maxSoC - bessSoC P z.bessPower t.succ) (b.bSocHi t)) ∧
    (∀ t : Fin T,
      SatisfiesComplBigM (M.mBessLo t) P.maxBessPower
        (mul.muBessLo t) (z.bessPower t) (b.bBessLo t) ∧
      SatisfiesComplBigM (M.mBessHi t) P.maxBessPower
        (mul.muBessHi t) (P.maxBessPower - z.bessPower t) (b.bBessHi t)) ∧
    (∀ t : Fin T,
      SatisfiesComplBigM (M.mShiftLo t) (2 * P.maxShiftPower)
        (mul.muShiftLo t) (z.shiftPower t + P.maxShiftPower) (b.bShiftLo t) ∧
      SatisfiesComplBigM (M.mShiftHi t) (2 * P.maxShiftPower)
        (mul.muShiftHi t) (P.maxShiftPower - z.shiftPower t) (b.bShiftHi t))

/-- Canonical binary indicator witness built coordinatewise via `Optimization.complBigMBinary`. -/
noncomputable def prosumerComplBinariesWitness (mul : LowerLevelMultipliers N T) :
    ProsumerComplBinaries N T where
  bDaLo t := complBigMBinary (mul.muDaLo t); bDaHi t := complBigMBinary (mul.muDaHi t)
  bRtLo t := complBigMBinary (mul.muRtLo t); bRtHi t := complBigMBinary (mul.muRtHi t)
  bP2pLo m t := complBigMBinary (mul.muP2pLo m t); bP2pHi m t := complBigMBinary (mul.muP2pHi m t)
  bSocLo t := complBigMBinary (mul.muSocLo t); bSocHi t := complBigMBinary (mul.muSocHi t)
  bBessLo t := complBigMBinary (mul.muBessLo t); bBessHi t := complBigMBinary (mul.muBessHi t)
  bShiftLo t := complBigMBinary (mul.muShiftLo t); bShiftHi t := complBigMBinary (mul.muShiftHi t)

/-- Exact MILP Big-$M$ complementarity equivalence for the lower-level prosumer KKT system:
given a primal-feasible schedule `z` and nonnegative multiplier Big-$M$ bounds `M`, binary
indicators `b` satisfying `SatisfiesProsumerComplBigM P M mul z b` exist if and only if `mul` is
dual-feasible, satisfies complementary slackness with `z`, and respects the Big-$M$ bounds `M`. -/
theorem exists_binary_satisfiesProsumerComplBigM_iff {P : ProsumerParams N T}
    {M : ProsumerBigMBounds N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    (hfeas : IsProsumerFeasible P z) (hM : M.IsNonneg) :
    (∃ b : ProsumerComplBinaries N T,
        b.IsBinary P.neighbors ∧ SatisfiesProsumerComplBigM P M mul z b) ↔
      mul.IsDualFeasible P.neighbors ∧ mul.IsComplementary P z ∧
        M.BoundsMultipliers P.neighbors mul := by
  rcases hfeas with ⟨_, ⟨hsoc, hpb⟩, ⟨_, hps⟩, harb, hda, hrt, _⟩
  rcases hM with ⟨hMDa, hMRt, hMP2p, hMSoc, hMBess, hMShift⟩
  constructor
  · rintro ⟨b, ⟨hbDa, hbRt, hbP2p, hbSoc, hbBess, hbShift⟩,
      ⟨hsDa, hsRt, hsP2p, hsSoc, hsBess, hsShift⟩⟩
    exact ⟨⟨fun t ↦ ⟨(hsDa t).1.u_nonneg, (hsDa t).2.u_nonneg⟩,
        fun t ↦ ⟨(hsRt t).1.u_nonneg, (hsRt t).2.u_nonneg⟩,
        fun m hm t ↦ ⟨(hsP2p m hm t).1.u_nonneg, (hsP2p m hm t).2.u_nonneg⟩,
        fun t ↦ ⟨(hsSoc t).1.u_nonneg, (hsSoc t).2.u_nonneg⟩,
        fun t ↦ ⟨(hsBess t).1.u_nonneg, (hsBess t).2.u_nonneg⟩,
        fun t ↦ ⟨(hsShift t).1.u_nonneg, (hsShift t).2.u_nonneg⟩⟩,
      ⟨fun t ↦ ⟨by linear_combination -(hsDa t).1.mul_eq_zero (hbDa t).1,
          by linear_combination -(hsDa t).2.mul_eq_zero (hbDa t).2⟩,
        fun t ↦ ⟨by linear_combination -(hsRt t).1.mul_eq_zero (hbRt t).1,
          by linear_combination -(hsRt t).2.mul_eq_zero (hbRt t).2⟩,
        fun m hm t ↦ ⟨by linear_combination -(hsP2p m hm t).1.mul_eq_zero (hbP2p m hm t).1,
          by linear_combination -(hsP2p m hm t).2.mul_eq_zero (hbP2p m hm t).2⟩,
        fun t ↦ ⟨by linear_combination -(hsSoc t).1.mul_eq_zero (hbSoc t).1,
          by linear_combination -(hsSoc t).2.mul_eq_zero (hbSoc t).2⟩,
        fun t ↦ ⟨by linear_combination -(hsBess t).1.mul_eq_zero (hbBess t).1,
          by linear_combination -(hsBess t).2.mul_eq_zero (hbBess t).2⟩,
        fun t ↦ ⟨by linear_combination -(hsShift t).1.mul_eq_zero (hbShift t).1,
          by linear_combination -(hsShift t).2.mul_eq_zero (hbShift t).2⟩⟩,
      ⟨fun t ↦ ⟨(hsDa t).1.u_le_bound (hMDa t).1 (hbDa t).1.le_one,
          (hsDa t).2.u_le_bound (hMDa t).2 (hbDa t).2.le_one⟩,
        fun t ↦ ⟨(hsRt t).1.u_le_bound (hMRt t).1 (hbRt t).1.le_one,
          (hsRt t).2.u_le_bound (hMRt t).2 (hbRt t).2.le_one⟩,
        fun m hm t ↦ ⟨(hsP2p m hm t).1.u_le_bound (hMP2p m t).1 (hbP2p m hm t).1.le_one,
          (hsP2p m hm t).2.u_le_bound (hMP2p m t).2 (hbP2p m hm t).2.le_one⟩,
        fun t ↦ ⟨(hsSoc t).1.u_le_bound (hMSoc t).1 (hbSoc t).1.le_one,
          (hsSoc t).2.u_le_bound (hMSoc t).2 (hbSoc t).2.le_one⟩,
        fun t ↦ ⟨(hsBess t).1.u_le_bound (hMBess t).1 (hbBess t).1.le_one,
          (hsBess t).2.u_le_bound (hMBess t).2 (hbBess t).2.le_one⟩,
        fun t ↦ ⟨(hsShift t).1.u_le_bound (hMShift t).1 (hbShift t).1.le_one,
          (hsShift t).2.u_le_bound (hMShift t).2 (hbShift t).2.le_one⟩⟩⟩
  · rintro ⟨⟨hmDa, hmRt, hmP2p, hmSoc, hmBess, hmShift⟩,
      ⟨hcDa, hcRt, hcP2p, hcSoc, hcBess, hcShift⟩,
      ⟨hbndDa, hbndRt, hbndP2p, hbndSoc, hbndBess, hbndShift⟩⟩
    refine ⟨prosumerComplBinariesWitness mul,
      ⟨fun _ ↦ ⟨isBinary_complBigMBinary _, isBinary_complBigMBinary _⟩,
       fun _ ↦ ⟨isBinary_complBigMBinary _, isBinary_complBigMBinary _⟩,
       fun _ _ _ ↦ ⟨isBinary_complBigMBinary _, isBinary_complBigMBinary _⟩,
       fun _ ↦ ⟨isBinary_complBigMBinary _, isBinary_complBigMBinary _⟩,
       fun _ ↦ ⟨isBinary_complBigMBinary _, isBinary_complBigMBinary _⟩,
       fun _ ↦ ⟨isBinary_complBigMBinary _, isBinary_complBigMBinary _⟩⟩,
      ⟨fun t ↦ ⟨satisfiesComplBigM_complBigMBinary (hmDa t).1 (by linarith [(hda t).1])
          (hbndDa t).1 (by linarith [(hda t).2]) (by linear_combination -(hcDa t).1),
        satisfiesComplBigM_complBigMBinary (hmDa t).2 (by linarith [(hda t).2])
          (hbndDa t).2 (by linarith [(hda t).1]) (by linear_combination -(hcDa t).2)⟩,
       fun t ↦ ⟨satisfiesComplBigM_complBigMBinary (hmRt t).1 (by linarith [(hrt t).1])
          (hbndRt t).1 (by linarith [(hrt t).2]) (by linear_combination -(hcRt t).1),
        satisfiesComplBigM_complBigMBinary (hmRt t).2 (by linarith [(hrt t).2])
          (hbndRt t).2 (by linarith [(hrt t).1]) (by linear_combination -(hcRt t).2)⟩,
       fun m hm t ↦ ⟨satisfiesComplBigM_complBigMBinary (hmP2p m hm t).1
          (by linarith [(harb m hm t).1]) (hbndP2p m hm t).1
          (by linarith [(harb m hm t).2, (hpb t).2, (hps t).2])
          (by linear_combination -(hcP2p m hm t).1),
        satisfiesComplBigM_complBigMBinary (hmP2p m hm t).2
          (by linarith [(harb m hm t).2]) (hbndP2p m hm t).2
          (by linarith [(harb m hm t).1, (hpb t).2, (hps t).2])
          (by linear_combination -(hcP2p m hm t).2)⟩,
       fun t ↦ ⟨satisfiesComplBigM_complBigMBinary (hmSoc t).1 (by linarith [(hsoc t).1])
          (hbndSoc t).1 (by linarith [(hsoc t).2]) (by linear_combination -(hcSoc t).1),
        satisfiesComplBigM_complBigMBinary (hmSoc t).2 (by linarith [(hsoc t).2])
          (hbndSoc t).2 (by linarith [(hsoc t).1]) (by linear_combination -(hcSoc t).2)⟩,
       fun t ↦ ⟨satisfiesComplBigM_complBigMBinary (hmBess t).1 (hpb t).1
          (hbndBess t).1 (hpb t).2 (by linear_combination -(hcBess t).1),
        satisfiesComplBigM_complBigMBinary (hmBess t).2 (by linarith [(hpb t).2])
          (hbndBess t).2 (by linarith [(hpb t).1]) (by linear_combination -(hcBess t).2)⟩,
       fun t ↦ ⟨satisfiesComplBigM_complBigMBinary (hmShift t).1 (by linarith [(hps t).1])
          (hbndShift t).1 (by linarith [(hps t).2]) (by linear_combination -(hcShift t).1),
        satisfiesComplBigM_complBigMBinary (hmShift t).2 (by linarith [(hps t).2])
          (hbndShift t).2 (by linarith [(hps t).1]) (by linear_combination -(hcShift t).2)⟩⟩⟩

/-- Valid MILP clique cut `bDaLo t + bDaHi t ≤ 1` when
`P.minDayAheadGrid t < P.maxDayAheadGrid t`. -/
theorem satisfiesProsumerComplBigM_da_binary_add_le_one {P : ProsumerParams N T}
    {M : ProsumerBigMBounds N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    {b : ProsumerComplBinaries N T} (hb : b.IsBinary P.neighbors)
    (hsat : SatisfiesProsumerComplBigM P M mul z b) {t : Fin T}
    (hlt : P.minDayAheadGrid t < P.maxDayAheadGrid t) :
    b.bDaLo t + b.bDaHi t ≤ 1 :=
  box_kkt_complBigM_add_binary_le_one hlt (hb.1 t).1 (hb.1 t).2 (hsat.1 t).1 (hsat.1 t).2

/-- Valid MILP clique cut `bRtLo t + bRtHi t ≤ 1` when
`P.minRealTimeGrid t < P.maxRealTimeGrid t`. -/
theorem satisfiesProsumerComplBigM_rt_binary_add_le_one {P : ProsumerParams N T}
    {M : ProsumerBigMBounds N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    {b : ProsumerComplBinaries N T} (hb : b.IsBinary P.neighbors)
    (hsat : SatisfiesProsumerComplBigM P M mul z b) {t : Fin T}
    (hlt : P.minRealTimeGrid t < P.maxRealTimeGrid t) :
    b.bRtLo t + b.bRtHi t ≤ 1 :=
  box_kkt_complBigM_add_binary_le_one hlt (hb.2.1 t).1 (hb.2.1 t).2 (hsat.2.1 t).1 (hsat.2.1 t).2

/-- Valid MILP clique cut `bP2pLo m t + bP2pHi m t ≤ 1` when
`-P.pvGen t < z.bessPower t + z.shiftPower t`. -/
theorem satisfiesProsumerComplBigM_p2p_binary_add_le_one {P : ProsumerParams N T}
    {M : ProsumerBigMBounds N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    {b : ProsumerComplBinaries N T} (hb : b.IsBinary P.neighbors)
    (hsat : SatisfiesProsumerComplBigM P M mul z b) {m : N} (hm : m ∈ P.neighbors) {t : Fin T}
    (hlt : -P.pvGen t < z.bessPower t + z.shiftPower t) :
    b.bP2pLo m t + b.bP2pHi m t ≤ 1 := by
  rcases isBinary_iff (b.bP2pLo m t) |>.mp (hb.2.2.1 m hm t).1 with h0 | h1
  · linarith [(hb.2.2.1 m hm t).2.le_one]
  · rcases isBinary_iff (b.bP2pHi m t) |>.mp (hb.2.2.1 m hm t).2 with h0' | h1'
    · linarith
    · have hlo : z.p2pTrade m t + P.pvGen t = 0 := by
        have h := (hsat.2.2.1 m hm t).1; rw [h1, satisfiesComplBigM_one_iff] at h; exact h.2.2
      have hhi : z.bessPower t + z.shiftPower t - z.p2pTrade m t = 0 := by
        have h := (hsat.2.2.1 m hm t).2; rw [h1', satisfiesComplBigM_one_iff] at h; exact h.2.2
      linarith

/-- Valid MILP clique cut `bSocLo t + bSocHi t ≤ 1` when `P.minSoC < P.maxSoC`. -/
theorem satisfiesProsumerComplBigM_soc_binary_add_le_one {P : ProsumerParams N T}
    {M : ProsumerBigMBounds N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    {b : ProsumerComplBinaries N T} (hb : b.IsBinary P.neighbors)
    (hsat : SatisfiesProsumerComplBigM P M mul z b) {t : Fin T} (hlt : P.minSoC < P.maxSoC) :
    b.bSocLo t + b.bSocHi t ≤ 1 :=
  box_kkt_complBigM_add_binary_le_one hlt (hb.2.2.2.1 t).1 (hb.2.2.2.1 t).2
    (hsat.2.2.2.1 t).1 (hsat.2.2.2.1 t).2

/-- Valid MILP clique cut `bBessLo t + bBessHi t ≤ 1` when `0 < P.maxBessPower`. -/
theorem satisfiesProsumerComplBigM_bess_binary_add_le_one {P : ProsumerParams N T}
    {M : ProsumerBigMBounds N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    {b : ProsumerComplBinaries N T} (hb : b.IsBinary P.neighbors)
    (hsat : SatisfiesProsumerComplBigM P M mul z b) {t : Fin T} (hlt : 0 < P.maxBessPower) :
    b.bBessLo t + b.bBessHi t ≤ 1 := by
  have h1 := (hsat.2.2.2.2.1 t).1
  have h2 := (hsat.2.2.2.2.1 t).2
  rw [← sub_zero P.maxBessPower, ← sub_zero (z.bessPower t)] at h1
  nth_rw 1 [← sub_zero P.maxBessPower] at h2
  exact box_kkt_complBigM_add_binary_le_one hlt (hb.2.2.2.2.1 t).1 (hb.2.2.2.2.1 t).2 h1 h2

/-- Valid MILP clique cut `bShiftLo t + bShiftHi t ≤ 1` when `0 < P.maxShiftPower`. -/
theorem satisfiesProsumerComplBigM_shift_binary_add_le_one {P : ProsumerParams N T}
    {M : ProsumerBigMBounds N T} {mul : LowerLevelMultipliers N T} {z : ProsumerSchedule N T}
    {b : ProsumerComplBinaries N T} (hb : b.IsBinary P.neighbors)
    (hsat : SatisfiesProsumerComplBigM P M mul z b) {t : Fin T} (hlt : 0 < P.maxShiftPower) :
    b.bShiftLo t + b.bShiftHi t ≤ 1 := by
  have h1 := (hsat.2.2.2.2.2 t).1
  have h2 := (hsat.2.2.2.2.2 t).2
  have hspan : P.maxShiftPower - (-P.maxShiftPower) = 2 * P.maxShiftPower := by ring
  have hslack : z.shiftPower t - (-P.maxShiftPower) = z.shiftPower t + P.maxShiftPower := by ring
  rw [← hspan, ← hslack] at h1; rw [← hspan] at h2
  exact box_kkt_complBigM_add_binary_le_one (by linarith)
    (hb.2.2.2.2.2 t).1 (hb.2.2.2.2.2 t).2 h1 h2

end BigMLinearization

section AppendixErrataCounterexample

/-- Literal printed Big-$M$ inequalities for the BESS state-of-charge complementarity pair in
Appendix A.1 of `arXiv:2409.00493v1`:
`(-muLo ≤ M * z5 ∧ e + hi ≤ M * (1 - z5) ∧ -muLo + e + hi ≤ M)` and
`(muHi ≤ M * z6 ∧ e - hi ≤ M * (1 - z6) ∧ muHi + e - hi ≤ M)`. -/
def PrintedAppendixSocBigM (_lo hi e muLo muHi M z5 z6 : ℝ) : Prop :=
  (-muLo ≤ M * z5 ∧ e + hi ≤ M * (1 - z5) ∧ -muLo + e + hi ≤ M) ∧
    (muHi ≤ M * z6 ∧ e - hi ≤ M * (1 - z6) ∧ muHi + e - hi ≤ M)

/-- Counterexample to the printed Appendix A.1 Big-$M$ complementarity equations on Table I's
battery bounds (`lo = 10`, `hi = 200`): at the strictly interior initial state
`e = 50 ∈ (10, 200)` with strictly positive dual multipliers `muLo = 1 > 0`, `muHi = 1 > 0`,
binary indicators `z5 = 0`, `z6 = 1`, and `M = 300 > 0`, `PrintedAppendixSocBigM` holds, while
complementary slackness fails (`1 * (50 - 10) = 40 ≠ 0` and `1 * (200 - 50) = 150 ≠ 0`) and the
corrected Fortuny-Amat--McCarl system `SatisfiesComplBigM` rejects `(z5, z6) = (0, 1)`. -/
theorem printedAppendixSocBigM_counterexample :
    (10 : ℝ) < 50 ∧ (50 : ℝ) < 200 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 300 ∧
      IsBinary 0 ∧ IsBinary 1 ∧
      PrintedAppendixSocBigM 10 200 50 1 1 300 0 1 ∧
      (1 : ℝ) * (50 - 10) = 40 ∧ (1 : ℝ) * (50 - 10) ≠ 0 ∧
      (1 : ℝ) * (200 - 50) = 150 ∧ (1 : ℝ) * (200 - 50) ≠ 0 ∧
      ¬ SatisfiesComplBigM 300 (200 - 10) 1 (50 - 10) 0 ∧
      ¬ SatisfiesComplBigM 300 (200 - 10) 1 (200 - 50) 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    isBinary_zero, isBinary_one, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · rw [satisfiesComplBigM_iff]; norm_num
  · rw [satisfiesComplBigM_iff]; norm_num

end AppendixErrataCounterexample

end Papers.arxiv_2409_00493
