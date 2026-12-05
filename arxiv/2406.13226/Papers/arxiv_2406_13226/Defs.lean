module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Optimizing
   Inventory Management through Multiobjective Reverse Logistics with Environmental Impact",
   arXiv:2406.13226, https://arxiv.org/abs/2406.13226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse Logistics System Parameters, Schedules, and Material Flows

This module formalizes the foundational parameters, discrete batch-and-cycle schedules, cycle
durations, material-flow rates, exact mass conservation, environmental waste-disposal cost
function, and minimum repair-depot recovery proportion from `arXiv:2406.13226v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2406_13226.ReverseLogisticsParams`,
  `Papers.arxiv_2406_13226.AdmissibleParams`: exogenous demand, return/collection, setup,
  holding, and waste-disposal cost parameters together with physical admissibility conditions.
* `Papers.arxiv_2406_13226.BatchSchedule`,
  `Papers.arxiv_2406_13226.IsPositiveSchedule`: integer batch sizes and cycle counts for new
  procurement and repair operations.
* `Papers.arxiv_2406_13226.newCycleLen`, `Papers.arxiv_2406_13226.repairCycleLen`,
  `Papers.arxiv_2406_13226.totalCycleLen`: new-procurement, repair, and total cycle lengths.
* `Papers.arxiv_2406_13226.primaryReturnRate`,
  `Papers.arxiv_2406_13226.secondaryReturnRate`,
  `Papers.arxiv_2406_13226.repairableStockRate`, `Papers.arxiv_2406_13226.lostRateNew`,
  `Papers.arxiv_2406_13226.lostRateRepair`, `Papers.arxiv_2406_13226.wasteRateNew`,
  `Papers.arxiv_2406_13226.wasteRateRepair`, `Papers.arxiv_2406_13226.wasteCost`: material-flow
  rates, exact conservation (`material_flow_conservation`), and affine/monotone structure of the
  waste-disposal cost (`wasteCost_eq_affine`, `antitone_wasteCost`, `strictAnti_wasteCost`).
* `Papers.arxiv_2406_13226.minRecoveryProp`: minimum admissible secondary recovery proportion
  $s_{\min}(P)$ preventing repair-depot shortage
  (`demandRepair_le_repairableStockRate_and_mem_Icc_iff`).

## Source correspondence

* `\label{Form}` (Section 2): `ReverseLogisticsParams`, `AdmissibleParams`, `BatchSchedule`,
  `IsPositiveSchedule`, `newCycleLen`, `repairCycleLen`, `totalCycleLen`, `primaryReturnRate`,
  `secondaryReturnRate`, `repairableStockRate`, `lostRateNew`, `lostRateRepair`, `wasteRateNew`,
  `wasteRateRepair`, and `material_flow_conservation`.
* `\label{Moo}` and `\label{eqcost1b}` (Section 3, Eq. (2)): `wasteCost`,
  `wasteCost_eq_affine`, `wasteCost_affine_comb`, `antitone_wasteCost`, `strictAnti_wasteCost`,
  and `minRecoveryProp` arising from the no-shortage constraint in `\label{eqmathemodel2}` and
  `\label{eqmathemodel3}`.

## Formalization Notes

None for the definitions and material-flow identities formalized in this module. (The parameter
table in `\label{Form}` denotes the repair-depot setup cost by $S_r$, whereas `\label{eqcost1a}`
typesets it as $S_n$; `ReverseLogisticsParams.setupRepair` uniformly represents $S_r$.)
-/

@[expose] public section

namespace Papers.arxiv_2406_13226

/-! ### System parameters and integer batch schedules -/

/-- Exogenous demand, return/collection proportion, setup-cost, holding-cost, and waste-disposal
cost-rate parameters of the two-depot reverse logistics inventory system. -/
@[ext]
structure ReverseLogisticsParams where
  /-- Primary-market demand rate $D_p$ for newly procured items. -/
  demandNew : ℝ
  /-- Secondary-market demand rate $D_r$ for repaired items. -/
  demandRepair : ℝ
  /-- Return proportion $p$ of primary-market demand returning to the system. -/
  returnPropNew : ℝ
  /-- Inspection acceptance proportion $q$ of returned primary-market items. -/
  collectPropNew : ℝ
  /-- Return proportion $r$ of secondary-market demand returning to the system. -/
  returnPropRepair : ℝ
  /-- Per-batch setup cost $S_p$ at the new-procurement supply cycle. -/
  setupNew : ℝ
  /-- Per-batch setup cost $S_r$ at the repair depot cycle. -/
  setupRepair : ℝ
  /-- Holding cost per item per unit time $h_p$ at the supply depot. -/
  holdSupply : ℝ
  /-- Holding cost per item per unit time $h_r$ at the repair depot. -/
  holdRepair : ℝ
  /-- Waste-disposal cost per unit of rejected material $C_w$. -/
  wasteCostRate : ℝ

/-- Physical admissibility conditions on exogenous reverse logistics parameters: strictly positive
primary and secondary market demands, primary return proportion $p \in (0, 1]$, primary collection
and secondary return proportions $q, r \in [0, 1]$, and nonnegative setup, holding, and
waste-disposal cost rates. -/
def AdmissibleParams (P : ReverseLogisticsParams) : Prop :=
  0 < P.demandNew ∧ 0 < P.demandRepair ∧
  0 < P.returnPropNew ∧ P.returnPropNew ≤ 1 ∧
  0 ≤ P.collectPropNew ∧ P.collectPropNew ≤ 1 ∧
  0 ≤ P.returnPropRepair ∧ P.returnPropRepair ≤ 1 ∧
  0 ≤ P.setupNew ∧ 0 ≤ P.setupRepair ∧
  0 ≤ P.holdSupply ∧ 0 ≤ P.holdRepair ∧ 0 ≤ P.wasteCostRate

theorem admissibleParams_def (P : ReverseLogisticsParams) :
    AdmissibleParams P =
      (0 < P.demandNew ∧ 0 < P.demandRepair ∧
        0 < P.returnPropNew ∧ P.returnPropNew ≤ 1 ∧
        0 ≤ P.collectPropNew ∧ P.collectPropNew ≤ 1 ∧
        0 ≤ P.returnPropRepair ∧ P.returnPropRepair ≤ 1 ∧
        0 ≤ P.setupNew ∧ 0 ≤ P.setupRepair ∧
        0 ≤ P.holdSupply ∧ 0 ≤ P.holdRepair ∧ 0 ≤ P.wasteCostRate) := by rfl

theorem admissibleParams_iff (P : ReverseLogisticsParams) :
    AdmissibleParams P ↔
      0 < P.demandNew ∧ 0 < P.demandRepair ∧
      0 < P.returnPropNew ∧ P.returnPropNew ≤ 1 ∧
      0 ≤ P.collectPropNew ∧ P.collectPropNew ≤ 1 ∧
      0 ≤ P.returnPropRepair ∧ P.returnPropRepair ≤ 1 ∧
      0 ≤ P.setupNew ∧ 0 ≤ P.setupRepair ∧
      0 ≤ P.holdSupply ∧ 0 ≤ P.holdRepair ∧ 0 ≤ P.wasteCostRate := by rfl

namespace AdmissibleParams

theorem demandNew_pos {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 < P.demandNew := h.1

theorem demandNew_ne_zero {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    P.demandNew ≠ 0 := h.demandNew_pos.ne'

theorem demandRepair_pos {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 < P.demandRepair := h.2.1

theorem demandRepair_ne_zero {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    P.demandRepair ≠ 0 := h.demandRepair_pos.ne'

theorem returnPropNew_pos {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 < P.returnPropNew := h.2.2.1

theorem returnPropNew_nonneg {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 ≤ P.returnPropNew := h.returnPropNew_pos.le

theorem returnPropNew_le_one {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    P.returnPropNew ≤ 1 := h.2.2.2.1

theorem collectPropNew_nonneg {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 ≤ P.collectPropNew := h.2.2.2.2.1

theorem collectPropNew_le_one {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    P.collectPropNew ≤ 1 := h.2.2.2.2.2.1

theorem returnPropRepair_nonneg {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 ≤ P.returnPropRepair := h.2.2.2.2.2.2.1

theorem returnPropRepair_le_one {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    P.returnPropRepair ≤ 1 := h.2.2.2.2.2.2.2.1

theorem setupNew_nonneg {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 ≤ P.setupNew := h.2.2.2.2.2.2.2.2.1

theorem setupRepair_nonneg {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 ≤ P.setupRepair := h.2.2.2.2.2.2.2.2.2.1

theorem holdSupply_nonneg {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 ≤ P.holdSupply := h.2.2.2.2.2.2.2.2.2.2.1

theorem holdRepair_nonneg {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 ≤ P.holdRepair := h.2.2.2.2.2.2.2.2.2.2.2.1

theorem wasteCostRate_nonneg {P : ReverseLogisticsParams} (h : AdmissibleParams P) :
    0 ≤ P.wasteCostRate := h.2.2.2.2.2.2.2.2.2.2.2.2

end AdmissibleParams

/-- Discrete decision schedule specifying integer batch sizes and cycle counts for new procurement
and repair operations. -/
@[ext]
structure BatchSchedule where
  /-- New-procurement batch size $Q_p$. -/
  batchNew : ℕ
  /-- Repaired-item batch size $Q_r$. -/
  batchRepair : ℕ
  /-- Number of repair cycles $m$ per total cycle. -/
  cyclesRepair : ℕ
  /-- Number of new-procurement cycles $n$ per total cycle. -/
  cyclesNew : ℕ
  deriving DecidableEq, Repr

/-- Positivity constraint requiring at least one unit per batch and at least one cycle in both
the new-procurement and repair phases. -/
def IsPositiveSchedule (q : BatchSchedule) : Prop :=
  1 ≤ q.batchNew ∧ 1 ≤ q.batchRepair ∧ 1 ≤ q.cyclesRepair ∧ 1 ≤ q.cyclesNew

theorem isPositiveSchedule_def (q : BatchSchedule) :
    IsPositiveSchedule q =
      (1 ≤ q.batchNew ∧ 1 ≤ q.batchRepair ∧ 1 ≤ q.cyclesRepair ∧ 1 ≤ q.cyclesNew) := by rfl

@[simp, grind =]
theorem isPositiveSchedule_iff (q : BatchSchedule) :
    IsPositiveSchedule q ↔
      1 ≤ q.batchNew ∧ 1 ≤ q.batchRepair ∧ 1 ≤ q.cyclesRepair ∧ 1 ≤ q.cyclesNew := by rfl

namespace IsPositiveSchedule

theorem one_le_batchNew {q : BatchSchedule} (h : IsPositiveSchedule q) : 1 ≤ q.batchNew := h.1

theorem one_le_batchRepair {q : BatchSchedule} (h : IsPositiveSchedule q) :
    1 ≤ q.batchRepair := h.2.1

theorem one_le_cyclesRepair {q : BatchSchedule} (h : IsPositiveSchedule q) :
    1 ≤ q.cyclesRepair := h.2.2.1

theorem one_le_cyclesNew {q : BatchSchedule} (h : IsPositiveSchedule q) :
    1 ≤ q.cyclesNew := h.2.2.2

theorem batchNew_cast_pos {q : BatchSchedule} (h : IsPositiveSchedule q) :
    0 < (q.batchNew : ℝ) := Nat.cast_pos.mpr h.1

theorem batchRepair_cast_pos {q : BatchSchedule} (h : IsPositiveSchedule q) :
    0 < (q.batchRepair : ℝ) := Nat.cast_pos.mpr h.2.1

theorem cyclesRepair_cast_pos {q : BatchSchedule} (h : IsPositiveSchedule q) :
    0 < (q.cyclesRepair : ℝ) := Nat.cast_pos.mpr h.2.2.1

theorem cyclesNew_cast_pos {q : BatchSchedule} (h : IsPositiveSchedule q) :
    0 < (q.cyclesNew : ℝ) := Nat.cast_pos.mpr h.2.2.2

end IsPositiveSchedule

/-! ### Cycle lengths, material-flow rates, conservation, and waste cost -/

/-- Duration $T_p = n Q_p / D_p$ of the $n$-batch new-procurement phase. -/
noncomputable def newCycleLen (P : ReverseLogisticsParams) (Qp : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Qp / P.demandNew

/-- Duration $T_r = m Q_r / D_r$ of the $m$-batch repair phase. -/
noncomputable def repairCycleLen (P : ReverseLogisticsParams) (Qr : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * Qr / P.demandRepair

/-- Total procurement-and-repair cycle duration $T = T_p + T_r$. -/
noncomputable def totalCycleLen (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) : ℝ :=
  newCycleLen P Qp n + repairCycleLen P Qr m

theorem newCycleLen_def (P : ReverseLogisticsParams) (Qp : ℝ) (n : ℕ) :
    newCycleLen P Qp n = (n : ℝ) * Qp / P.demandNew := by rfl

theorem repairCycleLen_def (P : ReverseLogisticsParams) (Qr : ℝ) (m : ℕ) :
    repairCycleLen P Qr m = (m : ℝ) * Qr / P.demandRepair := by rfl

theorem totalCycleLen_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) :
    totalCycleLen P Qp Qr m n = newCycleLen P Qp n + repairCycleLen P Qr m := by rfl

@[simp, grind =]
theorem newCycleLen_zero_cycles (P : ReverseLogisticsParams) (Qp : ℝ) :
    newCycleLen P Qp 0 = 0 := by simp [newCycleLen]

@[simp, grind =]
theorem repairCycleLen_zero_cycles (P : ReverseLogisticsParams) (Qr : ℝ) :
    repairCycleLen P Qr 0 = 0 := by simp [repairCycleLen]

@[simp, grind =]
theorem totalCycleLen_zero_cycles (P : ReverseLogisticsParams) (Qp Qr : ℝ) :
    totalCycleLen P Qp Qr 0 0 = 0 := by simp [totalCycleLen]

/-- Strict positivity of `newCycleLen` for positive demand, batch size, and cycle count. -/
theorem newCycleLen_pos {P : ReverseLogisticsParams} {Qp : ℝ} {n : ℕ}
    (hDp : 0 < P.demandNew) (hQp : 0 < Qp) (hn : 1 ≤ n) :
    0 < newCycleLen P Qp n :=
  div_pos (mul_pos (Nat.cast_pos.mpr hn) hQp) hDp

/-- Nonnegativity of `newCycleLen` for nonnegative batch size and positive demand. -/
theorem newCycleLen_nonneg {P : ReverseLogisticsParams} {Qp : ℝ} {n : ℕ}
    (hDp : 0 < P.demandNew) (hQp : 0 ≤ Qp) :
    0 ≤ newCycleLen P Qp n :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg n) hQp) hDp.le

/-- Strict positivity of `repairCycleLen` for positive demand, batch size, and cycle count. -/
theorem repairCycleLen_pos {P : ReverseLogisticsParams} {Qr : ℝ} {m : ℕ}
    (hDr : 0 < P.demandRepair) (hQr : 0 < Qr) (hm : 1 ≤ m) :
    0 < repairCycleLen P Qr m :=
  div_pos (mul_pos (Nat.cast_pos.mpr hm) hQr) hDr

/-- Nonnegativity of `repairCycleLen` for nonnegative batch size and positive demand. -/
theorem repairCycleLen_nonneg {P : ReverseLogisticsParams} {Qr : ℝ} {m : ℕ}
    (hDr : 0 < P.demandRepair) (hQr : 0 ≤ Qr) :
    0 ≤ repairCycleLen P Qr m :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg m) hQr) hDr.le

/-- Strict positivity of `totalCycleLen` for positive demands, batch sizes, and cycle counts. -/
theorem totalCycleLen_pos {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < totalCycleLen P Qp Qr m n :=
  add_pos (newCycleLen_pos hDp hQp hn) (repairCycleLen_pos hDr hQr hm)

/-- Nonnegativity of `totalCycleLen` for nonnegative batch sizes and positive demands. -/
theorem totalCycleLen_nonneg {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair) (hQp : 0 ≤ Qp) (hQr : 0 ≤ Qr) :
    0 ≤ totalCycleLen P Qp Qr m n :=
  add_nonneg (newCycleLen_nonneg hDp hQp) (repairCycleLen_nonneg hDr hQr)

/-- Rate $R_1 = p q D_p$ at which primary-market returns pass inspection into the repair depot. -/
def primaryReturnRate (P : ReverseLogisticsParams) : ℝ :=
  P.returnPropNew * P.collectPropNew * P.demandNew

/-- Rate $R_2(s) = s r D_r$ at which secondary-market returns pass inspection into the repair
depot. -/
def secondaryReturnRate (P : ReverseLogisticsParams) (s : ℝ) : ℝ :=
  s * P.returnPropRepair * P.demandRepair

/-- Combined accepted return rate $R_1 + R_2(s) = p q D_p + s r D_r$ entering the repair depot. -/
def repairableStockRate (P : ReverseLogisticsParams) (s : ℝ) : ℝ :=
  primaryReturnRate P + secondaryReturnRate P s

/-- Unreturned primary-market material-loss rate $(1 - p) D_p$. -/
def lostRateNew (P : ReverseLogisticsParams) : ℝ :=
  (1 - P.returnPropNew) * P.demandNew

/-- Unreturned secondary-market material-loss rate $(1 - r) D_r$. -/
def lostRateRepair (P : ReverseLogisticsParams) : ℝ :=
  (1 - P.returnPropRepair) * P.demandRepair

/-- Rejected primary-market return waste rate $(1 - q) p D_p$. -/
def wasteRateNew (P : ReverseLogisticsParams) : ℝ :=
  (1 - P.collectPropNew) * P.returnPropNew * P.demandNew

/-- Rejected secondary-market return waste rate $(1 - s) r D_r$. -/
def wasteRateRepair (P : ReverseLogisticsParams) (s : ℝ) : ℝ :=
  (1 - s) * P.returnPropRepair * P.demandRepair

/-- Environmental waste-disposal cost per unit time
$f_2(s) = C_w ((1 - q) p D_p + (1 - s) r D_r)$. -/
def wasteCost (P : ReverseLogisticsParams) (s : ℝ) : ℝ :=
  P.wasteCostRate * (wasteRateNew P + wasteRateRepair P s)

theorem primaryReturnRate_def (P : ReverseLogisticsParams) :
    primaryReturnRate P = P.returnPropNew * P.collectPropNew * P.demandNew := by rfl

theorem secondaryReturnRate_def (P : ReverseLogisticsParams) (s : ℝ) :
    secondaryReturnRate P s = s * P.returnPropRepair * P.demandRepair := by rfl

theorem repairableStockRate_def (P : ReverseLogisticsParams) (s : ℝ) :
    repairableStockRate P s = primaryReturnRate P + secondaryReturnRate P s := by rfl

theorem lostRateNew_def (P : ReverseLogisticsParams) :
    lostRateNew P = (1 - P.returnPropNew) * P.demandNew := by rfl

theorem lostRateRepair_def (P : ReverseLogisticsParams) :
    lostRateRepair P = (1 - P.returnPropRepair) * P.demandRepair := by rfl

theorem wasteRateNew_def (P : ReverseLogisticsParams) :
    wasteRateNew P = (1 - P.collectPropNew) * P.returnPropNew * P.demandNew := by rfl

theorem wasteRateRepair_def (P : ReverseLogisticsParams) (s : ℝ) :
    wasteRateRepair P s = (1 - s) * P.returnPropRepair * P.demandRepair := by rfl

theorem wasteCost_def (P : ReverseLogisticsParams) (s : ℝ) :
    wasteCost P s = P.wasteCostRate * (wasteRateNew P + wasteRateRepair P s) := by rfl

@[simp, grind =]
theorem secondaryReturnRate_zero (P : ReverseLogisticsParams) :
    secondaryReturnRate P 0 = 0 := by simp [secondaryReturnRate]

@[simp, grind =]
theorem secondaryReturnRate_one (P : ReverseLogisticsParams) :
    secondaryReturnRate P 1 = P.returnPropRepair * P.demandRepair := by simp [secondaryReturnRate]

@[simp, grind =]
theorem wasteRateRepair_zero (P : ReverseLogisticsParams) :
    wasteRateRepair P 0 = P.returnPropRepair * P.demandRepair := by simp [wasteRateRepair]

@[simp, grind =]
theorem wasteRateRepair_one (P : ReverseLogisticsParams) :
    wasteRateRepair P 1 = 0 := by simp [wasteRateRepair]

theorem primaryReturnRate_nonneg {P : ReverseLogisticsParams} (hP : AdmissibleParams P) :
    0 ≤ primaryReturnRate P :=
  mul_nonneg (mul_nonneg hP.returnPropNew_nonneg hP.collectPropNew_nonneg) hP.demandNew_pos.le

theorem primaryReturnRate_pos {P : ReverseLogisticsParams} (hP : AdmissibleParams P)
    (hq : 0 < P.collectPropNew) :
    0 < primaryReturnRate P :=
  mul_pos (mul_pos hP.returnPropNew_pos hq) hP.demandNew_pos

theorem secondaryReturnRate_nonneg {P : ReverseLogisticsParams} {s : ℝ}
    (hP : AdmissibleParams P) (hs : 0 ≤ s) :
    0 ≤ secondaryReturnRate P s :=
  mul_nonneg (mul_nonneg hs hP.returnPropRepair_nonneg) hP.demandRepair_pos.le

theorem repairableStockRate_nonneg {P : ReverseLogisticsParams} {s : ℝ}
    (hP : AdmissibleParams P) (hs : 0 ≤ s) :
    0 ≤ repairableStockRate P s :=
  add_nonneg (primaryReturnRate_nonneg hP) (secondaryReturnRate_nonneg hP hs)

theorem lostRateNew_nonneg {P : ReverseLogisticsParams} (hP : AdmissibleParams P) :
    0 ≤ lostRateNew P :=
  mul_nonneg (sub_nonneg.mpr hP.returnPropNew_le_one) hP.demandNew_pos.le

theorem lostRateRepair_nonneg {P : ReverseLogisticsParams} (hP : AdmissibleParams P) :
    0 ≤ lostRateRepair P :=
  mul_nonneg (sub_nonneg.mpr hP.returnPropRepair_le_one) hP.demandRepair_pos.le

theorem wasteRateNew_nonneg {P : ReverseLogisticsParams} (hP : AdmissibleParams P) :
    0 ≤ wasteRateNew P :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hP.collectPropNew_le_one) hP.returnPropNew_nonneg)
    hP.demandNew_pos.le

theorem wasteRateRepair_nonneg {P : ReverseLogisticsParams} {s : ℝ}
    (hP : AdmissibleParams P) (hs : s ≤ 1) :
    0 ≤ wasteRateRepair P s :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hP.returnPropRepair_nonneg) hP.demandRepair_pos.le

theorem wasteCost_nonneg {P : ReverseLogisticsParams} {s : ℝ}
    (hP : AdmissibleParams P) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ wasteCost P s :=
  mul_nonneg hP.wasteCostRate_nonneg
    (add_nonneg (wasteRateNew_nonneg hP) (wasteRateRepair_nonneg hP hs.2))

/-- Exact material-flow conservation across unreturned market losses, accepted repairable returns,
and rejected disposal waste streams. -/
theorem material_flow_conservation (P : ReverseLogisticsParams) (s : ℝ) :
    lostRateNew P + lostRateRepair P + repairableStockRate P s +
        (wasteRateNew P + wasteRateRepair P s) =
      P.demandNew + P.demandRepair := by
  simp only [lostRateNew, lostRateRepair, repairableStockRate, primaryReturnRate,
    secondaryReturnRate, wasteRateNew, wasteRateRepair]
  ring

/-- Explicit affine decomposition $f_2(s) = f_2(0) - (C_w r D_r) s$ of `wasteCost`. -/
theorem wasteCost_eq_affine (P : ReverseLogisticsParams) (s : ℝ) :
    wasteCost P s =
      wasteCost P 0 - (P.wasteCostRate * P.returnPropRepair * P.demandRepair) * s := by
  simp only [wasteCost, wasteRateNew, wasteRateRepair]
  ring

/-- Preservation of affine combinations by `wasteCost`. -/
theorem wasteCost_affine_comb (P : ReverseLogisticsParams) (s₁ s₂ t : ℝ) :
    wasteCost P (t * s₁ + (1 - t) * s₂) =
      t * wasteCost P s₁ + (1 - t) * wasteCost P s₂ := by
  rw [wasteCost_eq_affine P (t * s₁ + (1 - t) * s₂), wasteCost_eq_affine P s₁,
    wasteCost_eq_affine P s₂]
  ring

/-- Antitonicity of `wasteCost` under admissible parameters. -/
theorem antitone_wasteCost {P : ReverseLogisticsParams} (hP : AdmissibleParams P) :
    Antitone (wasteCost P) := by
  intro s₁ s₂ hs
  rw [wasteCost_eq_affine P s₁, wasteCost_eq_affine P s₂]
  have hslope : 0 ≤ P.wasteCostRate * P.returnPropRepair * P.demandRepair :=
    mul_nonneg (mul_nonneg hP.wasteCostRate_nonneg hP.returnPropRepair_nonneg)
      hP.demandRepair_pos.le
  nlinarith

/-- Strict antitonicity of environmental waste-disposal cost `wasteCost` with respect to the
secondary recovery acceptance proportion $s$. -/
theorem strictAnti_wasteCost {P : ReverseLogisticsParams}
    (hCw : 0 < P.wasteCostRate) (hr : 0 < P.returnPropRepair) (hDr : 0 < P.demandRepair) :
    StrictAnti (wasteCost P) := by
  intro s₁ s₂ hs
  rw [wasteCost_eq_affine P s₁, wasteCost_eq_affine P s₂]
  have hslope : 0 < P.wasteCostRate * P.returnPropRepair * P.demandRepair :=
    mul_pos (mul_pos hCw hr) hDr
  nlinarith

/-! ### Minimum secondary recovery proportion -/

/-- Minimum admissible secondary recovery proportion
$s_{\min}(P) = \max(0, (D_r - R_1) / (r D_r))$ required to prevent repair-depot shortage. -/
noncomputable def minRecoveryProp (P : ReverseLogisticsParams) : ℝ :=
  max 0 ((P.demandRepair - primaryReturnRate P) / (P.returnPropRepair * P.demandRepair))

theorem minRecoveryProp_def (P : ReverseLogisticsParams) :
    minRecoveryProp P =
      max 0 ((P.demandRepair - primaryReturnRate P) / (P.returnPropRepair * P.demandRepair)) := by
  rfl

theorem minRecoveryProp_nonneg (P : ReverseLogisticsParams) : 0 ≤ minRecoveryProp P :=
  le_max_left 0 _

/-- Characterization of `minRecoveryProp P ≤ 1` when $r > 0$ and $D_r > 0$. -/
theorem minRecoveryProp_le_one_iff {P : ReverseLogisticsParams}
    (hr : 0 < P.returnPropRepair) (hDr : 0 < P.demandRepair) :
    minRecoveryProp P ≤ 1 ↔
      P.demandRepair ≤ primaryReturnRate P + P.returnPropRepair * P.demandRepair := by
  rw [minRecoveryProp_def, max_le_iff, div_le_one (mul_pos hr hDr)]
  exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨zero_le_one, by linarith⟩⟩

/-- Equivalence of the no-shortage condition on $s \in [0, 1]$ with $s \in [s_{\min}(P), 1]$ and
feasibility at $s = 1$. -/
theorem demandRepair_le_repairableStockRate_and_mem_Icc_iff {P : ReverseLogisticsParams} {s : ℝ}
    (hr : 0 < P.returnPropRepair) (hDr : 0 < P.demandRepair) :
    (P.demandRepair ≤ repairableStockRate P s ∧ s ∈ Set.Icc 0 1) ↔
      (P.demandRepair ≤ primaryReturnRate P + P.returnPropRepair * P.demandRepair ∧
        s ∈ Set.Icc (minRecoveryProp P) 1) := by
  have hrDr : 0 < P.returnPropRepair * P.demandRepair := mul_pos hr hDr
  have hno_shortage : P.demandRepair ≤ repairableStockRate P s ↔
      (P.demandRepair - primaryReturnRate P) / (P.returnPropRepair * P.demandRepair) ≤ s := by
    rw [repairableStockRate_def, secondaryReturnRate_def, div_le_iff₀ hrDr]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hno_shortage, Set.mem_Icc, Set.mem_Icc, minRecoveryProp_def, max_le_iff]
  constructor
  · rintro ⟨hs_lb, hs0, hs1⟩
    have hbound := (div_le_one hrDr).mp (le_trans hs_lb hs1)
    exact ⟨by linarith, ⟨hs0, hs_lb⟩, hs1⟩
  · rintro ⟨_, ⟨hs0, hs_lb⟩, hs1⟩
    exact ⟨hs_lb, hs0, hs1⟩

end Papers.arxiv_2406_13226
