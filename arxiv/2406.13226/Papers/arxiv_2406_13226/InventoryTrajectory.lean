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

public import Papers.arxiv_2406_13226.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depot Holding Areas, Continuous-Time Trajectories, and Parallel Flow

This module formalizes the two-depot holding-area decompositions, continuous-time sawtooth depot
inventory trajectories, `intervalIntegral` evaluation of average holding and setup costs, and the
parallel alternative flow model from `arXiv:2406.13226v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_13226.areaKLM`, `Papers.arxiv_2406_13226.areaNOS`,
  `Papers.arxiv_2406_13226.areaXYF`, `Papers.arxiv_2406_13226.areaABC`,
  `Papers.arxiv_2406_13226.areaBCDE`, `Papers.arxiv_2406_13226.areaDEGF`: elementary
  triangular and rectangular holding-area regions at the supply and repair depots.
* `Papers.arxiv_2406_13226.supplyDepotArea`, `Papers.arxiv_2406_13226.eq1RepairArea`,
  `Papers.arxiv_2406_13226.appendixLiteralRepairArea`,
  `Papers.arxiv_2406_13226.inventoryCost`, `Papers.arxiv_2406_13226.scheduleCost`:
  integrated depot holding areas, staircase discrepancy characterization
  (`eq1RepairArea_sub_appendixLiteralRepairArea`), and average total inventory cost.
* `Papers.arxiv_2406_13226.supplyInventory`, `Papers.arxiv_2406_13226.repairInventory`,
  `Papers.arxiv_2406_13226.supplyInventory_nonneg`,
  `Papers.arxiv_2406_13226.repairInventory_nonneg`,
  `Papers.arxiv_2406_13226.intervalIntegral_supplyInventory_eq`,
  `Papers.arxiv_2406_13226.intervalIntegral_repairInventory_eq`,
  `Papers.arxiv_2406_13226.inventoryCost_eq_integral`: pointwise nonnegative continuous-time
  sawtooth trajectories and exact derivation of `inventoryCost` via `intervalIntegral`.
* `Papers.arxiv_2406_13226.parallelRepairArea`,
  `Papers.arxiv_2406_13226.parallelInventoryCost`,
  `Papers.arxiv_2406_13226.parallelRepairArea_sub_eq1RepairArea`,
  `Papers.arxiv_2406_13226.parallelInventoryCost_eq_inventoryCost_of_eq_cycleLen`: alternative
  parallel-flow cost formulation and exact coincidence with `inventoryCost` when $T_p = T_r$.

## Source correspondence

* `\label{Form}` (Section 2) & `\label{eqcost1a}` (Eq. (1)): `supplyDepotArea`,
  `eq1RepairArea`, `inventoryCost`, `scheduleCost`, `supplyInventory`, `repairInventory`, and
  `inventoryCost_eq_integral`.
* `\label{appen}` (Section 7.1): geometric regions `areaKLM`–`areaDEGF`,
  `supplyDepotArea_eq_sum_areas`, `eq1RepairArea_eq_triangular_areas`, and
  `appendixLiteralRepairArea`.
* `\label{eqcost_parallel}` (Section 7.3, Eq. (8)): `parallelRepairArea`,
  `parallelInventoryCost`, `parallelRepairArea_sub_eq1RepairArea`, and
  `parallelInventoryCost_eq_inventoryCost_of_eq_cycleLen`.

## Formalization Notes

* In `\label{Form}` (prose above `\label{eqcost1a}`) and `\label{appen}` (Section 7.1), the prose
  summary writes the staircase holding area in the repair depot as
  `XYF + m ABC + (m - 1) BCDE + m DEGF`, whereas `\label{eqcost1a}` evaluates the true
  continuous-time staircase integral carrying the triangular-number weight `m(m - 1)/2` on
  `areaBCDE`. The two coincide for $m \in \{1, 2\}$ and differ by
  `((m - 1)(m - 2)/2) * areaBCDE > 0` for $m \ge 3$
  (`eq1RepairArea_sub_appendixLiteralRepairArea_pos`).
* In `\label{eqcost1a}` and `\label{eqcost_parallel}`, the repair-depot setup cost parameter is
  typeset as $S_n$ while the parameter table in `\label{Form}` denotes it by $S_r$
  (`ReverseLogisticsParams.setupRepair`).
-/

@[expose] public section

namespace Papers.arxiv_2406_13226

/-! ### Depot holding-area regions, continuous-time sawtooth trajectories, and `intervalIntegral` -/

/-- Area $Q_p^2 / (2 D_p)$ of a single new-procurement depletion triangle at the supply depot. -/
noncomputable def areaKLM (P : ReverseLogisticsParams) (Qp : ℝ) : ℝ :=
  Qp ^ 2 / (2 * P.demandNew)

/-- Area $Q_r^2 / (2 D_r)$ of a single repaired-batch depletion triangle at the supply depot. -/
noncomputable def areaNOS (P : ReverseLogisticsParams) (Qr : ℝ) : ℝ :=
  Qr ^ 2 / (2 * P.demandRepair)

/-- Area $R_1 T_p^2 / 2$ of the primary-return accumulation triangle at the repair depot during
$[0, T_p)$. -/
noncomputable def areaXYF (P : ReverseLogisticsParams) (Qp : ℝ) (n : ℕ) : ℝ :=
  primaryReturnRate P * (newCycleLen P Qp n) ^ 2 / 2

/-- Area $Q_r^2 R_2(s) / (2 D_r^2)$ of a single secondary-return accumulation triangle at the
repair depot during one repair subcycle. -/
noncomputable def areaABC (P : ReverseLogisticsParams) (Qr : ℝ) (s : ℝ) : ℝ :=
  Qr ^ 2 * secondaryReturnRate P s / (2 * P.demandRepair ^ 2)

/-- Area $(Q_r^2 / D_r)(1 - R_2(s) / D_r)$ of a single net-step rectangle in the repair-depot
staircase. -/
noncomputable def areaBCDE (P : ReverseLogisticsParams) (Qr : ℝ) (s : ℝ) : ℝ :=
  Qr ^ 2 / P.demandRepair * (1 - secondaryReturnRate P s / P.demandRepair)

/-- Area of the base rectangle below the final repair-depot subcycle over one subcycle width
$Q_r / D_r$. -/
noncomputable def areaDEGF (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) : ℝ :=
  Qr / P.demandRepair *
    (newCycleLen P Qp n * primaryReturnRate P -
      (Qr + ((m : ℝ) - 1) * Qr * (1 - secondaryReturnRate P s / P.demandRepair)))

/-- Time-integrated inventory $Q_p T_p / 2 + Q_r T_r / 2$ at the supply depot over $[0, T)$. -/
noncomputable def supplyDepotArea (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) : ℝ :=
  Qp * newCycleLen P Qp n / 2 + Qr * repairCycleLen P Qr m / 2

/-- Exact time-integrated inventory bracket at the repair depot multiplying $h_r$ in the total
cost display. -/
noncomputable def eq1RepairArea (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) : ℝ :=
  primaryReturnRate P * (newCycleLen P Qp n) ^ 2 / 2 +
    secondaryReturnRate P s * repairCycleLen P Qr m * Qr / (2 * P.demandRepair) +
    ((m : ℝ) - 1) / 2 * repairCycleLen P Qr m * Qr *
      (1 - secondaryReturnRate P s / P.demandRepair) +
    repairCycleLen P Qr m *
      (newCycleLen P Qp n * primaryReturnRate P - Qr -
        ((m : ℝ) - 1) * (1 - secondaryReturnRate P s / P.demandRepair) * Qr)

/-- Literal prose sum `XYF + m * ABC + (m - 1) * BCDE + m * DEGF` carrying a linear weight
`m - 1` rather than the staircase triangular weight `m(m - 1)/2` on `areaBCDE`. -/
noncomputable def appendixLiteralRepairArea (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ)
    (s : ℝ) : ℝ :=
  areaXYF P Qp n + (m : ℝ) * areaABC P Qr s + ((m : ℝ) - 1) * areaBCDE P Qr s +
    (m : ℝ) * areaDEGF P Qp Qr m n s

/-- Average total setup and holding cost per unit time $C(Q_p, Q_r, m, n, s)$ over $[0, T)$. -/
noncomputable def inventoryCost (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) : ℝ :=
  (1 / totalCycleLen P Qp Qr m n) *
    ((m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew +
      supplyDepotArea P Qp Qr m n * P.holdSupply +
      eq1RepairArea P Qp Qr m n s * P.holdRepair)

/-- Average total inventory cost evaluated on an integer `BatchSchedule`. -/
noncomputable def scheduleCost (P : ReverseLogisticsParams) (q : BatchSchedule) (s : ℝ) : ℝ :=
  inventoryCost P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew s

theorem areaKLM_def (P : ReverseLogisticsParams) (Qp : ℝ) :
    areaKLM P Qp = Qp ^ 2 / (2 * P.demandNew) := by rfl

theorem areaNOS_def (P : ReverseLogisticsParams) (Qr : ℝ) :
    areaNOS P Qr = Qr ^ 2 / (2 * P.demandRepair) := by rfl

theorem areaXYF_def (P : ReverseLogisticsParams) (Qp : ℝ) (n : ℕ) :
    areaXYF P Qp n = primaryReturnRate P * (newCycleLen P Qp n) ^ 2 / 2 := by rfl

theorem areaABC_def (P : ReverseLogisticsParams) (Qr : ℝ) (s : ℝ) :
    areaABC P Qr s = Qr ^ 2 * secondaryReturnRate P s / (2 * P.demandRepair ^ 2) := by rfl

theorem areaBCDE_def (P : ReverseLogisticsParams) (Qr : ℝ) (s : ℝ) :
    areaBCDE P Qr s = Qr ^ 2 / P.demandRepair * (1 - secondaryReturnRate P s / P.demandRepair) := by
  rfl

theorem areaDEGF_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) :
    areaDEGF P Qp Qr m n s =
      Qr / P.demandRepair *
        (newCycleLen P Qp n * primaryReturnRate P -
          (Qr + ((m : ℝ) - 1) * Qr * (1 - secondaryReturnRate P s / P.demandRepair))) := by rfl

theorem supplyDepotArea_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) :
    supplyDepotArea P Qp Qr m n = Qp * newCycleLen P Qp n / 2 + Qr * repairCycleLen P Qr m / 2 := by
  rfl

theorem eq1RepairArea_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) :
    eq1RepairArea P Qp Qr m n s =
      primaryReturnRate P * (newCycleLen P Qp n) ^ 2 / 2 +
        secondaryReturnRate P s * repairCycleLen P Qr m * Qr / (2 * P.demandRepair) +
        ((m : ℝ) - 1) / 2 * repairCycleLen P Qr m * Qr *
          (1 - secondaryReturnRate P s / P.demandRepair) +
        repairCycleLen P Qr m *
          (newCycleLen P Qp n * primaryReturnRate P - Qr -
            ((m : ℝ) - 1) * (1 - secondaryReturnRate P s / P.demandRepair) * Qr) := by rfl

theorem appendixLiteralRepairArea_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ)
    (s : ℝ) :
    appendixLiteralRepairArea P Qp Qr m n s =
      areaXYF P Qp n + (m : ℝ) * areaABC P Qr s + ((m : ℝ) - 1) * areaBCDE P Qr s +
        (m : ℝ) * areaDEGF P Qp Qr m n s := by rfl

theorem inventoryCost_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) :
    inventoryCost P Qp Qr m n s =
      (1 / totalCycleLen P Qp Qr m n) *
        ((m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew +
          supplyDepotArea P Qp Qr m n * P.holdSupply +
          eq1RepairArea P Qp Qr m n s * P.holdRepair) := by rfl

@[simp, grind =]
theorem scheduleCost_def (P : ReverseLogisticsParams) (q : BatchSchedule) (s : ℝ) :
    scheduleCost P q s = inventoryCost P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew s := by
  rfl

/-- Decomposition of the supply-depot area into $n$ new-procurement triangles and $m$ repair
triangles. -/
theorem supplyDepotArea_eq_sum_areas (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) :
    supplyDepotArea P Qp Qr m n = (n : ℝ) * areaKLM P Qp + (m : ℝ) * areaNOS P Qr := by
  simp only [supplyDepotArea, newCycleLen_def, repairCycleLen_def, areaKLM, areaNOS, sq,
    div_eq_mul_inv, mul_inv]
  ring

/-- Simplified polynomial form of the repair-depot holding area in terms of $T_p$ and $T_r$. -/
theorem eq1RepairArea_eq_simplified (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) :
    eq1RepairArea P Qp Qr m n s =
      primaryReturnRate P * (newCycleLen P Qp n) ^ 2 / 2 +
        primaryReturnRate P * newCycleLen P Qp n * repairCycleLen P Qr m +
        secondaryReturnRate P s * (repairCycleLen P Qr m) ^ 2 / 2 -
        ((m : ℝ) + 1) / 2 * Qr * repairCycleLen P Qr m := by
  simp only [eq1RepairArea, repairCycleLen_def, sq, div_eq_mul_inv, mul_inv]
  ring

/-- Exact geometric decomposition of `eq1RepairArea` with the triangular staircase weight
$m(m - 1)/2$ on `areaBCDE`. -/
theorem eq1RepairArea_eq_triangular_areas (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ)
    (s : ℝ) :
    eq1RepairArea P Qp Qr m n s =
      areaXYF P Qp n + (m : ℝ) * areaABC P Qr s +
        ((m : ℝ) * ((m : ℝ) - 1) / 2) * areaBCDE P Qr s +
        (m : ℝ) * areaDEGF P Qp Qr m n s := by
  simp only [eq1RepairArea, areaXYF, areaABC, areaBCDE, areaDEGF, repairCycleLen_def, sq,
    div_eq_mul_inv, mul_inv]
  ring

/-- Exact staircase-coefficient difference between `eq1RepairArea` and
`appendixLiteralRepairArea`. -/
theorem eq1RepairArea_sub_appendixLiteralRepairArea (P : ReverseLogisticsParams) (Qp Qr : ℝ)
    (m n : ℕ) (s : ℝ) :
    eq1RepairArea P Qp Qr m n s - appendixLiteralRepairArea P Qp Qr m n s =
      (((m : ℝ) - 1) * ((m : ℝ) - 2) / 2) * areaBCDE P Qr s := by
  rw [eq1RepairArea_eq_triangular_areas, appendixLiteralRepairArea_def]
  ring

/-- Coincidence of `eq1RepairArea` and `appendixLiteralRepairArea` for $m = 1$. -/
theorem eq1RepairArea_eq_appendixLiteralRepairArea_one (P : ReverseLogisticsParams) (Qp Qr : ℝ)
    (n : ℕ) (s : ℝ) :
    eq1RepairArea P Qp Qr 1 n s = appendixLiteralRepairArea P Qp Qr 1 n s := by
  have h := eq1RepairArea_sub_appendixLiteralRepairArea P Qp Qr 1 n s
  norm_num at h
  linarith

/-- Coincidence of `eq1RepairArea` and `appendixLiteralRepairArea` for $m = 2$. -/
theorem eq1RepairArea_eq_appendixLiteralRepairArea_two (P : ReverseLogisticsParams) (Qp Qr : ℝ)
    (n : ℕ) (s : ℝ) :
    eq1RepairArea P Qp Qr 2 n s = appendixLiteralRepairArea P Qp Qr 2 n s := by
  have h := eq1RepairArea_sub_appendixLiteralRepairArea P Qp Qr 2 n s
  norm_num at h
  linarith

/-- Strict positivity of `areaBCDE` when secondary-return rate is strictly below secondary
demand. -/
theorem areaBCDE_pos {P : ReverseLogisticsParams} {Qr s : ℝ}
    (hQr : 0 < Qr) (hDr : 0 < P.demandRepair) (hR2 : secondaryReturnRate P s < P.demandRepair) :
    0 < areaBCDE P Qr s := by
  rw [areaBCDE_def]
  have hsub : 0 < 1 - secondaryReturnRate P s / P.demandRepair := by
    rw [sub_pos, div_lt_one hDr]; exact hR2
  positivity

/-- Strict positivity of the staircase gap `eq1RepairArea - appendixLiteralRepairArea` for every
$m \ge 3$ when $Q_r > 0$ and $R_2(s) < D_r$. -/
theorem eq1RepairArea_sub_appendixLiteralRepairArea_pos {P : ReverseLogisticsParams} {Qp Qr : ℝ}
    {m n : ℕ} {s : ℝ} (hm : 3 ≤ m) (hQr : 0 < Qr) (hDr : 0 < P.demandRepair)
    (hR2 : secondaryReturnRate P s < P.demandRepair) :
    0 < eq1RepairArea P Qp Qr m n s - appendixLiteralRepairArea P Qp Qr m n s := by
  rw [eq1RepairArea_sub_appendixLiteralRepairArea]
  have hm_cast : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  exact mul_pos (by nlinarith) (areaBCDE_pos hQr hDr hR2)

/-- Continuous-time sawtooth inventory trajectory at the supply depot over a full procurement-and-
repair cycle $[0, T_p + T_r)$: $n$ linear depletion teeth of batch size $Q_p$ at rate $D_p$ on
$[0, T_p)$, followed by $m$ linear depletion teeth of batch size $Q_r$ at rate $D_r$ on
$[T_p, T_p + T_r)$. -/
noncomputable def supplyInventory (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ)
    (t : ℝ) : ℝ :=
  let τp := Qp / P.demandNew
  let Tp := newCycleLen P Qp n
  let τr := Qr / P.demandRepair
  (∑ k ∈ Finset.range n,
      Set.indicator (Set.Ico ((k : ℝ) * τp) (((k : ℝ) + 1) * τp))
        (fun u ↦ Qp - P.demandNew * (u - (k : ℝ) * τp)) t) +
    (∑ j ∈ Finset.range m,
      Set.indicator (Set.Ico (Tp + (j : ℝ) * τr) (Tp + ((j : ℝ) + 1) * τr))
        (fun u ↦ Qr - P.demandRepair * (u - (Tp + (j : ℝ) * τr))) t)

/-- Continuous-time inventory trajectory at the repair depot over $[0, T_p + T_r)$: linear
accumulation of primary-market returns at rate $R_1$ on $[0, T_p)$, followed on $[T_p, T_p + T_r)$
by $m$ staircase subcycles in each of which a repaired batch $Q_r$ is dispatched at the subcycle
start while secondary-market returns arrive at rate $R_2(s)$. -/
noncomputable def repairInventory (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ)
    (s t : ℝ) : ℝ :=
  let Tp := newCycleLen P Qp n
  let τr := Qr / P.demandRepair
  let R1 := primaryReturnRate P
  let R2 := secondaryReturnRate P s
  Set.indicator (Set.Ico 0 Tp) (fun u ↦ R1 * u) t +
    ∑ j ∈ Finset.range m,
      Set.indicator (Set.Ico (Tp + (j : ℝ) * τr) (Tp + ((j : ℝ) + 1) * τr))
        (fun u ↦
          Tp * R1 - Qr - (j : ℝ) * Qr * (1 - R2 / P.demandRepair) +
            R2 * (u - (Tp + (j : ℝ) * τr))) t

theorem supplyInventory_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (t : ℝ) :
    supplyInventory P Qp Qr m n t =
      (∑ k ∈ Finset.range n,
          Set.indicator
            (Set.Ico ((k : ℝ) * (Qp / P.demandNew)) (((k : ℝ) + 1) * (Qp / P.demandNew)))
            (fun u ↦ Qp - P.demandNew * (u - (k : ℝ) * (Qp / P.demandNew))) t) +
        (∑ j ∈ Finset.range m,
          Set.indicator
            (Set.Ico (newCycleLen P Qp n + (j : ℝ) * (Qr / P.demandRepair))
              (newCycleLen P Qp n + ((j : ℝ) + 1) * (Qr / P.demandRepair)))
            (fun u ↦
              Qr - P.demandRepair * (u - (newCycleLen P Qp n + (j : ℝ) * (Qr / P.demandRepair))))
            t) := by rfl

theorem repairInventory_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s t : ℝ) :
    repairInventory P Qp Qr m n s t =
      Set.indicator (Set.Ico 0 (newCycleLen P Qp n)) (fun u ↦ primaryReturnRate P * u) t +
        ∑ j ∈ Finset.range m,
          Set.indicator
            (Set.Ico (newCycleLen P Qp n + (j : ℝ) * (Qr / P.demandRepair))
              (newCycleLen P Qp n + ((j : ℝ) + 1) * (Qr / P.demandRepair)))
            (fun u ↦
              newCycleLen P Qp n * primaryReturnRate P - Qr -
                (j : ℝ) * Qr * (1 - secondaryReturnRate P s / P.demandRepair) +
                secondaryReturnRate P s *
                  (u - (newCycleLen P Qp n + (j : ℝ) * (Qr / P.demandRepair))))
            t := by rfl

/-- Pointwise nonnegativity of `supplyInventory` across all $t \in \mathbb{R}$. -/
theorem supplyInventory_nonneg {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair) (t : ℝ) :
    0 ≤ supplyInventory P Qp Qr m n t := by
  rw [supplyInventory_def]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
  · refine Set.indicator_nonneg (fun u hu ↦ ?_) t
    have hmul := (lt_div_iff₀' hDp).mp (by linarith [hu.2] :
      u - (k : ℝ) * (Qp / P.demandNew) < Qp / P.demandNew)
    linarith
  · refine Set.indicator_nonneg (fun u hu ↦ ?_) t
    have hmul := (lt_div_iff₀' hDr).mp (by linarith [hu.2] :
      u - (newCycleLen P Qp n + (j : ℝ) * (Qr / P.demandRepair)) < Qr / P.demandRepair)
    linarith

/-- Pointwise nonnegativity of `repairInventory` across all $t \in \mathbb{R}$ when both the first
and final repair-depot dispatch steps leave nonnegative stock. -/
theorem repairInventory_nonneg {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ} {s : ℝ}
    (hDr : 0 < P.demandRepair) (hR1 : 0 ≤ primaryReturnRate P)
    (hR2 : 0 ≤ secondaryReturnRate P s) (hQr : 0 ≤ Qr) (hm : 1 ≤ m)
    (hFirst : Qr ≤ newCycleLen P Qp n * primaryReturnRate P)
    (hLast :
      Qr + ((m : ℝ) - 1) * Qr * (1 - secondaryReturnRate P s / P.demandRepair) ≤
        newCycleLen P Qp n * primaryReturnRate P)
    (t : ℝ) :
    0 ≤ repairInventory P Qp Qr m n s t := by
  rw [repairInventory_def]
  refine add_nonneg (Set.indicator_nonneg (fun u hu ↦ ?_) t)
    (Finset.sum_nonneg fun j hj ↦ Set.indicator_nonneg (fun u hu ↦ ?_) t)
  · exact mul_nonneg hR1 hu.1
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hj_le : (j : ℝ) ≤ (m : ℝ) - 1 := by
    have hNat : j ≤ m - 1 := Nat.le_pred_of_lt hj_lt
    have hCast : (j : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hNat
    rwa [Nat.cast_sub hm, Nat.cast_one] at hCast
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hu_sub : 0 ≤ u - (newCycleLen P Qp n + (j : ℝ) * (Qr / P.demandRepair)) :=
    sub_nonneg.mpr hu.1
  have hstep : 0 ≤ newCycleLen P Qp n * primaryReturnRate P - Qr -
      (j : ℝ) * Qr * (1 - secondaryReturnRate P s / P.demandRepair) := by
    by_cases hR2_le : secondaryReturnRate P s ≤ P.demandRepair
    · have hfac : 0 ≤ 1 - secondaryReturnRate P s / P.demandRepair :=
        sub_nonneg.mpr ((div_le_one hDr).mpr hR2_le)
      have hmul : (j : ℝ) * Qr * (1 - secondaryReturnRate P s / P.demandRepair) ≤
          ((m : ℝ) - 1) * Qr * (1 - secondaryReturnRate P s / P.demandRepair) := by
        have hq : 0 ≤ Qr * (1 - secondaryReturnRate P s / P.demandRepair) := mul_nonneg hQr hfac
        calc (j : ℝ) * Qr * (1 - secondaryReturnRate P s / P.demandRepair)
            = (j : ℝ) * (Qr * (1 - secondaryReturnRate P s / P.demandRepair)) := by ring
          _ ≤ ((m : ℝ) - 1) * (Qr * (1 - secondaryReturnRate P s / P.demandRepair)) :=
              mul_le_mul_of_nonneg_right hj_le hq
          _ = ((m : ℝ) - 1) * Qr * (1 - secondaryReturnRate P s / P.demandRepair) := by ring
      linarith
    · have hlt : P.demandRepair < secondaryReturnRate P s := not_le.mp hR2_le
      have hfac : 1 - secondaryReturnRate P s / P.demandRepair < 0 :=
        sub_neg.mpr ((one_lt_div hDr).mpr hlt)
      have hmul : (j : ℝ) * Qr * (1 - secondaryReturnRate P s / P.demandRepair) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hj0 hQr) hfac.le
      linarith
  have hret : 0 ≤ secondaryReturnRate P s *
      (u - (newCycleLen P Qp n + (j : ℝ) * (Qr / P.demandRepair))) :=
    mul_nonneg hR2 hu_sub
  linarith

private theorem intervalIntegrable_indicator_Ico_affine (a b c d u v : ℝ) :
    IntervalIntegrable (Set.indicator (Set.Ico a b) (fun t ↦ c + d * (t - a)))
      MeasureTheory.volume u v := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ c + d * (t - a)) MeasureTheory.volume u v :=
    (by fun_prop : Continuous fun t : ℝ ↦ c + d * (t - a)).intervalIntegrable u v
  exact ⟨hint.1.indicator measurableSet_Ico, hint.2.indicator measurableSet_Ico⟩

private theorem intervalIntegral_indicator_Ico_affine {a b T : ℝ}
    (h0a : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (c d : ℝ) :
    ∫ t in (0 : ℝ)..T, Set.indicator (Set.Ico a b) (fun u ↦ c + d * (u - a)) t =
      c * (b - a) + d * (b - a) ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ c + d * (u - a)
  let g : ℝ → ℝ := Set.indicator (Set.Ico a b) f
  have h1 := intervalIntegrable_indicator_Ico_affine a b c d 0 a
  have h2 := intervalIntegrable_indicator_Ico_affine a b c d a b
  have h3 := intervalIntegrable_indicator_Ico_affine a b c d b T
  have hsplit : (∫ t in (0 : ℝ)..T, g t) =
      (∫ t in (0 : ℝ)..a, g t) + (∫ t in a..b, g t) + (∫ t in b..T, g t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
  have hleft : ∫ t in (0 : ℝ)..a, g t = 0 := by
    rw [intervalIntegral.integral_of_le h0a, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp only [Set.mem_Ioo] at ht
    simp only [g, Set.indicator]
    split_ifs with hmem
    · simp only [Set.mem_Ico] at hmem; linarith
    · rfl
  have hright : ∫ t in b..T, g t = 0 := by
    rw [intervalIntegral.integral_of_le hbT, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp only [Set.mem_Ioo] at ht
    simp only [g, Set.indicator]
    split_ifs with hmem
    · simp only [Set.mem_Ico] at hmem; linarith
    · rfl
  have hmid : (∫ t in a..b, g t) = ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [Set.mem_Ioo] at ht
    simp only [g, Set.indicator]
    split_ifs with hmem
    · rfl
    · exfalso; exact hmem ⟨ht.1.le, ht.2⟩
  have hftc : (∫ t in a..b, f t) = c * (b - a) + d * (b - a) ^ 2 / 2 := by
    let F : ℝ → ℝ := fun t ↦ c * (t - a) + (d / 2) * ((t - a) * (t - a))
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (f t) t := by
      intro t _
      have hd1 : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := (hasDerivAt_id t).sub_const a
      have hd2 := hd1.const_mul c
      have hd3 := (hd1.mul hd1).const_mul (d / 2)
      convert hd2.add hd3 using 1
      simp only [f]; ring
    have hf_int : IntervalIntegrable f MeasureTheory.volume a b :=
      (by fun_prop : Continuous f).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_int]
    simp only [F]; ring
  change (∫ t in (0 : ℝ)..T, g t) = c * (b - a) + d * (b - a) ^ 2 / 2
  rw [hsplit, hleft, hmid, hright, hftc]; ring

private theorem intervalIntegrable_sum_range_indicator_Ico_affine (t₀ τ : ℝ) (c d : ℕ → ℝ)
    (u v : ℝ) (k : ℕ) :
    IntervalIntegrable
      (fun t ↦ ∑ j ∈ Finset.range k,
        Set.indicator (Set.Ico (t₀ + (j : ℝ) * τ) (t₀ + ((j : ℝ) + 1) * τ))
          (fun w ↦ c j + d j * (w - (t₀ + (j : ℝ) * τ))) t)
      MeasureTheory.volume u v := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).intervalIntegrable u v
  | succ m ih =>
    have hstep : (fun t ↦ ∑ j ∈ Finset.range (m + 1),
        Set.indicator (Set.Ico (t₀ + (j : ℝ) * τ) (t₀ + ((j : ℝ) + 1) * τ))
          (fun w ↦ c j + d j * (w - (t₀ + (j : ℝ) * τ))) t) =
      (fun t ↦ (∑ j ∈ Finset.range m,
          Set.indicator (Set.Ico (t₀ + (j : ℝ) * τ) (t₀ + ((j : ℝ) + 1) * τ))
            (fun w ↦ c j + d j * (w - (t₀ + (j : ℝ) * τ))) t) +
        Set.indicator (Set.Ico (t₀ + (m : ℝ) * τ) (t₀ + ((m : ℝ) + 1) * τ))
          (fun w ↦ c m + d m * (w - (t₀ + (m : ℝ) * τ))) t) := by
      ext t; exact Finset.sum_range_succ _ m
    rw [hstep]
    have hm := intervalIntegrable_indicator_Ico_affine
      (t₀ + (m : ℝ) * τ) (t₀ + ((m : ℝ) + 1) * τ) (c m) (d m) u v
    exact ⟨ih.1.add hm.1, ih.2.add hm.2⟩

private theorem intervalIntegral_sum_range_indicator_Ico_affine {t₀ τ T : ℝ} (k : ℕ)
    (ht₀ : 0 ≤ t₀) (hτ : 0 ≤ τ) (hT : t₀ + (k : ℝ) * τ ≤ T) (c d : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..T,
      ∑ j ∈ Finset.range k,
        Set.indicator (Set.Ico (t₀ + (j : ℝ) * τ) (t₀ + ((j : ℝ) + 1) * τ))
          (fun w ↦ c j + d j * (w - (t₀ + (j : ℝ) * τ))) t) =
      ∑ j ∈ Finset.range k, (c j * τ + d j * τ ^ 2 / 2) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_le : t₀ + (m : ℝ) * τ ≤ T := by
      rw [Nat.cast_add, Nat.cast_one] at hT; nlinarith
    have hstep : (fun t ↦ ∑ j ∈ Finset.range (m + 1),
        Set.indicator (Set.Ico (t₀ + (j : ℝ) * τ) (t₀ + ((j : ℝ) + 1) * τ))
          (fun w ↦ c j + d j * (w - (t₀ + (j : ℝ) * τ))) t) =
      (fun t ↦ (∑ j ∈ Finset.range m,
          Set.indicator (Set.Ico (t₀ + (j : ℝ) * τ) (t₀ + ((j : ℝ) + 1) * τ))
            (fun w ↦ c j + d j * (w - (t₀ + (j : ℝ) * τ))) t) +
        Set.indicator (Set.Ico (t₀ + (m : ℝ) * τ) (t₀ + ((m : ℝ) + 1) * τ))
          (fun w ↦ c m + d m * (w - (t₀ + (m : ℝ) * τ))) t) := by
      ext t; exact Finset.sum_range_succ _ m
    have hint1 := intervalIntegrable_sum_range_indicator_Ico_affine t₀ τ c d 0 T m
    have hint2 := intervalIntegrable_indicator_Ico_affine
      (t₀ + (m : ℝ) * τ) (t₀ + ((m : ℝ) + 1) * τ) (c m) (d m) 0 T
    have h0a : 0 ≤ t₀ + (m : ℝ) * τ := add_nonneg ht₀ (mul_nonneg (Nat.cast_nonneg m) hτ)
    have hab : t₀ + (m : ℝ) * τ ≤ t₀ + ((m : ℝ) + 1) * τ := by linarith
    have hbT : t₀ + ((m : ℝ) + 1) * τ ≤ T := by simpa [Nat.cast_add, Nat.cast_one] using hT
    rw [hstep, intervalIntegral.integral_add hint1 hint2, ih hm_le,
      intervalIntegral_indicator_Ico_affine h0a hab hbT, Finset.sum_range_succ]
    congr 1; ring

private theorem sum_range_cast_real (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

/-- Exact `intervalIntegral` evaluation of `supplyInventory` over $[0, T_p + T_r]$. -/
theorem intervalIntegral_supplyInventory_eq {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..totalCycleLen P Qp Qr m n, supplyInventory P Qp Qr m n t) =
      supplyDepotArea P Qp Qr m n := by
  set τp : ℝ := Qp / P.demandNew
  set τr : ℝ := Qr / P.demandRepair
  set Tp : ℝ := newCycleLen P Qp n
  set Tr : ℝ := repairCycleLen P Qr m
  set T : ℝ := totalCycleLen P Qp Qr m n
  have hτp : 0 < τp := div_pos hQp hDp
  have hτr : 0 < τr := div_pos hQr hDr
  have hTp_pos : 0 < Tp := newCycleLen_pos hDp hQp hn
  have hTr_pos : 0 < Tr := repairCycleLen_pos hDr hQr hm
  have hTp_T : 0 + (n : ℝ) * τp ≤ T := by
    have h1 : (n : ℝ) * τp = Tp := by simp only [Tp, τp, newCycleLen_def]; ring
    simp only [T, totalCycleLen_def]; linarith
  have hTr_T : Tp + (m : ℝ) * τr ≤ T := by
    have h2 : (m : ℝ) * τr = Tr := by simp only [Tr, τr, repairCycleLen_def]; ring
    simp only [T, totalCycleLen_def]; linarith [hTr_pos]
  have hfun : (fun t ↦ supplyInventory P Qp Qr m n t) =
      (fun t ↦
        (∑ k ∈ Finset.range n,
          Set.indicator (Set.Ico (0 + (k : ℝ) * τp) (0 + ((k : ℝ) + 1) * τp))
            (fun u ↦ Qp + (-P.demandNew) * (u - (0 + (k : ℝ) * τp))) t) +
        (∑ j ∈ Finset.range m,
          Set.indicator (Set.Ico (Tp + (j : ℝ) * τr) (Tp + ((j : ℝ) + 1) * τr))
            (fun u ↦ Qr + (-P.demandRepair) * (u - (Tp + (j : ℝ) * τr))) t)) := by
    ext t; simp only [supplyInventory_def, zero_add, τp, τr, Tp]
    congr 1 <;> (refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1; ext u; ring)
  have hint1 := intervalIntegrable_sum_range_indicator_Ico_affine 0 τp
    (fun _ ↦ Qp) (fun _ ↦ -P.demandNew) 0 T n
  have hint2 := intervalIntegrable_sum_range_indicator_Ico_affine Tp τr
    (fun _ ↦ Qr) (fun _ ↦ -P.demandRepair) 0 T m
  rw [hfun, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral_sum_range_indicator_Ico_affine n le_rfl hτp.le hTp_T,
    intervalIntegral_sum_range_indicator_Ico_affine m hTp_pos.le hτr.le hTr_T]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, supplyDepotArea, τp, τr,
    newCycleLen_def, repairCycleLen_def]
  have hDp0 : P.demandNew ≠ 0 := hDp.ne'
  have hDr0 : P.demandRepair ≠ 0 := hDr.ne'
  field_simp
  ring

/-- Exact `intervalIntegral` evaluation of `repairInventory` over $[0, T_p + T_r]$, recovering
`eq1RepairArea`. -/
theorem intervalIntegral_repairInventory_eq {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    {s : ℝ} (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..totalCycleLen P Qp Qr m n, repairInventory P Qp Qr m n s t) =
      eq1RepairArea P Qp Qr m n s := by
  set τr : ℝ := Qr / P.demandRepair
  set Tp : ℝ := newCycleLen P Qp n
  set Tr : ℝ := repairCycleLen P Qr m
  set T : ℝ := totalCycleLen P Qp Qr m n
  set R1 : ℝ := primaryReturnRate P
  set R2 : ℝ := secondaryReturnRate P s
  have hτr : 0 < τr := div_pos hQr hDr
  have hTp_pos : 0 < Tp := newCycleLen_pos hDp hQp hn
  have hTr_pos : 0 < Tr := repairCycleLen_pos hDr hQr hm
  have hTp_T : Tp ≤ T := by simp only [T, totalCycleLen_def]; linarith [hTr_pos]
  have hTr_T : Tp + (m : ℝ) * τr ≤ T := by
    have h2 : (m : ℝ) * τr = Tr := by simp only [Tr, τr, repairCycleLen_def]; ring
    simp only [T, totalCycleLen_def]; linarith
  let c : ℕ → ℝ := fun j ↦ Tp * R1 - Qr - (j : ℝ) * Qr * (1 - R2 / P.demandRepair)
  have hfun : (fun t ↦ repairInventory P Qp Qr m n s t) =
      (fun t ↦
        Set.indicator (Set.Ico 0 Tp) (fun u ↦ 0 + R1 * (u - 0)) t +
          ∑ j ∈ Finset.range m,
            Set.indicator (Set.Ico (Tp + (j : ℝ) * τr) (Tp + ((j : ℝ) + 1) * τr))
              (fun u ↦ c j + R2 * (u - (Tp + (j : ℝ) * τr))) t) := by
    ext t; simp only [repairInventory_def, τr, Tp, R1, R2, c]
    congr 1; congr 1; ext u; ring
  have hint0 := intervalIntegrable_indicator_Ico_affine 0 Tp 0 R1 0 T
  have hint1 := intervalIntegrable_sum_range_indicator_Ico_affine Tp τr c (fun _ ↦ R2) 0 T m
  rw [hfun, intervalIntegral.integral_add hint0 hint1,
    intervalIntegral_indicator_Ico_affine le_rfl hTp_pos.le hTp_T,
    intervalIntegral_sum_range_indicator_Ico_affine m hTp_pos.le hτr.le hTr_T]
  have hsum_rw : (∑ j ∈ Finset.range m, (c j * τr + R2 * τr ^ 2 / 2)) =
      (∑ _j ∈ Finset.range m, ((Tp * R1 - Qr) * τr + R2 * τr ^ 2 / 2)) -
        (∑ j ∈ Finset.range m, (j : ℝ)) * (Qr * (1 - R2 / P.demandRepair) * τr) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c]; ring
  rw [hsum_rw, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_cast_real,
    eq1RepairArea_eq_simplified]
  simp only [τr, Tp, R1, R2, repairCycleLen_def]
  have hDr0 : P.demandRepair ≠ 0 := hDr.ne'
  field_simp
  ring

/-- Integral representation of `inventoryCost` as average setup plus depot holding costs per unit
time over $[0, T_p + T_r]$. -/
theorem inventoryCost_eq_integral {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ} {s : ℝ}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    inventoryCost P Qp Qr m n s =
      (1 / totalCycleLen P Qp Qr m n) *
        ((m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew +
          P.holdSupply *
            (∫ t in (0 : ℝ)..totalCycleLen P Qp Qr m n, supplyInventory P Qp Qr m n t) +
          P.holdRepair *
            (∫ t in (0 : ℝ)..totalCycleLen P Qp Qr m n, repairInventory P Qp Qr m n s t)) := by
  rw [intervalIntegral_supplyInventory_eq hDp hDr hQp hQr hm hn,
    intervalIntegral_repairInventory_eq hDp hDr hQp hQr hm hn, inventoryCost_def]
  ring

/-! ### Parallel alternative flow model -/

/-- Repair-depot holding-area bracket in the parallel-flow formulation. -/
noncomputable def parallelRepairArea (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ)
    (s : ℝ) : ℝ :=
  let Tp := newCycleLen P Qp n
  let Tr := repairCycleLen P Qr m
  let R1 := primaryReturnRate P
  let R12 := repairableStockRate P s
  1 / (2 * (m : ℝ)) * Tr ^ 2 * R12 +
    ((m : ℝ) - 1) / 2 * Tr * Qr * (R12 / P.demandRepair - 1) +
    1 / 2 * (Tp - Tr) ^ 2 * R12 +
    (Tp - Tr) * (Tr * R12 + R1 * Tp - ((m : ℝ) + 1) * Qr) +
    (R1 * Tp - Qr) * Tr

/-- Average total inventory cost per unit time $f_A(Q_p, Q_r, m, n, s)$ in the parallel-flow
formulation. -/
noncomputable def parallelInventoryCost (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ)
    (s : ℝ) : ℝ :=
  (1 / totalCycleLen P Qp Qr m n) *
    ((m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew +
      supplyDepotArea P Qp Qr m n * P.holdSupply +
      parallelRepairArea P Qp Qr m n s * P.holdRepair)

theorem parallelRepairArea_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) :
    parallelRepairArea P Qp Qr m n s =
      1 / (2 * (m : ℝ)) * (repairCycleLen P Qr m) ^ 2 * repairableStockRate P s +
        ((m : ℝ) - 1) / 2 * repairCycleLen P Qr m * Qr *
          (repairableStockRate P s / P.demandRepair - 1) +
        1 / 2 * (newCycleLen P Qp n - repairCycleLen P Qr m) ^ 2 * repairableStockRate P s +
        (newCycleLen P Qp n - repairCycleLen P Qr m) *
          (repairCycleLen P Qr m * repairableStockRate P s +
            primaryReturnRate P * newCycleLen P Qp n - ((m : ℝ) + 1) * Qr) +
        (primaryReturnRate P * newCycleLen P Qp n - Qr) * repairCycleLen P Qr m := by rfl

theorem parallelInventoryCost_def (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) :
    parallelInventoryCost P Qp Qr m n s =
      (1 / totalCycleLen P Qp Qr m n) *
        ((m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew +
          supplyDepotArea P Qp Qr m n * P.holdSupply +
          parallelRepairArea P Qp Qr m n s * P.holdRepair) := by rfl

/-- Simplified polynomial form of `parallelRepairArea` when $D_r > 0$ and $m \ge 1$. -/
theorem parallelRepairArea_eq_simplified {P : ReverseLogisticsParams} (Qp Qr : ℝ) {m : ℕ} (n : ℕ)
    (s : ℝ) (hDr : 0 < P.demandRepair) (hm : 1 ≤ m) :
    parallelRepairArea P Qp Qr m n s =
      (newCycleLen P Qp n) ^ 2 * repairableStockRate P s / 2 +
        primaryReturnRate P * (newCycleLen P Qp n) ^ 2 -
        ((m : ℝ) + 1) * Qr * newCycleLen P Qp n +
        ((m : ℝ) + 1) / 2 * Qr * repairCycleLen P Qr m := by
  rw [parallelRepairArea_def]
  simp only [repairCycleLen_def]
  have hDr0 : P.demandRepair ≠ 0 := hDr.ne'
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  field_simp
  ring

/-- Factored difference `(T_p - T_r) * (...)` between `parallelRepairArea` and `eq1RepairArea`. -/
theorem parallelRepairArea_sub_eq1RepairArea {P : ReverseLogisticsParams} (Qp Qr : ℝ) {m : ℕ}
    (n : ℕ) (s : ℝ) (hDr : 0 < P.demandRepair) (hm : 1 ≤ m) :
    parallelRepairArea P Qp Qr m n s - eq1RepairArea P Qp Qr m n s =
      (newCycleLen P Qp n - repairCycleLen P Qr m) *
        (primaryReturnRate P * newCycleLen P Qp n +
          secondaryReturnRate P s * (newCycleLen P Qp n + repairCycleLen P Qr m) / 2 -
          ((m : ℝ) + 1) * Qr) := by
  rw [parallelRepairArea_eq_simplified Qp Qr n s hDr hm, eq1RepairArea_eq_simplified,
    repairableStockRate_def]
  ring

/-- Coincidence of `parallelRepairArea` and `eq1RepairArea` when $T_p = T_r$. -/
theorem parallelRepairArea_eq_eq1RepairArea_of_eq_cycleLen {P : ReverseLogisticsParams}
    {Qp Qr : ℝ} {m n : ℕ} (s : ℝ) (hDr : 0 < P.demandRepair) (hm : 1 ≤ m)
    (hT : newCycleLen P Qp n = repairCycleLen P Qr m) :
    parallelRepairArea P Qp Qr m n s = eq1RepairArea P Qp Qr m n s := by
  have h := parallelRepairArea_sub_eq1RepairArea Qp Qr n s hDr hm
  rw [hT, sub_self, zero_mul] at h
  linarith

/-- Exact coincidence of `parallelInventoryCost` and `inventoryCost` whenever $T_p = T_r$. -/
theorem parallelInventoryCost_eq_inventoryCost_of_eq_cycleLen {P : ReverseLogisticsParams}
    {Qp Qr : ℝ} {m n : ℕ} (s : ℝ) (hDr : 0 < P.demandRepair) (hm : 1 ≤ m)
    (hT : newCycleLen P Qp n = repairCycleLen P Qr m) :
    parallelInventoryCost P Qp Qr m n s = inventoryCost P Qp Qr m n s := by
  rw [parallelInventoryCost_def, inventoryCost_def,
    parallelRepairArea_eq_eq1RepairArea_of_eq_cycleLen s hDr hm hT]

end Papers.arxiv_2406_13226
