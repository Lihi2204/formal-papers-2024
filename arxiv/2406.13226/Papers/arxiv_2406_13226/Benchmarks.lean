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

public import Papers.arxiv_2406_13226.MipModels

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmarks, Global MIP Optimality, and Sensitivity Analysis

This module formalizes the Section 4 numerical benchmarks and Section 4.1 sensitivity analysis from
`arXiv:2406.13226v1` under standard Lean axioms, verifying exact rational cycle lengths and
average inventory costs, rounding bounds, global discrete MIP optimality over all positive
integer batch-and-cycle schedules under $1 \le T_r \le T_p$, and compiled-source discrepancy
witnesses.

## Main declarations

* `Papers.arxiv_2406_13226.ex1Params`, `Papers.arxiv_2406_13226.qEx1A`,
  `Papers.arxiv_2406_13226.qEx1B`, `Papers.arxiv_2406_13226.ex1_admissible_and_feasible`,
  `Papers.arxiv_2406_13226.ex1_cycle_lengths_and_unit_feasible`,
  `Papers.arxiv_2406_13226.ex1_table1_row1_cost`–`Papers.arxiv_2406_13226.ex1_table1_row6_cost`,
  `Papers.arxiv_2406_13226.ex1_table1_step_identity`,
  `Papers.arxiv_2406_13226.ex1_setup_exceeds_holding_cheaper`: tyre-industry benchmark parameters,
  cycle lengths, exact and rounded costs, $+17.00$ step identity, and setup-vs-holding cost
  comparison.
* `Papers.arxiv_2406_13226.ex2Params`, `Papers.arxiv_2406_13226.qEx2`,
  `Papers.arxiv_2406_13226.ex2_minRecoveryProp_eq`,
  `Papers.arxiv_2406_13226.ex2_table2_feasible`,
  `Papers.arxiv_2406_13226.ex2_table2_costs`,
  `Papers.arxiv_2406_13226.ex2_qEx2_isModel1UnitCycleOpt_995`,
  `Papers.arxiv_2406_13226.ex2_qEx2_isModel1UnitCycleOpt_half`,
  `Papers.arxiv_2406_13226.ex2_literal_without_unit_cycle_lower_bound`: benchmark evaluation
  across $s \in \{0.5, 0.7, 0.99, 0.995, 1\}$, global MIP optimality of $(Q_p, Q_r, m, n) =
  (67, 50, 4, 3)$ over all positive integer schedules with $1 \le T_r \le T_p$, and necessity
  of $1 \le T_r$.
* `Papers.arxiv_2406_13226.ex3Params`, `Papers.arxiv_2406_13226.qEx3Paper`,
  `Papers.arxiv_2406_13226.qEx3Aligned`,
  `Papers.arxiv_2406_13226.ex3_admissible_and_minRecoveryProp`,
  `Papers.arxiv_2406_13226.ex3_s_point_two_shortage`,
  `Papers.arxiv_2406_13226.ex3_cost_evaluations`: minimum recovery proportion $s_{\min} = 1/4$,
  shortage at $s = 1/5$, and exact cost evaluations at $s = 1/5$ and $s = 1/4$.
* `Papers.arxiv_2406_13226.ex4Params`, `Papers.arxiv_2406_13226.qEx4`,
  `Papers.arxiv_2406_13226.qEx4Sens`, `Papers.arxiv_2406_13226.ex4_base_cost`,
  `Papers.arxiv_2406_13226.ex4_isModel2UnitCycleOpt`,
  `Papers.arxiv_2406_13226.ex4_sensitivity_hp_15`: variable-$s$ global MIP optimality of
  $((1500, 1250, 2, 1), 77/100)$ with optimal cost $6372.5$, and $+72.36\%$ sensitivity shift when
  $h_p$ increases from $5$ to $15$.

## Source correspondence

* `\label{ex1}` and `\label{table:ex1}` (Section 4, Case I): `ex1Params`, `qEx1A`, `qEx1B`,
  `ex1_admissible_and_feasible`, `ex1_cycle_lengths_and_unit_feasible`, `ex1_table1_row1_cost`–
  `ex1_table1_row6_cost`, `ex1_table1_step_identity`, and `ex1_setup_exceeds_holding_cheaper`.
* `\label{ex2}` and `\label{table:exp-1a}` (Section 4, Case I/II): `ex2Params`, `qEx2`,
  `ex2_minRecoveryProp_eq`, `ex2_table2_feasible`, `ex2_table2_costs`,
  `ex2_qEx2_isModel1UnitCycleOpt_995`, `ex2_qEx2_isModel1UnitCycleOpt_half`, and
  `ex2_literal_without_unit_cycle_lower_bound`.
* `\label{ex3}` (Section 4, Case II): `ex3Params`, `qEx3Paper`, `qEx3Aligned`,
  `ex3_admissible_and_minRecoveryProp`, `ex3_s_point_two_shortage`, and `ex3_cost_evaluations`.
* `\label{Swati}` and `\label{sec4b}` (Section 4 & Section 4.1(ii)): `ex4Params`, `qEx4`,
  `qEx4Sens`, `ex4_base_cost`, `ex4_isModel2UnitCycleOpt`, and `ex4_sensitivity_hp_15`.

## Formalization Notes

* In `\label{table:ex1}`, both $T_p = 21/20 = 1.05$ and $T_r = 45/43 \approx 1.04651$ are printed as
  `1.05` (`|45 / 43 - 21 / 20| = 3 / 860 < 1 / 200`).
* In `\label{table:exp-1a}`, Row 1 lists $s = 0.5$ (`1/2`) alongside cost `829.6`: the exact cost
  at $s = 1/2$ is `701346801 / 802000 ≈ 874.50`, whereas `829.6` is the 1-decimal-place rounding
  of the cost at $s = 0.05$ (`1/20`, `665328801 / 802000 ≈ 829.59`), which falls below
  $s_{\min} = 333/667 \approx 0.49925$. Also, without the unit-cycle lower bound $1 \le T_r$,
  `⟨57, 18, 1, 1⟩ ∈ model1LiteralSet ex2Params` achieves strictly lower cost than `qEx2`.
* In `\label{ex3}`, the reported $s = 0.2$ (`1/5`) yields $R_1 + R_2(0.2) = 960 < 1000 = D_r$,
  violating the no-shortage constraint $D_r \le R_1 + R_2(s)$ whose minimum feasible value is
  $s_{\min} = 1/4 = 0.25$; furthermore, `scheduleCost ex3Params ⟨143, 1001, 1, 7⟩ (1/5)` equals
  `23140807 / 25025 ≈ 924.71` rather than `924.07`, while at $s = 1/4$ it is
  `9456723 / 10010 ≈ 944.73`.
* In `\label{sec4b}` item (ii), at $h_p = 15$ and $(m, n) = (3, 2)$, the unit-cycle schedule
  `⟨751, 834, 3, 2⟩ ∈ model1UnitCycleSet (ex4Params 15)` ($T_r = 1251/1250 \le 751/750 = T_p$)
  achieves cost `20616065569 / 1877000 ≈ 10983.52` (`+72.36%` above `6372.5`).
-/

public section

namespace Papers.arxiv_2406_13226

/-! ### Reusable algebraic lower-bound helpers for discrete MIP optimality -/

private theorem scheduleCost_unfold_rat (P : ReverseLogisticsParams) (Qp Qr m n : ℕ) (s : ℝ) :
    scheduleCost P ⟨Qp, Qr, m, n⟩ s =
      (1 / ((n : ℝ) * (Qp : ℝ) / P.demandNew + (m : ℝ) * (Qr : ℝ) / P.demandRepair)) *
        ((m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew +
          ((Qp : ℝ) * ((n : ℝ) * (Qp : ℝ) / P.demandNew) / 2 +
            (Qr : ℝ) * ((m : ℝ) * (Qr : ℝ) / P.demandRepair) / 2) * P.holdSupply +
          (P.returnPropNew * P.collectPropNew * P.demandNew *
              ((n : ℝ) * (Qp : ℝ) / P.demandNew) ^ 2 / 2 +
            P.returnPropNew * P.collectPropNew * P.demandNew *
              ((n : ℝ) * (Qp : ℝ) / P.demandNew) *
              ((m : ℝ) * (Qr : ℝ) / P.demandRepair) +
            s * P.returnPropRepair * P.demandRepair *
              ((m : ℝ) * (Qr : ℝ) / P.demandRepair) ^ 2 / 2 -
            ((m : ℝ) + 1) / 2 * (Qr : ℝ) * ((m : ℝ) * (Qr : ℝ) / P.demandRepair)) *
            P.holdRepair) := by
  rw [scheduleCost_def, inventoryCost_def, totalCycleLen_def, supplyDepotArea_def,
    eq1RepairArea_eq_simplified, newCycleLen_def, repairCycleLen_def, primaryReturnRate_def,
    secondaryReturnRate_def]

private theorem mul_scheduleCost_ge_quad_form {P : ReverseLogisticsParams} {q : BatchSchedule}
    {s c : ℝ} (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair) (hq : q ∈ model1LiteralSet P)
    (hc1 : c ≤ P.holdSupply * P.demandNew / (2 * (q.cyclesNew : ℝ)) +
      P.holdRepair * primaryReturnRate P / 2)
    (hc2 : 4 * c ≤ 2 * (P.holdSupply * P.demandNew / (2 * (q.cyclesNew : ℝ)) +
      P.holdRepair * primaryReturnRate P / 2) + P.holdRepair * primaryReturnRate P)
    (hc3 : 4 * c ≤ P.holdSupply * P.demandNew / (2 * (q.cyclesNew : ℝ)) +
      P.holdRepair * primaryReturnRate P / 2 + P.holdRepair * primaryReturnRate P +
      ((P.holdSupply - P.holdRepair) * P.demandRepair / (2 * (q.cyclesRepair : ℝ)) +
        P.holdRepair * (secondaryReturnRate P s - P.demandRepair) / 2)) :
    (q.cyclesRepair : ℝ) * P.setupRepair + (q.cyclesNew : ℝ) * P.setupNew +
        c * (totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew) ^ 2 ≤
      totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew * scheduleCost P q s := by
  set Tp : ℝ := newCycleLen P q.batchNew q.cyclesNew
  set Tr : ℝ := repairCycleLen P q.batchRepair q.cyclesRepair
  set T : ℝ := totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew
  set α : ℝ := P.holdSupply * P.demandNew / (2 * (q.cyclesNew : ℝ)) +
    P.holdRepair * primaryReturnRate P / 2
  set β : ℝ := P.holdRepair * primaryReturnRate P
  set γ : ℝ := (P.holdSupply - P.holdRepair) * P.demandRepair / (2 * (q.cyclesRepair : ℝ)) +
    P.holdRepair * (secondaryReturnRate P s - P.demandRepair) / 2
  have hdecomp := mul_inventoryCost_eq_quadratic_decomp (P := P) (Qp := q.batchNew)
    (Qr := q.batchRepair) (m := q.cyclesRepair) (n := q.cyclesNew) s hDp hDr
    hq.1.batchNew_cast_pos hq.1.batchRepair_cast_pos hq.1.one_le_cyclesRepair hq.1.one_le_cyclesNew
  rw [← scheduleCost_def] at hdecomp
  have hquad_rew : T * scheduleCost P q s =
      (q.cyclesRepair : ℝ) * P.setupRepair + (q.cyclesNew : ℝ) * P.setupNew +
        (α * Tp ^ 2 + β * Tp * Tr + γ * Tr ^ 2) := by
    rw [hdecomp]; simp only [α, β, γ, Tp, Tr]; ring
  set u : ℝ := Tp - Tr
  have hu : 0 ≤ u := sub_nonneg.mpr hq.2
  have hTr : 0 ≤ Tr := repairCycleLen_nonneg hDr hq.1.batchRepair_cast_pos.le
  have hform : α * Tp ^ 2 + β * Tp * Tr + γ * Tr ^ 2 =
      α * u ^ 2 + (2 * α + β) * u * Tr + (α + β + γ) * Tr ^ 2 := by simp only [u]; ring
  have hTsq : T ^ 2 = u ^ 2 + 4 * u * Tr + 4 * Tr ^ 2 := by
    simp only [T, totalCycleLen_def, Tp, Tr, u]; ring
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have huTr : 0 ≤ u * Tr := mul_nonneg hu hTr
  have hTr2 : 0 ≤ Tr ^ 2 := sq_nonneg Tr
  have hquad_lb : c * T ^ 2 ≤ α * Tp ^ 2 + β * Tp * Tr + γ * Tr ^ 2 := by
    rw [hform, hTsq]; nlinarith
  linarith

private theorem unitCycle_quad_necessary_bounds {A c B T : ℝ} (hc : 0 < c) (hT2 : 2 ≤ T)
    (hle : A + c * T ^ 2 ≤ B * T) :
    4 * A * c ≤ B ^ 2 ∧ (4 * c < B ∨ A + 4 * c ≤ 2 * B) := by
  refine ⟨?_, ?_⟩
  · have hsq : 0 ≤ (2 * c * T - B) ^ 2 := sq_nonneg _; nlinarith
  · by_cases hBc : B ≤ 4 * c
    · right; have hsq : 0 ≤ (T - 2) ^ 2 := sq_nonneg _; nlinarith
    · left; linarith

private theorem unitCycle_totalCycleLen_lt_of_quad {A c B T T₀ : ℝ} (hc : 0 < c)
    (hderiv : B ≤ 2 * c * T₀) (hpos : 0 < c * T₀ ^ 2 - B * T₀ + A)
    (hle : A + c * T ^ 2 ≤ B * T) :
    T < T₀ := by
  have hsq : 0 ≤ (T - T₀) ^ 2 := sq_nonneg _; nlinarith

/-! ### Example 4.1 (Table 1): Tyre-industry reverse logistics benchmark -/

/-- Parameter family for the tyre-industry reverse logistics benchmark in Section 4
($D_p = 100$, $D_r = 43$, $q = 4/5$, $h_r = 6/5$, $S_r = 1$, $C_w = 1$, with varying
$p, r, h_p, S_p$). -/
noncomputable def ex1Params (p r hp Sp : ℝ) : ReverseLogisticsParams where
  demandNew := 100
  demandRepair := 43
  returnPropNew := p
  collectPropNew := 4 / 5
  returnPropRepair := r
  setupNew := Sp
  setupRepair := 1
  holdSupply := hp
  holdRepair := 6 / 5
  wasteCostRate := 1

theorem ex1Params_def (p r hp Sp : ℝ) :
    ex1Params p r hp Sp =
      { demandNew := 100, demandRepair := 43, returnPropNew := p, collectPropNew := 4 / 5,
        returnPropRepair := r, setupNew := Sp, setupRepair := 1, holdSupply := hp,
        holdRepair := 6 / 5, wasteCostRate := 1 } := by rfl

/-- Optimal integer schedule $(Q_p, Q_r, m, n) = (35, 15, 3, 3)$ for the high-setup regime
$(h_p, S_p) = (1.6, 10)$ in Table 1. -/
def qEx1A : BatchSchedule := ⟨35, 15, 3, 3⟩

theorem qEx1A_def : qEx1A = ⟨35, 15, 3, 3⟩ := by rfl

/-- Optimal integer schedule $(Q_p, Q_r, m, n) = (5, 3, 15, 21)$ for the high-holding regime
$(h_p, S_p) = (10, 1.6)$ in Table 1. -/
def qEx1B : BatchSchedule := ⟨5, 3, 15, 21⟩

theorem qEx1B_def : qEx1B = ⟨5, 3, 15, 21⟩ := by rfl

/-- Admissibility and repair-depot no-shortage feasibility at $s = 7/10$ across all six parameter
configurations of Table 1. -/
theorem ex1_admissible_and_feasible {p r hp Sp : ℝ}
    (hpr : (p, r) = (2 / 5, 2 / 5) ∨ (p, r) = (3 / 5, 3 / 5) ∨ (p, r) = (4 / 5, 4 / 5))
    (hhS : (hp, Sp) = (8 / 5, 10) ∨ (hp, Sp) = (10, 8 / 5)) :
    AdmissibleParams (ex1Params p r hp Sp) ∧
      (ex1Params p r hp Sp).demandRepair ≤ repairableStockRate (ex1Params p r hp Sp) (7 / 10) := by
  rw [admissibleParams_iff, repairableStockRate_def, primaryReturnRate_def, secondaryReturnRate_def]
  rcases hpr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hhS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [ex1Params_def] <;> norm_num

/-- Exact phase cycle lengths $T_p = 21/20 = 1.05$ and $T_r = 45/43 \approx 1.04651$ (within
$1/200$ of $1.05$) and unit-cycle feasibility of `qEx1A` and `qEx1B`. -/
theorem ex1_cycle_lengths_and_unit_feasible (p r hp Sp : ℝ) :
    newCycleLen (ex1Params p r hp Sp) 35 3 = 21 / 20 ∧
      repairCycleLen (ex1Params p r hp Sp) 15 3 = 45 / 43 ∧
      newCycleLen (ex1Params p r hp Sp) 5 21 = 21 / 20 ∧
      repairCycleLen (ex1Params p r hp Sp) 3 15 = 45 / 43 ∧
      |45 / 43 - (21 / 20 : ℝ)| < 1 / 200 ∧
      qEx1A ∈ model1UnitCycleSet (ex1Params p r hp Sp) ∧
      qEx1B ∈ model1UnitCycleSet (ex1Params p r hp Sp) := by
  simp only [newCycleLen_def, repairCycleLen_def, mem_model1UnitCycleSet, mem_model1LiteralSet,
    isPositiveSchedule_iff, qEx1A_def, qEx1B_def, ex1Params_def]
  norm_num

/-- Row 1 of Table 1 ($(p, r, h_p, S_p) = (0.4, 0.4, 1.6, 10)$, schedule `qEx1A`): exact rational
cost and 2-decimal-place rounding to `51.78`. -/
theorem ex1_table1_row1_cost :
    scheduleCost (ex1Params (2 / 5) (2 / 5) (8 / 5) 10) qEx1A (7 / 10) = 778004 / 15025 ∧
      |scheduleCost (ex1Params (2 / 5) (2 / 5) (8 / 5) 10) qEx1A (7 / 10) - 5178 / 100| <
        1 / 200 := by
  have hval : scheduleCost (ex1Params (2 / 5) (2 / 5) (8 / 5) 10) qEx1A (7 / 10) =
      778004 / 15025 := by
    rw [qEx1A_def, scheduleCost_unfold_rat]
    simp only [ex1Params_def, Nat.cast_ofNat]; norm_num
  rw [hval]; norm_num

/-- Row 2 of Table 1 ($(p, r, h_p, S_p) = (0.4, 0.4, 10, 1.6)$, schedule `qEx1B`): exact rational
cost and 2-decimal-place rounding to `62.81`. -/
theorem ex1_table1_row2_cost :
    scheduleCost (ex1Params (2 / 5) (2 / 5) 10 (8 / 5)) qEx1B (7 / 10) = 943729 / 15025 ∧
      |scheduleCost (ex1Params (2 / 5) (2 / 5) 10 (8 / 5)) qEx1B (7 / 10) - 6281 / 100| <
        1 / 200 := by
  have hval : scheduleCost (ex1Params (2 / 5) (2 / 5) 10 (8 / 5)) qEx1B (7 / 10) =
      943729 / 15025 := by
    rw [qEx1B_def, scheduleCost_unfold_rat]
    simp only [ex1Params_def, Nat.cast_ofNat]; norm_num
  rw [hval]; norm_num

/-- Row 3 of Table 1 ($(p, r, h_p, S_p) = (0.6, 0.6, 1.6, 10)$, schedule `qEx1A`): exact rational
cost and 2-decimal-place rounding to `68.78`. -/
theorem ex1_table1_row3_cost :
    scheduleCost (ex1Params (3 / 5) (3 / 5) (8 / 5) 10) qEx1A (7 / 10) = 1033406 / 15025 ∧
      |scheduleCost (ex1Params (3 / 5) (3 / 5) (8 / 5) 10) qEx1A (7 / 10) - 6878 / 100| <
        1 / 200 := by
  have hval : scheduleCost (ex1Params (3 / 5) (3 / 5) (8 / 5) 10) qEx1A (7 / 10) =
      1033406 / 15025 := by
    rw [qEx1A_def, scheduleCost_unfold_rat]
    simp only [ex1Params_def, Nat.cast_ofNat]; norm_num
  rw [hval]; norm_num

/-- Row 4 of Table 1 ($(p, r, h_p, S_p) = (0.6, 0.6, 10, 1.6)$, schedule `qEx1B`): exact rational
cost and 2-decimal-place rounding to `79.81`. -/
theorem ex1_table1_row4_cost :
    scheduleCost (ex1Params (3 / 5) (3 / 5) 10 (8 / 5)) qEx1B (7 / 10) = 1199131 / 15025 ∧
      |scheduleCost (ex1Params (3 / 5) (3 / 5) 10 (8 / 5)) qEx1B (7 / 10) - 7981 / 100| <
        1 / 200 := by
  have hval : scheduleCost (ex1Params (3 / 5) (3 / 5) 10 (8 / 5)) qEx1B (7 / 10) =
      1199131 / 15025 := by
    rw [qEx1B_def, scheduleCost_unfold_rat]
    simp only [ex1Params_def, Nat.cast_ofNat]; norm_num
  rw [hval]; norm_num

/-- Row 5 of Table 1 ($(p, r, h_p, S_p) = (0.8, 0.8, 1.6, 10)$, schedule `qEx1A`): exact rational
cost and 2-decimal-place rounding to `85.78`. -/
theorem ex1_table1_row5_cost :
    scheduleCost (ex1Params (4 / 5) (4 / 5) (8 / 5) 10) qEx1A (7 / 10) = 1288808 / 15025 ∧
      |scheduleCost (ex1Params (4 / 5) (4 / 5) (8 / 5) 10) qEx1A (7 / 10) - 8578 / 100| <
        1 / 200 := by
  have hval : scheduleCost (ex1Params (4 / 5) (4 / 5) (8 / 5) 10) qEx1A (7 / 10) =
      1288808 / 15025 := by
    rw [qEx1A_def, scheduleCost_unfold_rat]
    simp only [ex1Params_def, Nat.cast_ofNat]; norm_num
  rw [hval]; norm_num

/-- Row 6 of Table 1 ($(p, r, h_p, S_p) = (0.8, 0.8, 10, 1.6)$, schedule `qEx1B`): exact rational
cost and 2-decimal-place rounding to `96.81`. -/
theorem ex1_table1_row6_cost :
    scheduleCost (ex1Params (4 / 5) (4 / 5) 10 (8 / 5)) qEx1B (7 / 10) = 1454533 / 15025 ∧
      |scheduleCost (ex1Params (4 / 5) (4 / 5) 10 (8 / 5)) qEx1B (7 / 10) - 9681 / 100| <
        1 / 200 := by
  have hval : scheduleCost (ex1Params (4 / 5) (4 / 5) 10 (8 / 5)) qEx1B (7 / 10) =
      1454533 / 15025 := by
    rw [qEx1B_def, scheduleCost_unfold_rat]
    simp only [ex1Params_def, Nat.cast_ofNat]; norm_num
  rw [hval]; norm_num

/-- Exact $+255402 / 15025 \approx +16.9985$ cost increment (matching the $+17.00$ step in Table 1)
under $(p, r) \mapsto (p + 1/5, r + 1/5)$ on `qEx1A` and `qEx1B`. -/
theorem ex1_table1_step_identity (p r hp Sp : ℝ) {q : BatchSchedule}
    (hq : q = qEx1A ∨ q = qEx1B) :
    scheduleCost (ex1Params (p + 1 / 5) (r + 1 / 5) hp Sp) q (7 / 10) -
        scheduleCost (ex1Params p r hp Sp) q (7 / 10) = 255402 / 15025 ∧
      1699 / 100 <
        scheduleCost (ex1Params (p + 1 / 5) (r + 1 / 5) hp Sp) q (7 / 10) -
          scheduleCost (ex1Params p r hp Sp) q (7 / 10) ∧
      scheduleCost (ex1Params (p + 1 / 5) (r + 1 / 5) hp Sp) q (7 / 10) -
        scheduleCost (ex1Params p r hp Sp) q (7 / 10) < 1701 / 100 := by
  have hdiff : scheduleCost (ex1Params (p + 1 / 5) (r + 1 / 5) hp Sp) q (7 / 10) -
      scheduleCost (ex1Params p r hp Sp) q (7 / 10) = 255402 / 15025 := by
    rcases hq with rfl | rfl
    · rw [qEx1A_def, scheduleCost_unfold_rat, scheduleCost_unfold_rat]
      simp only [ex1Params_def, Nat.cast_ofNat]; ring
    · rw [qEx1B_def, scheduleCost_unfold_rat, scheduleCost_unfold_rat]
      simp only [ex1Params_def, Nat.cast_ofNat]; ring
  rw [hdiff]; exact ⟨rfl, by norm_num, by norm_num⟩

/-- Setup-exceeding-holding regime $(h_p, S_p) = (1.6, 10)$ yields strictly lower cost than the
holding-exceeding-setup regime $(h_p, S_p) = (10, 1.6)$ across all three $(p, r)$ levels in
Table 1. -/
theorem ex1_setup_exceeds_holding_cheaper {p : ℝ} (hp : p = 2 / 5 ∨ p = 3 / 5 ∨ p = 4 / 5) :
    scheduleCost (ex1Params p p (8 / 5) 10) qEx1A (7 / 10) <
      scheduleCost (ex1Params p p 10 (8 / 5)) qEx1B (7 / 10) := by
  rcases hp with rfl | rfl | rfl
  · rw [ex1_table1_row1_cost.1, ex1_table1_row2_cost.1]; norm_num
  · rw [ex1_table1_row3_cost.1, ex1_table1_row4_cost.1]; norm_num
  · rw [ex1_table1_row5_cost.1, ex1_table1_row6_cost.1]; norm_num

/-! ### Example 4.2 (Table 2): Global MIP optimality and unit-cycle necessity -/

/-- Parameter configuration for the second numerical benchmark in Section 4 ($D_p = D_r = 200$,
$p = r = 0.667$, $q = 1$, $S_p = 144$, $S_r = 72$, $h_p = 12$, $h_r = 3$, $C_w = 1$). -/
noncomputable def ex2Params : ReverseLogisticsParams where
  demandNew := 200
  demandRepair := 200
  returnPropNew := 667 / 1000
  collectPropNew := 1
  returnPropRepair := 667 / 1000
  setupNew := 144
  setupRepair := 72
  holdSupply := 12
  holdRepair := 3
  wasteCostRate := 1

theorem ex2Params_def :
    ex2Params =
      { demandNew := 200, demandRepair := 200, returnPropNew := 667 / 1000, collectPropNew := 1,
        returnPropRepair := 667 / 1000, setupNew := 144, setupRepair := 72, holdSupply := 12,
        holdRepair := 3, wasteCostRate := 1 } := by rfl

/-- Optimal integer schedule $(Q_p, Q_r, m, n) = (67, 50, 4, 3)$ reported in Table 2. -/
def qEx2 : BatchSchedule := ⟨67, 50, 4, 3⟩

theorem qEx2_def : qEx2 = ⟨67, 50, 4, 3⟩ := by rfl

/-- Admissibility of `ex2Params` and unit-cycle feasibility of `qEx2` with $T_p = 1.005$ and
$T_r = 1$. -/
theorem ex2_admissible_and_qEx2_mem :
    AdmissibleParams ex2Params ∧ qEx2 ∈ model1UnitCycleSet ex2Params ∧
      newCycleLen ex2Params 67 3 = 201 / 200 ∧
      repairCycleLen ex2Params 50 4 = 1 := by
  rw [admissibleParams_iff, mem_model1UnitCycleSet, mem_model1LiteralSet, isPositiveSchedule_iff]
  simp only [newCycleLen_def, repairCycleLen_def, qEx2_def, ex2Params_def]
  norm_num

/-- Exact minimum secondary recovery proportion $s_{\min}(\mathrm{ex2Params}) = 333 / 667$
($0.499 < s_{\min} < 0.5$). -/
theorem ex2_minRecoveryProp_eq :
    minRecoveryProp ex2Params = 333 / 667 ∧
      499 / 1000 < minRecoveryProp ex2Params ∧ minRecoveryProp ex2Params < 1 / 2 := by
  have hval : minRecoveryProp ex2Params = 333 / 667 := by
    rw [minRecoveryProp_def, primaryReturnRate_def]; simp only [ex2Params_def]; norm_num
  rw [hval]; exact ⟨rfl, by norm_num, by norm_num⟩

/-- Feasibility of $s = 1/2$ ($0.5$) and infeasibility of $s = 2/5$ ($0.4$) and $s = 1/20$ ($0.05$)
under the no-shortage condition $D_r \le R_1 + R_2(s)$ for `ex2Params`. -/
theorem ex2_table2_feasible :
    ex2Params.demandRepair ≤ repairableStockRate ex2Params (1 / 2) ∧
      ¬ (ex2Params.demandRepair ≤ repairableStockRate ex2Params (2 / 5)) ∧
      ¬ (ex2Params.demandRepair ≤ repairableStockRate ex2Params (1 / 20)) := by
  simp only [repairableStockRate_def, primaryReturnRate_def, secondaryReturnRate_def, ex2Params_def]
  norm_num

/-- Exact rational evaluations and 1-decimal-place rounding bounds (`|cost - r / 10| < 1 / 20`)
for all five rows of Table 2, together with the $s = 0.05$ (`1/20`) evaluation accounting for
Row 1's printed `829.6`. -/
theorem ex2_table2_costs :
    (scheduleCost ex2Params qEx2 (1 / 2) = 701346801 / 802000 ∧
      |scheduleCost ex2Params qEx2 (1 / 2) - 8745 / 10| < 1 / 20) ∧
    (scheduleCost ex2Params qEx2 (1 / 20) = 665328801 / 802000 ∧
      |scheduleCost ex2Params qEx2 (1 / 20) - 8296 / 10| < 1 / 20) ∧
    (scheduleCost ex2Params qEx2 (7 / 10) = 717354801 / 802000 ∧
      |scheduleCost ex2Params qEx2 (7 / 10) - 8945 / 10| < 1 / 20) ∧
    (scheduleCost ex2Params qEx2 (99 / 100) = 740566401 / 802000 ∧
      |scheduleCost ex2Params qEx2 (99 / 100) - 9234 / 10| < 1 / 20) ∧
    (scheduleCost ex2Params qEx2 (995 / 1000) = 740966601 / 802000 ∧
      |scheduleCost ex2Params qEx2 (995 / 1000) - 9239 / 10| < 1 / 20) ∧
    (scheduleCost ex2Params qEx2 1 = 741366801 / 802000 ∧
      |scheduleCost ex2Params qEx2 1 - 9244 / 10| < 1 / 20) := by
  have h1 : scheduleCost ex2Params qEx2 (1 / 2) = 701346801 / 802000 := by
    rw [qEx2_def, scheduleCost_unfold_rat]
    simp only [ex2Params_def, Nat.cast_ofNat]; norm_num
  have h05 : scheduleCost ex2Params qEx2 (1 / 20) = 665328801 / 802000 := by
    rw [qEx2_def, scheduleCost_unfold_rat]
    simp only [ex2Params_def, Nat.cast_ofNat]; norm_num
  have h2 : scheduleCost ex2Params qEx2 (7 / 10) = 717354801 / 802000 := by
    rw [qEx2_def, scheduleCost_unfold_rat]
    simp only [ex2Params_def, Nat.cast_ofNat]; norm_num
  have h3 : scheduleCost ex2Params qEx2 (99 / 100) = 740566401 / 802000 := by
    rw [qEx2_def, scheduleCost_unfold_rat]
    simp only [ex2Params_def, Nat.cast_ofNat]; norm_num
  have h4 : scheduleCost ex2Params qEx2 (995 / 1000) = 740966601 / 802000 := by
    rw [qEx2_def, scheduleCost_unfold_rat]
    simp only [ex2Params_def, Nat.cast_ofNat]; norm_num
  have h5 : scheduleCost ex2Params qEx2 1 = 741366801 / 802000 := by
    rw [qEx2_def, scheduleCost_unfold_rat]
    simp only [ex2Params_def, Nat.cast_ofNat, one_mul, mul_one]; norm_num
  refine ⟨⟨h1, by rw [h1]; norm_num⟩, ⟨h05, by rw [h05]; norm_num⟩, ⟨h2, by rw [h2]; norm_num⟩,
    ⟨h3, by rw [h3]; norm_num⟩, ⟨h4, by rw [h4]; norm_num⟩, ⟨h5, by rw [h5]; norm_num⟩⟩

private theorem ex2_m1_n_ge4_false {q : BatchSchedule} {s B : ℝ} (hs : 1 / 2 ≤ s) (hB924 : B ≤ 924)
    (hq : q ∈ model1UnitCycleSet ex2Params) (hcost : scheduleCost ex2Params q s ≤ B)
    (hm1_eq : q.cyclesRepair = 1) (hn4 : 4 ≤ q.cyclesNew) : False := by
  set m := q.cyclesRepair
  set n := q.cyclesNew
  have hP := ex2_admissible_and_qEx2_mem.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hq.1.1.one_le_cyclesNew
  have hTr1 : 1 ≤ repairCycleLen ex2Params q.batchRepair m := hq.2
  have hTpTr : repairCycleLen ex2Params q.batchRepair m ≤ newCycleLen ex2Params q.batchNew n :=
    hq.1.2
  have hT2 : 2 ≤ totalCycleLen ex2Params q.batchNew q.batchRepair m n := by
    rw [totalCycleLen_def]; linarith
  have hT_pos : 0 < totalCycleLen ex2Params q.batchNew q.batchRepair m n := by linarith
  have hR1 : primaryReturnRate ex2Params = 667 / 5 := by
    rw [primaryReturnRate_def]; simp only [ex2Params_def]; norm_num
  have hR2 : 667 / 10 ≤ secondaryReturnRate ex2Params s := by
    rw [secondaryReturnRate_def]; simp only [ex2Params_def]; nlinarith
  have hdecomp := mul_inventoryCost_eq_quadratic_decomp (P := ex2Params) (Qp := q.batchNew)
    (Qr := q.batchRepair) (m := m) (n := n) s hP.demandNew_pos hP.demandRepair_pos
    hq.1.1.batchNew_cast_pos hq.1.1.batchRepair_cast_pos hq.1.1.one_le_cyclesRepair
    hq.1.1.one_le_cyclesNew
  rw [← scheduleCost_def, hR1, totalCycleLen_def] at hdecomp
  rw [totalCycleLen_def] at hT2 hT_pos
  have hmn_eq : (m : ℝ) = 1 := by exact_mod_cast hm1_eq
  rw [hmn_eq] at hdecomp
  generalize newCycleLen ex2Params q.batchNew n = Tp at hdecomp hTpTr hT2 hT_pos ⊢
  generalize repairCycleLen ex2Params q.batchRepair m = Tr at hdecomp hTr1 hTpTr hT2 hT_pos ⊢
  have hTr_sq : (1 : ℝ) ≤ Tr ^ 2 := by nlinarith
  have hdecomp' : (Tp + Tr) * scheduleCost ex2Params q s =
      72 + 144 * (n : ℝ) +
        (12 * 200 / (2 * (n : ℝ)) + 3 * (667 / 5) / 2) * Tp ^ 2 +
        (3 * (667 / 5)) * (Tp * Tr) +
        ((12 - 3) * 200 / (2 * (1 : ℝ)) +
          3 * (secondaryReturnRate ex2Params s - 200) / 2) * Tr ^ 2 := by
    rw [hdecomp]; simp only [ex2Params_def]; ring
  have hring :
      (2001 / 10) * (Tp + Tr) ^ 2 + (1200 / (n : ℝ)) * (Tp + Tr) * (Tp - Tr) +
        (1200 / (n : ℝ) +
            ((12 - 3) * 200 / (2 * (1 : ℝ)) + 3 * (secondaryReturnRate ex2Params s - 200) / 2 -
              2001 / 10)) *
          Tr ^ 2 =
      (12 * 200 / (2 * (n : ℝ)) + 3 * (667 / 5) / 2) * Tp ^ 2 +
        (3 * (667 / 5)) * (Tp * Tr) +
        ((12 - 3) * 200 / (2 * (1 : ℝ)) + 3 * (secondaryReturnRate ex2Params s - 200) / 2) *
          Tr ^ 2 := by ring
  have hdiff_nonneg : 0 ≤ (1200 / (n : ℝ)) * (Tp + Tr) * (Tp - Tr) := by
    have : 0 ≤ Tp - Tr := by linarith
    positivity
  have hcoeff_pos : (9999 : ℝ) / 20 ≤ 1200 / (n : ℝ) +
      ((12 - 3) * 200 / (2 * (1 : ℝ)) + 3 * (secondaryReturnRate ex2Params s - 200) / 2 -
        2001 / 10) := by
    have : 0 < 1200 / (n : ℝ) := by positivity
    linarith
  have hquad1 : (72 + 144 * (n : ℝ) + 9999 / 20) + (2001 / 10) * (Tp + Tr) ^ 2 ≤
      (Tp + Tr) * scheduleCost ex2Params q s := by nlinarith
  have hle1 : (72 + 144 * (n : ℝ) + 9999 / 20) + (2001 / 10) * (Tp + Tr) ^ 2 ≤
      B * (Tp + Tr) :=
    hquad1.trans ((mul_le_mul_of_nonneg_left hcost hT_pos.le).trans_eq (mul_comm _ _))
  obtain ⟨hnec1_1, _⟩ := unitCycle_quad_necessary_bounds (by norm_num) hT2 hle1
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  nlinarith

private theorem ex2_m1_n3_false {q : BatchSchedule} {s B : ℝ} (hs : 1 / 2 ≤ s) (hB924 : B ≤ 924)
    (hq : q ∈ model1UnitCycleSet ex2Params) (hcost : scheduleCost ex2Params q s ≤ B)
    (hm1_eq : q.cyclesRepair = 1) (hn3_eq : q.cyclesNew = 3) : False := by
  set m := q.cyclesRepair
  set n := q.cyclesNew
  have hP := ex2_admissible_and_qEx2_mem.1
  have hTr1 : 1 ≤ repairCycleLen ex2Params q.batchRepair m := hq.2
  have hTpTr : repairCycleLen ex2Params q.batchRepair m ≤ newCycleLen ex2Params q.batchNew n :=
    hq.1.2
  have hT_pos : 0 < totalCycleLen ex2Params q.batchNew q.batchRepair m n := by
    rw [totalCycleLen_def]; linarith
  have hR1 : primaryReturnRate ex2Params = 667 / 5 := by
    rw [primaryReturnRate_def]; simp only [ex2Params_def]; norm_num
  have hR2 : 667 / 10 ≤ secondaryReturnRate ex2Params s := by
    rw [secondaryReturnRate_def]; simp only [ex2Params_def]; nlinarith
  have hdecomp := mul_inventoryCost_eq_quadratic_decomp (P := ex2Params) (Qp := q.batchNew)
    (Qr := q.batchRepair) (m := m) (n := n) s hP.demandNew_pos hP.demandRepair_pos
    hq.1.1.batchNew_cast_pos hq.1.1.batchRepair_cast_pos hq.1.1.one_le_cyclesRepair
    hq.1.1.one_le_cyclesNew
  rw [← scheduleCost_def, hR1, totalCycleLen_def] at hdecomp
  rw [totalCycleLen_def] at hT_pos
  have hmn_eq : (m : ℝ) = 1 := by exact_mod_cast hm1_eq
  have hnn_eq : (n : ℝ) = 3 := by exact_mod_cast hn3_eq
  rw [hmn_eq, hnn_eq] at hdecomp
  generalize newCycleLen ex2Params q.batchNew n = Tp at hdecomp hTpTr hT_pos ⊢
  generalize repairCycleLen ex2Params q.batchRepair m = Tr at hdecomp hTr1 hTpTr hT_pos ⊢
  have hdecomp' : (Tp + Tr) * scheduleCost ex2Params q s =
      504 + (6001 / 10) * Tp ^ 2 + (4002 / 10) * (Tp * Tr) +
        ((12 - 3) * 200 / (2 * (1 : ℝ)) +
          3 * (secondaryReturnRate ex2Params s - 200) / 2) * Tr ^ 2 := by
    rw [hdecomp]; simp only [ex2Params_def]; ring
  have hTr_sq : 0 ≤ Tr ^ 2 := sq_nonneg Tr
  have hcoeff_Tr : (14001 : ℝ) / 20 ≤
      (12 - 3) * 200 / (2 * (1 : ℝ)) + 3 * (secondaryReturnRate ex2Params s - 200) / 2 := by
    linarith
  have hle13 : 504 + (6001 / 10) * Tp ^ 2 + (4002 / 10) * (Tp * Tr) +
      (14001 / 20) * Tr ^ 2 ≤ 924 * (Tp + Tr) := by
    have h1 : (Tp + Tr) * scheduleCost ex2Params q s ≤ 924 * (Tp + Tr) :=
      ((mul_le_mul_of_nonneg_left hcost hT_pos.le).trans_eq (mul_comm _ _)).trans
        (mul_le_mul_of_nonneg_right hB924 hT_pos.le)
    have h2 : (14001 : ℝ) / 20 * Tr ^ 2 ≤
        ((12 - 3) * 200 / (2 * (1 : ℝ)) +
          3 * (secondaryReturnRate ex2Params s - 200) / 2) * Tr ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_Tr hTr_sq
    linarith
  have hTp1 : 1 ≤ Tp := hTr1.trans hTpTr
  have h_u : 0 ≤ Tp - 1 := sub_nonneg.mpr hTp1
  have h_v : 0 ≤ Tr - 1 := sub_nonneg.mpr hTr1
  have h_sos :
      504 + (6001 / 10) * Tp ^ 2 + (4002 / 10) * (Tp * Tr) + (14001 / 20) * Tr ^ 2 -
        924 * (Tp + Tr) =
      (6001 / 10) * (Tp - 1) ^ 2 + (4002 / 10) * (Tp - 1) * (Tr - 1) +
        (14001 / 20) * (Tr - 1) ^ 2 + (6764 / 10) * (Tp - 1) +
        (8763 / 10) * (Tr - 1) + 7127 / 20 := by ring
  have h_pos_sos : 0 <
      (6001 / 10) * (Tp - 1) ^ 2 + (4002 / 10) * (Tp - 1) * (Tr - 1) +
        (14001 / 20) * (Tr - 1) ^ 2 + (6764 / 10) * (Tp - 1) +
        (8763 / 10) * (Tr - 1) + 7127 / 20 := by positivity
  linarith

private theorem ex2_quad_cut {q : BatchSchedule} {s B : ℝ} (hs : 1 / 2 ≤ s) (hB924 : B ≤ 924)
    (hq : q ∈ model1UnitCycleSet ex2Params) (hcost : scheduleCost ex2Params q s ≤ B) :
    1 ≤ q.cyclesRepair ∧ q.cyclesRepair ≤ 27 ∧ 1 ≤ q.cyclesNew ∧ q.cyclesNew ≤ 14 ∧
      2 ≤ totalCycleLen ex2Params q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew ∧
      (72 * (q.cyclesRepair : ℝ) + 144 * (q.cyclesNew : ℝ)) +
          (300 / (q.cyclesNew : ℝ) + 225 / (q.cyclesRepair : ℝ) + 2001 / 20) *
            (totalCycleLen ex2Params q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew) ^ 2 ≤
        B * totalCycleLen ex2Params q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew ∧
      4 * (72 * (q.cyclesRepair : ℝ) + 144 * (q.cyclesNew : ℝ)) *
          (300 / (q.cyclesNew : ℝ) + 225 / (q.cyclesRepair : ℝ) + 2001 / 20) ≤ B ^ 2 ∧
      (4 * (300 / (q.cyclesNew : ℝ) + 225 / (q.cyclesRepair : ℝ) + 2001 / 20) < B ∨
        72 * (q.cyclesRepair : ℝ) + 144 * (q.cyclesNew : ℝ) +
          4 * (300 / (q.cyclesNew : ℝ) + 225 / (q.cyclesRepair : ℝ) + 2001 / 20) ≤ 2 * B) := by
  set m := q.cyclesRepair
  set n := q.cyclesNew
  have hP := ex2_admissible_and_qEx2_mem.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hq.1.1.one_le_cyclesRepair
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hq.1.1.one_le_cyclesNew
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hq.1.1.one_le_cyclesRepair
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq.1.1.one_le_cyclesNew
  have hTr1 : 1 ≤ repairCycleLen ex2Params q.batchRepair m := hq.2
  have hTpTr : repairCycleLen ex2Params q.batchRepair m ≤ newCycleLen ex2Params q.batchNew n :=
    hq.1.2
  have hT2 : 2 ≤ totalCycleLen ex2Params q.batchNew q.batchRepair m n := by
    rw [totalCycleLen_def]; linarith
  have hT_pos : 0 < totalCycleLen ex2Params q.batchNew q.batchRepair m n := by linarith
  have hR1 : primaryReturnRate ex2Params = 667 / 5 := by
    rw [primaryReturnRate_def]; simp only [ex2Params_def]; norm_num
  have hR2 : 667 / 10 ≤ secondaryReturnRate ex2Params s := by
    rw [secondaryReturnRate_def]; simp only [ex2Params_def]; nlinarith
  have hA_eq : 72 * (m : ℝ) + 144 * (n : ℝ) =
      (m : ℝ) * ex2Params.setupRepair + (n : ℝ) * ex2Params.setupNew := by
    simp only [ex2Params_def]; ring
  have hmul0 := mul_scheduleCost_ge_quad_form (s := s) (c := 2001 / 20)
    hP.demandNew_pos hP.demandRepair_pos hq.1
    (by rw [hR1]; simp only [ex2Params_def]
        have : 0 < 12 * 200 / (2 * (n : ℝ)) := by positivity
        linarith)
    (by rw [hR1]; simp only [ex2Params_def]
        have : 0 < 2 * (12 * 200 / (2 * (n : ℝ))) := by positivity
        linarith)
    (by rw [hR1]; simp only [ex2Params_def]
        have : 0 < 12 * 200 / (2 * (n : ℝ)) := by positivity
        have : 0 < (12 - 3) * 200 / (2 * (m : ℝ)) := by positivity
        have hR2' : (667 : ℝ) / 10 ≤ secondaryReturnRate ex2Params s := hR2
        simp only [ex2Params_def] at hR2'
        linarith)
  have hle_B0 : (72 * (m : ℝ) + 144 * (n : ℝ)) +
      (2001 / 20) * (totalCycleLen ex2Params q.batchNew q.batchRepair m n) ^ 2 ≤
      B * totalCycleLen ex2Params q.batchNew q.batchRepair m n := by
    rw [hA_eq]
    exact hmul0.trans ((mul_le_mul_of_nonneg_left hcost hT_pos.le).trans_eq (mul_comm _ _))
  obtain ⟨hnec0, _⟩ := unitCycle_quad_necessary_bounds (by norm_num) hT2 hle_B0
  have hBT_pos : 0 < B * totalCycleLen ex2Params q.batchNew q.batchRepair m n := by
    linarith [show 0 < 72 * (m : ℝ) + 144 * (n : ℝ) by positivity,
      show 0 ≤ (2001 : ℝ) / 20 * (totalCycleLen ex2Params q.batchNew q.batchRepair m n) ^ 2 by
        positivity]
  have hB_nonneg : 0 ≤ B := nonneg_of_mul_nonneg_left hBT_pos.le hT_pos
  have hB_sq : B ^ 2 ≤ 924 ^ 2 := by nlinarith
  have hm_lt28 : m < 28 := by exact_mod_cast (show (m : ℝ) < 28 by linarith)
  have hm27 : m ≤ 27 := by omega
  have hn_lt15 : n < 15 := by exact_mod_cast (show (n : ℝ) < 15 by linarith)
  have hn14 : n ≤ 14 := by omega
  by_cases hm1_n4 : m = 1 ∧ 4 ≤ n
  · exact False.elim (ex2_m1_n_ge4_false hs hB924 hq hcost hm1_n4.1 hm1_n4.2)
  by_cases hm1_n3 : m = 1 ∧ n = 3
  · exact False.elim (ex2_m1_n3_false hs hB924 hq hcost hm1_n3.1 hm1_n3.2)
  have hm1_nat : 1 ≤ m := hq.1.1.one_le_cyclesRepair
  have hmn_trade : 225 / (m : ℝ) ≤ 300 / (n : ℝ) + 2001 / 20 := by
    have hn14_r : (n : ℝ) ≤ 14 := by exact_mod_cast hn14
    by_cases hm2 : 2 ≤ m
    · have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have h_m : 225 / (m : ℝ) ≤ 225 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm2_r
      have h_n : 300 / (14 : ℝ) ≤ 300 / (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hn_pos hn14_r
      linarith
    · have hm_eq1 : m = 1 := by omega
      have hn2 : n ≤ 2 := by
        by_contra hge
        have hn3_ge : 3 ≤ n := Nat.lt_of_not_ge hge
        by_cases hn3_eq : n = 3
        · exact hm1_n3 ⟨hm_eq1, hn3_eq⟩
        · exact hm1_n4 ⟨hm_eq1, by omega⟩
      have hn2_r : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
      have h_m : 225 / (m : ℝ) ≤ 225 := div_le_self (by norm_num) hm1
      have h_n : 300 / (2 : ℝ) ≤ 300 / (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hn_pos hn2_r
      linarith
  have h_hs : ex2Params.holdSupply = 12 := rfl
  have h_dn : ex2Params.demandNew = 200 := rfl
  have h_hr : ex2Params.holdRepair = 3 := rfl
  have h_dr : ex2Params.demandRepair = 200 := rfl
  set c : ℝ := 300 / (n : ℝ) + 225 / (m : ℝ) + 2001 / 20
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc1 : c ≤ ex2Params.holdSupply * ex2Params.demandNew / (2 * (n : ℝ)) +
      ex2Params.holdRepair * primaryReturnRate ex2Params / 2 := by
    rw [hR1, h_hs, h_dn, h_hr]; dsimp only [c]
    have hsplit : 12 * 200 / (2 * (n : ℝ)) = 300 / (n : ℝ) + 900 / (n : ℝ) := by ring
    have h900 : 900 / (n : ℝ) = 3 * (300 / (n : ℝ)) := by ring
    have hn_pos' : 0 < 300 / (n : ℝ) := by positivity
    rw [hsplit, h900]; linarith
  have hc2 : 4 * c ≤ 2 * (ex2Params.holdSupply * ex2Params.demandNew / (2 * (n : ℝ)) +
      ex2Params.holdRepair * primaryReturnRate ex2Params / 2) +
      ex2Params.holdRepair * primaryReturnRate ex2Params := by
    rw [hR1, h_hs, h_dn, h_hr]; dsimp only [c]
    have h1 : 2 * (12 * 200 / (2 * (n : ℝ)) + 3 * (667 / 5) / 2) + 3 * (667 / 5) =
        1200 / (n : ℝ) + 1200 / (n : ℝ) + 8004 / 10 := by ring
    have h2 : 4 * (300 / (n : ℝ) + 225 / (m : ℝ) + 2001 / 20) =
        1200 / (n : ℝ) + 900 / (m : ℝ) + 4002 / 10 := by ring
    have h4m : 900 / (m : ℝ) = 4 * (225 / (m : ℝ)) := by ring
    have h4n : 1200 / (n : ℝ) = 4 * (300 / (n : ℝ)) := by ring
    rw [h1, h2, h4m, h4n]; linarith [hmn_trade]
  have hc3 : 4 * c ≤ ex2Params.holdSupply * ex2Params.demandNew / (2 * (n : ℝ)) +
      ex2Params.holdRepair * primaryReturnRate ex2Params / 2 +
      ex2Params.holdRepair * primaryReturnRate ex2Params +
      ((ex2Params.holdSupply - ex2Params.holdRepair) * ex2Params.demandRepair /
          (2 * (m : ℝ)) +
        ex2Params.holdRepair * (secondaryReturnRate ex2Params s - ex2Params.demandRepair) / 2) := by
    rw [hR1, h_hs, h_dn, h_hr, h_dr]; dsimp only [c]
    have h1 : 12 * 200 / (2 * (n : ℝ)) + 3 * (667 / 5) / 2 + 3 * (667 / 5) +
        ((12 - 3) * 200 / (2 * (m : ℝ)) + 3 * (secondaryReturnRate ex2Params s - 200) / 2) =
        1200 / (n : ℝ) + 900 / (m : ℝ) + 3003 / 10 + 3 * secondaryReturnRate ex2Params s / 2 := by
      ring
    have h2 : 4 * (300 / (n : ℝ) + 225 / (m : ℝ) + 2001 / 20) =
        1200 / (n : ℝ) + 900 / (m : ℝ) + 4002 / 10 := by ring
    rw [h1, h2]; linarith
  have hmul := mul_scheduleCost_ge_quad_form (s := s)
    hP.demandNew_pos hP.demandRepair_pos hq.1 hc1 hc2 hc3
  have hle_B : (72 * (m : ℝ) + 144 * (n : ℝ)) +
      c * (totalCycleLen ex2Params q.batchNew q.batchRepair m n) ^ 2 ≤
      B * totalCycleLen ex2Params q.batchNew q.batchRepair m n := by
    rw [hA_eq]
    exact hmul.trans ((mul_le_mul_of_nonneg_left hcost hT_pos.le).trans_eq (mul_comm _ _))
  obtain ⟨hnec1, hnec2⟩ := unitCycle_quad_necessary_bounds hc_pos hT2 hle_B
  exact ⟨hq.1.1.one_le_cyclesRepair, hm27, hq.1.1.one_le_cyclesNew, hn14, hT2, hle_B, hnec1, hnec2⟩

private def ex2Cost995ScaledZ (Qp Qr m n : ℕ) : ℤ :=
  let np : ℤ := (n : ℤ) * (Qp : ℤ)
  let mr : ℤ := (m : ℤ) * (Qr : ℤ)
  28800000000 * (m : ℤ) + 57600000000 * (n : ℤ) +
    12000000 * (np * (Qp : ℤ) + mr * (Qr : ℤ)) +
    2001000 * np ^ 2 + 4002000 * np * mr + 1990995 * mr ^ 2 -
    3000000 * ((m : ℤ) + 1) * (Qr : ℤ) * mr

private theorem ex2_no_lt_box {m n QrLo QrHi QpLo QpHi Qr Qp : ℕ}
    (hq : ⟨Qp, Qr, m, n⟩ ∈ model1UnitCycleSet ex2Params)
    (hall : ∀ Qr ∈ Finset.Icc QrLo QrHi, ∀ Qp ∈ Finset.Icc QpLo QpHi,
      m * Qr ≤ n * Qp →
        740966601000 * ((n : ℤ) * (Qp : ℤ) + (m : ℤ) * (Qr : ℤ)) ≤
          401 * ex2Cost995ScaledZ Qp Qr m n)
    (hQr1 : QrLo ≤ Qr) (hQr2 : Qr ≤ QrHi) (hQp1 : QpLo ≤ Qp) (hQp2 : Qp ≤ QpHi) :
    ¬ (scheduleCost ex2Params ⟨Qp, Qr, m, n⟩ (995 / 1000) <
        scheduleCost ex2Params qEx2 (995 / 1000)) := by
  have hmn : m * Qr ≤ n * Qp := by
    have hTpTr : repairCycleLen ex2Params Qr m ≤ newCycleLen ex2Params Qp n := hq.1.2
    simp only [newCycleLen_def, repairCycleLen_def, ex2Params_def] at hTpTr
    exact_mod_cast (show (m : ℝ) * (Qr : ℝ) ≤ (n : ℝ) * (Qp : ℝ) by linarith)
  have hz : 740966601000 * ((n : ℤ) * (Qp : ℤ) + (m : ℤ) * (Qr : ℤ)) ≤
      401 * ex2Cost995ScaledZ Qp Qr m n :=
    hall Qr (Finset.mem_Icc.mpr ⟨hQr1, hQr2⟩) Qp (Finset.mem_Icc.mpr ⟨hQp1, hQp2⟩) hmn
  have hr : (740966601000 : ℝ) * ((n : ℝ) * (Qp : ℝ) + (m : ℝ) * (Qr : ℝ)) ≤
      401 * (ex2Cost995ScaledZ Qp Qr m n : ℝ) := by exact_mod_cast hz
  have hT_pos : 0 < totalCycleLen ex2Params Qp Qr m n := by
    have hTr1 : 1 ≤ repairCycleLen ex2Params Qr m := hq.2
    have hTpTr : repairCycleLen ex2Params Qr m ≤ newCycleLen ex2Params Qp n := hq.1.2
    rw [totalCycleLen_def]; linarith
  have hT_eq : totalCycleLen ex2Params Qp Qr m n =
      ((n : ℝ) * (Qp : ℝ) + (m : ℝ) * (Qr : ℝ)) / 200 := by
    rw [totalCycleLen_def, newCycleLen_def, repairCycleLen_def]; simp only [ex2Params_def]; ring
  have hne : (n : ℝ) * (Qp : ℝ) + (m : ℝ) * (Qr : ℝ) ≠ 0 := by linarith
  have hcast : (ex2Cost995ScaledZ Qp Qr m n : ℝ) =
      400000000 * (totalCycleLen ex2Params Qp Qr m n *
        scheduleCost ex2Params ⟨Qp, Qr, m, n⟩ (995 / 1000)) := by
    rw [scheduleCost_unfold_rat, totalCycleLen_def, newCycleLen_def, repairCycleLen_def]
    simp only [ex2Cost995ScaledZ, ex2Params_def]; push_cast
    field_simp [hne]; ring
  intro hlt
  rw [ex2_table2_costs.2.2.2.2.1.1] at hlt
  have hmul : 400000000 * (totalCycleLen ex2Params Qp Qr m n *
      scheduleCost ex2Params ⟨Qp, Qr, m, n⟩ (995 / 1000)) <
      400000000 * (totalCycleLen ex2Params Qp Qr m n * (740966601 / 802000)) := by nlinarith
  rw [← hcast, hT_eq] at hmul
  linarith

private theorem ex2_elim_mn_995 {Qp Qr m n T₀_num QrLo QrHi QpLo QpHi : ℕ}
    (hq : ⟨Qp, Qr, m, n⟩ ∈ model1UnitCycleSet ex2Params)
    (hc_pos : 0 < 300 / (n : ℝ) + 225 / (m : ℝ) + 2001 / 20)
    (hderiv : (924 : ℝ) ≤ 2 * (300 / (n : ℝ) + 225 / (m : ℝ) + 2001 / 20) * (T₀_num / 100))
    (hpos : 0 < (300 / (n : ℝ) + 225 / (m : ℝ) + 2001 / 20) * (T₀_num / 100) ^ 2 -
      924 * (T₀_num / 100) + (72 * (m : ℝ) + 144 * (n : ℝ)))
    (hle : (72 * (m : ℝ) + 144 * (n : ℝ)) +
      (300 / (n : ℝ) + 225 / (m : ℝ) + 2001 / 20) *
        (totalCycleLen ex2Params Qp Qr m n) ^ 2 ≤
      924 * totalCycleLen ex2Params Qp Qr m n)
    (hQrLo : 200 ≤ m * Qr → m * Qr ≤ n * Qp → n * Qp + m * Qr < 2 * T₀_num → QrLo ≤ Qr)
    (hQrHi : 200 ≤ m * Qr → m * Qr ≤ n * Qp → n * Qp + m * Qr < 2 * T₀_num → Qr ≤ QrHi)
    (hQpLo : 200 ≤ m * Qr → m * Qr ≤ n * Qp → n * Qp + m * Qr < 2 * T₀_num → QpLo ≤ Qp)
    (hQpHi : 200 ≤ m * Qr → m * Qr ≤ n * Qp → n * Qp + m * Qr < 2 * T₀_num → Qp ≤ QpHi)
    (hall : ∀ Qr ∈ Finset.Icc QrLo QrHi, ∀ Qp ∈ Finset.Icc QpLo QpHi,
      m * Qr ≤ n * Qp →
        740966601000 * ((n : ℤ) * (Qp : ℤ) + (m : ℤ) * (Qr : ℤ)) ≤
          401 * ex2Cost995ScaledZ Qp Qr m n) :
    ¬ (scheduleCost ex2Params ⟨Qp, Qr, m, n⟩ (995 / 1000) <
        scheduleCost ex2Params qEx2 (995 / 1000)) := by
  have hT_lt : totalCycleLen ex2Params Qp Qr m n < (T₀_num : ℝ) / 100 :=
    unitCycle_totalCycleLen_lt_of_quad hc_pos hderiv hpos hle
  have hTr1 : 1 ≤ repairCycleLen ex2Params Qr m := hq.2
  have hTpTr : repairCycleLen ex2Params Qr m ≤ newCycleLen ex2Params Qp n := hq.1.2
  simp only [totalCycleLen_def, newCycleLen_def, repairCycleLen_def, ex2Params_def]
    at hT_lt hTr1 hTpTr
  have h1 : 200 ≤ m * Qr := by
    exact_mod_cast (show (200 : ℝ) ≤ (m : ℝ) * (Qr : ℝ) by linarith)
  have h2 : m * Qr ≤ n * Qp := by
    exact_mod_cast (show (m : ℝ) * (Qr : ℝ) ≤ (n : ℝ) * (Qp : ℝ) by linarith)
  have h3 : n * Qp + m * Qr < 2 * T₀_num := by
    exact_mod_cast (show (n : ℝ) * (Qp : ℝ) + (m : ℝ) * (Qr : ℝ) <
      ((2 * T₀_num : ℕ) : ℝ) by push_cast; linarith)
  exact ex2_no_lt_box hq hall (hQrLo h1 h2 h3) (hQrHi h1 h2 h3) (hQpLo h1 h2 h3) (hQpHi h1 h2 h3)

/-- Global discrete MIP optimality of `qEx2 = ⟨67, 50, 4, 3⟩` for `ex2Params` at $s = 0.995$
(`995 / 1000`) over all positive integer schedules satisfying $1 \le T_r \le T_p$. -/
theorem ex2_qEx2_isModel1UnitCycleOpt_995 :
    IsModel1UnitCycleOpt ex2Params (995 / 1000) qEx2 := by
  refine ⟨ex2_admissible_and_qEx2_mem.2.1, fun q hq ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hB : scheduleCost ex2Params q (995 / 1000) ≤ 924 := by
    have := ex2_table2_costs.2.2.2.2.1.1; linarith
  obtain ⟨hm1, hm27, hn1, hn14, _, hle, hnec1, hnec2⟩ :=
    ex2_quad_cut (by norm_num) le_rfl hq hB
  rcases q with ⟨Qp, Qr, m, n⟩
  dsimp only at hm1 hm27 hn1 hn14 hle hnec1 hnec2 hlt
  interval_cases n <;> interval_cases m <;>
    simp only [Nat.cast_ofNat, Nat.cast_one] at hnec1 hnec2 hle
  all_goals norm_num at hnec1
  all_goals norm_num at hnec2
  · exact ex2_elim_mn_995 (T₀_num := 212) (QrLo := 67) (QrHi := 70) (QpLo := 100) (QpHi := 112)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 215) (QrLo := 50) (QrHi := 53) (QpLo := 100) (QpHi := 114)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 209) (QrLo := 40) (QrHi := 41) (QpLo := 100) (QpHi := 108)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 208) (QrLo := 100) (QrHi := 104) (QpLo := 67) (QpHi := 72)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 238) (QrLo := 67) (QrHi := 79) (QpLo := 67) (QpHi := 92)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 248) (QrLo := 50) (QrHi := 62) (QpLo := 67) (QpHi := 98)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 247) (QrLo := 40) (QrHi := 49) (QpLo := 67) (QpHi := 98)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 234) (QrLo := 34) (QrHi := 39) (QpLo := 67) (QpHi := 89)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 236) (QrLo := 67) (QrHi := 78) (QpLo := 50) (QpHi := 68)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 252) (QrLo := 50) (QrHi := 63) (QpLo := 50) (QpHi := 76)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt
  · exact ex2_elim_mn_995 (T₀_num := 251) (QrLo := 40) (QrHi := 50) (QpLo := 50) (QpHi := 75)
      hq (by norm_num) (by norm_num) (by norm_num) hle
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (by decide) hlt

/-- Global discrete MIP optimality of `qEx2 = ⟨67, 50, 4, 3⟩` for `ex2Params` at the minimum
feasible recovery proportion $s = 1/2$ (`0.5`). -/
theorem ex2_qEx2_isModel1UnitCycleOpt_half :
    IsModel1UnitCycleOpt ex2Params (1 / 2) qEx2 := by
  refine ⟨ex2_admissible_and_qEx2_mem.2.1, fun q hq ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hB : scheduleCost ex2Params q (1 / 2) ≤ 875 := by
    have := ex2_table2_costs.1.1; linarith
  obtain ⟨hm1, hm27, hn1, hn14, _, hle, hnec1, hnec2⟩ :=
    ex2_quad_cut le_rfl (by norm_num) hq hB
  rcases q with ⟨Qp, Qr, m, n⟩
  dsimp only at hm1 hm27 hn1 hn14 hle hnec1 hnec2 hlt
  interval_cases n <;> interval_cases m <;>
    simp only [Nat.cast_ofNat, Nat.cast_one] at hnec1 hnec2 hle
  all_goals norm_num at hnec1
  all_goals norm_num at hnec2
  · have hT_lt : totalCycleLen ex2Params Qp Qr 3 3 < 201 / 100 :=
      unitCycle_totalCycleLen_lt_of_quad (T₀ := 201 / 100) (by norm_num) (by norm_num)
        (by norm_num) hle
    have hTr_ge : 1 ≤ repairCycleLen ex2Params Qr 3 := hq.2
    have hTp_ge : repairCycleLen ex2Params Qr 3 ≤ newCycleLen ex2Params Qp 3 := hq.1.2
    simp only [totalCycleLen_def, newCycleLen_def, repairCycleLen_def, ex2Params_def,
      Nat.cast_ofNat] at hT_lt hTr_ge hTp_ge
    have hQr1 : (67 : ℝ) ≤ (Qr : ℝ) := by
      exact_mod_cast (show 67 ≤ Qr by exact_mod_cast (show (66 : ℝ) < (Qr : ℝ) by linarith))
    linarith
  · have hT_lt : totalCycleLen ex2Params Qp Qr 4 3 < 204 / 100 :=
      unitCycle_totalCycleLen_lt_of_quad (T₀ := 204 / 100) (by norm_num) (by norm_num)
        (by norm_num) hle
    have hTr_ge : 1 ≤ repairCycleLen ex2Params Qr 4 := hq.2
    have hTp_ge : repairCycleLen ex2Params Qr 4 ≤ newCycleLen ex2Params Qp 3 := hq.1.2
    simp only [totalCycleLen_def, newCycleLen_def, repairCycleLen_def, ex2Params_def,
      Nat.cast_ofNat] at hT_lt hTr_ge hTp_ge
    have hQr_lt : Qr < 52 := by exact_mod_cast (show (Qr : ℝ) < 52 by linarith)
    have hQr_gt : 49 < Qr := by exact_mod_cast (show (49 : ℝ) < (Qr : ℝ) by linarith)
    have hQr1 : 50 ≤ Qr := by omega
    have hQr2 : Qr ≤ 51 := by omega
    have hQp1 : 67 ≤ Qp := by exact_mod_cast (show (66 : ℝ) < (Qp : ℝ) by linarith)
    have hQp_lt : Qp < 70 := by exact_mod_cast (show (Qp : ℝ) < 70 by linarith)
    have hQp2 : Qp ≤ 69 := by omega
    interval_cases Qr <;> interval_cases Qp <;> try first | exact lt_irrefl _ hlt | linarith
    all_goals
      (rw [qEx2_def, scheduleCost_unfold_rat, scheduleCost_unfold_rat] at hlt
       simp only [ex2Params_def, Nat.cast_ofNat, mul_one] at hlt
       norm_num at hlt)

/-- Compiled-source discrepancy witness: without the unit-cycle lower bound $1 \le T_r$, the
schedule `⟨57, 18, 1, 1⟩ ∈ model1LiteralSet ex2Params` ($T_p = 57/200$, $T_r = 9/100 < 1$) attains
strictly lower cost (`2309739723 / 2500000 ≈ 923.8959`) than `qEx2` (`740966601 / 802000`). -/
theorem ex2_literal_without_unit_cycle_lower_bound :
    ⟨57, 18, 1, 1⟩ ∈ model1LiteralSet ex2Params ∧
      scheduleCost ex2Params ⟨57, 18, 1, 1⟩ (995 / 1000) <
        scheduleCost ex2Params qEx2 (995 / 1000) := by
  refine ⟨?_, ?_⟩
  · rw [mem_model1LiteralSet, isPositiveSchedule_iff, newCycleLen_def, repairCycleLen_def]
    simp only [ex2Params_def, Nat.cast_ofNat, Nat.cast_one, one_mul]; norm_num
  · have hlt : scheduleCost ex2Params ⟨57, 18, 1, 1⟩ (995 / 1000) = 2309739723 / 2500000 := by
      rw [scheduleCost_unfold_rat]
      simp only [ex2Params_def, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]; norm_num
    rw [hlt, ex2_table2_costs.2.2.2.2.1.1]; norm_num

/-! ### Example 4.3: Minimum recovery proportion and shortage at $s = 0.2$ -/

/-- Parameter configuration for the third numerical benchmark in Section 4 ($D_p = D_r = 1000$,
$p = r = 4/5$, $q = 1$, $S_p = 20$, $S_r = 5$, $h_p = h_r = 2$, $C_w = 1$). -/
noncomputable def ex3Params : ReverseLogisticsParams where
  demandNew := 1000
  demandRepair := 1000
  returnPropNew := 4 / 5
  collectPropNew := 1
  returnPropRepair := 4 / 5
  setupNew := 20
  setupRepair := 5
  holdSupply := 2
  holdRepair := 2
  wasteCostRate := 1

theorem ex3Params_def :
    ex3Params =
      { demandNew := 1000, demandRepair := 1000, returnPropNew := 4 / 5, collectPropNew := 1,
        returnPropRepair := 4 / 5, setupNew := 20, setupRepair := 5, holdSupply := 2,
        holdRepair := 2, wasteCostRate := 1 } := by rfl

/-- Reported schedule $(Q_p, Q_r, m, n) = (143, 1001, 1, 7)$ ($T_p = T_r = 1.001$). -/
def qEx3Paper : BatchSchedule := ⟨143, 1001, 1, 7⟩

theorem qEx3Paper_def : qEx3Paper = ⟨143, 1001, 1, 7⟩ := by rfl

/-- Unit-cycle aligned schedule $(Q_p, Q_r, m, n) = (200, 1000, 1, 5)$ ($T_p = T_r = 1$). -/
def qEx3Aligned : BatchSchedule := ⟨200, 1000, 1, 5⟩

theorem qEx3Aligned_def : qEx3Aligned = ⟨200, 1000, 1, 5⟩ := by rfl

/-- Admissibility of `ex3Params`, exact minimum recovery proportion $s_{\min} = 1/4$ ($0.25$), and
unit-cycle feasibility of `qEx3Paper` and `qEx3Aligned`. -/
theorem ex3_admissible_and_minRecoveryProp :
    AdmissibleParams ex3Params ∧ minRecoveryProp ex3Params = 1 / 4 ∧
      qEx3Paper ∈ model1UnitCycleSet ex3Params ∧
      qEx3Aligned ∈ model1UnitCycleSet ex3Params := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [admissibleParams_iff]; simp only [ex3Params_def]; norm_num
  · rw [minRecoveryProp_def, primaryReturnRate_def]; simp only [ex3Params_def]; norm_num
  · rw [mem_model1UnitCycleSet, mem_model1LiteralSet, isPositiveSchedule_iff,
      newCycleLen_def, repairCycleLen_def]
    simp only [qEx3Paper_def, ex3Params_def, Nat.cast_ofNat, Nat.cast_one]; norm_num
  · rw [mem_model1UnitCycleSet, mem_model1LiteralSet, isPositiveSchedule_iff,
      newCycleLen_def, repairCycleLen_def]
    simp only [qEx3Aligned_def, ex3Params_def, Nat.cast_ofNat, Nat.cast_one]; norm_num

/-- Shortage discrepancy at $s = 1/5$ ($0.2$): $R_1 + R_2(1/5) = 960 < 1000 = D_r$, whereas the
no-shortage constraint $D_r \le R_1 + R_2(s)$ holds with equality at $s = 1/4$ ($0.25$). -/
theorem ex3_s_point_two_shortage :
    repairableStockRate ex3Params (1 / 5) = 960 ∧
      repairableStockRate ex3Params (1 / 5) < ex3Params.demandRepair ∧
      repairableStockRate ex3Params (1 / 4) = ex3Params.demandRepair := by
  simp only [repairableStockRate_def, primaryReturnRate_def, secondaryReturnRate_def, ex3Params_def]
  norm_num

/-- Exact rational cost evaluations for `qEx3Paper` and `qEx3Aligned` at $s = 1/5$ and $s = 1/4$,
showing `scheduleCost ex3Params qEx3Paper (1 / 5) = 23140807 / 25025 ≈ 924.71` and
`scheduleCost ex3Params qEx3Paper (1 / 4) = 9456723 / 10010 ≈ 944.73`. -/
theorem ex3_cost_evaluations :
    (scheduleCost ex3Params qEx3Paper (1 / 5) = 23140807 / 25025 ∧
      92470 / 100 < scheduleCost ex3Params qEx3Paper (1 / 5) ∧
      scheduleCost ex3Params qEx3Paper (1 / 5) < 92471 / 100) ∧
    (scheduleCost ex3Params qEx3Paper (1 / 4) = 9456723 / 10010 ∧
      944 < scheduleCost ex3Params qEx3Paper (1 / 4)) ∧
    scheduleCost ex3Params qEx3Aligned (1 / 5) = 1865 / 2 ∧
    scheduleCost ex3Params qEx3Aligned (1 / 4) = 1905 / 2 := by
  have h1 : scheduleCost ex3Params qEx3Paper (1 / 5) = 23140807 / 25025 := by
    rw [qEx3Paper_def, scheduleCost_unfold_rat]
    simp only [ex3Params_def, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]; norm_num
  have h2 : scheduleCost ex3Params qEx3Paper (1 / 4) = 9456723 / 10010 := by
    rw [qEx3Paper_def, scheduleCost_unfold_rat]
    simp only [ex3Params_def, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]; norm_num
  have h3 : scheduleCost ex3Params qEx3Aligned (1 / 5) = 1865 / 2 := by
    rw [qEx3Aligned_def, scheduleCost_unfold_rat]
    simp only [ex3Params_def, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]; norm_num
  have h4 : scheduleCost ex3Params qEx3Aligned (1 / 4) = 1905 / 2 := by
    rw [qEx3Aligned_def, scheduleCost_unfold_rat]
    simp only [ex3Params_def, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]; norm_num
  refine ⟨⟨h1, by rw [h1]; norm_num, by rw [h1]; norm_num⟩, ⟨h2, by rw [h2]; norm_num⟩, h3, h4⟩

/-! ### Example 4.4 and Section 4.1(ii): Variable-$s$ global MIP optimality and sensitivity -/

/-- Parameter family for the variable-$s$ benchmark in Section 4 and sensitivity analysis in
Section 4.1 ($D_p = 1500$, $D_r = 2500$, $p = q = r = 4/5$, $S_p = 2400$, $S_r = 1400$,
$h_r = 2$, $C_w = 1$, parameterized by $h_p$). -/
noncomputable def ex4Params (hp : ℝ) : ReverseLogisticsParams where
  demandNew := 1500
  demandRepair := 2500
  returnPropNew := 4 / 5
  collectPropNew := 4 / 5
  returnPropRepair := 4 / 5
  setupNew := 2400
  setupRepair := 1400
  holdSupply := hp
  holdRepair := 2
  wasteCostRate := 1

theorem ex4Params_def (hp : ℝ) :
    ex4Params hp =
      { demandNew := 1500, demandRepair := 2500, returnPropNew := 4 / 5, collectPropNew := 4 / 5,
        returnPropRepair := 4 / 5, setupNew := 2400, setupRepair := 1400, holdSupply := hp,
        holdRepair := 2, wasteCostRate := 1 } := by rfl

/-- Globally optimal integer schedule $(Q_p, Q_r, m, n) = (1500, 1250, 2, 1)$ at $h_p = 5$. -/
def qEx4 : BatchSchedule := ⟨1500, 1250, 2, 1⟩

theorem qEx4_def : qEx4 = ⟨1500, 1250, 2, 1⟩ := by rfl

/-- Unit-cycle feasible schedule $(Q_p, Q_r, m, n) = (751, 834, 3, 2)$ in the $(m, n) = (3, 2)$
sensitivity regime at $h_p = 15$. -/
def qEx4Sens : BatchSchedule := ⟨751, 834, 3, 2⟩

theorem qEx4Sens_def : qEx4Sens = ⟨751, 834, 3, 2⟩ := by rfl

/-- Admissibility of `ex4Params 5`, exact minimum recovery proportion
$s_{\min}(\mathrm{ex4Params}\ 5) = 77 / 100$ ($0.77$), and feasibility of `(qEx4, 77 / 100)` in
`model2UnitCycleSet (ex4Params 5)`. -/
theorem ex4_admissible_and_minRecoveryProp :
    AdmissibleParams (ex4Params 5) ∧ minRecoveryProp (ex4Params 5) = 77 / 100 ∧
      (qEx4, 77 / 100) ∈ model2UnitCycleSet (ex4Params 5) := by
  have hs : minRecoveryProp (ex4Params 5) = 77 / 100 := by
    rw [minRecoveryProp_def, primaryReturnRate_def]; simp only [ex4Params_def]; norm_num
  refine ⟨?_, hs, ?_⟩
  · rw [admissibleParams_iff]; simp only [ex4Params_def]; norm_num
  · rw [mem_model2UnitCycleSet, mem_model1UnitCycleSet, mem_model1LiteralSet,
      isPositiveSchedule_iff, newCycleLen_def, repairCycleLen_def, repairableStockRate_def,
      primaryReturnRate_def, secondaryReturnRate_def]
    simp only [qEx4_def, ex4Params_def, Nat.cast_ofNat, Nat.cast_one]; norm_num

/-- Exact evaluation `scheduleCost (ex4Params 5) qEx4 (77 / 100) = 6372.5` (`12745 / 2`). -/
theorem ex4_base_cost :
    scheduleCost (ex4Params 5) qEx4 (77 / 100) = 12745 / 2 := by
  rw [qEx4_def, scheduleCost_unfold_rat]
  simp only [ex4Params_def, Nat.cast_ofNat, Nat.cast_one, one_mul]; norm_num

private theorem ex4_m1_no_lt {q : BatchSchedule} (hq : q ∈ model1UnitCycleSet (ex4Params 5))
    (hm1 : q.cyclesRepair = 1) :
    ¬ (scheduleCost (ex4Params 5) q (77 / 100) < scheduleCost (ex4Params 5) qEx4 (77 / 100)) := by
  intro hlt
  have hB : scheduleCost (ex4Params 5) q (77 / 100) ≤ 12745 / 2 := by
    have := ex4_base_cost; linarith
  have hP := ex4_admissible_and_minRecoveryProp.1
  set Tp : ℝ := newCycleLen (ex4Params 5) q.batchNew q.cyclesNew
  set Tr : ℝ := repairCycleLen (ex4Params 5) q.batchRepair q.cyclesRepair
  set T : ℝ := totalCycleLen (ex4Params 5) q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew
  have hTr1 : 1 ≤ Tr := hq.2
  have hTp1 : 1 ≤ Tp := hTr1.trans hq.1.2
  have hT_def : T = Tp + Tr := totalCycleLen_def _ _ _ _ _
  have hT_pos : 0 < T := by linarith
  have hdecomp := mul_inventoryCost_eq_quadratic_decomp (P := ex4Params 5) (Qp := q.batchNew)
    (Qr := q.batchRepair) (m := q.cyclesRepair) (n := q.cyclesNew) (77 / 100)
    hP.demandNew_pos hP.demandRepair_pos hq.1.1.batchNew_cast_pos
    hq.1.1.batchRepair_cast_pos hq.1.1.one_le_cyclesRepair hq.1.1.one_le_cyclesNew
  rw [← scheduleCost_def] at hdecomp
  have hR1 : primaryReturnRate (ex4Params 5) = 960 := by
    rw [primaryReturnRate_def]; simp only [ex4Params_def]; norm_num
  have hR2 : secondaryReturnRate (ex4Params 5) (77 / 100) = 1540 := by
    rw [secondaryReturnRate_def]; simp only [ex4Params_def]; norm_num
  have hquad : T * scheduleCost (ex4Params 5) q (77 / 100) =
      1400 + 2400 * (q.cyclesNew : ℝ) +
        (3750 / (q.cyclesNew : ℝ)) * Tp ^ 2 + 1830 * Tr ^ 2 + 960 * T ^ 2 := by
    rw [hdecomp, hR1, hR2, hT_def]; simp only [Tp, Tr]; rw [hm1]
    simp only [ex4Params_def, Nat.cast_one, one_mul]; ring
  have hle : 1400 + 2400 * (q.cyclesNew : ℝ) +
      (3750 / (q.cyclesNew : ℝ)) * Tp ^ 2 + 1830 * Tr ^ 2 + 960 * T ^ 2 ≤
      (12745 / 2) * T := by
    rw [← hquad]; exact (mul_le_mul_of_nonneg_left hB hT_pos.le).trans_eq (mul_comm _ _)
  have hn_pos : (0 : ℝ) < (q.cyclesNew : ℝ) := Nat.cast_pos.mpr hq.1.1.one_le_cyclesNew
  have hTp_sq : 0 ≤ (3750 / (q.cyclesNew : ℝ)) * Tp ^ 2 := by positivity
  have hTr_sq : 1830 ≤ 1830 * Tr ^ 2 := by nlinarith
  have hdisc : 4 * (3230 + 2400 * (q.cyclesNew : ℝ)) * 960 ≤ (12745 / 2) ^ 2 := by
    have hsq : 0 ≤ (2 * 960 * T - 12745 / 2) ^ 2 := sq_nonneg _; nlinarith
  have hn1 : 1 ≤ q.cyclesNew := hq.1.1.one_le_cyclesNew
  have hn_lt4 : q.cyclesNew < 4 := by
    exact_mod_cast (show (q.cyclesNew : ℝ) < 4 by linarith)
  have hn3 : q.cyclesNew ≤ 3 := by omega
  have hTp_ge : 1 ≤ Tp := hTp1
  have hTr_ge : 1 ≤ Tr := hTr1
  interval_cases hn : q.cyclesNew
  · simp only [Nat.cast_one, div_one, hT_def] at hle
    have : 0 ≤ (Tp - 1) ^ 2 := sq_nonneg _
    have : 0 ≤ (Tr - 1) ^ 2 := sq_nonneg _
    nlinarith
  · simp only [Nat.cast_ofNat, hT_def] at hle
    have : 0 ≤ (Tp - 1) ^ 2 := sq_nonneg _
    have : 0 ≤ (Tr - 1) ^ 2 := sq_nonneg _
    nlinarith
  · simp only [Nat.cast_ofNat, hT_def] at hle
    have : 0 ≤ (Tp - 1 - 1 / 10) ^ 2 := sq_nonneg _
    have : 0 ≤ (Tr - 1) ^ 2 := sq_nonneg _
    nlinarith

private theorem ex4_quad_setup {q : BatchSchedule} (hq : q ∈ model1UnitCycleSet (ex4Params 5))
    (hm2 : 2 ≤ q.cyclesRepair) :
    let m := q.cyclesRepair
    let n := q.cyclesNew
    let A : ℝ := 1400 * (m : ℝ) + 2400 * (n : ℝ)
    let c : ℝ := 3750 / (4 * (n : ℝ)) + 3750 / (4 * (m : ℝ)) + 480
    0 < c ∧ 2 ≤ totalCycleLen (ex4Params 5) q.batchNew q.batchRepair m n ∧
      A + c * (totalCycleLen (ex4Params 5) q.batchNew q.batchRepair m n) ^ 2 ≤
        totalCycleLen (ex4Params 5) q.batchNew q.batchRepair m n *
          scheduleCost (ex4Params 5) q (77 / 100) := by
  intro m n A c
  have hP := ex4_admissible_and_minRecoveryProp.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hq.1.1.one_le_cyclesRepair
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hq.1.1.one_le_cyclesNew
  have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hTr1 : 1 ≤ repairCycleLen (ex4Params 5) q.batchRepair m := hq.2
  have hTpTr : repairCycleLen (ex4Params 5) q.batchRepair m ≤
      newCycleLen (ex4Params 5) q.batchNew n := hq.1.2
  have hT2 : 2 ≤ totalCycleLen (ex4Params 5) q.batchNew q.batchRepair m n := by
    rw [totalCycleLen_def]; linarith
  have hc_pos : 0 < c := by simp only [c]; positivity
  have hR1 : primaryReturnRate (ex4Params 5) = 960 := by
    rw [primaryReturnRate_def]; simp only [ex4Params_def]; norm_num
  have hR2 : secondaryReturnRate (ex4Params 5) (77 / 100) = 1540 := by
    rw [secondaryReturnRate_def]; simp only [ex4Params_def]; norm_num
  have hm_inv : (m : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hm_pos (by norm_num)]; linarith
  have hn_inv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hc1 : c ≤ (ex4Params 5).holdSupply * (ex4Params 5).demandNew / (2 * (n : ℝ)) +
      (ex4Params 5).holdRepair * primaryReturnRate (ex4Params 5) / 2 := by
    rw [hR1]; simp only [c, ex4Params_def, div_eq_mul_inv, mul_inv]
    have h0 : (2 : ℝ) * 960 * 2⁻¹ = 960 := by norm_num
    have h1 : (3750 : ℝ) * (4⁻¹ * (n : ℝ)⁻¹) ≤ 5 * 1500 * (2⁻¹ * (n : ℝ)⁻¹) := by nlinarith
    have h2 : (3750 : ℝ) * (4⁻¹ * (m : ℝ)⁻¹) ≤ 3750 / 8 := by nlinarith
    linarith
  have hc2 : 4 * c ≤ 2 * ((ex4Params 5).holdSupply * (ex4Params 5).demandNew / (2 * (n : ℝ)) +
      (ex4Params 5).holdRepair * primaryReturnRate (ex4Params 5) / 2) +
      (ex4Params 5).holdRepair * primaryReturnRate (ex4Params 5) := by
    rw [hR1]; simp only [c, ex4Params_def, div_eq_mul_inv, mul_inv]
    have h0 : (2 : ℝ) * (5 * 1500 * (2⁻¹ * (n : ℝ)⁻¹) + 2 * 960 * 2⁻¹) + 2 * 960 =
        2 * (5 * 1500 * (2⁻¹ * (n : ℝ)⁻¹)) + 3840 := by ring
    have h1 : (3750 : ℝ) * (n : ℝ)⁻¹ ≤ 2 * (5 * 1500 * (2⁻¹ * (n : ℝ)⁻¹)) := by nlinarith
    have h2 : (3750 : ℝ) * (m : ℝ)⁻¹ ≤ 3750 / 2 := by nlinarith
    linarith
  have hc3 : 4 * c ≤ (ex4Params 5).holdSupply * (ex4Params 5).demandNew / (2 * (n : ℝ)) +
      (ex4Params 5).holdRepair * primaryReturnRate (ex4Params 5) / 2 +
      (ex4Params 5).holdRepair * primaryReturnRate (ex4Params 5) +
      (((ex4Params 5).holdSupply - (ex4Params 5).holdRepair) * (ex4Params 5).demandRepair /
          (2 * (m : ℝ)) +
        (ex4Params 5).holdRepair *
          (secondaryReturnRate (ex4Params 5) (77 / 100) - (ex4Params 5).demandRepair) / 2) := by
    rw [hR1, hR2]; simp only [c, ex4Params_def, div_eq_mul_inv, mul_inv]; exact le_of_eq (by ring)
  have hmul := mul_scheduleCost_ge_quad_form hP.demandNew_pos hP.demandRepair_pos hq.1 hc1 hc2 hc3
  have hA_eq : A = (m : ℝ) * (ex4Params 5).setupRepair + (n : ℝ) * (ex4Params 5).setupNew := by
    simp only [A, ex4Params_def]; ring
  rw [← hA_eq] at hmul
  exact ⟨hc_pos, hT2, hmul⟩

/-- Global variable-$s$ MIP optimality of `(qEx4, 77 / 100) = ((1500, 1250, 2, 1), 0.77)` for
`ex4Params 5` over all $(q, s) \in \mathrm{model2UnitCycleSet}\ (\mathrm{ex4Params}\ 5)$. -/
theorem ex4_isModel2UnitCycleOpt :
    IsModel2UnitCycleOpt (ex4Params 5) (qEx4, 77 / 100) := by
  have hP := ex4_admissible_and_minRecoveryProp.1
  have hs_eq := ex4_admissible_and_minRecoveryProp.2.1
  rw [isModel2UnitCycleOpt_iff hP (by simp only [ex4Params_def]; norm_num)
    (by simp only [ex4Params_def]; norm_num), hs_eq]
  refine ⟨rfl, by norm_num, ex4_admissible_and_minRecoveryProp.2.2.1, fun q hq ↦ ?_⟩
  by_contra hlt; push Not at hlt
  by_cases hm_one : q.cyclesRepair = 1
  · exact ex4_m1_no_lt hq hm_one hlt
  have hm2 : 2 ≤ q.cyclesRepair := by
    have := hq.1.1.one_le_cyclesRepair; omega
  have hB : scheduleCost (ex4Params 5) q (77 / 100) ≤ 12745 / 2 := by
    have := ex4_base_cost; linarith
  obtain ⟨hc_pos, hT2, hmul⟩ := ex4_quad_setup hq hm2
  have hT_pos :
      0 < totalCycleLen (ex4Params 5) q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew := by
    linarith
  have hle : (1400 * (q.cyclesRepair : ℝ) + 2400 * (q.cyclesNew : ℝ)) +
      (3750 / (4 * (q.cyclesNew : ℝ)) + 3750 / (4 * (q.cyclesRepair : ℝ)) + 480) *
        (totalCycleLen (ex4Params 5) q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew) ^ 2 ≤
      (12745 / 2) *
        totalCycleLen (ex4Params 5) q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew :=
    hmul.trans ((mul_le_mul_of_nonneg_left hB hT_pos.le).trans_eq (mul_comm _ _))
  obtain ⟨hnec1, _⟩ := unitCycle_quad_necessary_bounds hc_pos hT2 hle
  have hm_pos : (0 : ℝ) < (q.cyclesRepair : ℝ) := Nat.cast_pos.mpr hq.1.1.one_le_cyclesRepair
  have hn_pos : (0 : ℝ) < (q.cyclesNew : ℝ) := Nat.cast_pos.mpr hq.1.1.one_le_cyclesNew
  have hm1_r : (1 : ℝ) ≤ (q.cyclesRepair : ℝ) := by exact_mod_cast hq.1.1.one_le_cyclesRepair
  have hn1_r : (1 : ℝ) ≤ (q.cyclesNew : ℝ) := by exact_mod_cast hq.1.1.one_le_cyclesNew
  have hc_ge : (480 : ℝ) ≤
      3750 / (4 * (q.cyclesNew : ℝ)) + 3750 / (4 * (q.cyclesRepair : ℝ)) + 480 := by
    have : 0 < 3750 / (4 * (q.cyclesNew : ℝ)) := by positivity
    have : 0 < 3750 / (4 * (q.cyclesRepair : ℝ)) := by positivity
    linarith
  have hA_nonneg : 0 ≤ 1400 * (q.cyclesRepair : ℝ) + 2400 * (q.cyclesNew : ℝ) := by positivity
  have hprod : 2688000 * (q.cyclesRepair : ℝ) + 4608000 * (q.cyclesNew : ℝ) ≤
      (12745 / 2) ^ 2 := by nlinarith
  norm_num at hprod
  have hlin : 2688000 * (q.cyclesRepair : ℝ) + 4608000 * (q.cyclesNew : ℝ) ≤
      162435025 / 4 := by linarith
  have hn1 : 1 ≤ q.cyclesNew := hq.1.1.one_le_cyclesNew
  have hm14 : q.cyclesRepair ≤ 14 := by
    exact_mod_cast (show (q.cyclesRepair : ℝ) ≤ 14 by linarith)
  have hn_lt9 : q.cyclesNew < 9 := by
    exact_mod_cast (show (q.cyclesNew : ℝ) < 9 by linarith)
  have hn8 : q.cyclesNew ≤ 8 := by omega
  rcases q with ⟨Qp, Qr, m, n⟩
  dsimp only at hm2 hm14 hn1 hn8 hT2 hle hnec1 hlt
  interval_cases n <;> interval_cases m <;>
    (simp only [Nat.cast_ofNat, Nat.cast_one] at hnec1 hle; norm_num at hnec1)
  · have hT_le : totalCycleLen (ex4Params 5) Qp Qr 2 1 ≤ 2 := by
      have hsq : 0 ≤ (totalCycleLen (ex4Params 5) Qp Qr 2 1 - 2) ^ 2 := sq_nonneg _; nlinarith
    have hT_eq : totalCycleLen (ex4Params 5) Qp Qr 2 1 = 2 := le_antisymm hT_le hT2
    have hTr_ge : 1 ≤ repairCycleLen (ex4Params 5) Qr 2 := hq.2
    have hTp_ge : repairCycleLen (ex4Params 5) Qr 2 ≤ newCycleLen (ex4Params 5) Qp 1 := hq.1.2
    simp only [totalCycleLen_def, newCycleLen_def, repairCycleLen_def, ex4Params_def,
      Nat.cast_ofNat, Nat.cast_one] at hT_eq hTr_ge hTp_ge
    have hQp_eq : Qp = 1500 := le_antisymm
      (by exact_mod_cast (show (Qp : ℝ) ≤ 1500 by linarith))
      (by exact_mod_cast (show (1500 : ℝ) ≤ (Qp : ℝ) by linarith))
    have hQr_eq : Qr = 1250 := le_antisymm
      (by exact_mod_cast (show (Qr : ℝ) ≤ 1250 by linarith))
      (by exact_mod_cast (show (1250 : ℝ) ≤ (Qr : ℝ) by linarith))
    subst hQp_eq; subst hQr_eq; exact lt_irrefl _ hlt

/-- Sensitivity shift in Section 4.1(ii): when $h_p$ increases from $5$ to $15$, the
$(m, n) = (3, 2)$ unit-cycle schedule `qEx4Sens = ⟨751, 834, 3, 2⟩` is feasible in
`model2UnitCycleSet (ex4Params 15)`, strictly outperforms `qEx4` at $h_p = 15$, and incurs a
$+72.36\%$ relative cost increase over `6372.5` (`7235 / 10000 < relIncrease < 7237 / 10000`). -/
theorem ex4_sensitivity_hp_15 :
    AdmissibleParams (ex4Params 15) ∧
      (qEx4Sens, 77 / 100) ∈ model2UnitCycleSet (ex4Params 15) ∧
      scheduleCost (ex4Params 15) qEx4Sens (77 / 100) = 20616065569 / 1877000 ∧
      scheduleCost (ex4Params 15) qEx4Sens (77 / 100) <
        scheduleCost (ex4Params 15) qEx4 (77 / 100) ∧
      7235 / 10000 <
        (scheduleCost (ex4Params 15) qEx4Sens (77 / 100) -
          scheduleCost (ex4Params 5) qEx4 (77 / 100)) /
          scheduleCost (ex4Params 5) qEx4 (77 / 100) ∧
      (scheduleCost (ex4Params 15) qEx4Sens (77 / 100) -
        scheduleCost (ex4Params 5) qEx4 (77 / 100)) /
        scheduleCost (ex4Params 5) qEx4 (77 / 100) < 7237 / 10000 := by
  have hSens : scheduleCost (ex4Params 15) qEx4Sens (77 / 100) = 20616065569 / 1877000 := by
    rw [qEx4Sens_def, scheduleCost_unfold_rat]
    simp only [ex4Params_def, Nat.cast_ofNat]; norm_num
  have hOld : scheduleCost (ex4Params 15) qEx4 (77 / 100) = 26495 / 2 := by
    rw [qEx4_def, scheduleCost_unfold_rat]
    simp only [ex4Params_def, Nat.cast_ofNat, Nat.cast_one, one_mul]; norm_num
  refine ⟨?_, ?_, hSens, ?_, ?_, ?_⟩
  · rw [admissibleParams_iff]; simp only [ex4Params_def]; norm_num
  · rw [mem_model2UnitCycleSet, mem_model1UnitCycleSet, mem_model1LiteralSet,
      isPositiveSchedule_iff, newCycleLen_def, repairCycleLen_def, repairableStockRate_def,
      primaryReturnRate_def, secondaryReturnRate_def]
    simp only [qEx4Sens_def, ex4Params_def, Nat.cast_ofNat]; norm_num
  · rw [hSens, hOld]; norm_num
  · rw [hSens, ex4_base_cost]; norm_num
  · rw [hSens, ex4_base_cost]; norm_num

end Papers.arxiv_2406_13226
