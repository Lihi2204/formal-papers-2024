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
public import Papers.arxiv_2406_13226.FvcScalarization
public import Papers.arxiv_2406_13226.PsScalarization
public import PaperLib.Optimization.Multiobjective.Simplicial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bi-Objective Reverse Logistics Model and Analytical Pareto Front

This module formalizes in Lean under standard Lean axioms the bi-objective mixed-integer
programming formulation (Model 3) balancing per-unit-time inventory cost against environmental
waste-disposal cost, together with its general Pareto characterization and the complete analytical
solution of the numerical bi-objective benchmark from `arXiv:2406.13226v1`:

- **General bi-objective formulation and Pareto characterization**: `model3Obj`,
  `IsModel3Efficient`, `IsModel3WeaklyEfficient`, exact equivalence `isModel3Efficient_iff`
  between strict Pareto efficiency at $(q^*, s^*)$ and fixed-$s^*$ discrete schedule optimality
  `IsModel1UnitCycleOpt P sStar qStar` whenever $h_r, r, C_w > 0$, weak Pareto efficiency at
  $s^* = 1$ for any feasible schedule (`isModel3WeaklyEfficient_of_eq_one`), and global Pareto
  existence (`exists_isModel3Efficient`).
- **Analytical solution of the bi-objective benchmark**: `ex5Params`, `qEx5`, exact cycle-duration
  polynomial identity `ex5_mul_scheduleCost_sub_linear`, unique discrete schedule optimality
  `ex5_isModel1UnitCycleOpt_iff` for every $s \in [0, 1]$, exact Pareto set `ex5_paretoSet_eq`,
  and exact affine Pareto front `ex5_paretoFront_eq` given by $4 y_0 + y_1 = 240$ on
  $y_0 \in [48.5, 58.5]$.
- **Utopia completeness and weak-vs-strict separation**: strict utopia verification
  `ex5Utopia_strict_utopia` for $u = (-70, -1000)$, unique recovery of every Pareto point via
  Pascoletti–Serafini (`ex5_pareto_recovered_by_ps`) and feasible-value-constraint
  (`ex5_pareto_recovered_by_fvc`) scalarizations, and explicit suboptimal schedules on the
  horizontal $s = 1$ segment $[59.00, 69.60] \times \{6.00\}$ separating weak Pareto efficiency
  from strict Pareto efficiency (`ex5_weak_not_strict_pareto_at_s_one`).

## Main declarations

* `Papers.arxiv_2406_13226.model3Obj`,
  `Papers.arxiv_2406_13226.IsModel3Efficient`,
  `Papers.arxiv_2406_13226.IsModel3WeaklyEfficient`: bi-objective cost-and-waste map and
  strict/weak Pareto efficiency predicates on `model2UnitCycleSet`.
* `Papers.arxiv_2406_13226.isModel1UnitCycleOpt_of_isModel3Efficient`,
  `Papers.arxiv_2406_13226.isModel3Efficient_of_isModel1UnitCycleOpt`,
  `Papers.arxiv_2406_13226.isModel3Efficient_iff`,
  `Papers.arxiv_2406_13226.isModel3WeaklyEfficient_of_eq_one`,
  `Papers.arxiv_2406_13226.exists_isModel3Efficient`: general characterization and existence of
  Pareto-efficient and weakly Pareto-efficient reverse logistics policies.
* `Papers.arxiv_2406_13226.ex5Params`, `Papers.arxiv_2406_13226.qEx5`,
  `Papers.arxiv_2406_13226.ex5_mul_scheduleCost_sub_linear`,
  `Papers.arxiv_2406_13226.ex5_isModel1UnitCycleOpt_iff`,
  `Papers.arxiv_2406_13226.ex5_paretoSet_eq`,
  `Papers.arxiv_2406_13226.ex5_paretoFront_eq`: exact closed-form Pareto set and Pareto front of
  the numerical bi-objective benchmark.
* `Papers.arxiv_2406_13226.ex5Utopia`,
  `Papers.arxiv_2406_13226.ex5Utopia_strict_utopia`,
  `Papers.arxiv_2406_13226.ex5_pareto_recovered_by_ps`,
  `Papers.arxiv_2406_13226.ex5_pareto_recovered_by_fvc`,
  `Papers.arxiv_2406_13226.ex5_weak_not_strict_pareto_at_s_one`: utopia scalarization recovery
  and weak-vs-strict Pareto separation witnesses at $s = 1$.

## Source correspondence

* `\label{Moo}` and `\label{eqmathemodel3}` (Section 3, Model 3): `model3Obj`,
  `IsModel3Efficient`, `IsModel3WeaklyEfficient`, `isModel1UnitCycleOpt_of_isModel3Efficient`,
  `isModel3Efficient_of_isModel1UnitCycleOpt`, `isModel3Efficient_iff`,
  `isModel3WeaklyEfficient_of_eq_one`, and `exists_isModel3Efficient`.
* `\label{MOP}`, `\label{multexam}` (Example 4.5), `\label{tablemop}` (Table 3), and Section 4.2
  Analysis: `ex5Params`, `qEx5`, `ex5_mul_scheduleCost_sub_linear`,
  `ex5_isModel1UnitCycleOpt_iff`, `ex5_paretoSet_eq`, `ex5_paretoFront_eq`, `ex5Utopia`,
  `ex5Utopia_strict_utopia`, `ex5_pareto_recovered_by_ps`, `ex5_pareto_recovered_by_fvc`, and
  `ex5_weak_not_strict_pareto_at_s_one`.

## Formalization Notes

* In Section 4.2 (`\label{MOP}` Analysis) and Appendix `\label{appen}` Algorithms 1–2, points on
  the horizontal $s = 1$ segment $[59.00, 69.60] \times \{6.00\}$ are described alongside the
  Pareto front; as formalized in `isModel3WeaklyEfficient_of_eq_one` and
  `ex5_weak_not_strict_pareto_at_s_one`, feasible points $(q, 1)$ with $q \ne q^*$ are weakly
  Pareto efficient (`IsModel3WeaklyEfficient`) rather than strictly Pareto efficient
  (`IsModel3Efficient`), being strictly dominated by $(q^*, 1)$ at $(48.5 + 10, 6) = (58.5, 6)$.
-/

@[expose] public section

namespace Papers.arxiv_2406_13226

open PaperLib.Optimization

/-! ### General bi-objective formulation and Pareto characterization -/

section GeneralMultiobjectiveModel

/-- Bi-objective vector `(scheduleCost P x.1 x.2, wasteCost P x.2)` pairing per-unit-time
inventory cost with environmental waste-disposal cost. -/
noncomputable def model3Obj (P : ReverseLogisticsParams) (x : BatchSchedule × ℝ) : Fin 2 → ℝ :=
  ![scheduleCost P x.1 x.2, wasteCost P x.2]

theorem model3Obj_def (P : ReverseLogisticsParams) (x : BatchSchedule × ℝ) :
    model3Obj P x = ![scheduleCost P x.1 x.2, wasteCost P x.2] := by rfl

@[simp, grind =]
theorem model3Obj_apply_zero (P : ReverseLogisticsParams) (x : BatchSchedule × ℝ) :
    model3Obj P x 0 = scheduleCost P x.1 x.2 := by rfl

@[simp, grind =]
theorem model3Obj_apply_one (P : ReverseLogisticsParams) (x : BatchSchedule × ℝ) :
    model3Obj P x 1 = wasteCost P x.2 := by rfl

/-- Strict Pareto efficiency predicate for the bi-objective inventory-and-waste problem on
`model2UnitCycleSet P`. -/
def IsModel3Efficient (P : ReverseLogisticsParams) (xStar : BatchSchedule × ℝ) : Prop :=
  Multiobjective.IsEfficient (model2UnitCycleSet P) (model3Obj P) xStar

/-- Weak Pareto efficiency predicate for the bi-objective inventory-and-waste problem on
`model2UnitCycleSet P`. -/
def IsModel3WeaklyEfficient (P : ReverseLogisticsParams) (xStar : BatchSchedule × ℝ) : Prop :=
  Multiobjective.IsWeaklyEfficient (model2UnitCycleSet P) (model3Obj P) xStar

theorem isModel3Efficient_def (P : ReverseLogisticsParams) (xStar : BatchSchedule × ℝ) :
    IsModel3Efficient P xStar =
      Multiobjective.IsEfficient (model2UnitCycleSet P) (model3Obj P) xStar := by rfl

theorem isModel3WeaklyEfficient_def (P : ReverseLogisticsParams) (xStar : BatchSchedule × ℝ) :
    IsModel3WeaklyEfficient P xStar =
      Multiobjective.IsWeaklyEfficient (model2UnitCycleSet P) (model3Obj P) xStar := by rfl

@[simp, grind =]
theorem isModel3WeaklyEfficient_iff {P : ReverseLogisticsParams} {xStar : BatchSchedule × ℝ} :
    IsModel3WeaklyEfficient P xStar ↔
      Multiobjective.IsWeaklyEfficient (model2UnitCycleSet P) (model3Obj P) xStar := Iff.rfl

theorem IsModel3Efficient.mem {P : ReverseLogisticsParams} {xStar : BatchSchedule × ℝ}
    (h : IsModel3Efficient P xStar) : xStar ∈ model2UnitCycleSet P := h.1

theorem IsModel3Efficient.isWeaklyEfficient {P : ReverseLogisticsParams}
    {xStar : BatchSchedule × ℝ} (h : IsModel3Efficient P xStar) :
    IsModel3WeaklyEfficient P xStar :=
  Multiobjective.IsEfficient.isWeaklyEfficient h

theorem IsModel3WeaklyEfficient.mem {P : ReverseLogisticsParams} {xStar : BatchSchedule × ℝ}
    (h : IsModel3WeaklyEfficient P xStar) : xStar ∈ model2UnitCycleSet P := h.1

/-- Necessity of fixed-$s^*$ discrete schedule optimality for strict Pareto efficiency of
`(qStar, sStar)`. -/
theorem isModel1UnitCycleOpt_of_isModel3Efficient {P : ReverseLogisticsParams}
    {qStar : BatchSchedule} {sStar : ℝ} (hEff : IsModel3Efficient P (qStar, sStar)) :
    (qStar, sStar) ∈ model2UnitCycleSet P ∧ IsModel1UnitCycleOpt P sStar qStar := by
  have hmem := hEff.mem
  refine ⟨hmem, (mem_model2UnitCycleSet.mp hmem).1, fun q hq ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hfeas : (q, sStar) ∈ model2UnitCycleSet P :=
    mem_model2UnitCycleSet.mpr ⟨hq, (mem_model2UnitCycleSet.mp hmem).2⟩
  refine hEff.not_lt hfeas (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩)
  · fin_cases i
    · exact hlt.le
    · exact le_rfl
  · exact hlt

/-- Sufficiency of fixed-$s^*$ discrete schedule optimality for strict Pareto efficiency of
`(qStar, sStar)` when `h_r > 0`, `r > 0`, and `C_w > 0`. -/
theorem isModel3Efficient_of_isModel1UnitCycleOpt {P : ReverseLogisticsParams}
    {qStar : BatchSchedule} {sStar : ℝ} (hP : AdmissibleParams P) (hhr : 0 < P.holdRepair)
    (hr : 0 < P.returnPropRepair) (hCw : 0 < P.wasteCostRate)
    (hmem : (qStar, sStar) ∈ model2UnitCycleSet P)
    (hopt : IsModel1UnitCycleOpt P sStar qStar) :
    IsModel3Efficient P (qStar, sStar) := by
  refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hmem, ?_⟩
  rintro ⟨q, s⟩ hx hle
  have hcost_le : scheduleCost P q s ≤ scheduleCost P qStar sStar := hle 0
  have hwaste_le : wasteCost P s ≤ wasteCost P sStar := hle 1
  have hs_ge : sStar ≤ s := by
    by_contra hlt
    push Not at hlt
    have hw_lt := strictAnti_wasteCost hCw hr hP.demandRepair_pos hlt
    linarith
  have hq_mem : q ∈ model1UnitCycleSet P := (mem_model2UnitCycleSet.mp hx).1
  have hq_pos : IsPositiveSchedule q :=
    (mem_model1LiteralSet.mp (mem_model1UnitCycleSet.mp hq_mem).1).1
  have hopt_le : scheduleCost P qStar sStar ≤ scheduleCost P q sStar := hopt.2 q hq_mem
  have hs_eq : s = sStar := by
    rcases lt_or_eq_of_le hs_ge with hlt | heq
    · exfalso
      have hstrict :=
        strictMono_scheduleCost_s hP.demandNew_pos hP.demandRepair_pos hhr hr hq_pos hlt
      linarith
    · exact heq.symm
  funext i
  fin_cases i
  · have hmono := monotone_scheduleCost_s hP hq_pos hs_ge
    exact le_antisymm hcost_le (hopt_le.trans hmono)
  · simp [hs_eq]

/-- **Exact Pareto characterization**: under `AdmissibleParams P` and `0 < h_r, r, C_w`, a pair
`(qStar, sStar)` is strictly Pareto efficient iff it is feasible in `model2UnitCycleSet P` and
`qStar` globally minimizes `scheduleCost P · sStar` over `model1UnitCycleSet P`. -/
theorem isModel3Efficient_iff {P : ReverseLogisticsParams} {qStar : BatchSchedule} {sStar : ℝ}
    (hP : AdmissibleParams P) (hhr : 0 < P.holdRepair) (hr : 0 < P.returnPropRepair)
    (hCw : 0 < P.wasteCostRate) :
    IsModel3Efficient P (qStar, sStar) ↔
      (qStar, sStar) ∈ model2UnitCycleSet P ∧ IsModel1UnitCycleOpt P sStar qStar :=
  ⟨isModel1UnitCycleOpt_of_isModel3Efficient,
    fun ⟨hmem, hopt⟩ ↦ isModel3Efficient_of_isModel1UnitCycleOpt hP hhr hr hCw hmem hopt⟩

/-- Pair-form characterization of `IsModel3Efficient`. -/
theorem isModel3Efficient_prod_iff {P : ReverseLogisticsParams} {xStar : BatchSchedule × ℝ}
    (hP : AdmissibleParams P) (hhr : 0 < P.holdRepair) (hr : 0 < P.returnPropRepair)
    (hCw : 0 < P.wasteCostRate) :
    IsModel3Efficient P xStar ↔
      xStar ∈ model2UnitCycleSet P ∧ IsModel1UnitCycleOpt P xStar.2 xStar.1 :=
  isModel3Efficient_iff hP hhr hr hCw

/-- Weak Pareto efficiency of any feasible pair `(qStar, sStar)` whose schedule `qStar` minimizes
`scheduleCost P · sStar` over `model1UnitCycleSet P`. -/
theorem isModel3WeaklyEfficient_of_isModel1UnitCycleOpt {P : ReverseLogisticsParams}
    {qStar : BatchSchedule} {sStar : ℝ} (hP : AdmissibleParams P) (hhr : 0 < P.holdRepair)
    (hr : 0 < P.returnPropRepair) (hCw : 0 < P.wasteCostRate)
    (hmem : (qStar, sStar) ∈ model2UnitCycleSet P)
    (hopt : IsModel1UnitCycleOpt P sStar qStar) :
    IsModel3WeaklyEfficient P (qStar, sStar) :=
  (isModel3Efficient_of_isModel1UnitCycleOpt hP hhr hr hCw hmem hopt).isWeaklyEfficient

/-- **Weak Pareto efficiency on the boundary `s = 1`**: for any admissible parameter configuration,
every feasible point `(qStar, sStar) ∈ model2UnitCycleSet P` with `sStar = 1` is weakly Pareto
efficient because `s = 1` minimizes `wasteCost P` across `[0, 1]`. -/
theorem isModel3WeaklyEfficient_of_eq_one {P : ReverseLogisticsParams}
    {qStar : BatchSchedule} {sStar : ℝ} (hP : AdmissibleParams P)
    (hmem : (qStar, sStar) ∈ model2UnitCycleSet P) (hs : sStar = 1) :
    IsModel3WeaklyEfficient P (qStar, sStar) := by
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_coord (1 : Fin 2) hmem fun x hx ↦ ?_
  simp only [model3Obj_apply_one, hs]
  exact antitone_wasteCost hP (mem_model2UnitCycleSet.mp hx).2.2.2

/-- Weak Pareto efficiency of `(qStar, 1)` for every `qStar ∈ model1UnitCycleSet P` whenever
`s = 1` satisfies the no-shortage condition. -/
theorem isModel3WeaklyEfficient_one_of_mem_model1UnitCycleSet {P : ReverseLogisticsParams}
    {qStar : BatchSchedule} (hP : AdmissibleParams P) (hq : qStar ∈ model1UnitCycleSet P)
    (hFeas : P.demandRepair ≤ primaryReturnRate P + P.returnPropRepair * P.demandRepair) :
    IsModel3WeaklyEfficient P (qStar, 1) := by
  refine isModel3WeaklyEfficient_of_eq_one hP (mem_model2UnitCycleSet.mpr ⟨hq, ?_, zero_le_one,
    le_rfl⟩) rfl
  rw [repairableStockRate_def, secondaryReturnRate_one]
  exact hFeas

/-- Existence of a strictly Pareto-efficient solution in `model2UnitCycleSet P` under coercivity and
no-shortage feasibility. -/
theorem exists_isModel3Efficient {P : ReverseLogisticsParams} (hP : AdmissibleParams P)
    (hHold : P.holdRepair ≤ P.holdSupply) (hhr : 0 < P.holdRepair) (hq : 0 < P.collectPropNew)
    (hr : 0 < P.returnPropRepair) (hCw : 0 < P.wasteCostRate)
    (hFeas : P.demandRepair ≤ primaryReturnRate P + P.returnPropRepair * P.demandRepair) :
    ∃ xStar : BatchSchedule × ℝ, IsModel3Efficient P xStar := by
  obtain ⟨⟨qStar, sStar⟩, hOpt2⟩ := exists_isModel2UnitCycleOpt hP hHold hhr hq hFeas
  obtain ⟨hs_eq, _, hOpt1⟩ := (isModel2UnitCycleOpt_iff hP hhr hr).mp hOpt2
  refine ⟨(qStar, sStar), isModel3Efficient_of_isModel1UnitCycleOpt hP hhr hr hCw hOpt2.1 ?_⟩
  rwa [hs_eq]

end GeneralMultiobjectiveModel

/-! ### Analytical solution of the bi-objective numerical benchmark -/

section BenchmarkSolution

/-- Benchmark reverse logistics parameter configuration with $D_p = 200$, $D_r = 50$,
$p = 3/10$, $q = 9/10$, $r = 4/5$, $S_p = 4$, $S_r = 1$, $h_p = 1$, $h_r = 1$, and $C_w = 1$. -/
noncomputable def ex5Params : ReverseLogisticsParams where
  demandNew := 200
  demandRepair := 50
  returnPropNew := 3 / 10
  collectPropNew := 9 / 10
  returnPropRepair := 4 / 5
  setupNew := 4
  setupRepair := 1
  holdSupply := 1
  holdRepair := 1
  wasteCostRate := 1

/-- Physical admissibility of `ex5Params`. -/
theorem ex5_admissible : AdmissibleParams ex5Params := by
  rw [admissibleParams_iff]
  simp only [ex5Params]
  norm_num

/-- Exact primary return rate $R_1 = 54$ for `ex5Params`. -/
theorem ex5_primaryReturnRate : primaryReturnRate ex5Params = 54 := by
  rw [primaryReturnRate_def]
  simp only [ex5Params]
  norm_num

/-- Exact secondary return rate $R_2(s) = 40 s$ for `ex5Params`. -/
theorem ex5_secondaryReturnRate (s : ℝ) : secondaryReturnRate ex5Params s = 40 * s := by
  rw [secondaryReturnRate_def]
  simp only [ex5Params]
  ring

/-- Exact repairable stock rate $R_1 + R_2(s) = 54 + 40 s$ for `ex5Params`. -/
theorem ex5_repairableStockRate (s : ℝ) : repairableStockRate ex5Params s = 54 + 40 * s := by
  rw [repairableStockRate_def, ex5_primaryReturnRate, ex5_secondaryReturnRate]

/-- Exact minimum secondary recovery proportion $s_{\min} = 0$ for `ex5Params`. -/
theorem ex5_minRecoveryProp : minRecoveryProp ex5Params = 0 := by
  rw [minRecoveryProp_def, ex5_primaryReturnRate]
  simp only [ex5Params]
  norm_num

/-- Exact affine waste-disposal cost $f_2(s) = 46 - 40 s$ for `ex5Params`. -/
theorem ex5_wasteCost (s : ℝ) : wasteCost ex5Params s = 46 - 40 * s := by
  rw [wasteCost_def, wasteRateNew_def, wasteRateRepair_def]
  simp only [ex5Params]
  ring

/-- Automatic no-shortage feasibility across `[0, 1]` for `ex5Params`:
`model2UnitCycleSet ex5Params` reduces to `model1UnitCycleSet ex5Params ×ˢ Set.Icc 0 1`. -/
theorem ex5_model2UnitCycleSet_eq :
    model2UnitCycleSet ex5Params =
      {x | x.1 ∈ model1UnitCycleSet ex5Params ∧ x.2 ∈ Set.Icc 0 1} := by
  ext x
  simp only [mem_model2UnitCycleSet, ex5_repairableStockRate, Set.mem_ofPred_eq, Set.mem_Icc]
  simp only [ex5Params]
  refine ⟨fun ⟨hq, _, hs0, hs1⟩ ↦ ⟨hq, hs0, hs1⟩,
    fun ⟨hq, hs0, hs1⟩ ↦ ⟨hq, by linarith, hs0, hs1⟩⟩

/-- Unique Pareto-optimal discrete schedule $(Q_p, Q_r, m, n) = (40, 50, 1, 5)$ for `ex5Params`. -/
def qEx5 : BatchSchedule := ⟨40, 50, 1, 5⟩

theorem qEx5_isPositiveSchedule : IsPositiveSchedule qEx5 := by
  rw [isPositiveSchedule_iff]
  simp only [qEx5]
  norm_num

theorem ex5_newCycleLen_qEx5 : newCycleLen ex5Params qEx5.batchNew qEx5.cyclesNew = 1 := by
  rw [newCycleLen_def]
  simp only [ex5Params, qEx5]
  norm_num

theorem ex5_repairCycleLen_qEx5 :
    repairCycleLen ex5Params qEx5.batchRepair qEx5.cyclesRepair = 1 := by
  rw [repairCycleLen_def]
  simp only [ex5Params, qEx5]
  norm_num

theorem ex5_totalCycleLen_qEx5 :
    totalCycleLen ex5Params qEx5.batchNew qEx5.batchRepair qEx5.cyclesRepair qEx5.cyclesNew =
      2 := by
  rw [totalCycleLen_def, ex5_newCycleLen_qEx5, ex5_repairCycleLen_qEx5]
  norm_num

/-- Membership of `qEx5` in `model1UnitCycleSet ex5Params`. -/
theorem qEx5_mem_model1UnitCycleSet : qEx5 ∈ model1UnitCycleSet ex5Params := by
  rw [mem_model1UnitCycleSet, mem_model1LiteralSet, ex5_newCycleLen_qEx5, ex5_repairCycleLen_qEx5]
  exact ⟨⟨qEx5_isPositiveSchedule, le_rfl⟩, le_rfl⟩

/-- Feasibility characterization of `(qEx5, s)` in `model2UnitCycleSet ex5Params`. -/
theorem qEx5_pair_mem_model2UnitCycleSet_iff {s : ℝ} :
    (qEx5, s) ∈ model2UnitCycleSet ex5Params ↔ s ∈ Set.Icc 0 1 := by
  rw [ex5_model2UnitCycleSet_eq]
  simp only [Set.mem_ofPred_eq, qEx5_mem_model1UnitCycleSet, true_and]

/-- **Exact algebraic polynomial decomposition** of
`scheduleCost ex5Params q s - (97 / 2 + 10 * s)` in terms of the shifted cycle durations
$u = T_p - 1$ and $v = T_r - 1$ and discrete cycle counts $(m, n)$. Every summand on the
right-hand side is nonnegative for all $q \in \mathrm{model1UnitCycleSet}$ and all $s \in [0, 1]$,
vanishing simultaneously iff $q = \mathrm{qEx5}$. -/
theorem ex5_mul_scheduleCost_sub_linear {q : BatchSchedule} (hq : IsPositiveSchedule q) (s : ℝ) :
    let u : ℝ := newCycleLen ex5Params q.batchNew q.cyclesNew - 1
    let v : ℝ := repairCycleLen ex5Params q.batchRepair q.cyclesRepair - 1
    totalCycleLen ex5Params q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew *
        (scheduleCost ex5Params q s - (97 / 2 + 10 * s)) =
      ((q.cyclesRepair : ℝ) - 1) +
        (2 * (q.cyclesNew : ℝ) - 10 * (u + 1)) ^ 2 / (q.cyclesNew : ℝ) +
        (55 + 20 * s) * u + (89 / 2 - 30 * s) * (u - v) +
        (2 + 20 * s) * u ^ 2 + (25 - 20 * s) * (u ^ 2 - v ^ 2) + 54 * u * v := by
  dsimp only
  have hdecomp := mul_inventoryCost_eq_quadratic_decomp (P := ex5Params)
    (Qp := q.batchNew) (Qr := q.batchRepair) (m := q.cyclesRepair) (n := q.cyclesNew) s
    ex5_admissible.demandNew_pos ex5_admissible.demandRepair_pos
    hq.batchNew_cast_pos hq.batchRepair_cast_pos hq.one_le_cyclesRepair hq.one_le_cyclesNew
  have hn0 : (q.cyclesNew : ℝ) ≠ 0 := hq.cyclesNew_cast_pos.ne'
  rw [scheduleCost_def, mul_sub, hdecomp, totalCycleLen_def, ex5_primaryReturnRate,
    ex5_secondaryReturnRate]
  simp only [ex5Params]
  field_simp
  ring

/-- Exact linear inventory cost $f_1(\mathrm{qEx5}, s) = 97 / 2 + 10 s = 48.5 + 10 s$. -/
theorem ex5_scheduleCost_qEx5 (s : ℝ) :
    scheduleCost ex5Params qEx5 s = 97 / 2 + 10 * s := by
  have hid := ex5_mul_scheduleCost_sub_linear qEx5_isPositiveSchedule s
  dsimp only at hid
  rw [ex5_totalCycleLen_qEx5, ex5_newCycleLen_qEx5, ex5_repairCycleLen_qEx5] at hid
  rw [scheduleCost_def]
  simp only [qEx5] at hid ⊢
  norm_num at hid
  linarith

/-- Global lower bound $97 / 2 + 10 s \le f_1(q, s)$ for every
`q ∈ model1UnitCycleSet ex5Params` and every $s \in [0, 1]$. -/
theorem ex5_scheduleCost_ge_of_mem_model1UnitCycleSet {q : BatchSchedule}
    (hq : q ∈ model1UnitCycleSet ex5Params) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    97 / 2 + 10 * s ≤ scheduleCost ex5Params q s := by
  obtain ⟨hq_lit, hTr_ge⟩ := mem_model1UnitCycleSet.mp hq
  obtain ⟨hq_pos, hcone⟩ := mem_model1LiteralSet.mp hq_lit
  have hT_pos : 0 < totalCycleLen ex5Params q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew :=
    totalCycleLen_pos ex5_admissible.demandNew_pos ex5_admissible.demandRepair_pos
      hq_pos.batchNew_cast_pos hq_pos.batchRepair_cast_pos hq_pos.one_le_cyclesRepair
      hq_pos.one_le_cyclesNew
  set u : ℝ := newCycleLen ex5Params q.batchNew q.cyclesNew - 1
  set v : ℝ := repairCycleLen ex5Params q.batchRepair q.cyclesRepair - 1
  have hv_nn : 0 ≤ v := sub_nonneg.mpr hTr_ge
  have huv_nn : 0 ≤ u - v := by dsimp only [u, v]; linarith
  have hu_nn : 0 ≤ u := by linarith
  have hm_nn : 0 ≤ (q.cyclesRepair : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q.cyclesRepair : ℝ) := Nat.one_le_cast.mpr hq_pos.one_le_cyclesRepair
    linarith
  have hn_pos : 0 < (q.cyclesNew : ℝ) := hq_pos.cyclesNew_cast_pos
  have hsq_nn : 0 ≤ (2 * (q.cyclesNew : ℝ) - 10 * (u + 1)) ^ 2 / (q.cyclesNew : ℝ) := by positivity
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have ht1 : 0 ≤ (55 + 20 * s) * u := by nlinarith
  have ht2 : 0 ≤ (89 / 2 - 30 * s) * (u - v) := by nlinarith
  have ht3 : 0 ≤ (2 + 20 * s) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
  have ht4 : 0 ≤ (25 - 20 * s) * (u ^ 2 - v ^ 2) := by
    have hdiff_sq : 0 ≤ u ^ 2 - v ^ 2 := by nlinarith
    nlinarith
  have ht5 : 0 ≤ 54 * u * v := by positivity
  have hid := ex5_mul_scheduleCost_sub_linear hq_pos s
  dsimp only [u, v] at hid ht1 ht2 ht3 ht4 ht5 hsq_nn
  have hprod_nn : 0 ≤ totalCycleLen ex5Params q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew *
      (scheduleCost ex5Params q s - (97 / 2 + 10 * s)) := by
    linarith
  have hsub_nn := nonneg_of_mul_nonneg_right hprod_nn hT_pos
  linarith

/-- Uniqueness of the optimal discrete schedule `qEx5`: any `q ∈ model1UnitCycleSet ex5Params`
achieving `scheduleCost ex5Params q s ≤ 97 / 2 + 10 * s` for some $s \in [0, 1]$ equals `qEx5`. -/
theorem ex5_eq_qEx5_of_scheduleCost_le {q : BatchSchedule}
    (hq : q ∈ model1UnitCycleSet ex5Params) {s : ℝ} (hs : s ∈ Set.Icc 0 1)
    (hle : scheduleCost ex5Params q s ≤ 97 / 2 + 10 * s) :
    q = qEx5 := by
  obtain ⟨hq_lit, hTr_ge⟩ := mem_model1UnitCycleSet.mp hq
  obtain ⟨hq_pos, hcone⟩ := mem_model1LiteralSet.mp hq_lit
  set u : ℝ := newCycleLen ex5Params q.batchNew q.cyclesNew - 1
  set v : ℝ := repairCycleLen ex5Params q.batchRepair q.cyclesRepair - 1
  have hv_nn : 0 ≤ v := sub_nonneg.mpr hTr_ge
  have huv_nn : 0 ≤ u - v := by dsimp only [u, v]; linarith
  have hu_nn : 0 ≤ u := by linarith
  have hm_nn : 0 ≤ (q.cyclesRepair : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q.cyclesRepair : ℝ) := Nat.one_le_cast.mpr hq_pos.one_le_cyclesRepair
    linarith
  have hn_pos : 0 < (q.cyclesNew : ℝ) := hq_pos.cyclesNew_cast_pos
  have hsq_nn : 0 ≤ (2 * (q.cyclesNew : ℝ) - 10 * (u + 1)) ^ 2 / (q.cyclesNew : ℝ) := by positivity
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have ht1 : 0 ≤ (55 + 20 * s) * u := by nlinarith
  have ht2 : 0 ≤ (89 / 2 - 30 * s) * (u - v) := by nlinarith
  have ht3 : 0 ≤ (2 + 20 * s) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
  have ht4 : 0 ≤ (25 - 20 * s) * (u ^ 2 - v ^ 2) := by
    have hdiff_sq : 0 ≤ u ^ 2 - v ^ 2 := by nlinarith
    nlinarith
  have ht5 : 0 ≤ 54 * u * v := by positivity
  have hT_nonneg :
      0 ≤ totalCycleLen ex5Params q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew :=
    totalCycleLen_nonneg ex5_admissible.demandNew_pos ex5_admissible.demandRepair_pos
      hq_pos.batchNew_cast_pos.le hq_pos.batchRepair_cast_pos.le
  have hprod_le : totalCycleLen ex5Params q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew *
      (scheduleCost ex5Params q s - (97 / 2 + 10 * s)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hT_nonneg (sub_nonpos.mpr hle)
  have hid := ex5_mul_scheduleCost_sub_linear hq_pos s
  dsimp only [u, v] at hid ht1 ht2 ht3 ht4 ht5 hsq_nn
  have hu_zero : u = 0 := by
    have ht1_zero : (55 + 20 * s) * u = 0 := by linarith
    exact (mul_eq_zero.mp ht1_zero).resolve_left (by linarith)
  have hv_zero : v = 0 := by
    have ht2_zero : (89 / 2 - 30 * s) * (u - v) = 0 := by linarith
    have huv_zero : u - v = 0 := (mul_eq_zero.mp ht2_zero).resolve_left (by linarith)
    linarith
  have hm_real : (q.cyclesRepair : ℝ) = 1 := by linarith
  have hm_eq : q.cyclesRepair = 1 := by exact_mod_cast hm_real
  have hsq_zero : (2 * (q.cyclesNew : ℝ) - 10 * (u + 1)) ^ 2 / (q.cyclesNew : ℝ) = 0 := by
    linarith
  have hnum_zero : 2 * (q.cyclesNew : ℝ) - 10 * (u + 1) = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hsq_zero).resolve_right hn_pos.ne')
  have hn_real : (q.cyclesNew : ℝ) = 5 := by linarith
  have hn_eq : q.cyclesNew = 5 := by exact_mod_cast hn_real
  have hTp_one : newCycleLen ex5Params q.batchNew q.cyclesNew = 1 := by
    dsimp only [u] at hu_zero; linarith
  have hTr_one : repairCycleLen ex5Params q.batchRepair q.cyclesRepair = 1 := by
    dsimp only [v] at hv_zero; linarith
  rw [newCycleLen_def, hn_eq] at hTp_one
  rw [repairCycleLen_def, hm_eq] at hTr_one
  simp only [ex5Params] at hTp_one hTr_one
  have hQp_real : (q.batchNew : ℝ) = 40 := by linarith
  have hQr_real : (q.batchRepair : ℝ) = 50 := by linarith
  have hQp_eq : q.batchNew = 40 := by exact_mod_cast hQp_real
  have hQr_eq : q.batchRepair = 50 := by exact_mod_cast hQr_real
  ext <;> simp [qEx5, hQp_eq, hQr_eq, hm_eq, hn_eq]

/-- **Exact fixed-$s$ discrete schedule optimality** for `ex5Params`: for every $s \in [0, 1]$,
`qEx5` is the unique global minimizer of `scheduleCost ex5Params · s` over
`model1UnitCycleSet ex5Params`. -/
theorem ex5_isModel1UnitCycleOpt_iff {s : ℝ} (hs : s ∈ Set.Icc 0 1) {q : BatchSchedule} :
    IsModel1UnitCycleOpt ex5Params s q ↔ q = qEx5 := by
  constructor
  · rintro ⟨hq_mem, hq_opt⟩
    have hle := (hq_opt qEx5 qEx5_mem_model1UnitCycleSet).trans_eq (ex5_scheduleCost_qEx5 s)
    exact ex5_eq_qEx5_of_scheduleCost_le hq_mem hs hle
  · rintro rfl
    exact ⟨qEx5_mem_model1UnitCycleSet, fun q' hq' ↦
      (ex5_scheduleCost_qEx5 s).le.trans (ex5_scheduleCost_ge_of_mem_model1UnitCycleSet hq' hs)⟩

/-- Exact single-objective variable-$s$ global optimality for `ex5Params`: `(qEx5, 0)` is the
unique global minimizer of `scheduleCost` on `model2UnitCycleSet ex5Params`, achieving cost
$48.5$. -/
theorem ex5_isModel2UnitCycleOpt_iff {x : BatchSchedule × ℝ} :
    IsModel2UnitCycleOpt ex5Params x ↔ x = (qEx5, 0) := by
  rcases x with ⟨q, s⟩
  have hr : 0 < ex5Params.returnPropRepair := by simp only [ex5Params]; norm_num
  have hhr : 0 < ex5Params.holdRepair := by simp only [ex5Params]; norm_num
  rw [isModel2UnitCycleOpt_iff ex5_admissible hhr hr, ex5_minRecoveryProp,
    ex5_isModel1UnitCycleOpt_iff ⟨le_rfl, zero_le_one⟩, Prod.mk.injEq]
  exact ⟨fun ⟨hs0, _, hq0⟩ ↦ ⟨hq0, hs0⟩, fun ⟨hq0, hs0⟩ ↦ ⟨hs0, zero_le_one, hq0⟩⟩

/-- Exact characterization of strict Pareto efficiency for `ex5Params`: `(q, s)` is strictly
Pareto efficient iff `q = qEx5` and `s ∈ [0, 1]`. -/
theorem ex5_isModel3Efficient_iff {x : BatchSchedule × ℝ} :
    IsModel3Efficient ex5Params x ↔ x.1 = qEx5 ∧ x.2 ∈ Set.Icc 0 1 := by
  rcases x with ⟨q, s⟩
  have hhr : 0 < ex5Params.holdRepair := by simp only [ex5Params]; norm_num
  have hr : 0 < ex5Params.returnPropRepair := by simp only [ex5Params]; norm_num
  have hCw : 0 < ex5Params.wasteCostRate := by simp only [ex5Params]; norm_num
  rw [isModel3Efficient_iff ex5_admissible hhr hr hCw, ex5_model2UnitCycleSet_eq]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨_, hs⟩, hopt⟩ ↦ ⟨(ex5_isModel1UnitCycleOpt_iff hs).mp hopt, hs⟩, ?_⟩
  rintro ⟨rfl, hs⟩
  exact ⟨⟨qEx5_mem_model1UnitCycleSet, hs⟩, (ex5_isModel1UnitCycleOpt_iff hs).mpr rfl⟩

/-- **Exact Pareto set** of the bi-objective benchmark:
`{x | x.1 = qEx5 ∧ x.2 ∈ Set.Icc 0 1}`. -/
theorem ex5_paretoSet_eq :
    Multiobjective.paretoSet (model2UnitCycleSet ex5Params) (model3Obj ex5Params) =
      {x | x.1 = qEx5 ∧ x.2 ∈ Set.Icc 0 1} := by
  ext x
  rw [Multiobjective.mem_paretoSet_iff]
  exact ex5_isModel3Efficient_iff

/-- **Exact affine Pareto front** of the bi-objective benchmark: the line segment
`{y : Fin 2 → ℝ | y 0 ∈ Set.Icc (97 / 2) (117 / 2) ∧ 4 * y 0 + y 1 = 240}` joining the
minimum-inventory-cost endpoint `(48.5, 46)` ($s = 0$) to the minimum-waste-cost endpoint
`(58.5, 6)` ($s = 1$). -/
theorem ex5_paretoFront_eq :
    Multiobjective.paretoFront (model2UnitCycleSet ex5Params) (model3Obj ex5Params) =
      {y | y 0 ∈ Set.Icc (97 / 2) (117 / 2) ∧ 4 * y 0 + y 1 = 240} := by
  ext y
  rw [Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨x, hEff, rfl⟩
    obtain ⟨hq, hs⟩ := ex5_isModel3Efficient_iff.mp hEff
    simp only [model3Obj_apply_zero, model3Obj_apply_one, hq, ex5_scheduleCost_qEx5,
      ex5_wasteCost, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩
  · rintro ⟨hy0, hline⟩
    let s : ℝ := (y 0 - 97 / 2) / 10
    have hs : s ∈ Set.Icc 0 1 := ⟨by dsimp only [s]; linarith [hy0.1],
      by dsimp only [s]; linarith [hy0.2]⟩
    refine ⟨(qEx5, s), ex5_isModel3Efficient_iff.mpr ⟨rfl, hs⟩, ?_⟩
    funext i
    fin_cases i
    · change model3Obj ex5Params (qEx5, s) 0 = y 0
      rw [model3Obj_apply_zero, ex5_scheduleCost_qEx5]
      dsimp only [s]
      ring
    · change model3Obj ex5Params (qEx5, s) 1 = y 1
      rw [model3Obj_apply_one, ex5_wasteCost]
      dsimp only [s]
      linarith

/-- Membership of both extreme endpoints `(48.5, 46)` and `(58.5, 6)` in the Pareto front of
`ex5Params`. -/
theorem ex5_paretoFront_endpoints :
    (![97 / 2, 46] : Fin 2 → ℝ) ∈
        Multiobjective.paretoFront (model2UnitCycleSet ex5Params) (model3Obj ex5Params) ∧
      (![117 / 2, 6] : Fin 2 → ℝ) ∈
        Multiobjective.paretoFront (model2UnitCycleSet ex5Params) (model3Obj ex5Params) := by
  rw [ex5_paretoFront_eq]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨⟨le_rfl, by norm_num⟩, by norm_num⟩, ⟨⟨by norm_num, le_rfl⟩, by norm_num⟩⟩

end BenchmarkSolution

/-! ### Utopia point scalarization recovery and weak-vs-strict separation at `s = 1` -/

section UtopiaAndDiscrepancyWitnesses

/-- Strict utopia reference point $u = (-70, -1000)$ used for scalarization of `ex5Params`. -/
noncomputable def ex5Utopia : Fin 2 → ℝ := ![-70, -1000]

theorem ex5Utopia_def : ex5Utopia = ![-70, -1000] := by rfl

@[simp, grind =]
theorem ex5Utopia_apply_zero : ex5Utopia 0 = -70 := by rfl

@[simp, grind =]
theorem ex5Utopia_apply_one : ex5Utopia 1 = -1000 := by rfl

/-- Strict utopia property: `ex5Utopia i < model3Obj ex5Params x i` for every feasible
`x ∈ model2UnitCycleSet ex5Params` and every criterion `i : Fin 2`. -/
theorem ex5Utopia_strict_utopia {x : BatchSchedule × ℝ}
    (hx : x ∈ model2UnitCycleSet ex5Params) (i : Fin 2) :
    ex5Utopia i < model3Obj ex5Params x i := by
  rw [ex5_model2UnitCycleSet_eq] at hx
  obtain ⟨hq, hs⟩ := hx
  fin_cases i
  · change ex5Utopia 0 < model3Obj ex5Params x 0
    rw [ex5Utopia_apply_zero, model3Obj_apply_zero]
    have hcost := ex5_scheduleCost_ge_of_mem_model1UnitCycleSet hq hs
    linarith [hs.1]
  · change ex5Utopia 1 < model3Obj ex5Params x 1
    rw [ex5Utopia_apply_one, model3Obj_apply_one, ex5_wasteCost]
    linarith [hs.2]

/-- **Exact Pascoletti–Serafini recovery of the entire Pareto front**: for every $s \in [0, 1]$,
there exist strictly positive simplex weights `w ∈ Multiobjective.posSimplexSet (Fin 2)` and an
epigraph level `α : ℝ` recovering `(qEx5, s)` as the unique global minimizer of
`psObj w ex5Utopia (model3Obj ex5Params)` on `model2UnitCycleSet ex5Params`. -/
theorem ex5_pareto_recovered_by_ps {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ∃ w ∈ Multiobjective.posSimplexSet (Fin 2), ∃ α : ℝ,
      IsPsEpigraphOpt (model2UnitCycleSet ex5Params) (model3Obj ex5Params) w ex5Utopia
        (α, (qEx5, s)) ∧
      IsMinOn (psObj w ex5Utopia (model3Obj ex5Params)) (model2UnitCycleSet ex5Params)
        (qEx5, s) ∧
      ∀ x ∈ model2UnitCycleSet ex5Params,
        psObj w ex5Utopia (model3Obj ex5Params) x ≤ α →
          model3Obj ex5Params x = model3Obj ex5Params (qEx5, s) ∧ x = (qEx5, s) := by
  have hEff : IsModel3Efficient ex5Params (qEx5, s) :=
    ex5_isModel3Efficient_iff.mpr ⟨rfl, hs⟩
  obtain ⟨w, hw, α, hOpt, hUniqObj⟩ :=
    exists_posSimplexSet_unique_obj_isPsEpigraphOpt_of_isEfficient hEff
      (fun x hx i ↦ ex5Utopia_strict_utopia hx i)
  refine ⟨w, hw, α, hOpt, (isPsEpigraphOpt_iff_isMinOn_psObj.mp hOpt).2.2, fun x hx hle ↦ ?_⟩
  have hobj_eq : model3Obj ex5Params x = model3Obj ex5Params (qEx5, s) := hUniqObj x hx hle
  refine ⟨hobj_eq, ?_⟩
  have h1 : wasteCost ex5Params x.2 = wasteCost ex5Params s := congrFun hobj_eq 1
  rw [ex5_wasteCost, ex5_wasteCost] at h1
  have hs_eq : x.2 = s := by linarith
  have h0 : scheduleCost ex5Params x.1 x.2 = scheduleCost ex5Params qEx5 s := congrFun hobj_eq 0
  rw [hs_eq, ex5_scheduleCost_qEx5] at h0
  have hq_mem : x.1 ∈ model1UnitCycleSet ex5Params := by
    rw [ex5_model2UnitCycleSet_eq] at hx
    exact hx.1
  have hq_eq : x.1 = qEx5 := ex5_eq_qEx5_of_scheduleCost_le hq_mem hs h0.le
  ext <;> simp [hq_eq, hs_eq]

/-- **Exact feasible-value-constraint recovery of the entire Pareto front**: for every
$s \in [0, 1]$, there exist strictly positive simplex weights
`w ∈ Multiobjective.posSimplexSet (Fin 2)` equalizing the utopia-shifted objectives at
`(qEx5, s)` such that `(qEx5, s)` solves both feasible-value-constraint subproblems `k = 0, 1`. -/
theorem ex5_pareto_recovered_by_fvc {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ∃ w ∈ Multiobjective.posSimplexSet (Fin 2),
      HasEqualWeightedValues (Multiobjective.shiftedObj ex5Utopia (model3Obj ex5Params)) w
        (qEx5, s) ∧
      ∀ k : Fin 2,
        IsFvcOptimal (model2UnitCycleSet ex5Params)
          (Multiobjective.shiftedObj ex5Utopia (model3Obj ex5Params)) w (qEx5, s) k (qEx5, s) := by
  have hEff : IsModel3Efficient ex5Params (qEx5, s) :=
    ex5_isModel3Efficient_iff.mpr ⟨rfl, hs⟩
  let J := Multiobjective.shiftedObj ex5Utopia (model3Obj ex5Params)
  have hpos : ∀ i : Fin 2, 0 < J (qEx5, s) i := fun i ↦ by
    dsimp only [J]
    rw [Multiobjective.shiftedObj_apply]
    exact sub_pos.mpr (ex5Utopia_strict_utopia hEff.mem i)
  obtain ⟨hw, heq⟩ := reciprocalSimplexWeight_mem_posSimplexSet_and_hasEqualWeightedValues hpos
  have hw_pos := (Multiobjective.mem_posSimplexSet_iff.mp hw).1
  have hEff_shift : Multiobjective.IsEfficient (model2UnitCycleSet ex5Params) J (qEx5, s) :=
    Multiobjective.isEfficient_shiftedObj_iff.mpr hEff
  refine ⟨Multiobjective.reciprocalSimplexWeight (J (qEx5, s)), hw, heq, fun k ↦ ?_⟩
  exact (isFvcOptimal_iff_epsilonConstraint hw_pos heq).mpr
    ⟨Multiobjective.mem_epsilonConstraintSet_self J k hEff.mem,
      Multiobjective.isMinOn_epsilonConstraintSet_self_of_isEfficient hEff_shift k⟩

/-- **Weak-vs-strict Pareto discrepancy witnesses on `[59.00, 69.60] × {6.00}` at `s = 1`**:
for `ex5Params`, the suboptimal discrete schedules `q₁ = ⟨50, 50, 1, 4⟩` (`f₁ = 59`) and
`q₂ = ⟨100, 50, 1, 2⟩` (`f₁ = 67.5`) both belong to `model2UnitCycleSet ex5Params` at `s = 1`,
attain `f₁ ∈ [59, 69.6]` and `f₂ = 6`, satisfy `IsModel3WeaklyEfficient ex5Params (q, 1)`, and
are strictly dominated by `(qEx5, 1)` (`¬ IsModel3Efficient ex5Params (q, 1)`). -/
theorem ex5_weak_not_strict_pareto_at_s_one :
    let q₁ : BatchSchedule := ⟨50, 50, 1, 4⟩
    let q₂ : BatchSchedule := ⟨100, 50, 1, 2⟩
    (q₁, 1) ∈ model2UnitCycleSet ex5Params ∧
      scheduleCost ex5Params q₁ 1 = 59 ∧
      scheduleCost ex5Params q₁ 1 ∈ Set.Icc (59 : ℝ) (696 / 10) ∧
      wasteCost ex5Params 1 = 6 ∧
      IsModel3WeaklyEfficient ex5Params (q₁, 1) ∧
      ¬ IsModel3Efficient ex5Params (q₁, 1) ∧
    (q₂, 1) ∈ model2UnitCycleSet ex5Params ∧
      scheduleCost ex5Params q₂ 1 = 135 / 2 ∧
      scheduleCost ex5Params q₂ 1 ∈ Set.Icc (59 : ℝ) (696 / 10) ∧
      IsModel3WeaklyEfficient ex5Params (q₂, 1) ∧
      ¬ IsModel3Efficient ex5Params (q₂, 1) := by
  let q₁ : BatchSchedule := ⟨50, 50, 1, 4⟩
  let q₂ : BatchSchedule := ⟨100, 50, 1, 2⟩
  have hq₁_pos : IsPositiveSchedule q₁ := by
    rw [isPositiveSchedule_iff]; simp only [q₁]; norm_num
  have hq₂_pos : IsPositiveSchedule q₂ := by
    rw [isPositiveSchedule_iff]; simp only [q₂]; norm_num
  have hq₁_mem : q₁ ∈ model1UnitCycleSet ex5Params := by
    rw [mem_model1UnitCycleSet, mem_model1LiteralSet, newCycleLen_def, repairCycleLen_def]
    simp only [ex5Params, q₁]; norm_num
  have hq₂_mem : q₂ ∈ model1UnitCycleSet ex5Params := by
    rw [mem_model1UnitCycleSet, mem_model1LiteralSet, newCycleLen_def, repairCycleLen_def]
    simp only [ex5Params, q₂]; norm_num
  have hcost₁ : scheduleCost ex5Params q₁ 1 = 59 := by
    have hid := ex5_mul_scheduleCost_sub_linear hq₁_pos 1
    dsimp only at hid
    rw [totalCycleLen_def, newCycleLen_def, repairCycleLen_def] at hid
    rw [scheduleCost_def]
    simp only [ex5Params, q₁] at hid ⊢
    norm_num at hid
    linarith
  have hcost₂ : scheduleCost ex5Params q₂ 1 = 135 / 2 := by
    have hid := ex5_mul_scheduleCost_sub_linear hq₂_pos 1
    dsimp only at hid
    rw [totalCycleLen_def, newCycleLen_def, repairCycleLen_def] at hid
    rw [scheduleCost_def]
    simp only [ex5Params, q₂] at hid ⊢
    norm_num at hid
    linarith
  have hx₁_mem : (q₁, 1) ∈ model2UnitCycleSet ex5Params := by
    rw [ex5_model2UnitCycleSet_eq]
    exact ⟨hq₁_mem, zero_le_one, le_rfl⟩
  have hx₂_mem : (q₂, 1) ∈ model2UnitCycleSet ex5Params := by
    rw [ex5_model2UnitCycleSet_eq]
    exact ⟨hq₂_mem, zero_le_one, le_rfl⟩
  refine ⟨hx₁_mem, hcost₁, ⟨by linarith, by linarith⟩, by rw [ex5_wasteCost]; norm_num,
    isModel3WeaklyEfficient_of_eq_one ex5_admissible hx₁_mem rfl, ?_,
    hx₂_mem, hcost₂, ⟨by linarith, by linarith⟩,
    isModel3WeaklyEfficient_of_eq_one ex5_admissible hx₂_mem rfl, ?_⟩
  · rw [ex5_isModel3Efficient_iff]
    rintro ⟨heq, _⟩
    simp [qEx5] at heq
  · rw [ex5_isModel3Efficient_iff]
    rintro ⟨heq, _⟩
    simp [qEx5] at heq

end UtopiaAndDiscrepancyWitnesses

end Papers.arxiv_2406_13226
