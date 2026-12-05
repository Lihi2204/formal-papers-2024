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

public import Papers.arxiv_2406_13226.InventoryTrajectory
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Objective Reverse Logistics MIP Models, Sensitivity, and Coercivity

This module formalizes the single-objective mixed-integer programming (MIP) models (Models 1 and 2),
monotonicity in the secondary recovery proportion $s$, exact reduction of variable-$s$ optimization
to fixed-$s$ optimization at `minRecoveryProp`, parameter sensitivity laws, continuous EOQ
cycle-count minimizers, quadratic coercivity bounds, and global MIP attainment from
`arXiv:2406.13226v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_13226.model1LiteralSet`,
  `Papers.arxiv_2406_13226.model1UnitCycleSet`,
  `Papers.arxiv_2406_13226.IsModel1LiteralOpt`,
  `Papers.arxiv_2406_13226.IsModel1UnitCycleOpt`: feasible sets and global optimality predicates
  for fixed-$s$ single-objective MIP minimization.
* `Papers.arxiv_2406_13226.model2LiteralSet`,
  `Papers.arxiv_2406_13226.model2UnitCycleSet`,
  `Papers.arxiv_2406_13226.IsModel2LiteralOpt`,
  `Papers.arxiv_2406_13226.IsModel2UnitCycleOpt`,
  `Papers.arxiv_2406_13226.isModel2LiteralOpt_iff`,
  `Papers.arxiv_2406_13226.isModel2UnitCycleOpt_iff`: feasible sets, global optimality predicates,
  and exact reduction of variable-$s$ optimization to fixed-$s$ optimization at `minRecoveryProp`.
* `Papers.arxiv_2406_13226.inventoryCost_eq_affine_s`,
  `Papers.arxiv_2406_13226.strictMono_inventoryCost_s`,
  `Papers.arxiv_2406_13226.strictMono_inventoryCost_setupNew`,
  `Papers.arxiv_2406_13226.strictMono_inventoryCost_setupRepair`,
  `Papers.arxiv_2406_13226.strictMono_inventoryCost_holdSupply`,
  `Papers.arxiv_2406_13226.strictMono_inventoryCost_holdRepair`,
  `Papers.arxiv_2406_13226.optContinuousCyclesNew`,
  `Papers.arxiv_2406_13226.optContinuousCyclesRepair`: affine/monotone structure in $s$, cost
  monotonicity in setup and holding rates, and continuous EOQ cycle-count minimizers.
* `Papers.arxiv_2406_13226.mul_inventoryCost_eq_quadratic_decomp`,
  `Papers.arxiv_2406_13226.coercivityConst`,
  `Papers.arxiv_2406_13226.inventoryCost_ge_setup_add_coercivity`,
  `Papers.arxiv_2406_13226.exists_isModel1LiteralOpt`,
  `Papers.arxiv_2406_13226.exists_isModel1UnitCycleOpt`,
  `Papers.arxiv_2406_13226.exists_isModel2UnitCycleOpt`,
  `Papers.arxiv_2406_13226.exists_valid_nondegenerate_instance`: quadratic cycle-duration
  decomposition, coercive lower bounds, sublevel finiteness, global MIP attainment, and a
  non-degenerate joint parameter witness.

## Source correspondence

* `\label{Moo}`, `\label{eqmathemodel1}` (Model 1), `\label{eqmathemodel2}` (Model 2), and
  `\label{solprocedure}` (Section 3.1): `model1LiteralSet`, `model1UnitCycleSet`,
  `IsModel1LiteralOpt`, `IsModel1UnitCycleOpt`, `model2LiteralSet`, `model2UnitCycleSet`,
  `IsModel2LiteralOpt`, `IsModel2UnitCycleOpt`, `isModel2LiteralOpt_iff`, and
  `isModel2UnitCycleOpt_iff`.
* `\label{sec4b}` (Section 4.1): `strictMono_inventoryCost_setupNew`,
  `strictMono_inventoryCost_setupRepair`, `strictMono_inventoryCost_holdSupply`,
  `strictMono_inventoryCost_holdRepair`, `optContinuousCyclesNew`, `optContinuousCyclesRepair`,
  and their comparative-statics theorems.

## Formalization Notes

* While `\label{eqmathemodel1}` and `\label{eqmathemodel2}` display only $T_r \le T_p$ and
  $m, n \in \mathbb{Z}_{\ge 1}$, all reported numerical MIP tables in Section 4 additionally impose
  positive integer batch sizes $Q_p, Q_r \in \mathbb{Z}_{\ge 1}$ and unit normalization $1 \le T_r$;
  both `model1LiteralSet` / `model2LiteralSet` and `model1UnitCycleSet` / `model2UnitCycleSet` are
  formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2406_13226

/-! ### MIP feasible sets and optimality predicates -/

/-- Literal positive-integer MIP schedule set enforcing $T_r \le T_p$. -/
def model1LiteralSet (P : ReverseLogisticsParams) : Set BatchSchedule :=
  {q | IsPositiveSchedule q ∧
    repairCycleLen P q.batchRepair q.cyclesRepair ≤ newCycleLen P q.batchNew q.cyclesNew}

/-- Unit-normalized MIP schedule set enforcing $1 \le T_r \le T_p$. -/
def model1UnitCycleSet (P : ReverseLogisticsParams) : Set BatchSchedule :=
  {q ∈ model1LiteralSet P | 1 ≤ repairCycleLen P q.batchRepair q.cyclesRepair}

/-- Global optimality predicate for fixed-$s$ MIP minimization on `model1LiteralSet`. -/
def IsModel1LiteralOpt (P : ReverseLogisticsParams) (s : ℝ) (qStar : BatchSchedule) : Prop :=
  qStar ∈ model1LiteralSet P ∧ ∀ q ∈ model1LiteralSet P, scheduleCost P qStar s ≤ scheduleCost P q s

/-- Global optimality predicate for fixed-$s$ MIP minimization on `model1UnitCycleSet`. -/
def IsModel1UnitCycleOpt (P : ReverseLogisticsParams) (s : ℝ) (qStar : BatchSchedule) : Prop :=
  qStar ∈ model1UnitCycleSet P ∧
    ∀ q ∈ model1UnitCycleSet P, scheduleCost P qStar s ≤ scheduleCost P q s

/-- Literal joint feasible set of schedules and secondary recovery proportions $s \in [0, 1]$
satisfying the no-shortage condition $D_r \le R_1 + R_2(s)$. -/
def model2LiteralSet (P : ReverseLogisticsParams) : Set (BatchSchedule × ℝ) :=
  {x | x.1 ∈ model1LiteralSet P ∧ P.demandRepair ≤ repairableStockRate P x.2 ∧ x.2 ∈ Set.Icc 0 1}

/-- Unit-normalized joint feasible set of schedules and secondary recovery proportions
$s \in [0, 1]$ satisfying $1 \le T_r \le T_p$ and $D_r \le R_1 + R_2(s)$. -/
def model2UnitCycleSet (P : ReverseLogisticsParams) : Set (BatchSchedule × ℝ) :=
  {x | x.1 ∈ model1UnitCycleSet P ∧ P.demandRepair ≤ repairableStockRate P x.2 ∧ x.2 ∈ Set.Icc 0 1}

/-- Global optimality predicate for variable-$s$ MIP minimization on `model2LiteralSet`. -/
def IsModel2LiteralOpt (P : ReverseLogisticsParams) (xStar : BatchSchedule × ℝ) : Prop :=
  xStar ∈ model2LiteralSet P ∧
    ∀ x ∈ model2LiteralSet P, scheduleCost P xStar.1 xStar.2 ≤ scheduleCost P x.1 x.2

/-- Global optimality predicate for variable-$s$ MIP minimization on `model2UnitCycleSet`. -/
def IsModel2UnitCycleOpt (P : ReverseLogisticsParams) (xStar : BatchSchedule × ℝ) : Prop :=
  xStar ∈ model2UnitCycleSet P ∧
    ∀ x ∈ model2UnitCycleSet P, scheduleCost P xStar.1 xStar.2 ≤ scheduleCost P x.1 x.2

theorem model1LiteralSet_def (P : ReverseLogisticsParams) :
    model1LiteralSet P =
      {q | IsPositiveSchedule q ∧
        repairCycleLen P q.batchRepair q.cyclesRepair ≤
          newCycleLen P q.batchNew q.cyclesNew} := by rfl

theorem model1UnitCycleSet_def (P : ReverseLogisticsParams) :
    model1UnitCycleSet P =
      {q ∈ model1LiteralSet P | 1 ≤ repairCycleLen P q.batchRepair q.cyclesRepair} := by rfl

theorem isModel1LiteralOpt_def (P : ReverseLogisticsParams) (s : ℝ) (qStar : BatchSchedule) :
    IsModel1LiteralOpt P s qStar =
      (qStar ∈ model1LiteralSet P ∧
        ∀ q ∈ model1LiteralSet P, scheduleCost P qStar s ≤ scheduleCost P q s) := by rfl

theorem isModel1UnitCycleOpt_def (P : ReverseLogisticsParams) (s : ℝ) (qStar : BatchSchedule) :
    IsModel1UnitCycleOpt P s qStar =
      (qStar ∈ model1UnitCycleSet P ∧
        ∀ q ∈ model1UnitCycleSet P, scheduleCost P qStar s ≤ scheduleCost P q s) := by rfl

theorem model2LiteralSet_def (P : ReverseLogisticsParams) :
    model2LiteralSet P =
      {x | x.1 ∈ model1LiteralSet P ∧
        P.demandRepair ≤ repairableStockRate P x.2 ∧ x.2 ∈ Set.Icc 0 1} := by rfl

theorem model2UnitCycleSet_def (P : ReverseLogisticsParams) :
    model2UnitCycleSet P =
      {x | x.1 ∈ model1UnitCycleSet P ∧
        P.demandRepair ≤ repairableStockRate P x.2 ∧ x.2 ∈ Set.Icc 0 1} := by rfl

theorem isModel2LiteralOpt_def (P : ReverseLogisticsParams) (xStar : BatchSchedule × ℝ) :
    IsModel2LiteralOpt P xStar =
      (xStar ∈ model2LiteralSet P ∧
        ∀ x ∈ model2LiteralSet P, scheduleCost P xStar.1 xStar.2 ≤ scheduleCost P x.1 x.2) := by
  rfl

theorem isModel2UnitCycleOpt_def (P : ReverseLogisticsParams) (xStar : BatchSchedule × ℝ) :
    IsModel2UnitCycleOpt P xStar =
      (xStar ∈ model2UnitCycleSet P ∧
        ∀ x ∈ model2UnitCycleSet P, scheduleCost P xStar.1 xStar.2 ≤ scheduleCost P x.1 x.2) := by
  rfl

@[simp, grind =]
theorem mem_model1LiteralSet {P : ReverseLogisticsParams} {q : BatchSchedule} :
    q ∈ model1LiteralSet P ↔
      IsPositiveSchedule q ∧
        repairCycleLen P q.batchRepair q.cyclesRepair ≤ newCycleLen P q.batchNew q.cyclesNew := by
  rfl

@[simp, grind =]
theorem mem_model1UnitCycleSet {P : ReverseLogisticsParams} {q : BatchSchedule} :
    q ∈ model1UnitCycleSet P ↔
      q ∈ model1LiteralSet P ∧ 1 ≤ repairCycleLen P q.batchRepair q.cyclesRepair := by rfl

@[simp, grind =]
theorem mem_model2LiteralSet {P : ReverseLogisticsParams} {x : BatchSchedule × ℝ} :
    x ∈ model2LiteralSet P ↔
      x.1 ∈ model1LiteralSet P ∧ P.demandRepair ≤ repairableStockRate P x.2 ∧
        x.2 ∈ Set.Icc 0 1 := by rfl

@[simp, grind =]
theorem mem_model2UnitCycleSet {P : ReverseLogisticsParams} {x : BatchSchedule × ℝ} :
    x ∈ model2UnitCycleSet P ↔
      x.1 ∈ model1UnitCycleSet P ∧ P.demandRepair ≤ repairableStockRate P x.2 ∧
        x.2 ∈ Set.Icc 0 1 := by rfl

/-! ### Monotonicity in $s$ and exact Model 2 to Model 1 reduction -/

/-- Explicit affine decomposition of `inventoryCost` in the secondary recovery proportion $s$. -/
theorem inventoryCost_eq_affine_s (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ) (s : ℝ) :
    inventoryCost P Qp Qr m n s =
      inventoryCost P Qp Qr m n 0 +
        (P.holdRepair * P.returnPropRepair * P.demandRepair * (repairCycleLen P Qr m) ^ 2 /
            (2 * totalCycleLen P Qp Qr m n)) * s := by
  simp only [inventoryCost_def, eq1RepairArea_eq_simplified, secondaryReturnRate_def,
    div_eq_mul_inv, mul_inv]
  ring

/-- Preservation of affine combinations in $s$ by `inventoryCost`. -/
theorem inventoryCost_affine_comb_s (P : ReverseLogisticsParams) (Qp Qr : ℝ) (m n : ℕ)
    (s₁ s₂ t : ℝ) :
    inventoryCost P Qp Qr m n (t * s₁ + (1 - t) * s₂) =
      t * inventoryCost P Qp Qr m n s₁ + (1 - t) * inventoryCost P Qp Qr m n s₂ := by
  rw [inventoryCost_eq_affine_s P Qp Qr m n (t * s₁ + (1 - t) * s₂),
    inventoryCost_eq_affine_s P Qp Qr m n s₁, inventoryCost_eq_affine_s P Qp Qr m n s₂]
  ring

/-- Explicit affine decomposition of `scheduleCost` in the secondary recovery proportion $s$. -/
theorem scheduleCost_eq_affine_s (P : ReverseLogisticsParams) (q : BatchSchedule) (s : ℝ) :
    scheduleCost P q s =
      scheduleCost P q 0 +
        (P.holdRepair * P.returnPropRepair * P.demandRepair *
            (repairCycleLen P q.batchRepair q.cyclesRepair) ^ 2 /
          (2 * totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew)) * s := by
  simp only [scheduleCost_def]
  exact inventoryCost_eq_affine_s P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew s

/-- Preservation of affine combinations in $s$ by `scheduleCost`. -/
theorem scheduleCost_affine_comb_s (P : ReverseLogisticsParams) (q : BatchSchedule)
    (s₁ s₂ t : ℝ) :
    scheduleCost P q (t * s₁ + (1 - t) * s₂) =
      t * scheduleCost P q s₁ + (1 - t) * scheduleCost P q s₂ := by
  simp only [scheduleCost_def]
  exact inventoryCost_affine_comb_s P _ _ _ _ s₁ s₂ t

/-- Nondecreasing monotonicity of `scheduleCost` in $s$ under admissible parameters and a positive
schedule. -/
theorem monotone_scheduleCost_s {P : ReverseLogisticsParams} {q : BatchSchedule}
    (hP : AdmissibleParams P) (hq : IsPositiveSchedule q) :
    Monotone (scheduleCost P q) := by
  intro s₁ s₂ hs
  rw [scheduleCost_eq_affine_s P q s₁, scheduleCost_eq_affine_s P q s₂]
  have hT : 0 < totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew :=
    totalCycleLen_pos hP.demandNew_pos hP.demandRepair_pos hq.batchNew_cast_pos
      hq.batchRepair_cast_pos hq.one_le_cyclesRepair hq.one_le_cyclesNew
  have hslope : 0 ≤ P.holdRepair * P.returnPropRepair * P.demandRepair *
      (repairCycleLen P q.batchRepair q.cyclesRepair) ^ 2 /
      (2 * totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew) := by
    have hhr := hP.holdRepair_nonneg
    have hr := hP.returnPropRepair_nonneg
    have hDr := hP.demandRepair_pos.le
    positivity
  nlinarith

/-- Strict monotonicity of `inventoryCost` in the secondary recovery proportion $s$. -/
theorem strictMono_inventoryCost_s {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair) (hhr : 0 < P.holdRepair)
    (hr : 0 < P.returnPropRepair) (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    StrictMono (inventoryCost P Qp Qr m n) := by
  intro s₁ s₂ hs
  rw [inventoryCost_eq_affine_s P Qp Qr m n s₁, inventoryCost_eq_affine_s P Qp Qr m n s₂]
  have hTr : 0 < repairCycleLen P Qr m := repairCycleLen_pos hDr hQr hm
  have hT : 0 < totalCycleLen P Qp Qr m n := totalCycleLen_pos hDp hDr hQp hQr hm hn
  have hslope : 0 < P.holdRepair * P.returnPropRepair * P.demandRepair *
      (repairCycleLen P Qr m) ^ 2 / (2 * totalCycleLen P Qp Qr m n) := by positivity
  nlinarith

/-- Strict monotonicity of `scheduleCost` in the secondary recovery proportion $s$. -/
theorem strictMono_scheduleCost_s {P : ReverseLogisticsParams} {q : BatchSchedule}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair) (hhr : 0 < P.holdRepair)
    (hr : 0 < P.returnPropRepair) (hq : IsPositiveSchedule q) :
    StrictMono (scheduleCost P q) :=
  strictMono_inventoryCost_s hDp hDr hhr hr hq.batchNew_cast_pos hq.batchRepair_cast_pos
    hq.one_le_cyclesRepair hq.one_le_cyclesNew

/-- Exact reduction of `IsModel2LiteralOpt` to `IsModel1LiteralOpt` at `s = minRecoveryProp P`. -/
theorem isModel2LiteralOpt_iff {P : ReverseLogisticsParams} {qStar : BatchSchedule} {sStar : ℝ}
    (hP : AdmissibleParams P) (hhr : 0 < P.holdRepair) (hr : 0 < P.returnPropRepair) :
    IsModel2LiteralOpt P (qStar, sStar) ↔
      sStar = minRecoveryProp P ∧ minRecoveryProp P ≤ 1 ∧
        IsModel1LiteralOpt P (minRecoveryProp P) qStar := by
  constructor
  · rintro ⟨hmem, hopt⟩
    rw [mem_model2LiteralSet] at hmem
    rcases hmem with ⟨hqStar, hstock, hs_mem⟩
    have hchar := (demandRepair_le_repairableStockRate_and_mem_Icc_iff hr hP.demandRepair_pos).mp
      ⟨hstock, hs_mem⟩
    have hs_min_le_one : minRecoveryProp P ≤ 1 := hchar.2.1.trans hchar.2.2
    have hs_min_feas :=
      (demandRepair_le_repairableStockRate_and_mem_Icc_iff hr hP.demandRepair_pos).mpr
        ⟨hchar.1, le_rfl, hs_min_le_one⟩
    have hs_eq : sStar = minRecoveryProp P := by
      rcases lt_or_eq_of_le hchar.2.1 with hlt | heq
      · exfalso
        have hstrict := strictMono_scheduleCost_s hP.demandNew_pos hP.demandRepair_pos hhr hr
          hqStar.1 hlt
        have hle := hopt (qStar, minRecoveryProp P) ⟨hqStar, hs_min_feas.1, hs_min_feas.2⟩
        linarith
      · exact heq.symm
    refine ⟨hs_eq, hs_min_le_one, hqStar, fun q hq ↦ ?_⟩
    simpa [hs_eq] using hopt (q, minRecoveryProp P) ⟨hq, hs_min_feas.1, hs_min_feas.2⟩
  · rintro ⟨rfl, hs_min_le_one, hqStar, hq_opt⟩
    have hfeas_one := (minRecoveryProp_le_one_iff hr hP.demandRepair_pos).mp hs_min_le_one
    have hs_min_feas :=
      (demandRepair_le_repairableStockRate_and_mem_Icc_iff hr hP.demandRepair_pos).mpr
        ⟨hfeas_one, le_rfl, hs_min_le_one⟩
    refine ⟨⟨hqStar, hs_min_feas.1, hs_min_feas.2⟩, ?_⟩
    rintro ⟨q, s⟩ ⟨hq, hstock, hs_mem⟩
    have hs_ge :=
      ((demandRepair_le_repairableStockRate_and_mem_Icc_iff hr hP.demandRepair_pos).mp
        ⟨hstock, hs_mem⟩).2.1
    exact (hq_opt q hq).trans (monotone_scheduleCost_s hP hq.1 hs_ge)

/-- Exact reduction of `IsModel2UnitCycleOpt` to `IsModel1UnitCycleOpt` at `s = minRecoveryProp P`.
Because `scheduleCost` is strictly increasing in $s$, every global minimizer of the variable-$s$
MIP problem sets $s^* = s_{\min}(P)$ and optimizes the discrete schedule at $s_{\min}(P)$. -/
theorem isModel2UnitCycleOpt_iff {P : ReverseLogisticsParams} {qStar : BatchSchedule} {sStar : ℝ}
    (hP : AdmissibleParams P) (hhr : 0 < P.holdRepair) (hr : 0 < P.returnPropRepair) :
    IsModel2UnitCycleOpt P (qStar, sStar) ↔
      sStar = minRecoveryProp P ∧ minRecoveryProp P ≤ 1 ∧
        IsModel1UnitCycleOpt P (minRecoveryProp P) qStar := by
  constructor
  · rintro ⟨hmem, hopt⟩
    rw [mem_model2UnitCycleSet] at hmem
    rcases hmem with ⟨hqStar, hstock, hs_mem⟩
    have hchar := (demandRepair_le_repairableStockRate_and_mem_Icc_iff hr hP.demandRepair_pos).mp
      ⟨hstock, hs_mem⟩
    have hs_min_le_one : minRecoveryProp P ≤ 1 := hchar.2.1.trans hchar.2.2
    have hs_min_feas :=
      (demandRepair_le_repairableStockRate_and_mem_Icc_iff hr hP.demandRepair_pos).mpr
        ⟨hchar.1, le_rfl, hs_min_le_one⟩
    have hs_eq : sStar = minRecoveryProp P := by
      rcases lt_or_eq_of_le hchar.2.1 with hlt | heq
      · exfalso
        have hstrict := strictMono_scheduleCost_s hP.demandNew_pos hP.demandRepair_pos hhr hr
          hqStar.1.1 hlt
        have hle := hopt (qStar, minRecoveryProp P) ⟨hqStar, hs_min_feas.1, hs_min_feas.2⟩
        linarith
      · exact heq.symm
    refine ⟨hs_eq, hs_min_le_one, hqStar, fun q hq ↦ ?_⟩
    simpa [hs_eq] using hopt (q, minRecoveryProp P) ⟨hq, hs_min_feas.1, hs_min_feas.2⟩
  · rintro ⟨rfl, hs_min_le_one, hqStar, hq_opt⟩
    have hfeas_one := (minRecoveryProp_le_one_iff hr hP.demandRepair_pos).mp hs_min_le_one
    have hs_min_feas :=
      (demandRepair_le_repairableStockRate_and_mem_Icc_iff hr hP.demandRepair_pos).mpr
        ⟨hfeas_one, le_rfl, hs_min_le_one⟩
    refine ⟨⟨hqStar, hs_min_feas.1, hs_min_feas.2⟩, ?_⟩
    rintro ⟨q, s⟩ ⟨hq, hstock, hs_mem⟩
    have hs_ge :=
      ((demandRepair_le_repairableStockRate_and_mem_Icc_iff hr hP.demandRepair_pos).mp
        ⟨hstock, hs_mem⟩).2.1
    exact (hq_opt q hq).trans (monotone_scheduleCost_s hP hq.1.1 hs_ge)

/-- Pair-form statement of `isModel2UnitCycleOpt_iff`. -/
theorem isModel2UnitCycleOpt_prod_iff {P : ReverseLogisticsParams} {xStar : BatchSchedule × ℝ}
    (hP : AdmissibleParams P) (hhr : 0 < P.holdRepair) (hr : 0 < P.returnPropRepair) :
    IsModel2UnitCycleOpt P xStar ↔
      xStar.2 = minRecoveryProp P ∧ minRecoveryProp P ≤ 1 ∧
        IsModel1UnitCycleOpt P (minRecoveryProp P) xStar.1 :=
  isModel2UnitCycleOpt_iff hP hhr hr

/-! ### Parameter sensitivity laws and continuous EOQ cycle-count minimizers -/

/-- Strict monotonicity of `inventoryCost` with respect to the new-procurement setup cost $S_p$. -/
theorem strictMono_inventoryCost_setupNew {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    {s : ℝ} (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    StrictMono (fun sp ↦ inventoryCost { P with setupNew := sp } Qp Qr m n s) := by
  intro sp₁ sp₂ hsp
  have hT : 0 < totalCycleLen P Qp Qr m n := totalCycleLen_pos hDp hDr hQp hQr hm hn
  have hdiff : inventoryCost { P with setupNew := sp₂ } Qp Qr m n s -
      inventoryCost { P with setupNew := sp₁ } Qp Qr m n s =
      ((n : ℝ) / totalCycleLen P Qp Qr m n) * (sp₂ - sp₁) := by
    simp only [inventoryCost_def, totalCycleLen_def, newCycleLen_def, repairCycleLen_def,
      supplyDepotArea_def, eq1RepairArea_def, primaryReturnRate_def, secondaryReturnRate_def]
    ring
  have hpos : 0 < ((n : ℝ) / totalCycleLen P Qp Qr m n) * (sp₂ - sp₁) :=
    mul_pos (div_pos (Nat.cast_pos.mpr hn) hT) (sub_pos.mpr hsp)
  linarith

/-- Strict monotonicity of `inventoryCost` with respect to the repair setup cost $S_r$. -/
theorem strictMono_inventoryCost_setupRepair {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    {s : ℝ} (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    StrictMono (fun sr ↦ inventoryCost { P with setupRepair := sr } Qp Qr m n s) := by
  intro sr₁ sr₂ hsr
  have hT : 0 < totalCycleLen P Qp Qr m n := totalCycleLen_pos hDp hDr hQp hQr hm hn
  have hdiff : inventoryCost { P with setupRepair := sr₂ } Qp Qr m n s -
      inventoryCost { P with setupRepair := sr₁ } Qp Qr m n s =
      ((m : ℝ) / totalCycleLen P Qp Qr m n) * (sr₂ - sr₁) := by
    simp only [inventoryCost_def, totalCycleLen_def, newCycleLen_def, repairCycleLen_def,
      supplyDepotArea_def, eq1RepairArea_def, primaryReturnRate_def, secondaryReturnRate_def]
    ring
  have hpos : 0 < ((m : ℝ) / totalCycleLen P Qp Qr m n) * (sr₂ - sr₁) :=
    mul_pos (div_pos (Nat.cast_pos.mpr hm) hT) (sub_pos.mpr hsr)
  linarith

/-- Strict monotonicity of `inventoryCost` with respect to the supply-depot holding cost $h_p$. -/
theorem strictMono_inventoryCost_holdSupply {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    {s : ℝ} (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    StrictMono (fun hp ↦ inventoryCost { P with holdSupply := hp } Qp Qr m n s) := by
  intro hp₁ hp₂ hhp
  have hTp : 0 < newCycleLen P Qp n := newCycleLen_pos hDp hQp hn
  have hTr : 0 < repairCycleLen P Qr m := repairCycleLen_pos hDr hQr hm
  have hA : 0 < supplyDepotArea P Qp Qr m n := by rw [supplyDepotArea_def]; positivity
  have hdiff : inventoryCost { P with holdSupply := hp₂ } Qp Qr m n s -
      inventoryCost { P with holdSupply := hp₁ } Qp Qr m n s =
      (supplyDepotArea P Qp Qr m n / totalCycleLen P Qp Qr m n) * (hp₂ - hp₁) := by
    simp only [inventoryCost_def, totalCycleLen_def, newCycleLen_def, repairCycleLen_def,
      supplyDepotArea_def, eq1RepairArea_def, primaryReturnRate_def, secondaryReturnRate_def]
    ring
  have hpos : 0 < (supplyDepotArea P Qp Qr m n / totalCycleLen P Qp Qr m n) * (hp₂ - hp₁) :=
    mul_pos (div_pos hA (add_pos hTp hTr)) (sub_pos.mpr hhp)
  linarith

/-- Strict monotonicity of `inventoryCost` with respect to the repair-depot holding cost $h_r$
whenever the repair-depot holding area is strictly positive. -/
theorem strictMono_inventoryCost_holdRepair {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    {s : ℝ} (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hArea : 0 < eq1RepairArea P Qp Qr m n s) :
    StrictMono (fun hr ↦ inventoryCost { P with holdRepair := hr } Qp Qr m n s) := by
  intro hr₁ hr₂ hhr
  have hT : 0 < totalCycleLen P Qp Qr m n := totalCycleLen_pos hDp hDr hQp hQr hm hn
  have hdiff : inventoryCost { P with holdRepair := hr₂ } Qp Qr m n s -
      inventoryCost { P with holdRepair := hr₁ } Qp Qr m n s =
      (eq1RepairArea P Qp Qr m n s / totalCycleLen P Qp Qr m n) * (hr₂ - hr₁) := by
    simp only [inventoryCost_def, totalCycleLen_def, newCycleLen_def, repairCycleLen_def,
      supplyDepotArea_def, eq1RepairArea_def, primaryReturnRate_def, secondaryReturnRate_def]
    ring
  have hpos : 0 < (eq1RepairArea P Qp Qr m n s / totalCycleLen P Qp Qr m n) * (hr₂ - hr₁) :=
    mul_pos (div_pos hArea hT) (sub_pos.mpr hhr)
  linarith

/-- Continuous EOQ minimizer $n^*(T_p) = T_p \sqrt{h_p D_p / (2 S_p)}$ of the new-procurement
cycle-count cost slice $\nu \mapsto \nu S_p + h_p D_p T_p^2 / (2 \nu)$. -/
noncomputable def optContinuousCyclesNew (P : ReverseLogisticsParams) (Tp : ℝ) : ℝ :=
  Tp * Real.sqrt (P.holdSupply * P.demandNew / (2 * P.setupNew))

/-- Continuous EOQ minimizer $m^*(T_r) = T_r \sqrt{(h_p - h_r) D_r / (2 S_r)}$ of the repair
cycle-count cost slice $\mu \mapsto \mu S_r + (h_p - h_r) D_r T_r^2 / (2 \mu)$. -/
noncomputable def optContinuousCyclesRepair (P : ReverseLogisticsParams) (Tr : ℝ) : ℝ :=
  Tr * Real.sqrt ((P.holdSupply - P.holdRepair) * P.demandRepair / (2 * P.setupRepair))

theorem optContinuousCyclesNew_def (P : ReverseLogisticsParams) (Tp : ℝ) :
    optContinuousCyclesNew P Tp =
      Tp * Real.sqrt (P.holdSupply * P.demandNew / (2 * P.setupNew)) := by rfl

theorem optContinuousCyclesRepair_def (P : ReverseLogisticsParams) (Tr : ℝ) :
    optContinuousCyclesRepair P Tr =
      Tr * Real.sqrt ((P.holdSupply - P.holdRepair) * P.demandRepair / (2 * P.setupRepair)) := by
  rfl

/-- Exact square-completion optimality of `optContinuousCyclesNew` on $(0, \infty)$. -/
theorem optContinuousCyclesNew_isMin {P : ReverseLogisticsParams} {Tp ν : ℝ}
    (hhp : 0 ≤ P.holdSupply) (hDp : 0 ≤ P.demandNew) (hSp : 0 < P.setupNew) (hν : 0 < ν) :
    2 * P.setupNew * optContinuousCyclesNew P Tp ≤
      ν * P.setupNew + P.holdSupply * P.demandNew * Tp ^ 2 / (2 * ν) := by
  have hrad : 0 ≤ P.holdSupply * P.demandNew / (2 * P.setupNew) := by positivity
  have hsq : (optContinuousCyclesNew P Tp) ^ 2 * (2 * P.setupNew) =
      P.holdSupply * P.demandNew * Tp ^ 2 := by
    rw [optContinuousCyclesNew_def, mul_pow, Real.sq_sqrt hrad]
    have hSp0 : P.setupNew ≠ 0 := hSp.ne'
    field_simp
  have hident : P.setupNew * (ν - optContinuousCyclesNew P Tp) ^ 2 =
      ν * (ν * P.setupNew + P.holdSupply * P.demandNew * Tp ^ 2 / (2 * ν) -
        2 * P.setupNew * optContinuousCyclesNew P Tp) := by
    have hν0 : ν ≠ 0 := hν.ne'
    rw [← hsq]
    field_simp
    ring
  have hnn : 0 ≤ P.setupNew * (ν - optContinuousCyclesNew P Tp) ^ 2 := by positivity
  nlinarith

/-- Exact square-completion optimality of `optContinuousCyclesRepair` on $(0, \infty)$. -/
theorem optContinuousCyclesRepair_isMin {P : ReverseLogisticsParams} {Tr μ : ℝ}
    (hHold : P.holdRepair ≤ P.holdSupply) (hDr : 0 ≤ P.demandRepair) (hSr : 0 < P.setupRepair)
    (hμ : 0 < μ) :
    2 * P.setupRepair * optContinuousCyclesRepair P Tr ≤
      μ * P.setupRepair + (P.holdSupply - P.holdRepair) * P.demandRepair * Tr ^ 2 / (2 * μ) := by
  have hsub : 0 ≤ P.holdSupply - P.holdRepair := sub_nonneg.mpr hHold
  have hrad : 0 ≤ (P.holdSupply - P.holdRepair) * P.demandRepair / (2 * P.setupRepair) := by
    positivity
  have hsq : (optContinuousCyclesRepair P Tr) ^ 2 * (2 * P.setupRepair) =
      (P.holdSupply - P.holdRepair) * P.demandRepair * Tr ^ 2 := by
    rw [optContinuousCyclesRepair_def, mul_pow, Real.sq_sqrt hrad]
    have hSr0 : P.setupRepair ≠ 0 := hSr.ne'
    field_simp
  have hident : P.setupRepair * (μ - optContinuousCyclesRepair P Tr) ^ 2 =
      μ * (μ * P.setupRepair +
        (P.holdSupply - P.holdRepair) * P.demandRepair * Tr ^ 2 / (2 * μ) -
        2 * P.setupRepair * optContinuousCyclesRepair P Tr) := by
    have hμ0 : μ ≠ 0 := hμ.ne'
    rw [← hsq]
    field_simp
    ring
  have hnn : 0 ≤ P.setupRepair * (μ - optContinuousCyclesRepair P Tr) ^ 2 := by positivity
  nlinarith

/-- Strict decrease of `optContinuousCyclesNew` with respect to $S_p > 0$. -/
theorem strictAntiOn_optContinuousCyclesNew_setupNew {P : ReverseLogisticsParams} {Tp : ℝ}
    (hhp : 0 < P.holdSupply) (hDp : 0 < P.demandNew) (hTp : 0 < Tp) :
    StrictAntiOn (fun sp ↦ optContinuousCyclesNew { P with setupNew := sp } Tp) (Set.Ioi 0) := by
  intro sp₁ hsp₁ sp₂ hsp₂ hlt
  simp only [Set.mem_Ioi] at hsp₁ hsp₂
  simp only [optContinuousCyclesNew_def]
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) ?_) hTp
  exact div_lt_div_of_pos_left (mul_pos hhp hDp) (by positivity) (by linarith)

/-- Strict increase of `optContinuousCyclesNew` with respect to $h_p \ge 0$. -/
theorem strictMonoOn_optContinuousCyclesNew_holdSupply {P : ReverseLogisticsParams} {Tp : ℝ}
    (hDp : 0 < P.demandNew) (hSp : 0 < P.setupNew) (hTp : 0 < Tp) :
    StrictMonoOn (fun hp ↦ optContinuousCyclesNew { P with holdSupply := hp } Tp) (Set.Ici 0) := by
  intro hp₁ hhp₁ hp₂ _ hlt
  simp only [Set.mem_Ici] at hhp₁
  simp only [optContinuousCyclesNew_def]
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) ?_) hTp
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hDp) (by positivity)

/-- Strict decrease of `optContinuousCyclesRepair` with respect to $S_r > 0$ when $h_r < h_p$. -/
theorem strictAntiOn_optContinuousCyclesRepair_setupRepair {P : ReverseLogisticsParams} {Tr : ℝ}
    (hHold : P.holdRepair < P.holdSupply) (hDr : 0 < P.demandRepair) (hTr : 0 < Tr) :
    StrictAntiOn (fun sr ↦ optContinuousCyclesRepair { P with setupRepair := sr } Tr)
      (Set.Ioi 0) := by
  intro sr₁ hsr₁ sr₂ hsr₂ hlt
  simp only [Set.mem_Ioi] at hsr₁ hsr₂
  simp only [optContinuousCyclesRepair_def]
  have hsub : 0 < P.holdSupply - P.holdRepair := sub_pos.mpr hHold
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) ?_) hTr
  exact div_lt_div_of_pos_left (mul_pos hsub hDr) (by positivity) (by linarith)

/-- Strict increase of `optContinuousCyclesRepair` with respect to $h_p \ge h_r$. -/
theorem strictMonoOn_optContinuousCyclesRepair_holdSupply {P : ReverseLogisticsParams} {Tr : ℝ}
    (hDr : 0 < P.demandRepair) (hSr : 0 < P.setupRepair) (hTr : 0 < Tr) :
    StrictMonoOn (fun hp ↦ optContinuousCyclesRepair { P with holdSupply := hp } Tr)
      (Set.Ici P.holdRepair) := by
  intro hp₁ hhp₁ hp₂ _ hlt
  simp only [Set.mem_Ici] at hhp₁
  simp only [optContinuousCyclesRepair_def]
  have hsub : 0 ≤ hp₁ - P.holdRepair := sub_nonneg.mpr hhp₁
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) ?_) hTr
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hDr) (by positivity)

/-- Strict decrease of `optContinuousCyclesRepair` with respect to $h_r$ on $(-\infty, h_p)$. -/
theorem strictAntiOn_optContinuousCyclesRepair_holdRepair {P : ReverseLogisticsParams} {Tr : ℝ}
    (hDr : 0 < P.demandRepair) (hSr : 0 < P.setupRepair) (hTr : 0 < Tr) :
    StrictAntiOn (fun hr ↦ optContinuousCyclesRepair { P with holdRepair := hr } Tr)
      (Set.Iio P.holdSupply) := by
  intro hr₁ _ hr₂ hhr₂ hlt
  simp only [Set.mem_Iio] at hhr₂
  simp only [optContinuousCyclesRepair_def]
  have hsub : 0 ≤ P.holdSupply - hr₂ := (sub_pos.mpr hhr₂).le
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) ?_) hTr
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hDr) (by positivity)

/-! ### Analytical quadratic decomposition, coercivity, and global MIP attainment -/

/-- Exact cycle-length numerator identity decomposing `totalCycleLen * inventoryCost` into setup
costs, discrete EOQ cycle-count penalties, and a cycle-duration quadratic form in $(T_p, T_r)$. -/
theorem mul_inventoryCost_eq_quadratic_decomp {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    (s : ℝ) (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    totalCycleLen P Qp Qr m n * inventoryCost P Qp Qr m n s =
      (m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew +
        P.holdSupply * P.demandNew / (2 * (n : ℝ)) * (newCycleLen P Qp n) ^ 2 +
        (P.holdSupply - P.holdRepair) * P.demandRepair / (2 * (m : ℝ)) *
          (repairCycleLen P Qr m) ^ 2 +
        P.holdRepair *
          (primaryReturnRate P * (newCycleLen P Qp n) ^ 2 / 2 +
            primaryReturnRate P * newCycleLen P Qp n * repairCycleLen P Qr m +
            (secondaryReturnRate P s - P.demandRepair) * (repairCycleLen P Qr m) ^ 2 / 2) := by
  have hT : totalCycleLen P Qp Qr m n ≠ 0 := (totalCycleLen_pos hDp hDr hQp hQr hm hn).ne'
  have hcancel : totalCycleLen P Qp Qr m n * (1 / totalCycleLen P Qp Qr m n) = 1 := by field_simp
  have hDp0 : P.demandNew ≠ 0 := hDp.ne'
  have hDr0 : P.demandRepair ≠ 0 := hDr.ne'
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [inventoryCost_def, ← mul_assoc, hcancel, one_mul, supplyDepotArea_def,
    eq1RepairArea_eq_simplified]
  simp only [newCycleLen_def, repairCycleLen_def]
  field_simp
  ring

/-- Sharp quadratic holding-cost coercivity constant
$\kappa_0(P, s) = \min(h_r(3 R_1 + R_2(s) - D_r)/8, h_r R_1 / 2)$ on the cone
$0 \le T_r \le T_p$. -/
noncomputable def coercivityConst (P : ReverseLogisticsParams) (s : ℝ) : ℝ :=
  min (P.holdRepair * (3 * primaryReturnRate P + secondaryReturnRate P s - P.demandRepair) / 8)
    (P.holdRepair * primaryReturnRate P / 2)

theorem coercivityConst_def (P : ReverseLogisticsParams) (s : ℝ) :
    coercivityConst P s =
      min (P.holdRepair * (3 * primaryReturnRate P + secondaryReturnRate P s - P.demandRepair) / 8)
        (P.holdRepair * primaryReturnRate P / 2) := by rfl

/-- Strict positivity of `coercivityConst P s` when $h_r > 0$, $q > 0$, and
$D_r < 3 R_1 + R_2(s)$. -/
theorem coercivityConst_pos {P : ReverseLogisticsParams} {s : ℝ}
    (hP : AdmissibleParams P) (hhr : 0 < P.holdRepair) (hq : 0 < P.collectPropNew)
    (hDom : P.demandRepair < 3 * primaryReturnRate P + secondaryReturnRate P s) :
    0 < coercivityConst P s := by
  rw [coercivityConst_def, lt_min_iff]
  have hR1 : 0 < primaryReturnRate P := primaryReturnRate_pos hP hq
  have hsub : 0 < 3 * primaryReturnRate P + secondaryReturnRate P s - P.demandRepair :=
    sub_pos.mpr hDom
  exact ⟨by positivity, by positivity⟩

/-- Automatic verification of $D_r < 3 R_1 + R_2(s)$ under the no-shortage condition
$D_r \le R_1 + R_2(s)$ and $R_1 > 0$. -/
theorem demandRepair_lt_three_primary_add_secondary_of_le_repairableStockRate
    {P : ReverseLogisticsParams} {s : ℝ}
    (hStock : P.demandRepair ≤ repairableStockRate P s) (hR1 : 0 < primaryReturnRate P) :
    P.demandRepair < 3 * primaryReturnRate P + secondaryReturnRate P s := by
  rw [repairableStockRate_def] at hStock
  linarith

/-- Coercive lower bound on `inventoryCost` over the cone $T_r \le T_p$ when $h_r \le h_p$. -/
theorem inventoryCost_ge_setup_add_coercivity {P : ReverseLogisticsParams} {Qp Qr : ℝ} {m n : ℕ}
    {s : ℝ} (hhp : 0 ≤ P.holdSupply) (hHold : P.holdRepair ≤ P.holdSupply)
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair)
    (hQp : 0 < Qp) (hQr : 0 < Qr) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hCone : repairCycleLen P Qr m ≤ newCycleLen P Qp n) :
    ((m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew) / totalCycleLen P Qp Qr m n +
        coercivityConst P s * totalCycleLen P Qp Qr m n ≤
      inventoryCost P Qp Qr m n s := by
  set Tp : ℝ := newCycleLen P Qp n
  set Tr : ℝ := repairCycleLen P Qr m
  set T : ℝ := totalCycleLen P Qp Qr m n
  have hTp_pos : 0 < Tp := newCycleLen_pos hDp hQp hn
  have hTr_pos : 0 < Tr := repairCycleLen_pos hDr hQr hm
  have hT_pos : 0 < T := add_pos hTp_pos hTr_pos
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm_p : 0 ≤ P.holdSupply * P.demandNew / (2 * (n : ℝ)) * Tp ^ 2 := by positivity
  have hsub_hold : 0 ≤ P.holdSupply - P.holdRepair := sub_nonneg.mpr hHold
  have hterm_r : 0 ≤ (P.holdSupply - P.holdRepair) * P.demandRepair / (2 * (m : ℝ)) * Tr ^ 2 := by
    positivity
  set u : ℝ := Tp - Tr
  have hu : 0 ≤ u := sub_nonneg.mpr hCone
  have hquad_id : P.holdRepair *
      (primaryReturnRate P * Tp ^ 2 / 2 + primaryReturnRate P * Tp * Tr +
        (secondaryReturnRate P s - P.demandRepair) * Tr ^ 2 / 2) =
      (P.holdRepair * primaryReturnRate P / 2) * u ^ 2 +
        (P.holdRepair * primaryReturnRate P / 2) * (4 * u * Tr) +
        (P.holdRepair * (3 * primaryReturnRate P + secondaryReturnRate P s - P.demandRepair) / 8) *
          (4 * Tr ^ 2) := by simp only [u]; ring
  have hT_sq : T ^ 2 = u ^ 2 + 4 * u * Tr + 4 * Tr ^ 2 := by
    simp only [T, totalCycleLen_def, Tp, Tr, u]; ring
  have hmin1 := min_le_left
    (P.holdRepair * (3 * primaryReturnRate P + secondaryReturnRate P s - P.demandRepair) / 8)
    (P.holdRepair * primaryReturnRate P / 2)
  have hmin2 := min_le_right
    (P.holdRepair * (3 * primaryReturnRate P + secondaryReturnRate P s - P.demandRepair) / 8)
    (P.holdRepair * primaryReturnRate P / 2)
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have huv : 0 ≤ 4 * u * Tr := by positivity
  have hv2 : 0 ≤ 4 * Tr ^ 2 := by positivity
  have hquad_lb : coercivityConst P s * T ^ 2 ≤ P.holdRepair *
      (primaryReturnRate P * Tp ^ 2 / 2 + primaryReturnRate P * Tp * Tr +
        (secondaryReturnRate P s - P.demandRepair) * Tr ^ 2 / 2) := by
    rw [coercivityConst_def, hquad_id, hT_sq]; nlinarith
  have hnum_lb : (m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew + coercivityConst P s * T ^ 2 ≤
      inventoryCost P Qp Qr m n s * T := by
    have hdecomp := mul_inventoryCost_eq_quadratic_decomp s hDp hDr hQp hQr hm hn
    simp only [T] at hdecomp ⊢
    linarith
  have hdiv := (div_le_iff₀ hT_pos).mpr hnum_lb
  have hsplit : ((m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew + coercivityConst P s * T ^ 2) /
      T = ((m : ℝ) * P.setupRepair + (n : ℝ) * P.setupNew) / T + coercivityConst P s * T := by
    have hT0 : T ≠ 0 := hT_pos.ne'
    field_simp
  linarith

/-- Coercive lower bound on `scheduleCost` for any schedule in `model1LiteralSet P`. -/
theorem scheduleCost_ge_setup_add_coercivity {P : ReverseLogisticsParams} {q : BatchSchedule}
    (s : ℝ) (hP : AdmissibleParams P) (hHold : P.holdRepair ≤ P.holdSupply)
    (hq : q ∈ model1LiteralSet P) :
    ((q.cyclesRepair : ℝ) * P.setupRepair + (q.cyclesNew : ℝ) * P.setupNew) /
        totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew +
      coercivityConst P s *
        totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew ≤
      scheduleCost P q s :=
  inventoryCost_ge_setup_add_coercivity hP.holdSupply_nonneg hHold hP.demandNew_pos
    hP.demandRepair_pos hq.1.batchNew_cast_pos hq.1.batchRepair_cast_pos hq.1.one_le_cyclesRepair
    hq.1.one_le_cyclesNew hq.2

private theorem finite_isPositiveSchedule_of_totalCycleLen_le {P : ReverseLogisticsParams}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair) (M : ℝ) :
    {q : BatchSchedule | IsPositiveSchedule q ∧
      totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew ≤ M}.Finite := by
  let Mp : ℕ := Nat.floor (P.demandNew * max M 0)
  let Mr : ℕ := Nat.floor (P.demandRepair * max M 0)
  let box : Finset BatchSchedule :=
    ((Finset.Icc 1 Mp ×ˢ Finset.Icc 1 Mr) ×ˢ (Finset.Icc 1 Mr ×ˢ Finset.Icc 1 Mp)).map
      ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩, by
        rintro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ h; cases h; rfl⟩
  refine box.finite_toSet.subset fun q ⟨hq_pos, hq_len⟩ ↦ ?_
  have hM_le : M ≤ max M 0 := le_max_left M 0
  have hTp_nonneg := newCycleLen_nonneg (n := q.cyclesNew) hDp hq_pos.batchNew_cast_pos.le
  have hTr_nonneg := repairCycleLen_nonneg (m := q.cyclesRepair) hDr hq_pos.batchRepair_cast_pos.le
  have hTp_le : newCycleLen P q.batchNew q.cyclesNew ≤ max M 0 := by
    rw [totalCycleLen_def] at hq_len; linarith
  have hTr_le : repairCycleLen P q.batchRepair q.cyclesRepair ≤ max M 0 := by
    rw [totalCycleLen_def] at hq_len; linarith
  have hprod_p : (q.cyclesNew : ℝ) * (q.batchNew : ℝ) ≤ P.demandNew * max M 0 := by
    rw [newCycleLen_def, div_le_iff₀ hDp] at hTp_le; linarith
  have hprod_r : (q.cyclesRepair : ℝ) * (q.batchRepair : ℝ) ≤ P.demandRepair * max M 0 := by
    rw [repairCycleLen_def, div_le_iff₀ hDr] at hTr_le; linarith
  have hn1 : (1 : ℝ) ≤ (q.cyclesNew : ℝ) := by exact_mod_cast hq_pos.one_le_cyclesNew
  have hQp1 : (1 : ℝ) ≤ (q.batchNew : ℝ) := by exact_mod_cast hq_pos.one_le_batchNew
  have hm1 : (1 : ℝ) ≤ (q.cyclesRepair : ℝ) := by exact_mod_cast hq_pos.one_le_cyclesRepair
  have hQr1 : (1 : ℝ) ≤ (q.batchRepair : ℝ) := by exact_mod_cast hq_pos.one_le_batchRepair
  simp only [Finset.mem_coe, box, Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨q.batchNew, q.batchRepair⟩, ⟨q.cyclesRepair, q.cyclesNew⟩⟩,
    ⟨⟨⟨hq_pos.one_le_batchNew, Nat.le_floor (by nlinarith)⟩,
      ⟨hq_pos.one_le_batchRepair, Nat.le_floor (by nlinarith)⟩⟩,
      ⟨⟨hq_pos.one_le_cyclesRepair, Nat.le_floor (by nlinarith)⟩,
        ⟨hq_pos.one_le_cyclesNew, Nat.le_floor (by nlinarith)⟩⟩⟩, rfl⟩

/-- Finiteness of every objective sublevel set in `model1LiteralSet P`. -/
theorem finite_model1LiteralSet_sublevel {P : ReverseLogisticsParams} {s : ℝ}
    (hP : AdmissibleParams P) (hHold : P.holdRepair ≤ P.holdSupply) (hhr : 0 < P.holdRepair)
    (hq : 0 < P.collectPropNew)
    (hDom : P.demandRepair < 3 * primaryReturnRate P + secondaryReturnRate P s) (B : ℝ) :
    {q ∈ model1LiteralSet P | scheduleCost P q s ≤ B}.Finite := by
  have hκ : 0 < coercivityConst P s := coercivityConst_pos hP hhr hq hDom
  refine (finite_isPositiveSchedule_of_totalCycleLen_le hP.demandNew_pos hP.demandRepair_pos
    (B / coercivityConst P s)).subset fun q ⟨hq_mem, hq_cost⟩ ↦ ⟨hq_mem.1, ?_⟩
  have hcoerc := scheduleCost_ge_setup_add_coercivity s hP hHold hq_mem
  have hT_pos : 0 < totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew :=
    totalCycleLen_pos hP.demandNew_pos hP.demandRepair_pos hq_mem.1.batchNew_cast_pos
      hq_mem.1.batchRepair_cast_pos hq_mem.1.one_le_cyclesRepair hq_mem.1.one_le_cyclesNew
  have hsetup_nonneg : 0 ≤ ((q.cyclesRepair : ℝ) * P.setupRepair +
      (q.cyclesNew : ℝ) * P.setupNew) /
      totalCycleLen P q.batchNew q.batchRepair q.cyclesRepair q.cyclesNew := by
    have hSr := hP.setupRepair_nonneg; have hSp := hP.setupNew_nonneg; positivity
  rw [le_div_iff₀' hκ]; linarith

/-- Finiteness of every objective sublevel set in `model1UnitCycleSet P`. -/
theorem finite_model1UnitCycleSet_sublevel {P : ReverseLogisticsParams} {s : ℝ}
    (hP : AdmissibleParams P) (hHold : P.holdRepair ≤ P.holdSupply) (hhr : 0 < P.holdRepair)
    (hq : 0 < P.collectPropNew)
    (hDom : P.demandRepair < 3 * primaryReturnRate P + secondaryReturnRate P s) (B : ℝ) :
    {q ∈ model1UnitCycleSet P | scheduleCost P q s ≤ B}.Finite :=
  (finite_model1LiteralSet_sublevel hP hHold hhr hq hDom B).subset fun _ ⟨hq_mem, hq_cost⟩ ↦
    ⟨hq_mem.1, hq_cost⟩

/-- Nonemptiness of `model1UnitCycleSet P` for positive primary and secondary demands. -/
theorem model1UnitCycleSet_nonempty {P : ReverseLogisticsParams}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair) :
    (model1UnitCycleSet P).Nonempty := by
  let Qr₀ : ℕ := max 1 (Nat.ceil P.demandRepair)
  let Tr₀ : ℝ := repairCycleLen P Qr₀ 1
  let Qp₀ : ℕ := max 1 (Nat.ceil (Tr₀ * P.demandNew))
  refine ⟨⟨Qp₀, Qr₀, 1, 1⟩, ?_⟩
  have hQr_ge : P.demandRepair ≤ (Qr₀ : ℝ) :=
    (Nat.le_ceil P.demandRepair).trans (by exact_mod_cast le_max_right 1 _)
  have hTr1 : 1 ≤ Tr₀ := by
    simp only [Tr₀, repairCycleLen_def, Nat.cast_one, one_mul]
    exact (one_le_div hDr).mpr hQr_ge
  have hQp_ge : Tr₀ * P.demandNew ≤ (Qp₀ : ℝ) :=
    (Nat.le_ceil (Tr₀ * P.demandNew)).trans (by exact_mod_cast le_max_right 1 _)
  have hCone : Tr₀ ≤ newCycleLen P Qp₀ 1 := by
    simp only [newCycleLen_def, Nat.cast_one, one_mul]
    exact (le_div_iff₀ hDp).mpr hQp_ge
  exact ⟨⟨⟨le_max_left 1 _, le_max_left 1 _, le_rfl, le_rfl⟩, hCone⟩, hTr1⟩

/-- Nonemptiness of `model1LiteralSet P` for positive primary and secondary demands. -/
theorem model1LiteralSet_nonempty {P : ReverseLogisticsParams}
    (hDp : 0 < P.demandNew) (hDr : 0 < P.demandRepair) :
    (model1LiteralSet P).Nonempty :=
  let ⟨q, hq⟩ := model1UnitCycleSet_nonempty hDp hDr
  ⟨q, hq.1⟩

/-- Exact characterization of nonemptiness of `model2UnitCycleSet P` under admissible parameters. -/
theorem model2UnitCycleSet_nonempty_iff {P : ReverseLogisticsParams} (hP : AdmissibleParams P) :
    (model2UnitCycleSet P).Nonempty ↔
      P.demandRepair ≤ primaryReturnRate P + P.returnPropRepair * P.demandRepair := by
  constructor
  · rintro ⟨⟨_, s⟩, _, hstock, hs_mem⟩
    rw [repairableStockRate_def, secondaryReturnRate_def] at hstock
    have hrDr : 0 ≤ P.returnPropRepair * P.demandRepair :=
      mul_nonneg hP.returnPropRepair_nonneg hP.demandRepair_pos.le
    nlinarith [hs_mem.2]
  · intro hfeas
    obtain ⟨q₀, hq₀⟩ := model1UnitCycleSet_nonempty hP.demandNew_pos hP.demandRepair_pos
    refine ⟨(q₀, 1), hq₀, ?_, ⟨zero_le_one, le_rfl⟩⟩
    rw [repairableStockRate_def, secondaryReturnRate_one]; exact hfeas

private theorem exists_min_on_schedule_set {S : Set BatchSchedule} (f : BatchSchedule → ℝ)
    (hNe : S.Nonempty) (hFin : ∀ B, {q ∈ S | f q ≤ B}.Finite) :
    ∃ qStar ∈ S, ∀ q ∈ S, f qStar ≤ f q := by
  obtain ⟨q₀, hq₀⟩ := hNe
  have hSub := hFin (f q₀)
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ :=
    Finset.exists_min_image hSub.toFinset f (hSub.toFinset_nonempty.mpr ⟨q₀, hq₀, le_rfl⟩)
  rw [Set.Finite.mem_toFinset] at hqStar_mem
  refine ⟨qStar, hqStar_mem.1, fun q hq ↦ ?_⟩
  by_cases hle : f q ≤ f q₀
  · exact hqStar_min q (hSub.mem_toFinset.mpr ⟨hq, hle⟩)
  · push Not at hle; exact hqStar_mem.2.trans hle.le

/-- Global MIP attainment theorem on `model1LiteralSet P`. -/
theorem exists_isModel1LiteralOpt {P : ReverseLogisticsParams} {s : ℝ}
    (hP : AdmissibleParams P) (hHold : P.holdRepair ≤ P.holdSupply) (hhr : 0 < P.holdRepair)
    (hq : 0 < P.collectPropNew)
    (hDom : P.demandRepair < 3 * primaryReturnRate P + secondaryReturnRate P s) :
    ∃ qStar : BatchSchedule, IsModel1LiteralOpt P s qStar :=
  exists_min_on_schedule_set (fun q ↦ scheduleCost P q s)
    (model1LiteralSet_nonempty hP.demandNew_pos hP.demandRepair_pos)
    (finite_model1LiteralSet_sublevel hP hHold hhr hq hDom)

/-- Global MIP attainment theorem for fixed-$s$ unit-normalized optimization
(`IsModel1UnitCycleOpt`): every coercive instance possesses a globally optimal integer batch-and-
cycle schedule. -/
theorem exists_isModel1UnitCycleOpt {P : ReverseLogisticsParams} {s : ℝ}
    (hP : AdmissibleParams P) (hHold : P.holdRepair ≤ P.holdSupply) (hhr : 0 < P.holdRepair)
    (hq : 0 < P.collectPropNew)
    (hDom : P.demandRepair < 3 * primaryReturnRate P + secondaryReturnRate P s) :
    ∃ qStar : BatchSchedule, IsModel1UnitCycleOpt P s qStar :=
  exists_min_on_schedule_set (fun q ↦ scheduleCost P q s)
    (model1UnitCycleSet_nonempty hP.demandNew_pos hP.demandRepair_pos)
    (finite_model1UnitCycleSet_sublevel hP hHold hhr hq hDom)

/-- Global MIP attainment theorem for variable-$s$ optimization (`IsModel2UnitCycleOpt`): whenever
the maximum repairable stock rate $R_1 + r D_r$ covers secondary demand $D_r$, there exists a
globally optimal pair $(q^*, s^*) \in \mathrm{model2UnitCycleSet}\ P$. -/
theorem exists_isModel2UnitCycleOpt {P : ReverseLogisticsParams}
    (hP : AdmissibleParams P) (hHold : P.holdRepair ≤ P.holdSupply) (hhr : 0 < P.holdRepair)
    (hq : 0 < P.collectPropNew)
    (hFeas : P.demandRepair ≤ primaryReturnRate P + P.returnPropRepair * P.demandRepair) :
    ∃ xStar : BatchSchedule × ℝ, IsModel2UnitCycleOpt P xStar := by
  have hR1 : 0 < primaryReturnRate P := primaryReturnRate_pos hP hq
  rcases eq_or_lt_of_le hP.returnPropRepair_nonneg with hr0 | hr_pos
  · have hStock0 : P.demandRepair ≤ repairableStockRate P 0 := by
      rw [repairableStockRate_def, secondaryReturnRate_zero, add_zero]
      rw [← hr0, zero_mul, add_zero] at hFeas; exact hFeas
    have hDom0 := demandRepair_lt_three_primary_add_secondary_of_le_repairableStockRate hStock0 hR1
    obtain ⟨qStar, hqStar_mem, hqStar_opt⟩ := exists_isModel1UnitCycleOpt hP hHold hhr hq hDom0
    refine ⟨(qStar, 0), ⟨hqStar_mem, hStock0, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    rintro ⟨q, s⟩ ⟨hq_mem, _, _⟩
    have hs_const : scheduleCost P q s = scheduleCost P q 0 := by
      rw [scheduleCost_eq_affine_s P q s, ← hr0]; ring
    rw [hs_const]; exact hqStar_opt q hq_mem
  · have hs_le_one := (minRecoveryProp_le_one_iff hr_pos hP.demandRepair_pos).mpr hFeas
    have hs_feas :=
      (demandRepair_le_repairableStockRate_and_mem_Icc_iff hr_pos hP.demandRepair_pos).mpr
        ⟨hFeas, le_rfl, hs_le_one⟩
    have hDom :=
      demandRepair_lt_three_primary_add_secondary_of_le_repairableStockRate hs_feas.1 hR1
    obtain ⟨qStar, hqStar⟩ := exists_isModel1UnitCycleOpt hP hHold hhr hq hDom
    exact ⟨(qStar, minRecoveryProp P),
      (isModel2UnitCycleOpt_iff hP hhr hr_pos).mpr ⟨rfl, hs_le_one, hqStar⟩⟩

/-- Joint non-vacuity witness confirming simultaneous satisfiability of all admissibility,
strict-inequality, sensitivity, and no-shortage feasibility hypotheses on a concrete
reverse-logistics parameter configuration ($D_p = 1500$, $D_r = 2500$, $p = q = r = 4/5$,
$S_p = 2400$, $S_r = 1400$, $h_p = 5$, $h_r = 2$, $C_w = 1$). -/
theorem exists_valid_nondegenerate_instance :
    ∃ P : ReverseLogisticsParams,
      AdmissibleParams P ∧ P.holdRepair < P.holdSupply ∧ 0 < P.holdRepair ∧
        0 < P.collectPropNew ∧ 0 < P.returnPropRepair ∧ 0 < P.setupNew ∧
        0 < P.setupRepair ∧ 0 < P.wasteCostRate ∧ (model2UnitCycleSet P).Nonempty ∧
        scheduleCost P ⟨1500, 1250, 2, 1⟩ (minRecoveryProp P) = 6372.5 := by
  let P : ReverseLogisticsParams :=
    { demandNew := 1500, demandRepair := 2500, returnPropNew := 4 / 5, collectPropNew := 4 / 5,
      returnPropRepair := 4 / 5, setupNew := 2400, setupRepair := 1400, holdSupply := 5,
      holdRepair := 2, wasteCostRate := 1 }
  have hP : AdmissibleParams P := by rw [admissibleParams_iff]; norm_num [P]
  refine ⟨P, hP, by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P],
    by norm_num [P], by norm_num [P], by norm_num [P], ?_, ?_⟩
  · rw [model2UnitCycleSet_nonempty_iff hP]; simp only [primaryReturnRate_def, P]; norm_num
  · simp only [scheduleCost_def, inventoryCost_def, totalCycleLen_def, newCycleLen_def,
      repairCycleLen_def, supplyDepotArea_def, eq1RepairArea_def, primaryReturnRate_def,
      secondaryReturnRate_def, minRecoveryProp_def, P]
    norm_num

end Papers.arxiv_2406_13226
