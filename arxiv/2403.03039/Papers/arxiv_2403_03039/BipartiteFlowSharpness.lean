module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roel Brouwer, Marjan van den Akker, Han
   Hoogeveen, "A hybrid optimization framework for the General Continuous Energy-Constrained
   Scheduling Problem", arXiv:2403.03039 (v1), https://arxiv.org/abs/2403.03039v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03039.BipartiteFlow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Network and Sharpness Witnesses for the Bipartite Flow Relaxation

This module formalizes the three-job benchmark instantiations (including the three-job
four-interval bipartite network with mandatory lower-bound arc adjustments) and standing-assumption
sharpness witnesses demonstrating both incompleteness of zero bipartite flow penalty for event-order
feasibility and strict overestimation of the subproblem LP penalty for the General Continuous
Energy-Constrained Scheduling Problem (GCECSP) studied by Brouwer, van den Akker, and Hoogeveen
(`arXiv:2403.03039v1`) under standard Lean axioms.

## Main declarations

- `bipartiteFlowPenalty_figure1_eq_zero`: zero bipartite flow penalty on `figure1Instance`.
- `figure3Instance`, `figure3Cost`, `figure3Order`, `isStrictlyWellFormed_figure3Instance`,
  `jobOverlapsFixedInterval_figure3`, `mandatoryLowerEnergy_figure3_pos`,
  `bipartiteFlowPenalty_figure3_eq_zero`: three-job four-interval benchmark network with mandatory
  lower-bound capacity adjustment and zero flow penalty.
- `exists_zero_bipartiteFlowPenalty_infeasible_order`: strictly well-formed two-job witness where
  a saturating valid bipartite flow achieves zero penalty despite continuous-time infeasibility.
- `exists_lpPenalty_lt_bipartiteFlowPenalty`: strictly well-formed two-job witness where
  `lpPenalty` is strictly smaller than `bipartiteFlowPenalty`, establishing that the bipartite flow
  estimate is not a universal lower bound on the subproblem LP penalty.

## Source correspondence

- `gcecsp-paper.tex`, `\label{fig:gcecsp-flow-check}`:
  `figure3Instance`, `figure3Cost`, `figure3Order`, `jobOverlapsFixedInterval_figure3`,
  `mandatoryLowerEnergy_figure3_pos`, and `bipartiteFlowPenalty_figure3_eq_zero`.
- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-eval-order}`:
  `bipartiteFlowPenalty_figure1_eq_zero`, `exists_zero_bipartiteFlowPenalty_infeasible_order`, and
  `exists_lpPenalty_lt_bipartiteFlowPenalty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03039

/-! ### Benchmark Instantiations: Figure 1 and Three-Job Four-Interval Network (Figure 3) -/

/-- On the three-job benchmark `figure1Instance` under `figure1EventOrder`, the bipartite max-flow
relaxation achieves zero penalty for all weights `LR` and `LB`. -/
theorem bipartiteFlowPenalty_figure1_eq_zero (LR LB : ℝ) :
    bipartiteFlowPenalty figure1Instance figure1CostParams figure1EventOrder LR LB = 0 :=
  (bipartiteFlowPenalty_eq_zero_of_feasibleSchedule
    isStrictlyWellFormed_figure1Instance.isWellFormed isWellFormedCost_figure1CostParams
    isFeasibleSchedule_figure1RampSchedule followsEventOrder_figure1RampSchedule LR LB).2.2.2.2

/-- Three-job benchmark instance (`n = 3, k = 2`, giving `3 * (2 - 1) + 1 = 4` fixed-horizon
intervals) realizing the three-job four-interval bipartite network with mandatory lower-bound
capacity adjustment on interval `1`. -/
noncomputable def figure3Instance : GCECSPInstance 3 where
  capacity := 20
  energyReq j := match j.1 with | 0 => 15 | 1 => 8 | _ => 8
  releaseTime j := match j.1 with | 0 => 0 | 1 => 0 | _ => 2
  deadline _ := 4
  lowerRate _ := 4
  upperRate _ := 10

/-- Single-jump step-wise cost parameters (`k = 2`) with jump points at `2`, `1`, and `3`,
partitioning `[0, 4)` into four unit intervals `[0, 1)`, `[1, 2)`, `[2, 3)`, and `[3, 4)`. -/
noncomputable def figure3Cost : StepwiseCostParams 3 2 where
  jumpPoint j _ := match j.1 with | 0 => 2 | 1 => 1 | _ => 3
  weight _ _ := 1

/-- Event order for the three-job four-interval benchmark in which job `0` is active across the
first three intervals (`0`, `1`, `2`) and strictly spans interval `1`. -/
def figure3Order : EventOrder 3 2 where
  toFun e := match e.1 with
    | 0 => .start 0 | 1 => .jump 1 0 | 2 => .start 1 | 3 => .completion 1
    | 4 => .jump 0 0 | 5 => .completion 0 | 6 => .jump 2 0 | 7 => .start 2 | _ => .completion 2
  invFun
    | .start j => match j.1 with | 0 => 0 | 1 => 2 | _ => 7
    | .completion j => match j.1 with | 0 => 5 | 1 => 3 | _ => 8
    | .jump j _ => match j.1 with | 0 => 4 | 1 => 1 | _ => 6
  left_inv e := by
    rcases e with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv ev := by
    rcases ev with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _ | _, _⟩ |
      ⟨⟨_ | _ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
    all_goals rfl

private def figure3OrderIndex : Event 3 2 → ℕ
  | .start j => match j.1 with | 0 => 0 | 1 => 2 | _ => 7
  | .completion j => match j.1 with | 0 => 5 | 1 => 3 | _ => 8
  | .jump j _ => match j.1 with | 0 => 4 | 1 => 1 | _ => 6

private lemma val_posOf_figure3Order (ev : Event 3 2) :
    (posOf figure3Order ev).1 = figure3OrderIndex ev := by
  rw [posOf_def]
  rcases ev with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _ | _, _⟩ |
    ⟨⟨_ | _ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
  all_goals rfl

private def figure3FixedEquiv : Fin (3 * (2 - 1)) ≃ Fin 3 × Fin (2 - 1) where
  toFun a := match a.1 with | 0 => (1, 0) | 1 => (0, 0) | _ => (2, 0)
  invFun p := match p.1.1 with | 0 => 1 | 1 => 0 | _ => 2
  left_inv a := by
    rcases a with ⟨_ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv p := by
    rcases p with ⟨⟨_ | _ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
    all_goals rfl

private lemma fixedEventOrder_figure3 : fixedEventOrder figure3Order = figure3FixedEquiv := by
  refine (fixedEventOrder_unique figure3Order figure3FixedEquiv fun a b hab ↦ ?_).symm
  dsimp only
  rw [Fin.lt_def, val_posOf_figure3Order, val_posOf_figure3Order]
  rw [Fin.lt_def] at hab
  rcases a with ⟨_ | _ | _ | _, ha⟩ <;> try (norm_num at ha; omega)
  all_goals
    rcases b with ⟨_ | _ | _ | _, hb⟩ <;> try (norm_num at hb; omega)
    all_goals
      (norm_num [figure3FixedEquiv, figure3OrderIndex] at hab
       first | done | norm_num [figure3FixedEquiv, figure3OrderIndex])

private lemma integrable_Ico_const_fig3 (a b c : ℝ) :
    MeasureTheory.Integrable (Set.indicator (Set.Ico a b) (fun _ ↦ c)) :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr <|
    MeasureTheory.integrableOn_const (by simp [Real.volume_Ico]) (by simp)

private noncomputable def figure3Schedule : ContinuousSchedule 3 where
  startTime j := match j.1 with | 0 => 0 | 1 => 1 | _ => 3
  completionTime j := match j.1 with | 0 => 5 / 2 | 1 => 2 | _ => 4
  profile j := match j.1 with
    | 0 => Set.indicator (Set.Ico (0 : ℝ) (5 / 2)) (fun _ ↦ (6 : ℝ))
    | 1 => Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ ↦ (8 : ℝ))
    | _ => Set.indicator (Set.Ico (3 : ℝ) 4) (fun _ ↦ (8 : ℝ))

/-- `figure3Instance` satisfies `IsStrictlyWellFormed` and `figure3Cost` satisfies
`IsWellFormedCost`. -/
theorem isStrictlyWellFormed_figure3Instance :
    IsStrictlyWellFormed figure3Instance ∧ IsWellFormedCost figure3Instance figure3Cost := by
  refine ⟨?_, ?_⟩
  · rw [isStrictlyWellFormed_iff]
    refine ⟨by norm_num [figure3Instance], fun j ↦ ?_⟩
    rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num [figure3Instance]
  · rw [isWellFormedCost_iff]
    refine ⟨by omega,
      fun j l ↦ by
        rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals rcases l with ⟨_ | _ | _, _⟩ <;> try omega
        all_goals norm_num [figure3Cost],
      fun _ a b hab ↦ by rw [Fin.lt_def] at hab; have := a.2; have := b.2; omega,
      fun j _ ↦ by
        rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals norm_num [figure3Instance, figure3Cost]⟩

/-- In `figure3Order`, job `0` overlaps intervals `0`, `1`, and `2`, does not overlap interval `3`,
and strictly spans interval `1`. -/
theorem jobOverlapsFixedInterval_figure3 :
    JobOverlapsFixedInterval figure3Order 0 ⟨0, by omega⟩ ∧
    JobOverlapsFixedInterval figure3Order 0 ⟨1, by omega⟩ ∧
    JobOverlapsFixedInterval figure3Order 0 ⟨2, by omega⟩ ∧
    ¬ JobOverlapsFixedInterval figure3Order 0 ⟨3, by omega⟩ ∧
    JobSpansFixedInterval figure3Order 0 ⟨1, by omega⟩ := by
  have hspan1 : JobSpansFixedInterval figure3Order 0 ⟨1, by omega⟩ := by
    rw [jobSpansFixedInterval_def]
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩ <;>
      (rw [fixedEventOrder_figure3, Fin.lt_def, val_posOf_figure3Order, val_posOf_figure3Order]
       norm_num [figure3FixedEquiv, figure3OrderIndex])
  refine ⟨?_, hspan1.jobOverlapsFixedInterval, ?_, ?_, hspan1⟩
  · rw [jobOverlapsFixedInterval_def]
    refine ⟨fun _ ↦ ?_, fun hq0 ↦ by dsimp only at hq0; omega⟩
    rw [fixedEventOrder_figure3, Fin.lt_def, val_posOf_figure3Order, val_posOf_figure3Order]
    norm_num [figure3FixedEquiv, figure3OrderIndex]
  · rw [jobOverlapsFixedInterval_def]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      (rw [fixedEventOrder_figure3, Fin.lt_def, val_posOf_figure3Order, val_posOf_figure3Order]
       norm_num [figure3FixedEquiv, figure3OrderIndex])
  · rw [jobOverlapsFixedInterval_def]; rintro ⟨_, h2⟩
    have hlt := h2 (by dsimp only; omega)
    rw [fixedEventOrder_figure3, Fin.lt_def, val_posOf_figure3Order, val_posOf_figure3Order] at hlt
    norm_num [figure3FixedEquiv, figure3OrderIndex] at hlt

/-- On `figure3Order`, job `0` has strictly positive mandatory lower-bound energy (`= 4`) on
interval `1`. -/
theorem mandatoryLowerEnergy_figure3_pos :
    mandatoryLowerEnergy figure3Instance figure3Cost figure3Order 0 ⟨1, by omega⟩ = 4 ∧
    0 < mandatoryLowerEnergy figure3Instance figure3Cost figure3Order 0 ⟨1, by omega⟩ := by
  have hspan := jobOverlapsFixedInterval_figure3.2.2.2.2
  have hdur : fixedHorizonIntervalDuration figure3Instance figure3Cost figure3Order
      ⟨1, by omega⟩ = 1 := by
    rw [fixedHorizonIntervalDuration_def, fixedHorizonIntervalRight_def,
      fixedHorizonIntervalLeft_def]
    let i₀ : Fin (3 * (2 - 1)) := ⟨0, by omega⟩
    let i₁ : Fin (3 * (2 - 1)) := ⟨1, by omega⟩
    have hl : (⟨(⟨1, by omega⟩ : Fin 4).1, by omega⟩ : Fin 5) = ⟨i₀.1 + 1, by omega⟩ := rfl
    have hr : (⟨(⟨1, by omega⟩ : Fin 4).1 + 1, by omega⟩ : Fin 5) = ⟨i₁.1 + 1, by omega⟩ := rfl
    rw [hl, hr, fixedGridPoint_succ_jump, fixedGridPoint_succ_jump, fixedEventOrder_figure3]
    norm_num [i₀, i₁, figure3FixedEquiv, figure3Cost]
  have heq : mandatoryLowerEnergy figure3Instance figure3Cost figure3Order 0 ⟨1, by omega⟩ = 4 := by
    rw [mandatoryLowerEnergy_def]
    simp only [hspan, ↓reduceIte, hdur]
    norm_num [figure3Instance]
  exact ⟨heq, by linarith⟩

/-- `figure3Instance`, `figure3Cost`, and `figure3Order` achieve `bipartiteFlowPenalty = 0`. -/
theorem bipartiteFlowPenalty_figure3_eq_zero (LR LB : ℝ) :
    bipartiteFlowPenalty figure3Instance figure3Cost figure3Order LR LB = 0 := by
  have hfeas : IsFeasibleSchedule figure3Instance figure3Schedule := by
    rw [isFeasibleSchedule_iff]
    refine ⟨fun j ↦ by
        rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals norm_num [figure3Schedule],
      fun j ↦ by
        rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals exact integrable_Ico_const_fig3 _ _ _,
      fun j ↦ ?_,
      fun j ↦ by
        rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals norm_num [figure3Instance, figure3Schedule],
      fun j ↦ by
        rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals norm_num [figure3Instance, figure3Schedule],
      fun j t hout ↦ ?_, fun j t ht ↦ ?_, fun t ↦ ?_⟩
    · rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
      all_goals
        simp only [figure3Schedule, figure3Instance, Nat.reduceAdd]
        rw [MeasureTheory.integral_indicator_const _ measurableSet_Ico, smul_eq_mul,
          Real.volume_real_Ico_of_le (by norm_num)]
        norm_num
    · rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
      all_goals
        simp only [figure3Schedule, Set.indicator_apply, Set.mem_Ico] at hout ⊢
        split_ifs <;> rcases hout with h | h <;> linarith
    · rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
      all_goals
        simp only [figure3Instance, figure3Schedule, Set.mem_Ico, Set.indicator_apply] at ht ⊢
        split_ifs
        norm_num
    · rw [Fin.sum_univ_three]
      simp only [figure3Instance, figure3Schedule, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, Set.indicator_apply, Set.mem_Ico]
      split_ifs with h0 h1 h2
      · rcases h0 with ⟨_, h0b⟩; rcases h2 with ⟨h2a, _⟩; linarith
      all_goals norm_num
  have hord : FollowsEventOrder figure3Cost figure3Order figure3Schedule := by
    rw [followsEventOrder_iff]
    have hadj : ∀ m : Fin 8,
        eventTime figure3Cost figure3Schedule (figure3Order ⟨m.1, by omega⟩) ≤
          eventTime figure3Cost figure3Schedule (figure3Order ⟨m.1 + 1, by omega⟩) := fun m ↦ by
      rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
      all_goals norm_num [figure3Order, figure3Cost, figure3Schedule]
    have hstep : ∀ (a d : ℕ) (hbd : a + d < 9),
        eventTime figure3Cost figure3Schedule (figure3Order ⟨a, by omega⟩) ≤
          eventTime figure3Cost figure3Schedule (figure3Order ⟨a + d, hbd⟩) := by
      intro a d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro hbd; exact (ih (by omega)).trans (hadj ⟨a + d, by omega⟩)
    intro u v huv
    let a := posOf figure3Order u
    let b := posOf figure3Order v
    have hab : a.1 < b.1 := huv
    have hu : u = figure3Order a := by rw [← eventAtPos_def, eventAtPos_posOf]
    have hv : v = figure3Order b := by rw [← eventAtPos_def, eventAtPos_posOf]
    have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin 9) = b := Fin.ext (by dsimp only; omega)
    rw [hu, hv, ← hb_eq]
    exact hstep a.1 (b.1 - a.1) (by omega)
  exact (bipartiteFlowPenalty_eq_zero_of_feasibleSchedule
    isStrictlyWellFormed_figure3Instance.1.isWellFormed isStrictlyWellFormed_figure3Instance.2
    hfeas hord LR LB).2.2.2.2

/-! ### Sharpness Witnesses: Incompleteness and Non-Lower-Bound Property vs Subproblem LP -/

private noncomputable def incompFlowInst : GCECSPInstance 2 where
  capacity := 20
  energyReq _ := 15
  releaseTime _ := 0
  deadline _ := 2
  lowerRate _ := 10
  upperRate _ := 15

private noncomputable def incompFlowCost : StepwiseCostParams 2 2 where
  jumpPoint j _ := if j.1 = 0 then 9 / 5 else 19 / 10
  weight _ _ := 1

private def incompFlowOrder : EventOrder 2 2 where
  toFun e := match e.1 with
    | 0 => .start 0 | 1 => .completion 0 | 2 => .start 1
    | 3 => .completion 1 | 4 => .jump 0 0 | _ => .jump 1 0
  invFun
    | .start j => if j.1 = 0 then 0 else 2
    | .completion j => if j.1 = 0 then 1 else 3
    | .jump j _ => if j.1 = 0 then 4 else 5
  left_inv e := by
    rcases e with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv ev := by
    rcases ev with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ | ⟨⟨_ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
    all_goals rfl

private def incompFlowOrderIndex : Event 2 2 → ℕ
  | .start j => if j.1 = 0 then 0 else 2
  | .completion j => if j.1 = 0 then 1 else 3
  | .jump j _ => if j.1 = 0 then 4 else 5

private lemma val_posOf_incompFlowOrder (ev : Event 2 2) :
    (posOf incompFlowOrder ev).1 = incompFlowOrderIndex ev := by
  rw [posOf_def]
  rcases ev with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ | ⟨⟨_ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
  all_goals rfl

private def twoJumpFixedEquiv : Fin (2 * (2 - 1)) ≃ Fin 2 × Fin (2 - 1) where
  toFun a := if a.1 = 0 then (0, 0) else (1, 0)
  invFun p := if p.1.1 = 0 then 0 else 1
  left_inv a := by
    rcases a with ⟨_ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv p := by
    rcases p with ⟨⟨_ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
    all_goals rfl

private lemma fixedEventOrder_incompFlow : fixedEventOrder incompFlowOrder = twoJumpFixedEquiv := by
  refine (fixedEventOrder_unique incompFlowOrder twoJumpFixedEquiv fun a b hab ↦ ?_).symm
  dsimp only
  rw [Fin.lt_def, val_posOf_incompFlowOrder, val_posOf_incompFlowOrder]
  rw [Fin.lt_def] at hab
  have ha' := a.2
  have hb' := b.2
  norm_num at ha' hb'
  rcases a with ⟨_ | _ | _, _⟩ <;> try omega
  all_goals
    rcases b with ⟨_ | _ | _, _⟩ <;> try omega
    norm_num [twoJumpFixedEquiv, incompFlowOrderIndex] at hab
    first | done | norm_num [twoJumpFixedEquiv, incompFlowOrderIndex]

/-- Incompleteness of zero bipartite flow penalty: there exist a strictly well-formed two-job
instance, well-formed cost parameters, and an event order satisfying `HasValidJobPrecedence` and
`HasMonotoneFixedGrid` such that `bipartiteFlowPenalty inst cost ord 5 5 = 0` (via a saturating
valid bipartite flow), yet no feasible continuous-time schedule follows `ord` because plannable
ordering inside `[0, 9/5)` forces sequential execution exceeding `9/5`. -/
theorem exists_zero_bipartiteFlowPenalty_infeasible_order :
    ∃ (inst : GCECSPInstance 2) (cost : StepwiseCostParams 2 2) (ord : EventOrder 2 2),
      IsStrictlyWellFormed inst ∧ IsWellFormedCost inst cost ∧
      HasValidJobPrecedence ord ∧ HasMonotoneFixedGrid inst cost ord ∧
      (∃ f, IsValidBipartiteFlow inst cost ord f ∧
        ∀ j, (∑ q, f j q) = sourceJobCap inst cost ord j) ∧
      bipartiteFlowPenalty inst cost ord 5 5 = 0 ∧
      ¬ ∃ S : ContinuousSchedule 2, IsFeasibleSchedule inst S ∧ FollowsEventOrder cost ord S := by
  have hdeadline : horizonDeadline incompFlowInst = 2 := by
    simp [horizonDeadline_def, Fin.univ_succ, incompFlowInst]
  have hgrid : HasMonotoneFixedGrid incompFlowInst incompFlowCost incompFlowOrder := by
    rw [hasMonotoneFixedGrid_iff_adjacent]; intro q
    rw [fixedHorizonIntervalLeft_def, fixedHorizonIntervalRight_def]
    rcases q with ⟨_ | _ | _ | _, _⟩ <;> try omega
    · dsimp only
      let i₀ : Fin 2 := 0
      have hr : (⟨0 + 1, by omega⟩ : Fin 4) = ⟨i₀.1 + 1, by omega⟩ := rfl
      rw [hr, fixedGridPoint_mk_zero, fixedGridPoint_succ_jump, fixedEventOrder_incompFlow]
      norm_num [i₀, twoJumpFixedEquiv, incompFlowCost]
    · dsimp only
      let i₀ : Fin 2 := 0
      let i₁ : Fin 2 := 1
      have hl : (⟨0 + 1, by omega⟩ : Fin 4) = ⟨i₀.1 + 1, by omega⟩ := rfl
      have hr : (⟨0 + 1 + 1, by omega⟩ : Fin 4) = ⟨i₁.1 + 1, by omega⟩ := rfl
      rw [hl, hr, fixedGridPoint_succ_jump, fixedGridPoint_succ_jump, fixedEventOrder_incompFlow]
      norm_num [i₀, i₁, twoJumpFixedEquiv, incompFlowCost]
    · dsimp only
      let i₁ : Fin 2 := 1
      have hl : (⟨0 + 1 + 1, by omega⟩ : Fin 4) = ⟨i₁.1 + 1, by omega⟩ := rfl
      have hr : (⟨0 + 1 + 1 + 1, by omega⟩ : Fin 4) = ⟨2 * (2 - 1) + 1, by omega⟩ := rfl
      rw [hl, hr, fixedGridPoint_succ_jump, fixedGridPoint_last, fixedEventOrder_incompFlow,
        hdeadline]
      norm_num [i₁, twoJumpFixedEquiv, incompFlowCost]
  have hno_span : ∀ (j : Fin 2) (q : Fin 3), ¬ JobSpansFixedInterval incompFlowOrder j q := by
    intro j q hsp
    rw [jobSpansFixedInterval_def] at hsp
    rcases hsp with ⟨hq0, hq1, _, hc⟩
    have hq_val : q.1 = 1 := by omega
    rw [fixedEventOrder_incompFlow, Fin.lt_def, val_posOf_incompFlowOrder,
      val_posOf_incompFlowOrder] at hc
    rcases j with ⟨_ | _ | _, _⟩ <;> try omega
    all_goals norm_num [hq_val, twoJumpFixedEquiv, incompFlowOrderIndex] at hc
  have hmand0 : ∀ j q, mandatoryLowerEnergy incompFlowInst incompFlowCost incompFlowOrder j q = 0 :=
    fun j q ↦ by
      rw [mandatoryLowerEnergy_def]
      simp [hno_span j q]
  have hraw_j : ∀ j, rawSourceJobCap incompFlowInst incompFlowCost incompFlowOrder j = 15 :=
    fun j ↦ by
      rw [rawSourceJobCap_def]
      simp [hmand0]
      norm_num [incompFlowInst]
  have hsrc_j : ∀ j, sourceJobCap incompFlowInst incompFlowCost incompFlowOrder j = 15 :=
    fun j ↦ by rw [sourceJobCap_def, hraw_j j]; norm_num
  have hdur0 : fixedHorizonIntervalDuration incompFlowInst incompFlowCost incompFlowOrder 0 =
      9 / 5 := by
    rw [fixedHorizonIntervalDuration_def, fixedHorizonIntervalRight_def,
      fixedHorizonIntervalLeft_def]
    let i₀ : Fin 2 := 0
    have hl : (⟨(0 : Fin 3).1, by omega⟩ : Fin 4) = ⟨0, by omega⟩ := rfl
    have hr : (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 4) = ⟨i₀.1 + 1, by omega⟩ := rfl
    rw [hl, hr, fixedGridPoint_mk_zero, fixedGridPoint_succ_jump, fixedEventOrder_incompFlow]
    norm_num [i₀, twoJumpFixedEquiv, incompFlowCost]
  have hraw_q : ∀ q : Fin 3,
      0 ≤ rawIntervalSinkCap incompFlowInst incompFlowCost incompFlowOrder q := fun q ↦ by
    rw [rawIntervalSinkCap_def]
    simp only [hmand0, Finset.sum_const_zero, sub_zero]
    exact mul_nonneg (hgrid.duration_nonneg q) (by norm_num [incompFlowInst])
  let f : Fin 2 → Fin 3 → ℝ := fun _ q ↦ if q.1 = 0 then 15 else 0
  have hf : IsValidBipartiteFlow incompFlowInst incompFlowCost incompFlowOrder f := by
    rw [isValidBipartiteFlow_iff]
    refine ⟨fun _ q ↦ by dsimp only [f]; split_ifs <;> norm_num, fun j q ↦ ?_,
      fun j ↦ by rw [Fin.sum_univ_three, hsrc_j j]; norm_num [f], fun q ↦ ?_⟩
    · rcases q with ⟨_ | _ | _ | _, hq⟩ <;> try omega
      · change f j 0 ≤ jobIntervalCap incompFlowInst incompFlowCost incompFlowOrder j 0
        have hov : JobOverlapsFixedInterval incompFlowOrder j 0 := by
          rw [jobOverlapsFixedInterval_def]
          refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (by decide)⟩
          rw [fixedEventOrder_incompFlow, Fin.lt_def, val_posOf_incompFlowOrder,
            val_posOf_incompFlowOrder]
          rcases j with ⟨_ | _ | _, _⟩ <;> try omega
          all_goals norm_num [twoJumpFixedEquiv, incompFlowOrderIndex]
        rw [jobIntervalCap_def]
        simp only [hno_span j 0, hov, ↓reduceIte, hdur0]
        rcases j with ⟨_ | _ | _, _⟩ <;> try omega
        all_goals norm_num [f, incompFlowInst]
      · refine (by norm_num [f] : f j ⟨1, hq⟩ ≤ 0).trans ?_
        rw [jobIntervalCap_def]
        split_ifs
        · exact mul_nonneg (hgrid.duration_nonneg _) (by norm_num [incompFlowInst])
        · exact mul_nonneg (hgrid.duration_nonneg _) (by norm_num [incompFlowInst])
        · exact le_rfl
      · refine (by norm_num [f] : f j ⟨2, hq⟩ ≤ 0).trans ?_
        rw [jobIntervalCap_def]
        split_ifs
        · exact mul_nonneg (hgrid.duration_nonneg _) (by norm_num [incompFlowInst])
        · exact mul_nonneg (hgrid.duration_nonneg _) (by norm_num [incompFlowInst])
        · exact le_rfl
    · rw [Fin.sum_univ_two, intervalSinkCap_def]
      rcases q with ⟨_ | _ | _ | _, hq⟩ <;> try omega
      · change f 0 0 + f 1 0 ≤
          max 0 (rawIntervalSinkCap incompFlowInst incompFlowCost incompFlowOrder 0)
        refine le_trans ?_ (le_max_right 0 _)
        rw [rawIntervalSinkCap_def, hdur0]
        simp only [hmand0, Finset.sum_const_zero, sub_zero]
        norm_num [f, incompFlowInst]
      · simp [f]
      · simp [f]
  have hsat : ∀ j, (∑ q, f j q) = sourceJobCap incompFlowInst incompFlowCost incompFlowOrder j :=
    fun j ↦ by rw [Fin.sum_univ_three, hsrc_j j]; norm_num [f]
  refine ⟨incompFlowInst, incompFlowCost, incompFlowOrder, ?_, ?_, ?_, hgrid, ⟨f, hf, hsat⟩,
    ?_, ?_⟩
  · rw [isStrictlyWellFormed_iff]
    refine ⟨by norm_num [incompFlowInst], fun _ ↦ by norm_num [incompFlowInst]⟩
  · rw [isWellFormedCost_iff]
    refine ⟨by omega, fun _ _ ↦ by norm_num [incompFlowCost],
      fun _ a b hab ↦ by rw [Fin.lt_def] at hab; have := a.2; have := b.2; omega,
      fun j _ ↦ by
        rcases j with ⟨_ | _ | _, _⟩ <;> try omega
        all_goals norm_num [incompFlowInst, incompFlowCost]⟩
  · rw [hasValidJobPrecedence_iff]
    intro j
    rw [Fin.lt_def, val_posOf_incompFlowOrder, val_posOf_incompFlowOrder]
    rcases j with ⟨_ | _ | _, _⟩ <;> try omega
    all_goals norm_num [incompFlowOrderIndex]
  · have hjob0 : clampedJobShortage incompFlowInst incompFlowCost incompFlowOrder = 0 := by
      rw [clampedJobShortage_def]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hraw_j j]; norm_num
    have hint0 : clampedIntervalShortage incompFlowInst incompFlowCost incompFlowOrder = 0 := by
      rw [clampedIntervalShortage_def]
      exact Finset.sum_eq_zero fun q _ ↦ max_eq_left (neg_nonpos.mpr (hraw_q q))
    have hfl0 : bipartiteFlowShortage incompFlowInst incompFlowCost incompFlowOrder = 0 := by
      rw [bipartiteFlowShortage_def, maxBipartiteFlow_eq_of_saturating hf hsat, sub_self]
    rw [bipartiteFlowPenalty_def, hfl0, hint0, hjob0]; ring
  · rintro ⟨S, hfeas, hord⟩
    have hord' := followsEventOrder_iff.mp hord
    have hs0 : 0 ≤ S.startTime 0 := by simpa [incompFlowInst] using hfeas.release_le_start 0
    have hd0 : 1 ≤ S.completionTime 0 - S.startTime 0 := by
      simpa [incompFlowInst] using
        hfeas.div_upperRate_le_completion_sub_start (j := 0) (by norm_num [incompFlowInst])
    have hc0s1 : S.completionTime 0 ≤ S.startTime 1 := by
      have hp : posOf incompFlowOrder (.completion 0) < posOf incompFlowOrder (.start 1) := by
        rw [Fin.lt_def, val_posOf_incompFlowOrder, val_posOf_incompFlowOrder]
        norm_num [incompFlowOrderIndex]
      simpa using hord' (.completion 0) (.start 1) hp
    have hd1 : 1 ≤ S.completionTime 1 - S.startTime 1 := by
      simpa [incompFlowInst] using
        hfeas.div_upperRate_le_completion_sub_start (j := 1) (by norm_num [incompFlowInst])
    have hc1j : S.completionTime 1 ≤ 9 / 5 := by
      have hp : posOf incompFlowOrder (.completion 1) < posOf incompFlowOrder (.jump 0 0) := by
        rw [Fin.lt_def, val_posOf_incompFlowOrder, val_posOf_incompFlowOrder]
        norm_num [incompFlowOrderIndex]
      simpa [incompFlowCost] using hord' (.completion 1) (.jump 0 0) hp
    linarith

private noncomputable def overestFlowInst : GCECSPInstance 2 where
  capacity := 15
  energyReq _ := 15
  releaseTime _ := 0
  deadline _ := 4
  lowerRate _ := 10
  upperRate _ := 15

private noncomputable def overestFlowCost : StepwiseCostParams 2 2 where
  jumpPoint j _ := if j.1 = 0 then 6 / 5 else 16 / 5
  weight _ _ := 1

private def overestFlowOrder : EventOrder 2 2 where
  toFun e := match e.1 with
    | 0 => .start 0 | 1 => .start 1 | 2 => .jump 0 0
    | 3 => .jump 1 0 | 4 => .completion 0 | _ => .completion 1
  invFun
    | .start j => if j.1 = 0 then 0 else 1
    | .jump j _ => if j.1 = 0 then 2 else 3
    | .completion j => if j.1 = 0 then 4 else 5
  left_inv e := by
    rcases e with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv ev := by
    rcases ev with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ | ⟨⟨_ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
    all_goals rfl

private def overestFlowOrderIndex : Event 2 2 → ℕ
  | .start j => if j.1 = 0 then 0 else 1
  | .jump j _ => if j.1 = 0 then 2 else 3
  | .completion j => if j.1 = 0 then 4 else 5

private lemma val_posOf_overestFlowOrder (ev : Event 2 2) :
    (posOf overestFlowOrder ev).1 = overestFlowOrderIndex ev := by
  rw [posOf_def]
  rcases ev with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ | ⟨⟨_ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
  all_goals rfl

private lemma fixedEventOrder_overestFlow :
    fixedEventOrder overestFlowOrder = twoJumpFixedEquiv := by
  refine (fixedEventOrder_unique overestFlowOrder twoJumpFixedEquiv fun a b hab ↦ ?_).symm
  dsimp only
  rw [Fin.lt_def, val_posOf_overestFlowOrder, val_posOf_overestFlowOrder]
  rw [Fin.lt_def] at hab
  have ha' := a.2
  have hb' := b.2
  norm_num at ha' hb'
  rcases a with ⟨_ | _ | _, _⟩ <;> try omega
  all_goals
    rcases b with ⟨_ | _ | _, _⟩ <;> try omega
    norm_num [twoJumpFixedEquiv, overestFlowOrderIndex] at hab
    first | done | norm_num [twoJumpFixedEquiv, overestFlowOrderIndex]

private def overestPlannableEquiv : Fin (2 * 2) ≃ PlannableEvent 2 where
  toFun a := match a.1 with
    | 0 => .start 0 | 1 => .start 1 | 2 => .completion 0 | _ => .completion 1
  invFun
    | .start j => if j.1 = 0 then 0 else 1
    | .completion j => if j.1 = 0 then 2 else 3
  left_inv a := by
    rcases a with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv u := by
    rcases u with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;> try omega
    all_goals rfl

private lemma plannableOrder_overestFlow :
    plannableOrder overestFlowOrder = overestPlannableEquiv := by
  refine (plannableOrder_unique overestFlowOrder overestPlannableEquiv fun a b hab ↦ ?_).symm
  dsimp only
  rw [Fin.lt_def, val_posOf_overestFlowOrder, val_posOf_overestFlowOrder]
  rw [Fin.lt_def] at hab
  rcases a with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
  all_goals
    rcases b with ⟨_ | _ | _ | _ | _, _⟩ <;> dsimp only at hab <;> try omega
    all_goals norm_num [overestPlannableEquiv, Event.ofPlannable_start,
      Event.ofPlannable_completion, overestFlowOrderIndex]

private noncomputable def overestSol : SubproblemLPSolution 2 2 where
  t
    | .start _ => 6 / 5
    | .jump j _ => if j.1 = 0 then 6 / 5 else 16 / 5
    | .completion _ => 16 / 5
  p _ i := if i = .start 1 then 15 else 0
  sMinus _ i := if i = .start 1 then 5 else 0
  sPlus _ _ := 0
  sCap _ := 0

private lemma isSubproblemLPFeasible_overestSol :
    IsSubproblemLPFeasible overestFlowInst overestFlowCost overestFlowOrder overestSol := by
  rw [isSubproblemLPFeasible_iff]
  refine ⟨?_,
    fun _ ↦ by norm_num [overestSol, overestFlowInst],
    fun _ ↦ by norm_num [overestSol, overestFlowInst],
    fun _ ↦ by
      rw [← Equiv.sum_comp overestPlannableEquiv, Fin.sum_univ_four]
      norm_num [overestPlannableEquiv, overestSol, overestFlowInst],
    fun j r _ ↦ ?_, fun j r _ ↦ ?_, fun r ↦ ?_, fun j i hinact ↦ ?_,
    fun i ↦ by rcases i with _ | _ <;> norm_num [overestSol],
    fun _ _ ↦ rfl,
    fun _ i ↦ by dsimp only [overestSol]; split_ifs <;> norm_num,
    fun _ i ↦ by dsimp only [overestSol]; split_ifs <;> norm_num,
    fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · have hadj : ∀ m : Fin 5,
        overestSol.t (overestFlowOrder ⟨m.1, by omega⟩) ≤
          overestSol.t (overestFlowOrder ⟨m.1 + 1, by omega⟩) := fun m ↦ by
      rcases m with ⟨_ | _ | _ | _ | _ | _, _⟩ <;> try omega
      all_goals norm_num [overestFlowOrder, overestSol]
    have hstep : ∀ (a d : ℕ) (hbd : a + d < 6),
        overestSol.t (overestFlowOrder ⟨a, by omega⟩) ≤
          overestSol.t (overestFlowOrder ⟨a + d, hbd⟩) := by
      intro a d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro hbd; exact (ih (by omega)).trans (hadj ⟨a + d, by omega⟩)
    intro u v huv
    let a := posOf overestFlowOrder u
    let b := posOf overestFlowOrder v
    have hab : a.1 < b.1 := huv
    have hu : u = overestFlowOrder a := by rw [← eventAtPos_def, eventAtPos_posOf]
    have hv : v = overestFlowOrder b := by rw [← eventAtPos_def, eventAtPos_posOf]
    have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin 6) = b := Fin.ext (by dsimp only; omega)
    rw [hu, hv, ← hb_eq]
    exact hstep a.1 (b.1 - a.1) (by omega)
  · rw [plannableOrder_overestFlow]
    rcases j with ⟨_ | _ | _, _⟩ <;> try omega
    all_goals rcases r with ⟨_ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num [overestPlannableEquiv, overestSol, overestFlowInst]
  · rw [plannableOrder_overestFlow]
    rcases j with ⟨_ | _ | _, _⟩ <;> try omega
    all_goals rcases r with ⟨_ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num [overestPlannableEquiv, overestSol, overestFlowInst]
  · rw [plannableOrder_overestFlow, Fin.sum_univ_two]
    rcases r with ⟨_ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num [overestPlannableEquiv, overestSol, overestFlowInst]
  · dsimp only [overestSol]
    split_ifs with hi
    · subst hi
      exfalso
      rw [isActiveEvent_eq_false_iff, Event.ofPlannable_start] at hinact
      apply hinact
      constructor
      · rw [Fin.le_iff_val_le_val, val_posOf_overestFlowOrder, val_posOf_overestFlowOrder]
        rcases j with ⟨_ | _ | _, _⟩ <;> try omega
        all_goals norm_num [overestFlowOrderIndex]
      · rw [Fin.lt_def, val_posOf_overestFlowOrder, val_posOf_overestFlowOrder]
        rcases j with ⟨_ | _ | _, _⟩ <;> try omega
        all_goals norm_num [overestFlowOrderIndex]
    · rfl

/-- Non-lower-bound witness comparing `bipartiteFlowPenalty` against `lpPenalty`: there exist a
strictly well-formed two-job instance, well-formed cost parameters, an event order satisfying
`HasValidJobPrecedence` and `HasMonotoneFixedGrid`, and a feasible subproblem LP solution `sol`
such that `lpPenalty 5 5 sol < bipartiteFlowPenalty inst cost ord 5 5` (`50 < 100`). -/
theorem exists_lpPenalty_lt_bipartiteFlowPenalty :
    ∃ (inst : GCECSPInstance 2) (cost : StepwiseCostParams 2 2) (ord : EventOrder 2 2)
      (sol : SubproblemLPSolution 2 2),
      IsStrictlyWellFormed inst ∧ IsWellFormedCost inst cost ∧
      HasValidJobPrecedence ord ∧ HasMonotoneFixedGrid inst cost ord ∧
      IsSubproblemLPFeasible inst cost ord sol ∧
      lpPenalty 5 5 sol < bipartiteFlowPenalty inst cost ord 5 5 := by
  have hdeadline : horizonDeadline overestFlowInst = 4 := by
    simp [horizonDeadline_def, Fin.univ_succ, overestFlowInst]
  have hgrid : HasMonotoneFixedGrid overestFlowInst overestFlowCost overestFlowOrder := by
    rw [hasMonotoneFixedGrid_iff_adjacent]; intro q
    rw [fixedHorizonIntervalLeft_def, fixedHorizonIntervalRight_def]
    rcases q with ⟨_ | _ | _ | _, _⟩ <;> try omega
    · dsimp only
      let i₀ : Fin 2 := 0
      have hr : (⟨0 + 1, by omega⟩ : Fin 4) = ⟨i₀.1 + 1, by omega⟩ := rfl
      rw [hr, fixedGridPoint_mk_zero, fixedGridPoint_succ_jump, fixedEventOrder_overestFlow]
      norm_num [i₀, twoJumpFixedEquiv, overestFlowCost]
    · dsimp only
      let i₀ : Fin 2 := 0
      let i₁ : Fin 2 := 1
      have hl : (⟨0 + 1, by omega⟩ : Fin 4) = ⟨i₀.1 + 1, by omega⟩ := rfl
      have hr : (⟨0 + 1 + 1, by omega⟩ : Fin 4) = ⟨i₁.1 + 1, by omega⟩ := rfl
      rw [hl, hr, fixedGridPoint_succ_jump, fixedGridPoint_succ_jump, fixedEventOrder_overestFlow]
      norm_num [i₀, i₁, twoJumpFixedEquiv, overestFlowCost]
    · dsimp only
      let i₁ : Fin 2 := 1
      have hl : (⟨0 + 1 + 1, by omega⟩ : Fin 4) = ⟨i₁.1 + 1, by omega⟩ := rfl
      have hr : (⟨0 + 1 + 1 + 1, by omega⟩ : Fin 4) = ⟨2 * (2 - 1) + 1, by omega⟩ := rfl
      rw [hl, hr, fixedGridPoint_succ_jump, fixedGridPoint_last, fixedEventOrder_overestFlow,
        hdeadline]
      norm_num [i₁, twoJumpFixedEquiv, overestFlowCost]
  have hspan1 : ∀ j : Fin 2, JobSpansFixedInterval overestFlowOrder j 1 := fun j ↦ by
    rw [jobSpansFixedInterval_def]
    refine ⟨by decide, by decide, ?_, ?_⟩ <;>
      (rw [fixedEventOrder_overestFlow, Fin.lt_def, val_posOf_overestFlowOrder,
         val_posOf_overestFlowOrder]
       rcases j with ⟨_ | _ | _, _⟩ <;> try omega
       all_goals norm_num [twoJumpFixedEquiv, overestFlowOrderIndex])
  have hno_span0 : ∀ j : Fin 2, ¬ JobSpansFixedInterval overestFlowOrder j 0 := by
    intro _ hsp
    rw [jobSpansFixedInterval_def] at hsp
    exact absurd hsp.1 (by decide)
  have hno_span2 : ∀ j : Fin 2, ¬ JobSpansFixedInterval overestFlowOrder j 2 := by
    intro _ hsp
    rw [jobSpansFixedInterval_def] at hsp
    exact absurd hsp.2.1 (by decide)
  have hdur0 : fixedHorizonIntervalDuration overestFlowInst overestFlowCost overestFlowOrder 0 =
      6 / 5 := by
    rw [fixedHorizonIntervalDuration_def, fixedHorizonIntervalRight_def,
      fixedHorizonIntervalLeft_def]
    let i₀ : Fin 2 := 0
    have hl : (⟨(0 : Fin 3).1, by omega⟩ : Fin 4) = ⟨0, by omega⟩ := rfl
    have hr : (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 4) = ⟨i₀.1 + 1, by omega⟩ := rfl
    rw [hl, hr, fixedGridPoint_mk_zero, fixedGridPoint_succ_jump, fixedEventOrder_overestFlow]
    norm_num [i₀, twoJumpFixedEquiv, overestFlowCost]
  have hdur1 : fixedHorizonIntervalDuration overestFlowInst overestFlowCost overestFlowOrder 1 =
      2 := by
    rw [fixedHorizonIntervalDuration_def, fixedHorizonIntervalRight_def,
      fixedHorizonIntervalLeft_def]
    let i₀ : Fin 2 := 0
    let i₁ : Fin 2 := 1
    have hl : (⟨(1 : Fin 3).1, by omega⟩ : Fin 4) = ⟨i₀.1 + 1, by omega⟩ := rfl
    have hr : (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 4) = ⟨i₁.1 + 1, by omega⟩ := rfl
    rw [hl, hr, fixedGridPoint_succ_jump, fixedGridPoint_succ_jump, fixedEventOrder_overestFlow]
    norm_num [i₀, i₁, twoJumpFixedEquiv, overestFlowCost]
  have hdur2 : fixedHorizonIntervalDuration overestFlowInst overestFlowCost overestFlowOrder 2 =
      4 / 5 := by
    rw [fixedHorizonIntervalDuration_def, fixedHorizonIntervalRight_def,
      fixedHorizonIntervalLeft_def]
    let i₁ : Fin 2 := 1
    have hl : (⟨(2 : Fin 3).1, by omega⟩ : Fin 4) = ⟨i₁.1 + 1, by omega⟩ := rfl
    have hr : (⟨(2 : Fin 3).1 + 1, by omega⟩ : Fin 4) = ⟨2 * (2 - 1) + 1, by omega⟩ := rfl
    rw [hl, hr, fixedGridPoint_succ_jump, fixedGridPoint_last, fixedEventOrder_overestFlow,
      hdeadline]
    norm_num [i₁, twoJumpFixedEquiv, overestFlowCost]
  have hmand : ∀ (j : Fin 2) (q : Fin 3),
      mandatoryLowerEnergy overestFlowInst overestFlowCost overestFlowOrder j q =
        if q.1 = 1 then 20 else 0 := fun j q ↦ by
    rcases q with ⟨_ | _ | _ | _, hq⟩ <;> try omega
    · change mandatoryLowerEnergy overestFlowInst overestFlowCost overestFlowOrder j 0 = _
      rw [mandatoryLowerEnergy_def]
      simp [hno_span0 j]
    · change mandatoryLowerEnergy overestFlowInst overestFlowCost overestFlowOrder j 1 = _
      rw [mandatoryLowerEnergy_def]
      simp only [hspan1 j, ↓reduceIte, hdur1]
      norm_num [overestFlowInst]
    · change mandatoryLowerEnergy overestFlowInst overestFlowCost overestFlowOrder j 2 = _
      rw [mandatoryLowerEnergy_def]
      simp [hno_span2 j]
  have hraw_j : ∀ j : Fin 2,
      rawSourceJobCap overestFlowInst overestFlowCost overestFlowOrder j = -5 := fun j ↦ by
    rw [rawSourceJobCap_def, Fin.sum_univ_three]
    simp only [hmand, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [overestFlowInst]
  have hsrc_j : ∀ j : Fin 2,
      sourceJobCap overestFlowInst overestFlowCost overestFlowOrder j = 0 := fun j ↦ by
    rw [sourceJobCap_def, hraw_j j]; norm_num
  have hflow_pen :
      bipartiteFlowPenalty overestFlowInst overestFlowCost overestFlowOrder 5 5 = 100 := by
    have hf0 : IsValidBipartiteFlow overestFlowInst overestFlowCost overestFlowOrder 0 :=
      isValidBipartiteFlow_zero hgrid (fun _ ↦ by norm_num [overestFlowInst])
        (fun _ ↦ by norm_num [overestFlowInst])
    have hsat0 : ∀ j, (∑ q : Fin 3, (0 : Fin 2 → Fin 3 → ℝ) j q) =
        sourceJobCap overestFlowInst overestFlowCost overestFlowOrder j :=
      fun j ↦ by simp [hsrc_j j]
    have hfl0 : bipartiteFlowShortage overestFlowInst overestFlowCost overestFlowOrder = 0 := by
      rw [bipartiteFlowShortage_def, maxBipartiteFlow_eq_of_saturating hf0 hsat0, sub_self]
    have hjob_sh : clampedJobShortage overestFlowInst overestFlowCost overestFlowOrder = 10 := by
      rw [clampedJobShortage_def, Fin.sum_univ_two, hraw_j 0, hraw_j 1]; norm_num
    have hint_sh :
        clampedIntervalShortage overestFlowInst overestFlowCost overestFlowOrder = 10 := by
      rw [clampedIntervalShortage_def, Fin.sum_univ_three, rawIntervalSinkCap_def,
        rawIntervalSinkCap_def, rawIntervalSinkCap_def, hdur0, hdur1, hdur2]
      simp only [Fin.sum_univ_two, hmand, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num [overestFlowInst]
    rw [bipartiteFlowPenalty_def, hfl0, hint_sh, hjob_sh]; norm_num
  have hlp_pen : lpPenalty 5 5 overestSol = 50 := by
    rw [lpPenalty_def, ← Equiv.sum_comp overestPlannableEquiv, Fin.sum_univ_four]
    simp only [Fin.sum_univ_two]
    norm_num [overestPlannableEquiv, overestSol]
  refine ⟨overestFlowInst, overestFlowCost, overestFlowOrder, overestSol,
    ?_, ?_, ?_, hgrid, isSubproblemLPFeasible_overestSol, ?_⟩
  · rw [isStrictlyWellFormed_iff]
    refine ⟨by norm_num [overestFlowInst], fun _ ↦ by norm_num [overestFlowInst]⟩
  · rw [isWellFormedCost_iff]
    refine ⟨by omega, fun _ _ ↦ by norm_num [overestFlowCost],
      fun _ a b hab ↦ by rw [Fin.lt_def] at hab; have := a.2; have := b.2; omega,
      fun j _ ↦ by
        rcases j with ⟨_ | _ | _, _⟩ <;> try omega
        all_goals norm_num [overestFlowInst, overestFlowCost]⟩
  · rw [hasValidJobPrecedence_iff]
    intro j
    rw [Fin.lt_def, val_posOf_overestFlowOrder, val_posOf_overestFlowOrder]
    rcases j with ⟨_ | _ | _, _⟩ <;> try omega
    all_goals norm_num [overestFlowOrderIndex]
  · rw [hlp_pen, hflow_pen]; norm_num

end Papers.arxiv_2403_03039
