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

public import Papers.arxiv_2403_03039.SubproblemLP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear-Time Penalty Lower Bounds for the GCECSP Subproblem

This module formalizes the three linear-time penalty lower bounds (including the prefix-shortage
scan algorithm), their unconditional soundness for the fixed-order subproblem LP, the
standing-assumption counterexample showing that omitting the outside-window zero-consumption
constraints breaks the capacity-shortage bound, and a strictly well-formed incompleteness witness
for the General Continuous Energy-Constrained Scheduling Problem (GCECSP) from Brouwer, van den
Akker, and Hoogeveen (`arXiv:2403.03039v1`) under standard Lean axioms.

## Main declarations

- `prevFixedTime`, `nextFixedTime`, `simpleLowerRateBound`, `simpleUpperRateBound`: adjacent
  fixed-time event lookup functions and per-job rate-violation lower bounds.
- `algo1Step`, `algo1State`, `algo1CapacityShortage`, `algo1CapacityPenalty`,
  `algo1CapacityShortage_eq_sup`: imperative scan for resource-capacity shortage and its closed-form
  prefix-excess characterization.
- `combinedSimpleLowerBound`, `simpleLowerRateBound_le_sum_sMinus`,
  `simpleUpperRateBound_le_sum_sPlus`, `algo1CapacityShortage_le_sum_sCap`,
  `algo1CapacityPenalty_le`, `combinedSimpleLowerBound_le_lpPenalty`, `simpleBounds_nonneg`,
  `combinedSimpleLowerBound_figure1_eq_zero`: unconditional soundness of the linear-time lower
  bounds for `IsSubproblemLPFeasible`.
- `IsUnconstrainedWindowLPFeasible`, `exists_unconstrainedWindowLP_lt_simpleBounds`: unconstrained
  outside-window LP variant and strictly well-formed counterexample undercutting the simple bounds.
- `exists_zero_combinedSimpleLowerBound_infeasible_order`: strictly well-formed two-job event
  order where all simple lower bounds vanish despite continuous-time infeasibility and strictly
  positive LP penalty.

## Source correspondence

- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-eval-order}` (simple
  $O(n)$ lower bounds and Algorithm 1): `prevFixedTime`, `nextFixedTime`, `simpleLowerRateBound`,
  `simpleUpperRateBound`, `algo1Step`, `algo1CapacityShortage`, `algo1CapacityPenalty`,
  `algo1CapacityShortage_eq_sup`, and `combinedSimpleLowerBound_le_lpPenalty`.
- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-results}`
  (incompleteness of simple lower bounds on candidate orders):
  `exists_zero_combinedSimpleLowerBound_infeasible_order`.

## Formalization Notes

In `arXiv:2403.03039v1`, the displayed fixed-order subproblem LP in
`\label{sec:gcecsp-sub-eval-order}` fixes the MILP variables from `\label{sec:gcecsp-sub-model}`
without carrying Equations `\eqref{eq:zero-finish}` and `\eqref{eq:zero-start}` into the displayed
LP constraints. Allowing positive outside-window consumption $p_{j,i} > 0$ absorbed by $s^+_{j,i}$
invalidates the capacity-shortage bound of Algorithm 1 and the combined simple lower bound
(`exists_unconstrainedWindowLP_lt_simpleBounds`). `IsSubproblemLPFeasible` includes zero
outside-window consumption from `\label{sec:gcecsp-sub-model}`, restoring soundness of Algorithm 1
and all combined simple lower bounds (`combinedSimpleLowerBound_le_lpPenalty`).
-/

public section

namespace Papers.arxiv_2403_03039

/-! ### Linear-Time Penalty Lower Bounds and Prefix-Shortage Scan -/

/-- Time of the closest fixed-time jump event strictly preceding `ev` in `ord`, or `defaultLo` if
no fixed-time event precedes `ev`. -/
def prevFixedTime {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (defaultLo : ℝ) (ev : Event n k) : ℝ :=
  (List.finRange (2 * n + n * (k - 1))).foldl (fun acc e ↦
    if e < posOf ord ev then
      match eventAtPos ord e with
      | .jump j' m' => cost.jumpPoint j' m'
      | _ => acc
    else acc) defaultLo

theorem prevFixedTime_def {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (defaultLo : ℝ) (ev : Event n k) :
    prevFixedTime cost ord defaultLo ev =
      (List.finRange (2 * n + n * (k - 1))).foldl (fun acc e ↦
        if e < posOf ord ev then
          match eventAtPos ord e with
          | .jump j' m' => cost.jumpPoint j' m'
          | _ => acc
        else acc) defaultLo := by rfl

/-- Time of the closest fixed-time jump event strictly following `ev` in `ord`, or `defaultHi` if
no fixed-time event follows `ev`. -/
def nextFixedTime {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (defaultHi : ℝ) (ev : Event n k) : ℝ :=
  (List.finRange (2 * n + n * (k - 1))).foldr (fun e acc ↦
    if posOf ord ev < e then
      match eventAtPos ord e with
      | .jump j' m' => cost.jumpPoint j' m'
      | _ => acc
    else acc) defaultHi

theorem nextFixedTime_def {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (defaultHi : ℝ) (ev : Event n k) :
    nextFixedTime cost ord defaultHi ev =
      (List.finRange (2 * n + n * (k - 1))).foldr (fun e acc ↦
        if posOf ord ev < e then
          match eventAtPos ord e with
          | .jump j' m' => cost.jumpPoint j' m'
          | _ => acc
        else acc) defaultHi := by rfl

private lemma foldl_le_of_step {α : Type*} (f : ℝ → α → ℝ) {B : ℝ}
    (hstep : ∀ acc x, acc ≤ B → f acc x ≤ B) :
    ∀ (l : List α) {init : ℝ}, init ≤ B → l.foldl f init ≤ B
  | [], _, hinit => hinit
  | x :: xs, _, hinit => foldl_le_of_step f hstep xs (hstep _ x hinit)

private lemma le_foldr_of_step {α : Type*} (f : α → ℝ → ℝ) {B : ℝ}
    (hstep : ∀ x acc, B ≤ acc → B ≤ f x acc) :
    ∀ (l : List α) {init : ℝ}, B ≤ init → B ≤ l.foldr f init
  | [], _, hinit => hinit
  | x :: xs, _, hinit => hstep x _ (le_foldr_of_step f hstep xs hinit)

/-- Under `IsSubproblemLPFeasible`, `prevFixedTime cost ord defaultLo ev ≤ sol.t ev` whenever
`defaultLo ≤ sol.t ev`. -/
theorem IsSubproblemLPFeasible.prevFixedTime_le {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) {defaultLo : ℝ} {ev : Event n k}
    (hlo : defaultLo ≤ sol.t ev) : prevFixedTime cost ord defaultLo ev ≤ sol.t ev := by
  rw [prevFixedTime_def]
  refine foldl_le_of_step _ (fun acc e hacc ↦ ?_) _ hlo
  split_ifs with hlt
  · cases hev : eventAtPos ord e with
    | start _ => exact hacc
    | completion _ => exact hacc
    | jump j' m' =>
      dsimp only
      have hpos : posOf ord (.jump j' m') < posOf ord ev := by rwa [← hev, posOf_eventAtPos]
      rw [← hsol.t_jump_eq j' m']
      exact hsol.t_le_of_posOf_lt hpos
  · exact hacc

/-- Under `IsSubproblemLPFeasible`, `sol.t ev ≤ nextFixedTime cost ord defaultHi ev` whenever
`sol.t ev ≤ defaultHi`. -/
theorem IsSubproblemLPFeasible.le_nextFixedTime {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) {defaultHi : ℝ} {ev : Event n k}
    (hhi : sol.t ev ≤ defaultHi) : sol.t ev ≤ nextFixedTime cost ord defaultHi ev := by
  rw [nextFixedTime_def]
  refine le_foldr_of_step _ (fun e acc hacc ↦ ?_) _ hhi
  split_ifs with hlt
  · cases hev : eventAtPos ord e with
    | start _ => exact hacc
    | completion _ => exact hacc
    | jump j' m' =>
      dsimp only
      have hpos : posOf ord ev < posOf ord (.jump j' m') := by rwa [← hev, posOf_eventAtPos]
      rw [← hsol.t_jump_eq j' m']
      exact hsol.t_le_of_posOf_lt hpos
  · exact hacc

/-- Preceding fixed-time lower bound `prevFixedTime cost ord 0 (.start j) ≤ sol.t (.start j)`. -/
theorem IsSubproblemLPFeasible.prevFixedTime_start_le {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) :
    prevFixedTime cost ord 0 (.start j) ≤ sol.t (.start j) :=
  hsol.prevFixedTime_le (by simpa using hsol.t_ofPlannable_nonneg (.start j))

/-- Preceding fixed-time lower bound
`prevFixedTime cost ord 0 (.completion j) ≤ sol.t (.completion j)`. -/
theorem IsSubproblemLPFeasible.prevFixedTime_completion_le {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) :
    prevFixedTime cost ord 0 (.completion j) ≤ sol.t (.completion j) :=
  hsol.prevFixedTime_le (by simpa using hsol.t_ofPlannable_nonneg (.completion j))

/-- Following fixed-time upper bound
`sol.t (.start j) ≤ nextFixedTime cost ord (inst.deadline j) (.start j)` under
`HasValidJobPrecedence ord`. -/
theorem IsSubproblemLPFeasible.t_start_le_nextFixedTime {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) (hprec : HasValidJobPrecedence ord)
    (j : Fin n) :
    sol.t (.start j) ≤ nextFixedTime cost ord (inst.deadline j) (.start j) :=
  hsol.le_nextFixedTime
    ((hsol.t_le_of_posOf_lt (hasValidJobPrecedence_iff.mp hprec j)).trans
      (hsol.t_completion_le_deadline j))

/-- Following fixed-time upper bound
`sol.t (.completion j) ≤ nextFixedTime cost ord (inst.deadline j) (.completion j)`. -/
theorem IsSubproblemLPFeasible.t_completion_le_nextFixedTime {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) :
    sol.t (.completion j) ≤ nextFixedTime cost ord (inst.deadline j) (.completion j) :=
  hsol.le_nextFixedTime (hsol.t_completion_le_deadline j)

/-- Linear-time lower bound on total lower-rate violation `∑_j ∑_i s^-_{j, i}` derived from the
minimum processing duration between `nextFixedTime` of `.start j` and `prevFixedTime` of
`.completion j`. -/
noncomputable def simpleLowerRateBound {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) : ℝ :=
  ∑ j : Fin n, max 0
    ((prevFixedTime cost ord 0 (.completion j) -
      nextFixedTime cost ord (inst.deadline j) (.start j)) * inst.lowerRate j - inst.energyReq j)

theorem simpleLowerRateBound_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    simpleLowerRateBound inst cost ord = ∑ j : Fin n, max 0
      ((prevFixedTime cost ord 0 (.completion j) -
        nextFixedTime cost ord (inst.deadline j) (.start j)) *
        inst.lowerRate j - inst.energyReq j) := by rfl

/-- Linear-time lower bound on total upper-rate violation `∑_j ∑_i s^+_{j, i}` derived from the
maximum processing duration between `prevFixedTime` of `.start j` and `nextFixedTime` of
`.completion j`. -/
noncomputable def simpleUpperRateBound {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) : ℝ :=
  ∑ j : Fin n, max 0
    (inst.energyReq j -
      (nextFixedTime cost ord (inst.deadline j) (.completion j) -
        prevFixedTime cost ord 0 (.start j)) * inst.upperRate j)

theorem simpleUpperRateBound_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    simpleUpperRateBound inst cost ord = ∑ j : Fin n, max 0
      (inst.energyReq j -
        (nextFixedTime cost ord (inst.deadline j) (.completion j) -
          prevFixedTime cost ord 0 (.start j)) * inst.upperRate j) := by rfl

/-- Single-event transition `(eTotal, eShortage) ↦ (eTotal', eShortage')` of the imperative
resource-capacity shortage scan over `ord`. -/
noncomputable def algo1Step {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (st : ℝ × ℝ) (e : Fin (2 * n + n * (k - 1))) : ℝ × ℝ :=
  match eventAtPos ord e with
  | .start _ => st
  | .completion j => (st.1 + inst.energyReq j, st.2)
  | .jump j m =>
      (min st.1 (cost.jumpPoint j m * inst.capacity),
        st.2 + max 0 (st.1 - cost.jumpPoint j m * inst.capacity))

theorem algo1Step_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (st : ℝ × ℝ) (e : Fin (2 * n + n * (k - 1))) :
    algo1Step inst cost ord st e =
      match eventAtPos ord e with
      | .start _ => st
      | .completion j => (st.1 + inst.energyReq j, st.2)
      | .jump j m =>
          (min st.1 (cost.jumpPoint j m * inst.capacity),
            st.2 + max 0 (st.1 - cost.jumpPoint j m * inst.capacity)) := by rfl

/-- State `(eTotal, eShortage)` after scanning the first `d` positions of `ord`. -/
noncomputable def algo1State {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (d : ℕ) : ℝ × ℝ :=
  ((List.finRange (2 * n + n * (k - 1))).take d).foldl (algo1Step inst cost ord) (0, 0)

theorem algo1State_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (d : ℕ) :
    algo1State inst cost ord d =
      ((List.finRange (2 * n + n * (k - 1))).take d).foldl (algo1Step inst cost ord) (0, 0) := by
  rfl

/-- Total resource-capacity shortage `E_shortage` accumulated across the entire event order
`ord`. -/
noncomputable def algo1CapacityShortage {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) : ℝ :=
  ((List.finRange (2 * n + n * (k - 1))).foldl (algo1Step inst cost ord) (0, 0)).2

theorem algo1CapacityShortage_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    algo1CapacityShortage inst cost ord =
      ((List.finRange (2 * n + n * (k - 1))).foldl (algo1Step inst cost ord) (0, 0)).2 := by rfl

/-- Weighted capacity penalty estimate `E_shortage * L^R` returned by the capacity scan. -/
noncomputable def algo1CapacityPenalty {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (LR : ℝ) : ℝ :=
  algo1CapacityShortage inst cost ord * LR

theorem algo1CapacityPenalty_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (LR : ℝ) :
    algo1CapacityPenalty inst cost ord LR = algo1CapacityShortage inst cost ord * LR := by rfl

/-- Weighted combination of all three linear-time lower bounds on `lpPenalty LR LB sol`. -/
noncomputable def combinedSimpleLowerBound {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (LR LB : ℝ) : ℝ :=
  algo1CapacityPenalty inst cost ord LR +
    LB * (simpleLowerRateBound inst cost ord + simpleUpperRateBound inst cost ord)

theorem combinedSimpleLowerBound_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (LR LB : ℝ) :
    combinedSimpleLowerBound inst cost ord LR LB =
      algo1CapacityPenalty inst cost ord LR +
        LB * (simpleLowerRateBound inst cost ord + simpleUpperRateBound inst cost ord) := by rfl

/-- Cumulative energy requirement of all jobs whose completion event precedes `ev` in `ord`. -/
noncomputable def completedEnergyBefore {n k : ℕ} (inst : GCECSPInstance n)
    (ord : EventOrder n k) (ev : Event n k) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ posOf ord (.completion j) < posOf ord ev),
    inst.energyReq j

theorem completedEnergyBefore_def {n k : ℕ} (inst : GCECSPInstance n)
    (ord : EventOrder n k) (ev : Event n k) :
    completedEnergyBefore inst ord ev =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ posOf ord (.completion j) < posOf ord ev),
        inst.energyReq j := by rfl

/-- Prefix energy excess above cumulative capacity `K_{j'}^{m'} * P` at fixed-time event
`.jump j' m'`. -/
noncomputable def fixedJumpShortage {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (j' : Fin n) (m' : Fin (k - 1)) : ℝ :=
  completedEnergyBefore inst ord (.jump j' m') - cost.jumpPoint j' m' * inst.capacity

theorem fixedJumpShortage_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (j' : Fin n) (m' : Fin (k - 1)) :
    fixedJumpShortage inst cost ord j' m' =
      completedEnergyBefore inst ord (.jump j' m') - cost.jumpPoint j' m' * inst.capacity := by rfl

private lemma algo1_prefix_invariant {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    ∀ d : ℕ, d ≤ 2 * n + n * (k - 1) →
      (algo1State inst cost ord d).1 + (algo1State inst cost ord d).2 =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (posOf ord (.completion j)).1 < d),
          inst.energyReq j) ∧
      (algo1State inst cost ord d).2 =
        (Finset.univ.filter (fun p : Fin n × Fin (k - 1) ↦
          (posOf ord (.jump p.1 p.2)).1 < d)).fold max 0
          (fun p ↦ fixedJumpShortage inst cost ord p.1 p.2)
  | 0, _ => by simp [algo1State_def]
  | d + 1, hd => by
    rcases algo1_prefix_invariant inst cost ord d (by omega) with ⟨hsum, hshort⟩
    have htake : (List.finRange (2 * n + n * (k - 1))).take (d + 1) =
        (List.finRange (2 * n + n * (k - 1))).take d ++ [⟨d, hd⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem
        (by simp only [List.length_finRange]; exact hd), Option.toList_some]; simp
    have hst : algo1State inst cost ord (d + 1) =
        algo1Step inst cost ord (algo1State inst cost ord d) ⟨d, hd⟩ := by
      rw [algo1State_def, htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← algo1State_def]
    let e : Fin (2 * n + n * (k - 1)) := ⟨d, hd⟩
    have hcomp_eq : ∀ (hnot : ∀ j, eventAtPos ord e ≠ .completion j),
        Finset.univ.filter (fun j : Fin n ↦ (posOf ord (.completion j)).1 < d + 1) =
          Finset.univ.filter (fun j : Fin n ↦ (posOf ord (.completion j)).1 < d) := by
      intro hnot; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim id fun heq ↦ ?_, Nat.lt_succ_of_lt⟩
      have he_eq : posOf ord (.completion j) = e := Fin.ext heq
      have hne := hnot j
      rw [← he_eq, eventAtPos_posOf] at hne
      exact absurd rfl hne
    have hjump_eq : ∀ (hnot : ∀ j' m', eventAtPos ord e ≠ .jump j' m'),
        Finset.univ.filter (fun p : Fin n × Fin (k - 1) ↦ (posOf ord (.jump p.1 p.2)).1 < d + 1) =
          Finset.univ.filter (fun p : Fin n × Fin (k - 1) ↦ (posOf ord (.jump p.1 p.2)).1 < d) := by
      intro hnot; ext ⟨j', m'⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim id fun heq ↦ ?_, Nat.lt_succ_of_lt⟩
      have he_eq : posOf ord (.jump j' m') = e := Fin.ext heq
      have hne := hnot j' m'
      rw [← he_eq, eventAtPos_posOf] at hne
      exact absurd rfl hne
    rw [hst, algo1Step_def]
    cases hev : eventAtPos ord e with
    | start _ =>
      rw [hcomp_eq (fun _ hc ↦ by rw [hev] at hc; cases hc),
        hjump_eq (fun _ _ hj ↦ by rw [hev] at hj; cases hj)]
      exact ⟨hsum, hshort⟩
    | completion j₀ =>
      have hj_pos : posOf ord (.completion j₀) = e := by rw [← hev, posOf_eventAtPos]
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ (posOf ord (.completion j)).1 < d + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin n ↦ (posOf ord (.completion j)).1 < d)) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim Or.inr fun heq ↦ Or.inl
          (Event.completion.inj (posOf_inj.mp (Fin.ext (by rw [heq, hj_pos])))), ?_⟩
        rintro (hjeq | h)
        · subst hjeq; rw [hj_pos]; exact Nat.lt_succ_self d
        · exact Nat.lt_succ_of_lt h
      have hnot_mem : j₀ ∉ Finset.univ.filter
          (fun j : Fin n ↦ (posOf ord (.completion j)).1 < d) := by simp [hj_pos, e]
      rw [hfilt, Finset.sum_insert hnot_mem, hjump_eq (fun _ _ hj ↦ by rw [hev] at hj; cases hj)]
      exact ⟨by dsimp only; linarith, hshort⟩
    | jump j' m' =>
      have hj_pos : posOf ord (.jump j' m') = e := by rw [← hev, posOf_eventAtPos]
      rw [hcomp_eq (fun _ hc ↦ by rw [hev] at hc; cases hc)]
      have hmin_max : ∀ a cap : ℝ,
          min a cap + ((algo1State inst cost ord d).2 + max 0 (a - cap)) =
          a + (algo1State inst cost ord d).2 := fun a cap ↦ by
        rcases le_total a cap with hle | hge
        · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle)]; ring
        · rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]; ring
      refine ⟨by dsimp only; rw [hmin_max]; exact hsum, ?_⟩
      have hfilt : Finset.univ.filter
          (fun p : Fin n × Fin (k - 1) ↦ (posOf ord (.jump p.1 p.2)).1 < d + 1) =
          insert (j', m') (Finset.univ.filter
            (fun p : Fin n × Fin (k - 1) ↦ (posOf ord (.jump p.1 p.2)).1 < d)) := by
        ext ⟨j₁, m₁⟩
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        refine ⟨fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim Or.inr fun heq ↦ Or.inl
          (Event.jump.inj (posOf_inj.mp (Fin.ext (by rw [heq, hj_pos])))), ?_⟩
        rintro (⟨hj₁, hm₁⟩ | h)
        · subst hj₁; subst hm₁; rw [hj_pos]; exact Nat.lt_succ_self d
        · exact Nat.lt_succ_of_lt h
      have hnot_mem : (j', m') ∉ Finset.univ.filter
          (fun p : Fin n × Fin (k - 1) ↦ (posOf ord (.jump p.1 p.2)).1 < d) := by simp [hj_pos, e]
      rw [hfilt, Finset.fold_insert hnot_mem, ← hshort]; dsimp only
      have hce : completedEnergyBefore inst ord (.jump j' m') =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (posOf ord (.completion j)).1 < d),
            inst.energyReq j := by
        rw [completedEnergyBefore_def]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj_pos]; rfl
      have hst1 : (algo1State inst cost ord d).1 =
          completedEnergyBefore inst ord (.jump j' m') - (algo1State inst cost ord d).2 := by
        linarith [hsum, hce]
      rw [hst1, fixedJumpShortage_def]
      have hsub_eq : completedEnergyBefore inst ord (.jump j' m') -
          (algo1State inst cost ord d).2 - cost.jumpPoint j' m' * inst.capacity =
          (completedEnergyBefore inst ord (.jump j' m') -
            cost.jumpPoint j' m' * inst.capacity) - (algo1State inst cost ord d).2 := by ring
      rw [hsub_eq]
      set b := (algo1State inst cost ord d).2
      set delta := completedEnergyBefore inst ord (.jump j' m') -
        cost.jumpPoint j' m' * inst.capacity
      rcases le_total b delta with hbd | hdb
      · rw [max_eq_right (sub_nonneg.mpr hbd), max_eq_left hbd]; ring
      · rw [max_eq_left (sub_nonpos.mpr hdb), max_eq_right hdb, add_zero]

/-- Closed-form prefix-maximum identity: `algo1CapacityShortage inst cost ord` equals the maximum
of `0` and `fixedJumpShortage inst cost ord j' m'` over all fixed-time events `.jump j' m'`. -/
theorem algo1CapacityShortage_eq_sup {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    algo1CapacityShortage inst cost ord =
      (Finset.univ : Finset (Fin n × Fin (k - 1))).fold max 0
        (fun p ↦ fixedJumpShortage inst cost ord p.1 p.2) := by
  have hinv := (algo1_prefix_invariant inst cost ord (2 * n + n * (k - 1)) le_rfl).2
  have htake : (List.finRange (2 * n + n * (k - 1))).take (2 * n + n * (k - 1)) =
      List.finRange (2 * n + n * (k - 1)) := by simp
  rw [algo1State_def, htake, ← algo1CapacityShortage_def] at hinv
  have hall : Finset.univ.filter
      (fun p : Fin n × Fin (k - 1) ↦ (posOf ord (.jump p.1 p.2)).1 < 2 * n + n * (k - 1)) =
      Finset.univ := by ext p; simp
  rw [hinv, hall]

private lemma sum_sub_plannable_Ico {n k : ℕ} (ord : EventOrder n k)
    (sol : SubproblemLPSolution n k) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < 2 * n) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n - 1) ↦ lo ≤ r.1 ∧ r.1 < hi),
      (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
        sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)))) =
      sol.t (.ofPlannable (plannableOrder ord ⟨hi, hhi⟩)) -
        sol.t (.ofPlannable (plannableOrder ord ⟨lo, by omega⟩)) := by
  let u : ℕ → ℝ := fun x ↦
    if hx : x < 2 * n then sol.t (.ofPlannable (plannableOrder ord ⟨x, hx⟩)) else 0
  have hbij : (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n - 1) ↦ lo ≤ r.1 ∧ r.1 < hi),
      (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
        sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)))) =
      ∑ x ∈ Finset.Ico lo hi, (u (x + 1) - u x) := by
    refine Finset.sum_bij (fun r _ ↦ r.1)
      (fun r hr ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ?_) (fun r _ ↦ ?_)
    · rcases Finset.mem_Ico.mp hx with ⟨hx₁, hx₂⟩
      have hlt : x < 2 * n - 1 := by omega
      exact ⟨⟨x, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hx₁, hx₂⟩⟩, rfl⟩
    · have h1 : r.1 < 2 * n := by omega
      have h2 : r.1 + 1 < 2 * n := by omega
      dsimp only [u]; simp only [h1, h2, ↓reduceDIte]
  rw [hbij, Finset.sum_Ico_sub u hlo]
  have hlo2n : lo < 2 * n := by omega
  dsimp only [u]; simp only [hlo2n, hhi, ↓reduceDIte]

private lemma sum_active_durations_eq {n k : ℕ} {ord : EventOrder n k}
    {sol : SubproblemLPSolution n k} (hprec : HasValidJobPrecedence ord) (j : Fin n) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n - 1) ↦ JobActiveInInterval ord j r),
      (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
        sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)))) =
      sol.t (.completion j) - sol.t (.start j) := by
  let a_s := (plannableOrder ord).symm (.start j)
  let a_c := (plannableOrder ord).symm (.completion j)
  have hs_eq : Event.start (k := k) j = .ofPlannable (plannableOrder ord a_s) := by
    rw [Equiv.apply_symm_apply, Event.ofPlannable_start]
  have hc_eq : Event.completion (k := k) j = .ofPlannable (plannableOrder ord a_c) := by
    rw [Equiv.apply_symm_apply, Event.ofPlannable_completion]
  have has_lt_ac : a_s.1 < a_c.1 := by
    have hlt := hasValidJobPrecedence_iff.mp hprec j
    rw [hs_eq, hc_eq, posOf_plannableOrder_lt_iff] at hlt; exact hlt
  have hfilt : Finset.univ.filter (fun r : Fin (2 * n - 1) ↦ JobActiveInInterval ord j r) =
      Finset.univ.filter (fun r : Fin (2 * n - 1) ↦ a_s.1 ≤ r.1 ∧ r.1 < a_c.1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, jobActiveInInterval_iff]
    change (a_s.1 ≤ r.1 ∧ r.1 + 1 ≤ a_c.1) ↔ (a_s.1 ≤ r.1 ∧ r.1 < a_c.1); omega
  rw [hfilt, sum_sub_plannable_Ico ord sol has_lt_ac.le a_c.2]
  simp only [Fin.eta]; rw [← hs_eq, ← hc_eq]

private lemma sum_active_p_eq_energyReq {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n - 1) ↦ JobActiveInInterval ord j r),
      sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) = inst.energyReq j := by
  rw [← hsol.sum_resourceIntervals_p_eq_energyReq j, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hact
  · rfl
  · symm; refine hsol.p_eq_zero_of_inactive ?_
    exact Bool.eq_false_iff.mpr fun ht ↦ hact ((isActiveEvent_plannableOrder_iff ord j r).mp ht)

private lemma sum_subset_plannable_le {n k : ℕ} (ord : EventOrder n k)
    (S : Finset (Fin (2 * n - 1))) (f : PlannableEvent n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ r ∈ S, f (plannableOrder ord ⟨r.1, by omega⟩)) ≤ ∑ i : PlannableEvent n, f i := by
  let g : Fin (2 * n - 1) ↪ PlannableEvent n :=
    ⟨fun r ↦ plannableOrder ord ⟨r.1, by omega⟩, fun _ _ h ↦
      Fin.ext (Fin.mk.inj ((plannableOrder ord).injective h))⟩
  calc (∑ r ∈ S, f (g r)) = ∑ i ∈ S.map g, f i := (Finset.sum_map S g f).symm
    _ ≤ ∑ i ∈ Finset.univ, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hf i)

/-- Unconditional soundness of `simpleLowerRateBound`: for every subproblem LP solution under
`HasValidJobPrecedence ord` and nonnegative lower rates, `simpleLowerRateBound` is at most
`∑_j ∑_i sol.sMinus j i`. -/
theorem simpleLowerRateBound_le_sum_sMinus {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) (hprec : HasValidJobPrecedence ord)
    (hlow : ∀ j, 0 ≤ inst.lowerRate j) :
    simpleLowerRateBound inst cost ord ≤
      ∑ j : Fin n, ∑ i : PlannableEvent n, sol.sMinus j i := by
  rw [simpleLowerRateBound_def]
  refine Finset.sum_le_sum fun j _ ↦ max_le (Finset.sum_nonneg fun i _ ↦ hsol.sMinus_nonneg j i) ?_
  let Act := Finset.univ.filter (fun r : Fin (2 * n - 1) ↦ JobActiveInInterval ord j r)
  have hsum_act : inst.lowerRate j * (sol.t (.completion j) - sol.t (.start j)) -
      inst.energyReq j ≤ ∑ r ∈ Act, sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) := by
    rw [← sum_active_durations_eq (sol := sol) hprec j, ← sum_active_p_eq_energyReq hsol j,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun r hr ↦ by
      linarith [hsol.lowerRate_bound (Finset.mem_filter.mp hr).2]
  have hdur := sub_le_sub (hsol.prevFixedTime_completion_le j)
    (hsol.t_start_le_nextFixedTime hprec j)
  have hmul : (prevFixedTime cost ord 0 (.completion j) -
      nextFixedTime cost ord (inst.deadline j) (.start j)) * inst.lowerRate j ≤
      inst.lowerRate j * (sol.t (.completion j) - sol.t (.start j)) := by
    rw [mul_comm (inst.lowerRate j)]; exact mul_le_mul_of_nonneg_right hdur (hlow j)
  exact (sub_le_sub_right hmul _).trans
    (hsum_act.trans (sum_subset_plannable_le ord Act (sol.sMinus j) (hsol.sMinus_nonneg j)))

/-- Unconditional soundness of `simpleUpperRateBound`: for every subproblem LP solution under
`HasValidJobPrecedence ord` and nonnegative upper rates, `simpleUpperRateBound` is at most
`∑_j ∑_i sol.sPlus j i`. -/
theorem simpleUpperRateBound_le_sum_sPlus {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) (hprec : HasValidJobPrecedence ord)
    (hup : ∀ j, 0 ≤ inst.upperRate j) :
    simpleUpperRateBound inst cost ord ≤
      ∑ j : Fin n, ∑ i : PlannableEvent n, sol.sPlus j i := by
  rw [simpleUpperRateBound_def]
  refine Finset.sum_le_sum fun j _ ↦ max_le (Finset.sum_nonneg fun i _ ↦ hsol.sPlus_nonneg j i) ?_
  let Act := Finset.univ.filter (fun r : Fin (2 * n - 1) ↦ JobActiveInInterval ord j r)
  have hsum_act : inst.energyReq j -
      inst.upperRate j * (sol.t (.completion j) - sol.t (.start j)) ≤
      ∑ r ∈ Act, sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩) := by
    rw [← sum_active_durations_eq (sol := sol) hprec j, ← sum_active_p_eq_energyReq hsol j,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun r hr ↦ by
      linarith [hsol.upperRate_bound (Finset.mem_filter.mp hr).2]
  have hdur := sub_le_sub (hsol.t_completion_le_nextFixedTime j) (hsol.prevFixedTime_start_le j)
  have hmul : inst.upperRate j * (sol.t (.completion j) - sol.t (.start j)) ≤
      (nextFixedTime cost ord (inst.deadline j) (.completion j) -
        prevFixedTime cost ord 0 (.start j)) * inst.upperRate j := by
    rw [mul_comm (inst.upperRate j)]; exact mul_le_mul_of_nonneg_right hdur (hup j)
  exact (sub_le_sub_left hmul _).trans
    (hsum_act.trans (sum_subset_plannable_le ord Act (sol.sPlus j) (hsol.sPlus_nonneg j)))

private lemma fold_max_le_iff {α : Type*} (s : Finset α) (b₀ : ℝ) (f : α → ℝ)
    (B : ℝ) : s.fold max b₀ f ≤ B ↔ b₀ ≤ B ∧ ∀ x ∈ s, f x ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    exact ⟨fun ⟨fa, hb₀, hs'⟩ ↦
      ⟨hb₀, fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ fa) (hs' x)⟩,
      fun ⟨hb₀, hall⟩ ↦ ⟨hall a (Finset.mem_insert_self a s'), hb₀,
        fun x hx ↦ hall x (Finset.mem_insert_of_mem hx)⟩⟩

/-- Unconditional soundness of `algo1CapacityShortage`: for every subproblem LP solution under
nonnegative resource capacity and nonnegative jump points, `algo1CapacityShortage` is at most
`∑_i sol.sCap i`. -/
theorem algo1CapacityShortage_le_sum_sCap {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) (hcap : 0 ≤ inst.capacity)
    (hjump_nn : ∀ j m, 0 ≤ cost.jumpPoint j m) :
    algo1CapacityShortage inst cost ord ≤ ∑ i : PlannableEvent n, sol.sCap i := by
  rw [algo1CapacityShortage_eq_sup, fold_max_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ ↦ hsol.sCap_nonneg i, ?_⟩
  rintro ⟨j', m'⟩ _
  have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j'.1).trans_lt j'.2)
  let e_jump := posOf ord (.jump j' m')
  let Rpre := Finset.univ.filter (fun r : Fin (2 * n - 1) ↦
    posOf ord (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) < e_jump)
  let Jpre := Finset.univ.filter (fun j : Fin n ↦ posOf ord (.completion j) < e_jump)
  have henergy_Jpre : (∑ j ∈ Jpre, inst.energyReq j) =
      ∑ r ∈ Rpre, ∑ j ∈ Jpre, sol.p j (plannableOrder ord ⟨r.1, by omega⟩) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : posOf ord (.completion j) < e_jump := (Finset.mem_filter.mp hj).2
    rw [← hsol.sum_resourceIntervals_p_eq_energyReq j, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · rfl
    · refine hsol.p_eq_zero_of_inactive (Bool.eq_false_iff.mpr fun ht ↦ hr ?_)
      have hact := jobActiveInInterval_iff.mp ((isActiveEvent_plannableOrder_iff ord j r).mp ht)
      let a_c := (plannableOrder ord).symm (.completion j)
      have hc : Event.completion (k := k) j = .ofPlannable (plannableOrder ord a_c) := by
        rw [Equiv.apply_symm_apply, Event.ofPlannable_completion]
      have hle : posOf ord (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) ≤
          posOf ord (.completion j) := by
        rw [hc, posOf_plannableOrder_le_iff]; exact Fin.le_iff_val_le_val.mpr hact.2
      exact hle.trans_lt hj_lt
  have hle_Rpre : (∑ j ∈ Jpre, inst.energyReq j) ≤
      ∑ r ∈ Rpre, (inst.capacity *
        (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
        sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) := by
    rw [henergy_Jpre]
    exact Finset.sum_le_sum fun r _ ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ hsol.p_nonneg j _).trans (hsol.capacity_bound r)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hle_Rpre
  have hsCap_le := sum_subset_plannable_le ord Rpre sol.sCap hsol.sCap_nonneg
  by_cases hemp : Rpre = ∅
  · rw [hemp] at hle_Rpre; simp only [Finset.sum_empty, mul_zero, add_zero] at hle_Rpre
    rw [fixedJumpShortage_def, completedEnergyBefore_def]
    linarith [mul_nonneg (hjump_nn j' m') hcap,
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hsol.sCap_nonneg i]
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨r₀, hr₀⟩
    let rmax := Rpre.max' ⟨r₀, hr₀⟩
    have hrmax_lt : posOf ord (.ofPlannable (plannableOrder ord ⟨rmax.1 + 1, by omega⟩)) <
        e_jump := (Finset.mem_filter.mp (Finset.max'_mem Rpre ⟨r₀, hr₀⟩)).2
    have hRpre_eq : Rpre =
        Finset.univ.filter (fun r : Fin (2 * n - 1) ↦ 0 ≤ r.1 ∧ r.1 < rmax.1 + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
      refine ⟨fun hr ↦ Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.le_max' Rpre r hr)),
        fun hlt ↦ ?_⟩
      have hr_le : posOf ord (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) ≤
          posOf ord (.ofPlannable (plannableOrder ord ⟨rmax.1 + 1, by omega⟩)) :=
        (posOf_plannableOrder_le_iff ord).mpr (by change r.1 + 1 ≤ rmax.1 + 1; omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_le.trans_lt hrmax_lt⟩
    have htel : (∑ r ∈ Rpre,
        (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)))) =
        sol.t (.ofPlannable (plannableOrder ord ⟨rmax.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨0, by omega⟩)) := by
      rw [hRpre_eq, sum_sub_plannable_Ico ord sol (Nat.zero_le _) (by have := rmax.2; omega)]
    have ht_hi : sol.t (.ofPlannable (plannableOrder ord ⟨rmax.1 + 1, by omega⟩)) ≤
        cost.jumpPoint j' m' := by
      rw [← hsol.t_jump_eq j' m']; exact hsol.t_le_of_posOf_lt hrmax_lt
    have ht_lo := hsol.t_ofPlannable_nonneg (plannableOrder ord ⟨0, by omega⟩)
    have hcap_le : inst.capacity * (∑ r ∈ Rpre,
        (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)))) ≤
        cost.jumpPoint j' m' * inst.capacity := by
      rw [htel, mul_comm (cost.jumpPoint j' m')]
      exact mul_le_mul_of_nonneg_left (by linarith) hcap
    rw [fixedJumpShortage_def, completedEnergyBefore_def]; linarith

/-- Weighted capacity penalty bound
`algo1CapacityPenalty inst cost ord LR ≤ LR * ∑_i sol.sCap i`. -/
theorem algo1CapacityPenalty_le {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    {LR : ℝ} (hsol : IsSubproblemLPFeasible inst cost ord sol) (hcap : 0 ≤ inst.capacity)
    (hjump_nn : ∀ j m, 0 ≤ cost.jumpPoint j m) (hLR : 0 ≤ LR) :
    algo1CapacityPenalty inst cost ord LR ≤ LR * ∑ i : PlannableEvent n, sol.sCap i := by
  rw [algo1CapacityPenalty_def, mul_comm]
  exact mul_le_mul_of_nonneg_left (algo1CapacityShortage_le_sum_sCap hsol hcap hjump_nn) hLR

/-- Combined lower-bound soundness: for nonnegative violation multipliers `0 ≤ LR` and `0 ≤ LB`,
`combinedSimpleLowerBound` never exceeds `lpPenalty LR LB sol` for any `IsSubproblemLPFeasible`
solution `sol`. -/
theorem combinedSimpleLowerBound_le_lpPenalty {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    {LR LB : ℝ} (hsol : IsSubproblemLPFeasible inst cost ord sol)
    (hprec : HasValidJobPrecedence ord) (hcap : 0 ≤ inst.capacity)
    (hlow : ∀ j, 0 ≤ inst.lowerRate j) (hup : ∀ j, 0 ≤ inst.upperRate j)
    (hjump_nn : ∀ j m, 0 ≤ cost.jumpPoint j m) (hLR : 0 ≤ LR) (hLB : 0 ≤ LB) :
    combinedSimpleLowerBound inst cost ord LR LB ≤ lpPenalty LR LB sol := by
  rw [combinedSimpleLowerBound_def, lpPenalty_eq_linear_comb]
  have h1 := algo1CapacityPenalty_le hsol hcap hjump_nn hLR
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add (simpleLowerRateBound_le_sum_sMinus hsol hprec hlow)
      (simpleUpperRateBound_le_sum_sPlus hsol hprec hup)) hLB
  linarith

/-- Nonnegativity of `simpleLowerRateBound`, `simpleUpperRateBound`, and `algo1CapacityShortage`. -/
theorem simpleBounds_nonneg {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) :
    0 ≤ simpleLowerRateBound inst cost ord ∧ 0 ≤ simpleUpperRateBound inst cost ord ∧
      0 ≤ algo1CapacityShortage inst cost ord := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _,
    Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _, ?_⟩
  rw [algo1CapacityShortage_eq_sup]
  induction (Finset.univ : Finset (Fin n × Fin (k - 1))) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)

/-- On the feasible three-job benchmark `figure1Instance` with `figure1EventOrder`, all three
linear-time lower bounds vanish. -/
theorem combinedSimpleLowerBound_figure1_eq_zero :
    combinedSimpleLowerBound figure1Instance figure1CostParams figure1EventOrder 5 5 = 0 := by
  rcases exists_zero_lpPenalty_figure1 with ⟨sol, hsol, hpen⟩
  have hwf := isStrictlyWellFormed_figure1Instance.isWellFormed
  have hwfc := isWellFormedCost_figure1CostParams
  have hprec : HasValidJobPrecedence figure1EventOrder :=
    HasValidJobPrecedence.of_feasibleSchedule hwf.energyReq_pos
      isFeasibleSchedule_figure1RampSchedule followsEventOrder_figure1RampSchedule
  have hjump_nn : ∀ j m, 0 ≤ figure1CostParams.jumpPoint j m := fun j m ↦ by
    linarith [hwfc.minCompletion_lt_jumpPoint j m,
      div_pos (hwf.energyReq_pos j) (hwf.upperRate_pos j), hwf.releaseTime_nonneg j]
  have hle := combinedSimpleLowerBound_le_lpPenalty (LR := 5) (LB := 5) hsol hprec
    hwf.capacity_nonneg hwf.lowerRate_nonneg (fun j ↦ (hwf.upperRate_pos j).le) hjump_nn
    (by norm_num) (by norm_num)
  rcases simpleBounds_nonneg figure1Instance figure1CostParams figure1EventOrder with
    ⟨hlo, hup, hcap⟩
  have hnn : 0 ≤ combinedSimpleLowerBound figure1Instance figure1CostParams figure1EventOrder 5 5 :=
    by rw [combinedSimpleLowerBound_def, algo1CapacityPenalty_def]; linarith
  linarith

/-! ### Unconstrained-Window LP Variant and Capacity Counterexample -/

/-- Displayed subproblem LP variant without outside-window zero constraints on non-terminal
intervals, enforcing only `sol.p j i ≤ sol.sPlus j i` on inactive resource intervals and `p = 0`
at the terminal plannable event. -/
def IsUnconstrainedWindowLPFeasible {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (sol : SubproblemLPSolution n k) :
    Prop :=
  (∀ u v : Event n k, posOf ord u < posOf ord v → sol.t u ≤ sol.t v) ∧
  (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
  (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
  (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
  (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
    inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
      sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
      sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
      sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
    sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
      inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
        sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
        sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ (j : Fin n) (r : Fin (2 * n - 1)), ¬ JobActiveInInterval ord j r →
    sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
      sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ r : Fin (2 * n - 1), (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
    inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
      sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
      sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ j : Fin n, sol.p j (plannableOrder ord ⟨2 * n - 1, by have := j.2; omega⟩) = 0) ∧
  (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
  (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sMinus j i) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sPlus j i) ∧
  (∀ i : PlannableEvent n, 0 ≤ sol.sCap i)

theorem isUnconstrainedWindowLPFeasible_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (sol : SubproblemLPSolution n k) :
    IsUnconstrainedWindowLPFeasible inst cost ord sol =
      ((∀ u v : Event n k, posOf ord u < posOf ord v → sol.t u ≤ sol.t v) ∧
      (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
      (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
      (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
        inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
          sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
        sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
            sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
            sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), ¬ JobActiveInInterval ord j r →
        sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ r : Fin (2 * n - 1), (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
        inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
          sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ j : Fin n, sol.p j (plannableOrder ord ⟨2 * n - 1, by have := j.2; omega⟩) = 0) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sMinus j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sPlus j i) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.sCap i)) := by rfl

@[simp, grind =] theorem isUnconstrainedWindowLPFeasible_iff {n k : ℕ}
    {inst : GCECSPInstance n} {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {sol : SubproblemLPSolution n k} :
    IsUnconstrainedWindowLPFeasible inst cost ord sol ↔
      (∀ u v : Event n k, posOf ord u < posOf ord v → sol.t u ≤ sol.t v) ∧
      (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
      (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
      (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
        inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
          sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
        sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
            sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
            sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), ¬ JobActiveInInterval ord j r →
        sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ r : Fin (2 * n - 1), (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
        inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
          sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ j : Fin n, sol.p j (plannableOrder ord ⟨2 * n - 1, by have := j.2; omega⟩) = 0) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sMinus j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sPlus j i) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.sCap i) := Iff.rfl

private noncomputable def erratum2bInstance : GCECSPInstance 4 where
  capacity := 10
  energyReq j := match j.1 with | 0 => 10 | 1 => 30 | 2 => 30 | _ => 20
  releaseTime j := match j.1 with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 20
  deadline j := match j.1 with | 0 => 10 | 1 => 10 | 2 => 10 | _ => 40
  lowerRate _ := 1
  upperRate j := match j.1 with | 0 => 10 | 1 => 10 | 2 => 10 | _ => 5

private noncomputable def erratum2bCost : StepwiseCostParams 4 2 where
  jumpPoint j _ := match j.1 with | 0 => 3 | 1 => 4 | 2 => 4 | _ => 30
  weight _ _ := 1

private def erratum2bOrder : EventOrder 4 2 where
  toFun e := match e.1 with
    | 0 => .start 0 | 1 => .completion 0 | 2 => .jump 0 0
    | 3 => .start 1 | 4 => .start 2 | 5 => .completion 1 | 6 => .completion 2
    | 7 => .jump 1 0 | 8 => .jump 2 0 | 9 => .start 3 | 10 => .jump 3 0 | _ => .completion 3
  invFun
    | .start j => match j.1 with | 0 => 0 | 1 => 3 | 2 => 4 | _ => 9
    | .completion j => match j.1 with | 0 => 1 | 1 => 5 | 2 => 6 | _ => 11
    | .jump j _ => match j.1 with | 0 => 2 | 1 => 7 | 2 => 8 | _ => 10
  left_inv e := by
    rcases e with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv ev := by
    rcases ev with ⟨_ | _ | _ | _ | _, _⟩ | ⟨_ | _ | _ | _ | _, _⟩ |
      ⟨⟨_ | _ | _ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
    all_goals rfl

private def erratum2bPlannableEquiv : Fin (2 * 4) ≃ PlannableEvent 4 where
  toFun a := match a.1 with
    | 0 => .start 0 | 1 => .completion 0 | 2 => .start 1 | 3 => .start 2
    | 4 => .completion 1 | 5 => .completion 2 | 6 => .start 3 | _ => .completion 3
  invFun
    | .start j => match j.1 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 6
    | .completion j => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 7
  left_inv a := by
    rcases a with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv u := by
    rcases u with ⟨_ | _ | _ | _ | _, _⟩ | ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl

private def erratum2bOrderIndex : Event 4 2 → ℕ
  | .start j => match j.1 with | 0 => 0 | 1 => 3 | 2 => 4 | _ => 9
  | .completion j => match j.1 with | 0 => 1 | 1 => 5 | 2 => 6 | _ => 11
  | .jump j _ => match j.1 with | 0 => 2 | 1 => 7 | 2 => 8 | _ => 10

private lemma val_posOf_erratum2bOrder (ev : Event 4 2) :
    (posOf erratum2bOrder ev).1 = erratum2bOrderIndex ev := by
  rw [posOf_def]
  rcases ev with ⟨_ | _ | _ | _ | _, _⟩ | ⟨_ | _ | _ | _ | _, _⟩ |
    ⟨⟨_ | _ | _ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
  all_goals rfl

private lemma plannableOrder_erratum2b :
    plannableOrder erratum2bOrder = erratum2bPlannableEquiv := by
  refine (plannableOrder_unique erratum2bOrder erratum2bPlannableEquiv fun a b hab ↦ ?_).symm
  dsimp only
  rw [Fin.lt_def, val_posOf_erratum2bOrder, val_posOf_erratum2bOrder]
  rw [Fin.lt_def] at hab
  rcases a with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
  all_goals
    rcases b with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> dsimp only at hab <;> try omega
    all_goals norm_num [erratum2bPlannableEquiv, Event.ofPlannable_start,
      Event.ofPlannable_completion, erratum2bOrderIndex]

private noncomputable def erratum2bSolution : SubproblemLPSolution 4 2 where
  t
    | .start j => match j.1 with | 0 => 0 | 1 => 3 | 2 => 3 | _ => 20
    | .completion j => match j.1 with | 0 => 3 | 1 => 4 | 2 => 4 | _ => 40
    | .jump j _ => match j.1 with | 0 => 3 | 1 => 4 | 2 => 4 | _ => 30
  p j i :=
    if j.1 = 0 ∧ i = .start 0 then 10
    else if (j.1 = 1 ∨ j.1 = 2) ∧ i = .start 2 then 5
    else if (j.1 = 1 ∨ j.1 = 2) ∧ i = .completion 2 then 25
    else if j.1 = 3 ∧ i = .start 3 then 20
    else 0
  sMinus _ _ := 0
  sPlus j i := if (j.1 = 1 ∨ j.1 = 2) ∧ i = .completion 2 then 25 else 0
  sCap _ := 0

private lemma erratum2bSolution_t_mono :
    ∀ u v : Event 4 2,
      posOf erratum2bOrder u < posOf erratum2bOrder v →
        erratum2bSolution.t u ≤ erratum2bSolution.t v := by
  have hadj : ∀ m : Fin 11,
      erratum2bSolution.t (erratum2bOrder ⟨m.1, by omega⟩) ≤
        erratum2bSolution.t (erratum2bOrder ⟨m.1 + 1, by omega⟩) := fun m ↦ by
    rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num [erratum2bOrder, erratum2bSolution]
  have hstep : ∀ (a d : ℕ) (hbd : a + d < 12),
      erratum2bSolution.t (erratum2bOrder ⟨a, by omega⟩) ≤
        erratum2bSolution.t (erratum2bOrder ⟨a + d, hbd⟩) := by
    intro a d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hbd; exact (ih (by omega)).trans (hadj ⟨a + d, by omega⟩)
  intro u v huv
  let a := posOf erratum2bOrder u
  let b := posOf erratum2bOrder v
  have hab : a.1 < b.1 := huv
  have hu : u = erratum2bOrder a := by rw [← eventAtPos_def, eventAtPos_posOf]
  have hv : v = erratum2bOrder b := by rw [← eventAtPos_def, eventAtPos_posOf]
  have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin 12) = b := Fin.ext (by dsimp only; omega)
  rw [hu, hv, ← hb_eq]
  exact hstep a.1 (b.1 - a.1) (by omega)

private lemma isUnconstrainedWindowLPFeasible_erratum2b :
    IsUnconstrainedWindowLPFeasible erratum2bInstance erratum2bCost erratum2bOrder
      erratum2bSolution := by
  rw [isUnconstrainedWindowLPFeasible_iff]
  refine ⟨erratum2bSolution_t_mono,
    fun j ↦ by
      rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
      all_goals norm_num [erratum2bSolution, erratum2bInstance],
    fun j ↦ by
      rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
      all_goals norm_num [erratum2bSolution, erratum2bInstance],
    fun j ↦ ?_, fun j r hact ↦ ?_, fun j r hact ↦ ?_, fun j r hinact ↦ ?_, fun r ↦ ?_,
    fun j ↦ ?_,
    fun i ↦ by
      rcases i with ⟨_ | _ | _ | _ | _, _⟩ | ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
      all_goals norm_num [erratum2bSolution],
    fun j _ ↦ by
      rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
      all_goals rfl,
    fun _ _ ↦ by dsimp only [erratum2bSolution]; split_ifs <;> norm_num,
    fun _ _ ↦ le_rfl,
    fun _ _ ↦ by dsimp only [erratum2bSolution]; split_ifs <;> norm_num,
    fun _ ↦ le_rfl⟩
  · rw [← Equiv.sum_comp erratum2bPlannableEquiv, Fin.sum_univ_eight]
    rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num [erratum2bSolution, erratum2bPlannableEquiv, erratum2bInstance]
  · rw [jobActiveInInterval_iff] at hact
    rw [plannableOrder_erratum2b] at hact ⊢
    rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rcases r with ⟨_ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals
      dsimp only [erratum2bPlannableEquiv] at hact ⊢
      norm_num [erratum2bSolution, erratum2bInstance] at hact
      first | done | norm_num [erratum2bSolution, erratum2bInstance]
  · rw [jobActiveInInterval_iff] at hact
    rw [plannableOrder_erratum2b] at hact ⊢
    rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rcases r with ⟨_ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals
      dsimp only [erratum2bPlannableEquiv] at hact ⊢
      norm_num [erratum2bSolution, erratum2bInstance] at hact
      first | done | norm_num [erratum2bSolution, erratum2bInstance]
  · rw [jobActiveInInterval_iff] at hinact
    rw [plannableOrder_erratum2b] at hinact ⊢
    rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rcases r with ⟨_ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals
      dsimp only [erratum2bPlannableEquiv] at hinact ⊢
      norm_num [erratum2bSolution] at hinact
      first | done | norm_num [erratum2bSolution]
  · rw [plannableOrder_erratum2b, Fin.sum_univ_four]
    rcases r with ⟨_ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num [erratum2bSolution, erratum2bPlannableEquiv, erratum2bInstance]
  · rw [plannableOrder_erratum2b]
    dsimp only [erratum2bPlannableEquiv, erratum2bSolution]
    rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num

/-- Standing-assumption counterexample for the omitted outside-window zero constraint: on a
strictly well-formed four-job instance with well-formed cost parameters and an infeasible event
order where the linear-time bounds are strictly positive, `IsUnconstrainedWindowLPFeasible` admits
a solution whose `sCap` sum strictly undercuts `algo1CapacityShortage` and whose `lpPenalty`
strictly undercuts `combinedSimpleLowerBound`. -/
theorem exists_unconstrainedWindowLP_lt_simpleBounds :
    ∃ (inst : GCECSPInstance 4) (cost : StepwiseCostParams 4 2) (ord : EventOrder 4 2)
      (sol : SubproblemLPSolution 4 2),
      IsStrictlyWellFormed inst ∧ IsWellFormedCost inst cost ∧ HasValidJobPrecedence ord ∧
      0 < combinedSimpleLowerBound inst cost ord 5 5 ∧
      IsUnconstrainedWindowLPFeasible inst cost ord sol ∧
      (∑ i : PlannableEvent 4, sol.sCap i) < algo1CapacityShortage inst cost ord ∧
      lpPenalty 5 5 sol < combinedSimpleLowerBound inst cost ord 5 5 := by
  have hshort : algo1CapacityShortage erratum2bInstance erratum2bCost erratum2bOrder = 30 := by
    rw [algo1CapacityShortage_def]
    norm_num [List.finRange, algo1Step_def, eventAtPos_def, erratum2bOrder,
      erratum2bInstance, erratum2bCost]
  refine ⟨erratum2bInstance, erratum2bCost, erratum2bOrder, erratum2bSolution,
    ?_, ?_, ?_, ?_, isUnconstrainedWindowLPFeasible_erratum2b, ?_, ?_⟩
  · rw [isStrictlyWellFormed_iff]
    refine ⟨by norm_num [erratum2bInstance], fun j ↦ ?_⟩
    rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num [erratum2bInstance]
  · rw [isWellFormedCost_iff]
    refine ⟨by omega,
      fun j l ↦ by
        rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
        all_goals rcases l with ⟨_ | _ | _, _⟩ <;> try omega
        all_goals norm_num [erratum2bCost],
      fun _ a b hab ↦ by rw [Fin.lt_def] at hab; have := a.2; have := b.2; omega,
      fun j _ ↦ by
        rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
        all_goals norm_num [erratum2bInstance, erratum2bCost]⟩
  · rw [hasValidJobPrecedence_iff]
    intro j
    rw [Fin.lt_def, val_posOf_erratum2bOrder, val_posOf_erratum2bOrder]
    rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals norm_num [erratum2bOrderIndex]
  · rw [combinedSimpleLowerBound_def, algo1CapacityPenalty_def, hshort]
    have hlo_nn := (simpleBounds_nonneg erratum2bInstance erratum2bCost erratum2bOrder).1
    have hup_nn := (simpleBounds_nonneg erratum2bInstance erratum2bCost erratum2bOrder).2.1
    linarith
  · have hsum0 : (∑ i : PlannableEvent 4, erratum2bSolution.sCap i) = 0 :=
      Finset.sum_const_zero
    linarith
  · have hlo_nn := (simpleBounds_nonneg erratum2bInstance erratum2bCost erratum2bOrder).1
    have hup : simpleUpperRateBound erratum2bInstance erratum2bCost erratum2bOrder = 40 := by
      rw [simpleUpperRateBound_def, Fin.sum_univ_four]
      norm_num [prevFixedTime_def, nextFixedTime_def, List.finRange, Fin.lt_def, posOf_def,
        eventAtPos_def, erratum2bOrder, erratum2bInstance, erratum2bCost]
    have hpen : lpPenalty 5 5 erratum2bSolution = 250 := by
      rw [lpPenalty_def, ← Equiv.sum_comp erratum2bPlannableEquiv, Fin.sum_univ_eight]
      norm_num [Fin.sum_univ_four, erratum2bSolution, erratum2bPlannableEquiv]
    rw [hpen, combinedSimpleLowerBound_def, algo1CapacityPenalty_def, hshort, hup]
    linarith

/-! ### Incompleteness of the Simple Lower Bounds -/

private noncomputable def incompleteBoundInstance : GCECSPInstance 2 where
  capacity := 20
  energyReq _ := 15
  releaseTime _ := 0
  deadline _ := 2
  lowerRate _ := 10
  upperRate _ := 15

private noncomputable def incompleteBoundCost : StepwiseCostParams 2 2 where
  jumpPoint j _ := if j.1 = 0 then 9 / 5 else 19 / 10
  weight _ _ := 1

private def incompleteBoundOrder : EventOrder 2 2 where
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

private def incompleteBoundOrderIndex : Event 2 2 → ℕ
  | .start j => if j.1 = 0 then 0 else 2
  | .completion j => if j.1 = 0 then 1 else 3
  | .jump j _ => if j.1 = 0 then 4 else 5

private lemma val_posOf_incompleteBoundOrder (ev : Event 2 2) :
    (posOf incompleteBoundOrder ev).1 = incompleteBoundOrderIndex ev := by
  rw [posOf_def]
  rcases ev with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ | ⟨⟨_ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
  all_goals rfl

/-- Incompleteness of the linear-time lower bounds: there exist a strictly well-formed instance,
well-formed cost parameters, and a precedence-valid event order for which `combinedSimpleLowerBound`
vanishes completely, yet no feasible continuous-time schedule follows that order (and every
subproblem LP solution incurs strictly positive penalty). -/
theorem exists_zero_combinedSimpleLowerBound_infeasible_order :
    ∃ (inst : GCECSPInstance 2) (cost : StepwiseCostParams 2 2) (ord : EventOrder 2 2),
      IsStrictlyWellFormed inst ∧ IsWellFormedCost inst cost ∧ HasValidJobPrecedence ord ∧
      combinedSimpleLowerBound inst cost ord 5 5 = 0 ∧
      (¬ ∃ S : ContinuousSchedule 2, IsFeasibleSchedule inst S ∧ FollowsEventOrder cost ord S) ∧
      ∀ sol : SubproblemLPSolution 2 2, IsSubproblemLPFeasible inst cost ord sol →
        0 < lpPenalty 5 5 sol := by
  refine ⟨incompleteBoundInstance, incompleteBoundCost, incompleteBoundOrder,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isStrictlyWellFormed_iff]
    refine ⟨by norm_num [incompleteBoundInstance], fun _ ↦ by norm_num [incompleteBoundInstance]⟩
  · rw [isWellFormedCost_iff]
    refine ⟨by omega, fun _ _ ↦ by norm_num [incompleteBoundCost],
      fun _ a b hab ↦ by rw [Fin.lt_def] at hab; have := a.2; have := b.2; omega,
      fun j _ ↦ by
        rcases j with ⟨_ | _ | _, _⟩ <;> try omega
        all_goals norm_num [incompleteBoundInstance, incompleteBoundCost]⟩
  · rw [hasValidJobPrecedence_iff]
    intro j
    rw [Fin.lt_def, val_posOf_incompleteBoundOrder, val_posOf_incompleteBoundOrder]
    rcases j with ⟨_ | _ | _, _⟩ <;> try omega
    all_goals norm_num [incompleteBoundOrderIndex]
  · have hshort : algo1CapacityShortage incompleteBoundInstance incompleteBoundCost
        incompleteBoundOrder = 0 := by
      rw [algo1CapacityShortage_def]
      norm_num [List.finRange, algo1Step_def, eventAtPos_def, incompleteBoundOrder,
        incompleteBoundInstance, incompleteBoundCost]
    have hlow : simpleLowerRateBound incompleteBoundInstance incompleteBoundCost
        incompleteBoundOrder = 0 := by
      rw [simpleLowerRateBound_def, Fin.sum_univ_two]
      simp only [prevFixedTime_def, nextFixedTime_def, List.finRange, Fin.lt_def,
        val_posOf_incompleteBoundOrder, incompleteBoundOrderIndex, eventAtPos_def]
      norm_num [posOf_def, incompleteBoundOrder, incompleteBoundInstance, incompleteBoundCost]
    have hup : simpleUpperRateBound incompleteBoundInstance incompleteBoundCost
        incompleteBoundOrder = 0 := by
      rw [simpleUpperRateBound_def, Fin.sum_univ_two]
      simp only [prevFixedTime_def, nextFixedTime_def, List.finRange, Fin.lt_def,
        val_posOf_incompleteBoundOrder, incompleteBoundOrderIndex, eventAtPos_def]
      norm_num [posOf_def, incompleteBoundOrder, incompleteBoundInstance, incompleteBoundCost]
    rw [combinedSimpleLowerBound_def, algo1CapacityPenalty_def, hshort, hlow, hup]
    norm_num
  · have hinfeas : ¬ ∃ S : ContinuousSchedule 2,
        IsFeasibleSchedule incompleteBoundInstance S ∧
          FollowsEventOrder incompleteBoundCost incompleteBoundOrder S := by
      rintro ⟨S, hfeas, hord⟩
      have hord' := followsEventOrder_iff.mp hord
      have hs0 : 0 ≤ S.startTime 0 := hfeas.release_le_start 0
      have hc0s1 : S.completionTime 0 ≤ S.startTime 1 := by
        have hpos : posOf incompleteBoundOrder (.completion 0) <
            posOf incompleteBoundOrder (.start 1) := by
          rw [Fin.lt_def, val_posOf_incompleteBoundOrder, val_posOf_incompleteBoundOrder]
          norm_num [incompleteBoundOrderIndex]
        simpa using hord' (.completion 0) (.start 1) hpos
      have hc1j0 : S.completionTime 1 ≤ (9 : ℝ) / 5 := by
        have hpos : posOf incompleteBoundOrder (.completion 1) <
            posOf incompleteBoundOrder (.jump 0 0) := by
          rw [Fin.lt_def, val_posOf_incompleteBoundOrder, val_posOf_incompleteBoundOrder]
          norm_num [incompleteBoundOrderIndex]
        have hle := hord' (.completion 1) (.jump 0 0) hpos
        simpa [incompleteBoundCost] using hle
      have hd0 : 1 ≤ S.completionTime 0 - S.startTime 0 := by
        have hd := hfeas.div_upperRate_le_completion_sub_start (j := 0)
          (by norm_num [incompleteBoundInstance])
        norm_num [incompleteBoundInstance] at hd; exact hd
      have hd1 : 1 ≤ S.completionTime 1 - S.startTime 1 := by
        have hd := hfeas.div_upperRate_le_completion_sub_start (j := 1)
          (by norm_num [incompleteBoundInstance])
        norm_num [incompleteBoundInstance] at hd; exact hd
      linarith
    exact hinfeas
  · intro sol hsol
    have hprec : HasValidJobPrecedence incompleteBoundOrder :=
      hasValidJobPrecedence_iff.mpr fun j ↦ by
        rw [Fin.lt_def, val_posOf_incompleteBoundOrder, val_posOf_incompleteBoundOrder]
        rcases j with ⟨_ | _ | _, _⟩ <;> try omega
        all_goals norm_num [incompleteBoundOrderIndex]
    have hnn := lpPenalty_nonneg (LR := 5) (LB := 5) (by norm_num) (by norm_num)
      hsol.sMinus_nonneg hsol.sPlus_nonneg hsol.sCap_nonneg
    refine lt_of_le_of_ne hnn fun heq ↦ ?_
    have hex : ∃ S : ContinuousSchedule 2, IsFeasibleSchedule incompleteBoundInstance S ∧
        FollowsEventOrder incompleteBoundCost incompleteBoundOrder S :=
      (exists_zero_lpPenalty_iff_exists_feasibleSchedule incompleteBoundInstance incompleteBoundCost
        incompleteBoundOrder (by norm_num [incompleteBoundInstance])
        (fun _ ↦ by norm_num [incompleteBoundInstance])
        (fun _ ↦ by norm_num [incompleteBoundInstance])
        (by norm_num) (by norm_num) hprec).mp ⟨sol, hsol, heq.symm⟩
    rcases hex with ⟨S, hfeas, hord⟩
    have hord' := followsEventOrder_iff.mp hord
    have hs0 : 0 ≤ S.startTime 0 := hfeas.release_le_start 0
    have hc0s1 : S.completionTime 0 ≤ S.startTime 1 := by
      have hpos : posOf incompleteBoundOrder (.completion 0) <
          posOf incompleteBoundOrder (.start 1) := by
        rw [Fin.lt_def, val_posOf_incompleteBoundOrder, val_posOf_incompleteBoundOrder]
        norm_num [incompleteBoundOrderIndex]
      simpa using hord' (.completion 0) (.start 1) hpos
    have hc1j0 : S.completionTime 1 ≤ (9 : ℝ) / 5 := by
      have hpos : posOf incompleteBoundOrder (.completion 1) <
          posOf incompleteBoundOrder (.jump 0 0) := by
        rw [Fin.lt_def, val_posOf_incompleteBoundOrder, val_posOf_incompleteBoundOrder]
        norm_num [incompleteBoundOrderIndex]
      simpa [incompleteBoundCost] using hord' (.completion 1) (.jump 0 0) hpos
    have hd0 : 1 ≤ S.completionTime 0 - S.startTime 0 := by
      have hd := hfeas.div_upperRate_le_completion_sub_start (j := 0)
        (by norm_num [incompleteBoundInstance])
      norm_num [incompleteBoundInstance] at hd; exact hd
    have hd1 : 1 ≤ S.completionTime 1 - S.startTime 1 := by
      have hd := hfeas.div_upperRate_le_completion_sub_start (j := 1)
        (by norm_num [incompleteBoundInstance])
      norm_num [incompleteBoundInstance] at hd; exact hd
    linarith

end Papers.arxiv_2403_03039
