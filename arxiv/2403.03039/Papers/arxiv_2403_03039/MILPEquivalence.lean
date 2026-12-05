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

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2403_03039.MILPFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# MILP Equivalence and Order-Determined Step-Wise Objective

This module establishes exact soundness, completeness, and optimal-value equivalence between the
repaired transitive event-based MILP formulation and the continuous-time Lebesgue scheduling model
for the General Continuous Energy-Constrained Scheduling Problem (GCECSP), and formalizes the
combinatorial order-determined step-wise objective formula and base-score pruning rule from
Brouwer, van den Akker, and Hoogeveen (`arXiv:2403.03039v1`) under standard Lean axioms.

## Main declarations

- `exists_feasibleSchedule_of_isMILPFeasible`: soundness of the repaired MILP formulation producing
  a feasible resource-interval-constant continuous-time schedule whose step-wise cost never exceeds
  `milpObjective`.
- `sufficientBigM`, `scheduleEventOrder`, `followsEventOrder_scheduleEventOrder`,
  `strictlyFollowsJumps_scheduleEventOrder`: explicit sufficient big-`M` bound and canonical
  lexicographic tie-breaking event order associated with any continuous-time schedule.
- `exists_isMILPFeasible_of_isFeasibleSchedule`, `isLeast_milpObjective_iff_isLeast_totalStepCost`,
  `exists_isMILPFeasible_figure1`: completeness of the repaired MILP via interval averaging,
  equivalence of optimal objective values, and instantiation on the three-job benchmark.
- `nextJumpOrDeadline`, `orderStepCost`, `orderStepCost_eq_sum_passed_jumps`,
  `totalStepCost_le_orderStepCost`, `totalStepCost_eq_orderStepCost`,
  `lt_totalStepCost_of_lt_orderStepCost`, `not_exists_feasibleSchedule_le_of_lt_orderStepCost`,
  `totalStepCost_figure1RampSchedule_eq_orderStepCost`: purely combinatorial order-determined
  step-wise objective formula and base-score candidate-pruning soundness.

## Source correspondence

- `gcecsp-paper.tex`,
  `\label{eq:objective}` through `\label{eq:min-processing-window}`:
  `exists_feasibleSchedule_of_isMILPFeasible`, `sufficientBigM`, `scheduleEventOrder`,
  `exists_isMILPFeasible_of_isFeasibleSchedule`, and
  `isLeast_milpObjective_iff_isLeast_totalStepCost`.
- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-eval-order}`:
  `nextJumpOrDeadline`, `orderStepCost`, `orderStepCost_eq_sum_passed_jumps`,
  `totalStepCost_le_orderStepCost`, `totalStepCost_eq_orderStepCost`, and
  `lt_totalStepCost_of_lt_orderStepCost`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03039

/-! ### Repaired MILP Soundness: Constructing Feasible Continuous-Time Schedules -/

private lemma setIntegral_Ico_le_mul_sub' {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ico a b)) (hhi : ∀ t ∈ Set.Ico a b, f t ≤ c) :
    (∫ t in Set.Ico a b, f t) ≤ c * (b - a) := by
  have hfin : MeasureTheory.volume (Set.Ico a b) ≠ ⊤ := by simp [Real.volume_Ico]
  have hm := MeasureTheory.setIntegral_mono_on hf (MeasureTheory.integrableOn_const hfin (by simp))
    measurableSet_Ico hhi
  rwa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab,
    mul_comm] at hm

private lemma mul_sub_le_setIntegral_Ico' {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ico a b)) (hlo : ∀ t ∈ Set.Ico a b, c ≤ f t) :
    c * (b - a) ≤ ∫ t in Set.Ico a b, f t := by
  have hfin : MeasureTheory.volume (Set.Ico a b) ≠ ⊤ := by simp [Real.volume_Ico]
  have hm := MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hfin (by simp))
    hf measurableSet_Ico hlo
  rwa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab,
    mul_comm] at hm

/-- Soundness of the repaired MILP formulation: every feasible MILP solution `sol` on a well-formed
instance `inst` with `1 ≤ k` and nonnegative step weights induces a feasible piecewise-constant
continuous-time schedule `S` and event order `ord` with
`totalStepCost cost S ≤ milpObjective cost sol`. -/
theorem exists_feasibleSchedule_of_isMILPFeasible {n k : ℕ}
    {inst : GCECSPInstance n} {cost : StepwiseCostParams n k} {M : ℝ}
    {sol : MILPSolution n k} (hwf : IsWellFormed inst) (hk : 1 ≤ k)
    (hw : ∀ (j : Fin n) (l : Fin k), 0 ≤ cost.weight j l)
    (hsol : IsMILPFeasible inst cost M sol) :
    ∃ (S : ContinuousSchedule n) (ord : EventOrder n k),
      IsFeasibleSchedule inst S ∧ FollowsEventOrder cost ord S ∧
      IsConstantOnResourceIntervals ord S ∧ totalStepCost cost S ≤ milpObjective cost sol := by
  let ord := orderOfMILP sol hsol
  let s : Fin n → ℝ := fun j ↦ sol.t (.start j)
  let c : Fin n → ℝ := fun j ↦ sol.t (.completion j)
  let pInt : Fin n → Fin (2 * n - 1) → ℝ :=
    fun j r ↦ sol.p j (plannableOrder ord ⟨r.1, by omega⟩)
  let S := mkPiecewiseConstantSchedule s c ord pInt
  have hev : ∀ ev : Event n k, eventTime cost S ev = sol.t ev := fun ev ↦ by
    cases ev with
    | start j => simp [S, s]
    | completion j => simp [S, c]
    | jump j m => simp [hsol.printed.t_jump j m]
  have hpt : ∀ u : PlannableEvent n, plannableTime S u = sol.t (.ofPlannable u) := fun u ↦ by
    rw [← eventTime_ofPlannable cost S u, hev]
  have hord : FollowsEventOrder cost ord S := followsEventOrder_iff.mpr fun u v huv ↦ by
    rw [hev u, hev v]; exact hsol.t_le_of_posOf_lt huv
  have hmono := hord.plannableTime_mono
  have hstep_pos : ∀ r : Fin (2 * n - 1),
      posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) <
        posOf ord (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) := fun r ↦ by
    rw [posOf_plannableOrder_lt_iff, Fin.lt_def]; dsimp only; omega
  have hdeg : ∀ j r, resourceIntervalRight ord S r ≤ resourceIntervalLeft ord S r →
      pInt j r = 0 := by
    intro j r hle
    have hlt_pos := hstep_pos r
    have hne : plannableOrder ord ⟨r.1, by omega⟩ ≠ plannableOrder ord ⟨r.1 + 1, by omega⟩ :=
      fun heq ↦ lt_irrefl _ (heq ▸ hlt_pos)
    have hup := hsol.printed.upper_bound j hne
    rw [hsol.a_eq_zero_of_posOf_le hlt_pos.le, mul_zero, add_zero, ← hpt, ← hpt,
      ← resourceIntervalRight_def, ← resourceIntervalLeft_def,
      le_antisymm hle (resourceIntervalLeft_le_right_of_mono hmono r), sub_self, mul_zero] at hup
    exact le_antisymm hup (hsol.printed.p_nonneg j _)
  refine ⟨S, ord, ?_, hord,
    isConstantOnResourceIntervals_mkPiecewiseConstantSchedule s c ord pInt hmono, ?_⟩
  · rw [isFeasibleSchedule_mkPiecewiseConstantSchedule_iff inst s c ord pInt hmono hdeg]
    refine ⟨hwf.capacity_nonneg, fun j ↦ ?_, hsol.printed.release_le_start,
      hsol.printed.completion_le_deadline, fun j ↦ ?_, fun j r _ hnot ↦ ?_,
      fun j r _ hact ↦ ?_, fun r ↦ ?_⟩
    · dsimp only [s, c]
      linarith [hsol.printed.min_window j, div_pos (hwf.energyReq_pos j) (hwf.upperRate_pos j)]
    · have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
      let ilast := plannableOrder ord ⟨2 * n - 1, by omega⟩
      have hpos_le : posOf ord (.completion j) ≤ posOf ord (.ofPlannable ilast) := by
        let ac := (plannableOrder ord).symm (.completion j)
        have hac : plannableOrder ord ac = .completion j := Equiv.apply_symm_apply _ _
        rw [← Event.ofPlannable_completion, ← hac, posOf_plannableOrder_le_iff, Fin.le_def]
        dsimp only; have := ac.2; omega
      have hzf := hsol.printed.zero_finish j ilast
      rw [hsol.a_eq_zero_of_posOf_le hpos_le, zero_mul] at hzf
      have hlast0 : sol.p j ilast = 0 := le_antisymm hzf (hsol.printed.p_nonneg j ilast)
      have htot := hsol.printed.sum_p_eq_energyReq j
      let castEq : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := finCongr (by omega)
      rw [← Equiv.sum_comp (plannableOrder ord), ← Equiv.sum_comp castEq,
        Fin.sum_univ_castSucc] at htot
      have hlast_eq : plannableOrder ord (castEq (Fin.last (2 * n - 1))) = ilast :=
        congrArg (plannableOrder ord) (Fin.ext (by simp [castEq]))
      rw [hlast_eq, hlast0, add_zero] at htot
      refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) htot
      exact congrArg (fun x ↦ sol.p j (plannableOrder ord x)) (Fin.ext (by simp [castEq]))
    · let ir := plannableOrder ord ⟨r.1, by omega⟩
      rw [jobActiveInInterval_iff] at hnot
      by_cases h1 : ((plannableOrder ord).symm (.start j)).1 ≤ r.1
      · have hpos_le : posOf ord (.completion j) ≤ posOf ord (.ofPlannable ir) := by
          let ac := (plannableOrder ord).symm (.completion j)
          have hac : plannableOrder ord ac = .completion j := Equiv.apply_symm_apply _ _
          rw [← Event.ofPlannable_completion, ← hac, posOf_plannableOrder_le_iff, Fin.le_def]
          dsimp only; omega
        have hzf := hsol.printed.zero_finish j ir
        rw [hsol.a_eq_zero_of_posOf_le hpos_le, zero_mul] at hzf
        exact le_antisymm hzf (hsol.printed.p_nonneg j ir)
      · have hpos_lt : posOf ord (.ofPlannable ir) < posOf ord (.start j) := by
          let as_pos := (plannableOrder ord).symm (.start j)
          have has : plannableOrder ord as_pos = .start j := Equiv.apply_symm_apply _ _
          rw [← Event.ofPlannable_start, ← has, posOf_plannableOrder_lt_iff, Fin.lt_def]
          dsimp only; omega
        have hzs := hsol.printed.zero_start j ir
        rw [hsol.a_eq_one_of_posOf_lt hpos_lt, sub_self, zero_mul] at hzs
        exact le_antisymm hzs (hsol.printed.p_nonneg j ir)
    · let i := plannableOrder ord ⟨r.1, by omega⟩
      let i' := plannableOrder ord ⟨r.1 + 1, by omega⟩
      have hlt_pos := hstep_pos r
      have hne : i ≠ i' := fun heq ↦ by dsimp only [i, i'] at heq; exact lt_irrefl _ (heq ▸ hlt_pos)
      have hb1 : sol.b i i' = 1 := (hsol.b_eq_one_iff hne).mpr ⟨r, rfl, rfl⟩
      rw [jobActiveInInterval_iff] at hact
      have hpos_s : posOf ord (.start j) < posOf ord (.ofPlannable i') := by
        let as_pos := (plannableOrder ord).symm (.start j)
        have has : plannableOrder ord as_pos = .start j := Equiv.apply_symm_apply _ _
        rw [← Event.ofPlannable_start, ← has, posOf_plannableOrder_lt_iff, Fin.lt_def]
        dsimp only; omega
      have hpos_c : posOf ord (.ofPlannable i) < posOf ord (.completion j) := by
        let ac_pos := (plannableOrder ord).symm (.completion j)
        have hac : plannableOrder ord ac_pos = .completion j := Equiv.apply_symm_apply _ _
        rw [← Event.ofPlannable_completion, ← hac, posOf_plannableOrder_lt_iff, Fin.lt_def]
        dsimp only; omega
      have hlo := hsol.printed.lower_bound j hne
      have hup := hsol.printed.upper_bound j hne
      rw [hb1, hsol.a_eq_one_of_posOf_lt hpos_s, hsol.a_eq_one_of_posOf_lt hpos_c, sub_self,
        zero_mul, sub_zero, sub_zero, sub_zero, ← hpt i', ← hpt i, ← resourceIntervalRight_def,
        ← resourceIntervalLeft_def] at hlo
      rw [hsol.a_eq_zero_of_posOf_le hlt_pos.le, mul_zero, add_zero, ← hpt i', ← hpt i,
        ← resourceIntervalRight_def, ← resourceIntervalLeft_def] at hup
      exact ⟨hlo, hup⟩
    · have hlt_pos := hstep_pos r
      have hne : plannableOrder ord ⟨r.1, by omega⟩ ≠ plannableOrder ord ⟨r.1 + 1, by omega⟩ :=
        fun heq ↦ lt_irrefl _ (heq ▸ hlt_pos)
      have hcap := hsol.printed.interval_capacity hne
      rwa [hsol.a_eq_zero_of_posOf_le hlt_pos.le, mul_zero, add_zero, ← hpt, ← hpt,
        ← resourceIntervalRight_def, ← resourceIntervalLeft_def] at hcap
  · rw [totalStepCost_def, milpObjective_of_one_le cost sol hk]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [jobStepCost_eq_weight_zero_add cost hk j (S.completionTime j)]
    simp only [S, mkPiecewiseConstantSchedule_completionTime, c]
    refine add_le_add_right (Finset.sum_le_sum fun m _ ↦ ?_) _
    split_ifs with hlt
    · have hpos : posOf ord (.jump j m) < posOf ord (.completion j) := by
        by_contra hnot
        have hle := hsol.t_le_of_posOf_lt (lt_of_le_of_ne (not_lt.mp hnot) (by simp))
        rw [hsol.printed.t_jump j m] at hle
        linarith
      rw [hsol.a_eq_one_of_posOf_lt hpos, mul_one]
    · exact mul_nonneg (hw j ⟨m.1 + 1, by omega⟩) (hsol.printed.a_nonneg _ _)

/-! ### Explicit Big-`M` Bound and Canonical Tie-Breaking Event Order -/

/-- Explicit sufficient big-`M` constant for the event-based MILP formulation on `(inst, cost)`,
bounding plannable out-degrees `2 * n`, cumulative job energy requirements, and capacity-scaled
time-horizon differences across deadlines and jump points. -/
noncomputable def sufficientBigM {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) : ℝ :=
  1 + (2 * n : ℝ) + (∑ j : Fin n, inst.energyReq j) +
    (1 + inst.capacity) *
      ((∑ j : Fin n, inst.deadline j) + ∑ j : Fin n, ∑ m : Fin (k - 1), |cost.jumpPoint j m|)

theorem sufficientBigM_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) :
    sufficientBigM inst cost =
      1 + (2 * n : ℝ) + (∑ j : Fin n, inst.energyReq j) +
        (1 + inst.capacity) *
          ((∑ j : Fin n, inst.deadline j) +
            ∑ j : Fin n, ∑ m : Fin (k - 1), |cost.jumpPoint j m|) := by rfl

/-- On any well-formed GCECSP instance, `sufficientBigM inst cost` is strictly positive. -/
theorem sufficientBigM_pos {n k : ℕ} {inst : GCECSPInstance n} (hwf : IsWellFormed inst)
    (cost : StepwiseCostParams n k) : 0 < sufficientBigM inst cost := by
  rw [sufficientBigM_def]
  have he : 0 ≤ ∑ j : Fin n, inst.energyReq j :=
    Finset.sum_nonneg fun j _ ↦ (hwf.energyReq_pos j).le
  have hd : 0 ≤ ∑ j : Fin n, inst.deadline j :=
    Finset.sum_nonneg fun j _ ↦ (hwf.releaseTime_nonneg j).trans (hwf.releaseTime_lt_deadline j).le
  have hj : 0 ≤ ∑ j : Fin n, ∑ m : Fin (k - 1), |cost.jumpPoint j m| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcap := hwf.capacity_nonneg
  have hn : (0 : ℝ) ≤ 2 * n := by positivity
  nlinarith

/-- On any well-formed GCECSP instance, `sufficientBigM inst cost` is nonnegative. -/
theorem sufficientBigM_nonneg {n k : ℕ} {inst : GCECSPInstance n} (hwf : IsWellFormed inst)
    (cost : StepwiseCostParams n k) : 0 ≤ sufficientBigM inst cost :=
  (sufficientBigM_pos hwf cost).le

private def eventTieRank {n k : ℕ} : Event n k → ℕ
  | .start _ => 0
  | .completion _ => 1
  | .jump _ _ => 2

private noncomputable def eventSortKey {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) (ev : Event n k) : ℝ ×ₗ ℕ ×ₗ ℕ :=
  toLex (eventTime cost S ev, toLex (eventTieRank ev, (eventEquivFin n k ev).1))

private lemma eventSortKey_injective {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) : Function.Injective (eventSortKey cost S) := by
  intro u v h
  have hval : (eventEquivFin n k u).1 = (eventEquivFin n k v).1 :=
    congrArg (fun x ↦ (ofLex (ofLex x).2).2) h
  exact (eventEquivFin n k).injective (Fin.ext hval)

/-- Canonical tie-breaking `EventOrder` associated with a continuous-time schedule `S` and cost
parameters `cost`, sorting events lexicographically by timestamp, event-kind rank (`start` before
`completion` before `jump`), and canonical event index. -/
noncomputable def scheduleEventOrder {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) : EventOrder n k :=
  (Tuple.sort (fun i ↦ eventSortKey cost S ((eventEquivFin n k).symm i))).trans
    (eventEquivFin n k).symm

theorem scheduleEventOrder_def {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) :
    scheduleEventOrder cost S =
      (Tuple.sort (fun i ↦
        toLex (eventTime cost S ((eventEquivFin n k).symm i),
          toLex (match (eventEquivFin n k).symm i with
            | .start _ => 0 | .completion _ => 1 | .jump _ _ => 2,
            (eventEquivFin n k ((eventEquivFin n k).symm i)).1)))).trans
        (eventEquivFin n k).symm := by rfl

private lemma strictMono_eventSortKey_scheduleEventOrder {n k : ℕ}
    (cost : StepwiseCostParams n k) (S : ContinuousSchedule n) :
    StrictMono (fun e ↦ eventSortKey cost S (scheduleEventOrder cost S e)) := by
  let f : Fin (2 * n + n * (k - 1)) → ℝ ×ₗ ℕ ×ₗ ℕ :=
    fun i ↦ eventSortKey cost S ((eventEquivFin n k).symm i)
  exact (Tuple.monotone_sort f).strictMono_of_injective <|
    ((eventSortKey_injective cost S).comp (eventEquivFin n k).symm.injective).comp
      (Tuple.sort f).injective

private lemma posOf_scheduleEventOrder_lt_iff {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) {u v : Event n k} :
    posOf (scheduleEventOrder cost S) u < posOf (scheduleEventOrder cost S) v ↔
      eventSortKey cost S u < eventSortKey cost S v := by
  let ord := scheduleEventOrder cost S
  have hu : ord (posOf ord u) = u := by rw [posOf_def]; exact ord.apply_symm_apply u
  have hv : ord (posOf ord v) = v := by rw [posOf_def]; exact ord.apply_symm_apply v
  conv_rhs => rw [← hu, ← hv]
  exact (strictMono_eventSortKey_scheduleEventOrder cost S).lt_iff_lt.symm

/-- Every continuous-time schedule `S` follows its canonical tie-breaking event order
`scheduleEventOrder cost S`. -/
theorem followsEventOrder_scheduleEventOrder {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) : FollowsEventOrder cost (scheduleEventOrder cost S) S := by
  rw [followsEventOrder_iff]
  intro u v hpos
  have hlt := (posOf_scheduleEventOrder_lt_iff cost S).mp hpos
  dsimp only [eventSortKey] at hlt
  rw [Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with h1 | ⟨h1, _⟩ <;> linarith

/-- Every continuous-time schedule `S` satisfies `StrictlyFollowsJumps` with respect to its
canonical tie-breaking event order `scheduleEventOrder cost S`, placing ties `K_j^m = C_j` strictly
after `.completion j`. -/
theorem strictlyFollowsJumps_scheduleEventOrder {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) : StrictlyFollowsJumps cost (scheduleEventOrder cost S) S := by
  rw [strictlyFollowsJumps_iff]
  intro j m hpos
  have hlt := (posOf_scheduleEventOrder_lt_iff cost S).mp hpos
  dsimp only [eventSortKey, eventTieRank] at hlt
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex] at hlt
  simp only [eventTime_jump, eventTime_completion] at hlt
  rcases hlt with h1 | ⟨_, h2 | ⟨h2, _⟩⟩
  · exact h1
  · omega
  · omega

/-! ### Repaired MILP Completeness and Optimal Objective Equivalence -/

private lemma card_fin_gt' {m : ℕ} (r : Fin m) :
    (Finset.univ.filter fun s : Fin m ↦ r < s).card = m - 1 - r.1 := by
  let emb : Fin m ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hmap : (Finset.univ.filter fun s : Fin m ↦ r < s).map emb = Finset.Ico (r.1 + 1) m := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      emb, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨s, hrs, hsx⟩ ↦ ⟨by omega, hsx ▸ s.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map, Nat.card_Ico] at hc; omega

private lemma card_fin_lt_pred (n : ℕ) :
    (Finset.univ.filter fun a : Fin (2 * n) ↦ a.1 < 2 * n - 1).card = 2 * n - 1 := by
  let emb : Fin (2 * n) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hmap : (Finset.univ.filter fun a : Fin (2 * n) ↦ a.1 < 2 * n - 1).map emb =
      Finset.Ico 0 (2 * n - 1) := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      emb, Function.Embedding.coeFn_mk, Nat.zero_le]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map, Nat.card_Ico, Nat.sub_zero] at hc; exact hc

/-- Completeness of the repaired MILP formulation: for any well-formed instance `inst`, well-formed
step-wise cost parameters `cost`, feasible continuous-time schedule `S`, and big-`M` parameter
`M ≥ sufficientBigM inst cost`, interval averaging along `scheduleEventOrder cost S` yields a
feasible solution `sol` of `IsMILPFeasible inst cost M` with
`milpObjective cost sol = totalStepCost cost S`. -/
theorem exists_isMILPFeasible_of_isFeasibleSchedule {n k : ℕ}
    {inst : GCECSPInstance n} {cost : StepwiseCostParams n k} {M : ℝ}
    {S : ContinuousSchedule n} (hwf : IsWellFormed inst) (hwfc : IsWellFormedCost inst cost)
    (hfeas : IsFeasibleSchedule inst S) (hM : sufficientBigM inst cost ≤ M) :
    ∃ sol : MILPSolution n k,
      IsMILPFeasible inst cost M sol ∧ milpObjective cost sol = totalStepCost cost S := by
  let ord := scheduleEventOrder cost S
  have hord : FollowsEventOrder cost ord S := followsEventOrder_scheduleEventOrder cost S
  have hstrict : StrictlyFollowsJumps cost ord S := strictlyFollowsJumps_scheduleEventOrder cost S
  have hmono := hord.plannableTime_mono
  let pInt : Fin n → Fin (2 * n - 1) → ℝ :=
    fun j r ↦ ∫ τ in resourceInterval ord S r, S.profile j τ
  let sol : MILPSolution n k :=
    { t := eventTime cost S
      p := fun j i ↦
        if ha : ((plannableOrder ord).symm i).1 < 2 * n - 1 then
          pInt j ⟨((plannableOrder ord).symm i).1, ha⟩
        else 0
      a := fun u v ↦ if posOf ord u < posOf ord v then 1 else 0
      b := fun i i' ↦
        if ((plannableOrder ord).symm i').1 = ((plannableOrder ord).symm i).1 + 1 then 1 else 0 }
  let H : ℝ := (∑ j : Fin n, inst.deadline j) +
    ∑ j : Fin n, ∑ m : Fin (k - 1), |cost.jumpPoint j m|
  have hH_nn : 0 ≤ H := by
    refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact (hwf.releaseTime_nonneg j).trans (hwf.releaseTime_lt_deadline j).le
  have hdead_le_H : ∀ j : Fin n, inst.deadline j ≤ H := fun j ↦ by
    have h1 : inst.deadline j ≤ ∑ j' : Fin n, inst.deadline j' :=
      Finset.single_le_sum
        (fun j' _ ↦ (hwf.releaseTime_nonneg j').trans (hwf.releaseTime_lt_deadline j').le)
        (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j' : Fin n, ∑ m : Fin (k - 1), |cost.jumpPoint j' m| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have ht_bds : ∀ ev : Event n k, 0 ≤ sol.t ev ∧ sol.t ev ≤ H := fun ev ↦ by
    cases ev with
    | start j =>
      dsimp only [sol]; rw [eventTime_start]
      exact ⟨(hwf.releaseTime_nonneg j).trans (hfeas.release_le_start j),
        (hfeas.start_le_completion j).trans
          ((hfeas.completion_le_deadline j).trans (hdead_le_H j))⟩
    | completion j =>
      dsimp only [sol]; rw [eventTime_completion]
      exact ⟨(hwf.releaseTime_nonneg j).trans
          ((hfeas.release_le_start j).trans (hfeas.start_le_completion j)),
        (hfeas.completion_le_deadline j).trans (hdead_le_H j)⟩
    | jump j m =>
      dsimp only [sol]; rw [eventTime_jump]
      have hmin := hwfc.minCompletion_lt_jumpPoint j m
      have hdiv := div_pos (hwf.energyReq_pos j) (hwf.upperRate_pos j)
      have hr := hwf.releaseTime_nonneg j
      exact ⟨by linarith, (hwfc.jumpPoint_lt_deadline j m).le.trans (hdead_le_H j)⟩
  have hM_def : 1 + (2 * n : ℝ) + (∑ j : Fin n, inst.energyReq j) +
      (1 + inst.capacity) * H ≤ M := by rwa [sufficientBigM_def] at hM
  have henergy_nn : 0 ≤ ∑ j : Fin n, inst.energyReq j :=
    Finset.sum_nonneg fun j _ ↦ (hwf.energyReq_pos j).le
  have hM_pos : 0 < M := lt_of_lt_of_le (sufficientBigM_pos hwf cost) hM
  have hpInt_nn : ∀ j r, 0 ≤ pInt j r := fun j r ↦
    MeasureTheory.setIntegral_nonneg (measurableSet_resourceInterval ord S r) fun t _ ↦
      hfeas.profile_nonneg (hwf.lowerRate_nonneg j) t
  have hp_nn : ∀ j i, 0 ≤ sol.p j i := fun j i ↦ by
    dsimp only [sol]; split_ifs with ha
    · exact hpInt_nn j ⟨_, ha⟩
    · exact le_rfl
  have hpInt_sum : ∀ j : Fin n, (∑ r : Fin (2 * n - 1), pInt j r) = inst.energyReq j := fun j ↦ by
    have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
    have hunion : (∑ r, pInt j r) = ∫ τ in ⋃ r, resourceInterval ord S r, S.profile j τ :=
      (MeasureTheory.integral_iUnion_fintype (measurableSet_resourceInterval ord S)
        (pairwise_disjoint_resourceInterval hmono)
        fun _ ↦ (hfeas.integrable_profile j).integrableOn).symm
    have hsub : Set.Ico (S.startTime j) (S.completionTime j) ⊆
        Set.Ico (plannableTime S (plannableOrder ord ⟨0, by omega⟩))
          (plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩)) := by
      intro τ hτ
      let a_s := (plannableOrder ord).symm (.start j)
      let a_c := (plannableOrder ord).symm (.completion j)
      have hs : plannableTime S (plannableOrder ord ⟨0, by omega⟩) ≤ S.startTime j := by
        have hm := hmono (Fin.le_def.mpr (Nat.zero_le a_s.1) : (⟨0, by omega⟩ : Fin (2 * n)) ≤ a_s)
        dsimp only [a_s] at hm
        rwa [Equiv.apply_symm_apply, plannableTime_start] at hm
      have hc : S.completionTime j ≤
          plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩) := by
        have hm := hmono (Fin.le_def.mpr (by dsimp only; have := a_c.2; omega) :
          a_c ≤ (⟨2 * n - 1, by omega⟩ : Fin (2 * n)))
        dsimp only [a_c] at hm
        rwa [Equiv.apply_symm_apply, plannableTime_completion] at hm
      exact ⟨hs.trans hτ.1, hτ.2.trans_le hc⟩
    rw [hunion, iUnion_resourceInterval_eq_Ico hn hmono]
    let big := Set.Ico (plannableTime S (plannableOrder ord ⟨0, by omega⟩))
      (plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩))
    have hbig_compl : (∫ τ in bigᶜ, S.profile j τ) = 0 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico.compl
        fun τ hτ ↦ hfeas.zero_of_notMem_Ico j fun hm ↦ hτ (hsub hm)]; simp
    have hadd := MeasureTheory.integral_add_compl (s := big) measurableSet_Ico
      (hfeas.integrable_profile j)
    rwa [hbig_compl, add_zero, hfeas.total_energy j] at hadd
  have hp_sum : ∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j := fun j ↦ by
    have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
    let castEq : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := finCongr (by omega)
    rw [← Equiv.sum_comp (plannableOrder ord), ← Equiv.sum_comp castEq, Fin.sum_univ_castSucc]
    have hlast : sol.p j (plannableOrder ord (castEq (Fin.last (2 * n - 1)))) = 0 := by
      dsimp only [sol]; rw [Equiv.symm_apply_apply]
      have hval : (castEq (Fin.last (2 * n - 1))).1 = 2 * n - 1 := by simp [castEq]
      simp [hval]
    rw [hlast, add_zero, ← hpInt_sum j]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [sol]; rw [Equiv.symm_apply_apply]
    have hval : (castEq r.castSucc).1 = r.1 := by simp [castEq]
    simp [hval]
  have hp_le_req : ∀ j i, sol.p j i ≤ inst.energyReq j := fun j i ↦ by
    rw [← hp_sum j]
    exact Finset.single_le_sum (fun i' _ ↦ hp_nn j i') (Finset.mem_univ i)
  have hp_le_tot : ∀ j i, sol.p j i ≤ ∑ j' : Fin n, inst.energyReq j' := fun j i ↦
    (hp_le_req j i).trans <|
      Finset.single_le_sum (fun j' _ ↦ (hwf.energyReq_pos j').le) (Finset.mem_univ j)
  have hpInt_inact : ∀ j r, ¬ JobActiveInInterval ord j r → pInt j r = 0 := fun j r hnot ↦ by
    dsimp only [pInt]
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_resourceInterval ord S r) fun τ hτ ↦
      hfeas.zero_of_notMem_Ico j <| Set.disjoint_left.mp
        (disjoint_resourceInterval_of_not_jobActiveInInterval hmono hnot) hτ]; simp
  have hpInt_act : ∀ j r, JobActiveInInterval ord j r →
      inst.lowerRate j * (resourceIntervalRight ord S r - resourceIntervalLeft ord S r) ≤
        pInt j r ∧
      pInt j r ≤ inst.upperRate j *
        (resourceIntervalRight ord S r - resourceIntervalLeft ord S r) := fun j r hact ↦ by
    have hsub := hact.subset_Ico hmono
    rw [resourceInterval_def] at hsub
    dsimp only [pInt]; rw [resourceInterval_def]
    exact ⟨mul_sub_le_setIntegral_Ico' (resourceIntervalLeft_le_right_of_mono hmono r)
        (hfeas.integrable_profile j).integrableOn
        fun _ hτ ↦ hfeas.lowerRate_le_profile j (hsub hτ),
      setIntegral_Ico_le_mul_sub' (resourceIntervalLeft_le_right_of_mono hmono r)
        (hfeas.integrable_profile j).integrableOn
        fun _ hτ ↦ hfeas.profile_le_upperRate j (hsub hτ)⟩
  have hpInt_upper_all : ∀ j r, pInt j r ≤
      inst.upperRate j * (resourceIntervalRight ord S r - resourceIntervalLeft ord S r) :=
    fun j r ↦ by
      by_cases hact : JobActiveInInterval ord j r
      · exact (hpInt_act j r hact).2
      · rw [hpInt_inact j r hact]
        exact mul_nonneg (hwf.upperRate_pos j).le
          (sub_nonneg.mpr (resourceIntervalLeft_le_right_of_mono hmono r))
  have hpInt_cap : ∀ r, (∑ j : Fin n, pInt j r) ≤
      inst.capacity * (resourceIntervalRight ord S r - resourceIntervalLeft ord S r) := fun r ↦ by
    dsimp only [pInt]
    simp only [resourceInterval_def]
    rw [← MeasureTheory.integral_finsetSum Finset.univ
      fun j _ ↦ (hfeas.integrable_profile j).integrableOn]
    exact setIntegral_Ico_le_mul_sub' (resourceIntervalLeft_le_right_of_mono hmono r)
      (MeasureTheory.integrable_finsetSum Finset.univ
        fun j _ ↦ (hfeas.integrable_profile j).integrableOn)
      fun τ _ ↦ hfeas.sum_profile_le_capacity τ
  have hscore : ∀ i : PlannableEvent n,
      (∑ i'' : PlannableEvent n, sol.a (.ofPlannable i) (.ofPlannable i'')) =
        ((2 * n - 1 - ((plannableOrder ord).symm i).1 : ℕ) : ℝ) := fun i ↦ by
    let r := (plannableOrder ord).symm i
    have hr : plannableOrder ord r = i := (plannableOrder ord).apply_symm_apply i
    rw [← Equiv.sum_comp (plannableOrder ord)]
    have hcongr :
        (∑ s : Fin (2 * n), sol.a (.ofPlannable i) (.ofPlannable (plannableOrder ord s))) =
          ∑ s : Fin (2 * n), if r < s then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [sol]; rw [← hr]; simp only [posOf_plannableOrder_lt_iff]
    rw [hcongr, Finset.sum_boole, card_fin_gt' r]
  refine ⟨sol, isMILPFeasible_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [isPrintedMILPFeasible_iff]
    refine ⟨?_, ?_, ?_, hp_sum, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hp_nn, ?_, ?_, ?_, ?_, ?_⟩
    · -- Eq. (2): event-time ordering
      intro u v hne
      have ha_val : sol.a v u = if posOf ord v < posOf ord u then 1 else 0 := rfl
      rw [ha_val]
      split_ifs with hlt
      · have hn_nn : (0 : ℝ) ≤ 2 * n := by positivity
        nlinarith [(ht_bds u).2, (ht_bds v).1, hwf.capacity_nonneg]
      · have huv : posOf ord u < posOf ord v :=
          lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ hne (posOf_inj.mp heq)
        dsimp only [sol]
        linarith [hord.eventTime_le_of_posOf_le huv.le]
    · -- Eq. (3): deadline
      intro j; simpa [sol] using hfeas.completion_le_deadline j
    · -- Eq. (4): release time
      intro j; simpa [sol] using hfeas.release_le_start j
    · -- Eq. (6): lower rate bound
      intro j i i' _
      by_cases hall : ((plannableOrder ord).symm i').1 = ((plannableOrder ord).symm i).1 + 1 ∧
          posOf ord (.start j) < posOf ord (.ofPlannable i') ∧
          posOf ord (.ofPlannable i) < posOf ord (.completion j)
      · rcases hall with ⟨hb_eq, hs_lt, hc_lt⟩
        have hi'_lt := ((plannableOrder ord).symm i').2
        have ha : ((plannableOrder ord).symm i).1 < 2 * n - 1 := by omega
        let r : Fin (2 * n - 1) := ⟨((plannableOrder ord).symm i).1, ha⟩
        have hact : JobActiveInInterval ord j r := by
          rw [jobActiveInInterval_iff]
          have hs_idx : ((plannableOrder ord).symm (.start j)).1 <
              ((plannableOrder ord).symm i').1 := by
            have := (posOf_plannableOrder_lt_iff ord
              (a := (plannableOrder ord).symm (.start j))
              (b := (plannableOrder ord).symm i')).mp
              (by simpa [Equiv.apply_symm_apply] using hs_lt)
            exact Fin.lt_def.mp this
          have hc_idx : ((plannableOrder ord).symm i).1 <
              ((plannableOrder ord).symm (.completion j)).1 := by
            have := (posOf_plannableOrder_lt_iff ord
              (a := (plannableOrder ord).symm i)
              (b := (plannableOrder ord).symm (.completion j))).mp
              (by simpa [Equiv.apply_symm_apply] using hc_lt)
            exact Fin.lt_def.mp this
          dsimp only [r]; omega
        have hlo := (hpInt_act j r hact).1
        have hleft : resourceIntervalLeft ord S r = sol.t (.ofPlannable i) := by
          rw [resourceIntervalLeft_def]
          have hfin : (⟨r.1, by omega⟩ : Fin (2 * n)) = (plannableOrder ord).symm i := Fin.ext rfl
          rw [hfin, Equiv.apply_symm_apply]; simp [sol]
        have hright : resourceIntervalRight ord S r = sol.t (.ofPlannable i') := by
          rw [resourceIntervalRight_def]
          have hfin : (⟨r.1 + 1, by omega⟩ : Fin (2 * n)) = (plannableOrder ord).symm i' :=
            Fin.ext hb_eq.symm
          rw [hfin, Equiv.apply_symm_apply]; simp [sol]
        rw [hleft, hright] at hlo
        have hb1 : sol.b i i' = 1 := by simp [sol, hb_eq]
        have ha1 : sol.a (.start j) (.ofPlannable i') = 1 := by simp [sol, hs_lt]
        have ha2 : sol.a (.ofPlannable i) (.completion j) = 1 := by simp [sol, hc_lt]
        have hp_eq : sol.p j i = pInt j r := by simp [sol, ha, r]
        rw [hb1, ha1, ha2, hp_eq]; linarith
      · have hpen : 1 ≤ (1 - sol.b i i') + (1 - sol.a (.start j) (.ofPlannable i')) +
            (1 - sol.a (.ofPlannable i) (.completion j)) := by
          dsimp only [sol]
          split_ifs with hb_eq hs_lt hc_lt
          · exact absurd ⟨hb_eq, hs_lt, hc_lt⟩ hall
          all_goals norm_num
        have hdt : sol.t (.ofPlannable i') - sol.t (.ofPlannable i) ≤ H := by
          linarith [(ht_bds (.ofPlannable i')).2, (ht_bds (.ofPlannable i)).1]
        have hlr_le : inst.lowerRate j ≤ inst.capacity :=
          (hwf.lowerRate_le_upperRate j).trans (hwf.upperRate_le_capacity j)
        have hlr_nn := hwf.lowerRate_nonneg j
        have hprod : inst.lowerRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) ≤
            inst.capacity * H := by
          rcases le_or_gt 0 (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) with hnn | hneg
          · exact (mul_le_mul hlr_le hdt hnn hwf.capacity_nonneg)
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hlr_nn hneg.le)
              (mul_nonneg hwf.capacity_nonneg hH_nn)
        have hp0 := hp_nn j i
        have hn_nn : (0 : ℝ) ≤ 2 * n := by positivity
        nlinarith
    · -- Eq. (7): upper rate bound
      intro j i i' hne
      by_cases hrev : posOf ord (.ofPlannable i') < posOf ord (.ofPlannable i)
      · have ha1 : sol.a (.ofPlannable i') (.ofPlannable i) = 1 := by simp [sol, hrev]
        have hdt : -H ≤ sol.t (.ofPlannable i') - sol.t (.ofPlannable i) := by
          linarith [(ht_bds (.ofPlannable i')).1, (ht_bds (.ofPlannable i)).2]
        have hur_le := hwf.upperRate_le_capacity j
        have hur_nn := (hwf.upperRate_pos j).le
        have hprod : -inst.capacity * H ≤
            inst.upperRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) := by
          rcases le_or_gt 0 (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) with hnn | hneg
          · exact le_trans (by nlinarith [hwf.capacity_nonneg]) (mul_nonneg hur_nn hnn)
          · nlinarith
        have hp_le := hp_le_tot j i
        have hn_nn : (0 : ℝ) ≤ 2 * n := by positivity
        rw [ha1, mul_one]; linarith
      · have ha0 : sol.a (.ofPlannable i') (.ofPlannable i) = 0 := by simp [sol, hrev]
        have hf : posOf ord (.ofPlannable i) < posOf ord (.ofPlannable i') :=
          lt_of_le_of_ne (not_lt.mp hrev) fun heq ↦
            hne (Event.ofPlannable_inj.mp (posOf_inj.mp heq))
        let a := (plannableOrder ord).symm i
        let b := (plannableOrder ord).symm i'
        have hab : a < b := (posOf_plannableOrder_lt_iff ord).mp
          (by simpa [a, b, Equiv.apply_symm_apply] using hf)
        have ha_lt : a.1 < 2 * n - 1 := by have := b.2; have := Fin.lt_def.mp hab; omega
        let r : Fin (2 * n - 1) := ⟨a.1, ha_lt⟩
        have hp_eq : sol.p j i = pInt j r := by simp [sol, a, ha_lt, r]
        have hup := hpInt_upper_all j r
        have hleft : resourceIntervalLeft ord S r = sol.t (.ofPlannable i) := by
          rw [resourceIntervalLeft_def]
          have hfin : (⟨r.1, by omega⟩ : Fin (2 * n)) = a := Fin.ext rfl
          rw [hfin, Equiv.apply_symm_apply]; simp [sol]
        have hright_le : resourceIntervalRight ord S r ≤ sol.t (.ofPlannable i') := by
          rw [resourceIntervalRight_def]
          have hle_idx : (⟨r.1 + 1, by omega⟩ : Fin (2 * n)) ≤ b := by
            rw [Fin.le_def]; dsimp only [r]; have := Fin.lt_def.mp hab; omega
          have hm := hmono hle_idx
          dsimp only [b] at hm
          rwa [Equiv.apply_symm_apply, ← eventTime_ofPlannable cost S i'] at hm
        rw [ha0, mul_zero, add_zero, hp_eq]
        exact hup.trans <| mul_le_mul_of_nonneg_left
          (by linarith [hleft, hright_le]) (hwf.upperRate_pos j).le
    · -- Eq. (8): zero after finish
      intro j i
      by_cases hlt : posOf ord (.ofPlannable i) < posOf ord (.completion j)
      · have ha1 : sol.a (.ofPlannable i) (.completion j) = 1 := by simp [sol, hlt]
        have hn_nn : (0 : ℝ) ≤ 2 * n := by positivity
        rw [ha1, one_mul]; nlinarith [hp_le_tot j i, hwf.capacity_nonneg]
      · have ha0 : sol.a (.ofPlannable i) (.completion j) = 0 := by simp [sol, hlt]
        rw [ha0, zero_mul]
        dsimp only [sol]; split_ifs with ha
        · have hnot : ¬ JobActiveInInterval ord j ⟨((plannableOrder ord).symm i).1, ha⟩ := by
            rw [jobActiveInInterval_iff]; intro ⟨_, h2⟩; dsimp only at h2
            have hc_le : ((plannableOrder ord).symm (.completion j)).1 ≤
                ((plannableOrder ord).symm i).1 := by
              have := (posOf_plannableOrder_le_iff ord
                (a := (plannableOrder ord).symm (.completion j))
                (b := (plannableOrder ord).symm i)).mp
                (by simpa [Equiv.apply_symm_apply] using not_lt.mp hlt)
              exact Fin.le_def.mp this
            omega
          rw [hpInt_inact j _ hnot]
        · exact le_rfl
    · -- Eq. (9): zero before start
      intro j i
      by_cases hlt : posOf ord (.ofPlannable i) < posOf ord (.start j)
      · have ha1 : sol.a (.ofPlannable i) (.start j) = 1 := by simp [sol, hlt]
        rw [ha1, sub_self, zero_mul]
        dsimp only [sol]; split_ifs with ha
        · have hnot : ¬ JobActiveInInterval ord j ⟨((plannableOrder ord).symm i).1, ha⟩ := by
            rw [jobActiveInInterval_iff]; intro ⟨h1, _⟩; dsimp only at h1
            have hi_lt : ((plannableOrder ord).symm i).1 <
                ((plannableOrder ord).symm (.start j)).1 := by
              have := (posOf_plannableOrder_lt_iff ord
                (a := (plannableOrder ord).symm i)
                (b := (plannableOrder ord).symm (.start j))).mp
                (by simpa [Equiv.apply_symm_apply] using hlt)
              exact Fin.lt_def.mp this
            omega
          rw [hpInt_inact j _ hnot]
        · exact le_rfl
      · have ha0 : sol.a (.ofPlannable i) (.start j) = 0 := by simp [sol, hlt]
        have hn_nn : (0 : ℝ) ≤ 2 * n := by positivity
        rw [ha0, sub_zero, one_mul]; nlinarith [hp_le_tot j i, hwf.capacity_nonneg]
    · -- Eq. (10): interval capacity
      intro i i' hne
      by_cases hrev : posOf ord (.ofPlannable i') < posOf ord (.ofPlannable i)
      · have ha1 : sol.a (.ofPlannable i') (.ofPlannable i) = 1 := by simp [sol, hrev]
        have hsum_le : (∑ j : Fin n, sol.p j i) ≤ ∑ j : Fin n, inst.energyReq j :=
          Finset.sum_le_sum fun j _ ↦ hp_le_req j i
        have hdt : -H ≤ sol.t (.ofPlannable i') - sol.t (.ofPlannable i) := by
          linarith [(ht_bds (.ofPlannable i')).1, (ht_bds (.ofPlannable i)).2]
        have hn_nn : (0 : ℝ) ≤ 2 * n := by positivity
        rw [ha1, mul_one]; nlinarith [hwf.capacity_nonneg]
      · have ha0 : sol.a (.ofPlannable i') (.ofPlannable i) = 0 := by simp [sol, hrev]
        have hf : posOf ord (.ofPlannable i) < posOf ord (.ofPlannable i') :=
          lt_of_le_of_ne (not_lt.mp hrev) fun heq ↦
            hne (Event.ofPlannable_inj.mp (posOf_inj.mp heq))
        let a := (plannableOrder ord).symm i
        let b := (plannableOrder ord).symm i'
        have hab : a < b := (posOf_plannableOrder_lt_iff ord).mp
          (by simpa [a, b, Equiv.apply_symm_apply] using hf)
        have ha_lt : a.1 < 2 * n - 1 := by have := b.2; have := Fin.lt_def.mp hab; omega
        let r : Fin (2 * n - 1) := ⟨a.1, ha_lt⟩
        have hsum_eq : (∑ j : Fin n, sol.p j i) = ∑ j : Fin n, pInt j r :=
          Finset.sum_congr rfl fun j _ ↦ by simp [sol, a, ha_lt, r]
        have hleft : resourceIntervalLeft ord S r = sol.t (.ofPlannable i) := by
          rw [resourceIntervalLeft_def]
          have hfin : (⟨r.1, by omega⟩ : Fin (2 * n)) = a := Fin.ext rfl
          rw [hfin, Equiv.apply_symm_apply]; simp [sol]
        have hright_le : resourceIntervalRight ord S r ≤ sol.t (.ofPlannable i') := by
          rw [resourceIntervalRight_def]
          have hle_idx : (⟨r.1 + 1, by omega⟩ : Fin (2 * n)) ≤ b := by
            rw [Fin.le_def]; dsimp only [r]; have := Fin.lt_def.mp hab; omega
          have hm := hmono hle_idx
          dsimp only [b] at hm
          rwa [Equiv.apply_symm_apply, ← eventTime_ofPlannable cost S i'] at hm
        rw [ha0, mul_zero, add_zero, hsum_eq]
        exact (hpInt_cap r).trans <| mul_le_mul_of_nonneg_left
          (by linarith [hleft, hright_le]) hwf.capacity_nonneg
    · -- Eq. (11): exclusive order
      intro u v hlt
      have hne : u ≠ v := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
      have hp_ne : posOf ord u ≠ posOf ord v := fun heq ↦ hne (posOf_inj.mp heq)
      dsimp only [sol]
      rcases lt_or_gt_of_ne hp_ne with h1 | h2
      · simp [h1, not_lt_of_gt h1]
      · simp [h2, not_lt_of_gt h2]
    · -- Eq. (12): successor upper
      intro i i' _
      rw [Finset.sum_sub_distrib, hscore i, hscore i']
      by_cases hb_eq : ((plannableOrder ord).symm i').1 = ((plannableOrder ord).symm i).1 + 1
      · have hb1 : sol.b i i' = 1 := by simp [sol, hb_eq]
        have hi'_lt := ((plannableOrder ord).symm i').2
        have hnat : (2 * n - 1 - ((plannableOrder ord).symm i).1 : ℕ) =
            (2 * n - 1 - ((plannableOrder ord).symm i').1 : ℕ) + 1 := by omega
        rw [hb1, hnat]; push_cast; linarith
      · have hb0 : sol.b i i' = 0 := by simp [sol, hb_eq]
        have h1 : ((2 * n - 1 - ((plannableOrder ord).symm i).1 : ℕ) : ℝ) ≤ (2 * n : ℝ) := by
          exact_mod_cast (by omega : 2 * n - 1 - ((plannableOrder ord).symm i).1 ≤ 2 * n)
        have h2 : 0 ≤ ((2 * n - 1 - ((plannableOrder ord).symm i').1 : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        rw [hb0]; nlinarith [hwf.capacity_nonneg]
    · -- Eq. (13): successor lower
      intro i i' _
      rw [Finset.sum_sub_distrib, hscore i, hscore i']
      by_cases hb_eq : ((plannableOrder ord).symm i').1 = ((plannableOrder ord).symm i).1 + 1
      · have hb1 : sol.b i i' = 1 := by simp [sol, hb_eq]
        have hi'_lt := ((plannableOrder ord).symm i').2
        have hnat : (2 * n - 1 - ((plannableOrder ord).symm i).1 : ℕ) =
            (2 * n - 1 - ((plannableOrder ord).symm i').1 : ℕ) + 1 := by omega
        rw [hb1, hnat]; push_cast; linarith
      · have hb0 : sol.b i i' = 0 := by simp [sol, hb_eq]
        have h1 : 0 ≤ ((2 * n - 1 - ((plannableOrder ord).symm i).1 : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        have h2 : ((2 * n - 1 - ((plannableOrder ord).symm i').1 : ℕ) : ℝ) ≤ (2 * n : ℝ) := by
          exact_mod_cast (by omega : 2 * n - 1 - ((plannableOrder ord).symm i').1 ≤ 2 * n)
        rw [hb0]; nlinarith [hwf.capacity_nonneg]
    · -- Eq. (14): total successors
      rw [← Equiv.sum_comp (plannableOrder ord)]
      have hinner : ∀ a : Fin (2 * n),
          (∑ i' ∈ Finset.univ.erase (plannableOrder ord a), sol.b (plannableOrder ord a) i') =
            if a.1 < 2 * n - 1 then 1 else 0 := fun a ↦ by
        split_ifs with ha
        · let nxt := plannableOrder ord ⟨a.1 + 1, by omega⟩
          rw [Finset.sum_eq_single nxt (fun v _ hv_ne ↦ ?_) (fun hnot ↦ ?_)]
          · dsimp only [sol, nxt]; simp [Equiv.symm_apply_apply]
          · dsimp only [sol]; rw [Equiv.symm_apply_apply]
            split_ifs with heq
            · exfalso; apply hv_ne
              have hfin : (plannableOrder ord).symm v = ⟨a.1 + 1, by omega⟩ := Fin.ext heq
              simpa [nxt] using congrArg (plannableOrder ord) hfin
            · rfl
          · exfalso; apply hnot
            refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
            have := congrArg Fin.val ((plannableOrder ord).injective heq); dsimp only at this; omega
        · refine Finset.sum_eq_zero fun v _ ↦ ?_
          dsimp only [sol]; rw [Equiv.symm_apply_apply]
          have hv_lt := ((plannableOrder ord).symm v).2
          exact ite_eq_right_iff.mpr fun heq ↦ by omega
      rw [Finset.sum_congr rfl fun a _ ↦ hinner a, Finset.sum_boole, card_fin_lt_pred]
    · -- Eq. (15): maximum processing window
      intro j; simpa [sol] using hfeas.completion_sub_start_le_div_lowerRate (hwf.lowerRate_pos j)
    · -- Eq. (16): minimum processing window
      intro j; simpa [sol] using hfeas.div_upperRate_le_completion_sub_start (hwf.upperRate_pos j)
    · -- Domain: t >= 0 on plannable events
      intro i; exact (ht_bds (.ofPlannable i)).1
    · -- Domain: fixed jump times
      intro j m; simp [sol]
    · -- Domain: a binary
      intro u v _; dsimp only [sol]; split_ifs <;> simp
    · -- Domain: a diagonal zero
      intro u; simp [sol]
    · -- Domain: b binary
      intro i i' _; dsimp only [sol]; split_ifs <;> simp
  · -- Tournament transitivity of sol.a
    rw [isTransitiveOrderVars_iff]
    intro u v w
    dsimp only [sol]
    split_ifs with huv hvw huw
    · norm_num
    · exact absurd (lt_trans huv hvw) huw
    all_goals norm_num
  · -- Objective equality milpObjective cost sol = totalStepCost cost S
    rw [milpObjective_of_one_le cost sol hwfc.one_le, totalStepCost_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [jobStepCost_eq_of_followsEventOrder hwfc.one_le hord hstrict j]
    refine congrArg (cost.weight j ⟨0, hwfc.one_le⟩ + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    dsimp only [sol]; split_ifs <;> simp

/-- Exact equivalence of optimal objective values between the repaired MILP formulation (for any
`M ≥ sufficientBigM inst cost`) and the continuous-time Lebesgue GCECSP model. -/
theorem isLeast_milpObjective_iff_isLeast_totalStepCost {n k : ℕ}
    {inst : GCECSPInstance n} {cost : StepwiseCostParams n k} {M : ℝ}
    (hwf : IsWellFormed inst) (hwfc : IsWellFormedCost inst cost)
    (hM : sufficientBigM inst cost ≤ M) (W : ℝ) :
    IsLeast (milpObjective cost '' {sol | IsMILPFeasible inst cost M sol}) W ↔
      IsLeast (totalStepCost cost '' {S | IsFeasibleSchedule inst S}) W := by
  constructor
  · rintro ⟨⟨sol₀, hsol₀, hW₀⟩, hlb⟩
    have hle_all : ∀ S : ContinuousSchedule n, IsFeasibleSchedule inst S →
        W ≤ totalStepCost cost S := by
      intro S hS
      rcases exists_isMILPFeasible_of_isFeasibleSchedule hwf hwfc hS hM with ⟨sol, hsol, hobj⟩
      rw [← hobj]
      exact hlb ⟨sol, hsol, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases exists_feasibleSchedule_of_isMILPFeasible hwf hwfc.one_le hwfc.weight_nonneg hsol₀ with
        ⟨S₀, _, hfeas₀, _, _, hcost₀⟩
      exact ⟨S₀, hfeas₀, le_antisymm (hcost₀.trans_eq hW₀) (hle_all S₀ hfeas₀)⟩
    · rintro _ ⟨S, hS, rfl⟩; exact hle_all S hS
  · rintro ⟨⟨S₀, hS₀, hW₀⟩, hlb⟩
    refine ⟨?_, ?_⟩
    · rcases exists_isMILPFeasible_of_isFeasibleSchedule hwf hwfc hS₀ hM with ⟨sol₀, hsol₀, hobj₀⟩
      exact ⟨sol₀, hsol₀, hobj₀.trans hW₀⟩
    · rintro _ ⟨sol, hsol, rfl⟩
      rcases exists_feasibleSchedule_of_isMILPFeasible hwf hwfc.one_le hwfc.weight_nonneg hsol with
        ⟨S, _, hfeas, _, _, hcost⟩
      exact (hlb ⟨S, hfeas, rfl⟩).trans hcost

/-- Concrete MILP completeness witness on the three-job benchmark `figure1Instance`: for every
`M ≥ sufficientBigM figure1Instance figure1CostParams`, there exists a feasible solution of the
repaired MILP attaining the exact step-wise cost of the non-constant ramp schedule
`figure1RampSchedule`. -/
theorem exists_isMILPFeasible_figure1 (M : ℝ)
    (hM : sufficientBigM figure1Instance figure1CostParams ≤ M) :
    ∃ sol : MILPSolution 3 3,
      IsMILPFeasible figure1Instance figure1CostParams M sol ∧
      milpObjective figure1CostParams sol = totalStepCost figure1CostParams figure1RampSchedule :=
  exists_isMILPFeasible_of_isFeasibleSchedule isStrictlyWellFormed_figure1Instance.isWellFormed
    isWellFormedCost_figure1CostParams isFeasibleSchedule_figure1RampSchedule hM

/-! ### Order-Determined Step-Wise Objective and Base-Score Candidate Pruning -/

private def afterJumpPosSet {n k : ℕ} (ord : EventOrder n k) (j : Fin n) :
    Finset (Fin (2 * n + n * (k - 1))) :=
  ((Finset.univ : Finset (Fin (k - 1))).image fun m ↦ posOf ord (.jump j m)).filter
    fun p ↦ posOf ord (.completion j) < p

/-- Next jump-point timestamp `K_j^→` of job `j` following `.completion j` in `ord`: the jump
point `cost.jumpPoint j m` of the earliest `.jump j m` occurring strictly after `.completion j` in
`ord`, or `inst.deadline j` if no jump point of job `j` follows `.completion j`. -/
noncomputable def nextJumpOrDeadline {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (j : Fin n) : ℝ :=
  if h : (afterJumpPosSet ord j).Nonempty then
    match eventAtPos ord ((afterJumpPosSet ord j).min' h) with
    | .jump j' m => cost.jumpPoint j' m
    | _ => inst.deadline j
  else inst.deadline j

theorem nextJumpOrDeadline_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (j : Fin n) :
    nextJumpOrDeadline inst cost ord j =
      let P := ((Finset.univ : Finset (Fin (k - 1))).image fun m ↦ posOf ord (.jump j m)).filter
        fun p ↦ posOf ord (.completion j) < p
      if h : P.Nonempty then
        match eventAtPos ord (P.min' h) with
        | .jump j' m => cost.jumpPoint j' m
        | _ => inst.deadline j
      else inst.deadline j := by rfl

/-- When no jump point of job `j` follows `.completion j` in `ord`, `nextJumpOrDeadline` equals
`inst.deadline j`. -/
theorem nextJumpOrDeadline_of_forall_lt {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) {j : Fin n}
    (hall : ∀ m : Fin (k - 1), ¬ posOf ord (.completion j) < posOf ord (.jump j m)) :
    nextJumpOrDeadline inst cost ord j = inst.deadline j := by
  have hemp : ¬ (afterJumpPosSet ord j).Nonempty := by
    rintro ⟨p, hp⟩
    simp only [afterJumpPosSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨⟨m, rfl⟩, hlt⟩
    exact hall m hlt
  simp [nextJumpOrDeadline, hemp]

/-- Structural characterization of `nextJumpOrDeadline` when at least one jump point of job `j`
follows `.completion j` in `ord`: it equals `cost.jumpPoint j m₀` for the unique earliest such
jump index `m₀`. -/
theorem exists_eq_jumpPoint_of_nextJumpOrDeadline {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) {j : Fin n}
    (hex : ∃ m : Fin (k - 1), posOf ord (.completion j) < posOf ord (.jump j m)) :
    ∃ m₀ : Fin (k - 1),
      nextJumpOrDeadline inst cost ord j = cost.jumpPoint j m₀ ∧
      posOf ord (.completion j) < posOf ord (.jump j m₀) ∧
      ∀ m : Fin (k - 1), posOf ord (.completion j) < posOf ord (.jump j m) →
        posOf ord (.jump j m₀) ≤ posOf ord (.jump j m) := by
  have hne : (afterJumpPosSet ord j).Nonempty := by
    rcases hex with ⟨m, hm⟩
    exact ⟨posOf ord (.jump j m), Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩, hm⟩⟩
  have hmin_mem : (afterJumpPosSet ord j).min' hne ∈ afterJumpPosSet ord j :=
    Finset.min'_mem _ hne
  rcases Finset.mem_filter.mp hmin_mem with ⟨himg, hlt₀⟩
  rcases Finset.mem_image.mp himg with ⟨m₀, _, hm₀_eq⟩
  refine ⟨m₀, ?_, hm₀_eq ▸ hlt₀, fun m hm ↦ ?_⟩
  · simp only [nextJumpOrDeadline, hne, ↓reduceDIte, ← hm₀_eq, eventAtPos_posOf]
  · rw [hm₀_eq]
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩, hm⟩)

/-- Purely combinatorial step-wise objective value `∑_j \bar{f}_j(K_j^→)` associated with a
candidate event order `ord`, independent of continuous timestamps and resource profiles. -/
noncomputable def orderStepCost {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) : ℝ :=
  ∑ j : Fin n, jobStepCost cost j (nextJumpOrDeadline inst cost ord j)

theorem orderStepCost_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    orderStepCost inst cost ord =
      ∑ j : Fin n, jobStepCost cost j (nextJumpOrDeadline inst cost ord j) := by rfl

@[simp] theorem orderStepCost_zero_jobs {k : ℕ} (inst : GCECSPInstance 0)
    (cost : StepwiseCostParams 0 k) (ord : EventOrder 0 k) :
    orderStepCost inst cost ord = 0 := by simp [orderStepCost]

/-- When `IsWellFormedCost inst cost` holds and each job's jump points appear in increasing index
order inside `ord`, `orderStepCost inst cost ord` equals the sum of base weights plus penalties of
all jump points preceding `.completion j` in `ord`. -/
theorem orderStepCost_eq_sum_passed_jumps {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    (hwfc : IsWellFormedCost inst cost)
    (hjumps : ∀ (j : Fin n) (m₁ m₂ : Fin (k - 1)),
      m₁ < m₂ → posOf ord (.jump j m₁) < posOf ord (.jump j m₂)) :
    orderStepCost inst cost ord = ∑ j : Fin n,
      (cost.weight j ⟨0, hwfc.one_le⟩ + ∑ m : Fin (k - 1),
        if posOf ord (.jump j m) < posOf ord (.completion j) then
          cost.weight j ⟨m.1 + 1, by omega⟩ else 0) := by
  rw [orderStepCost_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jobStepCost_eq_weight_zero_add cost hwfc.one_le j (nextJumpOrDeadline inst cost ord j)]
  refine congrArg (cost.weight j ⟨0, hwfc.one_le⟩ + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  suffices hiff : (cost.jumpPoint j m < nextJumpOrDeadline inst cost ord j) ↔
      posOf ord (.jump j m) < posOf ord (.completion j) by
    simp only [hiff]
  by_cases hex : ∃ m' : Fin (k - 1), posOf ord (.completion j) < posOf ord (.jump j m')
  · rcases exists_eq_jumpPoint_of_nextJumpOrDeadline inst cost ord hex with
      ⟨m₀, hnext, hlt₀, hmin₀⟩
    rw [hnext, (hwfc.strictMono_jumpPoint j).lt_iff_lt]
    refine ⟨fun hlt_m ↦ ?_, fun hpos_m ↦ ?_⟩
    · by_contra hnot
      have hc_lt : posOf ord (.completion j) < posOf ord (.jump j m) :=
        lt_of_le_of_ne (not_lt.mp hnot) (by simp)
      exact not_lt_of_ge (hmin₀ m hc_lt) (hjumps j m m₀ hlt_m)
    · by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hgt
      · exact lt_irrefl _ (hpos_m.trans hlt₀)
      · exact lt_irrefl _ ((hjumps j m₀ m hgt).trans (hpos_m.trans hlt₀))
  · push Not at hex
    rw [nextJumpOrDeadline_of_forall_lt inst cost ord fun m' hlt ↦ not_lt_of_ge (hex m') hlt]
    have hpos : posOf ord (.jump j m) < posOf ord (.completion j) :=
      lt_of_le_of_ne (hex m) (by simp)
    exact iff_of_true (hwfc.jumpPoint_lt_deadline j m) hpos

/-- For any feasible schedule `S` compatible with `ord`, every job completes at or before
`nextJumpOrDeadline inst cost ord j`. -/
theorem completionTime_le_nextJumpOrDeadline {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S) (j : Fin n) :
    S.completionTime j ≤ nextJumpOrDeadline inst cost ord j := by
  by_cases hex : ∃ m : Fin (k - 1), posOf ord (.completion j) < posOf ord (.jump j m)
  · rcases exists_eq_jumpPoint_of_nextJumpOrDeadline inst cost ord hex with ⟨m₀, hnext, hlt₀, _⟩
    rw [hnext]
    simpa using hord.eventTime_le_of_posOf_le hlt₀.le
  · push Not at hex
    rw [nextJumpOrDeadline_of_forall_lt inst cost ord fun m hlt ↦ not_lt_of_ge (hex m) hlt]
    exact hfeas.completion_le_deadline j

/-- For any well-formed cost parameters `cost` and any feasible continuous-time schedule `S`
compatible with `ord`, `totalStepCost cost S` never exceeds `orderStepCost inst cost ord`. -/
theorem totalStepCost_le_orderStepCost {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hwfc : IsWellFormedCost inst cost) (hfeas : IsFeasibleSchedule inst S)
    (hord : FollowsEventOrder cost ord S) :
    totalStepCost cost S ≤ orderStepCost inst cost ord := by
  rw [totalStepCost_def, orderStepCost_def]
  exact Finset.sum_le_sum fun j _ ↦ jobStepCost_mono cost (hwfc.weight_nonneg j)
    (completionTime_le_nextJumpOrDeadline hfeas hord j)

/-- Exact order-determined step-wise objective formula: for any well-formed cost parameters `cost`
and any feasible continuous-time schedule `S` following `ord` with strict jump tie-breaking
`StrictlyFollowsJumps cost ord S`, `totalStepCost cost S` equals `orderStepCost inst cost ord`. -/
theorem totalStepCost_eq_orderStepCost {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hwfc : IsWellFormedCost inst cost) (hfeas : IsFeasibleSchedule inst S)
    (hord : FollowsEventOrder cost ord S) (hstrict : StrictlyFollowsJumps cost ord S) :
    totalStepCost cost S = orderStepCost inst cost ord := by
  refine le_antisymm (totalStepCost_le_orderStepCost hwfc hfeas hord) ?_
  have hjumps : ∀ (j : Fin n) (m₁ m₂ : Fin (k - 1)),
      m₁ < m₂ → posOf ord (.jump j m₁) < posOf ord (.jump j m₂) := by
    intro j m₁ m₂ hm
    by_contra hnot
    have hle := hord.eventTime_le_of_posOf_le (not_lt.mp hnot)
    simp only [eventTime_jump] at hle
    exact not_lt_of_ge hle (hwfc.strictMono_jumpPoint j hm)
  rw [orderStepCost_eq_sum_passed_jumps hwfc hjumps, totalStepCost_def]
  exact le_of_eq <| Finset.sum_congr rfl fun j _ ↦
    (jobStepCost_eq_of_followsEventOrder hwfc.one_le hord hstrict j).symm

/-- Base-score pruning bound: if `threshold < orderStepCost inst cost ord`, then every feasible
schedule `S` following `ord` with `StrictlyFollowsJumps cost ord S` has strictly larger cost
`threshold < totalStepCost cost S`. -/
theorem lt_totalStepCost_of_lt_orderStepCost {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    {threshold : ℝ} (hwfc : IsWellFormedCost inst cost) (hfeas : IsFeasibleSchedule inst S)
    (hord : FollowsEventOrder cost ord S) (hstrict : StrictlyFollowsJumps cost ord S)
    (hthresh : threshold < orderStepCost inst cost ord) :
    threshold < totalStepCost cost S := by
  rwa [totalStepCost_eq_orderStepCost hwfc hfeas hord hstrict]

/-- Base-score candidate-rejection soundness: if `threshold < orderStepCost inst cost ord`, no
feasible schedule following `ord` with `StrictlyFollowsJumps cost ord S` achieves step-wise cost
at most `threshold`. -/
theorem not_exists_feasibleSchedule_le_of_lt_orderStepCost {n k : ℕ}
    {inst : GCECSPInstance n} {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {threshold : ℝ} (hwfc : IsWellFormedCost inst cost)
    (hthresh : threshold < orderStepCost inst cost ord) :
    ¬ ∃ S : ContinuousSchedule n, IsFeasibleSchedule inst S ∧
      FollowsEventOrder cost ord S ∧ StrictlyFollowsJumps cost ord S ∧
      totalStepCost cost S ≤ threshold := by
  rintro ⟨S, hfeas, hord, hstrict, hle⟩
  exact not_lt_of_ge hle (lt_totalStepCost_of_lt_orderStepCost hwfc hfeas hord hstrict hthresh)

/-- Concrete instantiation of the order-determined step-wise objective formula on the three-job
benchmark `figure1Instance` and non-constant ramp schedule `figure1RampSchedule`. -/
theorem totalStepCost_figure1RampSchedule_eq_orderStepCost :
    totalStepCost figure1CostParams figure1RampSchedule =
      orderStepCost figure1Instance figure1CostParams figure1EventOrder :=
  totalStepCost_eq_orderStepCost isWellFormedCost_figure1CostParams
    isFeasibleSchedule_figure1RampSchedule followsEventOrder_figure1RampSchedule
    strictlyFollowsJumps_figure1RampSchedule

end Papers.arxiv_2403_03039
