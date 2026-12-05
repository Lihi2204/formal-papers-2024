module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tajana Ban Kirigin, Jesse Comer, Max
   Kanovich, Andre Scedrov, Carolyn Talcott, "Technical Report: Time-Bounded Resilience",
   arXiv:2401.05585, https://arxiv.org/abs/2401.05585. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05585.LowerBoundConstr

/-!
# Single-Step Classification for the QBF-to-Resilience Reduction Gadget

This module defines the canonical configuration representation `qbfConfigList` of reachable states
in `qbfScenarioCore n ψ` and proves exact one-step characterizations for the `Tick` rule and each
family of instantaneous rules (`qbfBlockAssignRule`, `qbfEarlyGoalRule`, `qbfCheckLitRule`), used
in `LowerBound` to prove Theorem `thm:lower-bound` and Corollary `thm:sigma2n+1-complete` of
`arXiv:2401.05585`.

## Main definitions

* `Papers.arxiv_2401_05585.QbfCtrl`: control location of the QBF evaluation game gadget.
* `Papers.arxiv_2401_05585.qbfConfigList`: canonical list representative of a reachable
  configuration of `qbfScenarioCore n ψ`.
* `Papers.arxiv_2401_05585.prefixAssign`, `Papers.arxiv_2401_05585.blockOffset`: partial
  Boolean variable assignment along quantifier block prefixes.

## Main results

* `Papers.arxiv_2401_05585.stepTick_qbfConfigList`: exact effect of a `Tick` step.
* `Papers.arxiv_2401_05585.qbfBlockAssignRule_step_iff`: exact one-step equivalence for
  block-assignment rules.
* `Papers.arxiv_2401_05585.qbfEarlyGoalRule_step_iff`: exact one-step equivalence for early-goal
  rules.
* `Papers.arxiv_2401_05585.qbfCheckLitRule_step_iff`: exact one-step equivalence for
  clause-checking rules.

## References

* T. Ban Kirigin, J. Comer, M. Kanovich, A. Scedrov, C. Talcott, *Technical Report: Time-Bounded
  Resilience*, arXiv:2401.05585 (2024), Section 4.2.
-/

public section

namespace Papers.arxiv_2401_05585

open Cslib.Logic.PL

/-! ### List and indicator helpers -/

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem count_eq_ite {α : Type*} [DecidableEq α] (n : ℕ) (x f : α) :
    (if (x == f) = true then n else 0) = (if f = x then n else 0) := by
  by_cases h : f = x
  · subst h; simp
  · have h' : (x == f) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [h, h']

private theorem list_count_map_eq_sum {α β : Type*} [DecidableEq β] (l : List α) (g : α → β)
    (x : β) : List.count x (l.map g) = (l.map fun a => if x = g a then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.count_cons, List.sum_cons, count_eq_ite, ih]
    omega

private theorem list_sum_map_add {α : Type*} (l : List α) (g₁ g₂ : α → ℕ) :
    (l.map g₁).sum + (l.map g₂).sum = (l.map fun x => g₁ x + g₂ x).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem ite_eq_comm {α : Type*} [DecidableEq α] (a b : α) (k : ℕ) :
    (if a = b then k else 0) = (if b = a then k else 0) := by
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h; simp [h, h']

private theorem ite_pred_add_one {α : Type*} [DecidableEq α] (f x : α) {k : ℕ} (hk : 0 < k) :
    (if f = x then k - 1 else 0) + (if f = x then 1 else 0) = (if f = x then k else 0) := by
  split_ifs <;> omega

private theorem ite_succ_eq {α : Type*} [DecidableEq α] (f x : α) (k : ℕ) :
    (if f = x then k + 1 else 0) = (if f = x then k else 0) + (if f = x then 1 else 0) := by
  split_ifs <;> omega

/-! ### Canonical configuration representation of the QBF evaluation game -/

/-- Control location of the QBF evaluation game gadget. -/
inductive QbfCtrl where
  /-- Active quantifier-block assignment stage `s` (`0 ≤ s ≤ 2 * n`). -/
  | stage (s : ℕ)
  /-- Early goal reached when Spoiler declines to disrupt at an odd stage. -/
  | earlyGoal
  /-- Active clause-verification stage `c` (`0 ≤ c ≤ M`). -/
  | check (c : ℕ)
  deriving DecidableEq, Repr

/-- Validity invariant for a control location in an instance with `2 * n + 1` blocks and `M`
clauses. -/
@[expose] def QbfCtrl.Valid (n M : ℕ) : QbfCtrl → Prop
  | .stage s => s ≤ 2 * n
  | .earlyGoal => True
  | .check c => c ≤ M

/-- Predicate identifier associated with a control location `QbfCtrl`. -/
@[expose] def qbfCtrlPred (n : ℕ) : QbfCtrl → ℕ
  | .stage s => qbfStagePred s
  | .earlyGoal => qbfEarlyGoalPred
  | .check c => qbfCheckPred n c

private theorem ite_ctrl_stage {n s : ℕ} (f : TimestampedFact) :
    (if f = ⟨⟨qbfCtrlPred n (.stage s), []⟩, 0⟩ then 1 else 0) =
      (if f = ⟨⟨qbfStagePred s, []⟩, 0⟩ then 1 else 0) := rfl

private theorem ite_ctrl_earlyGoal {n : ℕ} (f : TimestampedFact) :
    (if f = ⟨⟨qbfCtrlPred n .earlyGoal, []⟩, 0⟩ then 1 else 0) =
      (if f = ⟨⟨qbfEarlyGoalPred, []⟩, 0⟩ then 1 else 0) := rfl

private theorem ite_ctrl_check {n c : ℕ} (f : TimestampedFact) :
    (if f = ⟨⟨qbfCtrlPred n (.check c), []⟩, 0⟩ then 1 else 0) =
      (if f = ⟨⟨qbfCheckPred n c, []⟩, 0⟩ then 1 else 0) := rfl

private theorem ite_time_zero (f : TimestampedFact) :
    (if f = ⟨⟨0, []⟩, 0⟩ then 1 else 0) =
      (if f = ⟨⟨qbfTimePred, []⟩, 0⟩ then 1 else 0) := rfl

/-- `qbfCtrlPred n` is injective on valid control locations. -/
theorem qbfCtrlPred_inj {n M : ℕ} {c₁ c₂ : QbfCtrl}
    (h₁ : c₁.Valid n M) (h₂ : c₂.Valid n M) (heq : qbfCtrlPred n c₁ = qbfCtrlPred n c₂) :
    c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;>
    simp only [QbfCtrl.Valid, qbfCtrlPred, qbfStagePred_eq, qbfEarlyGoalPred_eq, qbfCheckPred_eq,
      QbfCtrl.stage.injEq, QbfCtrl.check.injEq] at h₁ h₂ heq ⊢ <;>
    omega

/-- Valid control predicates lie strictly inside `[5, 2 * n + M + 8)`. -/
theorem qbfCtrlPred_bounds {n M : ℕ} {c : QbfCtrl} (hc : c.Valid n M) :
    5 ≤ qbfCtrlPred n c ∧ qbfCtrlPred n c < 2 * n + M + 8 := by
  cases c <;>
    simp only [QbfCtrl.Valid, qbfCtrlPred, qbfStagePred_eq, qbfEarlyGoalPred_eq,
      qbfCheckPred_eq] at hc ⊢ <;>
    omega

/-- Canonical list representative of a reachable configuration of `qbfScenarioCore n ψ`. -/
@[expose] def qbfConfigList (n M N : ℕ) (t : ℕ) (ctrl : QbfCtrl) (fuel spent : ℕ)
    (assign : ℕ → Option Bool) : List TimestampedFact :=
  [⟨⟨qbfTimePred, []⟩, t⟩,
   ⟨⟨qbfClock0Pred, []⟩, 0⟩,
   ⟨⟨qbfGoalAnchorPred, []⟩, 0⟩,
   ⟨⟨qbfCtrlPred n ctrl, []⟩, 0⟩] ++
  List.replicate fuel ⟨⟨qbfFuelPred, []⟩, 0⟩ ++
  List.replicate spent ⟨⟨qbfSpentPred, []⟩, 1⟩ ++
  ((List.range N).flatMap fun u =>
    let stateFact : TimestampedFact := match assign u with
      | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
      | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩
    [stateFact,
     ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩,
     ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩])

/-- The initial QBF configuration matches `qbfConfigList` at stage `0` with all variables unset. -/
theorem qbfConfigList_init (n M N : ℕ) :
    qbfConfigList n M N 0 (.stage 0) (2 * n + M + 2) 0 (fun _ => none) = qbfInitConfig n M N := by
  simp [qbfConfigList, qbfInitConfig_eq, qbfCtrlPred]

/-- Every fact in `qbfConfigList` has size at most `2`, so `SatisfiesBound bound` holds whenever
`bound = none` or `bound = some K` with `2 ≤ K`. -/
theorem qbfConfigList_satisfiesBound {bound : Option ℕ}
    (hbd : ∀ K, bound = some K → 2 ≤ K) (n M N t : ℕ) (ctrl : QbfCtrl)
    (fuel spent : ℕ) (assign : ℕ → Option Bool) :
    Config.SatisfiesBound bound (qbfConfigList n M N t ctrl fuel spent assign : Config) := by
  cases bound with
  | none => trivial
  | some K =>
    have hK := hbd K rfl
    intro f hf
    rw [Multiset.mem_coe] at hf
    simp only [qbfConfigList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate, List.mem_flatMap, List.mem_range] at hf
    rcases hf with (((hhead | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨u, _, hvu⟩)
    · rcases hhead with rfl | rfl | rfl | rfl <;>
        simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum] <;> omega
    · simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum]; omega
    · simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum]; omega
    · rcases hvu with rfl | rfl | rfl
      · cases assign u <;> simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum,
        GroundTerm.size_const] <;> omega
      · simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum,
        GroundTerm.size_const]; omega
      · simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum,
        GroundTerm.size_const]; omega

/-- `qbfConfigList` has unique global time `t` whenever `ctrl` is valid. -/
theorem qbfConfigList_hasGlobalTime {n M : ℕ} (N t : ℕ) {ctrl : QbfCtrl} (hc : ctrl.Valid n M)
    (fuel spent : ℕ) (assign : ℕ → Option Bool) :
    Config.HasGlobalTime (qbfAlphabet n M N)
      (qbfConfigList n M N t ctrl fuel spent assign : Config) t := by
  have hcb := qbfCtrlPred_bounds hc
  constructor
  · rw [Multiset.coe_countP]
    simp only [qbfConfigList, qbfAlphabet_timePred, List.countP_append, List.countP_cons,
      List.countP_nil,
      List.countP_replicate, List.countP_flatMap, decide_eq_true_eq]
    have hctrl0 : qbfCtrlPred n ctrl ≠ 0 := by omega
    simp only [qbfClock0Pred_eq, qbfGoalAnchorPred_eq, qbfFuelPred_eq, qbfSpentPred_eq, hctrl0,
      ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 0 by omega, Nat.zero_add]
    have hvars0 : (List.map ((List.countP fun b : TimestampedFact => decide (b.atom.pred = 0)) ∘
        fun u =>
          [match assign u with
            | none => TimestampedFact.mk ⟨qbfUnsetPred n M u, []⟩ 0
            | some b => TimestampedFact.mk ⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩ 0,
           ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩,
           ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩]) (List.range N)).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro x hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      cases h : assign u <;> simp [h]
    exact Nat.add_eq_left.mpr hvars0
  · simp [Config.timeFact_eq_mk, qbfAlphabet_timePred, qbfConfigList]

private theorem qbfConfigList_mem_iff {n M N t : ℕ} {ctrl : QbfCtrl} {fuel spent : ℕ}
    {assign : ℕ → Option Bool} {f : TimestampedFact} :
    f ∈ (qbfConfigList n M N t ctrl fuel spent assign : Config) ↔
      f = ⟨⟨qbfTimePred, []⟩, t⟩ ∨
      f = ⟨⟨qbfClock0Pred, []⟩, 0⟩ ∨
      f = ⟨⟨qbfGoalAnchorPred, []⟩, 0⟩ ∨
      f = ⟨⟨qbfCtrlPred n ctrl, []⟩, 0⟩ ∨
      (0 < fuel ∧ f = ⟨⟨qbfFuelPred, []⟩, 0⟩) ∨
      (0 < spent ∧ f = ⟨⟨qbfSpentPred, []⟩, 1⟩) ∨
      (∃ u < N,
        (assign u = none ∧ f = ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩) ∨
        (∃ b, assign u = some b ∧ f = ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) ∨
        f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ ∨
        f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩) := by
  rw [Multiset.mem_coe]
  simp only [qbfConfigList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (((h | ⟨hf, rfl⟩) | ⟨hs, rfl⟩) | ⟨u, hu, hv⟩)
    · rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hf, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hs, rfl⟩)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, ?_⟩)))))
      rcases hv with rfl | rfl | rfl
      · cases ha : assign u with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some b => exact Or.inr (Or.inl ⟨b, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl | ⟨hf, rfl⟩ | ⟨hs, rfl⟩ | ⟨u, hu, h⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inl (Or.inl (Or.inr ⟨Nat.ne_of_gt hf, rfl⟩))
    · exact Or.inl (Or.inr ⟨Nat.ne_of_gt hs, rfl⟩)
    · refine Or.inr ⟨u, hu, ?_⟩
      rcases h with ⟨ha, rfl⟩ | ⟨b, ha, rfl⟩ | rfl | rfl
      · exact Or.inl (by simp [ha])
      · exact Or.inl (by simp [ha])
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-! ### Fact-membership extraction helpers -/

private theorem qbfConfigList_mem_ctrl_eq {n M N t fuel spent p ts : ℕ} {args : List GroundTerm}
    {ctrl : QbfCtrl} {assign : ℕ → Option Bool}
    (hp : 5 ≤ p ∧ p < 2 * n + M + 8)
    (hmem : TimestampedFact.mk ⟨p, args⟩ ts ∈
      (qbfConfigList n M N t ctrl fuel spent assign : Config)) :
    p = qbfCtrlPred n ctrl ∧ args = [] ∧ ts = 0 := by
  rw [qbfConfigList_mem_iff] at hmem
  rcases hmem with h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨u, _, hu⟩
  · injection h with ha _; injection ha with heq _; simp only [qbfTimePred_eq] at heq; omega
  · injection h with ha _; injection ha with heq _; simp only [qbfClock0Pred_eq] at heq; omega
  · injection h with ha _; injection ha with heq _; simp only [qbfGoalAnchorPred_eq] at heq; omega
  · injection h with ha hts; injection ha with heq hargs; exact ⟨heq, hargs, hts⟩
  · injection h with ha _; injection ha with heq _; simp only [qbfFuelPred_eq] at heq; omega
  · injection h with ha _; injection ha with heq _; simp only [qbfSpentPred_eq] at heq; omega
  · rcases hu with ⟨_, h⟩ | ⟨_, _, h⟩ | h | h <;>
      (injection h with ha _; injection ha with heq _;
        simp only [qbfUnsetPred_eq, qbfValPred_eq, qbfValSetPred_eq] at heq; omega)

private theorem qbfConfigList_mem_fuel_pos {n M N t fuel spent ts : ℕ} {args : List GroundTerm}
    {ctrl : QbfCtrl} (hc : ctrl.Valid n M) {assign : ℕ → Option Bool}
    (hmem : TimestampedFact.mk ⟨qbfFuelPred, args⟩ ts ∈
      (qbfConfigList n M N t ctrl fuel spent assign : Config)) : 0 < fuel := by
  have hcb := qbfCtrlPred_bounds hc
  rw [qbfConfigList_mem_iff] at hmem
  rcases hmem with h | h | h | h | ⟨hf, _⟩ | ⟨_, h⟩ | ⟨u, _, hu⟩
  · injection h with ha _; injection ha with heq _; simp at heq
  · injection h with ha _; injection ha with heq _; simp at heq
  · injection h with ha _; injection ha with heq _; simp at heq
  · injection h with ha _; injection ha with heq _; simp only [qbfFuelPred_eq] at heq; omega
  · exact hf
  · injection h with ha _; injection ha with heq _; simp at heq
  · rcases hu with ⟨_, h⟩ | ⟨_, _, h⟩ | h | h <;>
      (injection h with ha _; injection ha with heq _;
        simp only [qbfFuelPred_eq, qbfUnsetPred_eq, qbfValPred_eq, qbfValSetPred_eq] at heq; omega)

private theorem qbfConfigList_mem_clock0_ts {n M N t fuel spent ts : ℕ} {args : List GroundTerm}
    {ctrl : QbfCtrl} {assign : ℕ → Option Bool}
    (hmem : TimestampedFact.mk ⟨qbfClock0Pred, args⟩ ts ∈
      (qbfConfigList n M N t ctrl fuel spent assign : Config)) : ts = 0 := by
  rw [qbfConfigList_mem_iff] at hmem
  rcases hmem with h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, hu⟩
  · injection h with ha _; injection ha with heq _; simp at heq
  · injection h
  · injection h
  · injection h
  · injection h
  · injection h with ha _; injection ha with heq _; simp at heq
  · rcases hu with ⟨_, h⟩ | ⟨_, _, h⟩ | h | h <;> injection h

private theorem qbfConfigList_mem_val {n M N t fuel spent u ts : ℕ} {arg : GroundTerm}
    {ctrl : QbfCtrl} (hc : ctrl.Valid n M) {assign : ℕ → Option Bool}
    (hmem : TimestampedFact.mk ⟨qbfValPred n M u, [arg]⟩ ts ∈
      (qbfConfigList n M N t ctrl fuel spent assign : Config)) :
    ∃ b : Bool, arg = qbfBoolGroundTerm b := by
  have hcb := qbfCtrlPred_bounds hc
  rw [qbfConfigList_mem_iff] at hmem
  rcases hmem with h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨u', _, hu'⟩
  · injection h with ha _; injection ha with heq _; simp only [qbfValPred_eq, qbfTimePred_eq] at heq
    omega
  · injection h with ha _; injection ha with heq _; simp only [qbfValPred_eq,
    qbfClock0Pred_eq] at heq
    omega
  · injection h with ha _; injection ha with heq _
    simp only [qbfValPred_eq, qbfGoalAnchorPred_eq] at heq; omega
  · injection h with ha _; injection ha with heq _; simp only [qbfValPred_eq] at heq; omega
  · injection h with ha _; injection ha with heq _; simp only [qbfValPred_eq, qbfFuelPred_eq] at heq
    omega
  · injection h with ha _; injection ha with heq _; simp only [qbfValPred_eq,
    qbfSpentPred_eq] at heq
    omega
  · rcases hu' with ⟨_, h⟩ | ⟨_, _, h⟩ | h | h
    · injection h with ha _; injection ha with heq _
      simp only [qbfValPred_eq, qbfUnsetPred_eq] at heq; omega
    · injection h with ha _; injection ha with heq _
      simp only [qbfValPred_eq, qbfValSetPred_eq] at heq; omega
    · injection h with ha _; injection ha with _ hargs
      exact ⟨false, (List.cons.inj hargs).1⟩
    · injection h with ha _; injection ha with _ hargs
      exact ⟨true, (List.cons.inj hargs).1⟩

private theorem qbfConfigList_mem_valSet {n M N t fuel spent u ts : ℕ} {pol : Bool}
    {ctrl : QbfCtrl} (hc : ctrl.Valid n M) {assign : ℕ → Option Bool}
    (hmem : TimestampedFact.mk ⟨qbfValSetPred n M u, [qbfBoolGroundTerm pol]⟩ ts ∈
      (qbfConfigList n M N t ctrl fuel spent assign : Config)) :
    assign u = some pol := by
  have hcb := qbfCtrlPred_bounds hc
  rw [qbfConfigList_mem_iff] at hmem
  rcases hmem with h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨u', _, hu'⟩
  · injection h with ha _; injection ha with heq _; simp only [qbfValSetPred_eq,
    qbfTimePred_eq] at heq
    omega
  · injection h with ha _; injection ha with heq _
    simp only [qbfValSetPred_eq, qbfClock0Pred_eq] at heq; omega
  · injection h with ha _; injection ha with heq _
    simp only [qbfValSetPred_eq, qbfGoalAnchorPred_eq] at heq; omega
  · injection h with ha _; injection ha with heq _; simp only [qbfValSetPred_eq] at heq; omega
  · injection h with ha _; injection ha with heq _; simp only [qbfValSetPred_eq,
    qbfFuelPred_eq] at heq
    omega
  · injection h with ha _; injection ha with heq _
    simp only [qbfValSetPred_eq, qbfSpentPred_eq] at heq; omega
  · rcases hu' with ⟨_, h⟩ | ⟨b, hb, h⟩ | h | h
    · injection h with ha _; injection ha with heq _
      simp only [qbfValSetPred_eq, qbfUnsetPred_eq] at heq; omega
    · injection h with ha _; injection ha with heq hargs
      simp only [qbfValSetPred_eq] at heq
      have hu_eq : u = u' := by omega
      subst hu_eq
      have hpol_eq : pol = b := by
        cases pol <;> cases b <;> simp [qbfBoolGroundTerm_eq] at hargs ⊢
      subst hpol_eq; exact hb
    · injection h with ha _; injection ha with heq _
      simp only [qbfValSetPred_eq, qbfValPred_eq] at heq; omega
    · injection h with ha _; injection ha with heq _
      simp only [qbfValSetPred_eq, qbfValPred_eq] at heq; omega

private theorem qbfConfigList_count (n M N t : ℕ) (ctrl : QbfCtrl) (fuel spent : ℕ)
    (assign : ℕ → Option Bool) (f : TimestampedFact) :
    Multiset.count f (qbfConfigList n M N t ctrl fuel spent assign : Config) =
      (if f = ⟨⟨qbfTimePred, []⟩, t⟩ then 1 else 0) +
      (if f = ⟨⟨qbfClock0Pred, []⟩, 0⟩ then 1 else 0) +
      (if f = ⟨⟨qbfGoalAnchorPred, []⟩, 0⟩ then 1 else 0) +
      (if f = ⟨⟨qbfCtrlPred n ctrl, []⟩, 0⟩ then 1 else 0) +
      (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then fuel else 0) +
      (if f = ⟨⟨qbfSpentPred, []⟩, 1⟩ then spent else 0) +
      ((List.range N).map fun u =>
        (if f = (match assign u with
            | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
            | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)).sum := by
  rw [Multiset.coe_count]
  simp only [qbfConfigList, List.count_append, List.count_cons, List.count_nil,
    List.count_replicate, List.count_flatMap, count_eq_ite]
  have hsum : (List.map (List.count f ∘ fun u =>
      [match assign u with
        | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
        | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩,
        ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩,
        ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩]) (List.range N)).sum =
      ((List.range N).map fun u =>
        (if f = (match assign u with
            | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
            | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)).sum := by
    congr 1; apply List.map_congr_left; intro u _
    simp only [Function.comp_apply, List.count_cons, List.count_nil, count_eq_ite]; omega
  rw [hsum]; omega

/-- A canonical configuration `qbfConfigList` is a goal configuration iff `ctrl = .earlyGoal` or
`ctrl = .check M`. -/
theorem qbfConfigList_isGoal_iff {n M N t : ℕ} {ctrl : QbfCtrl} (hc : ctrl.Valid n M)
    (fuel spent : ℕ) (assign : ℕ → Option Bool) :
    IsGoal (qbfAlphabet n M N) (qbfGoalSpec n M)
      (qbfConfigList n M N t ctrl fuel spent assign : Config) ↔
      ctrl = .earlyGoal ∨ ctrl = .check M := by
  constructor
  · rintro ⟨p, hp, σ, _, hsub, _⟩
    simp only [qbfGoalSpec_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have hmem : TimestampedFact.mk ⟨qbfEarlyGoalPred, []⟩ (σ.time 1) ∈
          (qbfConfigList n M N t ctrl fuel spent assign : Config) := by
        apply Multiset.mem_of_le hsub
        simp [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk]
      have heq := (qbfConfigList_mem_ctrl_eq (n := n) (M := M) (p := qbfEarlyGoalPred)
        (by simp only [qbfEarlyGoalPred_eq]; omega) hmem).1
      exact Or.inl (qbfCtrlPred_inj hc trivial (show qbfCtrlPred n ctrl = qbfCtrlPred n .earlyGoal
        from heq.symm))
    · have hmem : TimestampedFact.mk ⟨qbfCheckPred n M, []⟩ (σ.time 1) ∈
          (qbfConfigList n M N t ctrl fuel spent assign : Config) := by
        apply Multiset.mem_of_le hsub
        simp [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk]
      have heq := (qbfConfigList_mem_ctrl_eq (n := n) (M := M) (p := qbfCheckPred n M)
        (by simp only [qbfCheckPred_eq]; omega) hmem).1
      exact Or.inr (qbfCtrlPred_inj hc (show (QbfCtrl.check M).Valid n M from le_rfl)
        (show qbfCtrlPred n ctrl = qbfCtrlPred n (.check M) from heq.symm))
  · rintro (rfl | rfl)
    · refine ⟨⟨[⟨⟨qbfGoalAnchorPred, []⟩, 0, 0⟩, ⟨⟨qbfEarlyGoalPred, []⟩, 1, 0⟩], []⟩,
        by simp [qbfGoalSpec_eq], ⟨fun _ => .const 0, fun _ => 0⟩,
        by simp [ConfigSpec.foVars_eq_dedup, AtomicFormula.foVars_eq_flatMap], ?_, by simp⟩
      rw [Multiset.le_iff_count]; intro f; rw [qbfConfigList_count, ite_ctrl_earlyGoal]
      simp only [List.map_cons, List.map_nil, TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk,
        Nat.add_zero, Multiset.coe_count, List.count_cons, List.count_nil, count_eq_ite]
      omega
    · refine ⟨⟨[⟨⟨qbfGoalAnchorPred, []⟩, 0, 0⟩, ⟨⟨qbfCheckPred n M, []⟩, 1, 0⟩], []⟩,
        by simp [qbfGoalSpec_eq], ⟨fun _ => .const 0, fun _ => 0⟩,
        by simp [ConfigSpec.foVars_eq_dedup, AtomicFormula.foVars_eq_flatMap], ?_, by simp⟩
      rw [Multiset.le_iff_count]; intro f; rw [qbfConfigList_count, ite_ctrl_check]
      simp only [List.map_cons, List.map_nil, TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk,
        Nat.add_zero, Multiset.coe_count, List.count_cons, List.count_nil, count_eq_ite]
      omega

/-! ### Exact one-step classification on `qbfConfigList` -/

/-- A `Tick` step on `qbfConfigList` strictly increments the global timestamp `t`. -/
theorem stepTick_qbfConfigList {n M N t : ℕ} {ctrl : QbfCtrl} (hc : ctrl.Valid n M)
    (fuel spent : ℕ) (assign : ℕ → Option Bool) {S' : Config}
    (hstep : StepTick (qbfAlphabet n M N)
      (qbfConfigList n M N t ctrl fuel spent assign : Config) S') :
    S' = (qbfConfigList n M N (t + 1) ctrl fuel spent assign : Config) := by
  rcases hstep with ⟨t', ht', rfl⟩
  have hgt := qbfConfigList_hasGlobalTime N t hc fuel spent assign
  have ht_eq : t' = t := ht'.unique hgt
  subst ht_eq
  have hle : ({Config.timeFact (qbfAlphabet n M N) t'} : Config) ≤
      (qbfConfigList n M N t' ctrl fuel spent assign : Config) :=
    Multiset.singleton_le.mpr hgt.2
  refine Multiset.ext.mpr fun f => ?_
  have hcnt := Multiset.count_add f
    ((qbfConfigList n M N t' ctrl fuel spent assign : Config) -
      ({Config.timeFact (qbfAlphabet n M N) t'} : Config))
    ({Config.timeFact (qbfAlphabet n M N) (t' + 1)} : Config)
  have hsub : Multiset.count f ((qbfConfigList n M N t' ctrl fuel spent assign : Config) -
      ({Config.timeFact (qbfAlphabet n M N) t'} : Config)) +
      Multiset.count f ({Config.timeFact (qbfAlphabet n M N) t'} : Config) =
      Multiset.count f (qbfConfigList n M N t' ctrl fuel spent assign : Config) := by
    rw [← Multiset.count_add, Multiset.sub_add_cancel hle]
  rw [hcnt]
  rw [qbfConfigList_count] at hsub ⊢
  simp only [Config.timeFact_eq_mk, qbfAlphabet_timePred, Multiset.count_singleton] at hsub ⊢
  by_cases h1 : f = ⟨⟨qbfTimePred, []⟩, t'⟩ <;>
    by_cases h2 : f = ⟨⟨qbfTimePred, []⟩, t' + 1⟩ <;>
    (simp [h1, h2, qbfTimePred_eq] at hsub ⊢; omega)

/-- Any instantaneous rule containing `Clock0@T₁` in its side condition and `T = T₁` in its guards
can only fire at global time `t = 0`. -/
theorem clock0_forces_t0 {n M N t : ℕ} {ctrl : QbfCtrl} (hc : ctrl.Valid n M)
    {fuel spent : ℕ} {assign : ℕ → Option Bool} {r : InstantaneousRule} {σ : GroundSubst}
    (hr_tv : r.globalTimeVar = 0)
    (hr_clock : qbfClock0Formula ∈ r.sideCond)
    (hr_eq : TimeConstraint.eqConstraint 0 1 ∈ r.guards)
    (hm : MatchesRule (qbfAlphabet n M N) r
      (qbfConfigList n M N t ctrl fuel spent assign : Config) σ) :
    t = 0 ∧ σ.time 0 = 0 ∧ σ.time 1 = 0 := by
  have hpre := hm.2.2.2.2.1
  have hgt := qbfConfigList_hasGlobalTime N t hc fuel spent assign
  have htime_mem : (r.timeFormula (qbfAlphabet n M N)).subst σ ∈
      (qbfConfigList n M N t ctrl fuel spent assign : Config) := by
    apply Multiset.mem_of_le hpre; simp [InstantaneousRule.precondition_eq_cons_append]
  have htime_eq := Config.eq_timeFact_of_hasGlobalTime hgt htime_mem rfl
  have hσ0 : σ.time 0 = t := by
    simpa [InstantaneousRule.timeFormula_eq_mk, hr_tv, TimestampedFormula.subst_eq_mk,
      Config.timeFact_eq_mk] using
      congrArg TimestampedFact.timestamp htime_eq
  have hclk_mem : qbfClock0Formula.subst σ ∈
      (qbfConfigList n M N t ctrl fuel spent assign : Config) := by
    apply Multiset.mem_of_le hpre
    exact Multiset.mem_coe.mpr (List.mem_map_of_mem
      (List.mem_cons_of_mem _ (List.mem_append_left _ hr_clock)))
  have hσ1 : σ.time 1 = 0 := by
    have hts := qbfConfigList_mem_clock0_ts (by
      simpa [qbfClock0Formula_eq, TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk] using hclk_mem)
    omega
  have heq01 := hm.2.2.2.2.2 _ hr_eq
  rw [TimeConstraint.eval_eqConstraint, hσ0, hσ1] at heq01
  exact ⟨heq01, by omega, hσ1⟩

/-- Firing a `qbfBlockAssignRule` from a valid control predicate `fromPred` forces
`fromPred = qbfCtrlPred n ctrl`. -/
theorem qbfBlockAssignRule_ctrl_eq {n M N t fuel spent fromPred toPred : ℕ}
    {allVars blk : List ℕ} {ctrl : QbfCtrl} {assign : ℕ → Option Bool} {S' : Config}
    (hfp : 5 ≤ fromPred ∧ fromPred < 2 * n + M + 8)
    (hstep : StepInst (qbfAlphabet n M N)
      (qbfBlockAssignRule n M allVars fromPred toPred blk)
      (qbfConfigList n M N t ctrl fuel spent assign : Config) S') :
    fromPred = qbfCtrlPred n ctrl := by
  rcases hstep with ⟨τ, hm, _⟩
  have hcm : (TimestampedFormula.mk ⟨fromPred, []⟩ 1 0).subst τ ∈
      (qbfConfigList n M N t ctrl fuel spent assign : Config) := by
    apply Multiset.mem_of_le hm.2.2.2.2.1
    exact Multiset.mem_coe.mpr (List.mem_map_of_mem
      (by simp [InstantaneousRule.precondition_eq_cons_append, qbfBlockAssignRule_eq_mk]))
  exact (qbfConfigList_mem_ctrl_eq hfp (by
    simpa [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk] using hcm)).1

private theorem stepInst_sub_add_count {sig : PlanningAlphabet} {r : InstantaneousRule}
    {S S' : Config} {σ : GroundSubst}
    (hpre : ((r.precondition sig).map (TimestampedFormula.subst σ) : Config) ≤ S)
    (hS' : S' = (S - ((r.precondition sig).map (TimestampedFormula.subst σ) : Config)) +
      ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config))
    (f : TimestampedFact) :
    Multiset.count f S' + List.count f (r.consumed.map (TimestampedFormula.subst σ)) =
      Multiset.count f S + List.count f (r.created.map (TimestampedFormula.subst σ)) := by
  have hsub :
      Multiset.count f (S - ((r.precondition sig).map (TimestampedFormula.subst σ) : Config)) +
      Multiset.count f ((r.precondition sig).map (TimestampedFormula.subst σ) : Config) =
      Multiset.count f S := by
    rw [← Multiset.count_add, Multiset.sub_add_cancel hpre]
  have hadd : Multiset.count f S' =
      Multiset.count f (S - ((r.precondition sig).map (TimestampedFormula.subst σ) : Config)) +
      Multiset.count f ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config) := by
    rw [hS', Multiset.count_add]
  simp only [InstantaneousRule.precondition_eq_cons_append,
    InstantaneousRule.postcondition_eq_cons_append, List.cons_append,
    List.map_cons, List.map_append, Multiset.coe_count, List.count_cons, List.count_append]
    at hsub hadd
  omega

/-! ### Block offsets and partial assignments -/

/-- Partial assignment encoding all variables strictly before index `offset` via `σ`. -/
@[expose] def prefixAssign (offset : ℕ) (allVars : List ℕ) (σ : ℕ → Bool) (u : ℕ) : Option Bool :=
  if u < offset then some (σ (allVars.getD u 0)) else none

/-- Total length of the first `s` quantifier blocks of `ψ`. -/
@[expose] def blockOffset (ψ : Prenex3CNF) (s : ℕ) : ℕ :=
  (ψ.blocks.take s).flatten.length

/-- Zero blocks have offset `0`. -/
theorem blockOffset_zero (ψ : Prenex3CNF) : blockOffset ψ 0 = 0 := rfl

/-- Advancing by one block adds the length of that block to `blockOffset`. -/
theorem blockOffset_succ {ψ : Prenex3CNF} {s : ℕ} (hs : s < ψ.blocks.length) :
    blockOffset ψ (s + 1) = blockOffset ψ s + (ψ.blocks[s]'hs).length := by
  unfold blockOffset
  rw [List.take_succ_eq_append_getElem hs, List.flatten_append, List.flatten_singleton,
    List.length_append]

private theorem blockOffset_le_length (ψ : Prenex3CNF) (s : ℕ) :
    blockOffset ψ s ≤ ψ.blocks.flatten.length := by
  unfold blockOffset
  have hsp := congrArg (fun l => l.flatten.length) (List.take_append_drop s ψ.blocks)
  simp only [List.flatten_append, List.length_append] at hsp
  omega

/-- Taking all `k` blocks reaches the total variable count `ψ.blocks.flatten.length`. -/
theorem blockOffset_end {ψ : Prenex3CNF} (k : ℕ) (hk : ψ.blocks.length = k) :
    blockOffset ψ k = ψ.blocks.flatten.length := by
  unfold blockOffset
  rw [List.take_of_length_le (le_of_eq hk)]

private theorem flatten_split_block {ψ : Prenex3CNF} {s : ℕ} (hs : s < ψ.blocks.length) :
    ψ.blocks.flatten =
      (ψ.blocks.take s).flatten ++ (ψ.blocks[s] ++ (ψ.blocks.drop (s + 1)).flatten) := by
  have hsp : ψ.blocks = ψ.blocks.take s ++ ψ.blocks[s] :: ψ.blocks.drop (s + 1) := by
    rw [← List.drop_eq_getElem_cons hs, List.take_append_drop]
  conv_lhs => rw [hsp]
  rw [List.flatten_append, List.flatten_cons]

private theorem getElem_flatten_block {ψ : Prenex3CNF} {s j : ℕ}
    (hs : s < ψ.blocks.length) (hj : j < (ψ.blocks[s]'hs).length) :
    ∃ hlt : blockOffset ψ s + j < ψ.blocks.flatten.length,
      ψ.blocks.flatten[blockOffset ψ s + j]'hlt = (ψ.blocks[s]'hs)[j]'hj := by
  have hflat := flatten_split_block hs
  have hlt : blockOffset ψ s + j < ψ.blocks.flatten.length := by
    rw [hflat, List.length_append, List.length_append]; unfold blockOffset; omega
  refine ⟨hlt, ?_⟩
  let L := (ψ.blocks.take s).flatten ++ (ψ.blocks[s] ++ (ψ.blocks.drop (s + 1)).flatten)
  have hlt' : blockOffset ψ s + j < L.length := by dsimp only [L]; rwa [← hflat]
  have heq : ψ.blocks.flatten[blockOffset ψ s + j]'hlt = L[blockOffset ψ s + j]'hlt' := by
    congr 1
  rw [heq]
  dsimp only [L]
  rw [List.getElem_append_right (by unfold blockOffset; omega)]
  have hsub : blockOffset ψ s + j - (ψ.blocks.take s).flatten.length = j := by
    unfold blockOffset; omega
  simp only [hsub, List.getElem_append_left hj]

private theorem map_qbfVarIdx_block {ψ : Prenex3CNF} (hnd : ψ.blocks.flatten.Nodup) {s : ℕ}
    (hs : s < ψ.blocks.length) :
    (ψ.blocks[s]'hs).map (qbfVarIdx ψ.blocks.flatten) =
      (List.range (ψ.blocks[s]'hs).length).map (fun j => blockOffset ψ s + j) := by
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  simp only [List.length_map] at hj1
  simp only [List.getElem_map, List.getElem_range]
  obtain ⟨hlt, hget⟩ := getElem_flatten_block hs hj1
  rw [← hget, qbfVarIdx_getElem hnd hlt]

private theorem qbfUpdates_prefix_eq {ψ : Prenex3CNF} (hnd : ψ.blocks.flatten.Nodup) {s : ℕ}
    (hs : s < ψ.blocks.length) (σ : ℕ → Bool) (w : List Bool)
    (u : ℕ) (hu : u < blockOffset ψ s) :
    QBF.updates σ (ψ.blocks[s]'hs) w (ψ.blocks.flatten.getD u 0) =
      σ (ψ.blocks.flatten.getD u 0) := by
  have hu_lt : u < ψ.blocks.flatten.length := lt_of_lt_of_le hu (blockOffset_le_length ψ s)
  rw [list_getD_eq_getElem _ _ hu_lt]
  have hnotmem : ψ.blocks.flatten[u]'hu_lt ∉ ψ.blocks[s]'hs := by
    intro hmem
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
    obtain ⟨hlt2, hget2⟩ := getElem_flatten_block hs hj
    have heq_idx : u = blockOffset ψ s + j :=
      (List.Nodup.getElem_inj_iff hnd).mp (hj_eq.symm.trans hget2.symm)
    omega
  exact QBF.updates_of_notMem hnotmem w

private theorem qbfUpdates_block_eq {ψ : Prenex3CNF} (hnd : ψ.blocks.flatten.Nodup) {s : ℕ}
    (hs : s < ψ.blocks.length) (σ : ℕ → Bool) (w : List Bool)
    (hw : w.length = (ψ.blocks[s]'hs).length) {j : ℕ} (hj : j < (ψ.blocks[s]'hs).length) :
    QBF.updates σ (ψ.blocks[s]'hs) w (ψ.blocks.flatten.getD (blockOffset ψ s + j) 0) =
      w[j]'(by omega) := by
  obtain ⟨hlt, hget⟩ := getElem_flatten_block hs hj
  rw [list_getD_eq_getElem _ _ hlt, hget]
  have hblk_nd : (ψ.blocks[s]'hs).Nodup := by
    have hflat := flatten_split_block hs
    rw [hflat] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  have hmap := QBF.map_updates hblk_nd hw (σ := σ)
  have := congrArg (fun l => l[j]?) hmap
  simpa [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (show j < w.length by omega)] using
    this

private theorem qbfBlockAssignRule_varSum_diff {n M : ℕ} {ψ : Prenex3CNF}
    (hnd : ψ.blocks.flatten.Nodup) {s : ℕ} (hs_lt : s < ψ.blocks.length)
    (σ : ℕ → Bool) (w : List Bool) (hw_len : w.length = (ψ.blocks[s]'hs_lt).length)
    (f : TimestampedFact) :
    ((List.range ψ.blocks.flatten.length).map fun u =>
      (if f = (match prefixAssign (blockOffset ψ (s + 1)) ψ.blocks.flatten
            (QBF.updates σ (ψ.blocks[s]'hs_lt) w) u with
          | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
          | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
      (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
      (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)).sum +
    ((List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
      if f = ⟨⟨qbfUnsetPred n M (blockOffset ψ s + j), []⟩, 0⟩ then 1 else 0).sum =
    ((List.range ψ.blocks.flatten.length).map fun u =>
      (if f = (match prefixAssign (blockOffset ψ s) ψ.blocks.flatten σ u with
          | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
          | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
      (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
      (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)).sum +
    ((List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
      if f = ⟨⟨qbfValSetPred n M (blockOffset ψ s + j),
        [qbfBoolGroundTerm (w.getD j false)]⟩, 0⟩ then 1 else 0).sum := by
  have hoff_succ := blockOffset_succ hs_lt
  have hoff_le_N : blockOffset ψ (s + 1) ≤ ψ.blocks.flatten.length :=
    blockOffset_le_length ψ (s + 1)
  have hsplit : List.range ψ.blocks.flatten.length =
      List.range (blockOffset ψ s) ++
      (List.range (ψ.blocks[s]'hs_lt).length).map (fun j => blockOffset ψ s + j) ++
      (List.range (ψ.blocks.flatten.length - blockOffset ψ (s + 1))).map
        (fun j => blockOffset ψ (s + 1) + j) := by
    have h1 : ψ.blocks.flatten.length = blockOffset ψ s + (ψ.blocks[s]'hs_lt).length +
        (ψ.blocks.flatten.length - blockOffset ψ (s + 1)) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_add]
    simp [hoff_succ]
  rw [hsplit, List.map_append, List.map_append, List.sum_append, List.sum_append,
    List.map_append, List.map_append, List.sum_append, List.sum_append]
  have hp1 : List.map (fun u =>
        (if f = (match prefixAssign (blockOffset ψ (s + 1)) ψ.blocks.flatten
              (QBF.updates σ (ψ.blocks[s]'hs_lt) w) u with
            | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
            | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0))
        (List.range (blockOffset ψ s)) =
      List.map (fun u =>
        (if f = (match prefixAssign (blockOffset ψ s) ψ.blocks.flatten σ u with
            | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
            | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0))
        (List.range (blockOffset ψ s)) := by
    apply List.map_congr_left
    intro u hu
    have hu' := List.mem_range.mp hu
    have hu1 : u < blockOffset ψ (s + 1) := by omega
    simp only [prefixAssign, hu', hu1, ↓reduceIte, qbfUpdates_prefix_eq hnd hs_lt σ w u hu']
  have hp3 : List.map (fun u =>
        (if f = (match prefixAssign (blockOffset ψ (s + 1)) ψ.blocks.flatten
              (QBF.updates σ (ψ.blocks[s]'hs_lt) w) u with
            | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
            | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0))
        ((List.range (ψ.blocks.flatten.length - blockOffset ψ (s + 1))).map
          (fun j => blockOffset ψ (s + 1) + j)) =
      List.map (fun u =>
        (if f = (match prefixAssign (blockOffset ψ s) ψ.blocks.flatten σ u with
            | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
            | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0))
        ((List.range (ψ.blocks.flatten.length - blockOffset ψ (s + 1))).map
          (fun j => blockOffset ψ (s + 1) + j)) := by
    apply List.map_congr_left
    intro u hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    have hnot1 : ¬ blockOffset ψ (s + 1) + j < blockOffset ψ (s + 1) := by omega
    have hnot2 : ¬ blockOffset ψ (s + 1) + j < blockOffset ψ s := by omega
    simp only [prefixAssign, hnot1, hnot2, ↓reduceIte]
  have hp2 :
      (List.map (fun u =>
        (if f = (match prefixAssign (blockOffset ψ (s + 1)) ψ.blocks.flatten
              (QBF.updates σ (ψ.blocks[s]'hs_lt) w) u with
            | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
            | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0))
        ((List.range (ψ.blocks[s]'hs_lt).length).map (fun j => blockOffset ψ s + j))).sum +
      ((List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
        if f = ⟨⟨qbfUnsetPred n M (blockOffset ψ s + j), []⟩, 0⟩ then 1 else 0).sum =
      (List.map (fun u =>
        (if f = (match prefixAssign (blockOffset ψ s) ψ.blocks.flatten σ u with
            | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
            | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0))
        ((List.range (ψ.blocks[s]'hs_lt).length).map (fun j => blockOffset ψ s + j))).sum +
      ((List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
        if f = ⟨⟨qbfValSetPred n M (blockOffset ψ s + j),
          [qbfBoolGroundTerm (w.getD j false)]⟩, 0⟩ then 1 else 0).sum := by
    rw [List.map_map, List.map_map, list_sum_map_add, list_sum_map_add]
    congr 1; apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    have hlt1 : blockOffset ψ s + j < blockOffset ψ (s + 1) := by omega
    have hnot0 : ¬ blockOffset ψ s + j < blockOffset ψ s := by omega
    simp only [Function.comp_apply, prefixAssign, hlt1, hnot0, ↓reduceIte,
      qbfUpdates_block_eq hnd hs_lt σ w hw_len hj',
      list_getD_eq_getElem _ _ (show j < w.length by omega)]
    omega
  rw [hp1, hp3]; omega

/-- Exact one-step characterization of `qbfBlockAssignRule` on a canonical configuration. -/
theorem qbfBlockAssignRule_step_iff {n : ℕ} {ψ : Prenex3CNF}
    (hwf : ψ.WellFormed (2 * n + 1)) {s : ℕ} (hs : s < 2 * n + 1)
    {ctrlFrom ctrlTo : QbfCtrl} (hcf : ctrlFrom.Valid n ψ.clauses.length)
    {t fuel spent : ℕ} {ctrl : QbfCtrl} (hc : ctrl.Valid n ψ.clauses.length)
    (σ : ℕ → Bool) {S' : Config} :
    let allVars := ψ.blocks.flatten
    let N := allVars.length
    let M := ψ.clauses.length
    let r := qbfBlockAssignRule n M allVars (qbfCtrlPred n ctrlFrom) (qbfCtrlPred n ctrlTo)
      (ψ.blocks.getD s [])
    StepInst (qbfAlphabet n M N) r
      (qbfConfigList n M N t ctrl fuel spent (prefixAssign (blockOffset ψ s) allVars σ) : Config)
      S' ↔
      t = 0 ∧ 0 < fuel ∧ ctrl = ctrlFrom ∧
      ∃ w : List Bool, w.length = (ψ.blocks[s]'(by rw [hwf.1]; exact hs)).length ∧
        S' = (qbfConfigList n M N 0 ctrlTo (fuel - 1) (spent + 1)
          (prefixAssign (blockOffset ψ (s + 1)) allVars
            (QBF.updates σ (ψ.blocks[s]'(by rw [hwf.1]; exact hs)) w)) : Config) := by
  intro allVars N M r
  have hs_lt : s < ψ.blocks.length := by rw [hwf.1]; exact hs
  have hgetD : ψ.blocks.getD s [] = ψ.blocks[s]'hs_lt := list_getD_eq_getElem _ _ hs_lt
  have hnd : allVars.Nodup := hwf.2.1
  have hus : (ψ.blocks.getD s []).map (qbfVarIdx allVars) =
      (List.range (ψ.blocks[s]'hs_lt).length).map (fun j => blockOffset ψ s + j) := by
    rw [hgetD]; exact map_qbfVarIdx_block hnd hs_lt
  have hoff_succ := blockOffset_succ hs_lt
  have hoff_le_N : blockOffset ψ (s + 1) ≤ N := blockOffset_le_length ψ (s + 1)
  have hcb_from := qbfCtrlPred_bounds hcf
  have hcons_eval : ∀ (τ : GroundSubst) (hτ1 : τ.time 1 = 0) (f : TimestampedFact),
      List.count f (r.consumed.map (TimestampedFormula.subst τ)) =
        (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfCtrlPred n ctrlFrom, []⟩, 0⟩ then 1 else 0) +
        ((List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
          if f = ⟨⟨qbfUnsetPred n M (blockOffset ψ s + j), []⟩, 0⟩ then 1 else 0).sum := by
    intro τ hτ1 f
    simp only [r, qbfBlockAssignRule_eq_mk, hus, List.map_cons, List.map_map, List.count_cons,
      qbfFuelFormula_eq, TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, hτ1,
        Nat.add_zero,
      List.map_nil, Function.comp_def, count_eq_ite]
    rw [list_count_map_eq_sum]; omega
  have hcre_eval : ∀ (τ : GroundSubst) (w : List Bool) (hτ0 : τ.time 0 = 0)
      (hfo : ∀ j < (ψ.blocks[s]'hs_lt).length,
        τ.fo ⟨0, blockOffset ψ s + j⟩ = qbfBoolGroundTerm (w.getD j false)) (f : TimestampedFact),
      List.count f (r.created.map (TimestampedFormula.subst τ)) =
        (if f = ⟨⟨qbfSpentPred, []⟩, 1⟩ then 1 else 0) +
        (if f = ⟨⟨qbfCtrlPred n ctrlTo, []⟩, 0⟩ then 1 else 0) +
        ((List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
          if f = ⟨⟨qbfValSetPred n M (blockOffset ψ s + j),
            [qbfBoolGroundTerm (w.getD j false)]⟩, 0⟩ then 1 else 0).sum := by
    intro τ w hτ0 hfo f
    simp only [r, qbfBlockAssignRule_eq_mk, hus, List.map_cons, List.map_map, List.count_cons,
      qbfSpentFormula_eq, TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, Term.subst_var,
        hτ0, Nat.zero_add,
      List.map_nil, Function.comp_def, count_eq_ite]
    have hmap_eq : (List.range (ψ.blocks[s]'hs_lt).length).map
          (fun x => TimestampedFact.mk
            ⟨qbfValSetPred n M (blockOffset ψ s + x), [τ.fo ⟨0, blockOffset ψ s + x⟩]⟩ 0) =
        (List.range (ψ.blocks[s]'hs_lt).length).map
          (fun j => TimestampedFact.mk
            ⟨qbfValSetPred n M (blockOffset ψ s + j), [qbfBoolGroundTerm (w.getD j false)]⟩ 0) := by
      apply List.map_congr_left; intro j hj
      have hj' := List.mem_range.mp hj
      rw [hfo j hj']
    rw [hmap_eq, list_count_map_eq_sum]; omega
  constructor
  · rintro ⟨τ, hm, hS'⟩
    obtain ⟨rfl, hτ0, hτ1⟩ := clock0_forces_t0 hc (rfl : r.globalTimeVar = 0)
      (by simp [r, qbfBlockAssignRule_eq_mk]) (by simp [r, qbfBlockAssignRule_eq_mk,
        qbfGuards_eq]) hm
    have hpre := hm.2.2.2.2.1
    have hfuel_mem : qbfFuelFormula.subst τ ∈
        (qbfConfigList n M N 0 ctrl fuel spent (prefixAssign (blockOffset ψ s) allVars σ) :
          Config) := by
      apply Multiset.mem_of_le hpre
      exact Multiset.mem_coe.mpr (List.mem_map_of_mem
        (by simp [InstantaneousRule.precondition_eq_cons_append, r, qbfBlockAssignRule_eq_mk]))
    have hfuel_pos : 0 < fuel := qbfConfigList_mem_fuel_pos hc (by
      simpa [qbfFuelFormula_eq, TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk] using hfuel_mem)
    have hctrl_eq : ctrl = ctrlFrom :=
      qbfCtrlPred_inj hc hcf (qbfBlockAssignRule_ctrl_eq hcb_from ⟨τ, hm, hS'⟩).symm
    subst hctrl_eq
    have hfo_bool : ∀ j < (ψ.blocks[s]'hs_lt).length,
        ∃ b : Bool, τ.fo ⟨0, blockOffset ψ s + j⟩ = qbfBoolGroundTerm b := by
      intro j hj
      have hu_in : blockOffset ψ s + j ∈ (ψ.blocks.getD s []).map (qbfVarIdx allVars) := by
        rw [hus]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      have hval_mem : (TimestampedFormula.mk
          ⟨qbfValPred n M (blockOffset ψ s + j), [.var ⟨0, blockOffset ψ s + j⟩]⟩ 1 0).subst τ ∈
          (qbfConfigList n M N 0 ctrl fuel spent (prefixAssign (blockOffset ψ s) allVars σ) :
            Config) := by
        apply Multiset.mem_of_le hpre
        refine Multiset.mem_coe.mpr (List.mem_map_of_mem ?_)
        simp only [InstantaneousRule.precondition_eq_cons_append, r, qbfBlockAssignRule_eq_mk,
          List.cons_append,
          List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr (Or.inl ⟨blockOffset ψ s + j, List.mem_map.mp hu_in, rfl⟩))
      exact qbfConfigList_mem_val hc (by
        simpa [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk,
          Term.subst_var] using hval_mem)
    let w : List Bool := (List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
      τ.fo ⟨0, blockOffset ψ s + j⟩ == qbfBoolGroundTerm true
    have hw_len : w.length = (ψ.blocks[s]'hs_lt).length := by simp [w]
    have hfo_w : ∀ j < (ψ.blocks[s]'hs_lt).length,
        τ.fo ⟨0, blockOffset ψ s + j⟩ = qbfBoolGroundTerm (w.getD j false) := by
      intro j hj
      rw [list_getD_eq_getElem _ _ (by omega)]
      obtain ⟨b, hb⟩ := hfo_bool j hj
      cases b <;> simp [w, hb, qbfBoolGroundTerm_eq]
    refine ⟨rfl, hfuel_pos, rfl, w, hw_len, Multiset.ext.mpr fun f => ?_⟩
    have hcnt := stepInst_sub_add_count hpre hS' f
    have hdiff := qbfBlockAssignRule_varSum_diff (n := n) (M := M) hnd hs_lt σ w hw_len f
    have hf_ite := ite_pred_add_one f ⟨⟨qbfFuelPred, []⟩, 0⟩ hfuel_pos
    have hs_ite := ite_succ_eq f ⟨⟨qbfSpentPred, []⟩, 1⟩ spent
    rw [hcons_eval τ hτ1 f, hcre_eval τ w hτ0 hfo_w f, qbfConfigList_count] at hcnt
    rw [qbfConfigList_count]
    dsimp only [N, allVars] at hcnt ⊢
    omega
  · rintro ⟨rfl, hfuel_pos, rfl, w, hw_len, rfl⟩
    let τ : GroundSubst :=
      { fo := fun v =>
          if v.idx < blockOffset ψ s then .const 0
          else qbfBoolGroundTerm (w.getD (v.idx - blockOffset ψ s) false)
        time := fun _ => 0 }
    have hfo_w : ∀ j < (ψ.blocks[s]'hs_lt).length,
        τ.fo ⟨0, blockOffset ψ s + j⟩ = qbfBoolGroundTerm (w.getD j false) := by
      intro j _; have hnot : ¬ blockOffset ψ s + j < blockOffset ψ s := by omega
      simp [τ, hnot]
    have hsplit : List.range N =
        List.range (blockOffset ψ s) ++
        (List.range (ψ.blocks[s]'hs_lt).length).map (fun j => blockOffset ψ s + j) ++
        (List.range (N - blockOffset ψ (s + 1))).map (fun j => blockOffset ψ (s + 1) + j) := by
      have hN : N = blockOffset ψ s + (ψ.blocks[s]'hs_lt).length +
          (N - blockOffset ψ (s + 1)) := by omega
      conv_lhs => rw [hN, List.range_add, List.range_add]
      simp [hoff_succ]
    have hpre_le :
        ((r.precondition (qbfAlphabet n M N)).map (TimestampedFormula.subst τ) : Config) ≤
        (qbfConfigList n M N 0 ctrl fuel spent (prefixAssign (blockOffset ψ s) allVars σ) :
          Config) := by
      rw [Multiset.le_iff_count]; intro f; rw [qbfConfigList_count]
      simp only [qbfTimePred_eq]
      simp only [InstantaneousRule.precondition_eq_cons_append, InstantaneousRule.timeFormula_eq_mk,
        r,
        qbfBlockAssignRule_eq_mk, hus, qbfAlphabet_timePred, List.cons_append, List.map_cons,
          List.map_append,
        List.map_map, Multiset.coe_count, List.count_cons, List.count_append,
        qbfClock0Formula_eq, qbfFuelFormula_eq, TimestampedFormula.subst_eq_mk,
          AtomicFormula.subst_eq_mk,
        Term.subst_var, List.map_nil, Function.comp_def, count_eq_ite, τ, Nat.add_zero]
      have hc_val : List.count f ((List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
          TimestampedFact.mk ⟨qbfValPred n M (blockOffset ψ s + j),
            [qbfBoolGroundTerm (w.getD j false)]⟩ 0) ≤
          ((List.range N).map fun u =>
            (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
            (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)).sum := by
        rw [list_count_map_eq_sum, hsplit, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.map_map]
        have h1 : ((List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
              if f = ⟨⟨qbfValPred n M (blockOffset ψ s + j),
                [qbfBoolGroundTerm (w.getD j false)]⟩, 0⟩ then 1 else 0).sum ≤
            ((List.range (ψ.blocks[s]'hs_lt).length).map
              ((fun u =>
                (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
                (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)) ∘
                fun j => blockOffset ψ s + j)).sum := by
          generalize List.range (ψ.blocks[s]'hs_lt).length = l
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply]
            cases w.getD a false <;> omega
        omega
      have hc_unset : List.count f ((List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
          TimestampedFact.mk ⟨qbfUnsetPred n M (blockOffset ψ s + j), []⟩ 0) ≤
          ((List.range N).map fun u =>
            if f = (match prefixAssign (blockOffset ψ s) allVars σ u with
              | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
              | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1
              else 0).sum := by
        rw [list_count_map_eq_sum, hsplit, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.map_map]
        have hcongr : (List.range (ψ.blocks[s]'hs_lt).length).map
            ((fun u => if f = (match prefixAssign (blockOffset ψ s) allVars σ u with
              | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
              | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) ∘
              fun j => blockOffset ψ s + j) =
            (List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
              if f = ⟨⟨qbfUnsetPred n M (blockOffset ψ s + j), []⟩, 0⟩ then 1 else 0 := by
          apply List.map_congr_left; intro j _
          have hnot0 : ¬ blockOffset ψ s + j < blockOffset ψ s := by omega
          simp [prefixAssign, hnot0]
        rw [hcongr]; omega
      have hmap_val_eq : (List.range (ψ.blocks[s]'hs_lt).length).map
            (fun x => TimestampedFact.mk ⟨qbfValPred n M (blockOffset ψ s + x),
              [if blockOffset ψ s + x < blockOffset ψ s then GroundTerm.const 0
                else qbfBoolGroundTerm (w.getD (blockOffset ψ s + x - blockOffset ψ s) false)]⟩ 0) =
          (List.range (ψ.blocks[s]'hs_lt).length).map fun j =>
            TimestampedFact.mk ⟨qbfValPred n M (blockOffset ψ s + j),
              [qbfBoolGroundTerm (w.getD j false)]⟩ 0 := by
        apply List.map_congr_left; intro j _
        have hnot : ¬ blockOffset ψ s + j < blockOffset ψ s := by omega
        simp [hnot]
      have hsum_split : ((List.range N).map fun u =>
          (if f = (match prefixAssign (blockOffset ψ s) allVars σ u with
              | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
              | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
          (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
          (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)).sum =
          ((List.range N).map fun u =>
            if f = (match prefixAssign (blockOffset ψ s) allVars σ u with
              | none => ⟨⟨qbfUnsetPred n M u, []⟩, 0⟩
              | some b => ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0).sum +
          ((List.range N).map fun u =>
            (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
            (if f = ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)).sum := by
        rw [list_sum_map_add]
        congr 1; apply List.map_congr_left; intro u _; omega
      rw [hsum_split, hmap_val_eq]
      have hf1 : (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then 1 else 0) ≤
          (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then fuel else 0) := by split_ifs <;> omega
      omega
    have hfresh_nil : r.freshFoVars = [] := by
      rw [List.eq_nil_iff_forall_not_mem]; intro v hv
      simp only [InstantaneousRule.freshFoVars_eq_filter, List.mem_filter, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, List.contains_eq_mem, decide_eq_true_eq] at hv
      have hpost := hv.1
      have hnot := hv.2
      simp only [InstantaneousRule.postFoVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
        List.mem_append,
        r, qbfBlockAssignRule_eq_mk, List.mem_cons, List.mem_map] at hpost
      apply hnot
      simp only [InstantaneousRule.preFoVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
        List.mem_append,
        r, qbfBlockAssignRule_eq_mk, List.mem_cons, List.mem_map]
      rcases hpost with ⟨f, (rfl | ⟨u, hu, rfl⟩) | (rfl | rfl | ⟨u, hu, rfl⟩), hvf⟩
      · exact ⟨qbfClock0Formula, Or.inl (Or.inl rfl), hvf⟩
      · exact ⟨_, Or.inl (Or.inr ⟨u, hu, rfl⟩), hvf⟩
      · simp [qbfSpentFormula_eq, AtomicFormula.foVars_eq_flatMap] at hvf
      · simp [AtomicFormula.foVars_eq_flatMap] at hvf
      · exact ⟨⟨⟨qbfValPred n M u, [.var ⟨0, u⟩]⟩, 1, 0⟩, Or.inl (Or.inr ⟨u, hu, rfl⟩), hvf⟩
    have hm : MatchesRule (qbfAlphabet n M N) r
        (qbfConfigList n M N 0 ctrl fuel spent (prefixAssign (blockOffset ψ s) allVars σ) : Config)
        τ := by
      refine ⟨?_, ?_, (fun v hv => by rw [hfresh_nil] at hv; cases hv),
        (fun v₁ hv₁ => by rw [hfresh_nil] at hv₁; cases hv₁), hpre_le, ?_⟩
      · intro v hv
        simp only [InstantaneousRule.preFoVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
          List.mem_append,
          r, qbfBlockAssignRule_eq_mk, hus, List.mem_cons, List.mem_map, List.mem_range] at hv
        rcases hv with ⟨f, (rfl | ⟨u, ⟨j, hj, rfl⟩, rfl⟩) | (rfl | rfl | ⟨u, _, rfl⟩), hvf⟩
        · simp [qbfClock0Formula_eq, AtomicFormula.foVars_eq_flatMap] at hvf
        · have hv_eq : v = ⟨0, blockOffset ψ s + j⟩ := by
            simpa [AtomicFormula.foVars_eq_flatMap, Term.foVars_var] using hvf
          subst hv_eq
          rw [hfo_w j hj]
          refine ⟨⟨⟨⟨qbfValPred n M (blockOffset ψ s + j),
              [qbfBoolGroundTerm (w.getD j false)]⟩, 0⟩, ?_, ?_⟩, ?_⟩
          · rw [qbfConfigList_mem_iff]
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨blockOffset ψ s + j, by omega, ?_⟩)))))
            cases w.getD j false
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · simp [TimestampedFact.subterms_eq_atom_subterms, AtomicFact.subterms_eq_flatMap,
            GroundTerm.subterms_const]
          · cases w.getD j false <;> rfl
        · simp [qbfFuelFormula_eq, AtomicFormula.foVars_eq_flatMap] at hvf
        · simp [AtomicFormula.foVars_eq_flatMap] at hvf
        · simp [AtomicFormula.foVars_eq_flatMap] at hvf
      · intro tv _
        exact ⟨⟨⟨qbfTimePred, []⟩, 0⟩, by rw [qbfConfigList_mem_iff]; exact Or.inl rfl, rfl⟩
      · intro c hc
        simp only [r, qbfBlockAssignRule_eq_mk, qbfGuards_eq, List.mem_cons, List.not_mem_nil,
          or_false]
          at hc
        rcases hc with rfl | rfl <;> simp [τ]
    refine ⟨τ, hm, Multiset.ext.mpr fun f => ?_⟩
    have hcnt := stepInst_sub_add_count hpre_le rfl f
    have hdiff := qbfBlockAssignRule_varSum_diff (n := n) (M := M) hnd hs_lt σ w hw_len f
    have hf_ite := ite_pred_add_one f ⟨⟨qbfFuelPred, []⟩, 0⟩ hfuel_pos
    have hs_ite := ite_succ_eq f ⟨⟨qbfSpentPred, []⟩, 1⟩ spent
    rw [hcons_eval τ rfl f, hcre_eval τ w rfl hfo_w f, qbfConfigList_count] at hcnt
    rw [qbfConfigList_count]
    dsimp only [N, allVars] at hcnt ⊢
    omega

/-- Exact one-step characterization of `qbfEarlyGoalRule k` on a canonical configuration. -/
theorem qbfEarlyGoalRule_step_iff {n M N k t fuel spent : ℕ} (hk : k < n)
    {ctrl : QbfCtrl} (hc : ctrl.Valid n M) (assign : ℕ → Option Bool) {S' : Config} :
    StepInst (qbfAlphabet n M N) (qbfEarlyGoalRule k)
      (qbfConfigList n M N t ctrl fuel spent assign : Config) S' ↔
      t = 0 ∧ 0 < fuel ∧ ctrl = .stage (2 * k + 1) ∧
        S' = (qbfConfigList n M N 0 .earlyGoal (fuel - 1) (spent + 1) assign : Config) := by
  have hst_val : (QbfCtrl.stage (2 * k + 1)).Valid n M := by simp [QbfCtrl.Valid]; omega
  constructor
  · rintro ⟨τ, hm, hS'⟩
    obtain ⟨rfl, hτ0, hτ1⟩ := clock0_forces_t0 hc rfl (by simp [qbfEarlyGoalRule_eq_mk])
      (by simp [qbfEarlyGoalRule_eq_mk, qbfGuards_eq]) hm
    have hpre := hm.2.2.2.2.1
    have hfuel_mem : qbfFuelFormula.subst τ ∈
        (qbfConfigList n M N 0 ctrl fuel spent assign : Config) := by
      apply Multiset.mem_of_le hpre
      exact Multiset.mem_coe.mpr (List.mem_map_of_mem
        (by simp [InstantaneousRule.precondition_eq_cons_append, qbfEarlyGoalRule_eq_mk]))
    have hfuel_pos : 0 < fuel := qbfConfigList_mem_fuel_pos hc (by
      simpa [qbfFuelFormula_eq, TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk] using hfuel_mem)
    have hst_mem : (TimestampedFormula.mk ⟨qbfStagePred (2 * k + 1), []⟩ 1 0).subst τ ∈
        (qbfConfigList n M N 0 ctrl fuel spent assign : Config) := by
      apply Multiset.mem_of_le hpre
      exact Multiset.mem_coe.mpr (List.mem_map_of_mem
        (by simp [InstantaneousRule.precondition_eq_cons_append, qbfEarlyGoalRule_eq_mk]))
    have hctrl_eq : ctrl = .stage (2 * k + 1) := by
      have heq := (qbfConfigList_mem_ctrl_eq (n := n) (M := M) (p := qbfStagePred (2 * k + 1))
        (by simp only [qbfStagePred_eq]; omega)
        (by simpa [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk] using hst_mem)).1
      exact qbfCtrlPred_inj hc hst_val
        (show qbfCtrlPred n ctrl = qbfCtrlPred n (.stage (2 * k + 1)) from heq.symm)
    subst hctrl_eq
    refine ⟨rfl, hfuel_pos, rfl, Multiset.ext.mpr fun f => ?_⟩
    have hcnt := stepInst_sub_add_count hpre hS' f
    simp only [qbfEarlyGoalRule_eq_mk, List.map_cons, List.map_nil, List.count_cons, List.count_nil,
      qbfFuelFormula_eq, qbfSpentFormula_eq, TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk, hτ0, hτ1,
      Nat.add_zero, Nat.zero_add, count_eq_ite] at hcnt
    rw [qbfConfigList_count, ite_ctrl_stage] at hcnt
    rw [qbfConfigList_count, ite_ctrl_earlyGoal]
    have hf_ite := ite_pred_add_one f ⟨⟨qbfFuelPred, []⟩, 0⟩ hfuel_pos
    have hs_ite := ite_succ_eq f ⟨⟨qbfSpentPred, []⟩, 1⟩ spent
    omega
  · rintro ⟨rfl, hfuel_pos, rfl, rfl⟩
    let τ : GroundSubst := ⟨fun _ => .const 0, fun _ => 0⟩
    have hpre_le :
        (((qbfEarlyGoalRule k).precondition (qbfAlphabet n M N)).map
          (TimestampedFormula.subst τ) : Config) ≤
        (qbfConfigList n M N 0 (.stage (2 * k + 1)) fuel spent assign : Config) := by
      rw [Multiset.le_iff_count]; intro f; rw [qbfConfigList_count, ite_ctrl_stage]
      simp only [InstantaneousRule.precondition_eq_cons_append, InstantaneousRule.timeFormula_eq_mk,
        qbfEarlyGoalRule_eq_mk,
        qbfAlphabet_timePred, qbfClock0Formula_eq, qbfFuelFormula_eq,
          TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        Multiset.coe_count, List.count_cons, List.count_nil, count_eq_ite, τ, Nat.add_zero]
      rw [ite_time_zero]
      have hf1 : (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then 1 else 0) ≤
          (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then fuel else 0) := by split_ifs <;> omega
      omega
    refine ⟨τ, ⟨by simp [InstantaneousRule.preFoVars_eq_dedup, qbfEarlyGoalRule_eq_mk,
      qbfClock0Formula_eq,
      qbfFuelFormula_eq, AtomicFormula.foVars_eq_flatMap],
      fun tv _ => ⟨⟨⟨qbfTimePred, []⟩, 0⟩, by rw [qbfConfigList_mem_iff]; exact Or.inl rfl, rfl⟩,
      by simp [InstantaneousRule.freshFoVars_eq_filter, InstantaneousRule.postFoVars_eq_dedup,
        qbfEarlyGoalRule_eq_mk,
        qbfClock0Formula_eq, qbfSpentFormula_eq, AtomicFormula.foVars_eq_flatMap],
      by simp [InstantaneousRule.freshFoVars_eq_filter, InstantaneousRule.postFoVars_eq_dedup,
        qbfEarlyGoalRule_eq_mk,
        qbfClock0Formula_eq, qbfSpentFormula_eq, AtomicFormula.foVars_eq_flatMap],
      hpre_le, fun c hc => by
        simp only [qbfEarlyGoalRule_eq_mk, qbfGuards_eq, List.mem_cons, List.not_mem_nil,
          or_false] at hc
        rcases hc with rfl | rfl <;> simp [τ]⟩, Multiset.ext.mpr fun f => ?_⟩
    have hcnt := stepInst_sub_add_count hpre_le rfl f
    have hcons : List.count f ((qbfEarlyGoalRule k).consumed.map (TimestampedFormula.subst τ)) =
        (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfStagePred (2 * k + 1), []⟩, 0⟩ then 1 else 0) := by
      simp only [qbfEarlyGoalRule_eq_mk, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil,
        qbfFuelFormula_eq, TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, τ,
          Nat.add_zero,
        count_eq_ite]; omega
    have hcre : List.count f ((qbfEarlyGoalRule k).created.map (TimestampedFormula.subst τ)) =
        (if f = ⟨⟨qbfSpentPred, []⟩, 1⟩ then 1 else 0) +
        (if f = ⟨⟨qbfEarlyGoalPred, []⟩, 0⟩ then 1 else 0) := by
      simp only [qbfEarlyGoalRule_eq_mk, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil,
        qbfSpentFormula_eq, TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, τ,
          Nat.add_zero,
        Nat.zero_add, count_eq_ite]; omega
    rw [hcons, hcre, qbfConfigList_count, ite_ctrl_stage] at hcnt
    rw [qbfConfigList_count, ite_ctrl_earlyGoal]
    have hf_ite := ite_pred_add_one f ⟨⟨qbfFuelPred, []⟩, 0⟩ hfuel_pos
    have hs_ite := ite_succ_eq f ⟨⟨qbfSpentPred, []⟩, 1⟩ spent
    omega

/-- Exact one-step characterization of `qbfCheckLitRule n M c u pol` on a canonical
configuration. -/
theorem qbfCheckLitRule_step_iff {n M N c u : ℕ} (hc_lt : c < M) (hu : u < N) (pol : Bool)
    {t fuel spent : ℕ} {ctrl : QbfCtrl} (hctrl : ctrl.Valid n M) (assign : ℕ → Option Bool)
    {S' : Config} :
    StepInst (qbfAlphabet n M N) (qbfCheckLitRule n M c u pol)
      (qbfConfigList n M N t ctrl fuel spent assign : Config) S' ↔
      t = 0 ∧ 0 < fuel ∧ ctrl = .check c ∧ assign u = some pol ∧
        S' = (qbfConfigList n M N 0 (.check (c + 1)) (fuel - 1) (spent + 1) assign : Config) := by
  have hchk_val : (QbfCtrl.check c).Valid n M := by simp [QbfCtrl.Valid]; omega
  constructor
  · rintro ⟨τ, hm, hS'⟩
    obtain ⟨rfl, hτ0, hτ1⟩ := clock0_forces_t0 hctrl rfl (by simp [qbfCheckLitRule_eq_mk])
      (by simp [qbfCheckLitRule_eq_mk, qbfGuards_eq]) hm
    have hpre := hm.2.2.2.2.1
    have hfuel_mem : qbfFuelFormula.subst τ ∈
        (qbfConfigList n M N 0 ctrl fuel spent assign : Config) := by
      apply Multiset.mem_of_le hpre
      exact Multiset.mem_coe.mpr (List.mem_map_of_mem
        (by simp [InstantaneousRule.precondition_eq_cons_append, qbfCheckLitRule_eq_mk]))
    have hfuel_pos : 0 < fuel := qbfConfigList_mem_fuel_pos hctrl (by
      simpa [qbfFuelFormula_eq, TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk] using hfuel_mem)
    have hchk_mem : (TimestampedFormula.mk ⟨qbfCheckPred n c, []⟩ 1 0).subst τ ∈
        (qbfConfigList n M N 0 ctrl fuel spent assign : Config) := by
      apply Multiset.mem_of_le hpre
      exact Multiset.mem_coe.mpr (List.mem_map_of_mem
        (by simp [InstantaneousRule.precondition_eq_cons_append, qbfCheckLitRule_eq_mk]))
    have hctrl_eq : ctrl = .check c := by
      have heq := (qbfConfigList_mem_ctrl_eq (n := n) (M := M) (p := qbfCheckPred n c)
        (by simp only [qbfCheckPred_eq]; omega)
        (by simpa [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk] using hchk_mem)).1
      exact qbfCtrlPred_inj hctrl hchk_val
        (show qbfCtrlPred n ctrl = qbfCtrlPred n (.check c) from heq.symm)
    subst hctrl_eq
    have hvs_mem : (TimestampedFormula.mk ⟨qbfValSetPred n M u, [qbfBoolTerm pol]⟩ 1 0).subst τ ∈
        (qbfConfigList n M N 0 (.check c) fuel spent assign : Config) := by
      apply Multiset.mem_of_le hpre
      exact Multiset.mem_coe.mpr (List.mem_map_of_mem
        (by simp [InstantaneousRule.precondition_eq_cons_append, qbfCheckLitRule_eq_mk]))
    have hbt : (qbfBoolTerm pol).subst τ.fo = qbfBoolGroundTerm pol := by cases pol <;> rfl
    have hassign_u : assign u = some pol := qbfConfigList_mem_valSet hchk_val (by
      simpa [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, hbt] using hvs_mem)
    refine ⟨rfl, hfuel_pos, rfl, hassign_u, Multiset.ext.mpr fun f => ?_⟩
    have hcnt := stepInst_sub_add_count hpre hS' f
    simp only [qbfCheckLitRule_eq_mk, List.map_cons, List.map_nil, List.count_cons, List.count_nil,
      qbfFuelFormula_eq, qbfSpentFormula_eq, TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk, hτ0, hτ1,
      Nat.add_zero, Nat.zero_add, count_eq_ite] at hcnt
    rw [qbfConfigList_count, ite_ctrl_check] at hcnt
    rw [qbfConfigList_count, ite_ctrl_check]
    have hf_ite := ite_pred_add_one f ⟨⟨qbfFuelPred, []⟩, 0⟩ hfuel_pos
    have hs_ite := ite_succ_eq f ⟨⟨qbfSpentPred, []⟩, 1⟩ spent
    omega
  · rintro ⟨rfl, hfuel_pos, rfl, hassign_u, rfl⟩
    let τ : GroundSubst := ⟨fun _ => .const 0, fun _ => 0⟩
    have hvs_sub : ∀ f : TimestampedFact,
        (if f = ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm pol]⟩, 0⟩ then 1 else 0) ≤
        ((List.range N).map fun u' =>
          (if f = (match assign u' with
              | none => ⟨⟨qbfUnsetPred n M u', []⟩, 0⟩
              | some b => ⟨⟨qbfValSetPred n M u', [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
          (if f = ⟨⟨qbfValPred n M u', [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
          (if f = ⟨⟨qbfValPred n M u', [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)).sum := by
      intro f
      have hmem : u ∈ List.range N := List.mem_range.mpr hu
      have hle := List.le_sum_of_mem (List.mem_map_of_mem hmem (f := fun u' =>
        (if f = (match assign u' with
            | none => ⟨⟨qbfUnsetPred n M u', []⟩, 0⟩
            | some b => ⟨⟨qbfValSetPred n M u', [qbfBoolGroundTerm b]⟩, 0⟩) then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u', [qbfBoolGroundTerm false]⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfValPred n M u', [qbfBoolGroundTerm true]⟩, 0⟩ then 1 else 0)))
      by_cases hf : f = ⟨⟨qbfValSetPred n M u, [qbfBoolGroundTerm pol]⟩, 0⟩
      · simp [hf, hassign_u] at hle ⊢; omega
      · simp [hf]
    have hpre_le :
        (((qbfCheckLitRule n M c u pol).precondition (qbfAlphabet n M N)).map
          (TimestampedFormula.subst τ) : Config) ≤
        (qbfConfigList n M N 0 (.check c) fuel spent assign : Config) := by
      rw [Multiset.le_iff_count]; intro f
      have hvs_f := hvs_sub f
      rw [qbfConfigList_count, ite_ctrl_check]
      have hbt : (qbfBoolTerm pol).subst τ.fo = qbfBoolGroundTerm pol := by cases pol <;> rfl
      simp only [InstantaneousRule.precondition_eq_cons_append, InstantaneousRule.timeFormula_eq_mk,
        qbfCheckLitRule_eq_mk,
        qbfAlphabet_timePred, qbfClock0Formula_eq, qbfFuelFormula_eq,
          TimestampedFormula.subst_eq_mk,
        AtomicFormula.subst_eq_mk, hbt, List.cons_append, List.nil_append, List.map_cons,
          List.map_nil,
        Multiset.coe_count, List.count_cons, List.count_nil, count_eq_ite, τ, Nat.add_zero]
      rw [ite_time_zero]
      have hf1 : (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then 1 else 0) ≤
          (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then fuel else 0) := by split_ifs <;> omega
      omega
    refine ⟨τ, ⟨by
        simp [InstantaneousRule.preFoVars_eq_dedup, qbfCheckLitRule_eq_mk, qbfClock0Formula_eq,
          qbfFuelFormula_eq,
          AtomicFormula.foVars_eq_flatMap, qbfBoolTerm_eq, Term.foVars_const],
      fun tv _ => ⟨⟨⟨qbfTimePred, []⟩, 0⟩, by rw [qbfConfigList_mem_iff]; exact Or.inl rfl, rfl⟩,
      by simp [InstantaneousRule.freshFoVars_eq_filter, InstantaneousRule.postFoVars_eq_dedup,
        qbfCheckLitRule_eq_mk,
        qbfClock0Formula_eq, qbfSpentFormula_eq, AtomicFormula.foVars_eq_flatMap, qbfBoolTerm_eq,
          Term.foVars_const],
      by simp [InstantaneousRule.freshFoVars_eq_filter, InstantaneousRule.postFoVars_eq_dedup,
        qbfCheckLitRule_eq_mk,
        qbfClock0Formula_eq, qbfSpentFormula_eq, AtomicFormula.foVars_eq_flatMap, qbfBoolTerm_eq,
          Term.foVars_const],
      hpre_le, fun gc hgc => by
        simp only [qbfCheckLitRule_eq_mk, qbfGuards_eq, List.mem_cons, List.not_mem_nil,
          or_false] at hgc
        rcases hgc with rfl | rfl <;> simp [τ]⟩, Multiset.ext.mpr fun f => ?_⟩
    have hcnt := stepInst_sub_add_count hpre_le rfl f
    have hcons : List.count f
        ((qbfCheckLitRule n M c u pol).consumed.map (TimestampedFormula.subst τ)) =
        (if f = ⟨⟨qbfFuelPred, []⟩, 0⟩ then 1 else 0) +
        (if f = ⟨⟨qbfCheckPred n c, []⟩, 0⟩ then 1 else 0) := by
      simp only [qbfCheckLitRule_eq_mk, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil,
        qbfFuelFormula_eq, TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, τ,
          Nat.add_zero,
        count_eq_ite]; omega
    have hcre : List.count f
        ((qbfCheckLitRule n M c u pol).created.map (TimestampedFormula.subst τ)) =
        (if f = ⟨⟨qbfSpentPred, []⟩, 1⟩ then 1 else 0) +
        (if f = ⟨⟨qbfCheckPred n (c + 1), []⟩, 0⟩ then 1 else 0) := by
      simp only [qbfCheckLitRule_eq_mk, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil,
        qbfSpentFormula_eq, TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, τ,
          Nat.add_zero,
        Nat.zero_add, count_eq_ite]; omega
    rw [hcons, hcre, qbfConfigList_count, ite_ctrl_check] at hcnt
    rw [qbfConfigList_count, ite_ctrl_check]
    have hf_ite := ite_pred_add_one f ⟨⟨qbfFuelPred, []⟩, 0⟩ hfuel_pos
    have hs_ite := ite_succ_eq f ⟨⟨qbfSpentPred, []⟩, 1⟩ spent
    omega

/-! ### Semantic API Equations for Control Locations and Partial Assignments -/

/-- Validity characterization for `QbfCtrl.stage`. -/
theorem QbfCtrl.valid_stage (n M s : ℕ) : (QbfCtrl.stage s).Valid n M ↔ s ≤ 2 * n := Iff.rfl

/-- Validity characterization for `QbfCtrl.earlyGoal`. -/
theorem QbfCtrl.valid_earlyGoal (n M : ℕ) : QbfCtrl.earlyGoal.Valid n M ↔ True := Iff.rfl

/-- Validity characterization for `QbfCtrl.check`. -/
theorem QbfCtrl.valid_check (n M c : ℕ) : (QbfCtrl.check c).Valid n M ↔ c ≤ M := Iff.rfl

/-- Control predicate for `QbfCtrl.stage`. -/
theorem qbfCtrlPred_stage (n s : ℕ) : qbfCtrlPred n (.stage s) = qbfStagePred s := rfl

/-- Control predicate for `QbfCtrl.earlyGoal`. -/
theorem qbfCtrlPred_earlyGoal (n : ℕ) : qbfCtrlPred n .earlyGoal = qbfEarlyGoalPred := rfl

/-- Control predicate for `QbfCtrl.check`. -/
theorem qbfCtrlPred_check (n c : ℕ) : qbfCtrlPred n (.check c) = qbfCheckPred n c := rfl

/-- Conditional expansion of `prefixAssign`. -/
theorem prefixAssign_eq_ite (offset : ℕ) (allVars : List ℕ) (σ : ℕ → Bool) (u : ℕ) :
    prefixAssign offset allVars σ u =
      if u < offset then some (σ (allVars.getD u 0)) else none := rfl

end Papers.arxiv_2401_05585
