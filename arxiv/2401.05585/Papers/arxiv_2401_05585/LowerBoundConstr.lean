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

public import Papers.arxiv_2401_05585.Encoding
public import Papers.arxiv_2401_05585.Sigma3SAT
import Papers.arxiv_2401_05585.PolyTimeOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Reduction Gadget from $\Sigma_{2n+1}$-3SAT to $1$-Simple PPSs

This module constructs the polynomial-time mapping `qbfToScenario n : Prenex3CNF → PlanningScenario`
used in the $\Sigma_{2n+1}^P$-hardness proof (Theorem `thm:lower-bound`, Section 4.2 of
`arXiv:2401.05585`) and proves its polynomial-time computability and structural invariants: every
computed instance is a $1$-simple (hence $\eta$-simple for every $\eta \ge 1$) progressing planning
scenario whose initial facts all have size at most $2$.

## Main definitions

* `Papers.arxiv_2401_05585.qbfVarIdx`: unary variable index inside the flattened prefix.
* `Papers.arxiv_2401_05585.qbfAlphabet`: planning alphabet for a prenex 3-CNF instance.
* `Papers.arxiv_2401_05585.qbfToScenario`: polynomial-time reduction mapping any `Prenex3CNF` to
  a `1`-simple progressing planning scenario.

## Main results

* `Papers.arxiv_2401_05585.computableInPolyTime_qbfToScenario`: `qbfToScenario n` is computable in
  polynomial time.
* `Papers.arxiv_2401_05585.qbfToScenario_isPPS`: every output of `qbfToScenario n` is a valid
  progressing planning scenario.
* `Papers.arxiv_2401_05585.qbfToScenario_isEtaSimple`: every output of `qbfToScenario n` is
  `η`-simple for all `η ≥ 1`.
* `Papers.arxiv_2401_05585.qbfToScenario_isInitBounded`: every output of `qbfToScenario n` has
  initial fact size bounded by `K` for all `K ≥ 2`.

## References

* T. Ban Kirigin, J. Comer, M. Kanovich, A. Scedrov, C. Talcott, *Technical Report: Time-Bounded
  Resilience*, arXiv:2401.05585 (2024), Section 4.2, Theorem `thm:lower-bound`.
-/

public section

namespace Papers.arxiv_2401_05585

open Cslib.Complexity Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Variable indexing and predicate numbering -/

/-- Index of variable `v` in `allVars` (returning `allVars.length` if absent). -/
def qbfVarIdx (allVars : List ℕ) (v : ℕ) : ℕ :=
  ((allVars.zipIdx.find? fun p => p.1 == v).map Prod.snd).getD allVars.length

/-- Fixed predicate ID for `Time`. -/
abbrev qbfTimePred : ℕ := 0
/-- Fixed predicate ID for `Clock0` (locks global time to `0` on instantaneous rules). -/
abbrev qbfClock0Pred : ℕ := 1
/-- Fixed predicate ID for `GoalAnchor` (`.goal` predicate present in every configuration). -/
abbrev qbfGoalAnchorPred : ℕ := 2
/-- Fixed predicate ID for `Fuel` (consumed once per instantaneous step). -/
abbrev qbfFuelPred : ℕ := 3
/-- Fixed predicate ID for `Spent` (created with offset `1` on each instantaneous step). -/
abbrev qbfSpentPred : ℕ := 4
/-- Fixed predicate ID for `EarlyGoal` (reached by Duplicator at Spoiler turns if not disrupted). -/
abbrev qbfEarlyGoalPred : ℕ := 5
/-- Predicate ID for game stage `s` (`0 ≤ s ≤ 2 * n`). -/
abbrev qbfStagePred (s : ℕ) : ℕ := 6 + s
/-- Predicate ID for clause-verification stage `c` (`0 ≤ c ≤ M`). -/
abbrev qbfCheckPred (n c : ℕ) : ℕ := 2 * n + 7 + c
/-- Predicate ID for unset variable `u` (`u < N`). -/
abbrev qbfUnsetPred (n M u : ℕ) : ℕ := 2 * n + M + 8 + 3 * u
/-- Predicate ID for Boolean value pool of variable `u` (`u < N`). -/
abbrev qbfValPred (n M u : ℕ) : ℕ := 2 * n + M + 8 + 3 * u + 1
/-- Predicate ID for chosen truth value of variable `u` (`u < N`). -/
abbrev qbfValSetPred (n M u : ℕ) : ℕ := 2 * n + M + 8 + 3 * u + 2

/-- Constant ground term encoding Boolean `b`. -/
abbrev qbfBoolTerm (b : Bool) : Term := .const (if b then 1 else 0)

/-- Constant ground term encoding Boolean `b` as a `GroundTerm`. -/
abbrev qbfBoolGroundTerm (b : Bool) : GroundTerm := .const (if b then 1 else 0)

/-- Fallback valid `1`-simple PPS with empty `goalSpec` (hence never resilient). -/
@[expose] def dummyFalseScenario : PlanningScenario :=
  { alphabet :=
      { baseTypes := [0]
        consts := []
        funs := []
        preds := [⟨0, .time, []⟩]
        timePred := 0 }
    systemRules := []
    goalSpec := []
    critSpec := []
    updateRules := []
    initConfig := [⟨⟨0, []⟩, 0⟩] }

/-- Shared guard list `T = T₁ ∧ T ≥ T₁` for every instantaneous rule in `qbfToScenario`. -/
@[expose] def qbfGuards : List TimeConstraint :=
  [TimeConstraint.eqConstraint 0 1, TimeConstraint.geConstraint 0 1]

/-- Shared `Clock0@T₁` side-condition formula. -/
@[expose] def qbfClock0Formula : TimestampedFormula := ⟨⟨qbfClock0Pred, []⟩, 1, 0⟩

/-- Shared `Fuel@T₁` consumed formula. -/
@[expose] def qbfFuelFormula : TimestampedFormula := ⟨⟨qbfFuelPred, []⟩, 1, 0⟩

/-- Shared `Spent@(T+1)` created formula (`offset = 1` ensures progressing condition (iii)). -/
@[expose] def qbfSpentFormula : TimestampedFormula := ⟨⟨qbfSpentPred, []⟩, 0, 1⟩

/-- Planning alphabet for a prenex 3-CNF instance with `2 * n + 1` blocks, `M` clauses, and `N`
variables. -/
@[expose] def qbfAlphabet (n M N : ℕ) : PlanningAlphabet :=
  { baseTypes := [0]
    consts := [⟨0, 0⟩, ⟨1, 0⟩]
    funs := []
    preds :=
      [⟨0, .time, []⟩, ⟨1, .system, []⟩, ⟨2, .goal, []⟩,
       ⟨3, .system, []⟩, ⟨4, .system, []⟩, ⟨5, .system, []⟩] ++
      ((List.range (2 * n + 1)).map fun s => ⟨qbfStagePred s, .system, []⟩) ++
      ((List.range (M + 1)).map fun c => ⟨qbfCheckPred n c, .system, []⟩) ++
      ((List.range N).flatMap fun u =>
        [⟨qbfUnsetPred n M u, .system, []⟩,
         ⟨qbfValPred n M u, .system, [0]⟩,
         ⟨qbfValSetPred n M u, .system, [0]⟩])
    timePred := 0 }

/-- Instantaneous rule atomically assigning all variables in a quantifier block `blk` while moving
control from `fromPred` to `toPred`. -/
@[expose] def qbfBlockAssignRule (n M : ℕ) (allVars : List ℕ) (fromPred toPred : ℕ)
    (blk : List ℕ) : InstantaneousRule :=
  let us := blk.map (qbfVarIdx allVars)
  { globalTimeVar := 0
    sideCond := qbfClock0Formula ::
      us.map fun u => ⟨⟨qbfValPred n M u, [.var ⟨0, u⟩]⟩, 1, 0⟩
    consumed := qbfFuelFormula :: ⟨⟨fromPred, []⟩, 1, 0⟩ ::
      us.map fun u => ⟨⟨qbfUnsetPred n M u, []⟩, 1, 0⟩
    created := qbfSpentFormula :: ⟨⟨toPred, []⟩, 0, 0⟩ ::
      us.map fun u => ⟨⟨qbfValSetPred n M u, [.var ⟨0, u⟩]⟩, 0, 0⟩
    guards := qbfGuards }

/-- Instantaneous rule allowing Duplicator to reach `EarlyGoal` from Spoiler's turn `Stage (2k+1)`
if Spoiler does not disrupt at `Stage (2k+1)`. -/
@[expose] def qbfEarlyGoalRule (k : ℕ) : InstantaneousRule :=
  { globalTimeVar := 0
    sideCond := [qbfClock0Formula]
    consumed := [qbfFuelFormula, ⟨⟨qbfStagePred (2 * k + 1), []⟩, 1, 0⟩]
    created := [qbfSpentFormula, ⟨⟨qbfEarlyGoalPred, []⟩, 0, 0⟩]
    guards := qbfGuards }

/-- Instantaneous rule verifying clause `c` via one satisfied literal `(u, pol)`. -/
@[expose] def qbfCheckLitRule (n M c u : ℕ) (pol : Bool) : InstantaneousRule :=
  { globalTimeVar := 0
    sideCond := [qbfClock0Formula, ⟨⟨qbfValSetPred n M u, [qbfBoolTerm pol]⟩, 1, 0⟩]
    consumed := [qbfFuelFormula, ⟨⟨qbfCheckPred n c, []⟩, 1, 0⟩]
    created := [qbfSpentFormula, ⟨⟨qbfCheckPred n (c + 1), []⟩, 0, 0⟩]
    guards := qbfGuards }

/-- Goal configuration specification: either `EarlyGoal` or all `M` clauses checked (`Check M`),
paired with `GoalAnchor`. -/
@[expose] def qbfGoalSpec (n M : ℕ) : List ConfigSpec :=
  [⟨[⟨⟨qbfGoalAnchorPred, []⟩, 0, 0⟩, ⟨⟨qbfEarlyGoalPred, []⟩, 1, 0⟩], []⟩,
   ⟨[⟨⟨qbfGoalAnchorPred, []⟩, 0, 0⟩, ⟨⟨qbfCheckPred n M, []⟩, 1, 0⟩], []⟩]

/-- Initial configuration of the QBF evaluation game gadget. -/
@[expose] def qbfInitConfig (n M N : ℕ) : List TimestampedFact :=
  [⟨⟨qbfTimePred, []⟩, 0⟩,
   ⟨⟨qbfClock0Pred, []⟩, 0⟩,
   ⟨⟨qbfGoalAnchorPred, []⟩, 0⟩,
   ⟨⟨qbfStagePred 0, []⟩, 0⟩] ++
  List.replicate (2 * n + M + 2) ⟨⟨qbfFuelPred, []⟩, 0⟩ ++
  ((List.range N).flatMap fun u =>
    [⟨⟨qbfUnsetPred n M u, []⟩, 0⟩,
     ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩,
     ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩])

/-- Core planning scenario constructed for a well-formed `(2 * n + 1)`-block `Prenex3CNF`. -/
@[expose] def qbfScenarioCore (n : ℕ) (ψ : Prenex3CNF) : PlanningScenario :=
  let allVars := ψ.blocks.flatten
  let N := allVars.length
  let M := ψ.clauses.length
  let dupStageRules : List Rule :=
    (List.range n).flatMap fun k =>
      [Rule.inst (qbfBlockAssignRule n M allVars (qbfStagePred (2 * k)) (qbfStagePred (2 * k + 1))
          (ψ.blocks.getD (2 * k) [])),
       Rule.inst (qbfEarlyGoalRule k)]
  let finalDupRule : Rule :=
    Rule.inst (qbfBlockAssignRule n M allVars (qbfStagePred (2 * n)) (qbfCheckPred n 0)
      (ψ.blocks.getD (2 * n) []))
  let checkRules : List Rule :=
    ψ.clauses.zipIdx.flatMap fun cp =>
      cp.1.map fun lit =>
        Rule.inst (qbfCheckLitRule n M cp.2 (qbfVarIdx allVars lit.1) lit.2)
  let spoilRules : List InstantaneousRule :=
    (List.range n).map fun k =>
      qbfBlockAssignRule n M allVars (qbfStagePred (2 * k + 1)) (qbfStagePred (2 * k + 2))
        (ψ.blocks.getD (2 * k + 1) [])
  { alphabet := qbfAlphabet n M N
    systemRules := Rule.tick :: (dupStageRules ++ (finalDupRule :: checkRules))
    goalSpec := qbfGoalSpec n M
    critSpec := []
    updateRules := spoilRules
    initConfig := qbfInitConfig n M N }

/-- The polynomial-time reduction from `SigmaThreeSAT n` to the `(n, a, b)`-resilience problem
on `1`-simple progressing planning scenarios (Theorem `thm:lower-bound`). Malformed instances are
mapped to `dummyFalseScenario`. -/
@[expose] def qbfToScenario (n : ℕ) (ψ : Prenex3CNF) : PlanningScenario :=
  if ψ.wellFormedBool (2 * n + 1) then qbfScenarioCore n ψ else dummyFalseScenario

/-! ### Variable indexing lemmas -/

/-- If `v ∈ allVars`, then `qbfVarIdx allVars v < allVars.length` and
`allVars[qbfVarIdx allVars v] = v`. -/
theorem qbfVarIdx_spec {allVars : List ℕ} {v : ℕ} (hv : v ∈ allVars) :
    ∃ hlt : qbfVarIdx allVars v < allVars.length, allVars[qbfVarIdx allVars v]'hlt = v := by
  unfold qbfVarIdx
  cases hf : allVars.zipIdx.find? (fun p => p.1 == v) with
  | none =>
    exfalso
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv
    have hmem : (v, i) ∈ allVars.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simp [hi, hget]
    have hnone := List.find?_eq_none.mp hf (v, i) hmem
    simp at hnone
  | some p =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hlt : p.2 < allVars.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hmem
      cases hmem
    rw [List.getElem?_eq_getElem hlt] at hmem
    injection hmem with hget
    simp only [Option.map_some, Option.getD_some]
    exact ⟨hlt, hget.trans hpred⟩

/-- For a duplicate-free list, `qbfVarIdx allVars allVars[i] = i`. -/
theorem qbfVarIdx_getElem {allVars : List ℕ} (hnd : allVars.Nodup) {i : ℕ}
    (hi : i < allVars.length) : qbfVarIdx allVars allVars[i] = i := by
  obtain ⟨hlt, hget⟩ := qbfVarIdx_spec (List.getElem_mem hi)
  exact (List.Nodup.getElem_inj_iff hnd).mp hget

/-- For a duplicate-free list, `qbfVarIdx allVars` is injective on members of `allVars`. -/
theorem qbfVarIdx_inj {allVars : List ℕ} {u v : ℕ}
    (hu : u ∈ allVars) (hv : v ∈ allVars) (heq : qbfVarIdx allVars u = qbfVarIdx allVars v) :
    u = v := by
  obtain ⟨hu_lt, hu_get⟩ := qbfVarIdx_spec hu
  obtain ⟨hv_lt, hv_get⟩ := qbfVarIdx_spec hv
  rw [← hu_get, ← hv_get]
  congr 1

/-- `qbfVarIdx allVars v < allVars.length` whenever `v ∈ allVars`. -/
theorem qbfVarIdx_lt {allVars : List ℕ} {v : ℕ} (hv : v ∈ allVars) :
    qbfVarIdx allVars v < allVars.length := (qbfVarIdx_spec hv).1

/-! ### Polynomial-time computability of `qbfToScenario` -/

private theorem polyCons {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : α → List β}
    (hf : ComputableInPolyTime f encA encB)
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun x => f x :: g x) encA (encList encB) :=
  ((cons encB).comp (hf.prod hg)).of_enc_eq fun _ => rfl

private theorem polyAppend {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → List β}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun x => f x ++ g x) encA (encList encB) :=
  ((listAppend encB).comp (hf.prod hg)).of_enc_eq fun _ => rfl

private theorem polyList1 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (fun x => [f x]) encA (encList encB) :=
  polyCons hf (const [])

private theorem polyList2 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β}
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x => [f x, g x]) encA (encList encB) :=
  polyCons hf (polyList1 hg)

private theorem polyList3 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g h : α → β}
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB)
    (hh : ComputableInPolyTime h encA encB) :
    ComputableInPolyTime (fun x => [f x, g x, h x]) encA (encList encB) :=
  polyCons hf (polyList2 hg hh)

private theorem computableInPolyTime_qbfVarIdx :
    ComputableInPolyTime (fun p : List ℕ × ℕ => qbfVarIdx p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  unfold qbfVarIdx
  have hzip : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) := by fun_prop
  have hfind : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx.find? fun q => q.1 == p.2)
      (encPair (encList encNat) encNat) (encOption (encPair encNat encUnary)) :=
    findWithInput hzip (by fun_prop)
  have hmap : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.1.zipIdx.find? fun q => q.1 == p.2).map Prod.snd)
      (encPair (encList encNat) encNat) (encOption encUnary) := by fun_prop
  exact optionGetDWithInput hmap (by fun_prop)

private theorem computableInPolyTime_predDecl_u0 :
    ComputableInPolyTime (fun id : ℕ => PredDecl.mk id .system []) encUnary encPredDecl :=
  (encPredDecl_mk_polyTime unary_to_binary (const PredKind.system)
    (const ([] : List ℕ))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_predDecl_u1 :
    ComputableInPolyTime (fun id : ℕ => PredDecl.mk id .system [0]) encUnary encPredDecl :=
  (encPredDecl_mk_polyTime unary_to_binary (const PredKind.system)
    (const ([0] : List ℕ))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_qbfAlphabet (n : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => qbfAlphabet n p.1 p.2)
      (encPair encUnary encUnary) encPlanningAlphabet := by
  unfold qbfAlphabet
  have hfixed : ComputableInPolyTime (fun _ : ℕ × ℕ =>
      ([⟨0, .time, []⟩, ⟨1, .system, []⟩, ⟨2, .goal, []⟩,
        ⟨3, .system, []⟩, ⟨4, .system, []⟩, ⟨5, .system, []⟩] : List PredDecl))
      (encPair encUnary encUnary) (encList encPredDecl) := const _
  have hstage : ComputableInPolyTime (fun _ : ℕ × ℕ =>
      ((List.range (2 * n + 1)).map fun s => PredDecl.mk (qbfStagePred s) .system []))
      (encPair encUnary encUnary) (encList encPredDecl) := const _
  have hcheck : ComputableInPolyTime (fun p : ℕ × ℕ =>
      (List.range (p.1 + 1)).map fun c => PredDecl.mk (qbfCheckPred n c) .system [])
      (encPair encUnary encUnary) (encList encPredDecl) := by
    refine mapWithInput (by fun_prop) ?_
    have hid : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => qbfCheckPred n q.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
    exact (computableInPolyTime_predDecl_u0.comp hid).of_enc_eq fun _ => rfl
  have hvars : ComputableInPolyTime (fun p : ℕ × ℕ =>
      (List.range p.2).flatMap fun u =>
        [PredDecl.mk (qbfUnsetPred n p.1 u) .system [],
         PredDecl.mk (qbfValPred n p.1 u) .system [0],
         PredDecl.mk (qbfValSetPred n p.1 u) .system [0]])
      (encPair encUnary encUnary) (encList encPredDecl) := by
    refine flatMapWithInput (encB := encPredDecl) (by fun_prop) ?_
    have hp0 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => PredDecl.mk (qbfUnsetPred n q.1.1 q.2) .system [])
        (encPair (encPair encUnary encUnary) encUnary) encPredDecl :=
      (computableInPolyTime_predDecl_u0.comp (by fun_prop)).of_enc_eq fun _ => rfl
    have hp1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => PredDecl.mk (qbfValPred n q.1.1 q.2) .system [0])
        (encPair (encPair encUnary encUnary) encUnary) encPredDecl :=
      (computableInPolyTime_predDecl_u1.comp (by fun_prop)).of_enc_eq fun _ => rfl
    have hp2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => PredDecl.mk (qbfValSetPred n q.1.1 q.2) .system [0])
        (encPair (encPair encUnary encUnary) encUnary) encPredDecl :=
      (computableInPolyTime_predDecl_u1.comp (by fun_prop)).of_enc_eq fun _ => rfl
    exact polyList3 hp0 hp1 hp2
  have hpreds : ComputableInPolyTime (fun p : ℕ × ℕ => (qbfAlphabet n p.1 p.2).preds)
      (encPair encUnary encUnary) (encList encPredDecl) :=
    polyAppend (polyAppend (polyAppend hfixed hstage) hcheck) hvars
  exact encPlanningAlphabet_mk_polyTime (const [0])
    (const ([⟨0, 0⟩, ⟨1, 0⟩] : List ConstDecl)) (const []) hpreds (const 0)

private theorem computableInPolyTime_unaryFormula0 :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => TimestampedFormula.mk ⟨p.1, []⟩ p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encTimestampedFormula := by
  have hat : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => AtomicFormula.mk p.1 [])
      (encPair encUnary (encPair encUnary encUnary)) encAtomicFormula :=
    encAtomicFormula_mk_polyTime (unary_to_binary.comp (fst _ _)) (const [])
  have htv : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1)
      (encPair encUnary (encPair encUnary encUnary)) encNat :=
    unary_to_binary.comp ((fst _ _).comp (snd _ _))
  have hoff : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encNat :=
    unary_to_binary.comp ((snd _ _).comp (snd _ _))
  exact encTimestampedFormula_mk_polyTime hat htv hoff

private theorem computableInPolyTime_varTerm :
    ComputableInPolyTime (fun u : ℕ => Term.var ⟨0, u⟩) encUnary encTerm := by
  have hfv : ComputableInPolyTime (fun u : ℕ => FoVar.mk 0 u) encUnary encFoVar :=
    encFoVar_mk_polyTime (const 0) unary_to_binary
  have htup : ComputableInPolyTime
      (fun u : ℕ => (((false, false), (FoVar.mk 0 u, (0, (0, 0)))) : TermTokenTuple))
      encUnary encTermTokenTuple :=
    (const (false, false)).prod (hfv.prod (const (0, (0, 0))))
  have htt : ComputableInPolyTime (fun u : ℕ => TermToken.var ⟨0, u⟩)
      encUnary encTermToken :=
    computableInPolyTime_of_word_eq htup fun _ => rfl
  exact computableInPolyTime_of_word_eq (polyList1 htt) fun _ => rfl

private theorem computableInPolyTime_qbfBlockAssignRule (n : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        qbfBlockAssignRule n p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary (encList encNat)) (encPair encUnary encUnary))
        (encList encNat))
      encInstantaneousRule := by
  let encP := encPair (encPair (encPair encUnary (encList encNat)) (encPair encUnary encUnary))
    (encList encNat)
  have hus : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ => p.2.map (qbfVarIdx p.1.1.2))
      encP (encList encUnary) := by
    refine mapWithInput (snd _ _) ?_
    exact (computableInPolyTime_qbfVarIdx.comp
      (((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod (snd _ _))).of_enc_eq
      fun _ => rfl
  have hside_tail : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        (p.2.map (qbfVarIdx p.1.1.2)).map fun u =>
          TimestampedFormula.mk ⟨qbfValPred n p.1.1.1 u, [.var ⟨0, u⟩]⟩ 1 0)
      encP (encList encTimestampedFormula) := by
    refine mapWithInput hus ?_
    have hpred : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ => qbfValPred n q.1.1.1.1 q.2)
        (encPair encP encUnary) encNat :=
      (unary_to_binary.comp (by fun_prop)).of_enc_eq fun _ => rfl
    have hargs : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ => [Term.var ⟨0, q.2⟩])
        (encPair encP encUnary) (encList encTerm) :=
      polyList1 ((computableInPolyTime_varTerm.comp (snd _ _)).of_enc_eq fun _ => rfl)
    exact encTimestampedFormula_mk_polyTime
      (encAtomicFormula_mk_polyTime hpred hargs) (const 1) (const 0)
  have hside : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        (qbfBlockAssignRule n p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2).sideCond)
      encP (encList encTimestampedFormula) :=
    polyCons (const qbfClock0Formula) hside_tail
  have hcons_tail : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        (p.2.map (qbfVarIdx p.1.1.2)).map fun u =>
          TimestampedFormula.mk ⟨qbfUnsetPred n p.1.1.1 u, []⟩ 1 0)
      encP (encList encTimestampedFormula) := by
    refine mapWithInput hus ?_
    have hpred : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ => qbfUnsetPred n q.1.1.1.1 q.2)
        (encPair encP encUnary) encUnary := by fun_prop
    exact (computableInPolyTime_unaryFormula0.comp (hpred.prod (const (1, 0)))).of_enc_eq
      fun _ => rfl
  have hfrom : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        TimestampedFormula.mk ⟨p.1.2.1, []⟩ 1 0)
      encP encTimestampedFormula :=
    (computableInPolyTime_unaryFormula0.comp
      ((((fst _ _).comp ((snd _ _).comp (fst _ _)))).prod (const (1, 0)))).of_enc_eq fun _ => rfl
  have hcons : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        (qbfBlockAssignRule n p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2).consumed)
      encP (encList encTimestampedFormula) :=
    polyCons (const qbfFuelFormula) (polyCons hfrom hcons_tail)
  have hcre_tail : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        (p.2.map (qbfVarIdx p.1.1.2)).map fun u =>
          TimestampedFormula.mk ⟨qbfValSetPred n p.1.1.1 u, [.var ⟨0, u⟩]⟩ 0 0)
      encP (encList encTimestampedFormula) := by
    refine mapWithInput hus ?_
    have hpred : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ => qbfValSetPred n q.1.1.1.1 q.2)
        (encPair encP encUnary) encNat :=
      (unary_to_binary.comp (by fun_prop)).of_enc_eq fun _ => rfl
    have hargs : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ => [Term.var ⟨0, q.2⟩])
        (encPair encP encUnary) (encList encTerm) :=
      polyList1 ((computableInPolyTime_varTerm.comp (snd _ _)).of_enc_eq fun _ => rfl)
    exact encTimestampedFormula_mk_polyTime
      (encAtomicFormula_mk_polyTime hpred hargs) (const 0) (const 0)
  have hto : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        TimestampedFormula.mk ⟨p.1.2.2, []⟩ 0 0)
      encP encTimestampedFormula :=
    (computableInPolyTime_unaryFormula0.comp
      ((((snd _ _).comp ((snd _ _).comp (fst _ _)))).prod (const (0, 0)))).of_enc_eq fun _ => rfl
  have hcre : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        (qbfBlockAssignRule n p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2).created)
      encP (encList encTimestampedFormula) :=
    polyCons (const qbfSpentFormula) (polyCons hto hcre_tail)
  exact encInstantaneousRule_mk_polyTime (const 0) hside hcons hcre (const qbfGuards)

private theorem computableInPolyTime_qbfCheckLitRule (n : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Bool => qbfCheckLitRule n p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBool)
      encInstantaneousRule := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encBool
  have hvsPred : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Bool => qbfValSetPred n p.1.1.1 p.1.2) encP encNat :=
    (unary_to_binary.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hterm : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Bool => [qbfBoolTerm p.2]) encP (encList encTerm) :=
    ((of_finite (fun b : Bool => [qbfBoolTerm b]) (encIn := encBool)
      (encOut := encList encTerm)).comp (snd _ _)).of_enc_eq fun _ => rfl
  have hside2 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Bool =>
        TimestampedFormula.mk ⟨qbfValSetPred n p.1.1.1 p.1.2, [qbfBoolTerm p.2]⟩ 1 0)
      encP encTimestampedFormula :=
    encTimestampedFormula_mk_polyTime (encAtomicFormula_mk_polyTime hvsPred hterm) (const 1)
      (const 0)
  have hside : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Bool => (qbfCheckLitRule n p.1.1.1 p.1.1.2 p.1.2 p.2).sideCond)
      encP (encList encTimestampedFormula) :=
    polyList2 (const qbfClock0Formula) hside2
  have hc0 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Bool => TimestampedFormula.mk ⟨qbfCheckPred n p.1.1.2, []⟩ 1 0)
      encP encTimestampedFormula :=
    (computableInPolyTime_unaryFormula0.comp
      ((by fun_prop :
          ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Bool => qbfCheckPred n p.1.1.2)
            encP encUnary).prod (const (1, 0)))).of_enc_eq fun _ => rfl
  have hcons : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Bool => (qbfCheckLitRule n p.1.1.1 p.1.1.2 p.1.2 p.2).consumed)
      encP (encList encTimestampedFormula) :=
    polyList2 (const qbfFuelFormula) hc0
  have hc1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Bool =>
        TimestampedFormula.mk ⟨qbfCheckPred n (p.1.1.2 + 1), []⟩ 0 0)
      encP encTimestampedFormula :=
    (computableInPolyTime_unaryFormula0.comp
      ((by fun_prop :
          ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Bool => qbfCheckPred n (p.1.1.2 + 1))
            encP encUnary).prod (const (0, 0)))).of_enc_eq fun _ => rfl
  have hcre : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Bool => (qbfCheckLitRule n p.1.1.1 p.1.1.2 p.1.2 p.2).created)
      encP (encList encTimestampedFormula) :=
    polyList2 (const qbfSpentFormula) hc1
  exact encInstantaneousRule_mk_polyTime (const 0) hside hcons hcre (const qbfGuards)

private theorem computableInPolyTime_ruleInst :
    ComputableInPolyTime Rule.inst encInstantaneousRule encRule := by
  have h : ComputableInPolyTime (fun r : InstantaneousRule => some r)
      encInstantaneousRule (encOption encInstantaneousRule) := by fun_prop
  exact computableInPolyTime_of_word_eq h fun _ => rfl

private theorem computableInPolyTime_qbfInitConfig (n : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => qbfInitConfig n p.1 p.2)
      (encPair encUnary encUnary) (encList encTimestampedFact) := by
  unfold qbfInitConfig
  have hhead : ComputableInPolyTime (fun _ : ℕ × ℕ =>
      ([⟨⟨qbfTimePred, []⟩, 0⟩, ⟨⟨qbfClock0Pred, []⟩, 0⟩,
        ⟨⟨qbfGoalAnchorPred, []⟩, 0⟩, ⟨⟨qbfStagePred 0, []⟩, 0⟩] : List TimestampedFact))
      (encPair encUnary encUnary) (encList encTimestampedFact) := const _
  have hfuel : ComputableInPolyTime
      (fun p : ℕ × ℕ => List.replicate (2 * n + p.1 + 2) ⟨⟨qbfFuelPred, []⟩, 0⟩)
      (encPair encUnary encUnary) (encList encTimestampedFact) :=
    replicate (by fun_prop) (const (⟨⟨qbfFuelPred, []⟩, 0⟩ : TimestampedFact))
  have hvars : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.2).flatMap fun u =>
        [⟨⟨qbfUnsetPred n p.1 u, []⟩, 0⟩,
         ⟨⟨qbfValPred n p.1 u, [qbfBoolGroundTerm false]⟩, 0⟩,
         ⟨⟨qbfValPred n p.1 u, [qbfBoolGroundTerm true]⟩, 0⟩])
      (encPair encUnary encUnary) (encList encTimestampedFact) := by
    refine flatMapWithInput (encB := encTimestampedFact) (by fun_prop) ?_
    have hf0 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => TimestampedFact.mk ⟨qbfUnsetPred n q.1.1 q.2, []⟩ 0)
        (encPair (encPair encUnary encUnary) encUnary) encTimestampedFact :=
      encTimestampedFact_mk_polyTime
        (encAtomicFact_mk_polyTime ((unary_to_binary.comp (by fun_prop)).of_enc_eq fun _ => rfl)
          (const []))
        (const 0)
    have hf1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ =>
          TimestampedFact.mk ⟨qbfValPred n q.1.1 q.2, [qbfBoolGroundTerm false]⟩ 0)
        (encPair (encPair encUnary encUnary) encUnary) encTimestampedFact :=
      encTimestampedFact_mk_polyTime
        (encAtomicFact_mk_polyTime ((unary_to_binary.comp (by fun_prop)).of_enc_eq fun _ => rfl)
          (const [qbfBoolGroundTerm false]))
        (const 0)
    have hf2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ =>
          TimestampedFact.mk ⟨qbfValPred n q.1.1 q.2, [qbfBoolGroundTerm true]⟩ 0)
        (encPair (encPair encUnary encUnary) encUnary) encTimestampedFact :=
      encTimestampedFact_mk_polyTime
        (encAtomicFact_mk_polyTime ((unary_to_binary.comp (by fun_prop)).of_enc_eq fun _ => rfl)
          (const [qbfBoolGroundTerm true]))
        (const 0)
    exact polyList3 hf0 hf1 hf2
  exact polyAppend (polyAppend hhead hfuel) hvars

private theorem computableInPolyTime_qbfGoalSpec (n : ℕ) :
    ComputableInPolyTime (qbfGoalSpec n) encUnary (encList encConfigSpec) := by
  unfold qbfGoalSpec
  have hg1 : ComputableInPolyTime (fun _ : ℕ =>
      ConfigSpec.mk [⟨⟨qbfGoalAnchorPred, []⟩, 0, 0⟩, ⟨⟨qbfEarlyGoalPred, []⟩, 1, 0⟩] [])
      encUnary encConfigSpec := const _
  have hchkF : ComputableInPolyTime
      (fun M : ℕ => TimestampedFormula.mk ⟨qbfCheckPred n M, []⟩ 1 0)
      encUnary encTimestampedFormula :=
    (computableInPolyTime_unaryFormula0.comp
      ((by fun_prop :
          ComputableInPolyTime (fun M : ℕ => qbfCheckPred n M) encUnary encUnary).prod
        (const (1, 0)))).of_enc_eq fun _ => rfl
  have hg2 : ComputableInPolyTime (fun M : ℕ =>
      ConfigSpec.mk [⟨⟨qbfGoalAnchorPred, []⟩, 0, 0⟩, ⟨⟨qbfCheckPred n M, []⟩, 1, 0⟩] [])
      encUnary encConfigSpec :=
    encConfigSpec_mk_polyTime
      (polyList2 (const (⟨⟨qbfGoalAnchorPred, []⟩, 0, 0⟩ : TimestampedFormula)) hchkF)
      (const [])
  exact polyList2 hg1 hg2

private theorem computableInPolyTime_qbfScenarioCore (n : ℕ) :
    ComputableInPolyTime (qbfScenarioCore n) encPrenex3CNF encPlanningScenario := by
  have hall : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.blocks.flatten)
      encPrenex3CNF (encList encNat) := by fun_prop
  have hN : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.blocks.flatten.length)
      encPrenex3CNF encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.clauses.length)
      encPrenex3CNF encUnary := by fun_prop
  have halph : ComputableInPolyTime (fun ψ : Prenex3CNF => (qbfScenarioCore n ψ).alphabet)
      encPrenex3CNF encPlanningAlphabet :=
    ((computableInPolyTime_qbfAlphabet n).comp (hM.prod hN)).of_enc_eq fun _ => rfl
  have hdup : ComputableInPolyTime
      (fun ψ : Prenex3CNF => (List.range n).flatMap fun k =>
        [Rule.inst (qbfBlockAssignRule n ψ.clauses.length ψ.blocks.flatten
            (qbfStagePred (2 * k)) (qbfStagePred (2 * k + 1)) (ψ.blocks.getD (2 * k) [])),
         Rule.inst (qbfEarlyGoalRule k)])
      encPrenex3CNF (encList encRule) := by
    refine flatMapConst (List.range n) fun k _ => ?_
    have hblk : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.blocks.getD (2 * k) [])
        encPrenex3CNF (encList encNat) :=
      listGetDWithInput (by fun_prop) (const (2 * k)) []
    have hr1 : ComputableInPolyTime
        (fun ψ : Prenex3CNF => Rule.inst (qbfBlockAssignRule n ψ.clauses.length ψ.blocks.flatten
          (qbfStagePred (2 * k)) (qbfStagePred (2 * k + 1)) (ψ.blocks.getD (2 * k) [])))
        encPrenex3CNF encRule :=
      (computableInPolyTime_ruleInst.comp
        ((computableInPolyTime_qbfBlockAssignRule n).comp
          (((hM.prod hall).prod (const (qbfStagePred (2 * k), qbfStagePred (2 * k + 1)))).prod
            hblk))).of_enc_eq fun _ => rfl
    exact polyList2 hr1 (const (Rule.inst (qbfEarlyGoalRule k)))
  have hfinal : ComputableInPolyTime
      (fun ψ : Prenex3CNF => Rule.inst (qbfBlockAssignRule n ψ.clauses.length ψ.blocks.flatten
        (qbfStagePred (2 * n)) (qbfCheckPred n 0) (ψ.blocks.getD (2 * n) [])))
      encPrenex3CNF encRule := by
    have hblk : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.blocks.getD (2 * n) [])
        encPrenex3CNF (encList encNat) :=
      listGetDWithInput (by fun_prop) (const (2 * n)) []
    exact (computableInPolyTime_ruleInst.comp
      ((computableInPolyTime_qbfBlockAssignRule n).comp
        (((hM.prod hall).prod (const (qbfStagePred (2 * n), qbfCheckPred n 0))).prod
          hblk))).of_enc_eq fun _ => rfl
  have hchk : ComputableInPolyTime
      (fun ψ : Prenex3CNF => ψ.clauses.zipIdx.flatMap fun cp =>
        cp.1.map fun lit =>
          Rule.inst (qbfCheckLitRule n ψ.clauses.length cp.2
            (qbfVarIdx ψ.blocks.flatten lit.1) lit.2))
      encPrenex3CNF (encList encRule) := by
    let encCl := encList (encPair encNat encBool)
    have hzip : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.clauses.zipIdx)
        encPrenex3CNF (encList (encPair encCl encUnary)) := by fun_prop
    refine flatMapWithInput (encB := encRule) hzip ?_
    refine mapWithInput (by fun_prop :
        ComputableInPolyTime (fun p : Prenex3CNF × (Clause ℕ × ℕ) => p.2.1)
          (encPair encPrenex3CNF (encPair encCl encUnary)) encCl) ?_
    let encQ := encPair (encPair encPrenex3CNF (encPair encCl encUnary))
      (encPair encNat encBool)
    have hMq : ComputableInPolyTime (fun q : (Prenex3CNF × (Clause ℕ × ℕ)) × Literal ℕ =>
        q.1.1.clauses.length) encQ encUnary := hM.comp ((fst _ _).comp (fst _ _))
    have hcq : ComputableInPolyTime (fun q : (Prenex3CNF × (Clause ℕ × ℕ)) × Literal ℕ =>
        q.1.2.2) encQ encUnary := (snd _ _).comp ((snd _ _).comp (fst _ _))
    have huq : ComputableInPolyTime (fun q : (Prenex3CNF × (Clause ℕ × ℕ)) × Literal ℕ =>
        qbfVarIdx q.1.1.blocks.flatten q.2.1) encQ encUnary :=
      (computableInPolyTime_qbfVarIdx.comp
        ((hall.comp ((fst _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))).of_enc_eq
        fun _ => rfl
    have hpol : ComputableInPolyTime (fun q : (Prenex3CNF × (Clause ℕ × ℕ)) × Literal ℕ =>
        q.2.2) encQ encBool := (snd _ _).comp (snd _ _)
    exact (computableInPolyTime_ruleInst.comp
      ((computableInPolyTime_qbfCheckLitRule n).comp
        (((hMq.prod hcq).prod huq).prod hpol))).of_enc_eq fun _ => rfl
  have hsys : ComputableInPolyTime (fun ψ : Prenex3CNF => (qbfScenarioCore n ψ).systemRules)
      encPrenex3CNF (encList encRule) :=
    polyCons (const Rule.tick) (polyAppend hdup (polyCons hfinal hchk))
  have hgoal : ComputableInPolyTime (fun ψ : Prenex3CNF => (qbfScenarioCore n ψ).goalSpec)
      encPrenex3CNF (encList encConfigSpec) :=
    ((computableInPolyTime_qbfGoalSpec n).comp hM).of_enc_eq fun _ => rfl
  have hspoil : ComputableInPolyTime (fun ψ : Prenex3CNF => (qbfScenarioCore n ψ).updateRules)
      encPrenex3CNF (encList encInstantaneousRule) := by
    refine mapConst (List.range n) fun k _ => ?_
    have hblk : ComputableInPolyTime (fun ψ : Prenex3CNF => ψ.blocks.getD (2 * k + 1) [])
        encPrenex3CNF (encList encNat) :=
      listGetDWithInput (by fun_prop) (const (2 * k + 1)) []
    exact ((computableInPolyTime_qbfBlockAssignRule n).comp
      (((hM.prod hall).prod (const (qbfStagePred (2 * k + 1), qbfStagePred (2 * k + 2)))).prod
        hblk)).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime (fun ψ : Prenex3CNF => (qbfScenarioCore n ψ).initConfig)
      encPrenex3CNF (encList encTimestampedFact) :=
    ((computableInPolyTime_qbfInitConfig n).comp (hM.prod hN)).of_enc_eq fun _ => rfl
  exact encPlanningScenario_mk_polyTime halph hsys hgoal (const []) hspoil hinit

/-- `qbfToScenario n` is computable in polynomial time. -/
theorem computableInPolyTime_qbfToScenario (n : ℕ) :
    ComputableInPolyTime (qbfToScenario n) encPrenex3CNF encPlanningScenario := by
  unfold qbfToScenario
  exact (computableInPolyTime_wellFormedBool (2 * n + 1)).ite
    (computableInPolyTime_qbfScenarioCore n) (const dummyFalseScenario)

/-! ### Structural invariants: `IsPPS`, `IsEtaSimple`, and `IsInitBounded` -/

private theorem qbfAlphabet_preds_map_id (n M N : ℕ) :
    ((qbfAlphabet n M N).preds.map PredDecl.id).Nodup := by
  unfold qbfAlphabet
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, List.map_flatMap,
    Function.comp_def]
  have h1 : ([0, 1, 2, 3, 4, 5] : List ℕ).Nodup := by decide
  have h2 : ((List.range (2 * n + 1)).map (fun s => 6 + s)).Nodup :=
    List.nodup_range.map fun _ _ h => by omega
  have h3 : ((List.range (M + 1)).map (fun c => 2 * n + 7 + c)).Nodup :=
    List.nodup_range.map fun _ _ h => by omega
  have h4 : ((List.range N).flatMap fun u =>
      [2 * n + M + 8 + 3 * u, 2 * n + M + 8 + 3 * u + 1, 2 * n + M + 8 + 3 * u + 2]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hlt x hxa hxb
      simp only [List.length_range] at ha hb
      simp only [List.getElem_range, List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
      omega
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h1, h2, ?_⟩, h3, ?_⟩,
    h4, ?_⟩
  · intro x hx y hy
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp only [qbfStagePred]; omega
  · intro x hx y hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
      dsimp only [qbfCheckPred]; omega
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx2
      have := List.mem_range.mp hs
      dsimp only [qbfStagePred, qbfCheckPred]; omega
  · intro x hx y hy
    obtain ⟨u, _, hyu⟩ := List.mem_flatMap.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hyu
    dsimp only [qbfUnsetPred, qbfValPred, qbfValSetPred] at hyu
    rcases List.mem_append.mp hx with hx12 | hx3
    · rcases List.mem_append.mp hx12 with hx1 | hx2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
        omega
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx2
        have := List.mem_range.mp hs
        dsimp only [qbfStagePred]; omega
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx3
      have := List.mem_range.mp hc
      dsimp only [qbfCheckPred]; omega

/-- Helper to look up any declared predicate in `qbfAlphabet n M N` by membership. -/
theorem qbfAlphabet_findPred_of_mem {n M N : ℕ} {d : PredDecl}
    (hd : d ∈ (qbfAlphabet n M N).preds) :
    (qbfAlphabet n M N).findPred d.id = some d := by
  simp only [PlanningAlphabet.findPred_eq_find?]
  have hnd := qbfAlphabet_preds_map_id n M N
  cases hf : (qbfAlphabet n M N).preds.find? (fun p => p.id == d.id) with
  | none =>
    have := List.find?_eq_none.mp hf d hd
    simp at this
  | some d' =>
    have hmem' := List.mem_of_find?_eq_some hf
    have heq : d'.id = d.id :=
      beq_iff_eq.mp (List.find?_some (p := fun p : PredDecl => p.id == d.id) hf)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem'
    have hij : i = j := by
      have hmap_eq : ((qbfAlphabet n M N).preds.map PredDecl.id)[j]'(by simpa using hj) =
          ((qbfAlphabet n M N).preds.map PredDecl.id)[i]'(by simpa using hi) := by
        simpa using heq
      exact ((List.Nodup.getElem_inj_iff hnd).mp hmap_eq).symm
    subst hij
    rfl

theorem qbfAlphabet_findPred_fixed {n M N : ℕ} :
    (qbfAlphabet n M N).findPred qbfTimePred = some ⟨0, .time, []⟩ ∧
    (qbfAlphabet n M N).findPred qbfClock0Pred = some ⟨1, .system, []⟩ ∧
    (qbfAlphabet n M N).findPred qbfGoalAnchorPred = some ⟨2, .goal, []⟩ ∧
    (qbfAlphabet n M N).findPred qbfFuelPred = some ⟨3, .system, []⟩ ∧
    (qbfAlphabet n M N).findPred qbfSpentPred = some ⟨4, .system, []⟩ ∧
    (qbfAlphabet n M N).findPred qbfEarlyGoalPred = some ⟨5, .system, []⟩ :=
  ⟨qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨0, .time, []⟩)
      (by simp [qbfAlphabet]),
   qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨1, .system, []⟩)
      (by simp [qbfAlphabet]),
   qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨2, .goal, []⟩)
      (by simp [qbfAlphabet]),
   qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨3, .system, []⟩)
      (by simp [qbfAlphabet]),
   qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨4, .system, []⟩)
      (by simp [qbfAlphabet]),
   qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨5, .system, []⟩)
      (by simp [qbfAlphabet])⟩

theorem qbfAlphabet_findPred_stage {n M N s : ℕ} (hs : s ≤ 2 * n) :
    (qbfAlphabet n M N).findPred (qbfStagePred s) = some ⟨qbfStagePred s, .system, []⟩ :=
  qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨qbfStagePred s, .system, []⟩) (by
    simp only [qbfAlphabet, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨s, by omega, rfl⟩)))

theorem qbfAlphabet_findPred_check {n M N c : ℕ} (hc : c ≤ M) :
    (qbfAlphabet n M N).findPred (qbfCheckPred n c) = some ⟨qbfCheckPred n c, .system, []⟩ :=
  qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨qbfCheckPred n c, .system, []⟩) (by
    simp only [qbfAlphabet, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨c, by omega, rfl⟩))

theorem qbfAlphabet_findPred_unset {n M N u : ℕ} (hu : u < N) :
    (qbfAlphabet n M N).findPred (qbfUnsetPred n M u) =
      some ⟨qbfUnsetPred n M u, .system, []⟩ :=
  qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨qbfUnsetPred n M u, .system, []⟩)
    (by
      simp only [qbfAlphabet, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨u, hu, List.mem_cons_self⟩)

theorem qbfAlphabet_findPred_val {n M N u : ℕ} (hu : u < N) :
    (qbfAlphabet n M N).findPred (qbfValPred n M u) =
      some ⟨qbfValPred n M u, .system, [0]⟩ :=
  qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N) (d := ⟨qbfValPred n M u, .system, [0]⟩)
    (by
      simp only [qbfAlphabet, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨u, hu, List.mem_cons_of_mem _ List.mem_cons_self⟩)

theorem qbfAlphabet_findPred_valSet {n M N u : ℕ} (hu : u < N) :
    (qbfAlphabet n M N).findPred (qbfValSetPred n M u) =
      some ⟨qbfValSetPred n M u, .system, [0]⟩ :=
  qbfAlphabet_findPred_of_mem (n := n) (M := M) (N := N)
    (d := ⟨qbfValSetPred n M u, .system, [0]⟩) (by
      simp only [qbfAlphabet, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨u, hu, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)

/-- Time predicate of `qbfAlphabet`. -/
theorem qbfAlphabet_timePred (n M N : ℕ) : (qbfAlphabet n M N).timePred = 0 := rfl
private theorem qbfAlphabet_baseTypes (n M N : ℕ) : (qbfAlphabet n M N).baseTypes = [0] := rfl
private theorem qbfAlphabet_consts (n M N : ℕ) :
    (qbfAlphabet n M N).consts = [⟨0, 0⟩, ⟨1, 0⟩] := rfl

/-- `qbfAlphabet n M N` is a well-formed planning alphabet for all `n, M, N`. -/
theorem qbfAlphabet_wellFormed (n M N : ℕ) : (qbfAlphabet n M N).WellFormed := by
  have hnd := qbfAlphabet_preds_map_id n M N
  rw [PlanningAlphabet.wellFormed_iff_isWellFormedBool, PlanningAlphabet.isWellFormedBool_eq_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.contains_eq_mem, qbfAlphabet_timePred, qbfAlphabet_baseTypes, qbfAlphabet_consts]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hnd⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp
  · simp
  · simp [qbfAlphabet]
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  · intro f hf; simp [qbfAlphabet] at hf
  · intro p hp
    simp only [qbfAlphabet, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ((hfix | ⟨s, _, rfl⟩) | ⟨c, _, rfl⟩) | ⟨u, _, hv⟩
    · rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [List.not_mem_nil, false_implies, implies_true, true_and,
        show (PredKind.system == PredKind.time) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, bne_iff_ne]
      dsimp only [qbfStagePred]; omega
    · simp only [List.not_mem_nil, false_implies, implies_true, true_and,
        show (PredKind.system == PredKind.time) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, bne_iff_ne]
      dsimp only [qbfCheckPred]; omega
    · rcases hv with rfl | rfl | rfl
      · simp only [List.not_mem_nil, false_implies, implies_true, true_and,
          show (PredKind.system == PredKind.time) = false from rfl, Bool.false_eq_true,
          ↓reduceIte, bne_iff_ne]
        dsimp only [qbfUnsetPred]; omega
      · refine ⟨fun t ht => ht, ?_⟩
        simp only [show (PredKind.system == PredKind.time) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
        dsimp only [qbfValPred]; omega
      · refine ⟨fun t ht => ht, ?_⟩
        simp only [show (PredKind.system == PredKind.time) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
        dsimp only [qbfValSetPred]; omega
  · exact ⟨⟨0, .time, []⟩, by simp [qbfAlphabet], by decide⟩

private theorem qbfAtom_wellTyped_nullary {n M N p : ℕ} {k : PredKind}
    (hfp : (qbfAlphabet n M N).findPred p = some ⟨p, k, []⟩) :
    (AtomicFormula.mk p []).isWellTypedBool (qbfAlphabet n M N) = true := by
  simp [AtomicFormula.isWellTypedBool_eq_match, hfp]

private theorem qbfAtom_wellTyped_unary_var {n M N p u : ℕ} {k : PredKind}
    (hfp : (qbfAlphabet n M N).findPred p = some ⟨p, k, [0]⟩) :
    (AtomicFormula.mk p [.var ⟨0, u⟩]).isWellTypedBool (qbfAlphabet n M N) = true := by
  have hinf : (Term.var ⟨0, u⟩).inferType (qbfAlphabet n M N) = some 0 := rfl
  simp [AtomicFormula.isWellTypedBool_eq_match, hfp, hinf]

private theorem qbfAtom_wellTyped_unary_bool {n M N p : ℕ} {k : PredKind} (b : Bool)
    (hfp : (qbfAlphabet n M N).findPred p = some ⟨p, k, [0]⟩) :
    (AtomicFormula.mk p [qbfBoolTerm b]).isWellTypedBool (qbfAlphabet n M N) = true := by
  have hinf : (qbfBoolTerm b).inferType (qbfAlphabet n M N) = some 0 := by
    cases b <;> rfl
  simp [AtomicFormula.isWellTypedBool_eq_match, hfp, hinf]

private theorem qbfFact_wellTyped_nullary {n M N p ts : ℕ} {k : PredKind}
    (hfp : (qbfAlphabet n M N).findPred p = some ⟨p, k, []⟩) :
    (TimestampedFact.mk ⟨p, []⟩ ts).WellTyped (qbfAlphabet n M N) := by
  simp [TimestampedFact.wellTyped_iff_atom_wellTyped, AtomicFact.wellTyped_iff_isWellTypedBool,
    AtomicFact.isWellTypedBool_eq_match, hfp]

private theorem qbfFact_wellTyped_unary_bool {n M N p ts : ℕ} {k : PredKind} (b : Bool)
    (hfp : (qbfAlphabet n M N).findPred p = some ⟨p, k, [0]⟩) :
    (TimestampedFact.mk ⟨p, [qbfBoolGroundTerm b]⟩ ts).WellTyped (qbfAlphabet n M N) := by
  have hinf : (qbfBoolGroundTerm b).inferType (qbfAlphabet n M N) = some 0 := by
    cases b <;> rfl
  simp [TimestampedFact.wellTyped_iff_atom_wellTyped, AtomicFact.wellTyped_iff_isWellTypedBool,
    AtomicFact.isWellTypedBool_eq_match, hfp, hinf]

private theorem qbfBlockAssignRule_props {n M : ℕ} {allVars : List ℕ}
    {fromPred toPred : ℕ} {blk : List ℕ}
    (hfrom : (qbfAlphabet n M allVars.length).findPred fromPred = some ⟨fromPred, .system, []⟩)
    (hto : (qbfAlphabet n M allVars.length).findPred toPred = some ⟨toPred, .system, []⟩)
    (hfrom_ne_time : fromPred ≠ 0) (hto_ne_time : toPred ≠ 0)
    (hfrom_ne_to : fromPred ≠ toPred) (hfrom_ne_spent : fromPred ≠ qbfSpentPred)
    (hfrom_lt_varBase : fromPred < 2 * n + M + 8)
    (hto_lt_varBase : toPred < 2 * n + M + 8)
    (hblk : ∀ v ∈ blk, v ∈ allVars) :
    let r := qbfBlockAssignRule n M allVars fromPred toPred blk
    r.WellFormed (qbfAlphabet n M allVars.length) ∧
    r.IsProgressing ∧
    r.IsSystemInstRule (qbfAlphabet n M allVars.length) := by
  let N := allVars.length
  let sig := qbfAlphabet n M N
  let r := qbfBlockAssignRule n M allVars fromPred toPred blk
  have hfix := qbfAlphabet_findPred_fixed (n := n) (M := M) (N := N)
  have hpreT : (0 : ℕ) ∈ r.preTimeVars ∧ (1 : ℕ) ∈ r.preTimeVars := by
    simp only [r, qbfBlockAssignRule, InstantaneousRule.preTimeVars_eq_dedup, List.mem_dedup,
      List.cons_append, List.map_cons, List.mem_cons, qbfClock0Formula]
    exact ⟨Or.inl trivial, Or.inr (Or.inl trivial)⟩
  have hwf : r.WellFormed sig := by
    rw [InstantaneousRule.wellFormed_iff_isWellFormedBool,
      InstantaneousRule.isWellFormedBool_eq_and]
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq, List.contains_eq_mem,
      sig, qbfAlphabet_timePred]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro f hf
      simp only [r, qbfBlockAssignRule, List.mem_cons, List.mem_map] at hf
      rcases hf with rfl | ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      · exact ⟨qbfAtom_wellTyped_nullary hfix.2.1, by decide⟩
      · have hu := qbfVarIdx_lt (hblk v hv)
        exact ⟨qbfAtom_wellTyped_unary_var (qbfAlphabet_findPred_val hu),
          by dsimp only [qbfValPred]; omega⟩
    · intro f hf
      simp only [r, qbfBlockAssignRule, List.mem_cons, List.mem_map] at hf
      rcases hf with rfl | rfl | ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      · exact ⟨⟨qbfAtom_wellTyped_nullary hfix.2.2.2.1, by decide⟩, rfl⟩
      · exact ⟨⟨qbfAtom_wellTyped_nullary hfrom, hfrom_ne_time⟩, rfl⟩
      · have hu := qbfVarIdx_lt (hblk v hv)
        exact ⟨⟨qbfAtom_wellTyped_nullary (qbfAlphabet_findPred_unset hu),
          by dsimp only [qbfUnsetPred]; omega⟩, rfl⟩
    · intro q hq
      simp only [r, qbfBlockAssignRule, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | rfl | ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      · exact ⟨⟨qbfAtom_wellTyped_nullary hfix.2.2.2.2.1, by decide⟩, rfl⟩
      · exact ⟨⟨qbfAtom_wellTyped_nullary hto, hto_ne_time⟩, rfl⟩
      · have hu := qbfVarIdx_lt (hblk v hv)
        exact ⟨⟨qbfAtom_wellTyped_unary_var (qbfAlphabet_findPred_valSet hu),
          by dsimp only [qbfValSetPred]; omega⟩, rfl⟩
    · intro f hf
      have hnot_cre : f ∉ r.created := by
        intro hcre
        simp only [r, qbfBlockAssignRule, List.mem_cons, List.mem_map] at hf hcre
        rcases hf with rfl | rfl | ⟨u, _, rfl⟩
        · rcases hcre with h | h | ⟨u', _, h⟩
          · injection h with ha _; injection ha with hp _
            simp at hp
          · injection h with _ ht _; simp at ht
          · injection h with _ ht _; simp at ht
        · rcases hcre with h | h | ⟨u', _, h⟩
          · injection h with ha _; injection ha with hp _
            exact hfrom_ne_spent hp
          · injection h with ha _; injection ha with hp _
            exact hfrom_ne_to hp
          · injection h with ha _; injection ha with hp _
            dsimp only [qbfValSetPred] at hp
            exact Nat.ne_of_lt (lt_of_lt_of_le hfrom_lt_varBase (by omega)) hp.symm
        · rcases hcre with h | h | ⟨u', _, h⟩
          · injection h with ha _; injection ha with hp _
            dsimp only [qbfUnsetPred, qbfSpentPred] at hp; omega
          · injection h with ha _; injection ha with hp _
            dsimp only [qbfUnsetPred] at hp
            exact Nat.ne_of_lt (lt_of_lt_of_le hto_lt_varBase (Nat.le_add_right _ _)) hp.symm
          · injection h with ha _; injection ha with hp _
            dsimp only [qbfUnsetPred, qbfValSetPred] at hp; omega
      have hc0 : r.created.count f = 0 := List.count_eq_zero.mpr hnot_cre
      have hpos : 0 < r.consumed.count f := List.count_pos_iff.mpr hf
      omega
    · intro c hc
      simp only [r, qbfBlockAssignRule, qbfGuards, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨decide_eq_true hpreT.1, decide_eq_true hpreT.2⟩
  have hprog : r.IsProgressing := by
    refine ⟨by simp [r, qbfBlockAssignRule, InstantaneousRule.isBalanced_iff_length],
      fun f hf => ?_, ?_⟩
    · simp only [r, qbfBlockAssignRule, List.mem_cons, List.mem_map] at hf
      rcases hf with rfl | rfl | ⟨_, _, rfl⟩ <;>
        simp [r, qbfBlockAssignRule, qbfGuards, qbfFuelFormula]
    · exact ⟨qbfSpentFormula, by simp [r, qbfBlockAssignRule], by simp [qbfSpentFormula]⟩
  have hsys : r.IsSystemInstRule sig := by
    constructor
    · intro f hf
      simp only [r, qbfBlockAssignRule, List.mem_cons, List.mem_map] at hf
      rcases hf with rfl | rfl | ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      · simp [sig, PlanningAlphabet.predKind_eq_map_findPred, hfix.2.2.2.1, qbfFuelFormula]
      · simp [sig, N, PlanningAlphabet.predKind_eq_map_findPred, hfrom]
      · simp [sig, N, PlanningAlphabet.predKind_eq_map_findPred,
          qbfAlphabet_findPred_unset (qbfVarIdx_lt (hblk v hv))]
    · intro q hq
      simp only [r, qbfBlockAssignRule, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | rfl | ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      · simp [sig, PlanningAlphabet.predKind_eq_map_findPred, hfix.2.2.2.2.1, qbfSpentFormula]
      · simp [sig, N, PlanningAlphabet.predKind_eq_map_findPred, hto]
      · simp [sig, N, PlanningAlphabet.predKind_eq_map_findPred,
          qbfAlphabet_findPred_valSet (qbfVarIdx_lt (hblk v hv))]
  exact ⟨hwf, hprog, hsys⟩

private theorem qbfEarlyGoalRule_props {n M N k : ℕ} (hk : k < n) :
    let r := qbfEarlyGoalRule k
    r.WellFormed (qbfAlphabet n M N) ∧
    r.IsProgressing ∧
    r.IsSystemInstRule (qbfAlphabet n M N) := by
  have hfix := qbfAlphabet_findPred_fixed (n := n) (M := M) (N := N)
  have hst := qbfAlphabet_findPred_stage (n := n) (M := M) (N := N) (s := 2 * k + 1) (by omega)
  have hpreT : (0 : ℕ) ∈ (qbfEarlyGoalRule k).preTimeVars ∧
      (1 : ℕ) ∈ (qbfEarlyGoalRule k).preTimeVars := by
    simp [qbfEarlyGoalRule, InstantaneousRule.preTimeVars_eq_dedup, qbfClock0Formula]
  refine ⟨?_, ?_, ?_⟩
  · rw [InstantaneousRule.wellFormed_iff_isWellFormedBool,
    InstantaneousRule.isWellFormedBool_eq_and]
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq, List.contains_eq_mem,
      qbfAlphabet_timePred]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro f hf
      simp only [qbfEarlyGoalRule, List.mem_singleton] at hf; subst hf
      exact ⟨qbfAtom_wellTyped_nullary hfix.2.1, by decide⟩
    · intro f hf
      simp only [qbfEarlyGoalRule, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨⟨qbfAtom_wellTyped_nullary hfix.2.2.2.1, by decide⟩, rfl⟩
      · exact ⟨⟨qbfAtom_wellTyped_nullary hst, by dsimp only [qbfStagePred]; omega⟩, rfl⟩
    · intro q hq
      simp only [qbfEarlyGoalRule, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨⟨qbfAtom_wellTyped_nullary hfix.2.2.2.2.1, by decide⟩, rfl⟩
      · exact ⟨⟨qbfAtom_wellTyped_nullary hfix.2.2.2.2.2, by decide⟩, rfl⟩
    · intro f hf
      have hnot : f ∉ (qbfEarlyGoalRule k).created := by
        intro hcre
        simp only [qbfEarlyGoalRule, List.mem_cons, List.not_mem_nil, or_false] at hf hcre
        rcases hf with rfl | rfl <;> rcases hcre with h | h <;>
          (injection h with _ ht _; simp at ht)
      have hc0 : (qbfEarlyGoalRule k).created.count f = 0 := List.count_eq_zero.mpr hnot
      have hpos : 0 < (qbfEarlyGoalRule k).consumed.count f := List.count_pos_iff.mpr hf
      omega
    · intro c hc
      simp only [qbfEarlyGoalRule, qbfGuards, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨decide_eq_true hpreT.1, decide_eq_true hpreT.2⟩
  · refine ⟨by simp [qbfEarlyGoalRule, InstantaneousRule.isBalanced_iff_length], fun f hf => ?_, ?_⟩
    · simp only [qbfEarlyGoalRule, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [qbfEarlyGoalRule, qbfGuards, qbfFuelFormula]
    · exact ⟨qbfSpentFormula, by simp [qbfEarlyGoalRule], by simp [qbfSpentFormula]⟩
  · constructor
    · intro f hf
      simp only [qbfEarlyGoalRule, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp [PlanningAlphabet.predKind_eq_map_findPred, hfix.2.2.2.1, qbfFuelFormula]
      · simp [PlanningAlphabet.predKind_eq_map_findPred, hst]
    · intro q hq
      simp only [qbfEarlyGoalRule, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp [PlanningAlphabet.predKind_eq_map_findPred, hfix.2.2.2.2.1, qbfSpentFormula]
      · simp [PlanningAlphabet.predKind_eq_map_findPred, hfix.2.2.2.2.2]

private theorem qbfCheckLitRule_props {n M N c u : ℕ} (hc : c < M) (hu : u < N) (pol : Bool) :
    let r := qbfCheckLitRule n M c u pol
    r.WellFormed (qbfAlphabet n M N) ∧
    r.IsProgressing ∧
    r.IsSystemInstRule (qbfAlphabet n M N) := by
  have hfix := qbfAlphabet_findPred_fixed (n := n) (M := M) (N := N)
  have hc0 := qbfAlphabet_findPred_check (n := n) (M := M) (N := N) (c := c) (by omega)
  have hc1 := qbfAlphabet_findPred_check (n := n) (M := M) (N := N) (c := c + 1) (by omega)
  have hvs := qbfAlphabet_findPred_valSet (n := n) (M := M) (N := N) hu
  have hpreT : (0 : ℕ) ∈ (qbfCheckLitRule n M c u pol).preTimeVars ∧
      (1 : ℕ) ∈ (qbfCheckLitRule n M c u pol).preTimeVars := by
    simp [qbfCheckLitRule, InstantaneousRule.preTimeVars_eq_dedup, qbfClock0Formula]
  refine ⟨?_, ?_, ?_⟩
  · rw [InstantaneousRule.wellFormed_iff_isWellFormedBool,
    InstantaneousRule.isWellFormedBool_eq_and]
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq, List.contains_eq_mem,
      qbfAlphabet_timePred]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro f hf
      simp only [qbfCheckLitRule, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨qbfAtom_wellTyped_nullary hfix.2.1, by decide⟩
      · exact ⟨qbfAtom_wellTyped_unary_bool pol hvs, by dsimp only [qbfValSetPred]; omega⟩
    · intro f hf
      simp only [qbfCheckLitRule, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨⟨qbfAtom_wellTyped_nullary hfix.2.2.2.1, by decide⟩, rfl⟩
      · exact ⟨⟨qbfAtom_wellTyped_nullary hc0, by dsimp only [qbfCheckPred]; omega⟩, rfl⟩
    · intro q hq
      simp only [qbfCheckLitRule, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨⟨qbfAtom_wellTyped_nullary hfix.2.2.2.2.1, by decide⟩, rfl⟩
      · exact ⟨⟨qbfAtom_wellTyped_nullary hc1, by dsimp only [qbfCheckPred]; omega⟩, rfl⟩
    · intro f hf
      have hnot : f ∉ (qbfCheckLitRule n M c u pol).created := by
        intro hcre
        simp only [qbfCheckLitRule, List.mem_cons, List.not_mem_nil, or_false] at hf hcre
        rcases hf with rfl | rfl <;> rcases hcre with h | h <;>
          (injection h with _ ht _; simp at ht)
      have hcz : (qbfCheckLitRule n M c u pol).created.count f = 0 := List.count_eq_zero.mpr hnot
      have hpos : 0 < (qbfCheckLitRule n M c u pol).consumed.count f := List.count_pos_iff.mpr hf
      omega
    · intro gc hgc
      simp only [qbfCheckLitRule, qbfGuards, List.mem_cons, List.not_mem_nil, or_false] at hgc
      rcases hgc with rfl | rfl <;>
        exact ⟨decide_eq_true hpreT.1, decide_eq_true hpreT.2⟩
  · refine ⟨by simp [qbfCheckLitRule, InstantaneousRule.isBalanced_iff_length], fun f hf => ?_, ?_⟩
    · simp only [qbfCheckLitRule, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [qbfCheckLitRule, qbfGuards, qbfFuelFormula]
    · exact ⟨qbfSpentFormula, by simp [qbfCheckLitRule], by simp [qbfSpentFormula]⟩
  · constructor
    · intro f hf
      simp only [qbfCheckLitRule, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp [PlanningAlphabet.predKind_eq_map_findPred, hfix.2.2.2.1, qbfFuelFormula]
      · simp [PlanningAlphabet.predKind_eq_map_findPred, hc0]
    · intro q hq
      simp only [qbfCheckLitRule, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp [PlanningAlphabet.predKind_eq_map_findPred, hfix.2.2.2.2.1, qbfSpentFormula]
      · simp [PlanningAlphabet.predKind_eq_map_findPred, hc1]

/-- `dummyFalseScenario` is a valid progressing planning scenario. -/
theorem dummyFalseScenario_isPPS : dummyFalseScenario.IsPPS := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · decide
  · intro r hr; cases hr
  · intro p hp; cases hp
  · intro p hp; cases hp
  · intro r hr; cases hr
  · intro f hf; simp only [dummyFalseScenario, List.mem_singleton] at hf; subst hf; decide
  · decide
  · intro r hr; cases hr
  · intro r hr; cases hr

/-- Every scenario produced by `qbfToScenario n` is a valid progressing planning scenario. -/
theorem qbfToScenario_isPPS (n : ℕ) (ψ : Prenex3CNF) : (qbfToScenario n ψ).IsPPS := by
  unfold qbfToScenario
  split_ifs with hwf_b
  · have hwf : ψ.WellFormed (2 * n + 1) :=
      (Prenex3CNF.wellFormedBool_eq_true_iff _ _).mp hwf_b
    let allVars := ψ.blocks.flatten
    let N := allVars.length
    let M := ψ.clauses.length
    let sig := qbfAlphabet n M N
    have hfix := qbfAlphabet_findPred_fixed (n := n) (M := M) (N := N)
    have hblk_mem : ∀ s < 2 * n + 1, ∀ v ∈ ψ.blocks.getD s [], v ∈ allVars := by
      intro s hs v hv
      have hs' : s < ψ.blocks.length := by rw [hwf.1]; exact hs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs', Option.getD_some] at hv
      exact List.mem_flatten.mpr ⟨ψ.blocks[s], List.getElem_mem hs', hv⟩
    have hsys_all : ∀ r ∈ (qbfScenarioCore n ψ).systemRules,
        r.WellFormed sig ∧ r.IsSystemRule sig ∧ r.IsProgressing := by
      intro r hr
      simp only [qbfScenarioCore, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_range, List.mem_map] at hr
      rcases hr with rfl | hrest
      · exact ⟨trivial, trivial, trivial⟩
      · rcases hrest with ⟨k, hk, hrk⟩ | (rfl | ⟨⟨cl, c⟩, hzip, ⟨lit, hlit, rfl⟩⟩)
        · rcases hrk with rfl | rfl | hrk'
          · have hp := qbfBlockAssignRule_props (n := n) (M := M) (allVars := allVars)
              (qbfAlphabet_findPred_stage (s := 2 * k) (by omega))
              (qbfAlphabet_findPred_stage (s := 2 * k + 1) (by omega))
              (by dsimp only [qbfStagePred]; omega) (by dsimp only [qbfStagePred]; omega)
              (by dsimp only [qbfStagePred]; omega)
              (by dsimp only [qbfStagePred, qbfSpentPred]; omega)
              (by dsimp only [qbfStagePred]; omega) (by dsimp only [qbfStagePred]; omega)
              (hblk_mem (2 * k) (by omega))
            exact ⟨hp.1, hp.2.2, hp.2.1⟩
          · have hp := qbfEarlyGoalRule_props (n := n) (M := M) (N := N) hk
            exact ⟨hp.1, hp.2.2, hp.2.1⟩
          · cases hrk'
        · have hp := qbfBlockAssignRule_props (n := n) (M := M) (allVars := allVars)
            (qbfAlphabet_findPred_stage (s := 2 * n) (by omega))
            (qbfAlphabet_findPred_check (c := 0) (by omega))
            (by dsimp only [qbfStagePred]; omega) (by dsimp only [qbfCheckPred]; omega)
            (by dsimp only [qbfStagePred, qbfCheckPred]; omega)
            (by dsimp only [qbfStagePred, qbfSpentPred]; omega)
            (by dsimp only [qbfStagePred]; omega) (by dsimp only [qbfCheckPred]; omega)
            (hblk_mem (2 * n) (by omega))
          exact ⟨hp.1, hp.2.2, hp.2.1⟩
        · rw [List.mem_zipIdx_iff_getElem?] at hzip
          have hc_lt : c < M := by
            by_contra h
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hzip
            cases hzip
          have hcl_mem : cl ∈ ψ.clauses := List.mem_of_getElem? hzip
          have hu_lt : qbfVarIdx allVars lit.1 < N :=
            qbfVarIdx_lt (hwf.2.2.2 cl hcl_mem lit hlit)
          have hp := qbfCheckLitRule_props (n := n) (M := M) (N := N) hc_lt hu_lt lit.2
          exact ⟨hp.1, hp.2.2, hp.2.1⟩
    have hupd_all : ∀ r ∈ (qbfScenarioCore n ψ).updateRules,
        r.WellFormed sig ∧ r.IsUpdateRule sig ∧ r.IsProgressing := by
      intro r hr
      simp only [qbfScenarioCore, List.mem_map, List.mem_range] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      have hp := qbfBlockAssignRule_props (n := n) (M := M) (allVars := allVars)
        (qbfAlphabet_findPred_stage (s := 2 * k + 1) (by omega))
        (qbfAlphabet_findPred_stage (s := 2 * k + 2) (by omega))
        (by dsimp only [qbfStagePred]; omega) (by dsimp only [qbfStagePred]; omega)
        (by dsimp only [qbfStagePred]; omega)
        (by dsimp only [qbfStagePred, qbfSpentPred]; omega)
        (by dsimp only [qbfStagePred]; omega) (by dsimp only [qbfStagePred]; omega)
        (hblk_mem (2 * k + 1) (by omega))
      exact ⟨hp.1, Or.inl hp.2.2, hp.2.1⟩
    refine ⟨⟨qbfAlphabet_wellFormed n M N,
      fun r hr => ⟨(hsys_all r hr).1, (hsys_all r hr).2.1⟩, ?_, ?_,
      fun r hr => ⟨(hupd_all r hr).1, (hupd_all r hr).2.1⟩, ?_, ?_⟩,
      fun r hr => (hsys_all r hr).2.2,
      fun r hr => (hupd_all r hr).2.2⟩
    · intro p hp
      simp only [qbfScenarioCore, qbfGoalSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [ConfigSpec.wellFormed_iff_isWellFormedBool, ConfigSpec.isWellFormedBool_eq_and]
        dsimp only [qbfScenarioCore]
        simp only [List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true,
          Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            PlanningAlphabet.predKind_eq_map_findPred]
        exact ⟨⟨⟨qbfAtom_wellTyped_nullary hfix.2.2.1, trivial⟩,
          qbfAtom_wellTyped_nullary hfix.2.2.2.2.2, trivial⟩,
          Or.inl (congrArg (Option.map PredDecl.kind) hfix.2.2.1)⟩
      · have hcM := qbfAlphabet_findPred_check (n := n) (M := M) (N := N) (c := M) le_rfl
        rw [ConfigSpec.wellFormed_iff_isWellFormedBool, ConfigSpec.isWellFormedBool_eq_and]
        dsimp only [qbfScenarioCore]
        simp only [List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true,
          Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            PlanningAlphabet.predKind_eq_map_findPred]
        exact ⟨⟨⟨qbfAtom_wellTyped_nullary hfix.2.2.1, trivial⟩,
          qbfAtom_wellTyped_nullary hcM, trivial⟩,
          Or.inl (congrArg (Option.map PredDecl.kind) hfix.2.2.1)⟩
    · intro p hp; cases hp
    · intro f hf
      simp only [qbfScenarioCore, qbfInitConfig, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_replicate, List.mem_flatMap, List.mem_range] at hf
      rcases hf with ((h1 | ⟨_, rfl⟩) | ⟨u, hu, hvu⟩)
      · rcases h1 with rfl | rfl | rfl | rfl
        · exact qbfFact_wellTyped_nullary hfix.1
        · exact qbfFact_wellTyped_nullary hfix.2.1
        · exact qbfFact_wellTyped_nullary hfix.2.2.1
        · exact qbfFact_wellTyped_nullary (qbfAlphabet_findPred_stage (s := 0) (by omega))
      · exact qbfFact_wellTyped_nullary hfix.2.2.2.1
      · rcases hvu with rfl | rfl | rfl
        · exact qbfFact_wellTyped_nullary (qbfAlphabet_findPred_unset hu)
        · exact qbfFact_wellTyped_unary_bool false (qbfAlphabet_findPred_val hu)
        · exact qbfFact_wellTyped_unary_bool true (qbfAlphabet_findPred_val hu)
    · simp only [qbfScenarioCore, qbfInitConfig, qbfAlphabet, List.countP_append, List.countP_cons,
        List.countP_nil, List.countP_replicate, List.countP_flatMap]
      have hst0 : (qbfStagePred 0 == 0) = false := by decide
      have hfu : (qbfFuelPred == 0) = false := by decide
      simp only [qbfTimePred, qbfClock0Pred, qbfGoalAnchorPred, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, hst0, hfu,
        Bool.false_eq_true, Nat.add_zero, Nat.zero_add]
      have hvars0 : (List.map ((List.countP fun f : TimestampedFact => f.atom.pred == 0) ∘
          fun u =>
            [{ atom := { pred := qbfUnsetPred n M u, args := [] }, timestamp := 0 },
             { atom := { pred := qbfValPred n M u, args := [qbfBoolGroundTerm false] },
               timestamp := 0 },
             { atom := { pred := qbfValPred n M u, args := [qbfBoolGroundTerm true] },
               timestamp := 0 }]) (List.range N)).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro x hx
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        have h1 : (qbfUnsetPred n M u == 0) = false := by
          simp only [beq_eq_false_iff_ne]; dsimp only [qbfUnsetPred]; omega
        have h2 : (qbfValPred n M u == 0) = false := by
          simp only [beq_eq_false_iff_ne]; dsimp only [qbfValPred]; omega
        simp [h1, h2]
      exact (Nat.add_eq_left.mpr hvars0)
  · exact dummyFalseScenario_isPPS

/-- Every scenario produced by `qbfToScenario n` has empty `critSpec`, so it is `η`-simple for
every `η ≥ 1` (in particular, `1`-simple). -/
theorem qbfToScenario_isEtaSimple (n η : ℕ) (ψ : Prenex3CNF) :
    (qbfToScenario n ψ).IsEtaSimple η := by
  intro p hp
  unfold qbfToScenario at hp
  split_ifs at hp <;> cases hp

/-- Every fact in the initial configuration of `qbfToScenario n ψ` has size at most `2` (so
`IsInitBounded K` holds for all `K ≥ 2`). -/
theorem qbfToScenario_isInitBounded (n K : ℕ) (hK : 2 ≤ K) (ψ : Prenex3CNF) :
    (qbfToScenario n ψ).IsInitBounded K := by
  intro f hf
  unfold qbfToScenario at hf
  split_ifs at hf
  · simp only [qbfScenarioCore, qbfInitConfig, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate, List.mem_flatMap, List.mem_range] at hf
    rcases hf with ((h1 | ⟨_, rfl⟩) | ⟨u, _, hvu⟩)
    · rcases h1 with rfl | rfl | rfl | rfl <;>
        simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum] <;> omega
    · simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum]; omega
    · rcases hvu with rfl | rfl | rfl <;>
        simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum,
          GroundTerm.size_const] <;> omega
  · simp only [dummyFalseScenario, List.mem_singleton] at hf
    subst hf
    simp [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum]; omega

/-! ### Semantic API Equations for the QBF Reduction Gadget -/

/-- Predicate ID value of `qbfTimePred`. -/
theorem qbfTimePred_eq : qbfTimePred = 0 := rfl
/-- Predicate ID value of `qbfClock0Pred`. -/
theorem qbfClock0Pred_eq : qbfClock0Pred = 1 := rfl
/-- Predicate ID value of `qbfGoalAnchorPred`. -/
theorem qbfGoalAnchorPred_eq : qbfGoalAnchorPred = 2 := rfl
/-- Predicate ID value of `qbfFuelPred`. -/
theorem qbfFuelPred_eq : qbfFuelPred = 3 := rfl
/-- Predicate ID value of `qbfSpentPred`. -/
theorem qbfSpentPred_eq : qbfSpentPred = 4 := rfl
/-- Predicate ID value of `qbfEarlyGoalPred`. -/
theorem qbfEarlyGoalPred_eq : qbfEarlyGoalPred = 5 := rfl
/-- Predicate ID formula for `qbfStagePred`. -/
theorem qbfStagePred_eq (s : ℕ) : qbfStagePred s = 6 + s := rfl
/-- Predicate ID formula for `qbfCheckPred`. -/
theorem qbfCheckPred_eq (n c : ℕ) : qbfCheckPred n c = 2 * n + 7 + c := rfl
/-- Predicate ID formula for `qbfUnsetPred`. -/
theorem qbfUnsetPred_eq (n M u : ℕ) : qbfUnsetPred n M u = 2 * n + M + 8 + 3 * u := rfl
/-- Predicate ID formula for `qbfValPred`. -/
theorem qbfValPred_eq (n M u : ℕ) : qbfValPred n M u = 2 * n + M + 8 + 3 * u + 1 := rfl
/-- Predicate ID formula for `qbfValSetPred`. -/
theorem qbfValSetPred_eq (n M u : ℕ) : qbfValSetPred n M u = 2 * n + M + 8 + 3 * u + 2 := rfl
/-- Term representation of `qbfBoolTerm`. -/
theorem qbfBoolTerm_eq (b : Bool) : qbfBoolTerm b = .const (if b then 1 else 0) := rfl
/-- Ground-term representation of `qbfBoolGroundTerm`. -/
theorem qbfBoolGroundTerm_eq (b : Bool) : qbfBoolGroundTerm b = .const (if b then 1 else 0) := rfl
/-- Guard list of `qbfGuards`. -/
theorem qbfGuards_eq :
    qbfGuards = [TimeConstraint.eqConstraint 0 1, TimeConstraint.geConstraint 0 1] := rfl
/-- Formula representation of `qbfClock0Formula`. -/
theorem qbfClock0Formula_eq : qbfClock0Formula = ⟨⟨qbfClock0Pred, []⟩, 1, 0⟩ := rfl
/-- Formula representation of `qbfFuelFormula`. -/
theorem qbfFuelFormula_eq : qbfFuelFormula = ⟨⟨qbfFuelPred, []⟩, 1, 0⟩ := rfl
/-- Formula representation of `qbfSpentFormula`. -/
theorem qbfSpentFormula_eq : qbfSpentFormula = ⟨⟨qbfSpentPred, []⟩, 0, 1⟩ := rfl

/-- Goal specification list of `qbfGoalSpec`. -/
theorem qbfGoalSpec_eq (n M : ℕ) :
    qbfGoalSpec n M =
      [⟨[⟨⟨qbfGoalAnchorPred, []⟩, 0, 0⟩, ⟨⟨qbfEarlyGoalPred, []⟩, 1, 0⟩], []⟩,
       ⟨[⟨⟨qbfGoalAnchorPred, []⟩, 0, 0⟩, ⟨⟨qbfCheckPred n M, []⟩, 1, 0⟩], []⟩] := rfl

/-- Initial configuration list of `qbfInitConfig`. -/
theorem qbfInitConfig_eq (n M N : ℕ) :
    qbfInitConfig n M N =
      [⟨⟨qbfTimePred, []⟩, 0⟩, ⟨⟨qbfClock0Pred, []⟩, 0⟩,
       ⟨⟨qbfGoalAnchorPred, []⟩, 0⟩, ⟨⟨qbfStagePred 0, []⟩, 0⟩] ++
      List.replicate (2 * n + M + 2) ⟨⟨qbfFuelPred, []⟩, 0⟩ ++
      ((List.range N).flatMap fun u =>
        [⟨⟨qbfUnsetPred n M u, []⟩, 0⟩,
         ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm false]⟩, 0⟩,
         ⟨⟨qbfValPred n M u, [qbfBoolGroundTerm true]⟩, 0⟩]) := rfl

/-- Structure expansion of `qbfBlockAssignRule`. -/
theorem qbfBlockAssignRule_eq_mk (n M : ℕ) (allVars : List ℕ) (fromPred toPred : ℕ)
    (blk : List ℕ) :
    qbfBlockAssignRule n M allVars fromPred toPred blk =
      { globalTimeVar := 0
        sideCond := qbfClock0Formula ::
          (blk.map (qbfVarIdx allVars)).map fun u => ⟨⟨qbfValPred n M u, [.var ⟨0, u⟩]⟩, 1, 0⟩
        consumed := qbfFuelFormula :: ⟨⟨fromPred, []⟩, 1, 0⟩ ::
          (blk.map (qbfVarIdx allVars)).map fun u => ⟨⟨qbfUnsetPred n M u, []⟩, 1, 0⟩
        created := qbfSpentFormula :: ⟨⟨toPred, []⟩, 0, 0⟩ ::
          (blk.map (qbfVarIdx allVars)).map fun u => ⟨⟨qbfValSetPred n M u, [.var ⟨0, u⟩]⟩, 0, 0⟩
        guards := qbfGuards } := rfl

/-- Structure expansion of `qbfEarlyGoalRule`. -/
theorem qbfEarlyGoalRule_eq_mk (k : ℕ) :
    qbfEarlyGoalRule k =
      { globalTimeVar := 0
        sideCond := [qbfClock0Formula]
        consumed := [qbfFuelFormula, ⟨⟨qbfStagePred (2 * k + 1), []⟩, 1, 0⟩]
        created := [qbfSpentFormula, ⟨⟨qbfEarlyGoalPred, []⟩, 0, 0⟩]
        guards := qbfGuards } := rfl

/-- Structure expansion of `qbfCheckLitRule`. -/
theorem qbfCheckLitRule_eq_mk (n M c u : ℕ) (pol : Bool) :
    qbfCheckLitRule n M c u pol =
      { globalTimeVar := 0
        sideCond := [qbfClock0Formula, ⟨⟨qbfValSetPred n M u, [qbfBoolTerm pol]⟩, 1, 0⟩]
        consumed := [qbfFuelFormula, ⟨⟨qbfCheckPred n c, []⟩, 1, 0⟩]
        created := [qbfSpentFormula, ⟨⟨qbfCheckPred n (c + 1), []⟩, 0, 0⟩]
        guards := qbfGuards } := rfl

/-- Alphabet field of `qbfScenarioCore`. -/
theorem qbfScenarioCore_alphabet (n : ℕ) (ψ : Prenex3CNF) :
    (qbfScenarioCore n ψ).alphabet = qbfAlphabet n ψ.clauses.length ψ.blocks.flatten.length := rfl

/-- System rules of `qbfScenarioCore`. -/
theorem qbfScenarioCore_systemRules (n : ℕ) (ψ : Prenex3CNF) :
    (qbfScenarioCore n ψ).systemRules =
      Rule.tick ::
        (((List.range n).flatMap fun k =>
            [Rule.inst (qbfBlockAssignRule n ψ.clauses.length ψ.blocks.flatten
                (qbfStagePred (2 * k)) (qbfStagePred (2 * k + 1)) (ψ.blocks.getD (2 * k) [])),
             Rule.inst (qbfEarlyGoalRule k)]) ++
          (Rule.inst (qbfBlockAssignRule n ψ.clauses.length ψ.blocks.flatten
              (qbfStagePred (2 * n)) (qbfCheckPred n 0) (ψ.blocks.getD (2 * n) [])) ::
            (ψ.clauses.zipIdx.flatMap fun cp =>
              cp.1.map fun lit =>
                Rule.inst (qbfCheckLitRule n ψ.clauses.length cp.2
                  (qbfVarIdx ψ.blocks.flatten lit.1) lit.2)))) := rfl

/-- Goal specification of `qbfScenarioCore`. -/
theorem qbfScenarioCore_goalSpec (n : ℕ) (ψ : Prenex3CNF) :
    (qbfScenarioCore n ψ).goalSpec = qbfGoalSpec n ψ.clauses.length := rfl

/-- Critical specification of `qbfScenarioCore`. -/
theorem qbfScenarioCore_critSpec (n : ℕ) (ψ : Prenex3CNF) :
    (qbfScenarioCore n ψ).critSpec = [] := rfl

/-- Update rules of `qbfScenarioCore`. -/
theorem qbfScenarioCore_updateRules (n : ℕ) (ψ : Prenex3CNF) :
    (qbfScenarioCore n ψ).updateRules =
      (List.range n).map fun k =>
        qbfBlockAssignRule n ψ.clauses.length ψ.blocks.flatten
          (qbfStagePred (2 * k + 1)) (qbfStagePred (2 * k + 2))
          (ψ.blocks.getD (2 * k + 1) []) := rfl

/-- Initial configuration of `qbfScenarioCore`. -/
theorem qbfScenarioCore_initConfig (n : ℕ) (ψ : Prenex3CNF) :
    (qbfScenarioCore n ψ).initConfig =
      qbfInitConfig n ψ.clauses.length ψ.blocks.flatten.length := rfl

/-- Conditional expansion of `qbfToScenario`. -/
theorem qbfToScenario_eq_ite (n : ℕ) (ψ : Prenex3CNF) :
    qbfToScenario n ψ =
      if ψ.wellFormedBool (2 * n + 1) then qbfScenarioCore n ψ else dummyFalseScenario := rfl

end Papers.arxiv_2401_05585
