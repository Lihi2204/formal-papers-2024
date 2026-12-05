module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxiao Li, Charlie Liu, Jonathan Chung,
   Zhengyang Lu, Piyush Jha, Vijay Ganesh, "A Reinforcement Learning based Reset Policy for CDCL
   SAT Solvers", arXiv:2404.03753, https://arxiv.org/abs/2404.03753. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# CDCL Core: Trails, Deterministic Unit Propagation, and Last-UIP Conflict Analysis

Defines the core resolution-based CDCL data structures and algorithms on canonical
`Cslib.Logic.PL.CNF (Fin N)` formulas: trails with reason clauses, deterministic unit
propagation, and resolution-based Last-UIP (all-decision) conflict analysis, together with their
soundness, resolution-derivation, width-bound, and strict-novelty theorems.

## Main definitions

* `Papers.arxiv_2404_03753.resolveOn`: polarity-dispatched propositional resolution step.
* `Papers.arxiv_2404_03753.TrailEntry`, `Papers.arxiv_2404_03753.TrailInv`: assignment trails
  and their structural soundness invariant.
* `Papers.arxiv_2404_03753.unitStep`, `Papers.arxiv_2404_03753.unitPropagate`: deterministic
  exhaustive unit propagation.
* `Papers.arxiv_2404_03753.analyzeConflict`: resolution-based Last-UIP conflict analysis.

## Main results

* `Papers.arxiv_2404_03753.unitPropagate_spec`: invariant preservation and quiescence.
* `Papers.arxiv_2404_03753.analyzeConflict_spec`: decision-literal containment, resolution proof
  soundness, step bound, and support tracking.
* `Papers.arxiv_2404_03753.analyzeConflict_width_le`: learned clause width is at most decision
  level.
* `Papers.arxiv_2404_03753.analyzeConflict_not_subclause`: every learned clause at a conflict
  following a quiescent decision is strictly new (not subsumed by any clause in the database).
-/

public section

namespace Papers.arxiv_2404_03753

open Cslib.Logic.PL

section ResolutionHelper

variable {V : Type*} [DecidableEq V]

/-- Every CNF formula `φ` trivially forms a valid resolution proof of its own clauses. -/
theorem isProof_self (φ : CNF V) : φ.IsProof φ := by
  induction φ with
  | nil => exact CNF.IsProof.nil
  | cons a rest ih =>
    exact CNF.IsProof.mem (ih.mono (fun _ hx => List.mem_cons_of_mem a hx)) List.mem_cons_self

/-- Resolve clause `c` (containing literal `l`) with reason clause `r` (containing `l.negate`) on
variable `l.1`, ordering the two operands according to the polarity `l.2`. -/
def resolveOn (c r : Clause V) (l : Literal V) : Clause V :=
  if l.2 then c.resolvent r l.1 else r.resolvent c l.1

/-- `resolveOn` for a positive literal equals `c.resolvent r v`. -/
theorem resolveOn_true (c r : Clause V) (v : V) :
    resolveOn c r (v, true) = c.resolvent r v := by
  rfl

/-- `resolveOn` for a negative literal equals `r.resolvent c v`. -/
theorem resolveOn_false (c r : Clause V) (v : V) :
    resolveOn c r (v, false) = r.resolvent c v := by
  rfl

/-- Membership characterization for `resolveOn`. -/
theorem mem_resolveOn {c r : Clause V} {l x : Literal V} :
    x ∈ resolveOn c r l ↔ (x ∈ c ∧ x ≠ l) ∨ (x ∈ r ∧ x ≠ l.negate) := by
  unfold resolveOn
  cases l with
  | mk v b =>
    cases b <;> simp [Clause.mem_resolvent, Std.Sat.Literal.negate, or_comm]

/-- Resolution derivation step for `resolveOn` in `Cslib.Logic.PL.CNF.IsProof`. -/
theorem isProof_resolveOn {φ : CNF V} {ls : List (Clause V)} {c r : Clause V} {l : Literal V}
    (h : φ.IsProof ls) (hc : c ∈ ls) (hr : r ∈ ls) (hlc : l ∈ c) (hlr : l.negate ∈ r) :
    φ.IsProof (resolveOn c r l :: ls) := by
  unfold resolveOn
  cases hl : l with
  | mk v b =>
    rw [hl] at hlc hlr
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact CNF.IsProof.resolvent v h hr hc hlr hlc
    · simp only [↓reduceIte]
      exact CNF.IsProof.resolvent v h hc hr hlc hlr

end ResolutionHelper

section Trail

variable {N : ℕ}

/-- An entry on the CDCL assignment trail: an assigned literal, its decision level, and an optional
reason clause (`none` for a decision, `some r` for a unit-propagated literal). -/
@[ext]
structure TrailEntry (N : ℕ) where
  /-- The assigned literal. -/
  lit : Literal (Fin N)
  /-- The decision level at which the literal was assigned. -/
  level : ℕ
  /-- `none` for a decision literal, `some r` for a literal unit-propagated by clause `r`. -/
  reason : Option (Clause (Fin N))
  deriving DecidableEq

/-- The list of literals assigned on trail `M` (newest first). -/
def trailLits (M : List (TrailEntry N)) : List (Literal (Fin N)) :=
  M.map TrailEntry.lit

/-- The list of variables assigned on trail `M` (newest first). -/
def trailVars (M : List (TrailEntry N)) : List (Fin N) :=
  M.map fun e => e.lit.1

/-- The list of decision literals on trail `M` (newest first). -/
def trailDecisions (M : List (TrailEntry N)) : List (Literal (Fin N)) :=
  (M.filter fun e => e.reason.isNone).map TrailEntry.lit

/-- The current decision level of trail `M`: the number of decision entries on `M`. -/
def trailLevel (M : List (TrailEntry N)) : ℕ :=
  (trailDecisions M).length

/-- Trail `M` falsifies clause `c` when the negation of every literal of `c` appears on `M`. -/
def trailFalsifies (M : List (TrailEntry N)) (c : Clause (Fin N)) : Prop :=
  ∀ l ∈ c, l.negate ∈ trailLits M

/-- Characterization of `trailFalsifies`. -/
theorem trailFalsifies_iff {M : List (TrailEntry N)} {c : Clause (Fin N)} :
    trailFalsifies M c ↔ ∀ l ∈ c, l.negate ∈ trailLits M := Iff.rfl

/-- Trail `M` satisfies clause `c` when some literal of `c` appears on `M`. -/
def trailSatisfies (M : List (TrailEntry N)) (c : Clause (Fin N)) : Prop :=
  ∃ l ∈ c, l ∈ trailLits M

/-- Characterization of `trailSatisfies`. -/
theorem trailSatisfies_iff {M : List (TrailEntry N)} {c : Clause (Fin N)} :
    trailSatisfies M c ↔ ∃ l ∈ c, l ∈ trailLits M := Iff.rfl

/-- Boolean test checking whether trail `M` falsifies clause `c`. -/
def isFalsified (M : List (TrailEntry N)) (c : Clause (Fin N)) : Bool :=
  c.all fun l => decide (l.negate ∈ trailLits M)

/-- `isFalsified M c = true` iff `trailFalsifies M c`. -/
theorem isFalsified_eq_true_iff (M : List (TrailEntry N)) (c : Clause (Fin N)) :
    isFalsified M c = true ↔ trailFalsifies M c := by
  simp [isFalsified, trailFalsifies]

/-- `trailLits` of the empty trail is empty. -/
@[simp]
theorem trailLits_nil : trailLits ([] : List (TrailEntry N)) = [] := by
  rfl

/-- `trailLits` of a cons trail. -/
@[simp]
theorem trailLits_cons (e : TrailEntry N) (M : List (TrailEntry N)) :
    trailLits (e :: M) = e.lit :: trailLits M := by
  rfl

/-- `trailVars` of the empty trail is empty. -/
@[simp]
theorem trailVars_nil : trailVars ([] : List (TrailEntry N)) = [] := by
  rfl

/-- `trailVars` of a cons trail. -/
@[simp]
theorem trailVars_cons (e : TrailEntry N) (M : List (TrailEntry N)) :
    trailVars (e :: M) = e.lit.1 :: trailVars M := by
  rfl

/-- `trailLits` distributes over list append. -/
@[simp]
theorem trailLits_append (M₁ M₂ : List (TrailEntry N)) :
    trailLits (M₁ ++ M₂) = trailLits M₁ ++ trailLits M₂ :=
  List.map_append

/-- `trailVars` distributes over list append. -/
@[simp]
theorem trailVars_append (M₁ M₂ : List (TrailEntry N)) :
    trailVars (M₁ ++ M₂) = trailVars M₁ ++ trailVars M₂ :=
  List.map_append

/-- `trailDecisions` of the empty trail is empty. -/
@[simp]
theorem trailDecisions_nil : trailDecisions ([] : List (TrailEntry N)) = [] := by
  rfl

/-- `trailLevel` of the empty trail is `0`. -/
@[simp]
theorem trailLevel_nil : trailLevel ([] : List (TrailEntry N)) = 0 := by
  rfl

/-- `trailDecisions` after pushing a decision entry. -/
@[simp]
theorem trailDecisions_cons_none (l : Literal (Fin N)) (lv : ℕ) (M : List (TrailEntry N)) :
    trailDecisions (⟨l, lv, none⟩ :: M) = l :: trailDecisions M := by
  simp [trailDecisions]

/-- `trailDecisions` after pushing a unit-propagated entry. -/
@[simp]
theorem trailDecisions_cons_some (l : Literal (Fin N)) (lv : ℕ) (r : Clause (Fin N))
    (M : List (TrailEntry N)) :
    trailDecisions (⟨l, lv, some r⟩ :: M) = trailDecisions M := by
  simp [trailDecisions]

/-- `trailLevel M` equals the number of decision entries on `M`. -/
theorem trailLevel_eq_length_trailDecisions (M : List (TrailEntry N)) :
    trailLevel M = (trailDecisions M).length := by
  rfl

/-- Decision variables form a sublist of `trailVars M`. -/
theorem trailDecisions_vars_sublist (M : List (TrailEntry N)) :
    ((trailDecisions M).map Prod.fst).Sublist (trailVars M) := by
  have hfilt : (M.filter fun e => e.reason.isNone).Sublist M := List.filter_sublist
  have hmap := hfilt.map (fun e => e.lit.1)
  simpa [trailDecisions, trailVars, List.map_map, Function.comp_def] using hmap

/-- `trailLevel` after pushing a decision entry. -/
@[simp]
theorem trailLevel_cons_none (l : Literal (Fin N)) (lv : ℕ) (M : List (TrailEntry N)) :
    trailLevel (⟨l, lv, none⟩ :: M) = trailLevel M + 1 := by
  simp [trailLevel]

/-- `trailLevel` after pushing a unit-propagated entry. -/
@[simp]
theorem trailLevel_cons_some (l : Literal (Fin N)) (lv : ℕ) (r : Clause (Fin N))
    (M : List (TrailEntry N)) :
    trailLevel (⟨l, lv, some r⟩ :: M) = trailLevel M := by
  simp [trailLevel]

/-- Every entry `e ∈ M` contributes `e.lit ∈ trailLits M`. -/
theorem mem_trailLits_of_mem {M : List (TrailEntry N)} {e : TrailEntry N} (he : e ∈ M) :
    e.lit ∈ trailLits M :=
  List.mem_map.mpr ⟨e, he, rfl⟩

/-- Every literal on `trailLits M` has its variable in `trailVars M`. -/
theorem mem_trailVars_of_mem_trailLits {M : List (TrailEntry N)} {l : Literal (Fin N)}
    (hl : l ∈ trailLits M) : l.1 ∈ trailVars M := by
  rcases List.mem_map.mp hl with ⟨e, he, rfl⟩
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- A variable lies in `trailVars M` iff `(v, true)` or `(v, false)` lies in `trailLits M`. -/
theorem mem_trailVars_iff {M : List (TrailEntry N)} {v : Fin N} :
    v ∈ trailVars M ↔ (v, true) ∈ trailLits M ∨ (v, false) ∈ trailLits M := by
  constructor
  · intro hv
    rcases List.mem_map.mp hv with ⟨e, heM, hev⟩
    have helit : e.lit ∈ trailLits M := List.mem_map.mpr ⟨e, heM, rfl⟩
    cases hl : e.lit with
    | mk u b =>
      rw [hl] at hev helit
      dsimp only at hev
      subst hev
      cases b
      · exact Or.inr helit
      · exact Or.inl helit
  · rintro (ht | hf)
    · exact mem_trailVars_of_mem_trailLits ht
    · exact mem_trailVars_of_mem_trailLits hf

/-- Every decision literal on `M` appears in `trailLits M`. -/
theorem mem_trailLits_of_mem_trailDecisions {M : List (TrailEntry N)} {l : Literal (Fin N)}
    (hl : l ∈ trailDecisions M) : l ∈ trailLits M := by
  rcases List.mem_map.mp hl with ⟨e, he, rfl⟩
  exact List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, rfl⟩

/-- Under `(trailVars M).Nodup`, a literal and its negation cannot both lie on `M`. -/
theorem negate_notMem_trailLits {M : List (TrailEntry N)} (hnd : (trailVars M).Nodup)
    {l : Literal (Fin N)} (hl : l ∈ trailLits M) : l.negate ∉ trailLits M := by
  intro hneg
  induction M with
  | nil => simp at hl
  | cons e rest ih =>
    simp only [trailVars_cons, List.nodup_cons] at hnd
    simp only [trailLits_cons, List.mem_cons] at hl hneg
    rcases hl with rfl | hl'
    · rcases hneg with heq | hneg'
      · have h2 := congrArg Prod.snd heq
        simp only [Std.Sat.Literal.negate] at h2
        cases h : e.lit.2 <;> simp [h] at h2
      · exact hnd.1 (by simpa [Std.Sat.Literal.negate] using mem_trailVars_of_mem_trailLits hneg')
    · rcases hneg with heq | hneg'
      · have hv : l.1 = e.lit.1 := by
          have := congrArg Prod.fst heq
          simpa [Std.Sat.Literal.negate] using this
        exact hnd.1 (hv ▸ mem_trailVars_of_mem_trailLits hl')
      · exact ih hnd.2 hl' hneg'

/-- Under `(trailVars M).Nodup`, the length of `M` is at most `N`. -/
theorem length_le_of_nodup_trailVars {M : List (TrailEntry N)} (hnd : (trailVars M).Nodup) :
    M.length ≤ N := by
  have hlen : (trailVars M).length = M.length := List.length_map _
  rw [← hlen]
  have hcard : (trailVars M).toFinset.card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at hcard
  exact hcard

/-- Structural invariant of a CDCL trail `M` relative to clause database `db`:
1. No variable is assigned twice (`(trailVars M).Nodup`).
2. Every unit-propagated entry `⟨l, _, some r⟩` has its reason clause `r ∈ db`, contains `l`, and
   has every other literal of `r` falsified by the strictly older suffix of the trail. -/
structure TrailInv (db : CNF (Fin N)) (M : List (TrailEntry N)) : Prop where
  /-- Every variable appears at most once on the trail. -/
  nodup : (trailVars M).Nodup
  /-- Every unit-propagated entry is justified by a clause in `db` that was unit on the older
  suffix of the trail. -/
  reasons : ∀ M₁ e M₂, M = M₁ ++ e :: M₂ → ∀ r, e.reason = some r →
    r ∈ db ∧ e.lit ∈ r ∧ ∀ l' ∈ r, l' ≠ e.lit → l'.negate ∈ trailLits M₂

/-- The empty trail satisfies `TrailInv db []`. -/
theorem trailInv_nil (db : CNF (Fin N)) : TrailInv db [] :=
  ⟨List.nodup_nil, fun M₁ e _ h => by cases M₁ <;> simp at h⟩

/-- Monotonicity of `TrailInv` when extending the clause database. -/
theorem TrailInv.mono {db db' : CNF (Fin N)} {M : List (TrailEntry N)} (h : TrailInv db M)
    (hsub : ∀ c ∈ db, c ∈ db') : TrailInv db' M :=
  ⟨h.nodup, fun M₁ e M₂ heq r hr =>
    let ⟨hmem, hlit, hrest⟩ := h.reasons M₁ e M₂ heq r hr
    ⟨hsub r hmem, hlit, hrest⟩⟩

/-- Pushing a decision on an unassigned variable preserves `TrailInv`. -/
theorem TrailInv.push_decision {db : CNF (Fin N)} {M : List (TrailEntry N)} (h : TrailInv db M)
    {l : Literal (Fin N)} (hv : l.1 ∉ trailVars M) (lv : ℕ) :
    TrailInv db (⟨l, lv, none⟩ :: M) := by
  refine ⟨List.nodup_cons.mpr ⟨hv, h.nodup⟩, fun M₁ e M₂ heq r hr => ?_⟩
  cases M₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, _⟩
    simp at hr
  | cons a M₁' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    exact h.reasons M₁' e M₂ heq.2 r hr

/-- Pushing a unit-propagated literal justified by `r ∈ db` preserves `TrailInv`. -/
theorem TrailInv.push_prop {db : CNF (Fin N)} {M : List (TrailEntry N)} (h : TrailInv db M)
    {l : Literal (Fin N)} {r : Clause (Fin N)} (hr : r ∈ db) (hlr : l ∈ r)
    (hv : l.1 ∉ trailVars M) (hfalse : ∀ l' ∈ r, l' ≠ l → l'.negate ∈ trailLits M) (lv : ℕ) :
    TrailInv db (⟨l, lv, some r⟩ :: M) := by
  refine ⟨List.nodup_cons.mpr ⟨hv, h.nodup⟩, fun M₁ e M₂ heq r' hr' => ?_⟩
  cases M₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at hr'
    subst hr'
    exact ⟨hr, hlr, hfalse⟩
  | cons a M₁' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    exact h.reasons M₁' e M₂ heq.2 r' hr'

/-- Taking the tail of a valid trail preserves `TrailInv`. -/
theorem TrailInv.tail {db : CNF (Fin N)} {e : TrailEntry N} {M : List (TrailEntry N)}
    (h : TrailInv db (e :: M)) : TrailInv db M := by
  refine ⟨(List.nodup_cons.mp h.nodup).2, fun M₁ e' M₂ heq r hr => ?_⟩
  exact h.reasons (e :: M₁) e' M₂ (by simp [heq]) r hr

/-- Total assignment induced by trail `M`: a variable is `true` iff `(v, true)` lies on `M`. -/
def trailAssignment (M : List (TrailEntry N)) (v : Fin N) : Bool :=
  decide ((v, true) ∈ trailLits M)

/-- If every variable appearing in `c` is assigned on `M` with `(trailVars M).Nodup` and `M` does
not falsify `c`, then `trailAssignment M` satisfies `c`. -/
theorem eval_clause_trailAssignment_of_assigned {M : List (TrailEntry N)}
    (hnd : (trailVars M).Nodup) {c : Clause (Fin N)}
    (hfull : ∀ l ∈ c, l.1 ∈ trailVars M) (hnoconf : ¬ trailFalsifies M c) :
    c.eval (trailAssignment M) = true := by
  unfold trailFalsifies at hnoconf
  push Not at hnoconf
  rcases hnoconf with ⟨l, hlc, hlnot⟩
  rw [Clause.eval_eq_true_iff]
  refine ⟨l, hlc, ?_⟩
  have hmemv : l.1 ∈ trailVars M := hfull l hlc
  rcases List.mem_map.mp hmemv with ⟨e, heM, hev⟩
  have helit : e.lit ∈ trailLits M := List.mem_map.mpr ⟨e, heM, rfl⟩
  cases hl : l with
  | mk v b =>
    cases he : e.lit with
    | mk v' b' =>
      rw [hl, he] at hev
      dsimp only at hev
      subst hev
      rw [hl] at hlnot
      rw [he] at helit
      cases b <;> cases b'
      · simp only [trailAssignment, decide_eq_false_iff_not]
        exact fun ht =>
          negate_notMem_trailLits hnd ht (by simpa [Std.Sat.Literal.negate] using helit)
      · exact absurd helit (by simpa [Std.Sat.Literal.negate] using hlnot)
      · exact absurd helit (by simpa [Std.Sat.Literal.negate] using hlnot)
      · simp [trailAssignment, helit]

/-- If every variable of `Fin N` appears on `M` with `(trailVars M).Nodup` and no clause of `db`
is falsified by `M`, then `trailAssignment M` satisfies `db`. -/
theorem eval_trailAssignment_of_complete {db : CNF (Fin N)} {M : List (TrailEntry N)}
    (hnd : (trailVars M).Nodup) (hfull : ∀ v : Fin N, v ∈ trailVars M)
    (hnoconf : ∀ c ∈ db, ¬ trailFalsifies M c) :
    db.eval (trailAssignment M) = true := by
  rw [CNF.eval_eq_true_iff]
  exact fun c hc =>
    eval_clause_trailAssignment_of_assigned hnd (fun l _ => hfull l.1) (hnoconf c hc)

/-! ### Deterministic unit propagation -/

/-- Find the unique unassigned literal of clause `c` under trail `M`, if `c` is unit
(no literal of `c` is satisfied by `M`, and every other literal of `c` is falsified by `M`). -/
def findUnitLit (M : List (TrailEntry N)) (c : Clause (Fin N)) : Option (Literal (Fin N)) :=
  if c.any fun l => decide (l ∈ trailLits M) then none
  else
    match c.filter fun l => !decide (l.negate ∈ trailLits M) with
    | l :: rest =>
      if rest.all (fun l' => decide (l' = l)) && !decide (l.1 ∈ trailVars M) then some l
      else none
    | [] => none

/-- Soundness specification of `findUnitLit`. -/
theorem findUnitLit_spec {M : List (TrailEntry N)} {c : Clause (Fin N)} {l : Literal (Fin N)}
    (h : findUnitLit M c = some l) :
    l ∈ c ∧ l.1 ∉ trailVars M ∧ (∀ l' ∈ c, l' ≠ l → l'.negate ∈ trailLits M) ∧
      ¬ trailSatisfies M c := by
  unfold findUnitLit at h
  by_cases hsat : (c.any fun x => decide (x ∈ trailLits M)) = true
  · simp [hsat] at h
  · have hsat' : (c.any fun x => decide (x ∈ trailLits M)) = false :=
      Bool.eq_false_iff.mpr hsat
    rw [hsat'] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hfilt : c.filter (fun x => !decide (x.negate ∈ trailLits M)) with
    | nil => simp [hfilt] at h
    | cons l₀ rest =>
      rw [hfilt] at h
      dsimp only at h
      by_cases hcond :
          (rest.all (fun l' => decide (l' = l₀)) && !decide (l₀.1 ∈ trailVars M)) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hcond
        have hlmem : l₀ ∈ c.filter (fun x => !decide (x.negate ∈ trailLits M)) := by
          simp [hfilt]
        have hlc : l₀ ∈ c := (List.mem_filter.mp hlmem).1
        refine ⟨hlc, hcond.2, ?_, ?_⟩
        · intro l' hl' hne
          by_contra hnf
          have hmf : l' ∈ c.filter (fun x => !decide (x.negate ∈ trailLits M)) :=
            List.mem_filter.mpr ⟨hl', by simp [hnf]⟩
          rw [hfilt, List.mem_cons] at hmf
          rcases hmf with rfl | hmr
          · exact hne rfl
          · exact hne (hcond.1 l' hmr)
        · rintro ⟨x, hxc, hxM⟩
          exact hsat (List.any_eq_true.mpr ⟨x, hxc, by simp [hxM]⟩)
      · simp [hcond] at h

/-- Completeness of `findUnitLit`: if `l ∈ c` is unassigned and every other literal of `c` is
falsified on a duplicate-free trail `M`, then `findUnitLit M c = some l`. -/
theorem findUnitLit_of_unit {M : List (TrailEntry N)} (hnd : (trailVars M).Nodup)
    {c : Clause (Fin N)} {l : Literal (Fin N)} (hlc : l ∈ c) (hv : l.1 ∉ trailVars M)
    (hfalse : ∀ l' ∈ c, l' ≠ l → l'.negate ∈ trailLits M) :
    findUnitLit M c = some l := by
  have hnsat : (c.any fun x => decide (x ∈ trailLits M)) = false := by
    rw [List.any_eq_false]
    intro x hxc hxM
    have hxM' : x ∈ trailLits M := of_decide_eq_true hxM
    by_cases hxl : x = l
    · subst hxl
      exact hv (mem_trailVars_of_mem_trailLits hxM')
    · exact negate_notMem_trailLits hnd hxM' (hfalse x hxc hxl)
  have hlnotf : l.negate ∉ trailLits M := fun hn =>
    hv (by simpa [Std.Sat.Literal.negate] using mem_trailVars_of_mem_trailLits hn)
  have hlmem : l ∈ c.filter (fun x => !decide (x.negate ∈ trailLits M)) :=
    List.mem_filter.mpr ⟨hlc, by simp [hlnotf]⟩
  have hall : ∀ x ∈ c.filter (fun x => !decide (x.negate ∈ trailLits M)), x = l := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxc, hxnf⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hxnf
    by_contra hne
    exact hxnf (hfalse x hxc hne)
  unfold findUnitLit
  rw [hnsat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hfilt : c.filter (fun x => !decide (x.negate ∈ trailLits M)) with
  | nil =>
    rw [hfilt] at hlmem
    simp at hlmem
  | cons l₀ rest =>
    have hl₀ : l₀ = l := hall l₀ (by simp [hfilt])
    subst hl₀
    have hrest : rest.all (fun l' => decide (l' = l₀)) = true := by
      rw [List.all_eq_true]
      intro x hx
      simp [hall x (by simp [hfilt, hx])]
    simp [hrest, hv]

/-- Outcome of a single scan over the clause database during unit propagation. -/
inductive UnitStepResult (N : ℕ) where
  /-- Clause `c` is falsified by the current trail. -/
  | conflict (c : Clause (Fin N))
  /-- Clause `reason` is unit and forces literal `l`. -/
  | prop (l : Literal (Fin N)) (reason : Clause (Fin N))
  /-- No clause in the database is falsified or unit. -/
  | done

/-- Scan clause database `db` left-to-right for the first falsified or unit clause. -/
def unitStep (db : CNF (Fin N)) (M : List (TrailEntry N)) : UnitStepResult N :=
  match db with
  | [] => .done
  | c :: rest =>
    if isFalsified M c then .conflict c
    else
      match findUnitLit M c with
      | some l => .prop l c
      | none => unitStep rest M

/-- Specification of `unitStep`. -/
theorem unitStep_spec (db : CNF (Fin N)) (M : List (TrailEntry N)) :
    match unitStep db M with
    | .conflict c => c ∈ db ∧ trailFalsifies M c
    | .prop l r => r ∈ db ∧ findUnitLit M r = some l
    | .done => ∀ c ∈ db, ¬ trailFalsifies M c ∧ findUnitLit M c = none := by
  induction db with
  | nil => simp [unitStep]
  | cons c rest ih =>
    unfold unitStep
    split_ifs with hf
    · exact ⟨List.mem_cons_self, (isFalsified_eq_true_iff M c).mp hf⟩
    · cases hu : findUnitLit M c with
      | some l => exact ⟨List.mem_cons_self, hu⟩
      | none =>
        cases hstep : unitStep rest M with
        | conflict c' =>
          rw [hstep] at ih
          exact ⟨List.mem_cons_of_mem c ih.1, ih.2⟩
        | prop l r =>
          rw [hstep] at ih
          exact ⟨List.mem_cons_of_mem c ih.1, ih.2⟩
        | done =>
          rw [hstep] at ih
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact ⟨fun h => hf ((isFalsified_eq_true_iff M d).mpr h), hu⟩
          · exact ih d hd'

/-- Outcome of exhaustive unit propagation. -/
inductive UnitPropResult (N : ℕ) where
  /-- Propagation reached a conflict on clause `c` under trail `M`. -/
  | conflict (M : List (TrailEntry N)) (c : Clause (Fin N))
  /-- Propagation reached quiescence with trail `M`. -/
  | quiescent (M : List (TrailEntry N))

/-- Fuel-bounded deterministic unit propagation loop. -/
def unitPropagateFuel : ℕ → CNF (Fin N) → List (TrailEntry N) → UnitPropResult N
  | 0, _, M => .quiescent M
  | fuel + 1, db, M =>
    match unitStep db M with
    | .conflict c => .conflict M c
    | .prop l r => unitPropagateFuel fuel db (⟨l, trailLevel M, some r⟩ :: M)
    | .done => .quiescent M

/-- Exhaustive unit propagation on `Fin N` (fuel `N + 1` suffices on any duplicate-free trail). -/
def unitPropagate (db : CNF (Fin N)) (M : List (TrailEntry N)) : UnitPropResult N :=
  unitPropagateFuel (N + 1) db M

/-- Step equation for `unitPropagateFuel`. -/
theorem unitPropagateFuel_succ (fuel : ℕ) (db : CNF (Fin N)) (M : List (TrailEntry N)) :
    unitPropagateFuel (fuel + 1) db M =
      match unitStep db M with
      | .conflict c => .conflict M c
      | .prop l r => unitPropagateFuel fuel db (⟨l, trailLevel M, some r⟩ :: M)
      | .done => .quiescent M := by
  rfl

/-- Equation relating `unitPropagate` to `unitPropagateFuel (N + 1)`. -/
theorem unitPropagate_eq (db : CNF (Fin N)) (M : List (TrailEntry N)) :
    unitPropagate db M = unitPropagateFuel (N + 1) db M := by
  rfl

/-- Equation for `unitStep` on an empty clause database. -/
@[simp]
theorem unitStep_nil (M : List (TrailEntry N)) :
    unitStep ([] : CNF (Fin N)) M = .done := by
  rfl

/-- Equation for `unitStep` on a cons clause database. -/
theorem unitStep_cons (c : Clause (Fin N)) (rest : CNF (Fin N)) (M : List (TrailEntry N)) :
    unitStep (c :: rest) M =
      if isFalsified M c then .conflict c
      else match findUnitLit M c with
        | some l => .prop l c
        | none => unitStep rest M := by
  rfl

/-- Equation for `unitStep` on an appended clause database when the prefix is quiescent. -/
theorem unitStep_append_of_done {db₁ db₂ : CNF (Fin N)} {M : List (TrailEntry N)}
    (h₁ : unitStep db₁ M = .done) :
    unitStep (db₁ ++ db₂) M = unitStep db₂ M := by
  induction db₁ with
  | nil => rfl
  | cons c rest ih =>
    rw [List.cons_append, unitStep_cons]
    rw [unitStep_cons] at h₁
    by_cases hf : isFalsified M c = true
    · simp only [hf, ↓reduceIte] at h₁
      exact nomatch h₁
    · simp only [hf] at h₁ ⊢
      cases hu : findUnitLit M c with
      | some l =>
        rw [hu] at h₁
        exact nomatch h₁
      | none =>
        rw [hu] at h₁
        exact ih h₁

/-- Equation for `unitStep` on an appended clause database when the prefix already conflicts or
propagates. -/
theorem unitStep_append_of_ne_done {db₁ db₂ : CNF (Fin N)} {M : List (TrailEntry N)}
    (h₁ : unitStep db₁ M ≠ .done) :
    unitStep (db₁ ++ db₂) M = unitStep db₁ M := by
  induction db₁ with
  | nil => exact absurd rfl h₁
  | cons c rest ih =>
    rw [List.cons_append, unitStep_cons]
    rw [unitStep_cons] at h₁ ⊢
    by_cases hf : isFalsified M c = true
    · simp only [hf, ↓reduceIte]
    · simp only [hf] at h₁ ⊢
      cases hu : findUnitLit M c with
      | some l => rfl
      | none =>
        rw [hu] at h₁
        exact ih h₁

/-- Invariant and quiescence theorem for `unitPropagateFuel` when `N - M.length < fuel`. -/
theorem unitPropagateFuel_spec {fuel : ℕ} {db : CNF (Fin N)} {M : List (TrailEntry N)}
    (hinv : TrailInv db M) (hfuel : N - M.length < fuel) :
    match unitPropagateFuel fuel db M with
    | .conflict M' c =>
      TrailInv db M' ∧ c ∈ db ∧ trailFalsifies M' c ∧
        ∃ pre, M' = pre ++ M ∧ ∀ e ∈ pre, e.reason.isSome = true
    | .quiescent M' =>
      TrailInv db M' ∧ unitStep db M' = .done ∧
        ∃ pre, M' = pre ++ M ∧ ∀ e ∈ pre, e.reason.isSome = true := by
  induction fuel generalizing M with
  | zero => omega
  | succ fuel ih =>
    unfold unitPropagateFuel
    have hspec := unitStep_spec db M
    cases hstep : unitStep db M with
    | conflict c =>
      rw [hstep] at hspec
      dsimp only
      exact ⟨hinv, hspec.1, hspec.2, [], by simp, by simp⟩
    | done =>
      dsimp only
      exact ⟨hinv, hstep, [], by simp, by simp⟩
    | prop l r =>
      rw [hstep] at hspec
      dsimp only
      obtain ⟨hlr, hv, hfalse, _⟩ := findUnitLit_spec hspec.2
      have hinv' := hinv.push_prop hspec.1 hlr hv hfalse (trailLevel M)
      have hlen' : (⟨l, trailLevel M, some r⟩ :: M).length ≤ N :=
        length_le_of_nodup_trailVars hinv'.nodup
      have hfuel' : N - (⟨l, trailLevel M, some r⟩ :: M).length < fuel := by
        simp only [List.length_cons] at hlen' ⊢
        omega
      have hrec := ih hinv' hfuel'
      cases hres : unitPropagateFuel fuel db (⟨l, trailLevel M, some r⟩ :: M) with
      | conflict M' c =>
        rw [hres] at hrec
        dsimp only
        rcases hrec with ⟨h1, h2, h3, pre, hpre, hprop⟩
        refine ⟨h1, h2, h3, pre ++ [⟨l, trailLevel M, some r⟩], by simp [hpre], ?_⟩
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact hprop e he1
        · simp only [List.mem_singleton] at he2
          subst he2
          rfl
      | quiescent M' =>
        rw [hres] at hrec
        dsimp only
        rcases hrec with ⟨h1, h2, pre, hpre, hprop⟩
        refine ⟨h1, h2, pre ++ [⟨l, trailLevel M, some r⟩], by simp [hpre], ?_⟩
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact hprop e he1
        · simp only [List.mem_singleton] at he2
          subst he2
          rfl

/-- Main invariant and quiescence theorem for `unitPropagate`. -/
theorem unitPropagate_spec {db : CNF (Fin N)} {M : List (TrailEntry N)} (hinv : TrailInv db M) :
    match unitPropagate db M with
    | .conflict M' c =>
      TrailInv db M' ∧ c ∈ db ∧ trailFalsifies M' c ∧
        ∃ pre, M' = pre ++ M ∧ ∀ e ∈ pre, e.reason.isSome = true
    | .quiescent M' =>
      TrailInv db M' ∧ unitStep db M' = .done ∧
        ∃ pre, M' = pre ++ M ∧ ∀ e ∈ pre, e.reason.isSome = true :=
  unitPropagateFuel_spec hinv (by omega)

/-- Appending unit-propagated entries preserves `trailDecisions`. -/
theorem trailDecisions_append_of_isSome {pre M : List (TrailEntry N)}
    (hpre : ∀ e ∈ pre, e.reason.isSome = true) :
    trailDecisions (pre ++ M) = trailDecisions M := by
  induction pre with
  | nil => rfl
  | cons e rest ih =>
    have he : e.reason.isSome = true := hpre e List.mem_cons_self
    cases hr : e.reason with
    | none => simp [hr] at he
    | some r =>
      have hih := ih (fun x hx => hpre x (List.mem_cons_of_mem e hx))
      have heq : e = ⟨e.lit, e.level, some r⟩ := by cases e; simp only at hr; subst hr; rfl
      rw [List.cons_append, heq, trailDecisions_cons_some]
      exact hih

/-- Appending unit-propagated entries preserves `trailLevel`. -/
theorem trailLevel_append_of_isSome {pre M : List (TrailEntry N)}
    (hpre : ∀ e ∈ pre, e.reason.isSome = true) :
    trailLevel (pre ++ M) = trailLevel M := by
  unfold trailLevel
  rw [trailDecisions_append_of_isSome hpre]

/-! ### Resolution-based Last-UIP conflict analysis -/

/-- Auxiliary recursion walking the trail `M` from newest to oldest, resolving the current clause
`c` against the reason clause of each unit-propagated entry whose negated literal appears in `c`.
-/
def analyzeConflictAux :
    List (TrailEntry N) → Clause (Fin N) → List (Clause (Fin N)) → List (Fin N) →
    Clause (Fin N) × List (Clause (Fin N)) × List (Fin N)
  | [], c, steps, bumped => (c, steps, bumped)
  | e :: rest, c, steps, bumped =>
    match e.reason with
    | none => analyzeConflictAux rest c steps bumped
    | some r =>
      if e.lit.negate ∈ c then
        let c' := resolveOn c r e.lit.negate
        analyzeConflictAux rest c' (c' :: steps) (r.map Prod.fst ++ bumped)
      else
        analyzeConflictAux rest c steps bumped

/-- Resolution-based Last-UIP (all-decision) conflict analysis: returns
`(learntClause, derivationSteps, bumpedVars)`. -/
def analyzeConflict (M : List (TrailEntry N)) (conflictClause : Clause (Fin N)) :
    Clause (Fin N) × List (Clause (Fin N)) × List (Fin N) :=
  analyzeConflictAux M conflictClause [] (conflictClause.map Prod.fst)

/-- Combined structural invariant of `analyzeConflictAux`: tracks decision-literal containment,
resolution proof soundness on any proof list `ls` covering the active clauses, step-count bound,
bumped-variable inclusion, and variable support inside an arbitrary set `S`. -/
theorem analyzeConflictAux_spec {db ψ : CNF (Fin N)} {ls : List (Clause (Fin N))}
    {M : List (TrailEntry N)} (hinv : TrailInv db M)
    {D : List (Literal (Fin N))} {c : Clause (Fin N)} {steps : List (Clause (Fin N))}
    {bumped : List (Fin N)} {S : Set (Fin N)}
    (hD : ∀ l ∈ trailDecisions M, l ∈ D)
    (hc_fals : ∀ l ∈ c, l.negate ∈ trailLits M ∨ l.negate ∈ D)
    (hc_mem : c ∈ steps ++ ls)
    (hsteps_proof : ψ.IsProof (steps ++ ls))
    (hdb_ls : ∀ r ∈ db, (∀ l ∈ r, l.1 ∈ S) → r ∈ ls)
    (hc_supp : ∀ l ∈ c, l.1 ∈ S)
    (hreason_supp : ∀ M₁ e M₂, M = M₁ ++ e :: M₂ → ∀ r, e.reason = some r →
      e.lit.1 ∈ S → ∀ l ∈ r, l.1 ∈ S)
    (hb_supp : ∀ v ∈ bumped, v ∈ S) :
    let res := analyzeConflictAux M c steps bumped
    (∀ l ∈ res.1, l.negate ∈ D) ∧
    ψ.IsProof (res.2.1 ++ ls) ∧
    res.1 ∈ res.2.1 ++ ls ∧
    res.2.1.length ≤ steps.length + M.length ∧
    (∀ v ∈ bumped, v ∈ res.2.2) ∧
    (∀ l ∈ res.1, l.1 ∈ S) ∧
    (∀ v ∈ res.2.2, v ∈ S) := by
  induction M generalizing c steps bumped with
  | nil =>
    refine ⟨?_, hsteps_proof, hc_mem, by simp [analyzeConflictAux],
      fun v hv => hv, hc_supp, hb_supp⟩
    intro l hl
    rcases hc_fals l hl with h1 | h2
    · simp at h1
    · exact h2
  | cons e rest ih =>
    unfold analyzeConflictAux
    have hinv_rest : TrailInv db rest := hinv.tail
    have hreason_rest : ∀ M₁ e' M₂, rest = M₁ ++ e' :: M₂ → ∀ r, e'.reason = some r →
        e'.lit.1 ∈ S → ∀ l ∈ r, l.1 ∈ S :=
      fun M₁ e' M₂ heq r hr heS => hreason_supp (e :: M₁) e' M₂ (by simp [heq]) r hr heS
    cases hr : e.reason with
    | none =>
      have heD : e.lit ∈ D := hD e.lit (by
        have heq : e = ⟨e.lit, e.level, none⟩ := by cases e; simp only at hr; subst hr; rfl
        rw [heq, trailDecisions_cons_none]
        exact List.mem_cons_self)
      have hD_rest : ∀ l ∈ trailDecisions rest, l ∈ D := fun l hl => hD l (by
        have heq : e = ⟨e.lit, e.level, none⟩ := by cases e; simp only at hr; subst hr; rfl
        rw [heq, trailDecisions_cons_none]
        exact List.mem_cons_of_mem _ hl)
      have hc_fals' : ∀ l ∈ c, l.negate ∈ trailLits rest ∨ l.negate ∈ D := by
        intro l hl
        rcases hc_fals l hl with h1 | h2
        · simp only [trailLits_cons, List.mem_cons] at h1
          rcases h1 with heq | hrest
          · exact Or.inr (heq ▸ heD)
          · exact Or.inl hrest
        · exact Or.inr h2
      have hrec := ih hinv_rest hD_rest hc_fals' hc_mem hsteps_proof hc_supp hreason_rest hb_supp
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, hrec.2.2.2.2.1,
        hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
      have := hrec.2.2.2.1
      simp only [List.length_cons]
      omega
    | some r =>
      have hD_rest : ∀ l ∈ trailDecisions rest, l ∈ D := fun l hl => hD l (by
        have heq : e = ⟨e.lit, e.level, some r⟩ := by cases e; simp only at hr; subst hr; rfl
        rw [heq, trailDecisions_cons_some]
        exact hl)
      split_ifs with hmem
      · obtain ⟨hrdb, helr, hrfals⟩ := hinv.reasons [] e rest rfl r hr
        have heS : e.lit.1 ∈ S := by
          have := hc_supp e.lit.negate hmem
          simpa [Std.Sat.Literal.negate] using this
        have hrS : ∀ l ∈ r, l.1 ∈ S := hreason_supp [] e rest rfl r hr heS
        have hrls : r ∈ ls := hdb_ls r hrdb hrS
        have hc'proof : ψ.IsProof ((resolveOn c r e.lit.negate :: steps) ++ ls) := by
          rw [List.cons_append]
          refine isProof_resolveOn hsteps_proof hc_mem (List.mem_append_right steps hrls) hmem ?_
          simpa [negate_negate] using helr
        have hc'_fals : ∀ l ∈ resolveOn c r e.lit.negate,
            l.negate ∈ trailLits rest ∨ l.negate ∈ D := by
          intro l hl
          rcases mem_resolveOn.mp hl with ⟨hlc, hlne⟩ | ⟨hlr, hlne⟩
          · rcases hc_fals l hlc with h1 | h2
            · simp only [trailLits_cons, List.mem_cons] at h1
              rcases h1 with heq | hrest
              · exact absurd (by rw [← negate_negate l, heq]) hlne
              · exact Or.inl hrest
            · exact Or.inr h2
          · rw [negate_negate] at hlne
            exact Or.inl (hrfals l hlr hlne)
        have hc'_supp : ∀ l ∈ resolveOn c r e.lit.negate, l.1 ∈ S := by
          intro l hl
          rcases mem_resolveOn.mp hl with ⟨hlc, _⟩ | ⟨hlr, _⟩
          · exact hc_supp l hlc
          · exact hrS l hlr
        have hb'_supp : ∀ v ∈ r.map Prod.fst ++ bumped, v ∈ S := by
          intro v hv
          rcases List.mem_append.mp hv with hv1 | hv2
          · rcases List.mem_map.mp hv1 with ⟨l, hlr, rfl⟩
            exact hrS l hlr
          · exact hb_supp v hv2
        have hc'_mem : resolveOn c r e.lit.negate ∈ (resolveOn c r e.lit.negate :: steps) ++ ls :=
          List.mem_append_left ls List.mem_cons_self
        have hrec := ih hinv_rest hD_rest hc'_fals hc'_mem hc'proof hc'_supp hreason_rest hb'_supp
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
        · have := hrec.2.2.2.1
          simp only [List.length_cons] at this ⊢
          omega
        · intro v hv
          exact hrec.2.2.2.2.1 v (List.mem_append_right _ hv)
      · have hc_fals' : ∀ l ∈ c, l.negate ∈ trailLits rest ∨ l.negate ∈ D := by
          intro l hl
          rcases hc_fals l hl with h1 | h2
          · simp only [trailLits_cons, List.mem_cons] at h1
            rcases h1 with heq | hrest
            · exact absurd (by rw [← negate_negate l, heq] at hl; exact hl) hmem
            · exact Or.inl hrest
          · exact Or.inr h2
        have hrec := ih hinv_rest hD_rest hc_fals' hc_mem hsteps_proof hc_supp hreason_rest hb_supp
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, hrec.2.2.2.2.1,
          hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
        have := hrec.2.2.2.1
        simp only [List.length_cons]
        omega

/-- Main specification of `analyzeConflict`: given a valid trail `M` and a falsified conflict
clause `c ∈ db` whose active clauses lie in a proof `ls` from `ψ` and are supported on `S`,
`analyzeConflict M c` derives a clause over the decision literals of `M` in at most `M.length`
resolution steps, bumping all variables of `c` and staying supported inside `S`. -/
theorem analyzeConflict_spec {db ψ : CNF (Fin N)} {ls : List (Clause (Fin N))}
    (hproof : ψ.IsProof ls) {M : List (TrailEntry N)} (hinv : TrailInv db M)
    {c : Clause (Fin N)} (hc : c ∈ db) (hfals : trailFalsifies M c) {S : Set (Fin N)}
    (hdb_ls : ∀ r ∈ db, (∀ l ∈ r, l.1 ∈ S) → r ∈ ls)
    (hc_supp : ∀ l ∈ c, l.1 ∈ S)
    (hreason_supp : ∀ M₁ e M₂, M = M₁ ++ e :: M₂ → ∀ r, e.reason = some r →
      e.lit.1 ∈ S → ∀ l ∈ r, l.1 ∈ S) :
    let res := analyzeConflict M c
    (∀ l ∈ res.1, l.negate ∈ trailDecisions M) ∧
    ψ.IsProof (res.2.1 ++ ls) ∧
    res.1 ∈ res.2.1 ++ ls ∧
    res.2.1.length ≤ M.length ∧
    (∀ l ∈ c, l.1 ∈ res.2.2) ∧
    (∀ l ∈ res.1, l.1 ∈ S) ∧
    (∀ v ∈ res.2.2, v ∈ S) := by
  have hc_ls : c ∈ [] ++ ls := hdb_ls c hc hc_supp
  have haux := analyzeConflictAux_spec (db := db) (ψ := ψ) (ls := ls) hinv
    (D := trailDecisions M) (c := c) (steps := []) (bumped := c.map Prod.fst) (S := S)
    (fun _ h => h) (fun l hl => Or.inl (hfals l hl)) hc_ls hproof hdb_ls hc_supp hreason_supp
    (fun v hv => by rcases List.mem_map.mp hv with ⟨l, hlc, rfl⟩; exact hc_supp l hlc)
  refine ⟨haux.1, haux.2.1, haux.2.2.1, ?_, ?_, haux.2.2.2.2.2.1, haux.2.2.2.2.2.2⟩
  · simpa [analyzeConflict] using haux.2.2.2.1
  · intro l hlc
    exact haux.2.2.2.2.1 l.1 (List.mem_map.mpr ⟨l, hlc, rfl⟩)

/-- Every literal of the learned clause from `analyzeConflict` is the negation of a decision literal
on `M`. -/
theorem analyzeConflict_subset_decisions {db : CNF (Fin N)} {M : List (TrailEntry N)}
    (hinv : TrailInv db M) {c : Clause (Fin N)} (hc : c ∈ db) (hfals : trailFalsifies M c) :
    ∀ l ∈ (analyzeConflict M c).1, l.negate ∈ trailDecisions M :=
  (analyzeConflict_spec (isProof_self db) hinv hc hfals (S := Set.univ)
    (fun _ hr _ => hr) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)).1

/-- At decision level `0`, `analyzeConflict` derives the empty clause `[]`. -/
theorem analyzeConflict_eq_nil_of_level_zero {db : CNF (Fin N)} {M : List (TrailEntry N)}
    (hinv : TrailInv db M) {c : Clause (Fin N)} (hc : c ∈ db) (hfals : trailFalsifies M c)
    (hzero : trailLevel M = 0) :
    (analyzeConflict M c).1 = [] := by
  have hdec : trailDecisions M = [] := List.eq_nil_of_length_eq_zero hzero
  have hsub := analyzeConflict_subset_decisions hinv hc hfals
  cases hl : (analyzeConflict M c).1 with
  | nil => rfl
  | cons a rest =>
    have := hsub a (by simp [hl])
    rw [hdec] at this
    simp at this

/-- Width bound: the learned clause from `analyzeConflict` has width at most `trailLevel M`. -/
theorem analyzeConflict_width_le {db : CNF (Fin N)} {M : List (TrailEntry N)}
    (hinv : TrailInv db M) {c : Clause (Fin N)} (hc : c ∈ db) (hfals : trailFalsifies M c) :
    (analyzeConflict M c).1.width ≤ trailLevel M := by
  have hsub := analyzeConflict_subset_decisions hinv hc hfals
  have hfin : (analyzeConflict M c).1.toFinset ⊆
      ((trailDecisions M).map Std.Sat.Literal.negate).toFinset := by
    intro l hl
    rw [List.mem_toFinset] at hl ⊢
    exact List.mem_map.mpr ⟨l.negate, hsub l hl, negate_negate l⟩
  calc
    (analyzeConflict M c).1.width
      = (analyzeConflict M c).1.toFinset.card := rfl
    _ ≤ ((trailDecisions M).map Std.Sat.Literal.negate).toFinset.card := Finset.card_le_card hfin
    _ ≤ ((trailDecisions M).map Std.Sat.Literal.negate).length := List.toFinset_card_le _
    _ = trailLevel M := by simp [trailLevel]

/-- Strict novelty of Last-UIP learning: if `M = pre ++ ⟨d, lv, none⟩ :: M_prev` where `pre` has
only unit-propagated entries and `M_prev` was quiescent under `db`, then no clause in `db` has its
literal set contained in `(analyzeConflict M c).1.toFinset`. -/
theorem analyzeConflict_not_subclause {db : CNF (Fin N)} {M pre M_prev : List (TrailEntry N)}
    {d : Literal (Fin N)} {lv : ℕ}
    (hM : M = pre ++ ⟨d, lv, none⟩ :: M_prev)
    (hpre : ∀ e ∈ pre, e.reason.isSome = true)
    (hinv : TrailInv db M)
    (hquiesc : unitStep db M_prev = .done)
    {c : Clause (Fin N)} (hc : c ∈ db) (hfals : trailFalsifies M c) :
    ∀ c₀ ∈ db, ¬ (c₀.toFinset ⊆ (analyzeConflict M c).1.toFinset) := by
  intro c₀ hc₀ hsub
  have hstep := unitStep_spec db M_prev
  rw [hquiesc] at hstep
  obtain ⟨hnfals, hnunit⟩ := hstep c₀ hc₀
  have hsub_dec := analyzeConflict_subset_decisions hinv hc hfals
  have hdecM : trailDecisions M = d :: trailDecisions M_prev := by
    rw [hM, trailDecisions_append_of_isSome hpre, trailDecisions_cons_none]
  have hinv_tail : TrailInv db (⟨d, lv, none⟩ :: M_prev) := by
    have : ∀ p, TrailInv db (p ++ ⟨d, lv, none⟩ :: M_prev) →
        TrailInv db (⟨d, lv, none⟩ :: M_prev) := by
      intro p
      induction p with
      | nil => exact id
      | cons _ rest ih => exact fun h => ih h.tail
    exact this pre (hM ▸ hinv)
  have hd_notMem : d.1 ∉ trailVars M_prev := (List.nodup_cons.mp hinv_tail.nodup).1
  have hnd_prev : (trailVars M_prev).Nodup := (List.nodup_cons.mp hinv_tail.nodup).2
  have hc₀_lits : ∀ l ∈ c₀, l = d.negate ∨ l.negate ∈ trailLits M_prev := by
    intro l hl
    have hl' : l ∈ (analyzeConflict M c).1 :=
      List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hl))
    have hld := hsub_dec l hl'
    rw [hdecM, List.mem_cons] at hld
    rcases hld with heq | hprev
    · left
      rw [← negate_negate l, heq]
    · right
      exact mem_trailLits_of_mem_trailDecisions hprev
  by_cases hdneg : d.negate ∈ c₀
  · have hunit : findUnitLit M_prev c₀ = some d.negate := by
      refine findUnitLit_of_unit hnd_prev hdneg
        (by simpa [Std.Sat.Literal.negate] using hd_notMem) ?_
      intro l' hl' hne
      rcases hc₀_lits l' hl' with rfl | hp
      · exact absurd rfl hne
      · exact hp
    rw [hnunit] at hunit
    simp at hunit
  · apply hnfals
    intro l hl
    rcases hc₀_lits l hl with rfl | hp
    · exact absurd hl hdneg
    · exact hp

/-- Every variable of the conflict clause `c` is bumped by `analyzeConflict`. -/
theorem mem_bumped_of_mem_conflict (M : List (TrailEntry N)) (c : Clause (Fin N))
    {l : Literal (Fin N)} (hl : l ∈ c) :
    l.1 ∈ (analyzeConflict M c).2.2 := by
  have hsub : ∀ (M : List (TrailEntry N)) (c : Clause (Fin N)) (steps : List (Clause (Fin N)))
      (bumped : List (Fin N)) (v : Fin N),
      v ∈ bumped → v ∈ (analyzeConflictAux M c steps bumped).2.2 := by
    intro M
    induction M with
    | nil => intro _ _ _ v hv; exact hv
    | cons e rest ih =>
      intro c steps bumped v hv
      unfold analyzeConflictAux
      cases e.reason with
      | none => exact ih c steps bumped v hv
      | some r =>
        split_ifs
        · exact ih _ _ _ v (List.mem_append_right _ hv)
        · exact ih c steps bumped v hv
  exact hsub M c [] (c.map Prod.fst) l.1 (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- If no unit-propagated entry on `M` has its negated literal in `c`, `analyzeConflictAux` leaves
`c`, `steps`, and `bumped` unchanged. -/
theorem analyzeConflictAux_eq_of_skip (M : List (TrailEntry N)) (c : Clause (Fin N))
    (steps : List (Clause (Fin N))) (bumped : List (Fin N))
    (hskip : ∀ e ∈ M, e.reason.isSome = true → e.lit.negate ∉ c) :
    analyzeConflictAux M c steps bumped = (c, steps, bumped) := by
  induction M with
  | nil => rfl
  | cons e rest ih =>
    unfold analyzeConflictAux
    cases hr : e.reason with
    | none => exact ih (fun e' he' => hskip e' (List.mem_cons_of_mem e he'))
    | some r =>
      have hnot : e.lit.negate ∉ c := hskip e List.mem_cons_self (by simp [hr])
      simp only [hnot, ↓reduceIte]
      exact ih (fun e' he' => hskip e' (List.mem_cons_of_mem e he'))

/-- Exact evaluation of `analyzeConflict` when only the newest propagated entry resolves with `c`
and no older propagated entry appears negated in the resolvent. -/
theorem analyzeConflict_single_prop {M : List (TrailEntry N)} {l : Literal (Fin N)} {lv : ℕ}
    {r c : Clause (Fin N)} (hmem : l.negate ∈ c)
    (hskip : ∀ e ∈ M, e.reason.isSome = true → e.lit.negate ∉ resolveOn c r l.negate) :
    analyzeConflict (⟨l, lv, some r⟩ :: M) c =
      (resolveOn c r l.negate, [resolveOn c r l.negate], r.map Prod.fst ++ c.map Prod.fst) := by
  unfold analyzeConflict analyzeConflictAux
  simp only [hmem, ↓reduceIte]
  exact analyzeConflictAux_eq_of_skip M _ _ _ hskip

end Trail

end Papers.arxiv_2404_03753
