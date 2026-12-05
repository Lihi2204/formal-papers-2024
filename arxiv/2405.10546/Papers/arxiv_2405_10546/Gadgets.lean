module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.Reduce
public import Mathlib.Computability.Primrec.List
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Counter Gadgets and Motion Planning Reachability

This module formalizes the single-player motion-planning-through-gadgets framework and the
counter-gadget models introduced in Section 2 of *You Can't Solve These Super Mario Bros. Levels:
Undecidable Mario Games* (`arXiv:2405.10546`).

## Main definitions

* `REHard`, `REComplete`: Many-one RE-hardness and RE-completeness over `Primcodable` types.
* `Gadget`, `GadgetInst`, `System`, `ReachProblem`, `Reaches`: Infinite-state gadget systems
  and reachability from a start location to a goal location.
* `incDecJZ`, `incJZDec`, `incDecNZPZ`, `incDecNZPZInterval`: The four families of counter
  gadgets from Section 2 (`Inc-Dec-JZ`, `Inc-JZDec`, `Inc-DecNZ-PZ`, and
  `Inc[a,b]-DecNZ[c,d]-PZ`).
* `PlanarLayout`: Orthogonal grid embeddings of `Inc-DecNZ-PZ` gadgets with non-overlapping
  gadget boxes and non-crossing wire polylines (`Theorem 2.4`).

## Main results

* `GadgetReach.rePred_reaches`: Reachability for computable counter gadgets is recursively
  enumerable (`REPred`).
* `PlanarLayout.rePred_reaches`: Planar reachability with `Inc-DecNZ-PZ` gadgets is `REPred`.
-/

public section

namespace Papers.arxiv_2405_10546

/-! ### Computability and RE-completeness -/

/-- A predicate `p : α → Prop` is RE-hard if every recursively enumerable predicate `q` over any
`Primcodable` type `β : Type` many-one reduces to `p`. -/
@[expose] def REHard {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∀ {β : Type} [Primcodable β] (q : β → Prop), REPred q → q ≤₀ p

/-- A predicate `p : α → Prop` is RE-complete if it is recursively enumerable and RE-hard. -/
@[expose] def REComplete {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  REPred p ∧ REHard p

/-- RE-hardness transfers forward along a computable many-one reduction. -/
theorem REHard.of_reducible {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (hp : REHard p) (hred : p ≤₀ q) : REHard q :=
  fun r hr => (hp r hr).trans hred

/-- `REPred` transfers backward along a computable many-one reduction. -/
theorem rePred_of_reducible {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (hred : p ≤₀ q) (hq : REPred q) : REPred p := by
  obtain ⟨f, hf, hiff⟩ := hred
  exact (REPred.comp hq hf).of_eq fun a => (hiff a).symm

/-- Combining `REComplete p` and a two-way reduction (or `p ≤₀ q` + `REPred q`) yields
`REComplete q`. -/
theorem REComplete.of_reducible {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (hp : REComplete p) (hred : p ≤₀ q) (hq : REPred q) :
    REComplete q :=
  ⟨hq, REHard.of_reducible hp.2 hred⟩

/-! ### General Gadget Systems and Reachability -/

/-- A gadget with state set `Q` and location set `L` consists of a transition relation
`(q, a) → (r, b)` (written `G q a b r`). -/
abbrev Gadget (Q L : Type*) := Q → L → L → Q → Prop

/-- An instance of a gadget in a system specifies its initial state and the graph vertex
assigned to each local port. -/
@[ext]
structure GadgetInst (Q L : Type*) where
  /-- Initial state of the gadget instance. -/
  init : Q
  /-- Vertex identifier assigned to each local location `l : L`. -/
  port : L → ℕ

/-- A system of gadgets consists of a list of gadget instances and an undirected connection graph
of edges between vertex identifiers. -/
@[ext]
structure System (Q L : Type*) where
  /-- List of gadget instances in the system. -/
  gadgets : List (GadgetInst Q L)
  /-- Undirected edges in the connection graph. -/
  edges : List (ℕ × ℕ)

/-- A reachability problem instance specifies a gadget system together with start and goal
locations. -/
@[ext]
structure ReachProblem (Q L : Type*) where
  /-- The underlying gadget system. -/
  system : System Q L
  /-- The starting vertex of the agent. -/
  start : ℕ
  /-- The target goal vertex of the agent. -/
  goal : ℕ

/-- Configuration of an agent navigating a gadget system: current gadget states and agent
vertex. -/
@[ext]
structure SysConfig (Q : Type*) where
  /-- Current states of all gadget instances, indexed identically to `system.gadgets`. -/
  states : List Q
  /-- Current vertex of the agent. -/
  loc : ℕ

/-- Initial configuration of a system at a given start vertex. -/
@[expose] def System.initConfig {Q L : Type*} (sys : System Q L) (start : ℕ) : SysConfig Q :=
  ⟨sys.gadgets.map GadgetInst.init, start⟩

/-- Definitional equation for `System.initConfig`. -/
theorem System.initConfig_eq {Q L : Type*} (sys : System Q L) (start : ℕ) :
    sys.initConfig start = ⟨sys.gadgets.map GadgetInst.init, start⟩ := rfl

/-- Single step of the agent in a gadget system: either traverse an edge of the connection graph
in either direction, or traverse one gadget instance according to `G`. -/
inductive SystemStep {Q L : Type*} (G : Gadget Q L) (sys : System Q L) :
    SysConfig Q → SysConfig Q → Prop
  | wireFwd {s : List Q} {u v : ℕ} :
      (u, v) ∈ sys.edges → SystemStep G sys ⟨s, u⟩ ⟨s, v⟩
  | wireBwd {s : List Q} {u v : ℕ} :
      (u, v) ∈ sys.edges → SystemStep G sys ⟨s, v⟩ ⟨s, u⟩
  | gadget {s : List Q} {k : ℕ} {g : GadgetInst Q L} {a b : L} {q r : Q} :
      sys.gadgets[k]? = some g →
      s[k]? = some q →
      G q a b r →
      SystemStep G sys ⟨s, g.port a⟩ ⟨s.set k r, g.port b⟩

/-- Multi-step reachability in a gadget system. -/
@[expose] def SysReaches {Q L : Type*} (G : Gadget Q L) (sys : System Q L) :
    SysConfig Q → SysConfig Q → Prop :=
  Relation.ReflTransGen (SystemStep G sys)

/-- The reachability decision problem for a gadget type `G`: can the agent move from `start` to
`goal` in `prob.system`? -/
@[expose] def GadgetReach {Q L : Type*} (G : Gadget Q L) (prob : ReachProblem Q L) : Prop :=
  ∃ s : List Q, SysReaches G prob.system (prob.system.initConfig prob.start) ⟨s, prob.goal⟩

section PrimcodableInstances

/-- Equivalence between `GadgetInst Q L` and `Q × (Fin k → ℕ)` induced by `eL : L ≃ Fin k`. -/
@[expose] def gadgetInstEquiv {Q L : Type*} {k : ℕ} (eL : L ≃ Fin k) :
    GadgetInst Q L ≃ Q × (Fin k → ℕ) where
  toFun g := (g.init, g.port ∘ eL.symm)
  invFun p := ⟨p.1, p.2 ∘ eL⟩
  left_inv g := by
    ext l
    · rfl
    · simp
  right_inv p := by
    ext i
    · rfl
    · simp

/-- Forward evaluation of `gadgetInstEquiv`. -/
theorem gadgetInstEquiv_apply {Q L : Type*} {k : ℕ} (eL : L ≃ Fin k) (g : GadgetInst Q L) :
    gadgetInstEquiv eL g = (g.init, g.port ∘ eL.symm) := rfl

/-- Inverse evaluation of `gadgetInstEquiv`. -/
theorem gadgetInstEquiv_symm_apply {Q L : Type*} {k : ℕ} (eL : L ≃ Fin k)
    (p : Q × (Fin k → ℕ)) :
    (gadgetInstEquiv eL).symm p = ⟨p.1, p.2 ∘ eL⟩ := rfl

/-- Equivalence between `System Q L` and `List (GadgetInst Q L) × List (ℕ × ℕ)`. -/
@[expose] def systemEquiv {Q L : Type*} :
    System Q L ≃ List (GadgetInst Q L) × List (ℕ × ℕ) where
  toFun s := (s.gadgets, s.edges)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `ReachProblem Q L` and `System Q L × ℕ × ℕ`. -/
@[expose] def reachProblemEquiv {Q L : Type*} :
    ReachProblem Q L ≃ System Q L × ℕ × ℕ where
  toFun p := (p.system, p.start, p.goal)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Derive `Primcodable (GadgetInst Q L)` from an equivalence `L ≃ Fin k`. -/
@[expose, instance_reducible]
def primcodableGadgetInst {Q L : Type*} [Primcodable Q] {k : ℕ} (eL : L ≃ Fin k) :
    Primcodable (GadgetInst Q L) :=
  Primcodable.ofEquiv _ (gadgetInstEquiv eL)

end PrimcodableInstances

/-! ### Counter Gadgets -/

/-- Locations of the `Inc-Dec-JZ` counter gadget (Figure `inc-dec-jz`). -/
inductive IncDecJZLoc : Type
  | incIn | incOut
  | decIn | decOut
  | jzIn | jzOutZero | jzOutNZ
  deriving DecidableEq, Repr

/-- Locations of the `Inc-JZDec` counter gadget (Figure `inc-jzdec`). -/
inductive IncJZDecLoc : Type
  | incIn | incOut
  | jzDecIn | jzDecOutZero | jzDecOutNZ
  deriving DecidableEq, Repr

/-- Locations of the `Inc-DecNZ-PZ` and `Inc[a,b]-DecNZ[c,d]-PZ` counter gadgets
(Figures `inc-decnz-pz`, `incab-decnzcd-pz`). -/
inductive IncDecNZPZLoc : Type
  | incIn | incOut
  | decNZIn | decNZOut
  | pzIn | pzOut
  deriving DecidableEq, Repr

/-- Equivalence between `IncDecJZLoc` and `Fin 7`. -/
@[expose] def incDecJZLocEquiv : IncDecJZLoc ≃ Fin 7 where
  toFun
    | .incIn => 0
    | .incOut => 1
    | .decIn => 2
    | .decOut => 3
    | .jzIn => 4
    | .jzOutZero => 5
    | .jzOutNZ => 6
  invFun i := match i.1 with
    | 0 => .incIn
    | 1 => .incOut
    | 2 => .decIn
    | 3 => .decOut
    | 4 => .jzIn
    | 5 => .jzOutZero
    | _ => .jzOutNZ
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Equivalence between `IncJZDecLoc` and `Fin 5`. -/
@[expose] def incJZDecLocEquiv : IncJZDecLoc ≃ Fin 5 where
  toFun
    | .incIn => 0
    | .incOut => 1
    | .jzDecIn => 2
    | .jzDecOutZero => 3
    | .jzDecOutNZ => 4
  invFun i := match i.1 with
    | 0 => .incIn
    | 1 => .incOut
    | 2 => .jzDecIn
    | 3 => .jzDecOutZero
    | _ => .jzDecOutNZ
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Equivalence between `IncDecNZPZLoc` and `Fin 6`. -/
@[expose] def incDecNZPZLocEquiv : IncDecNZPZLoc ≃ Fin 6 where
  toFun
    | .incIn => 0
    | .incOut => 1
    | .decNZIn => 2
    | .decNZOut => 3
    | .pzIn => 4
    | .pzOut => 5
  invFun i := match i.1 with
    | 0 => .incIn
    | 1 => .incOut
    | 2 => .decNZIn
    | 3 => .decNZOut
    | 4 => .pzIn
    | _ => .pzOut
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Inverse evaluation of `incDecJZLocEquiv`. -/
theorem incDecJZLocEquiv_symm_apply (i : Fin 7) :
    incDecJZLocEquiv.symm i = match i.1 with
      | 0 => .incIn
      | 1 => .incOut
      | 2 => .decIn
      | 3 => .decOut
      | 4 => .jzIn
      | 5 => .jzOutZero
      | _ => .jzOutNZ := rfl

/-- Inverse evaluation of `incJZDecLocEquiv`. -/
theorem incJZDecLocEquiv_symm_apply (i : Fin 5) :
    incJZDecLocEquiv.symm i = match i.1 with
      | 0 => .incIn
      | 1 => .incOut
      | 2 => .jzDecIn
      | 3 => .jzDecOutZero
      | _ => .jzDecOutNZ := rfl

/-- Inverse evaluation of `incDecNZPZLocEquiv`. -/
theorem incDecNZPZLocEquiv_symm_apply (i : Fin 6) :
    incDecNZPZLocEquiv.symm i = match i.1 with
      | 0 => .incIn
      | 1 => .incOut
      | 2 => .decNZIn
      | 3 => .decNZOut
      | 4 => .pzIn
      | _ => .pzOut := rfl

instance instPrimcodableIncDecJZLoc : Primcodable IncDecJZLoc :=
  Primcodable.ofEquiv _ incDecJZLocEquiv

instance instPrimcodableIncJZDecLoc : Primcodable IncJZDecLoc :=
  Primcodable.ofEquiv _ incJZDecLocEquiv

instance instPrimcodableIncDecNZPZLoc : Primcodable IncDecNZPZLoc :=
  Primcodable.ofEquiv _ incDecNZPZLocEquiv

instance instPrimcodableGadgetInstIncDecJZ : Primcodable (GadgetInst ℕ IncDecJZLoc) :=
  primcodableGadgetInst incDecJZLocEquiv

instance instPrimcodableGadgetInstIncJZDec : Primcodable (GadgetInst ℕ IncJZDecLoc) :=
  primcodableGadgetInst incJZDecLocEquiv

instance instPrimcodableGadgetInstIncDecNZPZ : Primcodable (GadgetInst ℕ IncDecNZPZLoc) :=
  primcodableGadgetInst incDecNZPZLocEquiv

instance instPrimcodableSystem {Q L : Type*} [Primcodable (GadgetInst Q L)] :
    Primcodable (System Q L) :=
  Primcodable.ofEquiv _ systemEquiv

instance instPrimcodableReachProblem {Q L : Type*} [Primcodable (GadgetInst Q L)] :
    Primcodable (ReachProblem Q L) :=
  Primcodable.ofEquiv _ reachProblemEquiv

/-- The `Inc-Dec-JZ` counter gadget transition relation. -/
inductive incDecJZ : Gadget ℕ IncDecJZLoc
  | inc (q : ℕ) : incDecJZ q .incIn .incOut (q + 1)
  | dec (q : ℕ) : incDecJZ q .decIn .decOut (q - 1)
  | jzZero : incDecJZ 0 .jzIn .jzOutZero 0
  | jzNZ (q : ℕ) : incDecJZ (q + 1) .jzIn .jzOutNZ (q + 1)

/-- The `Inc-JZDec` counter gadget transition relation. -/
inductive incJZDec : Gadget ℕ IncJZDecLoc
  | inc (q : ℕ) : incJZDec q .incIn .incOut (q + 1)
  | jzZero : incJZDec 0 .jzDecIn .jzDecOutZero 0
  | decNZ (q : ℕ) : incJZDec (q + 1) .jzDecIn .jzDecOutNZ q

/-- The `Inc-DecNZ-PZ` counter gadget transition relation. -/
inductive incDecNZPZ : Gadget ℕ IncDecNZPZLoc
  | inc (q : ℕ) : incDecNZPZ q .incIn .incOut (q + 1)
  | decNZ (q : ℕ) : incDecNZPZ (q + 1) .decNZIn .decNZOut q
  | pz : incDecNZPZ 0 .pzIn .pzOut 0

/-- The generalized `Inc[a,b]-DecNZ[c,d]-PZ` counter gadget transition relation. -/
inductive incDecNZPZInterval (a b c d : ℕ) : Gadget ℕ IncDecNZPZLoc
  | inc (q i : ℕ) (hia : a ≤ i) (hib : i ≤ b) :
      incDecNZPZInterval a b c d q .incIn .incOut (q + i)
  | decNZ (q i : ℕ) (hic : c ≤ i) (hid : i ≤ d) (hiq : i ≤ q) :
      incDecNZPZInterval a b c d q .decNZIn .decNZOut (q - i)
  | pz : incDecNZPZInterval a b c d 0 .pzIn .pzOut 0

/-! ### Decidable Transition Checkers and `REPred` Membership -/

/-- Decidable Boolean checker for `incDecJZ`. -/
@[expose] def incDecJZBool (q : ℕ) (a b : IncDecJZLoc) (r : ℕ) : Bool :=
  match a, b with
  | .incIn, .incOut => decide (r = q + 1)
  | .decIn, .decOut => decide (r = q - 1)
  | .jzIn, .jzOutZero => decide (q = 0 ∧ r = 0)
  | .jzIn, .jzOutNZ => decide (q > 0 ∧ r = q)
  | _, _ => false

/-- Decidable Boolean checker for `incJZDec`. -/
@[expose] def incJZDecBool (q : ℕ) (a b : IncJZDecLoc) (r : ℕ) : Bool :=
  match a, b with
  | .incIn, .incOut => decide (r = q + 1)
  | .jzDecIn, .jzDecOutZero => decide (q = 0 ∧ r = 0)
  | .jzDecIn, .jzDecOutNZ => decide (q > 0 ∧ r + 1 = q)
  | _, _ => false

/-- Decidable Boolean checker for `incDecNZPZ`. -/
@[expose] def incDecNZPZBool (q : ℕ) (a b : IncDecNZPZLoc) (r : ℕ) : Bool :=
  match a, b with
  | .incIn, .incOut => decide (r = q + 1)
  | .decNZIn, .decNZOut => decide (q > 0 ∧ r + 1 = q)
  | .pzIn, .pzOut => decide (q = 0 ∧ r = 0)
  | _, _ => false

/-- Definitional equation for `incDecNZPZBool`. -/
theorem incDecNZPZBool_eq (q : ℕ) (a b : IncDecNZPZLoc) (r : ℕ) :
    incDecNZPZBool q a b r =
      match a, b with
      | .incIn, .incOut => decide (r = q + 1)
      | .decNZIn, .decNZOut => decide (q > 0 ∧ r + 1 = q)
      | .pzIn, .pzOut => decide (q = 0 ∧ r = 0)
      | _, _ => false := by
  cases a <;> cases b <;> rfl

/-- Decidable Boolean checker for `incDecNZPZInterval a b c d`. -/
@[expose] def incDecNZPZIntervalBool (a b c d : ℕ)
    (q : ℕ) (x y : IncDecNZPZLoc) (r : ℕ) : Bool :=
  match x, y with
  | .incIn, .incOut => decide (q + a ≤ r ∧ r ≤ q + b)
  | .decNZIn, .decNZOut => decide (r + c ≤ q ∧ q ≤ r + d)
  | .pzIn, .pzOut => decide (q = 0 ∧ r = 0)
  | _, _ => false

theorem incDecJZBool_iff (q : ℕ) (a b : IncDecJZLoc) (r : ℕ) :
    incDecJZBool q a b r = true ↔ incDecJZ q a b r := by
  cases a <;> cases b <;> simp only [incDecJZBool, decide_eq_true_eq, Bool.false_eq_true] <;>
    try exact ⟨False.elim, fun h => by cases h⟩
  · constructor
    · rintro rfl; exact incDecJZ.inc q
    · rintro ⟨⟩; rfl
  · constructor
    · rintro rfl; exact incDecJZ.dec q
    · rintro ⟨⟩; rfl
  · constructor
    · rintro ⟨rfl, rfl⟩; exact incDecJZ.jzZero
    · rintro ⟨⟩; exact ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨hq, rfl⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      exact incDecJZ.jzNZ m
    · rintro ⟨⟩; exact ⟨Nat.succ_pos _, rfl⟩

theorem incJZDecBool_iff (q : ℕ) (a b : IncJZDecLoc) (r : ℕ) :
    incJZDecBool q a b r = true ↔ incJZDec q a b r := by
  cases a <;> cases b <;> simp only [incJZDecBool, decide_eq_true_eq, Bool.false_eq_true] <;>
    try exact ⟨False.elim, fun h => by cases h⟩
  · constructor
    · rintro rfl; exact incJZDec.inc q
    · rintro ⟨⟩; rfl
  · constructor
    · rintro ⟨rfl, rfl⟩; exact incJZDec.jzZero
    · rintro ⟨⟩; exact ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨_, rfl⟩; exact incJZDec.decNZ r
    · rintro ⟨⟩; exact ⟨Nat.succ_pos _, rfl⟩

theorem incDecNZPZBool_iff (q : ℕ) (a b : IncDecNZPZLoc) (r : ℕ) :
    incDecNZPZBool q a b r = true ↔ incDecNZPZ q a b r := by
  cases a <;> cases b <;> simp only [incDecNZPZBool, decide_eq_true_eq, Bool.false_eq_true] <;>
    try exact ⟨False.elim, fun h => by cases h⟩
  · constructor
    · rintro rfl; exact incDecNZPZ.inc q
    · rintro ⟨⟩; rfl
  · constructor
    · rintro ⟨_, rfl⟩; exact incDecNZPZ.decNZ r
    · rintro ⟨⟩; exact ⟨Nat.succ_pos _, rfl⟩
  · constructor
    · rintro ⟨rfl, rfl⟩; exact incDecNZPZ.pz
    · rintro ⟨⟩; exact ⟨rfl, rfl⟩

theorem incDecNZPZIntervalBool_iff (a b c d q : ℕ) (x y : IncDecNZPZLoc) (r : ℕ) :
    incDecNZPZIntervalBool a b c d q x y r = true ↔
      incDecNZPZInterval a b c d q x y r := by
  cases x <;> cases y <;>
    simp only [incDecNZPZIntervalBool, decide_eq_true_eq, Bool.false_eq_true] <;>
    try exact ⟨False.elim, fun h => by cases h⟩
  · constructor
    · rintro ⟨h1, h2⟩
      have hi : r = q + (r - q) := by omega
      rw [hi]
      exact incDecNZPZInterval.inc q (r - q) (by omega) (by omega)
    · rintro ⟨_, i, hia, hib⟩; omega
  · constructor
    · rintro ⟨h1, h2⟩
      have hr : r = q - (q - r) := by omega
      rw [hr]
      exact incDecNZPZInterval.decNZ q (q - r) (by omega) (by omega) (by omega)
    · rintro ⟨_, i, hic, hid, hiq⟩; omega
  · constructor
    · rintro ⟨rfl, rfl⟩; exact incDecNZPZInterval.pz
    · rintro ⟨⟩; exact ⟨rfl, rfl⟩

/-- Concrete trace step for verifying gadget reachability witnesses. -/
inductive GadgetTraceStep (Q L : Type*) : Type _
  | wireFwd (edgeIdx : ℕ)
  | wireBwd (edgeIdx : ℕ)
  | gadget (gadIdx : ℕ) (a b : L) (nextQ : Q)
  deriving DecidableEq

/-- Equivalence between `GadgetTraceStep Q L` and its sum/product representation. -/
@[expose] def gadgetTraceStepEquiv {Q L : Type*} :
    GadgetTraceStep Q L ≃ ℕ ⊕ ℕ ⊕ (ℕ × L × L × Q) where
  toFun
    | .wireFwd i => .inl i
    | .wireBwd i => .inr (.inl i)
    | .gadget k a b r => .inr (.inr (k, a, b, r))
  invFun
    | .inl i => .wireFwd i
    | .inr (.inl i) => .wireBwd i
    | .inr (.inr (k, a, b, r)) => .gadget k a b r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | i | ⟨k, a, b, r⟩ <;> rfl

instance instPrimcodableGadgetTraceStep {Q L : Type*} [Primcodable Q] [Primcodable L] :
    Primcodable (GadgetTraceStep Q L) :=
  Primcodable.ofEquiv _ gadgetTraceStepEquiv

/-- Execute one trace step in a gadget system, returning `none` if invalid. -/
@[expose] def execStepBool {Q L : Type*}
    (gBool : Q → L → L → Q → Bool) (sys : System Q L)
    (cfg : SysConfig Q) (st : GadgetTraceStep Q L) : Option (SysConfig Q) :=
  match st with
  | .wireFwd idx =>
      match sys.edges[idx]? with
      | some (u, v) => if cfg.loc = u then some ⟨cfg.states, v⟩ else none
      | none => none
  | .wireBwd idx =>
      match sys.edges[idx]? with
      | some (u, v) => if cfg.loc = v then some ⟨cfg.states, u⟩ else none
      | none => none
  | .gadget k a b r =>
      match sys.gadgets[k]?, cfg.states[k]? with
      | some g, some q =>
          if cfg.loc = g.port a ∧ gBool q a b r then
            some ⟨cfg.states.set k r, g.port b⟩
          else none
      | _, _ => none

/-- Check whether a finite trace moves from `prob.start` to `prob.goal`. -/
@[expose] def validTraceBool {Q L : Type*}
    (gBool : Q → L → L → Q → Bool) (prob : ReachProblem Q L)
    (trace : List (GadgetTraceStep Q L)) : Bool :=
  let finCfg := trace.foldlM (execStepBool gBool prob.system) (prob.system.initConfig prob.start)
  match finCfg with
  | some cfg => decide (cfg.loc = prob.goal)
  | none => false

private theorem execStepBool_sound {Q L : Type*}
    (G : Gadget Q L) (gBool : Q → L → L → Q → Bool)
    (hg : ∀ q a b r, gBool q a b r = true ↔ G q a b r)
    (sys : System Q L) (cfg cfg' : SysConfig Q) (st : GadgetTraceStep Q L)
    (h : execStepBool gBool sys cfg st = some cfg') : SystemStep G sys cfg cfg' := by
  cases st with
  | wireFwd idx =>
    simp only [execStepBool] at h
    cases he : sys.edges[idx]? with
    | none => simp [he] at h
    | some e =>
      rcases e with ⟨u, v⟩
      simp only [he] at h
      split_ifs at h with hu
      cases h
      rcases cfg with ⟨s, loc⟩
      subst hu
      exact SystemStep.wireFwd (List.mem_of_getElem? he)
  | wireBwd idx =>
    simp only [execStepBool] at h
    cases he : sys.edges[idx]? with
    | none => simp [he] at h
    | some e =>
      rcases e with ⟨u, v⟩
      simp only [he] at h
      split_ifs at h with hv
      cases h
      rcases cfg with ⟨s, loc⟩
      subst hv
      exact SystemStep.wireBwd (List.mem_of_getElem? he)
  | gadget k a b r =>
    simp only [execStepBool] at h
    cases hgq : sys.gadgets[k]? with
    | none => simp [hgq] at h
    | some g =>
      cases hsq : cfg.states[k]? with
      | none => simp [hgq, hsq] at h
      | some q =>
        simp only [hgq, hsq] at h
        split_ifs at h with hcond
        cases h
        rcases cfg with ⟨s, loc⟩
        dsimp at hcond hsq
        rw [hcond.1]
        exact SystemStep.gadget hgq hsq ((hg q a b r).1 hcond.2)

theorem validTraceBool_iff_reaches {Q L : Type*}
    (G : Gadget Q L) (gBool : Q → L → L → Q → Bool)
    (hg : ∀ q a b r, gBool q a b r = true ↔ G q a b r)
    (prob : ReachProblem Q L) :
    (∃ trace : List (GadgetTraceStep Q L), validTraceBool gBool prob trace = true) ↔
      GadgetReach G prob := by
  constructor
  · rintro ⟨trace, htr⟩
    simp only [validTraceBool] at htr
    have aux : ∀ (c0 : SysConfig Q) (tr : List (GadgetTraceStep Q L)) (c1 : SysConfig Q),
        tr.foldlM (execStepBool gBool prob.system) c0 = some c1 →
        SysReaches G prob.system c0 c1 := by
      intro c0 tr
      induction tr generalizing c0 with
      | nil =>
        intro c1 h
        simp only [List.foldlM_nil, pure, Option.some.injEq] at h
        rw [h]
        exact Relation.ReflTransGen.refl
      | cons step rest ih =>
        intro c1 h
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
        obtain ⟨cmid, h1, h2⟩ := h
        exact Relation.ReflTransGen.head
          (execStepBool_sound G gBool hg prob.system c0 cmid step h1)
          (ih cmid c1 h2)
    cases hfold : trace.foldlM (execStepBool gBool prob.system)
        (prob.system.initConfig prob.start) with
    | none => simp [hfold] at htr
    | some cfg =>
      rw [hfold] at htr
      simp only [decide_eq_true_eq] at htr
      refine ⟨cfg.states, ?_⟩
      have hreach := aux _ trace cfg hfold
      rcases cfg with ⟨s, loc⟩
      dsimp at htr
      subst htr
      exact hreach
  · rintro ⟨s, hreach⟩
    have htr : ∀ c0 c1 : SysConfig Q, SysReaches G prob.system c0 c1 →
        ∃ tr : List (GadgetTraceStep Q L),
          tr.foldlM (execStepBool gBool prob.system) c0 = some c1 := by
      intro c0 c1 hr
      induction hr with
      | refl => exact ⟨[], rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨tr, htr⟩ := ih
        have hstep : ∃ st, execStepBool gBool prob.system b st = some c := by
          cases hbc with
          | @wireFwd _ u v hmem =>
            obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem
            refine ⟨.wireFwd i, ?_⟩
            simp [execStepBool, List.getElem?_eq_getElem hi, hei]
          | @wireBwd _ u v hmem =>
            obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem
            refine ⟨.wireBwd i, ?_⟩
            simp [execStepBool, List.getElem?_eq_getElem hi, hei]
          | @gadget s k g a b q r hgk hsk hG =>
            refine ⟨.gadget k a b r, ?_⟩
            simp [execStepBool, hgk, hsk, (hg q a b r).2 hG]
        obtain ⟨st, hst⟩ := hstep
        refine ⟨tr ++ [st], ?_⟩
        simp [List.foldlM_append, htr, hst]
    obtain ⟨tr, htr'⟩ := htr _ _ hreach
    exact ⟨tr, by simp [validTraceBool, htr']⟩

/-- Reachability for any gadget type with a computable step checker `gBool` is `REPred`. -/
theorem rePred_gadgetReach_of_computable {Q L : Type}
    [Primcodable Q] [Primcodable L] [Primcodable (GadgetInst Q L)]
    (G : Gadget Q L) (gBool : Q → L → L → Q → Bool)
    (hg : ∀ q a b r, gBool q a b r = true ↔ G q a b r)
    (hcomp : Computable fun p : ReachProblem Q L × List (GadgetTraceStep Q L) =>
      validTraceBool gBool p.1 p.2) :
    REPred (GadgetReach G) := by
  refine (ComputablePred.rePred_exists (p := fun prob tr => validTraceBool gBool prob tr = true)
    ?_).of_eq fun prob => validTraceBool_iff_reaches G gBool hg prob
  exact ComputablePred.computable_iff.2 ⟨fun p => validTraceBool gBool p.1 p.2, hcomp, rfl⟩

/-! ### Planar Systems of `Inc-DecNZ-PZ` Gadgets (Theorem 2.4) -/

/-- A planar orientation/position of a `6 × 6` box for an `Inc-DecNZ-PZ` gadget on `ℕ × ℕ`.
The box occupies `[x, x + 5] × [y, y + 5]` with six distinct boundary ports whose internal
tunnels are non-crossing: `Inc` from `(x, y + 2) → (x, y + 4)`, `PZ` from
`(x + 2, y + 5) → (x + 2, y)`, and `DecNZ` from `(x + 5, y + 4) → (x + 5, y + 2)`. -/
@[ext]
structure PlanarBox where
  /-- Left x-coordinate of the `6 × 6` box. -/
  x : ℕ
  /-- Bottom y-coordinate of the `6 × 6` box. -/
  y : ℕ
  /-- Initial counter state of the gadget. -/
  init : ℕ
  deriving DecidableEq

/-- A planar system of `Inc-DecNZ-PZ` gadgets embedded on `ℕ × ℕ`, consisting of pairwise
disjoint `6 × 6` gadget boxes and pairwise non-crossing orthogonal wire polylines outside box
interiors, together with start and goal grid points. -/
@[ext]
structure PlanarLayout where
  /-- Embedded gadget boxes. -/
  boxes : List PlanarBox
  /-- Orthogonal grid polylines representing undirected wires. -/
  wires : List (List (ℕ × ℕ))
  /-- Starting grid coordinate of the agent. -/
  startPt : ℕ × ℕ
  /-- Goal grid coordinate of the agent. -/
  goalPt : ℕ × ℕ
  deriving DecidableEq

/-- Equivalence between `PlanarBox` and `ℕ × ℕ × ℕ`. -/
@[expose] def planarBoxEquiv : PlanarBox ≃ ℕ × ℕ × ℕ where
  toFun b := (b.x, b.y, b.init)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `PlanarLayout` and its tuple representation. -/
@[expose] def planarLayoutEquiv :
    PlanarLayout ≃ List PlanarBox × List (List (ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ) where
  toFun p := (p.boxes, p.wires, p.startPt, p.goalPt)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodablePlanarBox : Primcodable PlanarBox :=
  Primcodable.ofEquiv _ planarBoxEquiv

instance instPrimcodablePlanarLayout : Primcodable PlanarLayout :=
  Primcodable.ofEquiv _ planarLayoutEquiv

/-- Boundary grid coordinates of the six ports of a `PlanarBox`. -/
@[expose] def PlanarBox.portPt (b : PlanarBox) : IncDecNZPZLoc → ℕ × ℕ
  | .incIn => (b.x, b.y + 2)
  | .incOut => (b.x, b.y + 4)
  | .pzIn => (b.x + 2, b.y + 5)
  | .pzOut => (b.x + 2, b.y)
  | .decNZIn => (b.x + 5, b.y + 4)
  | .decNZOut => (b.x + 5, b.y + 2)

/-- Interior grid points strictly inside `[x, x + 5] × [y, y + 5]`, plus non-port boundary
points, which no wire may traverse. -/
@[expose] def PlanarBox.containsBlocked (b : PlanarBox) (p : ℕ × ℕ) : Bool :=
  decide (b.x ≤ p.1 ∧ p.1 ≤ b.x + 5 ∧ b.y ≤ p.2 ∧ p.2 ≤ b.y + 5) &&
    !(decide (p = b.portPt .incIn ∨ p = b.portPt .incOut ∨ p = b.portPt .pzIn ∨
      p = b.portPt .pzOut ∨ p = b.portPt .decNZIn ∨ p = b.portPt .decNZOut))

/-- Two `PlanarBox`es are disjoint if their closed `[x, x + 5] × [y, y + 5]` squares do not
overlap. -/
@[expose] def PlanarBox.disjoint (b₁ b₂ : PlanarBox) : Bool :=
  decide (b₁.x + 5 < b₂.x ∨ b₂.x + 5 < b₁.x ∨ b₁.y + 5 < b₂.y ∨ b₂.y + 5 < b₁.y)

/-- Orthogonal step condition between adjacent grid points `(a, b)`. -/
@[expose] def gridAdj (a b : ℕ × ℕ) : Bool :=
  decide ((a.1 + 1 = b.1 ∧ a.2 = b.2) ∨ (b.1 + 1 = a.1 ∧ a.2 = b.2) ∨
    (a.1 = b.1 ∧ a.2 + 1 = b.2) ∨ (a.1 = b.1 ∧ b.2 + 1 = a.2))

/-- Check that a polyline has at least two points, every consecutive pair is orthogonally adjacent,
and no point is blocked by any box. -/
@[expose] def validWire (boxes : List PlanarBox) (w : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ w.length) &&
    ((List.range (w.length - 1)).all fun i =>
      match w[i]?, w[i + 1]? with
      | some a, some b => gridAdj a b
      | _, _ => false) &&
    (w.all fun pt => boxes.all fun box => !box.containsBlocked pt)

/-- Interior vertices of a wire polyline (excluding its two endpoints). -/
@[expose] def wireInterior (w : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (w.drop 1).take (w.length - 2)

/-- Pairwise disjointness check across a list of `PlanarBox`es. -/
@[expose] def allBoxPairs : List PlanarBox → Bool
  | [] => true
  | b :: bs => bs.all (b.disjoint) && allBoxPairs bs

/-- Pairwise non-crossing check across a list of wire polylines (no wire's interior intersects
another wire's points). -/
@[expose] def allWirePairs : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | w :: ws =>
      ws.all (fun w' =>
        (wireInterior w).all (fun p => !(w'.any fun q => decide (p = q))) &&
        (wireInterior w').all (fun p => !(w.any fun q => decide (p = q)))) &&
      allWirePairs ws

/-- Check pairwise disjointness of all `boxes`, validity and non-crossing of all `wires`, and
that `startPt` and `goalPt` do not lie inside blocked points of any box. -/
@[expose] def PlanarLayout.isValid (L : PlanarLayout) : Bool :=
  let startFree := L.boxes.all fun box => !box.containsBlocked L.startPt
  let goalFree := L.boxes.all fun box => !box.containsBlocked L.goalPt
  allBoxPairs L.boxes && L.wires.all (validWire L.boxes) &&
    allWirePairs L.wires && startFree && goalFree

/-- Enumerate grid points referenced by a `PlanarLayout` to assign vertex IDs. -/
@[expose] def PlanarLayout.points (L : PlanarLayout) : List (ℕ × ℕ) :=
  let boxPts := L.boxes.flatMap fun b =>
    [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
      b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut]
  let wirePts := L.wires.flatMap fun w =>
    match w.head?, w[w.length - 1]? with
    | some a, some b => [a, b]
    | _, _ => []
  L.startPt :: L.goalPt :: boxPts ++ wirePts

/-- Assign a deterministic `ℕ` vertex ID to a grid point in a `PlanarLayout`. -/
@[expose] def PlanarLayout.ptId (L : PlanarLayout) (p : ℕ × ℕ) : ℕ :=
  L.points.idxOf p

/-- Convert a `PlanarLayout` into the induced `ReachProblem ℕ IncDecNZPZLoc`. -/
@[expose] def PlanarLayout.toReachProblem (L : PlanarLayout) : ReachProblem ℕ IncDecNZPZLoc where
  system :=
    { gadgets := L.boxes.map fun b => ⟨b.init, fun loc => L.ptId (b.portPt loc)⟩
      edges := L.wires.flatMap fun w =>
        match w.head?, w[w.length - 1]? with
        | some a, some b => [(L.ptId a, L.ptId b)]
        | _, _ => [] }
  start := L.ptId L.startPt
  goal := L.ptId L.goalPt

/-- Planar reachability decision problem for `Inc-DecNZ-PZ` gadgets: the layout must be valid
(disjoint gadget boxes and non-crossing wires) and `startPt` must reach `goalPt`. -/
@[expose] def PlanarIncDecNZPZReach (L : PlanarLayout) : Prop :=
  L.isValid = true ∧ GadgetReach incDecNZPZ L.toReachProblem

/-- Definitional equation for `PlanarBox.portPt`. -/
theorem PlanarBox.portPt_eq (b : PlanarBox) (loc : IncDecNZPZLoc) :
    b.portPt loc = match loc with
      | .incIn => (b.x, b.y + 2)
      | .incOut => (b.x, b.y + 4)
      | .pzIn => (b.x + 2, b.y + 5)
      | .pzOut => (b.x + 2, b.y)
      | .decNZIn => (b.x + 5, b.y + 4)
      | .decNZOut => (b.x + 5, b.y + 2) := by
  cases loc <;> rfl

/-- Port coordinate of `PlanarBox.portPt .incIn`. -/
theorem PlanarBox.portPt_incIn (b : PlanarBox) : b.portPt .incIn = (b.x, b.y + 2) := rfl
/-- Port coordinate of `PlanarBox.portPt .incOut`. -/
theorem PlanarBox.portPt_incOut (b : PlanarBox) : b.portPt .incOut = (b.x, b.y + 4) := rfl
/-- Port coordinate of `PlanarBox.portPt .pzIn`. -/
theorem PlanarBox.portPt_pzIn (b : PlanarBox) : b.portPt .pzIn = (b.x + 2, b.y + 5) := rfl
/-- Port coordinate of `PlanarBox.portPt .pzOut`. -/
theorem PlanarBox.portPt_pzOut (b : PlanarBox) : b.portPt .pzOut = (b.x + 2, b.y) := rfl
/-- Port coordinate of `PlanarBox.portPt .decNZIn`. -/
theorem PlanarBox.portPt_decNZIn (b : PlanarBox) : b.portPt .decNZIn = (b.x + 5, b.y + 4) := rfl
/-- Port coordinate of `PlanarBox.portPt .decNZOut`. -/
theorem PlanarBox.portPt_decNZOut (b : PlanarBox) : b.portPt .decNZOut = (b.x + 5, b.y + 2) := rfl

/-- Definitional equation for `PlanarBox.containsBlocked`. -/
theorem PlanarBox.containsBlocked_eq (b : PlanarBox) (p : ℕ × ℕ) :
    b.containsBlocked p =
      (decide (b.x ≤ p.1 ∧ p.1 ≤ b.x + 5 ∧ b.y ≤ p.2 ∧ p.2 ≤ b.y + 5) &&
        !(decide (p = b.portPt .incIn ∨ p = b.portPt .incOut ∨ p = b.portPt .pzIn ∨
          p = b.portPt .pzOut ∨ p = b.portPt .decNZIn ∨ p = b.portPt .decNZOut))) := rfl

/-- Definitional equation for `PlanarBox.disjoint`. -/
theorem PlanarBox.disjoint_eq (b₁ b₂ : PlanarBox) :
    b₁.disjoint b₂ =
      decide (b₁.x + 5 < b₂.x ∨ b₂.x + 5 < b₁.x ∨ b₁.y + 5 < b₂.y ∨ b₂.y + 5 < b₁.y) := rfl

/-- Definitional equation for `gridAdj`. -/
theorem gridAdj_eq (a b : ℕ × ℕ) :
    gridAdj a b =
      decide ((a.1 + 1 = b.1 ∧ a.2 = b.2) ∨ (b.1 + 1 = a.1 ∧ a.2 = b.2) ∨
        (a.1 = b.1 ∧ a.2 + 1 = b.2) ∨ (a.1 = b.1 ∧ b.2 + 1 = a.2)) := rfl

/-- Definitional equation for `validWire`. -/
theorem validWire_eq (boxes : List PlanarBox) (w : List (ℕ × ℕ)) :
    validWire boxes w =
      (decide (2 ≤ w.length) &&
        ((List.range (w.length - 1)).all fun i =>
          match w[i]?, w[i + 1]? with
          | some a, some b => gridAdj a b
          | _, _ => false) &&
        (w.all fun pt => boxes.all fun box => !box.containsBlocked pt)) := rfl

/-- Definitional equation for `wireInterior`. -/
theorem wireInterior_eq (w : List (ℕ × ℕ)) :
    wireInterior w = (w.drop 1).take (w.length - 2) := rfl

/-- Base equation for `allBoxPairs`. -/
theorem allBoxPairs_nil : allBoxPairs [] = true := rfl

/-- Step equation for `allBoxPairs`. -/
theorem allBoxPairs_cons (b : PlanarBox) (bs : List PlanarBox) :
    allBoxPairs (b :: bs) = (bs.all (b.disjoint) && allBoxPairs bs) := rfl

/-- Base equation for `allWirePairs`. -/
theorem allWirePairs_nil : allWirePairs [] = true := rfl

/-- Step equation for `allWirePairs`. -/
theorem allWirePairs_cons (w : List (ℕ × ℕ)) (ws : List (List (ℕ × ℕ))) :
    allWirePairs (w :: ws) =
      (ws.all (fun w' =>
        (wireInterior w).all (fun p => !(w'.any fun q => decide (p = q))) &&
        (wireInterior w').all (fun p => !(w.any fun q => decide (p = q)))) &&
      allWirePairs ws) := rfl

/-- Definitional equation for `PlanarLayout.isValid`. -/
theorem PlanarLayout.isValid_eq (L : PlanarLayout) :
    L.isValid =
      (allBoxPairs L.boxes && L.wires.all (validWire L.boxes) &&
        allWirePairs L.wires &&
        (L.boxes.all fun box => !box.containsBlocked L.startPt) &&
        (L.boxes.all fun box => !box.containsBlocked L.goalPt)) := rfl

/-- Definitional equation for `PlanarLayout.points`. -/
theorem PlanarLayout.points_eq (L : PlanarLayout) :
    L.points =
      L.startPt :: L.goalPt ::
        (L.boxes.flatMap fun b =>
          [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
            b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut]) ++
        (L.wires.flatMap fun w =>
          match w.head?, w[w.length - 1]? with
          | some a, some b => [a, b]
          | _, _ => []) := rfl

/-- Definitional equation for `PlanarLayout.ptId`. -/
theorem PlanarLayout.ptId_eq (L : PlanarLayout) (p : ℕ × ℕ) :
    L.ptId p = L.points.idxOf p := rfl

/-- Definitional equation for `PlanarLayout.toReachProblem`. -/
theorem PlanarLayout.toReachProblem_eq (L : PlanarLayout) :
    L.toReachProblem =
      { system :=
          { gadgets := L.boxes.map fun b => ⟨b.init, fun loc => L.ptId (b.portPt loc)⟩
            edges := L.wires.flatMap fun w =>
              match w.head?, w[w.length - 1]? with
              | some a, some b => [(L.ptId a, L.ptId b)]
              | _, _ => [] }
        start := L.ptId L.startPt
        goal := L.ptId L.goalPt } := rfl

/-- Definitional equation for `PlanarIncDecNZPZReach`. -/
theorem PlanarIncDecNZPZReach_eq (L : PlanarLayout) :
    PlanarIncDecNZPZReach L = (L.isValid = true ∧ GadgetReach incDecNZPZ L.toReachProblem) := rfl

/-! ### `REPred` Proofs for Counter Gadgets and Planar Layouts -/

section REPredProofs

private def sysConfigNatEquiv : SysConfig ℕ ≃ List ℕ × ℕ where
  toFun c := (c.states, c.loc)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instPrimcodableSysConfigNat : Primcodable (SysConfig ℕ) :=
  Primcodable.ofEquiv _ sysConfigNatEquiv

private theorem foldlM_option_eq_foldl {α β : Type*} (f : α → β → Option α) (a : α) (l : List β) :
    l.foldlM f a = l.foldl (fun acc x => acc.bind (fun s => f s x)) (some a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons, List.foldl_cons, Option.bind_some]
    cases h : f a x with
    | none =>
      have aux : ∀ l' : List β, l'.foldl (fun acc y => acc.bind fun s => f s y) none = none := by
        intro l'; induction l' with
        | nil => rfl
        | cons _ _ ih' => simpa using ih'
      rw [aux]
      rfl
    | some a' => exact ih a'

private theorem primrec_execStep_wireFwd {L : Type} [Primcodable L]
    [Primcodable (GadgetInst ℕ L)]
    (hedges : Primrec fun sys : System ℕ L => sys.edges)
    (hcfg_states : Primrec fun c : SysConfig ℕ => c.states)
    (hcfg_loc : Primrec fun c : SysConfig ℕ => c.loc)
    (hcfg_mk : Primrec₂ (SysConfig.mk : List ℕ → ℕ → SysConfig ℕ)) :
    Primrec₂ fun (q : System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) (idx : ℕ) =>
      Option.casesOn (motive := fun _ => Option (SysConfig ℕ)) q.1.edges[idx]? none fun uv =>
        if q.2.1.loc = uv.1 then some (⟨q.2.1.states, uv.2⟩ : SysConfig ℕ) else none := by
  have he : Primrec fun p : (System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × ℕ =>
      p.1.1.edges[p.2]? :=
    Primrec.list_getElem?.comp (hedges.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hbranch : Primrec₂ fun (p : (System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × ℕ)
      (uv : ℕ × ℕ) =>
      if p.1.2.1.loc = uv.1 then some (⟨p.1.2.1.states, uv.2⟩ : SysConfig ℕ) else none := by
    have hl : PrimrecPred
        fun x : ((System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × ℕ) × (ℕ × ℕ) =>
          x.1.1.2.1.loc = x.2.1 :=
      Primrec.eq.comp
        (hcfg_loc.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.fst.comp Primrec.snd)
    have ht : Primrec
        fun x : ((System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × ℕ) × (ℕ × ℕ) =>
          some (⟨x.1.1.2.1.states, x.2.2⟩ : SysConfig ℕ) :=
      Primrec.option_some.comp (hcfg_mk.comp
        (hcfg_states.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.snd))
    exact (Primrec.ite hl ht (Primrec.const (none : Option (SysConfig ℕ)))).to₂
  exact (Primrec.option_casesOn he (Primrec.const (none : Option (SysConfig ℕ))) hbranch).to₂

private theorem primrec_execStep_wireBwd {L : Type} [Primcodable L]
    [Primcodable (GadgetInst ℕ L)]
    (hedges : Primrec fun sys : System ℕ L => sys.edges)
    (hcfg_states : Primrec fun c : SysConfig ℕ => c.states)
    (hcfg_loc : Primrec fun c : SysConfig ℕ => c.loc)
    (hcfg_mk : Primrec₂ (SysConfig.mk : List ℕ → ℕ → SysConfig ℕ)) :
    Primrec₂ fun (q : System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) (idx : ℕ) =>
      Option.casesOn (motive := fun _ => Option (SysConfig ℕ)) q.1.edges[idx]? none fun uv =>
        if q.2.1.loc = uv.2 then some (⟨q.2.1.states, uv.1⟩ : SysConfig ℕ) else none := by
  have he : Primrec fun p : (System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × ℕ =>
      p.1.1.edges[p.2]? :=
    Primrec.list_getElem?.comp (hedges.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hbranch : Primrec₂ fun (p : (System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × ℕ)
      (uv : ℕ × ℕ) =>
      if p.1.2.1.loc = uv.2 then some (⟨p.1.2.1.states, uv.1⟩ : SysConfig ℕ) else none := by
    have hl : PrimrecPred
        fun x : ((System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × ℕ) × (ℕ × ℕ) =>
          x.1.1.2.1.loc = x.2.2 :=
      Primrec.eq.comp
        (hcfg_loc.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.snd)
    have ht : Primrec
        fun x : ((System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × ℕ) × (ℕ × ℕ) =>
          some (⟨x.1.1.2.1.states, x.2.1⟩ : SysConfig ℕ) :=
      Primrec.option_some.comp (hcfg_mk.comp
        (hcfg_states.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.fst.comp Primrec.snd))
    exact (Primrec.ite hl ht (Primrec.const (none : Option (SysConfig ℕ)))).to₂
  exact (Primrec.option_casesOn he (Primrec.const (none : Option (SysConfig ℕ))) hbranch).to₂

private theorem primrec_execStep_gadget {L : Type} [Primcodable L]
    [Primcodable (GadgetInst ℕ L)]
    (hgads : Primrec fun sys : System ℕ L => sys.gadgets)
    (hport_g : Primrec₂ fun (g : GadgetInst ℕ L) (l : L) => g.port l)
    (hcfg_states : Primrec fun c : SysConfig ℕ => c.states)
    (hcfg_loc : Primrec fun c : SysConfig ℕ => c.loc)
    (hcfg_mk : Primrec₂ (SysConfig.mk : List ℕ → ℕ → SysConfig ℕ))
    (gBool : ℕ → L → L → ℕ → Bool)
    (hgBool : Primrec fun x : ℕ × L × L × ℕ => gBool x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Primrec₂ fun (q : System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L)
        (y : ℕ × L × L × ℕ) =>
      Option.casesOn (motive := fun _ => Option (SysConfig ℕ)) q.1.gadgets[y.1]? none fun gd =>
        Option.casesOn (motive := fun _ => Option (SysConfig ℕ)) q.2.1.states[y.1]? none
          fun qst =>
            if q.2.1.loc = gd.port y.2.1 ∧ gBool qst y.2.1 y.2.2.1 y.2.2.2 then
              some (⟨q.2.1.states.set y.1 y.2.2.2, gd.port y.2.2.1⟩ : SysConfig ℕ)
            else none := by
  have hgd : Primrec fun x : (System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) ×
        (ℕ × L × L × ℕ) => x.1.1.gadgets[x.2.1]? :=
    Primrec.list_getElem?.comp (hgads.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)
  have hgd_branch : Primrec₂ fun (p : (System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) ×
        (ℕ × L × L × ℕ)) (gd : GadgetInst ℕ L) =>
      Option.casesOn (motive := fun _ => Option (SysConfig ℕ)) p.1.2.1.states[p.2.1]? none
        fun qst =>
          if p.1.2.1.loc = gd.port p.2.2.1 ∧ gBool qst p.2.2.1 p.2.2.2.1 p.2.2.2.2 then
            some (⟨p.1.2.1.states.set p.2.1 p.2.2.2.2, gd.port p.2.2.2.1⟩ : SysConfig ℕ)
          else none := by
    have hqst : Primrec fun x : ((System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) ×
        (ℕ × L × L × ℕ)) × GadgetInst ℕ L =>
        x.1.1.2.1.states[x.1.2.1]? :=
      Primrec.list_getElem?.comp
        (hcfg_states.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hqst_branch : Primrec₂ fun (x : ((System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) ×
          (ℕ × L × L × ℕ)) × GadgetInst ℕ L) (qst : ℕ) =>
        if x.1.1.2.1.loc = x.2.port x.1.2.2.1 ∧
            gBool qst x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 then
          some (⟨x.1.1.2.1.states.set x.1.2.1 x.1.2.2.2.2,
            x.2.port x.1.2.2.2.1⟩ : SysConfig ℕ)
        else none := by
      have hproj : Primrec fun x : ((System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) ×
          (ℕ × L × L × ℕ)) × GadgetInst ℕ L =>
          (x.1.1.2.1, x.1.2, x.2) :=
        Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
      have step : Primrec₂ fun (z : SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L)
          (qst : ℕ) =>
          if z.1.loc = z.2.2.port z.2.1.2.1 ∧ gBool qst z.2.1.2.1 z.2.1.2.2.1 z.2.1.2.2.2 then
            some (⟨z.1.states.set z.2.1.1 z.2.1.2.2.2, z.2.2.port z.2.1.2.2.1⟩ : SysConfig ℕ)
          else none := by
        have hzs : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.1.states :=
          hcfg_states.comp (Primrec.fst.comp Primrec.fst)
        have hzl : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.1.loc :=
          hcfg_loc.comp (Primrec.fst.comp Primrec.fst)
        have hzk : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.2.1.1 :=
          Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        have hza : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.2.1.2.1 :=
          Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        have hzb : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.2.1.2.2.1 :=
          Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        have hzr : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.2.1.2.2.2 :=
          Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        have hzgd : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.2.2 :=
          Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
        have hl : PrimrecPred fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.1.loc = p.1.2.2.port p.1.2.1.2.1 :=
          Primrec.eq.comp hzl (Primrec₂.comp hport_g hzgd hza)
        have hgb : PrimrecPred fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            gBool p.2 p.1.2.1.2.1 p.1.2.1.2.2.1 p.1.2.1.2.2.2 = true :=
          Primrec.eq.comp
            (hgBool.comp (Primrec.pair Primrec.snd
              (Primrec.pair hza (Primrec.pair hzb hzr))))
            (Primrec.const true)
        have hcond := hl.and hgb
        have hnewSt : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.1.states.set p.1.2.1.1 p.1.2.1.2.2.2 :=
          Primrec₂.comp Primrec.list_set hzs (Primrec.pair hzk hzr)
        have hnewLoc : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            p.1.2.2.port p.1.2.1.2.2.1 :=
          Primrec₂.comp hport_g hzgd hzb
        have ht : Primrec fun p : (SysConfig ℕ × (ℕ × L × L × ℕ) × GadgetInst ℕ L) × ℕ =>
            some (⟨p.1.1.states.set p.1.2.1.1 p.1.2.1.2.2.2,
              p.1.2.2.port p.1.2.1.2.2.1⟩ : SysConfig ℕ) :=
          Primrec.option_some.comp (Primrec₂.comp hcfg_mk hnewSt hnewLoc)
        exact (Primrec.ite hcond ht (Primrec.const (none : Option (SysConfig ℕ)))).to₂
      exact (Primrec₂.comp step (hproj.comp Primrec.fst) Primrec.snd).to₂
    exact (Primrec.option_casesOn hqst
      (Primrec.const (none : Option (SysConfig ℕ))) hqst_branch).to₂
  exact (Primrec.option_casesOn hgd
    (Primrec.const (none : Option (SysConfig ℕ))) hgd_branch).to₂

theorem primrec_validTraceBool_aux {L : Type} [Primcodable L]
    [Primcodable (GadgetInst ℕ L)] {k : ℕ} (eL : L ≃ Fin k)
    (heL : Primrec eL) (hgi : Primrec (gadgetInstEquiv (Q := ℕ) eL))
    (gBool : ℕ → L → L → ℕ → Bool)
    (hgBool : Primrec fun x : ℕ × L × L × ℕ => gBool x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Primrec fun p : ReachProblem ℕ L × List (GadgetTraceStep ℕ L) =>
      validTraceBool gBool p.1 p.2 := by
  have hsys : Primrec fun prob : ReachProblem ℕ L => prob.system :=
    Primrec.fst.comp (Primrec.of_equiv (e := reachProblemEquiv))
  have hstart : Primrec fun prob : ReachProblem ℕ L => prob.start :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))
  have hgoal : Primrec fun prob : ReachProblem ℕ L => prob.goal :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))
  have hgads : Primrec fun sys : System ℕ L => sys.gadgets :=
    Primrec.fst.comp (Primrec.of_equiv (e := systemEquiv))
  have hedges : Primrec fun sys : System ℕ L => sys.edges :=
    Primrec.snd.comp (Primrec.of_equiv (e := systemEquiv))
  have hinit_g : Primrec fun g : GadgetInst ℕ L => g.init :=
    Primrec.fst.comp hgi
  have hport_g : Primrec₂ fun (g : GadgetInst ℕ L) (l : L) => g.port l := by
    refine (Primrec.fin_app.comp
      ((Primrec.snd.comp hgi).comp Primrec.fst)
      (heL.comp Primrec.snd)).to₂.of_eq fun g l => by
      simp [gadgetInstEquiv]
  have hcfg_states : Primrec fun c : SysConfig ℕ => c.states :=
    Primrec.fst.comp (Primrec.of_equiv (e := sysConfigNatEquiv))
  have hcfg_loc : Primrec fun c : SysConfig ℕ => c.loc :=
    Primrec.snd.comp (Primrec.of_equiv (e := sysConfigNatEquiv))
  have hcfg_mk : Primrec₂ (SysConfig.mk : List ℕ → ℕ → SysConfig ℕ) :=
    (Primrec.of_equiv_symm (e := sysConfigNatEquiv)).comp Primrec.id
  have hinitCfg : Primrec fun prob : ReachProblem ℕ L => prob.system.initConfig prob.start := by
    have hs : Primrec fun prob : ReachProblem ℕ L => prob.system.gadgets.map GadgetInst.init :=
      Primrec.list_map (hgads.comp hsys) (hinit_g.comp Primrec.snd).to₂
    exact (hcfg_mk.comp hs hstart).of_eq fun _ => rfl
  have hexec : Primrec fun q : System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L =>
      execStepBool gBool q.1 q.2.1 q.2.2 := by
    have hg1 := primrec_execStep_wireFwd hedges hcfg_states hcfg_loc hcfg_mk
    have hg2a := primrec_execStep_wireBwd hedges hcfg_states hcfg_loc hcfg_mk
    have hg2b := primrec_execStep_gadget hgads hport_g hcfg_states hcfg_loc hcfg_mk gBool hgBool
    have hg2a_lift : Primrec₂
        fun (p : (System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × (ℕ ⊕ ℕ × L × L × ℕ))
          (idx : ℕ) =>
          Option.casesOn (motive := fun _ => Option (SysConfig ℕ)) p.1.1.edges[idx]? none
            fun uv =>
              if p.1.2.1.loc = uv.2 then some (⟨p.1.2.1.states, uv.1⟩ : SysConfig ℕ) else none :=
      (hg2a.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    have hg2b_lift : Primrec₂
        fun (p : (System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) × (ℕ ⊕ ℕ × L × L × ℕ))
          (y : ℕ × L × L × ℕ) =>
          Option.casesOn (motive := fun _ => Option (SysConfig ℕ)) p.1.1.gadgets[y.1]? none
            fun gd =>
              Option.casesOn (motive := fun _ => Option (SysConfig ℕ))
                p.1.2.1.states[y.1]? none fun qst =>
                  if p.1.2.1.loc = gd.port y.2.1 ∧ gBool qst y.2.1 y.2.2.1 y.2.2.2 then
                    some (⟨p.1.2.1.states.set y.1 y.2.2.2, gd.port y.2.2.1⟩ : SysConfig ℕ)
                  else none :=
      (hg2b.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    have hg2_sum : Primrec fun p : (System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L) ×
        (ℕ ⊕ ℕ × L × L × ℕ) =>
        Sum.casesOn (motive := fun _ => Option (SysConfig ℕ)) p.2
          (fun idx => Option.casesOn (motive := fun _ => Option (SysConfig ℕ))
            p.1.1.edges[idx]? none fun uv =>
              if p.1.2.1.loc = uv.2 then some (⟨p.1.2.1.states, uv.1⟩ : SysConfig ℕ) else none)
          (fun y => Option.casesOn (motive := fun _ => Option (SysConfig ℕ))
            p.1.1.gadgets[y.1]? none fun gd =>
              Option.casesOn (motive := fun _ => Option (SysConfig ℕ))
                p.1.2.1.states[y.1]? none fun qst =>
                  if p.1.2.1.loc = gd.port y.2.1 ∧ gBool qst y.2.1 y.2.2.1 y.2.2.2 then
                    some (⟨p.1.2.1.states.set y.1 y.2.2.2, gd.port y.2.2.1⟩ : SysConfig ℕ)
                  else none) :=
      Primrec.sumCasesOn Primrec.snd hg2a_lift hg2b_lift
    have hg2 := hg2_sum.to₂
    have hst : Primrec fun q : System ℕ L × SysConfig ℕ × GadgetTraceStep ℕ L =>
        gadgetTraceStepEquiv q.2.2 :=
      (Primrec.of_equiv (e := gadgetTraceStepEquiv)).comp (Primrec.snd.comp Primrec.snd)
    refine (Primrec.sumCasesOn hst hg1 hg2).of_eq fun q => ?_
    rcases q with ⟨sys, cfg, st⟩
    cases st with
    | wireFwd idx =>
      simp only [execStepBool, gadgetTraceStepEquiv, Equiv.coe_fn_mk]
      cases sys.edges[idx]? <;> rfl
    | wireBwd idx =>
      simp only [execStepBool, gadgetTraceStepEquiv, Equiv.coe_fn_mk]
      cases sys.edges[idx]? <;> rfl
    | gadget k a b r =>
      simp only [execStepBool, gadgetTraceStepEquiv, Equiv.coe_fn_mk]
      cases sys.gadgets[k]? <;> cases cfg.states[k]? <;> rfl
  have hfold : Primrec fun p : ReachProblem ℕ L × List (GadgetTraceStep ℕ L) =>
      p.2.foldl (fun acc st => acc.bind (fun s => execStepBool gBool p.1.system s st))
        (some (p.1.system.initConfig p.1.start)) := by
    have hh : Primrec₂ fun (p : ReachProblem ℕ L × List (GadgetTraceStep ℕ L))
        (x : Option (SysConfig ℕ) × GadgetTraceStep ℕ L) =>
        x.1.bind (fun s => execStepBool gBool p.1.system s x.2) :=
      (Primrec.option_bind (Primrec.fst.comp Primrec.snd)
        (hexec.comp (Primrec.pair
          (hsys.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂).to₂
    refine Primrec.list_foldl Primrec.snd (Primrec.option_some.comp (hinitCfg.comp Primrec.fst)) hh
  have hfold' : Primrec fun p : ReachProblem ℕ L × List (GadgetTraceStep ℕ L) =>
      p.2.foldlM (execStepBool gBool p.1.system) (p.1.system.initConfig p.1.start) :=
    hfold.of_eq fun p => (foldlM_option_eq_foldl _ _ _).symm
  refine (Primrec.option_casesOn hfold' (Primrec.const false) ?_).of_eq fun p => by
    simp [validTraceBool]
    cases p.2.foldlM (execStepBool gBool p.1.system) (p.1.system.initConfig p.1.start) <;> rfl
  have heq : PrimrecRel fun (p : ReachProblem ℕ L × List (GadgetTraceStep ℕ L))
      (cfg : SysConfig ℕ) => cfg.loc = p.1.goal :=
    Primrec.eq.comp (hcfg_loc.comp Primrec.snd) (hgoal.comp (Primrec.fst.comp Primrec.fst))
  exact heq.decide.to₂

theorem primrec_fin_bool2 {L : Type} [Primcodable L] {k : ℕ} (eL : L ≃ Fin k)
    (heL : Primrec eL) (f : L → L → ℕ → ℕ → Bool)
    (hf : ∀ a b : L, Primrec fun p : ℕ × ℕ => f a b p.1 p.2) :
    Primrec fun x : ℕ × L × L × ℕ => f x.2.1 x.2.2.1 x.1 x.2.2.2 := by
  have h1 : ∀ a : L, Primrec₂ fun (i : Fin k) (p : ℕ × ℕ) => f a (eL.symm i) p.1 p.2 :=
    fun a => Primrec.fin_curry₁.2 fun i => hf a (eL.symm i)
  have h2 : Primrec₂ fun (i : Fin k) (x : (ℕ × ℕ) × L) => f (eL.symm i) x.2 x.1.1 x.1.2 :=
    Primrec.fin_curry₁.2 fun i =>
      ((h1 (eL.symm i)).comp (heL.comp Primrec.snd) Primrec.fst).of_eq fun x => by simp
  have h3 := h2.comp (heL.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.pair (Primrec.pair Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  exact h3.of_eq fun x => by simp

/-- Reachability for `Inc-Dec-JZ` gadgets is recursively enumerable (`REPred`). -/
theorem incDecJZReach_rePred : REPred (GadgetReach incDecJZ) := by
  refine rePred_gadgetReach_of_computable incDecJZ incDecJZBool incDecJZBool_iff ?_
  have hg : Primrec fun x : ℕ × IncDecJZLoc × IncDecJZLoc × ℕ =>
      incDecJZBool x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    refine (primrec_fin_bool2 incDecJZLocEquiv (Primrec.of_equiv (e := incDecJZLocEquiv))
      (fun a b q r => incDecJZBool q a b r) ?_).of_eq fun _ => rfl
    intro a b
    cases a <;> cases b <;> simp only [incDecJZBool]
    all_goals try exact Primrec.const false
    · exact ((Primrec.eq.comp Primrec.snd
        (Primrec.succ.comp Primrec.fst)).decide).of_eq fun _ => rfl
    · exact ((Primrec.eq.comp Primrec.snd
        (Primrec.pred.comp Primrec.fst)).decide).of_eq fun _ => rfl
    · exact (((Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const 0))).decide).of_eq fun _ => rfl
    · exact (((Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).and
        (Primrec.eq.comp Primrec.snd Primrec.fst)).decide).of_eq fun _ => rfl
  exact (primrec_validTraceBool_aux incDecJZLocEquiv (Primrec.of_equiv (e := incDecJZLocEquiv))
    (Primrec.of_equiv (e := gadgetInstEquiv incDecJZLocEquiv)) incDecJZBool hg).to_comp

/-- Reachability for `Inc-JZDec` gadgets is recursively enumerable (`REPred`). -/
theorem incJZDecReach_rePred : REPred (GadgetReach incJZDec) := by
  refine rePred_gadgetReach_of_computable incJZDec incJZDecBool incJZDecBool_iff ?_
  have hg : Primrec fun x : ℕ × IncJZDecLoc × IncJZDecLoc × ℕ =>
      incJZDecBool x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    refine (primrec_fin_bool2 incJZDecLocEquiv (Primrec.of_equiv (e := incJZDecLocEquiv))
      (fun a b q r => incJZDecBool q a b r) ?_).of_eq fun _ => rfl
    intro a b
    cases a <;> cases b <;> simp only [incJZDecBool]
    all_goals try exact Primrec.const false
    · exact ((Primrec.eq.comp Primrec.snd
        (Primrec.succ.comp Primrec.fst)).decide).of_eq fun _ => rfl
    · exact (((Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const 0))).decide).of_eq fun _ => rfl
    · exact (((Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).and
        (Primrec.eq.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)).decide).of_eq fun _ => rfl
  exact (primrec_validTraceBool_aux incJZDecLocEquiv (Primrec.of_equiv (e := incJZDecLocEquiv))
    (Primrec.of_equiv (e := gadgetInstEquiv incJZDecLocEquiv)) incJZDecBool hg).to_comp

/-- Reachability for `Inc-DecNZ-PZ` gadgets is recursively enumerable (`REPred`). -/
theorem incDecNZPZReach_rePred : REPred (GadgetReach incDecNZPZ) := by
  refine rePred_gadgetReach_of_computable incDecNZPZ incDecNZPZBool incDecNZPZBool_iff ?_
  have hg : Primrec fun x : ℕ × IncDecNZPZLoc × IncDecNZPZLoc × ℕ =>
      incDecNZPZBool x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    refine (primrec_fin_bool2 incDecNZPZLocEquiv (Primrec.of_equiv (e := incDecNZPZLocEquiv))
      (fun a b q r => incDecNZPZBool q a b r) ?_).of_eq fun _ => rfl
    intro a b
    cases a <;> cases b <;> simp only [incDecNZPZBool]
    all_goals try exact Primrec.const false
    · exact ((Primrec.eq.comp Primrec.snd
        (Primrec.succ.comp Primrec.fst)).decide).of_eq fun _ => rfl
    · exact (((Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).and
        (Primrec.eq.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)).decide).of_eq fun _ => rfl
    · exact (((Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const 0))).decide).of_eq fun _ => rfl
  exact (primrec_validTraceBool_aux incDecNZPZLocEquiv (Primrec.of_equiv (e := incDecNZPZLocEquiv))
    (Primrec.of_equiv (e := gadgetInstEquiv incDecNZPZLocEquiv)) incDecNZPZBool hg).to_comp

/-- Reachability for `Inc[a,b]-DecNZ[c,d]-PZ` gadgets is recursively enumerable (`REPred`). -/
theorem incDecNZPZIntervalReach_rePred (a b c d : ℕ) :
    REPred (GadgetReach (incDecNZPZInterval a b c d)) := by
  refine rePred_gadgetReach_of_computable (incDecNZPZInterval a b c d)
    (incDecNZPZIntervalBool a b c d) (incDecNZPZIntervalBool_iff a b c d) ?_
  have hg : Primrec fun x : ℕ × IncDecNZPZLoc × IncDecNZPZLoc × ℕ =>
      incDecNZPZIntervalBool a b c d x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    refine (primrec_fin_bool2 incDecNZPZLocEquiv (Primrec.of_equiv (e := incDecNZPZLocEquiv))
      (fun u v q r => incDecNZPZIntervalBool a b c d q u v r) ?_).of_eq fun _ => rfl
    intro u v
    cases u <;> cases v <;> simp only [incDecNZPZIntervalBool]
    all_goals try exact Primrec.const false
    · exact (((Primrec.nat_le.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const a))
          Primrec.snd).and
        (Primrec.nat_le.comp Primrec.snd
          (Primrec.nat_add.comp Primrec.fst (Primrec.const b)))).decide).of_eq fun _ => rfl
    · exact (((Primrec.nat_le.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const c))
          Primrec.fst).and
        (Primrec.nat_le.comp Primrec.fst
          (Primrec.nat_add.comp Primrec.snd (Primrec.const d)))).decide).of_eq fun _ => rfl
    · exact (((Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const 0))).decide).of_eq fun _ => rfl
  exact (primrec_validTraceBool_aux incDecNZPZLocEquiv (Primrec.of_equiv (e := incDecNZPZLocEquiv))
    (Primrec.of_equiv (e := gadgetInstEquiv incDecNZPZLocEquiv))
    (incDecNZPZIntervalBool a b c d) hg).to_comp

end REPredProofs

end Papers.arxiv_2405_10546
