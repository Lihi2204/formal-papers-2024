module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuldeep S. Meel, Alexis de Colnet, "An
   FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs",
   arXiv:2406.16515, https://arxiv.org/abs/2406.16515. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.Nondeterministic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Non-Deterministic Free Binary Decision Diagrams (nFBDD)

Formalizes Section 2 (`section:background`) of Kuldeep S. Meel and Alexis de Colnet,
*An FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs*
(`arXiv:2406.16515`).

## Main definitions

* `Papers.arxiv_2406_16515.PartialAssign`: partial Boolean assignments on `Fin n` with explicit
  domain `assignDomain`, empty assignment `emptyAssign`, restriction `restrictAssign`, extension
  `extendAssign`, and disjoint merge `mergeAssign`.
* `Papers.arxiv_2406_16515.NBDD`: directed acyclic non-deterministic binary decision diagrams
  with unique `0`-sink, unique `1`-sink, decision nodes `ite(x, q₁, q₀)`, and ordered `∨`-nodes.
* `Papers.arxiv_2406_16515.NBDD.var`, `NBDD.evalNode`, `NBDD.mods`, `NBDD.modelCount`,
  `NBDD.size`, `NBDD.descendants`: reachable variables, semantics, models, edge count, and
  descendants.
* `Papers.arxiv_2406_16515.NBDD.IsFree`, `NBDD.IsZeroReduced`, `NBDD.IsAlternating`,
  `NBDD.IsOneComplete`: the read-once, `0`-reduced, alternating, and `1`-complete properties.
* `Papers.arxiv_2406_16515.NormalNFBDD`: a `1`-complete, `0`-reduced, alternating nFBDD over
  `n ≥ 1` variables, together with its layer decomposition `L₀, ..., L_{2n}`.
* `Papers.arxiv_2406_16515.NBDD.toCslibNBP`: bridge to `Cslib.BranchingPrograms.NBP`.

## Main results

* `Papers.arxiv_2406_16515.NBDD.evalNode_congr_var`: evaluation at node `q` depends only on
  variables in `B.var q`.
* `Papers.arxiv_2406_16515.NormalNFBDD.card_mods_decision`: for a decision node
  `q = ite(x, q₁, q₀)`, `|mod(q)| = |mod(q₁)| + |mod(q₀)|`.
* `Papers.arxiv_2406_16515.NormalNFBDD.card_posLayer_le_size`: the number of non-sink nodes is
  bounded by the edge count `B.size`.
* `Papers.arxiv_2406_16515.NBDD.accepts_toCslibNBP_iff`: semantic equivalence with
  `Cslib.BranchingPrograms.NBP.Accepts`.
-/

public section

namespace Papers.arxiv_2406_16515

open Finset

/-! ### Partial Boolean assignments -/

/-- A partial Boolean assignment to variables in `Fin n`. Unassigned variables map to `none`. -/
abbrev PartialAssign (n : ℕ) : Type := Fin n → Option Bool

/-- The empty assignment `α_∅`, assigning no variables. -/
@[expose]
def emptyAssign (n : ℕ) : PartialAssign n := fun _ => none

/-- The domain `var(α)` of a partial assignment `α`: the variables assigned a Boolean value. -/
@[expose]
def assignDomain {n : ℕ} (α : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun x => (α x).isSome

/-- Restrict a partial assignment `α` to the variable set `X`. -/
@[expose]
def restrictAssign {n : ℕ} (α : PartialAssign n) (X : Finset (Fin n)) : PartialAssign n :=
  fun x => if x ∈ X then α x else none

/-- Extend (or update) a partial assignment `α` by setting `x ↦ b`. -/
@[expose]
def extendAssign {n : ℕ} (α : PartialAssign n) (x : Fin n) (b : Bool) : PartialAssign n :=
  Function.update α x (some b)

/-- Unassign variable `x` from a partial assignment `α`. -/
@[expose]
def eraseAssign {n : ℕ} (α : PartialAssign n) (x : Fin n) : PartialAssign n :=
  Function.update α x none

/-- Merge two partial assignments, preferring `α` where both are defined. -/
@[expose]
def mergeAssign {n : ℕ} (α β : PartialAssign n) : PartialAssign n :=
  fun x => (α x).or (β x)

/-- Convert a total Boolean assignment to a partial assignment on `X`. -/
@[expose]
def ofTotalAssign {n : ℕ} (X : Finset (Fin n)) (α : Fin n → Bool) : PartialAssign n :=
  fun x => if x ∈ X then some (α x) else none

/-- Complete a partial assignment to a total assignment by defaulting unassigned variables to
`false`. -/
@[expose]
def toTotalAssign {n : ℕ} (α : PartialAssign n) : Fin n → Bool :=
  fun x => (α x).getD false

/-- The set product `S ⊗ {x ↦ b} = { α ∪ {x ↦ b} | α ∈ S }` from Section 2. -/
@[expose]
def tensorAssign {n : ℕ} (S : Finset (PartialAssign n)) (x : Fin n) (b : Bool) :
    Finset (PartialAssign n) :=
  S.image fun α => extendAssign α x b

@[simp]
theorem mem_assignDomain {n : ℕ} {α : PartialAssign n} {x : Fin n} :
    x ∈ assignDomain α ↔ (α x).isSome = true := by
  simp [assignDomain]

@[simp]
theorem assignDomain_emptyAssign (n : ℕ) : assignDomain (emptyAssign n) = ∅ := by
  ext x
  simp [emptyAssign]

/-- `emptyAssign n` leaves every variable unassigned. -/
theorem emptyAssign_eq_none (n : ℕ) (x : Fin n) : emptyAssign n x = none := rfl

/-- Value of `restrictAssign α X` inside `X`. -/
@[simp]
theorem restrictAssign_of_mem {n : ℕ} {α : PartialAssign n} {X : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ X) : restrictAssign α X x = α x := ite_eq_left hx

/-- Value of `restrictAssign α X` outside `X`. -/
@[simp]
theorem restrictAssign_of_not_mem {n : ℕ} {α : PartialAssign n} {X : Finset (Fin n)} {x : Fin n}
    (hx : x ∉ X) : restrictAssign α X x = none := ite_eq_right hx

/-- Restricting any partial assignment to `∅` gives `emptyAssign n`. -/
@[simp]
theorem restrictAssign_empty {n : ℕ} (α : PartialAssign n) :
    restrictAssign α ∅ = emptyAssign n := by
  funext x; simp [restrictAssign, emptyAssign]

/-- Restricting `α` to its own domain is the identity. -/
theorem restrictAssign_assignDomain {n : ℕ} (α : PartialAssign n) :
    restrictAssign α (assignDomain α) = α := by
  funext x
  by_cases hx : x ∈ assignDomain α
  · exact restrictAssign_of_mem hx
  · rw [restrictAssign_of_not_mem hx]
    symm
    rwa [mem_assignDomain, Option.isSome_iff_ne_none, not_not] at hx

@[simp]
theorem extendAssign_self {n : ℕ} (α : PartialAssign n) (x : Fin n) (b : Bool) :
    extendAssign α x b x = some b := by
  simp [extendAssign]

@[simp]
theorem extendAssign_of_ne {n : ℕ} (α : PartialAssign n) {x y : Fin n} (b : Bool) (h : y ≠ x) :
    extendAssign α x b y = α y := by
  simp [extendAssign, Function.update, h]

@[simp]
theorem eraseAssign_self {n : ℕ} (α : PartialAssign n) (x : Fin n) :
    eraseAssign α x x = none := by
  simp [eraseAssign]

@[simp]
theorem eraseAssign_of_ne {n : ℕ} (α : PartialAssign n) {x y : Fin n} (h : y ≠ x) :
    eraseAssign α x y = α y := by
  simp [eraseAssign, Function.update, h]

/-- Merging `α` and `β` takes `α x` when defined. -/
theorem mergeAssign_of_some {n : ℕ} {α β : PartialAssign n} {x : Fin n} {b : Bool}
    (h : α x = some b) : mergeAssign α β x = some b := by
  simp [mergeAssign, h]

/-- Merging `α` and `β` falls back to `β x` when `α x = none`. -/
theorem mergeAssign_of_none {n : ℕ} {α β : PartialAssign n} {x : Fin n}
    (h : α x = none) : mergeAssign α β x = β x := by
  simp [mergeAssign, h]

/-- Pointwise evaluation of `mergeAssign`. -/
theorem mergeAssign_at {n : ℕ} (α β : PartialAssign n) (x : Fin n) :
    mergeAssign α β x = (α x).or (β x) := rfl

@[simp]
theorem mergeAssign_empty_left {n : ℕ} (α : PartialAssign n) :
    mergeAssign (emptyAssign n) α = α := by
  funext x; simp [mergeAssign, emptyAssign]

@[simp]
theorem mergeAssign_empty_right {n : ℕ} (α : PartialAssign n) :
    mergeAssign α (emptyAssign n) = α := by
  funext x; cases h : α x <;> simp [mergeAssign, emptyAssign, h]

/-- Value of `toTotalAssign α` at an assigned variable. -/
theorem toTotalAssign_of_some {n : ℕ} {α : PartialAssign n} {x : Fin n} {b : Bool}
    (h : α x = some b) : toTotalAssign α x = b := by
  simp [toTotalAssign, h]

/-- Value of `toTotalAssign α` at an unassigned variable. -/
theorem toTotalAssign_of_none {n : ℕ} {α : PartialAssign n} {x : Fin n}
    (h : α x = none) : toTotalAssign α x = false := by
  simp [toTotalAssign, h]

@[simp]
theorem tensorAssign_empty {n : ℕ} (x : Fin n) (b : Bool) :
    tensorAssign (∅ : Finset (PartialAssign n)) x b = ∅ := by
  simp [tensorAssign]

@[simp]
theorem tensorAssign_singleton {n : ℕ} (α : PartialAssign n) (x : Fin n) (b : Bool) :
    tensorAssign {α} x b = {extendAssign α x b} := by
  simp [tensorAssign]

@[simp]
theorem tensorAssign_insert {n : ℕ} (α : PartialAssign n) (S : Finset (PartialAssign n))
    (x : Fin n) (b : Bool) :
    tensorAssign (insert α S) x b = insert (extendAssign α x b) (tensorAssign S x b) := by
  simp [tensorAssign]

/-- Membership characterization for `tensorAssign S x b`. -/
theorem mem_tensorAssign {n : ℕ} {S : Finset (PartialAssign n)} {x : Fin n} {b : Bool}
    {α : PartialAssign n} :
    α ∈ tensorAssign S x b ↔ ∃ β ∈ S, extendAssign β x b = α := by
  simp [tensorAssign]

@[simp]
theorem assignDomain_ofTotalAssign {n : ℕ} (X : Finset (Fin n)) (α : Fin n → Bool) :
    assignDomain (ofTotalAssign X α) = X := by
  ext x
  by_cases hx : x ∈ X <;> simp [ofTotalAssign, hx]

@[simp]
theorem assignDomain_restrictAssign {n : ℕ} (α : PartialAssign n) (X : Finset (Fin n)) :
    assignDomain (restrictAssign α X) = assignDomain α ∩ X := by
  ext x
  by_cases hx : x ∈ X <;> simp [restrictAssign, hx]

@[simp]
theorem assignDomain_extendAssign {n : ℕ} (α : PartialAssign n) (x : Fin n) (b : Bool) :
    assignDomain (extendAssign α x b) = insert x (assignDomain α) := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [extendAssign]
  · simp [extendAssign, Function.update, hy]

@[simp]
theorem assignDomain_eraseAssign {n : ℕ} (α : PartialAssign n) (x : Fin n) :
    assignDomain (eraseAssign α x) = (assignDomain α).erase x := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [eraseAssign]
  · simp [eraseAssign, Function.update, hy]

/-- Restricting `α` to a subset `X ⊆ assignDomain α` produces domain `X`. -/
theorem assignDomain_restrictAssign_of_subset {n : ℕ} {α : PartialAssign n} {X : Finset (Fin n)}
    (hX : X ⊆ assignDomain α) : assignDomain (restrictAssign α X) = X := by
  rw [assignDomain_restrictAssign, Finset.inter_eq_right.mpr hX]

/-- Extending after erasing recovers `α` when `α x = some b`. -/
theorem extendAssign_eraseAssign {n : ℕ} {α : PartialAssign n} {x : Fin n} {b : Bool}
    (hx : α x = some b) : extendAssign (eraseAssign α x) x b = α := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [extendAssign, eraseAssign, hx]
  · simp [extendAssign, eraseAssign, Function.update, hy]

/-- Erasing after extending recovers `α` when `x ∉ assignDomain α`. -/
theorem eraseAssign_extendAssign {n : ℕ} {α : PartialAssign n} {x : Fin n} {b : Bool}
    (hx : x ∉ assignDomain α) : eraseAssign (extendAssign α x b) x = α := by
  have hnone : α x = none := by
    rw [mem_assignDomain, Option.isSome_iff_ne_none, not_not] at hx
    exact hx
  funext y
  by_cases hy : y = x
  · subst hy; simp [extendAssign, eraseAssign, hnone]
  · simp [extendAssign, eraseAssign, Function.update, hy]

/-- Merging two partial assignments has the union of their domains. -/
theorem assignDomain_mergeAssign {n : ℕ} (α β : PartialAssign n) :
    assignDomain (mergeAssign α β) = assignDomain α ∪ assignDomain β := by
  ext x
  cases hα : α x <;> cases hβ : β x <;> simp [mergeAssign, hα, hβ]

/-- Merging `α` with `β` recovers `α` on `assignDomain α`. -/
theorem restrictAssign_mergeAssign_left {n : ℕ} (α β : PartialAssign n) :
    restrictAssign (mergeAssign α β) (assignDomain α) = α := by
  funext x
  by_cases hx : x ∈ assignDomain α
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_assignDomain.mp hx)
    simp [restrictAssign, mergeAssign, hx, hb]
  · have hnone : α x = none := by
      rw [mem_assignDomain, Option.isSome_iff_ne_none, not_not] at hx
      exact hx
    simp [restrictAssign, hx, hnone]

/-- Merging disjoint `α` and `β` recovers `β` on `assignDomain β`. -/
theorem restrictAssign_mergeAssign_right {n : ℕ} {α β : PartialAssign n}
    (hdisj : Disjoint (assignDomain α) (assignDomain β)) :
    restrictAssign (mergeAssign α β) (assignDomain β) = β := by
  funext x
  by_cases hx : x ∈ assignDomain β
  · have hna : x ∉ assignDomain α := Finset.disjoint_right.mp hdisj hx
    have hnone : α x = none := by
      rw [mem_assignDomain, Option.isSome_iff_ne_none, not_not] at hna
      exact hna
    simp [restrictAssign, mergeAssign, hx, hnone]
  · have hnone : β x = none := by
      rw [mem_assignDomain, Option.isSome_iff_ne_none, not_not] at hx
      exact hx
    simp [restrictAssign, hx, hnone]

/-- Splitting a partial assignment along a subset `X ⊆ assignDomain α`. -/
theorem mergeAssign_restrict_sdiff {n : ℕ} (α : PartialAssign n) (X : Finset (Fin n)) :
    mergeAssign (restrictAssign α X) (restrictAssign α (assignDomain α \ X)) = α := by
  funext x
  by_cases hx : x ∈ X
  · simp [mergeAssign, restrictAssign, hx]
  · by_cases hd : x ∈ assignDomain α
    · simp [mergeAssign, restrictAssign, hx, hd]
    · have hnone : α x = none := by
        rw [mem_assignDomain, Option.isSome_iff_ne_none, not_not] at hd
        exact hd
      simp [mergeAssign, restrictAssign, hx, hd, hnone]

/-- Two partial assignments with domain `X` are equal if they agree on all `x ∈ X`. -/
theorem partialAssign_ext_of_domain {n : ℕ} {α β : PartialAssign n} {X : Finset (Fin n)}
    (hα : assignDomain α = X) (hβ : assignDomain β = X)
    (h : ∀ x ∈ X, α x = β x) : α = β := by
  funext x
  by_cases hx : x ∈ X
  · exact h x hx
  · have ha : α x = none := by
      have : x ∉ assignDomain α := hα.symm ▸ hx
      rwa [mem_assignDomain, Option.isSome_iff_ne_none, not_not] at this
    have hb : β x = none := by
      have : x ∉ assignDomain β := hβ.symm ▸ hx
      rwa [mem_assignDomain, Option.isSome_iff_ne_none, not_not] at this
    rw [ha, hb]

/-- Membership in `tensorAssign S x b` when `x` is outside the domains of `S`. -/
theorem mem_tensorAssign_iff {n : ℕ} {S : Finset (PartialAssign n)} {x : Fin n} {b : Bool}
    (hS : ∀ β ∈ S, x ∉ assignDomain β) (α : PartialAssign n) :
    α ∈ tensorAssign S x b ↔ α x = some b ∧ eraseAssign α x ∈ S := by
  constructor
  · intro h
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp h
    refine ⟨by simp [extendAssign], ?_⟩
    rw [eraseAssign_extendAssign (hS β hβ)]
    exact hβ
  · rintro ⟨hx, hmem⟩
    exact Finset.mem_image.mpr ⟨eraseAssign α x, hmem, extendAssign_eraseAssign hx⟩

/-- `ofTotalAssign` and `toTotalAssign` are inverse on `PartialAssign` of domain `X`. -/
theorem ofTotalAssign_toTotalAssign {n : ℕ} {α : PartialAssign n} {X : Finset (Fin n)}
    (hα : assignDomain α = X) : ofTotalAssign X (toTotalAssign α) = α := by
  refine partialAssign_ext_of_domain (assignDomain_ofTotalAssign X _) hα fun x hx => ?_
  have hs : (α x).isSome = true := mem_assignDomain.mp (hα.symm ▸ hx)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  simp [ofTotalAssign, toTotalAssign, hx, hb]

/-! ### Non-Deterministic Binary Decision Diagrams (nBDD / nFBDD) -/

/-- The kind of a node in an nBDD over `n` Boolean variables with `m` nodes. -/
inductive NodeKind (n m : ℕ) : Type
  /-- The `0`-sink (rejecting sink). -/
  | sink0 : NodeKind n m
  /-- The `1`-sink (accepting sink). -/
  | sink1 : NodeKind n m
  /-- A decision node `ite(x, child1, child0)` querying variable `x`. -/
  | decision (x : Fin n) (child1 child0 : Fin m) : NodeKind n m
  /-- A guess (`∨`) node with ordered sequence of children. -/
  | orNode (children : List (Fin m)) : NodeKind n m
  deriving DecidableEq

namespace NodeKind

/-- The ordered list of children of a node. -/
@[expose]
def children {n m : ℕ} : NodeKind n m → List (Fin m)
  | .sink0 => []
  | .sink1 => []
  | .decision _ q1 q0 => [q1, q0]
  | .orNode cs => cs

/-- The out-degree (number of outgoing edges) of a node. -/
@[expose]
def outDegree {n m : ℕ} : NodeKind n m → ℕ
  | .sink0 => 0
  | .sink1 => 0
  | .decision _ _ _ => 2
  | .orNode cs => cs.length

/-- Whether a node is a decision node. -/
@[expose]
def isDecision {n m : ℕ} : NodeKind n m → Bool
  | .decision _ _ _ => true
  | _ => false

/-- Whether a node is a `∨`-node (guess node). -/
@[expose]
def isOr {n m : ℕ} : NodeKind n m → Bool
  | .orNode _ => true
  | _ => false

/-- Whether a node is a sink (`0`-sink or `1`-sink). -/
@[expose]
def isSink {n m : ℕ} : NodeKind n m → Bool
  | .sink0 => true
  | .sink1 => true
  | _ => false

@[simp]
theorem length_children_eq_outDegree {n m : ℕ} (k : NodeKind n m) :
    k.children.length = k.outDegree := by
  cases k <;> rfl

@[simp]
theorem children_sink0 {n m : ℕ} : (NodeKind.sink0 : NodeKind n m).children = [] := rfl

@[simp]
theorem children_sink1 {n m : ℕ} : (NodeKind.sink1 : NodeKind n m).children = [] := rfl

@[simp]
theorem children_decision {n m : ℕ} (x : Fin n) (q1 q0 : Fin m) :
    (NodeKind.decision x q1 q0 : NodeKind n m).children = [q1, q0] := rfl

@[simp]
theorem children_orNode {n m : ℕ} (cs : List (Fin m)) :
    (NodeKind.orNode cs : NodeKind n m).children = cs := rfl

@[simp]
theorem outDegree_sink0 {n m : ℕ} : (NodeKind.sink0 : NodeKind n m).outDegree = 0 := rfl

@[simp]
theorem outDegree_sink1 {n m : ℕ} : (NodeKind.sink1 : NodeKind n m).outDegree = 0 := rfl

@[simp]
theorem outDegree_decision {n m : ℕ} (x : Fin n) (q1 q0 : Fin m) :
    (NodeKind.decision x q1 q0 : NodeKind n m).outDegree = 2 := rfl

@[simp]
theorem outDegree_orNode {n m : ℕ} (cs : List (Fin m)) :
    (NodeKind.orNode cs : NodeKind n m).outDegree = cs.length := rfl

@[simp]
theorem isDecision_sink0 {n m : ℕ} : (NodeKind.sink0 : NodeKind n m).isDecision = false := rfl

@[simp]
theorem isDecision_sink1 {n m : ℕ} : (NodeKind.sink1 : NodeKind n m).isDecision = false := rfl

@[simp]
theorem isDecision_decision {n m : ℕ} (x : Fin n) (q1 q0 : Fin m) :
    (NodeKind.decision x q1 q0 : NodeKind n m).isDecision = true := rfl

@[simp]
theorem isDecision_orNode {n m : ℕ} (cs : List (Fin m)) :
    (NodeKind.orNode cs : NodeKind n m).isDecision = false := rfl

@[simp]
theorem isOr_sink0 {n m : ℕ} : (NodeKind.sink0 : NodeKind n m).isOr = false := rfl

@[simp]
theorem isOr_sink1 {n m : ℕ} : (NodeKind.sink1 : NodeKind n m).isOr = false := rfl

@[simp]
theorem isOr_decision {n m : ℕ} (x : Fin n) (q1 q0 : Fin m) :
    (NodeKind.decision x q1 q0 : NodeKind n m).isOr = false := rfl

@[simp]
theorem isOr_orNode {n m : ℕ} (cs : List (Fin m)) :
    (NodeKind.orNode cs : NodeKind n m).isOr = true := rfl

end NodeKind

/-- A non-deterministic binary decision diagram (nBDD) over `n` Boolean variables, with nodes
indexed in topological order `Fin numNodes`, unique `0`-sink and `1`-sink, and a designated
source node `source`. -/
@[ext]
structure NBDD (n : ℕ) : Type where
  /-- Total number of nodes in the DAG. -/
  numNodes : ℕ
  /-- The unique source node `q_source`. -/
  source : Fin numNodes
  /-- The unique `0`-sink. -/
  zeroSink : Fin numNodes
  /-- The unique `1`-sink. -/
  oneSink : Fin numNodes
  /-- Node label and outgoing edges for each node. -/
  kind : Fin numNodes → NodeKind n numNodes
  /-- Acyclicity: every outgoing edge points to a strictly smaller node index. -/
  isDag : ∀ (v : Fin numNodes), ∀ c ∈ (kind v).children, c.val < v.val
  /-- `zeroSink` is the unique node labeled `sink0`. -/
  sink0_iff : ∀ v : Fin numNodes, kind v = .sink0 ↔ v = zeroSink
  /-- `oneSink` is the unique node labeled `sink1`. -/
  sink1_iff : ∀ v : Fin numNodes, kind v = .sink1 ↔ v = oneSink

namespace NBDD

variable {n : ℕ} (B : NBDD n)

/-- `zeroSink` has kind `sink0`. -/
@[simp]
theorem kind_zeroSink : B.kind B.zeroSink = .sink0 :=
  (B.sink0_iff B.zeroSink).mpr rfl

/-- `oneSink` has kind `sink1`. -/
@[simp]
theorem kind_oneSink : B.kind B.oneSink = .sink1 :=
  (B.sink1_iff B.oneSink).mpr rfl

/-- The `0`-sink and `1`-sink are distinct. -/
theorem zeroSink_ne_oneSink : B.zeroSink ≠ B.oneSink := by
  intro h
  have h0 := B.kind_zeroSink
  rw [h, B.kind_oneSink] at h0
  cases h0

/-- The size `|B|` of an nBDD is its total number of edges (Section 2). -/
@[expose]
def size : ℕ :=
  ∑ v : Fin B.numNodes, (B.kind v).outDegree

/-- Out-degree of a single node is bounded by `B.size`. -/
theorem outDegree_le_size (v : Fin B.numNodes) : (B.kind v).outDegree ≤ B.size :=
  Finset.single_le_sum (f := fun u : Fin B.numNodes => (B.kind u).outDegree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

/-- The set of variables `var(q)` labeling decision nodes reachable from `q` (including `q`). -/
def var (q : Fin B.numNodes) : Finset (Fin n) :=
  match h : B.kind q with
  | .sink0 => ∅
  | .sink1 => ∅
  | .decision x q1 q0 =>
    have hlt1 : q1.val < q.val := B.isDag q q1 (by rw [h]; simp)
    have hlt0 : q0.val < q.val := B.isDag q q0 (by rw [h]; simp)
    insert x (var q1 ∪ var q0)
  | .orNode cs =>
    cs.attach.foldr (fun ⟨c, hc⟩ acc =>
      have hlt : c.val < q.val := B.isDag q c (by rw [h]; exact hc)
      var c ∪ acc) ∅
termination_by q.val

/-- Helper for folding over an attached list when the step ignores the membership proof. -/
private theorem foldr_attach_eq {α β : Type*} (l : List α) (f : α → β → β) (init : β) :
    l.attach.foldr (fun x acc => f x.1 acc) init = l.foldr f init := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.foldr_cons, List.foldr_map]
    exact congrArg (f a) ih

/-- Membership in a `foldr` union over a list. -/
private theorem mem_foldr_union {α β : Type*} [DecidableEq β] (l : List α) (f : α → Finset β)
    (y : β) : y ∈ l.foldr (fun x acc => f x ∪ acc) ∅ ↔ ∃ a ∈ l, y ∈ f a := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Unfolding equation for `B.var` at `sink0`. -/
@[simp]
theorem var_zeroSink : B.var B.zeroSink = ∅ := by
  rw [var]
  split <;> rename_i h <;> rw [B.kind_zeroSink] at h <;> cases h

/-- Unfolding equation for `B.var` at `sink1`. -/
@[simp]
theorem var_oneSink : B.var B.oneSink = ∅ := by
  rw [var]
  split <;> rename_i h <;> rw [B.kind_oneSink] at h <;> cases h

/-- Unfolding equation for `B.var` at a decision node. -/
theorem var_decision {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) :
    B.var q = insert x (B.var q1 ∪ B.var q0) := by
  conv_lhs => rw [var]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  rfl

/-- Unfolding equation for `B.var` at a `∨`-node. -/
theorem var_orNode {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) :
    B.var q = cs.foldr (fun c acc => B.var c ∪ acc) ∅ := by
  conv_lhs => rw [var]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  exact foldr_attach_eq cs (fun c acc => B.var c ∪ acc) ∅

/-- Membership characterization for `B.var` at a `∨`-node. -/
theorem mem_var_orNode {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) (x : Fin n) :
    x ∈ B.var q ↔ ∃ c ∈ cs, x ∈ B.var c := by
  rw [B.var_orNode hk, mem_foldr_union]

/-- Variables of any child are contained in the variables of its parent. -/
theorem var_subset_of_mem_children {q c : Fin B.numNodes} (hc : c ∈ (B.kind q).children) :
    B.var c ⊆ B.var q := by
  cases hk : B.kind q with
  | sink0 => rw [hk] at hc; simp [NodeKind.children] at hc
  | sink1 => rw [hk] at hc; simp [NodeKind.children] at hc
  | decision x q1 q0 =>
    rw [hk] at hc
    simp only [NodeKind.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [B.var_decision hk]
    rcases hc with rfl | rfl
    · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    · exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
  | orNode cs =>
    rw [hk] at hc
    intro y hy
    exact (B.mem_var_orNode hk y).mpr ⟨c, hc, hy⟩

/-- The set of strict descendants `desc(q)` of a node `q` (Section 5.1). -/
def descendants (q : Fin B.numNodes) : Finset (Fin B.numNodes) :=
  (B.kind q).children.attach.foldr (fun ⟨c, hc⟩ acc =>
    have _hlt : c.val < q.val := B.isDag q c hc
    insert c (descendants c ∪ acc)) ∅
termination_by q.val

/-- Unfolding equation for `B.descendants`. -/
theorem descendants_eq (q : Fin B.numNodes) :
    B.descendants q =
      (B.kind q).children.foldr (fun c acc => insert c (B.descendants c ∪ acc)) ∅ := by
  conv_lhs => rw [descendants]
  exact foldr_attach_eq (B.kind q).children (fun c acc => insert c (B.descendants c ∪ acc)) ∅

/-- Membership in `B.descendants q`. -/
theorem mem_descendants_iff (q u : Fin B.numNodes) :
    u ∈ B.descendants q ↔
      ∃ c ∈ (B.kind q).children, u = c ∨ u ∈ B.descendants c := by
  rw [B.descendants_eq q]
  induction (B.kind q).children with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_insert, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp, ih, or_assoc]

/-- Every strict descendant has strictly smaller topological index. -/
theorem lt_of_mem_descendants {q u : Fin B.numNodes} (hu : u ∈ B.descendants q) :
    u.val < q.val := by
  induction hq : q.val using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst hq
    obtain ⟨c, hc, huc⟩ := (B.mem_descendants_iff q u).mp hu
    rcases huc with rfl | huc
    · exact B.isDag q u hc
    · exact (ih c.val (B.isDag q c hc) huc rfl).trans (B.isDag q c hc)

/-- A node is never a strict descendant of itself. -/
theorem not_mem_descendants_self (q : Fin B.numNodes) : q ∉ B.descendants q :=
  fun h => Nat.lt_irrefl q.val (B.lt_of_mem_descendants h)

/-- Children are descendants. -/
theorem mem_descendants_of_mem_children {q c : Fin B.numNodes} (hc : c ∈ (B.kind q).children) :
    c ∈ B.descendants q :=
  (B.mem_descendants_iff q c).mpr ⟨c, hc, Or.inl rfl⟩

/-- Descendants are transitive. -/
theorem mem_descendants_trans {q c u : Fin B.numNodes}
    (hc : c ∈ B.descendants q) (hu : u ∈ B.descendants c) : u ∈ B.descendants q := by
  induction hq : q.val using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst hq
    obtain ⟨d, hd, hcd⟩ := (B.mem_descendants_iff q c).mp hc
    rcases hcd with rfl | hcd
    · exact (B.mem_descendants_iff q u).mpr ⟨c, hd, Or.inr hu⟩
    · exact (B.mem_descendants_iff q u).mpr
        ⟨d, hd, Or.inr (ih d.val (B.isDag q d hd) hcd rfl)⟩

/-- Sinks have no descendants. -/
@[simp]
theorem descendants_zeroSink : B.descendants B.zeroSink = ∅ := by
  rw [B.descendants_eq, B.kind_zeroSink]; rfl

/-- The `1`-sink has no descendants. -/
@[simp]
theorem descendants_oneSink : B.descendants B.oneSink = ∅ := by
  rw [B.descendants_eq, B.kind_oneSink]; rfl

/-- Evaluate the Boolean function rooted at node `q` on a total assignment `α : Fin n → Bool`. -/
def evalNode (q : Fin B.numNodes) (α : Fin n → Bool) : Bool :=
  match h : B.kind q with
  | .sink0 => false
  | .sink1 => true
  | .decision x q1 q0 =>
    have hlt1 : q1.val < q.val := B.isDag q q1 (by rw [h]; simp)
    have hlt0 : q0.val < q.val := B.isDag q q0 (by rw [h]; simp)
    if α x then evalNode q1 α else evalNode q0 α
  | .orNode cs =>
    cs.attach.any fun ⟨c, hc⟩ =>
      have hlt : c.val < q.val := B.isDag q c (by rw [h]; exact hc)
      evalNode c α
termination_by q.val

@[simp]
theorem evalNode_zeroSink (α : Fin n → Bool) : B.evalNode B.zeroSink α = false := by
  rw [evalNode]
  split <;> rename_i h <;> rw [B.kind_zeroSink] at h <;> cases h

@[simp]
theorem evalNode_oneSink (α : Fin n → Bool) : B.evalNode B.oneSink α = true := by
  rw [evalNode]
  split <;> rename_i h <;> rw [B.kind_oneSink] at h <;> cases h

/-- Unfolding equation for `evalNode` at a decision node. -/
theorem evalNode_decision {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) (α : Fin n → Bool) :
    B.evalNode q α = if α x then B.evalNode q1 α else B.evalNode q0 α := by
  conv_lhs => rw [evalNode]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  rfl

/-- Helper for `List.any` over an attached list. -/
private theorem any_attach_eq {α : Type*} (l : List α) (f : α → Bool) :
    (l.attach.any fun x => f x.1) = l.any f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.any_cons, List.any_map]
    exact congrArg (f a || ·) ih

/-- Congruence for `List.any`. -/
private theorem list_any_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- Unfolding equation for `evalNode` at a `∨`-node. -/
theorem evalNode_orNode {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) (α : Fin n → Bool) :
    B.evalNode q α = cs.any fun c => B.evalNode c α := by
  conv_lhs => rw [evalNode]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  exact any_attach_eq cs (fun c => B.evalNode c α)

/-- Evaluation at `q` depends only on the variables in `B.var q`. -/
theorem evalNode_congr_var (q : Fin B.numNodes) {α β : Fin n → Bool}
    (h : ∀ x ∈ B.var q, α x = β x) : B.evalNode q α = B.evalNode q β := by
  induction hq : q.val using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst hq
    cases hk : B.kind q with
    | sink0 =>
      rw [(B.sink0_iff q).mp hk, evalNode_zeroSink, evalNode_zeroSink]
    | sink1 =>
      rw [(B.sink1_iff q).mp hk, evalNode_oneSink, evalNode_oneSink]
    | decision x q1 q0 =>
      rw [B.evalNode_decision hk, B.evalNode_decision hk]
      have hx : α x = β x := h x (by rw [B.var_decision hk]; exact Finset.mem_insert_self _ _)
      rw [hx]
      have h1lt : q1.val < q.val := B.isDag q q1 (by rw [hk]; simp [NodeKind.children])
      have h0lt : q0.val < q.val := B.isDag q q0 (by rw [hk]; simp [NodeKind.children])
      have h1 : B.evalNode q1 α = B.evalNode q1 β :=
        ih q1.val h1lt q1 (fun y hy =>
          h y (B.var_subset_of_mem_children (c := q1) (by rw [hk]; simp [NodeKind.children]) hy))
          rfl
      have h0 : B.evalNode q0 α = B.evalNode q0 β :=
        ih q0.val h0lt q0 (fun y hy =>
          h y (B.var_subset_of_mem_children (c := q0) (by rw [hk]; simp [NodeKind.children]) hy))
          rfl
      rw [h1, h0]
    | orNode cs =>
      rw [B.evalNode_orNode hk, B.evalNode_orNode hk]
      refine list_any_congr fun c hc => ?_
      have hlt : c.val < q.val := B.isDag q c (by rw [hk]; exact hc)
      exact ih c.val hlt c (fun y hy =>
        h y (B.var_subset_of_mem_children (c := c) (by rw [hk]; exact hc) hy)) rfl

/-- The Boolean function computed by `B` over `Fin n`. -/
@[expose]
def eval (α : Fin n → Bool) : Bool :=
  B.evalNode B.source α

/-- The set of models `mod(q) ⊆ {0, 1}^{var(q)}` of node `q` (Section 2). -/
@[expose]
def mods (q : Fin B.numNodes) : Finset (PartialAssign n) :=
  Finset.univ.filter fun α : PartialAssign n =>
    assignDomain α = B.var q ∧ B.evalNode q (toTotalAssign α) = true

/-- Total number of models `|B⁻¹(1)|` of `B` over all `n` Boolean variables. -/
@[expose]
def modelCount : ℕ :=
  (Finset.univ.filter fun α : Fin n → Bool => B.eval α = true).card

/-- `modelCount` equals the cardinality of the accepting filter of any extensionally equal
Boolean function. -/
theorem modelCount_eq_card_filter_of_eval {f : (Fin n → Bool) → Bool}
    (hf : ∀ α, B.eval α = f α) :
    B.modelCount = (Finset.univ.filter fun α : Fin n → Bool => f α = true).card := by
  unfold modelCount
  congr 1; ext α; simp [hf]

/-- Semantically equivalent nBDDs have the same `modelCount`. -/
theorem modelCount_eq_of_eval_eq {B' : NBDD n} (heq : ∀ α, B.eval α = B'.eval α) :
    B.modelCount = B'.modelCount := by
  exact B.modelCount_eq_card_filter_of_eval heq

/-- `B.modelCount` is at most `2 ^ n`. -/
theorem modelCount_le_two_pow : B.modelCount ≤ 2 ^ n := by
  have h := Finset.card_le_univ (Finset.univ.filter fun α : Fin n → Bool => B.eval α = true)
  simpa [modelCount, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

@[simp]
theorem mem_mods {q : Fin B.numNodes} {α : PartialAssign n} :
    α ∈ B.mods q ↔ assignDomain α = B.var q ∧ B.evalNode q (toTotalAssign α) = true := by
  simp [mods]

@[simp]
theorem mods_zeroSink : B.mods B.zeroSink = ∅ := by
  ext α
  simp

@[simp]
theorem mods_oneSink : B.mods B.oneSink = {emptyAssign n} := by
  ext α
  simp only [mem_mods, var_oneSink, evalNode_oneSink, and_true, Finset.mem_singleton]
  constructor
  · intro h
    exact partialAssign_ext_of_domain h (assignDomain_emptyAssign n) fun _ hx => absurd hx (by simp)
  · rintro rfl
    exact assignDomain_emptyAssign n

/-- When `B.var B.source = univ`, `|mod(q_source)|` equals `B.modelCount`. -/
theorem card_mods_source_eq_modelCount (hvar : B.var B.source = Finset.univ) :
    (B.mods B.source).card = B.modelCount := by
  refine Finset.card_bij (fun α _ => toTotalAssign α) ?_ ?_ ?_
  · intro α hα
    rw [mem_mods] at hα
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hα.2⟩
  · intro α hα β hβ hEq
    rw [mem_mods, hvar] at hα hβ
    rw [← ofTotalAssign_toTotalAssign hα.1, ← ofTotalAssign_toTotalAssign hβ.1, hEq]
  · intro β hβ
    rw [Finset.mem_filter] at hβ
    refine ⟨ofTotalAssign Finset.univ β, ?_, ?_⟩
    · rw [mem_mods, hvar]
      refine ⟨assignDomain_ofTotalAssign _ _, ?_⟩
      have htot : toTotalAssign (ofTotalAssign Finset.univ β) = β := by
        funext x; simp [toTotalAssign, ofTotalAssign]
      rw [htot]
      exact hβ.2
    · funext x; simp [toTotalAssign, ofTotalAssign]

/-! ### Read-once (`IsFree`), `0`-reduced, alternating, and `1`-complete properties -/

/-- An nBDD is *free* (read-once, an nFBDD) when no variable appears more than once along any
path: equivalently, for every decision node `ite(x, q₁, q₀)`, `x ∉ var(q₁)` and `x ∉ var(q₀)`. -/
@[expose]
def IsFree : Prop :=
  ∀ (q : Fin B.numNodes) (x : Fin n) (q1 q0 : Fin B.numNodes),
    B.kind q = .decision x q1 q0 → x ∉ B.var q1 ∧ x ∉ B.var q0

/-- An nBDD is *`0`-reduced* when no decision node has both children equal to the `0`-sink and no
`∨`-node has empty children list or has the `0`-sink among its children (Section 2). -/
@[expose]
def IsZeroReduced : Prop :=
  (∀ (q : Fin B.numNodes) (x : Fin n) (q1 q0 : Fin B.numNodes),
    B.kind q = .decision x q1 q0 → ¬(q1 = B.zeroSink ∧ q0 = B.zeroSink)) ∧
  (∀ (q : Fin B.numNodes) (cs : List (Fin B.numNodes)),
    B.kind q = .orNode cs → cs ≠ [] ∧ B.zeroSink ∉ cs)

/-- An nBDD is *alternating* when its source is a `∨`-node, every `∨`-node has only decision
nodes as children, and every decision node has only `∨`-nodes or sinks as children (Section 2). -/
@[expose]
def IsAlternating : Prop :=
  (B.kind B.source).isOr = true ∧
  (∀ (q : Fin B.numNodes) (cs : List (Fin B.numNodes)),
    B.kind q = .orNode cs → ∀ c ∈ cs, (B.kind c).isDecision = true) ∧
  (∀ (q : Fin B.numNodes) (x : Fin n) (q1 q0 : Fin B.numNodes),
    B.kind q = .decision x q1 q0 →
      ((B.kind q1).isOr = true ∨ (B.kind q1).isSink = true) ∧
      ((B.kind q0).isOr = true ∨ (B.kind q0).isSink = true))

/-- An nBDD is *`1`-complete* when `var(source) = univ` and every non-`0`-sink child matches the
expected variable set: for a decision node `ite(x, q₁, q₀)`, every non-`0`-sink child `q_b` has
`var(q_b) = var(q) \ {x}`, and for a `∨`-node `q`, every child `c` has `var(c) = var(q)`. -/
@[expose]
def IsOneComplete : Prop :=
  B.var B.source = Finset.univ ∧
  (∀ (q : Fin B.numNodes) (x : Fin n) (q1 q0 : Fin B.numNodes),
    B.kind q = .decision x q1 q0 →
      (q1 ≠ B.zeroSink → B.var q1 = (B.var q).erase x) ∧
      (q0 ≠ B.zeroSink → B.var q0 = (B.var q).erase x)) ∧
  (∀ (q : Fin B.numNodes) (cs : List (Fin B.numNodes)),
    B.kind q = .orNode cs → ∀ c ∈ cs, B.var c = B.var q)

/-- Every path in a free nBDD tests every variable at most once (explicit path predicate). -/
def IsValidPath : List (Fin B.numNodes) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => v ∈ (B.kind u).children ∧ IsValidPath (v :: rest)

/-- Variables tested by decision nodes along a path. -/
def pathVars : List (Fin B.numNodes) → List (Fin n)
  | [] => []
  | u :: rest =>
    match B.kind u with
    | .decision x _ _ => x :: pathVars rest
    | _ => pathVars rest

/-- Every variable occurring in `pathVars (u :: rest)` belongs to `B.var u`. -/
theorem mem_var_of_mem_pathVars {u : Fin B.numNodes} {rest : List (Fin B.numNodes)}
    (hp : B.IsValidPath (u :: rest)) {x : Fin n} (hx : x ∈ B.pathVars (u :: rest)) :
    x ∈ B.var u := by
  induction rest generalizing u with
  | nil =>
    cases hk : B.kind u with
    | sink0 => simp [pathVars, hk] at hx
    | sink1 => simp [pathVars, hk] at hx
    | decision y q1 q0 =>
      simp only [pathVars, hk, List.mem_singleton] at hx
      subst hx
      rw [B.var_decision hk]
      exact Finset.mem_insert_self _ _
    | orNode cs => simp [pathVars, hk] at hx
  | cons v t ih =>
    obtain ⟨huv, hvt⟩ := hp
    cases hk : B.kind u with
    | sink0 =>
      simp only [pathVars, hk] at hx
      exact B.var_subset_of_mem_children huv (ih hvt hx)
    | sink1 =>
      simp only [pathVars, hk] at hx
      exact B.var_subset_of_mem_children huv (ih hvt hx)
    | decision y q1 q0 =>
      simp only [pathVars, hk, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [B.var_decision hk]; exact Finset.mem_insert_self _ _
      · exact B.var_subset_of_mem_children huv (ih hvt hx)
    | orNode cs =>
      simp only [pathVars, hk] at hx
      exact B.var_subset_of_mem_children huv (ih hvt hx)

/-- `B.IsFree` implies every valid path tests each variable at most once (`Nodup`). -/
theorem nodup_pathVars_of_isFree (hfree : B.IsFree) :
    ∀ {p : List (Fin B.numNodes)}, B.IsValidPath p → (B.pathVars p).Nodup
  | [], h => False.elim h
  | [u], _ => by
    cases hk : B.kind u <;> simp [pathVars, hk]
  | u :: v :: rest, ⟨huv, hvt⟩ => by
    have ih := nodup_pathVars_of_isFree hfree hvt
    cases hk : B.kind u with
    | sink0 => simpa [pathVars, hk] using ih
    | sink1 => simpa [pathVars, hk] using ih
    | orNode cs => simpa [pathVars, hk] using ih
    | decision x q1 q0 =>
      simp only [pathVars, hk, List.nodup_cons]
      refine ⟨fun hx => ?_, ih⟩
      have hxv : x ∈ B.var v := B.mem_var_of_mem_pathVars hvt hx
      rw [hk] at huv
      simp only [NodeKind.children, List.mem_cons, List.not_mem_nil, or_false] at huv
      have ⟨h1, h0⟩ := hfree u x q1 q0 hk
      rcases huv with rfl | rfl
      · exact h1 hxv
      · exact h0 hxv

/-! ### Bridge to `Cslib.BranchingPrograms.NBP` -/

/-- Wires leaving node `k` (with `k < m`) in the `Cslib.BranchingPrograms.NBP` translation:
the `0`-sink has no wires, the `1`-sink has a rectifier to the target `0`, a decision node
`ite(x, q₁, q₀)` has contacts `(x, true) ↦ q₁ + 1` and `(x, false) ↦ q₀ + 1`, and a `∨`-node has
rectifiers to `c + 1` for each child `c`. -/
def nodeToNBPWires (k : ℕ) (hk : k < B.numNodes) :
    List (Cslib.BranchingPrograms.NBP.Wire (Fin n) Bool (k + 1)) :=
  match h : B.kind ⟨k, hk⟩ with
  | .sink0 => []
  | .sink1 => [⟨0, none⟩]
  | .decision x q1 q0 =>
    have h1 : q1.val < k := B.isDag ⟨k, hk⟩ q1 (by rw [h]; simp [NodeKind.children])
    have h0 : q0.val < k := B.isDag ⟨k, hk⟩ q0 (by rw [h]; simp [NodeKind.children])
    [⟨⟨q1.val + 1, Nat.succ_lt_succ h1⟩, some (x, true)⟩,
     ⟨⟨q0.val + 1, Nat.succ_lt_succ h0⟩, some (x, false)⟩]
  | .orNode cs =>
    cs.attach.map fun ⟨c, hc⟩ =>
      have hlt : c.val < k := B.isDag ⟨k, hk⟩ c (by rw [h]; exact hc)
      ⟨⟨c.val + 1, Nat.succ_lt_succ hlt⟩, none⟩

/-- Build the prefix `NBP` containing the target `0` and nodes `0, ..., k - 1` of `B`. -/
def prefixToCslibNBP : (k : ℕ) → k ≤ B.numNodes →
    Cslib.BranchingPrograms.NBP (Fin n) Bool (k + 1)
  | 0, _ => .target
  | k + 1, hk =>
    .node (prefixToCslibNBP k (Nat.le_of_succ_le hk)) (B.nodeToNBPWires k hk)

/-- Translate an `NBDD n` to a `Cslib.BranchingPrograms.NBP (Fin n) Bool` by adding a source
rectifier pointing to `B.source`. -/
def toCslibNBP : Cslib.BranchingPrograms.NBP (Fin n) Bool (B.numNodes + 2) :=
  .node (B.prefixToCslibNBP B.numNodes le_rfl) [⟨B.source.succ, none⟩]

private theorem paths_prefixToCslibNBP_pos_iff (α : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ B.numNodes) (v : Fin B.numNodes) (hv : v.val < k),
      (B.prefixToCslibNBP k hk).paths α ⟨v.val + 1, Nat.succ_lt_succ hv⟩ ≠ 0 ↔
        B.evalNode v α = true
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | k + 1, hk, v, hv => by
    by_cases hlt : v.val < k
    · have hcast : (⟨v.val + 1, Nat.succ_lt_succ hv⟩ : Fin (k + 2)) =
          (⟨v.val + 1, Nat.succ_lt_succ hlt⟩ : Fin (k + 1)).castSucc := by ext; rfl
      rw [prefixToCslibNBP, hcast, Cslib.BranchingPrograms.NBP.paths_node_castSucc]
      exact paths_prefixToCslibNBP_pos_iff α k (Nat.le_of_succ_le hk) v hlt
    · have heq : v.val = k := by omega
      have hv_eq : v = ⟨k, hk⟩ := Fin.ext heq
      have hlast : (⟨v.val + 1, Nat.succ_lt_succ hv⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
        ext; simp [heq]
      rw [prefixToCslibNBP, hlast, Cslib.BranchingPrograms.NBP.paths_node_last]
      subst hv_eq
      unfold nodeToNBPWires
      split <;> rename_i hkind
      · have h0 := (B.sink0_iff ⟨k, hk⟩).mp hkind
        rw [h0, evalNode_zeroSink]
        simp
      · have h1 := (B.sink1_iff ⟨k, hk⟩).mp hkind
        rw [h1, evalNode_oneSink]
        simp [Cslib.BranchingPrograms.NBP.Wire.on]
      · rename_i x q1 q0
        rw [B.evalNode_decision hkind]
        have h1lt : q1.val < k := B.isDag ⟨k, hk⟩ q1 (by rw [hkind]; simp [NodeKind.children])
        have h0lt : q0.val < k := B.isDag ⟨k, hk⟩ q0 (by rw [hkind]; simp [NodeKind.children])
        cases hax : α x with
        | true =>
          simp only [List.filter_cons, Cslib.BranchingPrograms.NBP.Wire.on, Option.all_some,
            hax, decide_true, Bool.true_eq_false, decide_false, List.filter_nil, List.map_cons,
            List.sum_cons, ↓reduceIte, Bool.false_eq_true, List.map_nil, List.sum_nil, add_zero]
          exact paths_prefixToCslibNBP_pos_iff α k (Nat.le_of_succ_le hk) q1 h1lt
        | false =>
          simp only [List.filter_cons, Cslib.BranchingPrograms.NBP.Wire.on, Option.all_some,
            hax, Bool.false_eq_true, decide_false, decide_true, List.filter_nil, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, add_zero, ↓reduceIte]
          exact paths_prefixToCslibNBP_pos_iff α k (Nat.le_of_succ_le hk) q0 h0lt
      · rename_i cs
        rw [B.evalNode_orNode hkind]
        have hfilt :
            (cs.attach.map (fun ⟨c, hc⟩ =>
              (⟨⟨c.val + 1, Nat.succ_lt_succ (B.isDag ⟨k, hk⟩ c (by rw [hkind]; exact hc))⟩,
                none⟩ : Cslib.BranchingPrograms.NBP.Wire (Fin n) Bool (k + 1)))).filter
              (·.on α) =
            cs.attach.map (fun ⟨c, hc⟩ =>
              ⟨⟨c.val + 1, Nat.succ_lt_succ (B.isDag ⟨k, hk⟩ c (by rw [hkind]; exact hc))⟩,
                none⟩) :=
          List.filter_eq_self.mpr fun w hw => by
            obtain ⟨⟨c, hc⟩, -, rfl⟩ := List.mem_map.mp hw
            rfl
        rw [hfilt, List.map_map, ne_eq, List.sum_eq_zero_iff]
        push Not
        constructor
        · rintro ⟨m, hm, hmne⟩
          obtain ⟨⟨c, hc⟩, -, rfl⟩ := List.mem_map.mp hm
          simp only [Function.comp_apply] at hmne
          have hlt : c.val < k := B.isDag ⟨k, hk⟩ c (by rw [hkind]; exact hc)
          have hev := (paths_prefixToCslibNBP_pos_iff α k (Nat.le_of_succ_le hk) c hlt).mp hmne
          exact List.any_eq_true.mpr ⟨c, hc, hev⟩
        · intro hany
          obtain ⟨c, hc, hev⟩ := List.any_eq_true.mp hany
          have hlt : c.val < k := B.isDag ⟨k, hk⟩ c (by rw [hkind]; exact hc)
          have hne := (paths_prefixToCslibNBP_pos_iff α k (Nat.le_of_succ_le hk) c hlt).mpr hev
          exact ⟨_, List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, hne⟩

/-- Semantic bridge: `B.toCslibNBP` accepts `α` in `Cslib.BranchingPrograms.NBP` if and only if
`B.eval α = true`. -/
theorem accepts_toCslibNBP_iff (α : Fin n → Bool) :
    B.toCslibNBP.Accepts α ↔ B.eval α = true := by
  simp only [Cslib.BranchingPrograms.NBP.Accepts, toCslibNBP,
    Cslib.BranchingPrograms.NBP.pathCount, List.filter_cons, Cslib.BranchingPrograms.NBP.Wire.on,
    Option.all_none, List.filter_nil, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, eval]
  have hsucc : B.source.succ = ⟨B.source.val + 1, Nat.succ_lt_succ B.source.isLt⟩ := by
    ext; simp [Fin.val_succ]
  rw [hsucc]
  exact B.paths_prefixToCslibNBP_pos_iff α B.numNodes le_rfl B.source B.source.isLt

end NBDD

/-! ### Normalized (`1`-complete, `0`-reduced, alternating) nFBDDs and layers -/

/-- A `1`-complete, `0`-reduced, alternating nFBDD over `n ≥ 1` variables (Section 2). -/
@[ext]
structure NormalNFBDD (n : ℕ) : Type extends NBDD n where
  /-- There is at least one Boolean variable (`n ≥ 1`). -/
  n_pos : 0 < n
  /-- Read-once property: no variable is tested twice on any path. -/
  isFree : toNBDD.IsFree
  /-- `0`-reduced property: no dead decision nodes or `∨`-nodes with `0`-sink / empty children. -/
  isZeroReduced : toNBDD.IsZeroReduced
  /-- Alternating property: `∨`-nodes and decision nodes strictly alternate, with `∨`-source. -/
  isAlternating : toNBDD.IsAlternating
  /-- `1`-complete property: every path to `1`-sink tests all variables. -/
  isOneComplete : toNBDD.IsOneComplete

namespace NormalNFBDD

variable {n : ℕ} (B : NormalNFBDD n)

/-- The layer index of a node `q` in `L₀, L₁, ..., L_{2n}` (Section 2):
sinks lie in `L₀`, decision nodes lie in `L_{2|var(q)| - 1}`, and `∨`-nodes lie in
`L_{2|var(q)|}`. -/
@[expose]
def layer (q : Fin B.numNodes) : ℕ :=
  match B.kind q with
  | .sink0 => 0
  | .sink1 => 0
  | .decision _ _ _ => 2 * (B.var q).card - 1
  | .orNode _ => 2 * (B.var q).card

/-- The `i`-th layer `L_i` (restricted to non-`0`-sink nodes for `i > 0`, and `{0-sink, 1-sink}`
for `i = 0`). -/
@[expose]
def layerNodes (i : ℕ) : Finset (Fin B.numNodes) :=
  Finset.univ.filter fun q => B.layer q = i

@[simp]
theorem layer_zeroSink : B.layer B.zeroSink = 0 := by
  simp [layer, B.kind_zeroSink]

@[simp]
theorem layer_oneSink : B.layer B.oneSink = 0 := by
  simp [layer, B.kind_oneSink]

/-- For a decision node `q`, `B.layer q = 2 * |var(q)| - 1`. -/
theorem layer_decision {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) : B.layer q = 2 * (B.var q).card - 1 := by
  simp [layer, hk]

/-- For a `∨`-node `q`, `B.layer q = 2 * |var(q)|`. -/
theorem layer_orNode {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) : B.layer q = 2 * (B.var q).card := by
  simp [layer, hk]

/-- The source node of a `NormalNFBDD` is not the `0`-sink. -/
theorem source_ne_zeroSink : B.source ≠ B.zeroSink := by
  intro h
  have hor := B.isAlternating.1
  rw [h, B.kind_zeroSink] at hor
  simp [NodeKind.isOr] at hor

/-- Every decision node has `|var(q)| ≥ 1`. -/
theorem card_var_pos_of_decision {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) : 0 < (B.var q).card := by
  rw [B.var_decision hk]
  exact Finset.card_pos.mpr ⟨x, Finset.mem_insert_self _ _⟩

/-- Every `∨`-node has `|var(q)| ≥ 1`. -/
theorem card_var_pos_of_orNode {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) : 0 < (B.var q).card := by
  obtain ⟨hne, _⟩ := B.isZeroReduced.2 q cs hk
  obtain ⟨c, cs', hcs⟩ := List.exists_cons_of_ne_nil hne
  have hc : c ∈ cs := by rw [hcs]; exact List.mem_cons_self
  have hdec := B.isAlternating.2.1 q cs hk c hc
  cases hkc : B.kind c with
  | sink0 => simp [hkc, NodeKind.isDecision] at hdec
  | sink1 => simp [hkc, NodeKind.isDecision] at hdec
  | orNode _ => simp [hkc, NodeKind.isDecision] at hdec
  | decision x q1 q0 =>
    have hveq := B.isOneComplete.2.2 q cs hk c hc
    rw [← hveq]
    exact B.card_var_pos_of_decision hkc

/-- `B.layer q = 0` iff `q` is a sink (`0`-sink or `1`-sink). -/
theorem layer_eq_zero_iff (q : Fin B.numNodes) :
    B.layer q = 0 ↔ q = B.zeroSink ∨ q = B.oneSink := by
  cases hk : B.kind q with
  | sink0 => simp [layer, (B.sink0_iff q).mp hk]
  | sink1 => simp [layer, (B.sink1_iff q).mp hk]
  | decision x q1 q0 =>
    have hpos := B.card_var_pos_of_decision hk
    have hne0 : q ≠ B.zeroSink := fun h => by rw [h, B.kind_zeroSink] at hk; cases hk
    have hne1 : q ≠ B.oneSink := fun h => by rw [h, B.kind_oneSink] at hk; cases hk
    simp only [layer, hk, hne0, hne1, or_self, iff_false]
    omega
  | orNode cs =>
    have hpos := B.card_var_pos_of_orNode hk
    have hne0 : q ≠ B.zeroSink := fun h => by rw [h, B.kind_zeroSink] at hk; cases hk
    have hne1 : q ≠ B.oneSink := fun h => by rw [h, B.kind_oneSink] at hk; cases hk
    simp only [layer, hk, hne0, hne1, or_self, iff_false]
    omega

/-- Every node lies in layer `≤ 2 * n`. -/
theorem layer_le_two_mul_n (q : Fin B.numNodes) : B.layer q ≤ 2 * n := by
  have hcard : (B.var q).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (B.var q)
  cases hk : B.kind q <;> simp only [layer, hk] <;> omega

/-- The source node lies in layer `2 * n`. -/
theorem layer_source : B.layer B.source = 2 * n := by
  have hor := B.isAlternating.1
  cases hk : B.kind B.source with
  | sink0 => simp [hk, NodeKind.isOr] at hor
  | sink1 => simp [hk, NodeKind.isOr] at hor
  | decision _ _ _ => simp [hk, NodeKind.isOr] at hor
  | orNode cs =>
    simp [layer, hk, B.isOneComplete.1]

/-- For a decision node `q = ite(x, q₁, q₀)`, every non-`0`-sink child lies in layer
`B.layer q - 1`. -/
theorem layer_child_of_decision {q q1 q0 c : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) (hc : c = q1 ∨ c = q0) (hc0 : c ≠ B.zeroSink) :
    B.layer c + 1 = B.layer q := by
  have hxmem : x ∈ B.var q := by rw [B.var_decision hk]; exact Finset.mem_insert_self _ _
  have hvar : B.var c = (B.var q).erase x := by
    rcases hc with hc | hc
    · subst hc; exact (B.isOneComplete.2.1 q x c q0 hk).1 hc0
    · subst hc; exact (B.isOneComplete.2.1 q x q1 c hk).2 hc0
  have hcard : (B.var c).card + 1 = (B.var q).card := by
    rw [hvar, Finset.card_erase_add_one hxmem]
  have halt : (B.kind c).isOr = true ∨ (B.kind c).isSink = true := by
    rcases hc with hc | hc
    · subst hc; exact (B.isAlternating.2.2 q x c q0 hk).1
    · subst hc; exact (B.isAlternating.2.2 q x q1 c hk).2
  cases hkc : B.kind c with
  | sink0 => exact absurd ((B.sink0_iff c).mp hkc) hc0
  | sink1 =>
    have hc1 : c = B.oneSink := (B.sink1_iff c).mp hkc
    rw [hc1, B.var_oneSink, Finset.card_empty] at hcard
    simp only [layer, hk, hkc]
    omega
  | decision _ _ _ => simp [hkc, NodeKind.isOr, NodeKind.isSink] at halt
  | orNode _ =>
    simp only [layer, hk, hkc]
    omega

/-- For a `∨`-node `q`, every child `c` lies in layer `B.layer q - 1`. -/
theorem layer_child_of_orNode {q c : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) (hc : c ∈ cs) :
    B.layer c + 1 = B.layer q := by
  have hdec := B.isAlternating.2.1 q cs hk c hc
  have hvar := B.isOneComplete.2.2 q cs hk c hc
  have hpos := B.card_var_pos_of_orNode hk
  cases hkc : B.kind c with
  | sink0 => simp [hkc, NodeKind.isDecision] at hdec
  | sink1 => simp [hkc, NodeKind.isDecision] at hdec
  | orNode _ => simp [hkc, NodeKind.isDecision] at hdec
  | decision x q1 q0 =>
    simp only [layer, hk, hkc, hvar]
    omega

/-- Odd layers contain only decision nodes. -/
theorem isDecision_of_layer_odd {q : Fin B.numNodes} (hodd : B.layer q % 2 = 1) :
    (B.kind q).isDecision = true := by
  cases hk : B.kind q with
  | sink0 => simp [layer, hk] at hodd
  | sink1 => simp [layer, hk] at hodd
  | decision _ _ _ => rfl
  | orNode _ => simp [layer, hk] at hodd

/-- Positive even layers contain only `∨`-nodes. -/
theorem isOr_of_layer_even_pos {q : Fin B.numNodes} (hpos : 0 < B.layer q)
    (heven : B.layer q % 2 = 0) : (B.kind q).isOr = true := by
  cases hk : B.kind q with
  | sink0 => simp [layer, hk] at hpos
  | sink1 => simp [layer, hk] at hpos
  | decision x q1 q0 =>
    have hcard := B.card_var_pos_of_decision hk
    simp only [layer, hk] at heven
    omega
  | orNode _ => rfl

/-- Every node in a positive layer has out-degree at least `1`. -/
theorem one_le_outDegree_of_layer_pos {q : Fin B.numNodes} (hpos : 0 < B.layer q) :
    1 ≤ (B.kind q).outDegree := by
  cases hk : B.kind q with
  | sink0 => simp [layer, hk] at hpos
  | sink1 => simp [layer, hk] at hpos
  | decision _ _ _ => simp [NodeKind.outDegree]
  | orNode cs =>
    have hne := (B.isZeroReduced.2 q cs hk).1
    exact List.length_pos_of_ne_nil hne

/-- The number of non-sink nodes (`layer > 0`) is at most `B.size` (edge count). -/
theorem card_posLayer_le_size :
    (Finset.univ.filter fun q : Fin B.numNodes => 0 < B.layer q).card ≤ B.size := by
  calc (Finset.univ.filter fun q : Fin B.numNodes => 0 < B.layer q).card
      = ∑ _q ∈ Finset.univ.filter (fun q : Fin B.numNodes => 0 < B.layer q), 1 := by simp
    _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin B.numNodes => 0 < B.layer q),
          (B.kind q).outDegree :=
        Finset.sum_le_sum fun q hq =>
          B.one_le_outDegree_of_layer_pos (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q : Fin B.numNodes, (B.kind q).outDegree :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Every `NormalNFBDD` has `B.size ≥ 1`. -/
theorem one_le_size : 1 ≤ B.size := by
  have hsrc : 0 < B.layer B.source := by rw [B.layer_source]; have := B.n_pos; omega
  exact (B.one_le_outDegree_of_layer_pos hsrc).trans (B.outDegree_le_size B.source)

/-- Characterization of `mods` at a decision node `q = ite(x, q₁, q₀)`. -/
theorem mods_decision {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) :
    B.mods q =
      tensorAssign (B.mods q1) x true ∪ tensorAssign (B.mods q0) x false := by
  have hfree := B.isFree q x q1 q0 hk
  have hcomp := B.isOneComplete.2.1 q x q1 q0 hk
  have hxmem : x ∈ B.var q := by rw [B.var_decision hk]; exact Finset.mem_insert_self _ _
  ext α
  rw [Finset.mem_union,
    mem_tensorAssign_iff (fun β hβ => by rw [(B.mem_mods.mp hβ).1]; exact hfree.1),
    mem_tensorAssign_iff (fun β hβ => by rw [(B.mem_mods.mp hβ).1]; exact hfree.2),
    B.mem_mods]
  constructor
  · rintro ⟨hdom, hev⟩
    have hxs : (α x).isSome = true := mem_assignDomain.mp (hdom.symm ▸ hxmem)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hxs
    rw [B.evalNode_decision hk] at hev
    have htotx : toTotalAssign α x = b := by simp [toTotalAssign, hb]
    rw [htotx] at hev
    have hdom' : assignDomain (eraseAssign α x) = (B.var q).erase x := by
      rw [assignDomain_eraseAssign, hdom]
    cases b with
    | true =>
      left
      refine ⟨hb, ?_⟩
      simp only [ite_true] at hev
      have hq1ne : q1 ≠ B.zeroSink := fun h0 => by rw [h0, B.evalNode_zeroSink] at hev; cases hev
      rw [B.mem_mods, hdom', hcomp.1 hq1ne]
      refine ⟨rfl, ?_⟩
      rw [← hev]
      refine B.evalNode_congr_var q1 fun y hy => ?_
      have hyne : y ≠ x := fun h => hfree.1 (h ▸ hy)
      simp [toTotalAssign, eraseAssign, Function.update, hyne]
    | false =>
      right
      refine ⟨hb, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hev
      have hq0ne : q0 ≠ B.zeroSink := fun h0 => by rw [h0, B.evalNode_zeroSink] at hev; cases hev
      rw [B.mem_mods, hdom', hcomp.2 hq0ne]
      refine ⟨rfl, ?_⟩
      rw [← hev]
      refine B.evalNode_congr_var q0 fun y hy => ?_
      have hyne : y ≠ x := fun h => hfree.2 (h ▸ hy)
      simp [toTotalAssign, eraseAssign, Function.update, hyne]
  · rintro (⟨hx, hmem⟩ | ⟨hx, hmem⟩)
    · rw [B.mem_mods] at hmem
      have hq1ne : q1 ≠ B.zeroSink := fun h0 => by
        rw [h0, B.evalNode_zeroSink] at hmem; cases hmem.2
      have hdom : assignDomain α = B.var q := by
        have := congrArg (insert x) hmem.1
        rw [assignDomain_eraseAssign, hcomp.1 hq1ne, Finset.insert_erase hxmem,
          Finset.insert_erase (mem_assignDomain.mpr (by simp [hx]))] at this
        exact this
      refine ⟨hdom, ?_⟩
      rw [B.evalNode_decision hk]
      have htotx : toTotalAssign α x = true := by simp [toTotalAssign, hx]
      rw [htotx]
      simp only [↓reduceIte]
      rw [← hmem.2]
      refine B.evalNode_congr_var q1 fun y hy => ?_
      have hyne : y ≠ x := fun h => hfree.1 (h ▸ hy)
      simp [toTotalAssign, eraseAssign, Function.update, hyne]
    · rw [B.mem_mods] at hmem
      have hq0ne : q0 ≠ B.zeroSink := fun h0 => by
        rw [h0, B.evalNode_zeroSink] at hmem; cases hmem.2
      have hdom : assignDomain α = B.var q := by
        have := congrArg (insert x) hmem.1
        rw [assignDomain_eraseAssign, hcomp.2 hq0ne, Finset.insert_erase hxmem,
          Finset.insert_erase (mem_assignDomain.mpr (by simp [hx]))] at this
        exact this
      refine ⟨hdom, ?_⟩
      rw [B.evalNode_decision hk]
      have htotx : toTotalAssign α x = false := by simp [toTotalAssign, hx]
      rw [htotx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hmem.2]
      refine B.evalNode_congr_var q0 fun y hy => ?_
      have hyne : y ≠ x := fun h => hfree.2 (h ▸ hy)
      simp [toTotalAssign, eraseAssign, Function.update, hyne]

/-- For a decision node `q = ite(x, q₁, q₀)`, `|mod(q)| = |mod(q₁)| + |mod(q₀)|`. -/
theorem card_mods_decision {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) :
    (B.mods q).card = (B.mods q1).card + (B.mods q0).card := by
  have hfree := B.isFree q x q1 q0 hk
  rw [B.mods_decision hk, Finset.card_union_of_disjoint]
  · congr 1
    · refine Finset.card_image_of_injOn fun α hα β hβ hEq => ?_
      have := congrArg (fun γ => eraseAssign γ x) hEq
      rwa [eraseAssign_extendAssign (by rw [(B.mem_mods.mp hα).1]; exact hfree.1),
        eraseAssign_extendAssign (by rw [(B.mem_mods.mp hβ).1]; exact hfree.1)] at this
    · refine Finset.card_image_of_injOn fun α hα β hβ hEq => ?_
      have := congrArg (fun γ => eraseAssign γ x) hEq
      rwa [eraseAssign_extendAssign (by rw [(B.mem_mods.mp hα).1]; exact hfree.2),
        eraseAssign_extendAssign (by rw [(B.mem_mods.mp hβ).1]; exact hfree.2)] at this
  · rw [Finset.disjoint_left]
    intro α h1 h0
    obtain ⟨β1, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨β0, -, hEq⟩ := Finset.mem_image.mp h0
    have := congrFun hEq x
    simp [extendAssign] at this

/-- Characterization of `mods` at a `∨`-node `q`: union of `mods` of its children. -/
theorem mem_mods_orNode {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) (α : PartialAssign n) :
    α ∈ B.mods q ↔ ∃ c ∈ cs, α ∈ B.mods c := by
  simp only [B.mem_mods, B.evalNode_orNode hk, List.any_eq_true]
  constructor
  · rintro ⟨hdom, c, hc, hev⟩
    exact ⟨c, hc, by rw [hdom, B.isOneComplete.2.2 q cs hk c hc], hev⟩
  · rintro ⟨c, hc, hdom, hev⟩
    exact ⟨by rw [hdom, B.isOneComplete.2.2 q cs hk c hc], c, hc, hev⟩

/-- Every child of a `∨`-node has `mod(c) ⊆ mod(q)`. -/
theorem mods_subset_of_orNode {q c : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) (hc : c ∈ cs) : B.mods c ⊆ B.mods q :=
  fun α hα => (B.mem_mods_orNode hk α).mpr ⟨c, hc, hα⟩

/-- Every non-`0`-sink node of a `NormalNFBDD` has at least one model (`|mod(q)| ≥ 1`). -/
theorem card_mods_pos {q : Fin B.numNodes} (hq : q ≠ B.zeroSink) : 0 < (B.mods q).card := by
  induction hqval : q.val using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst hqval
    cases hk : B.kind q with
    | sink0 => exact absurd ((B.sink0_iff q).mp hk) hq
    | sink1 =>
      rw [(B.sink1_iff q).mp hk, B.mods_oneSink, Finset.card_singleton]
      exact Nat.zero_lt_one
    | decision x q1 q0 =>
      rw [B.card_mods_decision hk]
      have hne := B.isZeroReduced.1 q x q1 q0 hk
      by_cases h1 : q1 = B.zeroSink
      · have h0 : q0 ≠ B.zeroSink := fun h0 => hne ⟨h1, h0⟩
        have hlt : q0.val < q.val := B.isDag q q0 (by rw [hk]; simp [NodeKind.children])
        have := ih q0.val hlt h0 rfl
        omega
      · have hlt : q1.val < q.val := B.isDag q q1 (by rw [hk]; simp [NodeKind.children])
        have := ih q1.val hlt h1 rfl
        omega
    | orNode cs =>
      obtain ⟨hne, hno0⟩ := B.isZeroReduced.2 q cs hk
      obtain ⟨c, cs', hcs⟩ := List.exists_cons_of_ne_nil hne
      have hc : c ∈ cs := by rw [hcs]; exact List.mem_cons_self
      have hc0 : c ≠ B.zeroSink := fun h0 => hno0 (h0 ▸ hc)
      have hlt : c.val < q.val := B.isDag q c (by rw [hk]; exact hc)
      exact Nat.lt_of_lt_of_le (ih c.val hlt hc0 rfl)
        (Finset.card_le_card (B.mods_subset_of_orNode hk hc))

/-- `|mod(q_source)| = B.modelCount` for every `NormalNFBDD`. -/
theorem card_mods_source : (B.mods B.source).card = B.modelCount :=
  B.toNBDD.card_mods_source_eq_modelCount B.isOneComplete.1

/-- Every `NormalNFBDD` has at least one model (`1 ≤ B.modelCount`). -/
theorem modelCount_pos : 0 < B.modelCount := by
  rw [← B.card_mods_source]
  exact B.card_mods_pos B.source_ne_zeroSink

end NormalNFBDD

end Papers.arxiv_2406_16515
