module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.DAWGSlink
public import Papers.arxiv_2407_17814.OrderedTrie
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Concrete Online Multi-String DAWG (Blumer et al. 1987) — Structure & Extension Lemmas

This module defines the concrete `BTree`-backed (`t = 2`) online multi-string DAWG
(`ConcreteDAWG α`) implementing Blumer et al.'s (1987) online construction (Theorem 2 of
`arXiv:2407.17814`, `main.tex:548–554`), together with:

1. `ConcreteDAWG`: nodes `0 .. numNodes - 1`, `len`, `slink`, `BTree α ℕ` outgoing transitions,
   exact `numEdges`, and working space `3 * numNodes + 2 * numEdges ≤ 12 * ‖𝒮‖ + 3`.
2. Executable online update operations (`addNewEdgesAux`, `redirectEdgesAux`, `cloneNode`,
   `extendChar`, `insertString`) charging exact `BTree.{lookupQ,insertQ}` comparison counts plus
   explicit non-persistent edge-copy cost `(d.trans q).size * (4 * (Nat.log 2 σ + 1) + 1) + 1`
   whenever a secondary target node `q` is split.
3. `ConcreteDAWG.ValidWith` / `ConcreteDAWG.Valid`: exact bijection with `dawgNodes`, `dawgEdges`,
   `dawgSlink`, `dawgLongOf`, and `numEdges = (dawgEdges S).card`, plus initialization (`init`),
   empty-string lifting (`S_prev → S_prev ++ [[]]`), and single-character `endPos` extension
   characterizations (`S_prev ++ [p] → S_prev ++ [p ++ [a]]`).

The full correctness and amortized `O(|S_i| (log σ + 1))` potential proof (`theo_DAWG_update`)
completes in `DAWGUpdate.lean`.

## Main definitions

* `ConcreteDAWG`, `ConcreteDAWG.space`, `ConcreteDAWG.init`: `BTree`-backed online DAWG state.
* `ConcreteDAWG.extendChar`, `ConcreteDAWG.insertString`: Blumer et al. (1987) online update.
* `ConcreteDAWG.ValidWith`, `ConcreteDAWG.Valid`: canonical specification witness.

## Main results

* `ConcreteDAWG.ValidWith.space_le`: `d.space ≤ 12 * totalLen S + 3`.
* `ConcreteDAWG.ValidWith.init`, `ConcreteDAWG.ValidWith.liftNil`: base and lifting invariants.
* `endPos_extendChar`: exact `endPos` formula under `S_prev ++ [p] → S_prev ++ [p ++ [a]]`.
* `ConcreteDAWG.sum_trans_size_eq_card_dawgEdges`: exact edge-count identity from `ValidWith`.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.DataStructure

/-! ## Section 1: Concrete `BTree`-Backed Online DAWG Structure -/

/-- Concrete online multi-string DAWG backed by `BTree α ℕ` (`t = 2`) outgoing character maps. -/
structure ConcreteDAWG (α : Type) where
  /-- Number of allocated vertices (`0` is always the source `[ε]`). -/
  numNodes : ℕ
  /-- Stored longest-string length `|Long(v)|` for each `v < numNodes`. -/
  len : ℕ → ℕ
  /-- Suffix-link parent `slink(v)` (`none` for root `0`, `some p` for `0 < v < numNodes`). -/
  slink : ℕ → Option ℕ
  /-- Balanced 2–3–4 search tree of outgoing character transitions per vertex. -/
  trans : ℕ → BTree α ℕ
  /-- Exact number of outgoing transitions across `0 .. numNodes - 1`. -/
  numEdges : ℕ

/-- Working space (in machine words) of a `ConcreteDAWG`: `3` words per node (`len`, `slink`,
transition-tree root) plus `2` words per directed edge. -/
def ConcreteDAWG.space {α : Type} (d : ConcreteDAWG α) : ℕ :=
  3 * d.numNodes + 2 * d.numEdges

/-- Initial 1-vertex DAWG for the empty string set `[]` (`numNodes = 1`, `numEdges = 0`). -/
@[expose] def ConcreteDAWG.init {α : Type} : ConcreteDAWG α where
  numNodes := 1
  len _ := 0
  slink _ := none
  trans _ := .leaf
  numEdges := 0

@[simp] theorem ConcreteDAWG.init_numNodes {α : Type} :
    (ConcreteDAWG.init : ConcreteDAWG α).numNodes = 1 := rfl
@[simp] theorem ConcreteDAWG.init_len {α : Type} (v : ℕ) :
    (ConcreteDAWG.init : ConcreteDAWG α).len v = 0 := rfl
@[simp] theorem ConcreteDAWG.init_slink {α : Type} (v : ℕ) :
    (ConcreteDAWG.init : ConcreteDAWG α).slink v = none := rfl
@[simp] theorem ConcreteDAWG.init_trans {α : Type} (v : ℕ) :
    (ConcreteDAWG.init : ConcreteDAWG α).trans v = .leaf := rfl
@[simp] theorem ConcreteDAWG.init_numEdges {α : Type} :
    (ConcreteDAWG.init : ConcreteDAWG α).numEdges = 0 := rfl

/-- 1-step suffix-link length (`0` at the root `0`). -/
@[expose] def ConcreteDAWG.slinkLen {α : Type} (d : ConcreteDAWG α) (v : ℕ) : ℕ :=
  match d.slink v with
  | none => 0
  | some p => d.len p

theorem ConcreteDAWG.slinkLen_none {α : Type} {d : ConcreteDAWG α} {v : ℕ}
    (h : d.slink v = none) : d.slinkLen v = 0 := by simp [ConcreteDAWG.slinkLen, h]

theorem ConcreteDAWG.slinkLen_some {α : Type} {d : ConcreteDAWG α} {v p : ℕ}
    (h : d.slink v = some p) : d.slinkLen v = d.len p := by simp [ConcreteDAWG.slinkLen, h]

/-- 2-step suffix-link length `|Long(slink²(v))|` (`0` when `v` or `slink(v)` is the root `0`),
used as the per-string Blumer et al. (1987) Loop-3 potential `Φ₂`. -/
@[expose] def ConcreteDAWG.slink2Len {α : Type} (d : ConcreteDAWG α) (v : ℕ) : ℕ :=
  match d.slink v with
  | none => 0
  | some p => d.slinkLen p

theorem ConcreteDAWG.slink2Len_none {α : Type} {d : ConcreteDAWG α} {v : ℕ}
    (h : d.slink v = none) : d.slink2Len v = 0 := by simp [ConcreteDAWG.slink2Len, h]

theorem ConcreteDAWG.slink2Len_some {α : Type} {d : ConcreteDAWG α} {v p : ℕ}
    (h : d.slink v = some p) : d.slink2Len v = d.slinkLen p := by
  simp [ConcreteDAWG.slink2Len, h]

section Operations

variable {α : Type} [LinearOrder α] [Fintype α]

/-- Loop 1 of Blumer et al. (1987): walk `slink` from `curOpt` adding new transitions `(a, cur)`
while `lookup a (d.trans u) = none`. Returns `(d', stopOpt, addedEdges, cost)`. -/
@[expose] def ConcreteDAWG.addNewEdgesAux (a : α) (cur : ℕ) :
    ℕ → ConcreteDAWG α → Option ℕ → ℕ → ℕ → ConcreteDAWG α × Option ℕ × ℕ × ℕ
  | 0, d, curOpt, added, cost => (d, curOpt, added, cost)
  | _ + 1, d, none, added, cost => (d, none, added, cost + 1)
  | fuel + 1, d, some u, added, cost =>
    let qCost := (BTree.lookupQ a (d.trans u)).countQueries BTree.orderOracle
    match BTree.lookup a (d.trans u) with
    | some _ => (d, some u, added, cost + qCost + 1)
    | none =>
      let iCost := (BTree.insertQ 2 a cur (d.trans u)).countQueries BTree.orderOracle
      let d' : ConcreteDAWG α := {
        d with
        trans := fun x => if x = u then BTree.insert 2 a cur (d.trans u) else d.trans x
        numEdges := d.numEdges + 1
      }
      addNewEdgesAux a cur fuel d' (d.slink u) (added + 1) (cost + qCost + iCost + 2)

/-- Loop 3 of Blumer et al. (1987): walk `slink` from `curOpt` redirecting `(a, q) ↦ (a, clone)`
while `lookup a (d.trans u) = some q`. Returns `(d', redirectedCount, cost)`. -/
@[expose] def ConcreteDAWG.redirectEdgesAux (a : α) (q clone : ℕ) :
    ℕ → ConcreteDAWG α → Option ℕ → ℕ → ℕ → ConcreteDAWG α × ℕ × ℕ
  | 0, d, _, redir, cost => (d, redir, cost)
  | _ + 1, d, none, redir, cost => (d, redir, cost + 1)
  | fuel + 1, d, some u, redir, cost =>
    let qCost := (BTree.lookupQ a (d.trans u)).countQueries BTree.orderOracle
    match BTree.lookup a (d.trans u) with
    | some t =>
      if t = q then
        let iCost := (BTree.insertQ 2 a clone (d.trans u)).countQueries BTree.orderOracle
        let d' : ConcreteDAWG α := {
          d with
          trans := fun x => if x = u then BTree.insert 2 a clone (d.trans u) else d.trans x
        }
        redirectEdgesAux a q clone fuel d' (d.slink u) (redir + 1) (cost + qCost + iCost + 2)
      else
        (d, redir, cost + qCost + 1)
    | none => (d, redir, cost + qCost + 1)

/-- Non-persistent clone of vertex `q` into fresh vertex `clone = d.numNodes` with length `newLen`,
explicitly charging `(d.trans q).size * (4 * (Nat.log 2 σ + 1) + 1) + 1` elementary RAM operations
to copy all outgoing transitions of `q`. -/
@[expose] def ConcreteDAWG.cloneNode (d : ConcreteDAWG α) (q newLen : ℕ) :
    ConcreteDAWG α × ℕ × ℕ :=
  let clone := d.numNodes
  let L := Nat.log 2 (Fintype.card α) + 1
  let copyCost := (d.trans q).size * (4 * L + 1) + 1
  let d' : ConcreteDAWG α := {
    numNodes := clone + 1
    len := fun x => if x = clone then newLen else d.len x
    slink := fun x =>
      if x = clone then d.slink q
      else if x = q then some clone
      else d.slink x
    trans := fun x => if x = clone then d.trans q else d.trans x
    numEdges := d.numEdges + (d.trans q).size
  }
  (d', clone, copyCost)

/-- Single-character online multi-string DAWG extension (Blumer et al. 1987): appends character `a`
to the active string ending at vertex `last`. Returns `(d', newLast, redirectedCount, cost)`. -/
@[expose] def ConcreteDAWG.extendChar (d : ConcreteDAWG α) (last : ℕ) (a : α) :
    ConcreteDAWG α × ℕ × ℕ × ℕ :=
  let q0Cost := (BTree.lookupQ a (d.trans last)).countQueries BTree.orderOracle
  match BTree.lookup a (d.trans last) with
  | some q =>
    if d.len q = d.len last + 1 then
      -- Subcase A1: primary edge already exists; no vertex or edge changes.
      (d, q, 0, q0Cost + 1)
    else
      -- Subcase A2: secondary edge already exists; split `q` into `(q, clone)` and redirect.
      let (d1, clone, copyCost) := d.cloneNode q (d.len last + 1)
      let (d2, redir, rCost) :=
        ConcreteDAWG.redirectEdgesAux a q clone d.numNodes d1 (some last) 0 0
      (d2, clone, redir, q0Cost + copyCost + rCost + 2)
  | none =>
    -- Case B: `p ++ [a]` is a brand-new substring; allocate `cur`, add edges, optionally split.
    let cur := d.numNodes
    let d0 : ConcreteDAWG α := {
      numNodes := cur + 1
      len := fun x => if x = cur then d.len last + 1 else d.len x
      slink := fun x => if x = cur then some 0 else d.slink x
      trans := fun x => if x = cur then .leaf else d.trans x
      numEdges := d.numEdges
    }
    let (d1, stopOpt, _added, aCost) :=
      ConcreteDAWG.addNewEdgesAux a cur d.numNodes d0 (some last) 0 0
    match stopOpt with
    | none =>
      -- Subcase B0: walked past root `0`; `slink[cur] := some 0`.
      (d1, cur, 0, q0Cost + aCost + 2)
    | some pNode =>
      let qpCost := (BTree.lookupQ a (d1.trans pNode)).countQueries BTree.orderOracle
      match BTree.lookup a (d1.trans pNode) with
      | none =>
        -- Unreachable when `d.Valid`; safe fallback.
        (d1, cur, 0, q0Cost + aCost + qpCost + 2)
      | some q =>
        if d1.len q = d1.len pNode + 1 then
          -- Subcase B1: primary edge `(pNode, a, q)`; set `slink[cur] := some q`.
          let d2 : ConcreteDAWG α := {
            d1 with
            slink := fun x => if x = cur then some q else d1.slink x
          }
          (d2, cur, 0, q0Cost + aCost + qpCost + 2)
        else
          -- Subcase B2: secondary edge `(pNode, a, q)`; clone `q`, link `cur`, redirect.
          let (d2, clone, copyCost) := d1.cloneNode q (d1.len pNode + 1)
          let d3 : ConcreteDAWG α := {
            d2 with
            slink := fun x => if x = cur then some clone else d2.slink x
          }
          let (d4, redir, rCost) :=
            ConcreteDAWG.redirectEdgesAux a q clone d.numNodes d3 (some pNode) 0 0
          (d4, cur, redir, q0Cost + aCost + qpCost + copyCost + rCost + 3)

/-- Helper folding `extendChar` left-to-right over a character list, tracking total cost. -/
@[expose] def ConcreteDAWG.insertCharsAux (d : ConcreteDAWG α) (last : ℕ) :
    List α → ℕ → ConcreteDAWG α × ℕ × ℕ
  | [], cost => (d, last, cost)
  | a :: rest, cost =>
    let (d', last', _redir, stepCost) := d.extendChar last a
    insertCharsAux d' last' rest (cost + stepCost)

/-- Insert a full string `s` into `ConcreteDAWG` starting from root `0`.
Returns `(d', endNode, totalCost)`. -/
@[expose] def ConcreteDAWG.insertString (d : ConcreteDAWG α) (s : List α) :
    ConcreteDAWG α × ℕ × ℕ :=
  let (d', endNode, cost) := d.insertCharsAux 0 s 0
  (d', endNode, cost + 1)

omit [Fintype α] in
theorem ConcreteDAWG.addNewEdgesAux_zero (a : α) (cur : ℕ) (d : ConcreteDAWG α)
    (curOpt : Option ℕ) (added cost : ℕ) :
    ConcreteDAWG.addNewEdgesAux a cur 0 d curOpt added cost = (d, curOpt, added, cost) := rfl

omit [Fintype α] in
theorem ConcreteDAWG.addNewEdgesAux_succ_none (a : α) (cur fuel : ℕ) (d : ConcreteDAWG α)
    (added cost : ℕ) :
    ConcreteDAWG.addNewEdgesAux a cur (fuel + 1) d none added cost =
      (d, none, added, cost + 1) := rfl

omit [Fintype α] in
theorem ConcreteDAWG.addNewEdgesAux_succ_some (a : α) (cur fuel : ℕ) (d : ConcreteDAWG α)
    (u added cost : ℕ) :
    ConcreteDAWG.addNewEdgesAux a cur (fuel + 1) d (some u) added cost =
      let qCost := (BTree.lookupQ a (d.trans u)).countQueries BTree.orderOracle
      match BTree.lookup a (d.trans u) with
      | some _ => (d, some u, added, cost + qCost + 1)
      | none =>
        let iCost := (BTree.insertQ 2 a cur (d.trans u)).countQueries BTree.orderOracle
        let d' : ConcreteDAWG α := {
          d with
          trans := fun x => if x = u then BTree.insert 2 a cur (d.trans u) else d.trans x
          numEdges := d.numEdges + 1
        }
        ConcreteDAWG.addNewEdgesAux a cur fuel d' (d.slink u) (added + 1)
          (cost + qCost + iCost + 2) := rfl

omit [Fintype α] in
theorem ConcreteDAWG.redirectEdgesAux_zero (a : α) (q clone : ℕ) (d : ConcreteDAWG α)
    (curOpt : Option ℕ) (redir cost : ℕ) :
    ConcreteDAWG.redirectEdgesAux a q clone 0 d curOpt redir cost = (d, redir, cost) := rfl

omit [Fintype α] in
theorem ConcreteDAWG.redirectEdgesAux_succ_none (a : α) (q clone fuel : ℕ) (d : ConcreteDAWG α)
    (redir cost : ℕ) :
    ConcreteDAWG.redirectEdgesAux a q clone (fuel + 1) d none redir cost =
      (d, redir, cost + 1) := rfl

omit [Fintype α] in
theorem ConcreteDAWG.redirectEdgesAux_succ_some (a : α) (q clone fuel : ℕ) (d : ConcreteDAWG α)
    (u redir cost : ℕ) :
    ConcreteDAWG.redirectEdgesAux a q clone (fuel + 1) d (some u) redir cost =
      let qCost := (BTree.lookupQ a (d.trans u)).countQueries BTree.orderOracle
      match BTree.lookup a (d.trans u) with
      | some t =>
        if t = q then
          let iCost := (BTree.insertQ 2 a clone (d.trans u)).countQueries BTree.orderOracle
          let d' : ConcreteDAWG α := {
            d with
            trans := fun x => if x = u then BTree.insert 2 a clone (d.trans u) else d.trans x
          }
          ConcreteDAWG.redirectEdgesAux a q clone fuel d' (d.slink u) (redir + 1)
            (cost + qCost + iCost + 2)
        else
          (d, redir, cost + qCost + 1)
      | none => (d, redir, cost + qCost + 1) := rfl

omit [LinearOrder α] in
theorem ConcreteDAWG.cloneNode_spec (d : ConcreteDAWG α) (q newLen : ℕ) :
    let (d1, clone, copyCost) := d.cloneNode q newLen
    clone = d.numNodes ∧
    d1.numNodes = d.numNodes + 1 ∧
    d1.numEdges = d.numEdges + (d.trans q).size ∧
    copyCost = (d.trans q).size * (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) + 1 ∧
    (∀ x, d1.len x = if x = d.numNodes then newLen else d.len x) ∧
    (∀ x, d1.slink x = if x = d.numNodes then d.slink q
      else if x = q then some d.numNodes else d.slink x) ∧
    (∀ x, d1.trans x = if x = d.numNodes then d.trans q else d.trans x) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem ConcreteDAWG.extendChar_some {d : ConcreteDAWG α} {last q : ℕ} {a : α}
    (hlk : BTree.lookup a (d.trans last) = some q) :
    d.extendChar last a =
      let q0Cost := (BTree.lookupQ a (d.trans last)).countQueries BTree.orderOracle
      if d.len q = d.len last + 1 then
        (d, q, 0, q0Cost + 1)
      else
        let (d1, clone, copyCost) := d.cloneNode q (d.len last + 1)
        let (d2, redir, rCost) :=
          ConcreteDAWG.redirectEdgesAux a q clone d.numNodes d1 (some last) 0 0
        (d2, clone, redir, q0Cost + copyCost + rCost + 2) := by
  simp [ConcreteDAWG.extendChar, hlk]

theorem ConcreteDAWG.extendChar_none {d : ConcreteDAWG α} {last : ℕ} {a : α}
    (hlk : BTree.lookup a (d.trans last) = none) :
    d.extendChar last a =
      let q0Cost := (BTree.lookupQ a (d.trans last)).countQueries BTree.orderOracle
      let cur := d.numNodes
      let d0 : ConcreteDAWG α := {
        numNodes := cur + 1
        len := fun x => if x = cur then d.len last + 1 else d.len x
        slink := fun x => if x = cur then some 0 else d.slink x
        trans := fun x => if x = cur then .leaf else d.trans x
        numEdges := d.numEdges
      }
      let (d1, stopOpt, _added, aCost) :=
        ConcreteDAWG.addNewEdgesAux a cur d.numNodes d0 (some last) 0 0
      match stopOpt with
      | none => (d1, cur, 0, q0Cost + aCost + 2)
      | some pNode =>
        let qpCost := (BTree.lookupQ a (d1.trans pNode)).countQueries BTree.orderOracle
        match BTree.lookup a (d1.trans pNode) with
        | none => (d1, cur, 0, q0Cost + aCost + qpCost + 2)
        | some q =>
          if d1.len q = d1.len pNode + 1 then
            let d2 : ConcreteDAWG α := {
              d1 with slink := fun x => if x = cur then some q else d1.slink x
            }
            (d2, cur, 0, q0Cost + aCost + qpCost + 2)
          else
            let (d2, clone, copyCost) := d1.cloneNode q (d1.len pNode + 1)
            let d3 : ConcreteDAWG α := {
              d2 with slink := fun x => if x = cur then some clone else d2.slink x
            }
            let (d4, redir, rCost) :=
              ConcreteDAWG.redirectEdgesAux a q clone d.numNodes d3 (some pNode) 0 0
            (d4, cur, redir, q0Cost + aCost + qpCost + copyCost + rCost + 3) := by
  simp [ConcreteDAWG.extendChar, hlk]

theorem ConcreteDAWG.insertCharsAux_nil (d : ConcreteDAWG α) (last cost : ℕ) :
    d.insertCharsAux last [] cost = (d, last, cost) := rfl

theorem ConcreteDAWG.insertCharsAux_cons (d : ConcreteDAWG α) (last : ℕ) (a : α) (rest : List α)
    (cost : ℕ) :
    d.insertCharsAux last (a :: rest) cost =
      let (d', last', _redir, stepCost) := d.extendChar last a
      d'.insertCharsAux last' rest (cost + stepCost) := rfl

theorem ConcreteDAWG.insertString_eq_insertCharsAux (d : ConcreteDAWG α) (s : List α) :
    d.insertString s =
      let (d', endNode, cost) := d.insertCharsAux 0 s 0
      (d', endNode, cost + 1) := rfl

end Operations

/-! ## Section 2: Specification (`ValidWith` / `Valid`) & Edge-Count Identity -/

section Spec

variable {α : Type} [LinearOrder α]

/-- Exact validity invariant witnessing that `ConcreteDAWG α` faithfully represents `DAWG(S)` via
the vertex-to-`EndPos` bijection `φ : ℕ → Finset (ℕ × ℕ)`. -/
structure ConcreteDAWG.ValidWith (S : List (List α)) (d : ConcreteDAWG α)
    (φ : ℕ → Finset (ℕ × ℕ)) : Prop where
  /-- Root `0` is always allocated. -/
  numNodes_pos : 0 < d.numNodes
  /-- Vertex `0` represents the empty-string equivalence class `endPos S []`. -/
  root_eq : φ 0 = endPos S []
  /-- Stored `len v` equals `|Long(φ v)|`. -/
  len_eq : ∀ v < d.numNodes, d.len v = (dawgLongOf S (φ v)).length
  /-- Every allocated vertex maps into `dawgNodes S`. -/
  φ_mem : ∀ v < d.numNodes, φ v ∈ dawgNodes S
  /-- Distinct allocated vertices represent distinct `EndPos` equivalence classes. -/
  φ_inj : ∀ u < d.numNodes, ∀ v < d.numNodes, φ u = φ v → u = v
  /-- Every `EndPos` class in `dawgNodes S` is represented by an allocated vertex. -/
  φ_surj : ∀ w ∈ dawgNodes S, ∃ v < d.numNodes, φ v = w
  /-- Every outgoing transition `BTree` is well-formed (`t = 2`). -/
  trans_wf : ∀ v < d.numNodes, BTree.IsWF 2 (d.trans v)
  /-- Outgoing transitions match `dawgEdges S` exactly. -/
  trans_spec : ∀ u < d.numNodes, ∀ a w,
    BTree.lookup a (d.trans u) = some w ↔
      w < d.numNodes ∧ (φ u, a, φ w) ∈ dawgEdges S
  /-- Root `0` has `slink 0 = none`. -/
  slink_root : d.slink 0 = none
  /-- Every non-root vertex `v` points to the unique vertex representing `dawgSlink S (φ v)`. -/
  slink_spec : ∀ v < d.numNodes, v ≠ 0 →
    ∃ p < d.numNodes, d.slink v = some p ∧ φ p = dawgSlink S (φ v)
  /-- Stored edge count matches `|E(DAWG(S))|`. -/
  numEdges_eq : d.numEdges = (dawgEdges S).card

/-- Existential validity predicate for `ConcreteDAWG α` against `DAWG(S)`. -/
@[expose] def ConcreteDAWG.Valid (S : List (List α)) (d : ConcreteDAWG α) : Prop :=
  ∃ φ, d.ValidWith S φ

/-- Exact bijection gives `d.numNodes = (dawgNodes S).card`. -/
theorem ConcreteDAWG.ValidWith.numNodes_eq {S : List (List α)} {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) :
    d.numNodes = (dawgNodes S).card := by
  have himg : (Finset.range d.numNodes).image φ = dawgNodes S := by
    ext w
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hV.φ_mem v hv
    · intro hw; exact hV.φ_surj w hw
  rw [← himg, Finset.card_image_of_injOn (fun u hu v hv heq =>
    hV.φ_inj u (Finset.mem_range.mp hu) v (Finset.mem_range.mp hv) heq), Finset.card_range]

/-- Working space of any valid `ConcreteDAWG` is `O(‖𝒮‖)` (`≤ 12 * totalLen S + 3`). -/
theorem ConcreteDAWG.ValidWith.space_le {S : List (List α)} {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) :
    d.space ≤ 12 * totalLen S + 3 := by
  have hN : d.numNodes ≤ 2 * totalLen S + 1 := by
    rw [hV.numNodes_eq]; exact card_dawgNodes_le
  have hE : d.numEdges ≤ 3 * totalLen S := by
    rw [hV.numEdges_eq]; exact card_dawgEdges_le
  unfold ConcreteDAWG.space
  omega

/-- Space bound lifted to `ConcreteDAWG.Valid`. -/
theorem ConcreteDAWG.Valid.space_le {S : List (List α)} {d : ConcreteDAWG α}
    (hV : d.Valid S) : d.space ≤ 12 * totalLen S + 3 := by
  rcases hV with ⟨φ, hφ⟩
  exact hφ.space_le

/-- Sum of `BTree.size` over all allocated vertices equals `(dawgEdges S).card` whenever
`trans_wf`, `trans_spec`, `φ_inj`, `φ_surj`, and `φ_mem` hold. -/
theorem ConcreteDAWG.sum_trans_size_eq_card_dawgEdges {S : List (List α)} {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)}
    (hφ_inj : ∀ u < d.numNodes, ∀ v < d.numNodes, φ u = φ v → u = v)
    (hφ_surj : ∀ w ∈ dawgNodes S, ∃ v < d.numNodes, φ v = w)
    (htr_wf : ∀ v < d.numNodes, BTree.IsWF 2 (d.trans v))
    (htr_spec : ∀ u < d.numNodes, ∀ a w,
      BTree.lookup a (d.trans u) = some w ↔ w < d.numNodes ∧ (φ u, a, φ w) ∈ dawgEdges S) :
    ∑ u ∈ Finset.range d.numNodes, (d.trans u).size = (dawgEdges S).card := by
  let E_u (u : ℕ) : Finset (Finset (ℕ × ℕ) × α × Finset (ℕ × ℕ)) :=
    (d.trans u).toList.toFinset.image fun p => (φ u, p.1, φ p.2)
  have hcard_u : ∀ u ∈ Finset.range d.numNodes, (E_u u).card = (d.trans u).size := by
    intro u hu
    have hu' : u < d.numNodes := Finset.mem_range.mp hu
    have hwf := htr_wf u hu'
    have hnd := btree_toList_nodup hwf
    have hinj : Set.InjOn (fun p : α × ℕ => (φ u, p.1, φ p.2))
        ((d.trans u).toList.toFinset : Set (α × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, List.mem_toFinset] at hp₁ hp₂
      have hk : p₁.1 = p₂.1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hl1 : BTree.lookup p₁.1 (d.trans u) = some p₁.2 :=
        (btree_lookup_eq_some_iff hwf).mpr hp₁
      have hl2 : BTree.lookup p₁.1 (d.trans u) = some p₂.2 := by
        rw [hk]; exact (btree_lookup_eq_some_iff hwf).mpr hp₂
      have hv : p₁.2 = p₂.2 := Option.some.inj (hl1.symm.trans hl2)
      exact Prod.ext hk hv
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd, BTree.length_toList]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range d.numNodes) : Set ℕ) E_u := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (E_u u₁) (E_u u₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [E_u, Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨p₁, _, rfl⟩
    rcases he₂ with ⟨p₂, _, heq⟩
    have hφeq : φ u₂ = φ u₁ := (Prod.mk.inj heq).1
    exact hne (hφ_inj u₂ (Finset.mem_range.mp hu₂) u₁ (Finset.mem_range.mp hu₁) hφeq).symm
  have hunion : (Finset.range d.numNodes).biUnion E_u = dawgEdges S := by
    ext ⟨u', a, v'⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, E_u, Finset.mem_image, List.mem_toFinset,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨u, hu, b, w, hmem, rfl, rfl, rfl⟩
      have hlk := (btree_lookup_eq_some_iff (htr_wf u hu)).mpr hmem
      exact ((htr_spec u hu b w).mp hlk).2
    · intro he
      obtain ⟨x, hx, hxb, rfl, rfl⟩ := mem_dawgEdges_iff.mp he
      obtain ⟨u, hu, hφu⟩ := hφ_surj (endPos S x) (mem_dawgNodes_iff.mpr ⟨x, hx, rfl⟩)
      obtain ⟨w, hw, hφw⟩ := hφ_surj (endPos S (x ++ [a])) (mem_dawgNodes_iff.mpr ⟨_, hxb, rfl⟩)
      have hlk : BTree.lookup a (d.trans u) = some w :=
        (htr_spec u hu a w).mpr ⟨hw, by rwa [hφu, hφw]⟩
      exact ⟨u, hu, a, w, (btree_lookup_eq_some_iff (htr_wf u hu)).mp hlk, hφu, rfl, hφw⟩
  rw [← hunion, Finset.card_biUnion hdisj]
  exact (Finset.sum_congr rfl fun u hu => hcard_u u hu).symm

/-- `ConcreteDAWG.init` is valid for the empty string set `[]`. -/
theorem ConcreteDAWG.ValidWith.init :
    (ConcreteDAWG.init : ConcreteDAWG α).ValidWith [] (fun _ => ∅) := by
  have hsub_nil : ∀ w : List α, IsSubstr ([] : List (List α)) w ↔ w = [] := by
    intro w; simp [isSubstr_iff]
  have hnodes : dawgNodes ([] : List (List α)) = {∅} := by
    ext v
    simp only [mem_dawgNodes_iff, Finset.mem_singleton, hsub_nil]
    constructor
    · rintro ⟨w, rfl, rfl⟩; exact endPos_nil_set []
    · rintro rfl; exact ⟨[], rfl, endPos_nil_set []⟩
  have hedges : dawgEdges ([] : List (List α)) = ∅ := by
    ext ⟨u, b, v⟩
    simp only [mem_dawgEdges_iff, Finset.notMem_empty, iff_false, hsub_nil]
    rintro ⟨_, _, hne, _, _⟩
    simp at hne
  have hlong0 : dawgLongOf ([] : List (List α)) ∅ = [] := by
    have h0 : endPos ([] : List (List α)) [] = ∅ := endPos_nil_set []
    rw [← h0, dawgLongOf_endPos (isSubstr_nil [])]
    have hm := (mem_dawgClass_iff.mp (dawgLong_mem_class (S := ([] : List (List α)))
      (isSubstr_nil []))).1
    exact (hsub_nil _).mp hm
  refine {
    numNodes_pos := by simp [ConcreteDAWG.init]
    root_eq := (endPos_nil_set []).symm
    len_eq := fun v hv => by
      simp only [ConcreteDAWG.init] at hv ⊢
      rw [hlong0]; rfl
    φ_mem := fun _ _ => by rw [hnodes]; exact Finset.mem_singleton_self _
    φ_inj := fun u hu v hv _ => by simp only [ConcreteDAWG.init] at hu hv; omega
    φ_surj := fun w hw => by
      rw [hnodes, Finset.mem_singleton] at hw
      exact ⟨0, by simp [ConcreteDAWG.init], hw.symm⟩
    trans_wf := fun _ _ => btree_isWF_leaf
    trans_spec := fun u hu a w => by
      simp only [ConcreteDAWG.init, BTree.lookup_leaf, reduceCtorEq, hedges, Finset.notMem_empty,
        and_false]
    slink_root := rfl
    slink_spec := fun v hv hne => by simp only [ConcreteDAWG.init] at hv; omega
    numEdges_eq := by simp [ConcreteDAWG.init, hedges]
  }

/-- Lifting `S_prev` to `S_prev ++ [[]]` preserves `ConcreteDAWG` verbatim (updating only the root
class `endPos (S_prev ++ [[]]) []`, keeping non-root classes and `dawgLongOf` unchanged). -/
theorem ConcreteDAWG.ValidWith.liftNil {S_prev : List (List α)} {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S_prev φ) :
    let S0 := S_prev ++ [[]]
    let φ0 : ℕ → Finset (ℕ × ℕ) := fun v => if v = 0 then endPos S0 [] else φ v
    d.ValidWith S0 φ0 ∧
    ∀ v < d.numNodes, dawgLongOf S0 (φ0 v) = dawgLongOf S_prev (φ v) := by
  intro S0 φ0
  have hS0_ne : S0 ≠ [] := by simp [S0]
  have hsub_iff : ∀ w : List α, IsSubstr S0 w ↔ IsSubstr S_prev w := by
    intro w
    simp only [isSubstr_iff, S0, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | ⟨s, hs | rfl, hinf⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨s, hs, hinf⟩
      · exact Or.inl (List.infix_nil.mp hinf)
    · rintro (rfl | ⟨s, hs, hinf⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨s, Or.inl hs, hinf⟩
  have hep_ne : ∀ {w : List α}, w ≠ [] → endPos S0 w = endPos S_prev w := by
    intro w hw
    ext ⟨i, j⟩
    simp only [mem_endPos_iff]
    constructor
    · rintro ⟨hi, hj, hsuf⟩
      have hi' : i < S_prev.length := by
        by_contra hge
        have heq : i = S_prev.length := by
          simp only [S0, List.length_append, List.length_singleton] at hi; omega
        subst heq
        simp only [S0, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
          List.length_nil] at hj hsuf
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [List.take_zero, List.suffix_nil] at hsuf
        exact hw hsuf
      refine ⟨hi', ?_, ?_⟩
      · simpa [S0, List.getElem_append_left hi'] using hj
      · simpa [S0, List.getElem_append_left hi'] using hsuf
    · rintro ⟨hi, hj, hsuf⟩
      have hi' : i < S0.length := by simp [S0]; omega
      refine ⟨hi', ?_, ?_⟩
      · simpa [S0, List.getElem_append_left hi] using hj
      · simpa [S0, List.getElem_append_left hi] using hsuf
  have hnot_root : ∀ {w : List α}, w ≠ [] → endPos S0 w ≠ endPos S0 [] := by
    intro w hw heq
    have hmem : (S_prev.length, 0) ∈ endPos S0 [] :=
      mem_endPos_iff.mpr ⟨by simp [S0], Nat.zero_le _, List.nil_suffix⟩
    rw [← heq] at hmem
    obtain ⟨_, _, hsuf⟩ := mem_endPos_iff.mp hmem
    simp only [List.take_zero, List.suffix_nil] at hsuf
    exact hw hsuf
  have hnot_root_prev : ∀ {w : List α}, IsSubstr S_prev w → w ≠ [] →
      endPos S_prev w ≠ endPos S_prev [] := by
    intro w hw hne heq
    by_cases hSp : S_prev = []
    · subst hSp
      rcases isSubstr_iff.mp hw with rfl | ⟨_, h, _⟩
      · exact absurd rfl hne
      · simp at h
    · have h0 : (0, 0) ∈ endPos S_prev [] :=
        mem_endPos_iff.mpr ⟨List.length_pos_of_ne_nil hSp, Nat.zero_le _, List.nil_suffix⟩
      rw [← heq] at h0
      obtain ⟨_, _, hsuf⟩ := mem_endPos_iff.mp h0
      simp only [List.take_zero, List.suffix_nil] at hsuf
      exact hne hsuf
  have hep_eq_iff : ∀ {u v : List α}, IsSubstr S_prev u → IsSubstr S_prev v →
      (endPos S0 u = endPos S0 v ↔ endPos S_prev u = endPos S_prev v) := by
    intro u v hu hv
    by_cases hu0 : u = [] <;> by_cases hv0 : v = []
    · subst hu0 hv0; simp
    · subst hu0
      constructor
      · intro h; exact absurd h.symm (hnot_root hv0)
      · intro h; exact absurd h.symm (hnot_root_prev hv hv0)
    · subst hv0
      constructor
      · intro h; exact absurd h (hnot_root hu0)
      · intro h; exact absurd h (hnot_root_prev hu hu0)
    · rw [hep_ne hu0, hep_ne hv0]
  have hclass_eq : ∀ {w : List α}, IsSubstr S_prev w → dawgClass S0 w = dawgClass S_prev w := by
    intro w hw
    ext u
    simp only [mem_dawgClass_iff, hsub_iff]
    exact and_congr_right fun hu => hep_eq_iff hu hw
  have hlong_eq : ∀ {w : List α}, IsSubstr S_prev w → dawgLong S0 w = dawgLong S_prev w :=
    fun hw => dawgLong_eq_of_class_eq (hclass_eq hw)
  have hshort_eq : ∀ {w : List α}, IsSubstr S_prev w → dawgShort S0 w = dawgShort S_prev w :=
    fun hw => dawgShort_eq_of_class_eq (hclass_eq hw)
  have hφ0_ep : ∀ {v : ℕ} {w : List α}, v < d.numNodes → IsSubstr S_prev w →
      (φ0 v = endPos S0 w ↔ φ v = endPos S_prev w) := by
    intro v w hv hw
    by_cases hv0 : v = 0
    · subst hv0
      simp only [φ0, ↓reduceIte, hV.root_eq]
      exact hep_eq_iff (isSubstr_nil S_prev) hw
    · simp only [φ0, hv0, ↓reduceIte]
      by_cases hw0 : w = []
      · subst hw0
        constructor
        · intro heq
          obtain ⟨z, hz, hφz⟩ := mem_dawgNodes_iff.mp (hV.φ_mem v hv)
          have hz_ne : z ≠ [] := fun h0 => hv0 (hV.φ_inj v hv 0 hV.numNodes_pos
            (by rw [← hφz, h0, hV.root_eq]))
          exact absurd (by rw [hep_ne hz_ne, hφz]; exact heq) (hnot_root hz_ne)
        · intro heq
          exact absurd (hV.φ_inj v hv 0 hV.numNodes_pos (heq.trans hV.root_eq.symm)) hv0
      · rw [hep_ne hw0]
  have hlong_v : ∀ v < d.numNodes, dawgLongOf S0 (φ0 v) = dawgLongOf S_prev (φ v) := by
    intro v hv
    obtain ⟨w, hw, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem v hv)
    have hφ0w : φ0 v = endPos S0 w := (hφ0_ep hv hw).mpr hφw.symm
    rw [hφ0w, ← hφw, dawgLongOf_endPos ((hsub_iff w).mpr hw), dawgLongOf_endPos hw, hlong_eq hw]
  have hV0 : d.ValidWith S0 φ0 := {
    numNodes_pos := hV.numNodes_pos
    root_eq := by simp [φ0]
    len_eq := fun v hv => by rw [hlong_v v hv]; exact hV.len_eq v hv
    φ_mem := fun v hv => by
      obtain ⟨w, hw, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem v hv)
      exact mem_dawgNodes_iff.mpr ⟨w, (hsub_iff w).mpr hw, ((hφ0_ep hv hw).mpr hφw.symm).symm⟩
    φ_inj := fun u hu v hv heq => by
      obtain ⟨w, hw, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem v hv)
      have h1 : φ0 v = endPos S0 w := (hφ0_ep hv hw).mpr hφw.symm
      have h2 : φ u = endPos S_prev w := (hφ0_ep hu hw).mp (heq.trans h1)
      exact hV.φ_inj u hu v hv (h2.trans hφw)
    φ_surj := fun w hw => by
      obtain ⟨x, hx, rfl⟩ := mem_dawgNodes_iff.mp hw
      have hx' := (hsub_iff x).mp hx
      obtain ⟨v, hv, hφv⟩ := hV.φ_surj (endPos S_prev x) (mem_dawgNodes_iff.mpr ⟨x, hx', rfl⟩)
      exact ⟨v, hv, (hφ0_ep hv hx').mpr hφv⟩
    trans_wf := hV.trans_wf
    trans_spec := fun u hu a w => by
      rw [hV.trans_spec u hu a w]
      refine and_congr_right fun hw => ?_
      simp only [mem_dawgEdges_iff, hsub_iff]
      constructor
      · rintro ⟨x, hx, hxb, h1, h2⟩
        exact ⟨x, hx, hxb, ((hφ0_ep hu hx).mpr h1.symm).symm,
          ((hφ0_ep hw hxb).mpr h2.symm).symm⟩
      · rintro ⟨x, hx, hxb, h1, h2⟩
        exact ⟨x, hx, hxb, ((hφ0_ep hu hx).mp h1.symm).symm,
          ((hφ0_ep hw hxb).mp h2.symm).symm⟩
    slink_root := hV.slink_root
    slink_spec := fun v hv hne => by
      obtain ⟨p, hp, hsl, hφp⟩ := hV.slink_spec v hv hne
      refine ⟨p, hp, hsl, ?_⟩
      obtain ⟨w, hw, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem v hv)
      have hw_ne : w ≠ [] := fun h0 => hne (hV.φ_inj v hv 0 hV.numNodes_pos
        (by rw [← hφw, h0, hV.root_eq]))
      have hφ0v : φ0 v = endPos S0 w := (hφ0_ep hv hw).mpr hφw.symm
      have hsh_eq : dawgShortOf S0 (φ0 v) = dawgShortOf S_prev (φ v) := by
        rw [hφ0v, ← hφw, dawgShortOf_endPos ((hsub_iff w).mpr hw), dawgShortOf_endPos hw,
          hshort_eq hw]
      have hsh_sub : IsSubstr S_prev (dawgShortOf S_prev (φ v)).tail := by
        have hm := (mem_dawgClass_iff.mp (dawgShort_mem_class hw)).1
        rw [← hφw, dawgShortOf_endPos hw]
        rcases isSubstr_iff.mp hm with h0 | ⟨s, hs, hinf⟩
        · rw [h0]; exact isSubstr_nil S_prev
        · exact isSubstr_of_infix hs ((List.tail_suffix _).isInfix.trans hinf)
      have hφp_eq : φ p = endPos S_prev (dawgShortOf S_prev (φ v)).tail := by
        rw [hφp, dawgSlink_eq]
      rw [dawgSlink_eq, hsh_eq]
      exact (hφ0_ep hp hsh_sub).mpr hφp_eq
    numEdges_eq := by
      have hsum1 := ConcreteDAWG.sum_trans_size_eq_card_dawgEdges
        hV.φ_inj hV.φ_surj hV.trans_wf hV.trans_spec
      have hsum2 := ConcreteDAWG.sum_trans_size_eq_card_dawgEdges (S := S0) (d := d) (φ := φ0)
        (fun u hu v hv heq => by
          obtain ⟨w, hw, hφw⟩ := mem_dawgNodes_iff.mp (hV.φ_mem v hv)
          have h1 : φ0 v = endPos S0 w := (hφ0_ep hv hw).mpr hφw.symm
          exact hV.φ_inj u hu v hv (((hφ0_ep hu hw).mp (heq.trans h1)).trans hφw))
        (fun w hw => by
          obtain ⟨x, hx, rfl⟩ := mem_dawgNodes_iff.mp hw
          have hx' := (hsub_iff x).mp hx
          obtain ⟨v, hv, hφv⟩ := hV.φ_surj (endPos S_prev x) (mem_dawgNodes_iff.mpr ⟨x, hx', rfl⟩)
          exact ⟨v, hv, (hφ0_ep hv hx').mpr hφv⟩)
        hV.trans_wf
        (fun u hu a w => by
          rw [hV.trans_spec u hu a w]
          refine and_congr_right fun hw => ?_
          simp only [mem_dawgEdges_iff, hsub_iff]
          constructor
          · rintro ⟨x, hx, hxb, h1, h2⟩
            exact ⟨x, hx, hxb, ((hφ0_ep hu hx).mpr h1.symm).symm,
              ((hφ0_ep hw hxb).mpr h2.symm).symm⟩
          · rintro ⟨x, hx, hxb, h1, h2⟩
            exact ⟨x, hx, hxb, ((hφ0_ep hu hx).mp h1.symm).symm,
              ((hφ0_ep hw hxb).mp h2.symm).symm⟩)
      rw [hV.numEdges_eq, ← hsum1, hsum2]
  }
  exact ⟨hV0, hlong_v⟩

end Spec

/-! ## Section 3: Single-Character `endPos` Extension Theory -/

section ExtendCharTheory

variable {α : Type*} [DecidableEq α]

/-- Exact `endPos` formula when extending the last string `p` by a single character `a`:
`S = S_prev ++ [p]` becomes `S' = S_prev ++ [p ++ [a]]`. -/
theorem endPos_extendChar (S_prev : List (List α)) (p : List α) (a : α) (w : List α) :
    endPos (S_prev ++ [p ++ [a]]) w =
      if w <:+ p ++ [a] then
        insert (S_prev.length, p.length + 1) (endPos (S_prev ++ [p]) w)
      else
        endPos (S_prev ++ [p]) w := by
  set S := S_prev ++ [p]
  set S' := S_prev ++ [p ++ [a]]
  have hnot : (S_prev.length, p.length + 1) ∉ endPos S w := by
    intro hmem
    obtain ⟨_, hj, _⟩ := mem_endPos_iff.mp hmem
    simp only [S, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hj
    omega
  ext ⟨i, j⟩
  by_cases hs : w <:+ p ++ [a]
  · simp only [hs, ↓reduceIte, Finset.mem_insert, Prod.mk.injEq, mem_endPos_iff]
    constructor
    · rintro ⟨hi, hj, hsuf⟩
      by_cases hi_lt : i < S_prev.length
      · right
        refine ⟨by simp [S]; omega, ?_, ?_⟩
        · simpa [S, S', List.getElem_append_left hi_lt] using hj
        · simpa [S, S', List.getElem_append_left hi_lt] using hsuf
      · have hieq : i = S_prev.length := by
          simp only [S', List.length_append, List.length_singleton] at hi; omega
        subst hieq
        simp only [S', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
          List.length_append, List.length_singleton] at hj hsuf
        by_cases hjeq : j = p.length + 1
        · left; exact ⟨rfl, hjeq⟩
        · right
          have hjle : j ≤ p.length := by omega
          refine ⟨by simp [S], ?_, ?_⟩
          · simpa [S] using hjle
          · simpa [S, List.take_append_of_le_length hjle] using hsuf
    · rintro (⟨rfl, rfl⟩ | ⟨hi, hj, hsuf⟩)
      · refine ⟨by simp [S'], ?_, ?_⟩
        · simp [S']
        · simp only [S', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          rw [show p.length + 1 = (p ++ [a]).length by simp, List.take_length]
          exact hs
      · by_cases hi_lt : i < S_prev.length
        · refine ⟨by simp [S']; omega, ?_, ?_⟩
          · simpa [S, S', List.getElem_append_left hi_lt] using hj
          · simpa [S, S', List.getElem_append_left hi_lt] using hsuf
        · have hieq : i = S_prev.length := by
            simp only [S, List.length_append, List.length_singleton] at hi; omega
          subst hieq
          simp only [S, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_singleton] at hj hsuf
          refine ⟨by simp [S'], ?_, ?_⟩
          · simp only [S', List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_singleton, List.length_append, List.length_singleton]; omega
          · simpa [S', List.take_append_of_le_length hj] using hsuf
  · simp only [hs, ↓reduceIte, mem_endPos_iff]
    constructor
    · rintro ⟨hi, hj, hsuf⟩
      by_cases hi_lt : i < S_prev.length
      · refine ⟨by simp [S]; omega, ?_, ?_⟩
        · simpa [S, S', List.getElem_append_left hi_lt] using hj
        · simpa [S, S', List.getElem_append_left hi_lt] using hsuf
      · have hieq : i = S_prev.length := by
          simp only [S', List.length_append, List.length_singleton] at hi; omega
        subst hieq
        simp only [S', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
          List.length_append, List.length_singleton] at hj hsuf
        have hjeq : j ≠ p.length + 1 := by
          intro h; subst h
          rw [show p.length + 1 = (p ++ [a]).length by simp, List.take_length] at hsuf
          exact hs hsuf
        have hjle : j ≤ p.length := by omega
        refine ⟨by simp [S], ?_, ?_⟩
        · simpa [S] using hjle
        · simpa [S, List.take_append_of_le_length hjle] using hsuf
    · rintro ⟨hi, hj, hsuf⟩
      by_cases hi_lt : i < S_prev.length
      · refine ⟨by simp [S']; omega, ?_, ?_⟩
        · simpa [S, S', List.getElem_append_left hi_lt] using hj
        · simpa [S, S', List.getElem_append_left hi_lt] using hsuf
      · have hieq : i = S_prev.length := by
          simp only [S, List.length_append, List.length_singleton] at hi; omega
        subst hieq
        simp only [S, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton] at hj hsuf
        refine ⟨by simp [S'], ?_, ?_⟩
        · simp only [S', List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_singleton, List.length_append, List.length_singleton]; omega
        · simpa [S', List.take_append_of_le_length hj] using hsuf

/-- `(S_prev.length, p.length + 1)` never belongs to `endPos (S_prev ++ [p]) w`. -/
theorem notMem_endPos_newPos (S_prev : List (List α)) (p : List α) (w : List α) :
    (S_prev.length, p.length + 1) ∉ endPos (S_prev ++ [p]) w := by
  intro hmem
  obtain ⟨_, hj, _⟩ := mem_endPos_iff.mp hmem
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hj
  omega

omit [DecidableEq α] in
/-- Exact substring characterization under single-character extension
`S_prev ++ [p] → S_prev ++ [p ++ [a]]`. -/
theorem isSubstr_extendChar_iff (S_prev : List (List α)) (p : List α) (a : α) (w : List α) :
    IsSubstr (S_prev ++ [p ++ [a]]) w ↔ IsSubstr (S_prev ++ [p]) w ∨ w <:+ p ++ [a] := by
  classical
  have hS_ne : S_prev ++ [p] ≠ [] := by simp
  have hS'_ne : S_prev ++ [p ++ [a]] ≠ [] := by simp
  rw [← endPos_nonempty_iff hS'_ne, ← endPos_nonempty_iff hS_ne, endPos_extendChar]
  by_cases hs : w <:+ p ++ [a]
  · simp [hs]
  · simp [hs]

/-- Erasing `(S_prev.length, p.length + 1)` from `endPos (S_prev ++ [p ++ [a]]) w` always recovers
`endPos (S_prev ++ [p]) w`. -/
theorem erase_endPos_extendChar (S_prev : List (List α)) (p : List α) (a : α) (w : List α) :
    (endPos (S_prev ++ [p ++ [a]]) w).erase (S_prev.length, p.length + 1) =
      endPos (S_prev ++ [p]) w := by
  rw [endPos_extendChar]
  split_ifs
  · exact Finset.erase_insert (notMem_endPos_newPos S_prev p w)
  · exact Finset.erase_eq_of_notMem (notMem_endPos_newPos S_prev p w)

/-- If two strings share `endPos` in `S' = S_prev ++ [p ++ [a]]`, they share `endPos` in
`S = S_prev ++ [p]`, and agree on being suffixes of `p ++ [a]`. -/
theorem endPos_extendChar_eq_iff (S_prev : List (List α)) (p : List α) (a : α) (u v : List α) :
    endPos (S_prev ++ [p ++ [a]]) u = endPos (S_prev ++ [p ++ [a]]) v ↔
      endPos (S_prev ++ [p]) u = endPos (S_prev ++ [p]) v ∧
      (u <:+ p ++ [a] ↔ v <:+ p ++ [a]) := by
  constructor
  · intro heq
    have h1 : endPos (S_prev ++ [p]) u = endPos (S_prev ++ [p]) v := by
      rw [← erase_endPos_extendChar S_prev p a u, ← erase_endPos_extendChar S_prev p a v, heq]
    have hmem : ∀ x, (S_prev.length, p.length + 1) ∈ endPos (S_prev ++ [p ++ [a]]) x ↔
        x <:+ p ++ [a] := by
      intro x
      rw [endPos_extendChar]
      split_ifs with hx
      · simp [hx]
      · simp [hx, notMem_endPos_newPos]
    exact ⟨h1, by rw [← hmem u, ← hmem v, heq]⟩
  · rintro ⟨h1, h2⟩
    rw [endPos_extendChar, endPos_extendChar, h1]
    by_cases hu : u <:+ p ++ [a]
    · simp [hu, h2.mp hu]
    · have hv : ¬ v <:+ p ++ [a] := fun h => hu (h2.mpr h)
      simp [hu, hv]

/-- Any string `x` in the same `S`-class as `y <:+ q` with `x.length ≤ y.length` is also a suffix
of `q` (whenever `S ≠ []` and `IsSubstr S y`). -/
theorem suffix_of_endPos_eq_of_le_length {S : List (List α)} (hS : S ≠ []) {x y q : List α}
    (hy : IsSubstr S y) (hxy : endPos S x = endPos S y) (hyq : y <:+ q)
    (hlen : x.length ≤ y.length) : x <:+ q := by
  obtain ⟨pos, hpos⟩ := (endPos_nonempty_iff hS).mpr hy
  have hpx : pos ∈ endPos S x := hxy.symm ▸ hpos
  rcases suffix_or_suffix_of_mem_endPos hpx hpos with hs | hs
  · exact hs.trans hyq
  · exact (hs.eq_of_length (Nat.le_antisymm hs.length_le hlen)).symm ▸ hyq

/-- For `w ∈ dawgNodes S`, if `endPos S y ⊆ w` and `w ≠ endPos S y` (where `IsSubstr S y`),
every `x ∈ w` is strictly shorter than `y`. -/
theorem length_lt_of_endPos_ssubset {S : List (List α)} (hS : S ≠ []) {x y : List α}
    (hy : IsSubstr S y) (hsub : endPos S y ⊆ endPos S x) (hne : endPos S x ≠ endPos S y) :
    x.length < y.length := by
  by_contra hge
  have hle : y.length ≤ x.length := by omega
  obtain ⟨pos, hpos⟩ := (endPos_nonempty_iff hS).mpr hy
  have hpx : pos ∈ endPos S x := hsub hpos
  rcases suffix_or_suffix_of_mem_endPos hpx hpos with hs | hs
  · have hlen := hs.length_le
    have heq : x = y := hs.eq_of_length (by omega)
    exact hne (by rw [heq])
  · exact hne (Finset.Subset.antisymm (endPos_subset_of_suffix hs) hsub)

/-- Every string `x` strictly shorter than `y` with `endPos S y ⊆ endPos S x` is a suffix of `y`. -/
theorem suffix_of_endPos_subset_of_le {S : List (List α)} (hS : S ≠ []) {x y : List α}
    (hy : IsSubstr S y) (hsub : endPos S y ⊆ endPos S x) (hlen : x.length ≤ y.length) :
    x <:+ y := by
  obtain ⟨pos, hpos⟩ := (endPos_nonempty_iff hS).mpr hy
  rcases suffix_or_suffix_of_mem_endPos (hsub hpos) hpos with hs | hs
  · exact hs
  · exact (hs.eq_of_length (Nat.le_antisymm hs.length_le hlen)).symm ▸ List.suffix_rfl

/-- Along any `dawgSlink` chain, `endPos` grows monotonically: `v ⊆ dawgSlink S v`. -/
theorem subset_dawgSlink {S : List (List α)} {v : Finset (ℕ × ℕ)}
    (hv : v ∈ dawgNodes S) : v ⊆ dawgSlink S v := by
  rcases mem_dawgNodes_iff.mp hv with ⟨w, hw, rfl⟩
  rw [dawgSlink_eq, dawgShortOf_endPos hw]
  have hm := mem_dawgClass_iff.mp (dawgShort_mem_class hw)
  rw [← hm.2]
  exact endPos_subset_of_suffix (List.tail_suffix _)

/-- Strict `length` decrease along a non-root `slink` in a valid `ConcreteDAWG`. -/
theorem ConcreteDAWG.ValidWith.slink_len_lt {β : Type} [LinearOrder β]
    {S : List (List β)} (hS : S ≠ []) {d : ConcreteDAWG β} {φ : ℕ → Finset (ℕ × ℕ)}
    (hV : d.ValidWith S φ) {v p : ℕ} (hv : v < d.numNodes) (hsl : d.slink v = some p) :
    p < d.numNodes ∧ d.len p < d.len v := by
  have hv0 : v ≠ 0 := by intro h0; subst h0; rw [hV.slink_root] at hsl; simp at hsl
  obtain ⟨p', hp', hsl', hφp'⟩ := hV.slink_spec v hv hv0
  have hpeq : p' = p := Option.some.inj (hsl'.symm.trans hsl)
  subst hpeq
  have hφv0 : φ v ≠ endPos S [] := fun h => hv0 (hV.φ_inj v hv 0 hV.numNodes_pos
    (h.trans hV.root_eq.symm))
  have hlen := dawgSlink_long_length hS (hV.φ_mem v hv) hφv0
  have hsh_le : (dawgShortOf S (φ v)).length ≤ (dawgLongOf S (φ v)).length := by
    rcases mem_dawgNodes_iff.mp (hV.φ_mem v hv) with ⟨w, hw, hφw⟩
    rw [← hφw, dawgShortOf_endPos hw, dawgLongOf_endPos hw]
    have hm := mem_dawgClass_iff.mp (dawgLong_mem_class hw)
    exact dawgShort_length_le hm.1 hm.2
  refine ⟨hp', ?_⟩
  rw [hV.len_eq p' hp', hV.len_eq v hv, hφp']
  omega

/-- Membership in the `slink`-ancestor chain from `u` is equivalent to `φ u ⊆ φ v` in `DAWG(S)`. -/
theorem ConcreteDAWG.ValidWith.slink_reach_iff_subset {β : Type} [LinearOrder β]
    {S : List (List β)} (hS : S ≠ []) {d : ConcreteDAWG β} {φ : ℕ → Finset (ℕ × ℕ)}
    (hV : d.ValidWith S φ) :
    ∀ {u v : ℕ}, u < d.numNodes → v < d.numNodes →
      (φ u ⊆ φ v ↔ ∃ k ≤ d.len u,
        Nat.iterate (fun o => o.bind d.slink) k (some u) = some v) := by
  intro u v hu hv
  have hiter_sub : ∀ k w, w < d.numNodes →
      ∀ w', Nat.iterate (fun o => o.bind d.slink) k (some w) = some w' →
        w' < d.numNodes ∧ φ w ⊆ φ w' := by
    intro k
    induction k with
    | zero =>
      intro w hw w' heq
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at heq
      subst heq; exact ⟨hw, Finset.Subset.rfl⟩
    | succ k ih =>
      intro w hw w' heq
      rw [Function.iterate_succ_apply] at heq
      cases hsl : d.slink w with
      | none =>
        have hnone : ∀ m, Nat.iterate (fun o => o.bind d.slink) m none = none := by
          intro m; induction m with | zero => rfl | succ m hm =>
            rw [Function.iterate_succ_apply', hm]; rfl
        simp only [Option.bind_some, hsl, hnone] at heq; simp at heq
      | some p =>
        simp only [Option.bind_some, hsl] at heq
        have hw0 : w ≠ 0 := by intro h0; subst h0; rw [hV.slink_root] at hsl; simp at hsl
        obtain ⟨p', hp', hsl', hφp'⟩ := hV.slink_spec w hw hw0
        have hp_eq : p' = p := Option.some.inj (hsl'.symm.trans hsl)
        subst hp_eq
        obtain ⟨hw', hsub⟩ := ih p' hp' w' heq
        refine ⟨hw', (subset_dawgSlink (hV.φ_mem w hw)).trans (hφp' ▸ hsub)⟩
  constructor
  · intro hsub
    suffices ∀ m w, w < d.numNodes → d.len w = m → φ w ⊆ φ v →
        ∃ k ≤ m, Nat.iterate (fun o => o.bind d.slink) k (some w) = some v by
      exact this (d.len u) u hu rfl hsub
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hw hlm hsub_wv
      by_cases hEq : φ w = φ v
      · exact ⟨0, Nat.zero_le _, by simp [hV.φ_inj w hw v hv hEq]⟩
      · have hw0 : w ≠ 0 := by
          intro h0; subst h0
          rw [hV.root_eq] at hsub_wv hEq
          rcases mem_dawgNodes_iff.mp (hV.φ_mem v hv) with ⟨y, _, hφy⟩
          have hv_sub : φ v ⊆ endPos S [] := hφy ▸ endPos_subset_of_suffix List.nil_suffix
          exact hEq (Finset.Subset.antisymm hsub_wv hv_sub)
        obtain ⟨p, hp, hsl, hφp⟩ := hV.slink_spec w hw hw0
        have hlt := (hV.slink_len_lt hS hw hsl).2
        have hsub_pv : φ p ⊆ φ v := by
          rcases mem_dawgNodes_iff.mp (hV.φ_mem w hw) with ⟨xw, hxw, hφw⟩
          rcases mem_dawgNodes_iff.mp (hV.φ_mem v hv) with ⟨xv, hxv, hφv⟩
          have hL_w := mem_dawgClass_iff.mp (dawgLong_mem_class hxw)
          have hL_v := mem_dawgClass_iff.mp (dawgLong_mem_class hxv)
          have hsh_w := mem_dawgClass_iff.mp (dawgShort_mem_class hxw)
          have hlen_lt : (dawgLong S xv).length < (dawgShort S xw).length := by
            have h1 : endPos S (dawgShort S xw) ⊆ endPos S (dawgLong S xv) := by
              rw [hsh_w.2, hL_v.2, hφw, hφv]; exact hsub_wv
            have h2 : endPos S (dawgLong S xv) ≠ endPos S (dawgShort S xw) := by
              rw [hL_v.2, hsh_w.2, hφw, hφv]; exact Ne.symm hEq
            exact length_lt_of_endPos_ssubset hS hsh_w.1 h1 h2
          have hsuf_sh : dawgLong S xv <:+ dawgShort S xw :=
            suffix_of_endPos_subset_of_le hS hsh_w.1
              (by rw [hsh_w.2, hL_v.2, hφw, hφv]; exact hsub_wv) (by omega)
          have hsuf_tail : dawgLong S xv <:+ (dawgShort S xw).tail := by
            cases hsh : dawgShort S xw with
            | nil => simp [hsh] at hlen_lt
            | cons c rest =>
              rw [hsh] at hsuf_sh hlen_lt
              rcases hsuf_sh with ⟨pref, hpref⟩
              cases pref with
              | nil =>
                simp only [List.nil_append] at hpref
                rw [hpref] at hlen_lt; simp at hlen_lt
              | cons c' pref' =>
                simp only [List.cons_append, List.cons.injEq] at hpref
                exact ⟨pref', hpref.2⟩
          rw [hφp, dawgSlink_eq, ← hφw, dawgShortOf_endPos hxw, ← hφv, ← hL_v.2]
          exact endPos_subset_of_suffix hsuf_tail
        obtain ⟨k, hk, hiter⟩ := ih (d.len p) (by omega) p hp rfl hsub_pv
        refine ⟨k + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply, Option.bind_some, hsl]
        exact hiter
  · rintro ⟨k, _, hiter⟩
    exact (hiter_sub k u hu v hiter).2

end ExtendCharTheory

end Papers.arxiv_2407_17814
