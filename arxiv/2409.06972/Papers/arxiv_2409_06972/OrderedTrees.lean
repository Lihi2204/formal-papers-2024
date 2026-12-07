module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Havel, Zbyněk Křivka, Alexander
   Meduna, "How to Demonstrate Metalinearness and Regularity by Tree-Restricted General
   Grammars", arXiv:2409.06972v1, https://arxiv.org/abs/2409.06972, DOI:
   https://doi.org/10.4204/EPTCS.407.7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Data.List.TakeDrop

/-!
# Labeled Ordered Trees and Gorn Addresses (Definition 1)

This module formalizes finite labeled ordered trees (`LabeledOrderedTree`), Gorn node addresses
(`TreeAddr`), structural relations (parent, sibling, direct left sibling, left sibling,
predecessor, descendant, path), subtree replacement, preorder node enumeration, and left-to-right
leaf enumeration from Definition 1 of `arXiv:2409.06972v1`.

## Main definitions

* `TreeAddr`, `addrLt`: Gorn node addresses and lexicographic strict order.
* `LabeledOrderedTree`: finite labeled ordered trees with `subtreeAt`, `IsNode`, `labelAt`,
  `childrenAt`, `outDegree`, `IsLeaf`, `IsParentOf`, `IsDirectLeftSibling`, `IsLeftSibling`,
  `IsSibling`, `IsPredecessor`, `IsDescendant`, `IsPath`, `replaceAt`, `allNodes`, and `leaves`.

## Main results

* `LabeledOrderedTree.ind`: structural induction principle for labeled ordered trees.
* `LabeledOrderedTree.mem_allNodes_iff`, `LabeledOrderedTree.allNodes_nodup`,
  `LabeledOrderedTree.mem_leaves_iff`, `LabeledOrderedTree.leaves_nodup`,
  `LabeledOrderedTree.leaves_pairwise_addrLt`.
* `LabeledOrderedTree.subtreeAt_replaceAt_self`,
  `LabeledOrderedTree.subtreeAt_replaceAt_of_incomparable`,
  `LabeledOrderedTree.replaceAt_comm`, `LabeledOrderedTree.labelAt_replaceAt_leaf`.
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

/-- Gorn address of a node in an ordered tree: `[]` is the root, and `v ++ [i]` is the `i`-th
child (0-indexed from left to right) of node `v`. -/
abbrev TreeAddr := List ℕ

/-- A finite labeled ordered tree with labels in `L`. -/
inductive LabeledOrderedTree (L : Type u) where
  | node (label : L) (children : List (LabeledOrderedTree L))
  deriving Repr

/-- Lexicographic strict order on Gorn addresses; on any incomparable pair of tree addresses this
matches the left-to-right ordering of leaves. -/
def addrLt : TreeAddr → TreeAddr → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | i :: is, j :: js => i < j ∨ (i = j ∧ addrLt is js)

theorem addrLt_irrefl (v : TreeAddr) : ¬ addrLt v v := by
  induction v with
  | nil => simp [addrLt]
  | cons i is ih =>
    simp only [addrLt, Nat.lt_irrefl, true_and, false_or]
    exact ih

theorem addrLt_trans {u v w : TreeAddr} (h1 : addrLt u v) (h2 : addrLt v w) :
    addrLt u w := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => cases h1
    | cons _ _ =>
      cases w with
      | nil => cases h2
      | cons _ _ => trivial
  | cons i is ih =>
    cases v with
    | nil => cases h1
    | cons j js =>
      cases w with
      | nil => cases h2
      | cons k ks =>
        rcases h1 with hij | ⟨rfl, h1'⟩
        · rcases h2 with hjk | ⟨rfl, _⟩
          · exact Or.inl (Nat.lt_trans hij hjk)
          · exact Or.inl hij
        · rcases h2 with hjk | ⟨rfl, h2'⟩
          · exact Or.inl hjk
          · exact Or.inr ⟨rfl, ih h1' h2'⟩

theorem addrLt_of_append_lt {p u v : TreeAddr} {i j : ℕ} (hij : i < j) :
    addrLt (p ++ i :: u) (p ++ j :: v) := by
  induction p with
  | nil => exact Or.inl hij
  | cons k ks ih => exact Or.inr ⟨rfl, ih⟩

theorem addrLt_cons_iff (i j : ℕ) (is js : TreeAddr) :
    addrLt (i :: is) (j :: js) ↔ i < j ∨ (i = j ∧ addrLt is js) := by rfl

theorem addrLt_nil_cons (k : ℕ) (ks : TreeAddr) : addrLt [] (k :: ks) := by trivial

/-- Modify the `i`-th element of a list, leaving the list unchanged if `i ≥ l.length`. -/
def listModify {α : Type u} : List α → ℕ → (α → α) → List α
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, n + 1, f => x :: listModify xs n f

theorem listModify_nil {α : Type u} (n : ℕ) (f : α → α) :
    listModify ([] : List α) n f = [] := by rfl

theorem listModify_cons_zero {α : Type u} (x : α) (xs : List α) (f : α → α) :
    listModify (x :: xs) 0 f = f x :: xs := by rfl

theorem listModify_cons_succ {α : Type u} (x : α) (xs : List α) (n : ℕ) (f : α → α) :
    listModify (x :: xs) (n + 1) f = x :: listModify xs n f := by rfl

theorem listModify_length {α : Type u} (l : List α) (n : ℕ) (f : α → α) :
    (listModify l n f).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => simp [listModify, ih]

theorem listModify_getElem?_eq {α : Type u} (l : List α) (n : ℕ) (f : α → α) :
    (listModify l n f)[n]? = (l[n]?).map f := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => simp [listModify, ih]

theorem listModify_getElem?_ne {α : Type u} (l : List α) {n m : ℕ} (h : m ≠ n)
    (f : α → α) : (listModify l n f)[m]? = l[m]? := by
  induction l generalizing n m with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero =>
      cases m with
      | zero => exact (h rfl).elim
      | succ k => rfl
    | succ k =>
      cases m with
      | zero => rfl
      | succ j =>
        simp only [listModify, List.getElem?_cons_succ]
        exact ih (fun hjk => h (congrArg Nat.succ hjk))

theorem listModify_comm {α : Type u} (l : List α) {n m : ℕ} (h : n ≠ m)
    (f g : α → α) :
    listModify (listModify l n f) m g = listModify (listModify l m g) n f := by
  induction l generalizing n m with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero =>
      cases m with
      | zero => exact (h rfl).elim
      | succ j => rfl
    | succ k =>
      cases m with
      | zero => rfl
      | succ j =>
        simp only [listModify, List.cons.injEq, true_and]
        exact ih (fun hkj => h (congrArg Nat.succ hkj))

namespace LabeledOrderedTree

variable {L : Type u}

/-- Structural induction principle for `LabeledOrderedTree`. -/
theorem ind {motive : LabeledOrderedTree L → Prop}
    (hnode : ∀ (a : L) (cs : List (LabeledOrderedTree L)),
      (∀ c ∈ cs, motive c) → motive (.node a cs)) :
    ∀ t, motive t
  | .node a cs => hnode a cs (fun c hc =>
      have : sizeOf c < sizeOf (LabeledOrderedTree.node a cs) := by
        have hlt := List.sizeOf_lt_of_mem hc
        simp only [LabeledOrderedTree.node.sizeOf_spec]
        omega
      ind hnode c)
termination_by t => sizeOf t

/-- Root label of a labeled ordered tree. -/
def label : LabeledOrderedTree L → L
  | .node a _ => a

/-- Direct children of the root of a labeled ordered tree. -/
def children : LabeledOrderedTree L → List (LabeledOrderedTree L)
  | .node _ cs => cs

/-- Subtree rooted at Gorn address `v`, if `v` is a valid node address. -/
def subtreeAt : LabeledOrderedTree L → TreeAddr → Option (LabeledOrderedTree L)
  | t, [] => some t
  | .node _ cs, i :: rest => (cs[i]?).bind fun c => subtreeAt c rest

/-- `t.IsNode v` holds when Gorn address `v` identifies a node in `t`. -/
def IsNode (t : LabeledOrderedTree L) (v : TreeAddr) : Prop :=
  (t.subtreeAt v).isSome

/-- Label of the node at Gorn address `v`, if it exists. -/
def labelAt (t : LabeledOrderedTree L) (v : TreeAddr) : Option L :=
  (t.subtreeAt v).map label

/-- Ordered list of direct child subtrees of the node at Gorn address `v`. -/
def childrenAt (t : LabeledOrderedTree L) (v : TreeAddr) : List (LabeledOrderedTree L) :=
  ((t.subtreeAt v).map children).getD []

/-- Out-degree of node `v` (number of children). -/
def outDegree (t : LabeledOrderedTree L) (v : TreeAddr) : ℕ :=
  (t.childrenAt v).length

/-- `t.IsLeaf v` holds when `v` is a node of `t` with out-degree `0`. -/
def IsLeaf (t : LabeledOrderedTree L) (v : TreeAddr) : Prop :=
  t.IsNode v ∧ t.outDegree v = 0

/-- `t.IsParentOf u v` holds when `u` is the parent of `v` in `t`. -/
def IsParentOf (t : LabeledOrderedTree L) (u v : TreeAddr) : Prop :=
  t.IsNode v ∧ ∃ i, v = u ++ [i]

/-- `t.IsDirectLeftSibling u v` holds when `u` is the immediate left sibling of `v` in `t`. -/
def IsDirectLeftSibling (t : LabeledOrderedTree L) (u v : TreeAddr) : Prop :=
  t.IsNode u ∧ t.IsNode v ∧ ∃ p i, u = p ++ [i] ∧ v = p ++ [i + 1]

/-- `t.IsLeftSibling u v` holds when `u` lies strictly to the left of `v` among children of the
same parent. -/
def IsLeftSibling (t : LabeledOrderedTree L) (u v : TreeAddr) : Prop :=
  t.IsNode u ∧ t.IsNode v ∧ ∃ p i j, i < j ∧ u = p ++ [i] ∧ v = p ++ [j]

/-- `t.IsSibling u v` holds when `u` and `v` are distinct children of the same parent. -/
def IsSibling (t : LabeledOrderedTree L) (u v : TreeAddr) : Prop :=
  t.IsNode u ∧ t.IsNode v ∧ ∃ p i j, i ≠ j ∧ u = p ++ [i] ∧ v = p ++ [j]

/-- `t.IsPredecessor u v` holds when `u` is a proper ancestor of `v` in `t`. -/
def IsPredecessor (t : LabeledOrderedTree L) (u v : TreeAddr) : Prop :=
  t.IsNode v ∧ u <+: v ∧ u ≠ v

/-- `t.IsDescendant u v` holds when `u` is a proper descendant of `v` in `t`. -/
def IsDescendant (t : LabeledOrderedTree L) (u v : TreeAddr) : Prop :=
  t.IsPredecessor v u

/-- `t.IsPath P` holds when `P` is a nonempty top-down sequence of nodes where each entry is the
parent of the next. -/
def IsPath (t : LabeledOrderedTree L) (P : List TreeAddr) : Prop :=
  P ≠ [] ∧ (∀ v ∈ P, t.IsNode v) ∧
    ∀ (k : ℕ) (hk : k + 1 < P.length), t.IsParentOf P[k] P[k + 1]

/-- Replace the subtree rooted at Gorn address `v` with `sub`. -/
def replaceAt : LabeledOrderedTree L → TreeAddr → LabeledOrderedTree L → LabeledOrderedTree L
  | _, [], sub => sub
  | .node a cs, i :: rest, sub =>
    .node a (listModify cs i fun c => replaceAt c rest sub)

/-- List of all node addresses of `t` in preorder. -/
def allNodes : LabeledOrderedTree L → List TreeAddr
  | .node _ cs => [] :: go 0 cs
where
  go (idx : ℕ) : List (LabeledOrderedTree L) → List TreeAddr
    | [] => []
    | c :: rest => (allNodes c).map (idx :: ·) ++ go (idx + 1) rest

/-- List of all leaf addresses of `t` in left-to-right order. -/
def leaves : LabeledOrderedTree L → List TreeAddr
  | .node _ [] => [[]]
  | .node _ (c :: cs) => go 0 (c :: cs)
where
  go (idx : ℕ) : List (LabeledOrderedTree L) → List TreeAddr
    | [] => []
    | c :: rest => (leaves c).map (idx :: ·) ++ go (idx + 1) rest

theorem label_node (a : L) (cs : List (LabeledOrderedTree L)) :
    (node a cs).label = a := by rfl

theorem children_node (a : L) (cs : List (LabeledOrderedTree L)) :
    (node a cs).children = cs := by rfl

theorem subtreeAt_nil (t : LabeledOrderedTree L) : t.subtreeAt [] = some t := by rfl

theorem subtreeAt_cons (a : L) (cs : List (LabeledOrderedTree L)) (i : ℕ) (rest : TreeAddr) :
    (node a cs).subtreeAt (i :: rest) = (cs[i]?).bind fun c => c.subtreeAt rest := by rfl

theorem replaceAt_nil (t sub : LabeledOrderedTree L) : t.replaceAt [] sub = sub := by rfl

theorem replaceAt_cons (a : L) (cs : List (LabeledOrderedTree L)) (i : ℕ) (rest : TreeAddr)
    (sub : LabeledOrderedTree L) :
    (node a cs).replaceAt (i :: rest) sub =
      node a (listModify cs i fun c => c.replaceAt rest sub) := by rfl

theorem subtreeAt_append (t : LabeledOrderedTree L) (u v : TreeAddr) :
    t.subtreeAt (u ++ v) = (t.subtreeAt u).bind fun s => s.subtreeAt v := by
  induction u generalizing t with
  | nil => simp [subtreeAt]
  | cons i rest ih =>
    cases t with
    | node a cs =>
      simp only [List.cons_append, subtreeAt]
      cases hcs : cs[i]? with
      | none => rfl
      | some c => exact ih c

theorem isNode_iff (t : LabeledOrderedTree L) (v : TreeAddr) :
    t.IsNode v ↔ (t.subtreeAt v).isSome := by rfl

theorem isNode_nil (t : LabeledOrderedTree L) : t.IsNode [] := by
  simp [IsNode, subtreeAt]

theorem isNode_of_prefix {t : LabeledOrderedTree L} {u v : TreeAddr}
    (hpre : u <+: v) (hv : t.IsNode v) : t.IsNode u := by
  rcases hpre with ⟨w, rfl⟩
  rw [isNode_iff, subtreeAt_append] at hv
  rw [isNode_iff]
  cases hu : t.subtreeAt u with
  | none => simp [hu] at hv
  | some _ => rfl

theorem isNode_parent_of_isParentOf {t : LabeledOrderedTree L} {u v : TreeAddr}
    (h : t.IsParentOf u v) : t.IsNode u := by
  rcases h with ⟨hv, i, rfl⟩
  exact isNode_of_prefix ⟨[i], rfl⟩ hv

theorem labelAt_iff (t : LabeledOrderedTree L) (v : TreeAddr) :
    t.labelAt v = (t.subtreeAt v).map label := by rfl

theorem childrenAt_iff (t : LabeledOrderedTree L) (v : TreeAddr) :
    t.childrenAt v = ((t.subtreeAt v).map children).getD [] := by rfl

theorem outDegree_iff (t : LabeledOrderedTree L) (v : TreeAddr) :
    t.outDegree v = (t.childrenAt v).length := by rfl

theorem isLeaf_iff (t : LabeledOrderedTree L) (v : TreeAddr) :
    t.IsLeaf v ↔ t.IsNode v ∧ t.outDegree v = 0 := by rfl

theorem isNode_of_isLeaf {t : LabeledOrderedTree L} {v : TreeAddr} (h : t.IsLeaf v) :
    t.IsNode v :=
  h.1

theorem isParentOf_iff (t : LabeledOrderedTree L) (u v : TreeAddr) :
    t.IsParentOf u v ↔ t.IsNode v ∧ ∃ i, v = u ++ [i] := by rfl

theorem isDirectLeftSibling_iff (t : LabeledOrderedTree L) (u v : TreeAddr) :
    t.IsDirectLeftSibling u v ↔
      t.IsNode u ∧ t.IsNode v ∧ ∃ p i, u = p ++ [i] ∧ v = p ++ [i + 1] := by rfl

theorem isLeftSibling_iff (t : LabeledOrderedTree L) (u v : TreeAddr) :
    t.IsLeftSibling u v ↔
      t.IsNode u ∧ t.IsNode v ∧ ∃ p i j, i < j ∧ u = p ++ [i] ∧ v = p ++ [j] := by rfl

theorem isSibling_iff (t : LabeledOrderedTree L) (u v : TreeAddr) :
    t.IsSibling u v ↔
      t.IsNode u ∧ t.IsNode v ∧ ∃ p i j, i ≠ j ∧ u = p ++ [i] ∧ v = p ++ [j] := by rfl

/-- Characterization of `IsPredecessor`. -/
theorem isPredecessor_iff (t : LabeledOrderedTree L) (u v : TreeAddr) :
    t.IsPredecessor u v ↔ t.IsNode v ∧ u <+: v ∧ u ≠ v := by rfl

/-- Characterization of `IsDescendant`. -/
theorem isDescendant_iff (t : LabeledOrderedTree L) (u v : TreeAddr) :
    t.IsDescendant u v ↔ t.IsPredecessor v u := by rfl

theorem isPath_iff (t : LabeledOrderedTree L) (P : List TreeAddr) :
    t.IsPath P ↔
      P ≠ [] ∧ (∀ v ∈ P, t.IsNode v) ∧
        ∀ (k : ℕ) (hk : k + 1 < P.length), t.IsParentOf P[k] P[k + 1] := by rfl

theorem isLeaf_iff_subtreeAt (t : LabeledOrderedTree L) (v : TreeAddr) :
    t.IsLeaf v ↔ ∃ a, t.subtreeAt v = some (.node a []) := by
  rw [isLeaf_iff, isNode_iff, outDegree_iff, childrenAt_iff]
  cases h : t.subtreeAt v with
  | none => simp
  | some s =>
    cases s with
    | node a cs =>
      simp only [Option.isSome_some, Option.map_some, children, Option.getD_some,
        List.length_eq_zero_iff, true_and, Option.some.injEq, node.injEq]
      exact ⟨fun hc => ⟨a, rfl, hc⟩, fun ⟨_, _, hc⟩ => hc⟩

theorem subtreeAt_child {t : LabeledOrderedTree L} {v : TreeAddr} {a : L}
    {cs : List (LabeledOrderedTree L)} (hv : t.subtreeAt v = some (.node a cs)) (i : ℕ) :
    t.subtreeAt (v ++ [i]) = cs[i]? := by
  rw [subtreeAt_append, hv]
  simp only [Option.bind_some, subtreeAt]
  cases cs[i]? <;> rfl

theorem isNode_child_iff {t : LabeledOrderedTree L} {v : TreeAddr} {a : L}
    {cs : List (LabeledOrderedTree L)} (hv : t.subtreeAt v = some (.node a cs)) (i : ℕ) :
    t.IsNode (v ++ [i]) ↔ i < cs.length := by
  rw [isNode_iff, subtreeAt_child hv]
  cases h : cs[i]? with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Nat.not_lt]
    exact List.getElem?_eq_none_iff.mp h
  | some _ =>
    simp only [Option.isSome_some, true_iff]
    exact (List.getElem?_eq_some_iff.mp h).1

theorem subtreeAt_replaceAt_self (t : LabeledOrderedTree L) (v : TreeAddr)
    (sub : LabeledOrderedTree L) (hv : t.IsNode v) :
    (t.replaceAt v sub).subtreeAt v = some sub := by
  induction v generalizing t with
  | nil => rfl
  | cons i rest ih =>
    cases t with
    | node a cs =>
      simp only [isNode_iff, subtreeAt] at hv
      cases hcs : cs[i]? with
      | none => simp [hcs] at hv
      | some c =>
        simp only [hcs, Option.bind_some] at hv
        simp only [replaceAt, subtreeAt, listModify_getElem?_eq, hcs, Option.map_some,
          Option.bind_some]
        exact ih c hv

theorem subtreeAt_replaceAt_of_incomparable (t : LabeledOrderedTree L) (u v : TreeAddr)
    (sub : LabeledOrderedTree L) (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    (t.replaceAt u sub).subtreeAt v = t.subtreeAt v := by
  induction u generalizing t v with
  | nil => exact (h1 List.nil_prefix).elim
  | cons i u' ih =>
    cases v with
    | nil => exact (h2 List.nil_prefix).elim
    | cons j v' =>
      cases t with
      | node a cs =>
        by_cases hij : j = i
        · subst hij
          simp only [replaceAt, subtreeAt, listModify_getElem?_eq]
          cases hcs : cs[j]? with
          | none => rfl
          | some c =>
            simp only [Option.map_some, Option.bind_some]
            exact ih c v' (fun hp => h1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
              (fun hp => h2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
        · simp only [replaceAt, subtreeAt, listModify_getElem?_ne cs hij]

theorem replaceAt_comm (t : LabeledOrderedTree L) (u v : TreeAddr)
    (sub₁ sub₂ : LabeledOrderedTree L) (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    (t.replaceAt u sub₁).replaceAt v sub₂ = (t.replaceAt v sub₂).replaceAt u sub₁ := by
  induction u generalizing t v with
  | nil => exact (h1 List.nil_prefix).elim
  | cons i u' ih =>
    cases v with
    | nil => exact (h2 List.nil_prefix).elim
    | cons j v' =>
      cases t with
      | node a cs =>
        by_cases hij : i = j
        · subst hij
          simp only [replaceAt, node.injEq, true_and]
          have hmod : ∀ (l : List (LabeledOrderedTree L)) (k : ℕ)
              (f g : LabeledOrderedTree L → LabeledOrderedTree L),
              (∀ x, f (g x) = g (f x)) →
              listModify (listModify l k g) k f = listModify (listModify l k f) k g := by
            intro l k f g hfg
            induction l generalizing k with
            | nil => rfl
            | cons x xs ihx =>
              cases k with
              | zero => simp [listModify, hfg]
              | succ k' => simp [listModify, ihx]
          exact hmod cs i _ _ fun c =>
            ih c v' (fun hp => h1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
              (fun hp => h2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
        · simp only [replaceAt, node.injEq, true_and]
          exact listModify_comm cs hij _ _

theorem labelAt_replaceAt_of_prefix_ne {t : LabeledOrderedTree L} {u v : TreeAddr}
    {sub : LabeledOrderedTree L} (hpre : v <+: u) (hne : v ≠ u) :
    (t.replaceAt u sub).labelAt v = t.labelAt v := by
  induction v generalizing t u with
  | nil =>
    cases u with
    | nil => exact (hne rfl).elim
    | cons i rest =>
      cases t with
      | node a cs => rfl
  | cons j v' ih =>
    cases u with
    | nil => rcases hpre with ⟨w, hw⟩; cases hw
    | cons i u' =>
      rcases List.cons_prefix_cons.mp hpre with ⟨rfl, hpre'⟩
      have hne' : v' ≠ u' := fun h => hne (congrArg (j :: ·) h)
      cases t with
      | node a cs =>
        simp only [labelAt, replaceAt, subtreeAt, listModify_getElem?_eq]
        cases hcs : cs[j]? with
        | none => rfl
        | some c =>
          simp only [Option.map_some, Option.bind_some]
          exact ih hpre' hne'

/-- Replacing a leaf `u` by a subtree with the same root label preserves the label of every
pre-existing node `v` of `t`. -/
theorem labelAt_replaceAt_leaf {t : LabeledOrderedTree L} {u v : TreeAddr}
    {sub : LabeledOrderedTree L} (hu : t.IsLeaf u) (hlab : t.labelAt u = some sub.label)
    (hv : t.IsNode v) :
    (t.replaceAt u sub).labelAt v = t.labelAt v := by
  by_cases h1 : u <+: v
  · rcases (isLeaf_iff_subtreeAt t u).mp hu with ⟨a, hua⟩
    rcases h1 with ⟨w, rfl⟩
    cases w with
    | nil =>
      rw [List.append_nil, labelAt, subtreeAt_replaceAt_self t u sub hu.1, Option.map_some, hlab]
    | cons k ws =>
      rw [isNode_iff, subtreeAt_append, hua] at hv
      simp [subtreeAt] at hv
  · by_cases h2 : v <+: u
    · exact labelAt_replaceAt_of_prefix_ne h2 (fun h => h1 (h ▸ List.prefix_refl u))
    · rw [labelAt, subtreeAt_replaceAt_of_incomparable t u v sub h1 h2, labelAt]

theorem isNode_replaceAt_of_isNode {t : LabeledOrderedTree L} {u v : TreeAddr}
    {sub : LabeledOrderedTree L} (hu : t.IsLeaf u) (hv : t.IsNode v) :
    (t.replaceAt u sub).IsNode v := by
  by_cases h1 : u <+: v
  · rcases (isLeaf_iff_subtreeAt t u).mp hu with ⟨a, hua⟩
    rcases h1 with ⟨w, rfl⟩
    cases w with
    | nil =>
      rw [List.append_nil, isNode_iff, subtreeAt_replaceAt_self t u sub hu.1]; rfl
    | cons k ws =>
      rw [isNode_iff, subtreeAt_append, hua] at hv
      simp [subtreeAt] at hv
  · by_cases h2 : v <+: u
    · exact isNode_of_prefix h2
        (by rw [isNode_iff, subtreeAt_replaceAt_self t u sub hu.1]; rfl)
    · rw [isNode_iff, subtreeAt_replaceAt_of_incomparable t u v sub h1 h2]
      exact hv

theorem isNode_replaceAt_iff {t : LabeledOrderedTree L} {u v : TreeAddr}
    {sub : LabeledOrderedTree L} (hu : t.IsLeaf u) :
    (t.replaceAt u sub).IsNode v ↔
      t.IsNode v ∨ ∃ w, v = u ++ w ∧ sub.IsNode w := by
  constructor
  · intro hv
    by_cases h1 : u <+: v
    · rcases h1 with ⟨w, rfl⟩
      rw [isNode_iff, subtreeAt_append, subtreeAt_replaceAt_self t u sub hu.1] at hv
      exact Or.inr ⟨w, rfl, hv⟩
    · by_cases h2 : v <+: u
      · exact Or.inl (isNode_of_prefix h2 hu.1)
      · rw [isNode_iff, subtreeAt_replaceAt_of_incomparable t u v sub h1 h2] at hv
        exact Or.inl hv
  · rintro (hv | ⟨w, rfl, hw⟩)
    · exact isNode_replaceAt_of_isNode hu hv
    · rw [isNode_iff, subtreeAt_append, subtreeAt_replaceAt_self t u sub hu.1]
      exact hw

theorem childrenAt_replaceAt_length_of_ne {t : LabeledOrderedTree L} {u v : TreeAddr}
    {sub : LabeledOrderedTree L} (hu : t.IsLeaf u) (hv : t.IsNode v) (hne : v ≠ u) :
    ((t.replaceAt u sub).childrenAt v).length = (t.childrenAt v).length := by
  induction v generalizing t u with
  | nil =>
    cases u with
    | nil => exact (hne rfl).elim
    | cons i rest =>
      cases t with
      | node a cs => simp [childrenAt, subtreeAt, replaceAt, children, listModify_length]
  | cons j v' ih =>
    cases u with
    | nil =>
      rcases (isLeaf_iff_subtreeAt t []).mp hu with ⟨a, ha⟩
      simp only [subtreeAt, Option.some.injEq] at ha
      subst ha
      simp [isNode_iff, subtreeAt] at hv
    | cons i u' =>
      cases t with
      | node a cs =>
        by_cases hij : j = i
        · subst hij
          simp only [isNode_iff, subtreeAt] at hv
          cases hcs : cs[j]? with
          | none => simp [hcs] at hv
          | some c =>
            simp only [hcs, Option.bind_some] at hv
            have hu' : c.IsLeaf u' := by
              rw [isLeaf_iff_subtreeAt] at hu ⊢
              simpa [subtreeAt, hcs] using hu
            have hne' : v' ≠ u' := fun h => hne (congrArg (j :: ·) h)
            simp only [childrenAt, replaceAt, subtreeAt, listModify_getElem?_eq, hcs,
              Option.map_some, Option.bind_some]
            exact ih hu' hv hne'
        · simp only [childrenAt, replaceAt, subtreeAt, listModify_getElem?_ne cs hij]

/-- Replacing a leaf `u` does not change the label of any existing child of any node `v`. -/
theorem labelAt_replaceAt_child_of_ne {t : LabeledOrderedTree L} {u v : TreeAddr}
    {sub : LabeledOrderedTree L} (hu : t.IsLeaf u) (hlab : t.labelAt u = some sub.label)
    (k : ℕ) (hk : t.IsNode (v ++ [k])) :
    (t.replaceAt u sub).labelAt (v ++ [k]) = t.labelAt (v ++ [k]) :=
  labelAt_replaceAt_leaf hu hlab hk

private theorem mem_allNodes_go (cs : List (LabeledOrderedTree L)) (idx : ℕ) (v : TreeAddr) :
    v ∈ allNodes.go idx cs ↔
      ∃ (k : ℕ) (hk : k < cs.length) (rest : TreeAddr),
        v = (idx + k) :: rest ∧ rest ∈ allNodes cs[k] := by
  induction cs generalizing idx with
  | nil => simp [allNodes.go]
  | cons c rest ih =>
    simp only [allNodes.go, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨k, hk, r, rfl, hr⟩)
      · exact ⟨0, Nat.zero_lt_succ _, r, by simp, hr⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, r, by simp [Nat.add_assoc, Nat.add_comm 1], hr⟩
    · rintro ⟨k, hk, r, rfl, hr⟩
      cases k with
      | zero => exact Or.inl ⟨r, hr, by simp⟩
      | succ k' =>
        exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, r,
          by simp [Nat.add_assoc, Nat.add_comm 1], hr⟩

theorem mem_allNodes_iff (t : LabeledOrderedTree L) (v : TreeAddr) :
    v ∈ t.allNodes ↔ t.IsNode v := by
  induction t using ind generalizing v with
  | hnode a cs ih =>
    cases v with
    | nil => simp [allNodes, isNode_nil]
    | cons i rest =>
      simp only [allNodes, List.mem_cons, reduceCtorEq, false_or, mem_allNodes_go, Nat.zero_add,
        isNode_iff, subtreeAt]
      constructor
      · rintro ⟨k, hk, r, heq, hr⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        rw [List.getElem?_eq_getElem hk, Option.bind_some]
        exact (ih cs[i] (List.getElem_mem hk) rest).mp hr
      · intro h
        cases hcs : cs[i]? with
        | none => simp [hcs] at h
        | some c =>
          rcases List.getElem?_eq_some_iff.mp hcs with ⟨hi, rfl⟩
          simp only [hcs, Option.bind_some] at h
          exact ⟨i, hi, rest, rfl, (ih cs[i] (List.getElem_mem hi) rest).mpr h⟩

private theorem allNodes_go_nodup (cs : List (LabeledOrderedTree L)) (idx : ℕ)
    (hcs : ∀ c ∈ cs, c.allNodes.Nodup) : (allNodes.go idx cs).Nodup := by
  induction cs generalizing idx with
  | nil => simp [allNodes.go]
  | cons c rest ih =>
    simp only [allNodes.go, List.nodup_append]
    refine ⟨(hcs c List.mem_cons_self).map (idx :: ·)
        (fun _ _ hne heq => hne (List.cons.inj heq).2),
      ih (idx + 1) (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    rcases (mem_allNodes_go rest (idx + 1) _).mp hy with ⟨k, _, _, heq, _⟩
    have := (List.cons.inj heq).1
    omega

theorem allNodes_nodup (t : LabeledOrderedTree L) : t.allNodes.Nodup := by
  induction t using ind with
  | hnode a cs ih =>
    simp only [allNodes, List.nodup_cons]
    refine ⟨?_, allNodes_go_nodup cs 0 ih⟩
    intro h
    rcases (mem_allNodes_go cs 0 []).mp h with ⟨_, _, _, heq, _⟩
    cases heq

private theorem mem_leaves_go (cs : List (LabeledOrderedTree L)) (idx : ℕ) (v : TreeAddr) :
    v ∈ leaves.go idx cs ↔
      ∃ (k : ℕ) (hk : k < cs.length) (rest : TreeAddr),
        v = (idx + k) :: rest ∧ rest ∈ leaves cs[k] := by
  induction cs generalizing idx with
  | nil => simp [leaves.go]
  | cons c rest ih =>
    simp only [leaves.go, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨k, hk, r, rfl, hr⟩)
      · exact ⟨0, Nat.zero_lt_succ _, r, by simp, hr⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, r, by simp [Nat.add_assoc, Nat.add_comm 1], hr⟩
    · rintro ⟨k, hk, r, rfl, hr⟩
      cases k with
      | zero => exact Or.inl ⟨r, hr, by simp⟩
      | succ k' =>
        exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, r,
          by simp [Nat.add_assoc, Nat.add_comm 1], hr⟩

theorem mem_leaves_iff (t : LabeledOrderedTree L) (v : TreeAddr) :
    v ∈ t.leaves ↔ t.IsLeaf v := by
  induction t using ind generalizing v with
  | hnode a cs ih =>
    cases cs with
    | nil =>
      cases v with
      | nil => simp [leaves, isLeaf_iff_subtreeAt, subtreeAt]
      | cons i rest => simp [leaves, isLeaf_iff_subtreeAt, subtreeAt]
    | cons c rest =>
      cases v with
      | nil =>
        simp only [leaves, isLeaf_iff_subtreeAt, subtreeAt, Option.some.injEq, node.injEq,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro h
        rcases (mem_leaves_go (c :: rest) 0 []).mp h with ⟨_, _, _, heq, _⟩
        cases heq
      | cons i r =>
        simp only [leaves, mem_leaves_go, Nat.zero_add, isLeaf_iff_subtreeAt, subtreeAt]
        constructor
        · rintro ⟨k, hk, r', heq, hr'⟩
          rcases List.cons.inj heq with ⟨rfl, rfl⟩
          rw [List.getElem?_eq_getElem hk, Option.bind_some]
          exact (isLeaf_iff_subtreeAt _ _).mp
            ((ih (c :: rest)[i] (List.getElem_mem hk) r).mp hr')
        · rintro ⟨b, hb⟩
          cases hcs : (c :: rest)[i]? with
          | none => simp [hcs] at hb
          | some ch =>
            rcases List.getElem?_eq_some_iff.mp hcs with ⟨hi, rfl⟩
            simp only [hcs, Option.bind_some] at hb
            exact ⟨i, hi, r, rfl, (ih _ (List.getElem_mem hi) r).mpr
              ((isLeaf_iff_subtreeAt _ _).mpr ⟨b, hb⟩)⟩

private theorem leaves_go_nodup (cs : List (LabeledOrderedTree L)) (idx : ℕ)
    (hcs : ∀ c ∈ cs, c.leaves.Nodup) : (leaves.go idx cs).Nodup := by
  induction cs generalizing idx with
  | nil => simp [leaves.go]
  | cons c rest ih =>
    simp only [leaves.go, List.nodup_append]
    refine ⟨(hcs c List.mem_cons_self).map (idx :: ·)
        (fun _ _ hne heq => hne (List.cons.inj heq).2),
      ih (idx + 1) (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    rcases (mem_leaves_go rest (idx + 1) _).mp hy with ⟨k, _, _, heq, _⟩
    have := (List.cons.inj heq).1
    omega

theorem leaves_nodup (t : LabeledOrderedTree L) : t.leaves.Nodup := by
  induction t using ind with
  | hnode a cs ih =>
    cases cs with
    | nil => simp [leaves]
    | cons c rest => exact leaves_go_nodup (c :: rest) 0 ih

/-- No distinct leaves are prefixes of one another. -/
theorem not_prefix_of_isLeaf {t : LabeledOrderedTree L} {u v : TreeAddr}
    (hu : t.IsLeaf u) (hv : t.IsNode v) (hne : u ≠ v) : ¬ u <+: v := by
  rintro ⟨w, rfl⟩
  cases w with
  | nil => exact hne (by simp)
  | cons k ws =>
    rcases (isLeaf_iff_subtreeAt t u).mp hu with ⟨a, ha⟩
    rw [isNode_iff, subtreeAt_append, ha] at hv
    simp [subtreeAt] at hv

/-- Left-to-right ordering of `leaves`: earlier leaves in `t.leaves` are strictly smaller under
`addrLt`. -/
theorem leaves_pairwise_addrLt (t : LabeledOrderedTree L) :
    t.leaves.Pairwise addrLt := by
  induction t using ind with
  | hnode a cs ih =>
    cases cs with
    | nil => simp [leaves]
    | cons c rest =>
      have hgo : ∀ (l : List (LabeledOrderedTree L)) (idx : ℕ),
          (∀ ch ∈ l, ch.leaves.Pairwise addrLt) → (leaves.go idx l).Pairwise addrLt := by
        intro l idx hl
        induction l generalizing idx with
        | nil => simp [leaves.go]
        | cons ch rs ihr =>
          simp only [leaves.go, List.pairwise_append]
          refine ⟨?_, ihr (idx + 1) (fun x hx => hl x (List.mem_cons_of_mem ch hx)), ?_⟩
          · exact (hl ch List.mem_cons_self).map (idx :: ·) (fun _ _ h => Or.inr ⟨rfl, h⟩)
          · intro u hu v hv
            rcases List.mem_map.mp hu with ⟨ru, _, rfl⟩
            rcases (mem_leaves_go rs (idx + 1) v).mp hv with ⟨k, _, rv, rfl, _⟩
            exact Or.inl (by omega)
      exact hgo (c :: rest) 0 ih

end LabeledOrderedTree

end Papers.arxiv_2409_06972
