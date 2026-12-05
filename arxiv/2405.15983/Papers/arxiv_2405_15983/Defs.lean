module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "Hierarchical Clustering
   via Local Search", arXiv:2405.15983, https://arxiv.org/abs/2405.15983. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hierarchical Clustering Trees, Dasgupta Cost, Moseley–Wang Revenue, and Interchanges

Core definitions and foundational characterizations for Hossein Jowhari, *Hierarchical Clustering
via Local Search* (`arXiv:2405.15983`), Sections 1–2.

## Main definitions

- `OrderedBTree`: ordered full binary trees with leaves labeled in `α`.
- `UnorderedBTree`: unordered full binary trees, obtained by quotienting `OrderedBTree` by child
  swaps (`UnorderedEquiv`).
- `HCTree`: hierarchical clustering (HC) tree of order `n` (Definition 1, `main.tex:180-181`),
  an unordered full binary tree with `n` leaves uniquely labeled by `Fin n`.
- `dasguptaCost`, `mwRevenue`: Dasgupta's cost function (`def:dasgupta`, `main.tex:147-150`) and
  Moseley–Wang's revenue function (`def:MW`, `main.tex:155-158`).
- `cutWeight`, `mergeCost`, `mergeRev`, `treeMergeCost`, `treeMergeRev`: merge-based formulations
  (`main.tex:394-410`).
- `InterchangeStep`, `HCInterchange`, `IsProfitableInterchange`, `IsLocallyOptimal`: the nearest
  neighbor interchange operation (Figure 2, `main.tex:187-313`) and local optimality
  (`def:locallyoptimal`, `main.tex:318-321`).
- `LocalEdgeCondition`: the edge-wise characterization of local optimality (`obs:locallyoptimal`).

## Main results

- `dasguptaCost_eq_treeMergeCost`, `mwRevenue_eq_treeMergeRev`: equivalence between LCA-based and
  merge-based formulations (`main.tex:399-410`).
- `dasguptaCost_add_mwRevenue`: Fact 2 (`fact:revcost`, `main.tex:369-372`).
- `mwRevenue_le_optimal_upper_bound`: universal revenue upper bound (`main.tex:170`).
- `exists_interchange_revenue_change`: exact revenue change under an interchange
  (`main.tex:386-387`).
- `isLocallyOptimal_iff`: Observation 3 (`obs:locallyoptimal`, `main.tex:378-383`).
-/

public section

namespace Papers.arxiv_2405_15983

open scoped BigOperators

/-! ### Ordered and unordered full binary trees -/

/-- An ordered full binary tree whose leaves carry labels in `α`. Every internal node has
exactly two children. -/
inductive OrderedBTree (α : Type*) : Type _
  | leaf (a : α) : OrderedBTree α
  | node (left right : OrderedBTree α) : OrderedBTree α
  deriving DecidableEq

namespace OrderedBTree

variable {α : Type*}

/-- Number of leaves of an ordered full binary tree. -/
@[expose] def leafCount : OrderedBTree α → ℕ
  | .leaf _ => 1
  | .node l r => l.leafCount + r.leafCount

@[simp]
theorem leafCount_leaf (a : α) : (leaf a).leafCount = 1 := rfl

@[simp]
theorem leafCount_node (l r : OrderedBTree α) :
    (node l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Total number of nodes (leaves plus internal nodes) of an ordered full binary tree. -/
@[expose] def nodeCount : OrderedBTree α → ℕ
  | .leaf _ => 1
  | .node l r => 1 + l.nodeCount + r.nodeCount

@[simp]
theorem nodeCount_leaf (a : α) : (leaf a).nodeCount = 1 := rfl

@[simp]
theorem nodeCount_node (l r : OrderedBTree α) :
    (node l r).nodeCount = 1 + l.nodeCount + r.nodeCount := rfl

/-- Height of an ordered full binary tree (`0` for a single leaf). -/
@[expose] def height : OrderedBTree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + max l.height r.height

@[simp]
theorem height_leaf (a : α) : (leaf a).height = 0 := rfl

@[simp]
theorem height_node (l r : OrderedBTree α) :
    (node l r).height = 1 + max l.height r.height := rfl

/-- Finset of leaf labels occurring in an ordered full binary tree. -/
@[expose] def leaves [DecidableEq α] : OrderedBTree α → Finset α
  | .leaf a => {a}
  | .node l r => l.leaves ∪ r.leaves

@[simp]
theorem leaves_leaf [DecidableEq α] (a : α) : (leaf a).leaves = {a} := rfl

@[simp]
theorem leaves_node [DecidableEq α] (l r : OrderedBTree α) :
    (node l r).leaves = l.leaves ∪ r.leaves := rfl

/-- Every full binary tree has at least one leaf. -/
theorem leafCount_pos (t : OrderedBTree α) : 0 < t.leafCount := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | node _ _ hl _ => exact Nat.add_pos_left hl _

/-- A full binary tree with `n` leaves has `2n - 1` nodes in total. -/
theorem nodeCount_add_one (t : OrderedBTree α) : t.nodeCount + 1 = 2 * t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node _ _ hl hr => simp only [nodeCount, leafCount]; omega

/-- The leaf set of an ordered full binary tree is nonempty. -/
theorem leaves_nonempty [DecidableEq α] (t : OrderedBTree α) : t.leaves.Nonempty := by
  induction t with
  | leaf a => exact ⟨a, Finset.mem_singleton_self a⟩
  | node _ _ hl _ => exact hl.mono Finset.subset_union_left

/-- The number of distinct leaf labels is at most the leaf count. -/
theorem card_leaves_le_leafCount [DecidableEq α] (t : OrderedBTree α) :
    t.leaves.card ≤ t.leafCount := by
  induction t with
  | leaf a => simp [leaves, leafCount]
  | node l r hl hr =>
    calc (l.leaves ∪ r.leaves).card
        ≤ l.leaves.card + r.leaves.card := Finset.card_union_le _ _
      _ ≤ l.leafCount + r.leafCount := Nat.add_le_add hl hr

/-- Size (leaf count) of the subtree rooted at the lowest common ancestor of `i` and `j`, defined
symmetrically in the two children so it is invariant under child swaps. -/
def lcaSize [DecidableEq α] : OrderedBTree α → α → α → ℕ
  | .leaf _, _, _ => 1
  | .node l r, i, j =>
    if (i ∈ l.leaves ∧ j ∈ l.leaves) ∧ (i ∈ r.leaves ∧ j ∈ r.leaves) then
      min (l.lcaSize i j) (r.lcaSize i j)
    else if i ∈ l.leaves ∧ j ∈ l.leaves then l.lcaSize i j
    else if i ∈ r.leaves ∧ j ∈ r.leaves then r.lcaSize i j
    else l.leafCount + r.leafCount

@[simp]
theorem lcaSize_leaf [DecidableEq α] (a i j : α) :
    (OrderedBTree.leaf a).lcaSize i j = 1 := by
  rfl

theorem lcaSize_symm [DecidableEq α] (t : OrderedBTree α) (i j : α) :
    t.lcaSize i j = t.lcaSize j i := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr =>
    simp only [lcaSize, and_comm, hl, hr]

/-- Equivalence of ordered full binary trees modulo reordering of children at any internal node. -/
inductive UnorderedEquiv : OrderedBTree α → OrderedBTree α → Prop
  | leaf (a : α) : UnorderedEquiv (.leaf a) (.leaf a)
  | node {l₁ r₁ l₂ r₂ : OrderedBTree α} :
      UnorderedEquiv l₁ l₂ → UnorderedEquiv r₁ r₂ →
      UnorderedEquiv (.node l₁ r₁) (.node l₂ r₂)
  | node_swap {l₁ r₁ l₂ r₂ : OrderedBTree α} :
      UnorderedEquiv l₁ r₂ → UnorderedEquiv r₁ l₂ →
      UnorderedEquiv (.node l₁ r₁) (.node l₂ r₂)

theorem UnorderedEquiv.refl (t : OrderedBTree α) : UnorderedEquiv t t := by
  induction t with
  | leaf a => exact .leaf a
  | node _ _ hl hr => exact .node hl hr

theorem UnorderedEquiv.symm {t₁ t₂ : OrderedBTree α} (h : UnorderedEquiv t₁ t₂) :
    UnorderedEquiv t₂ t₁ := by
  induction h with
  | leaf a => exact .leaf a
  | node _ _ hl hr => exact .node hl hr
  | node_swap _ _ hl hr => exact .node_swap hr hl

theorem UnorderedEquiv.trans {t₁ t₂ t₃ : OrderedBTree α}
    (h₁₂ : UnorderedEquiv t₁ t₂) (h₂₃ : UnorderedEquiv t₂ t₃) :
    UnorderedEquiv t₁ t₃ := by
  induction h₁₂ generalizing t₃ with
  | leaf a => exact h₂₃
  | node _ _ ihl ihr =>
    cases h₂₃ with
    | node hl hr => exact .node (ihl hl) (ihr hr)
    | node_swap hl hr => exact .node_swap (ihl hl) (ihr hr)
  | node_swap _ _ ihl ihr =>
    cases h₂₃ with
    | node hl hr => exact .node_swap (ihl hr) (ihr hl)
    | node_swap hl hr => exact .node (ihl hr) (ihr hl)

/-- Boolean decision procedure for `UnorderedEquiv`. -/
def unorderedEqb [DecidableEq α] : OrderedBTree α → OrderedBTree α → Bool
  | .leaf a, .leaf b => decide (a = b)
  | .node l₁ r₁, .node l₂ r₂ =>
    (unorderedEqb l₁ l₂ && unorderedEqb r₁ r₂) ||
    (unorderedEqb l₁ r₂ && unorderedEqb r₁ l₂)
  | _, _ => false

theorem unorderedEqb_eq_true_iff [DecidableEq α] (t₁ t₂ : OrderedBTree α) :
    unorderedEqb t₁ t₂ = true ↔ UnorderedEquiv t₁ t₂ := by
  induction t₁ generalizing t₂ with
  | leaf a =>
    cases t₂ with
    | leaf b =>
      simp only [unorderedEqb, decide_eq_true_eq]
      exact ⟨fun h ↦ h ▸ .leaf a, fun h ↦ by cases h; rfl⟩
    | node _ _ =>
      simp only [unorderedEqb, Bool.false_eq_true, false_iff]
      intro h; cases h
  | node l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ =>
      simp only [unorderedEqb, Bool.false_eq_true, false_iff]
      intro h; cases h
    | node l₂ r₂ =>
      simp only [unorderedEqb, Bool.or_eq_true, Bool.and_eq_true, ihl, ihr]
      constructor
      · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩)
        · exact .node hl hr
        · exact .node_swap hl hr
      · intro h
        cases h with
        | node hl hr => exact Or.inl ⟨hl, hr⟩
        | node_swap hl hr => exact Or.inr ⟨hl, hr⟩

instance instDecidableRelUnorderedEquiv [DecidableEq α] :
    DecidableRel (UnorderedEquiv (α := α)) :=
  fun t₁ t₂ ↦ decidable_of_iff (unorderedEqb t₁ t₂ = true) (unorderedEqb_eq_true_iff t₁ t₂)

theorem UnorderedEquiv.leafCount_eq {t₁ t₂ : OrderedBTree α} (h : UnorderedEquiv t₁ t₂) :
    t₁.leafCount = t₂.leafCount := by
  induction h with
  | leaf _ => rfl
  | node _ _ hl hr => simp only [leafCount, hl, hr]
  | node_swap _ _ hl hr => simp only [leafCount, hl, hr, Nat.add_comm]

theorem UnorderedEquiv.nodeCount_eq {t₁ t₂ : OrderedBTree α} (h : UnorderedEquiv t₁ t₂) :
    t₁.nodeCount = t₂.nodeCount := by
  have hc := h.leafCount_eq
  have h1 := t₁.nodeCount_add_one
  have h2 := t₂.nodeCount_add_one
  omega

theorem UnorderedEquiv.height_eq {t₁ t₂ : OrderedBTree α} (h : UnorderedEquiv t₁ t₂) :
    t₁.height = t₂.height := by
  induction h with
  | leaf _ => rfl
  | node _ _ hl hr => simp only [height, hl, hr]
  | node_swap _ _ hl hr => simp only [height, hl, hr, Nat.max_comm]

theorem UnorderedEquiv.leaves_eq [DecidableEq α] {t₁ t₂ : OrderedBTree α}
    (h : UnorderedEquiv t₁ t₂) : t₁.leaves = t₂.leaves := by
  induction h with
  | leaf _ => rfl
  | node _ _ hl hr => simp only [leaves, hl, hr]
  | node_swap _ _ hl hr => simp only [leaves, hl, hr, Finset.union_comm]

theorem UnorderedEquiv.lcaSize_eq [DecidableEq α] {t₁ t₂ : OrderedBTree α}
    (h : UnorderedEquiv t₁ t₂) (i j : α) : t₁.lcaSize i j = t₂.lcaSize i j := by
  induction h with
  | leaf _ => rfl
  | node hl hr ihl ihr =>
    simp only [lcaSize, hl.leaves_eq, hr.leaves_eq, hl.leafCount_eq, hr.leafCount_eq, ihl, ihr]
  | node_swap hl hr ihl ihr =>
    rename_i l₁ r₁ l₂ r₂
    simp only [lcaSize, hl.leaves_eq, hr.leaves_eq, hl.leafCount_eq, hr.leafCount_eq, ihl, ihr]
    by_cases hA : i ∈ r₂.leaves ∧ j ∈ r₂.leaves <;>
      by_cases hB : i ∈ l₂.leaves ∧ j ∈ l₂.leaves <;>
      simp [hA, hB, Nat.min_comm, Nat.add_comm]

/-- Setoid on `OrderedBTree α` identifying trees modulo reordering of children. -/
@[expose] def unorderedSetoid (α : Type*) : Setoid (OrderedBTree α) where
  r := UnorderedEquiv
  iseqv := ⟨UnorderedEquiv.refl, UnorderedEquiv.symm, UnorderedEquiv.trans⟩

end OrderedBTree

/-- An unordered full binary tree with leaves labeled in `α`, obtained by quotienting
`OrderedBTree α` by child swaps. -/
@[expose] def UnorderedBTree (α : Type*) : Type _ :=
  Quotient (OrderedBTree.unorderedSetoid α)

/-- Canonical projection from an ordered full binary tree to an unordered full binary tree. -/
@[expose] def OrderedBTree.toUnordered {α : Type*} (t : OrderedBTree α) : UnorderedBTree α :=
  Quotient.mk (OrderedBTree.unorderedSetoid α) t

namespace UnorderedBTree

variable {α : Type*}

instance instDecidableEq [DecidableEq α] : DecidableEq (UnorderedBTree α) :=
  @Quotient.decidableEq _ (OrderedBTree.unorderedSetoid α)
    OrderedBTree.instDecidableRelUnorderedEquiv

/-- The single-leaf unordered binary tree labeled `a`. -/
def leaf (a : α) : UnorderedBTree α :=
  Quotient.mk (OrderedBTree.unorderedSetoid α) (.leaf a)

/-- The unordered binary tree formed by joining two child subtrees `l` and `r`. -/
def node (l r : UnorderedBTree α) : UnorderedBTree α :=
  Quotient.lift₂ (fun a b ↦ Quotient.mk (OrderedBTree.unorderedSetoid α) (.node a b))
    (fun _ _ _ _ hl hr ↦ Quotient.sound (.node hl hr)) l r

/-- Children in an unordered full binary tree have no distinguished left/right order. -/
theorem node_comm (l r : UnorderedBTree α) : node l r = node r l := by
  refine Quotient.inductionOn₂ l r fun a b ↦ Quotient.sound ?_
  exact OrderedBTree.UnorderedEquiv.node_swap (.refl a) (.refl b)

/-- Structural induction principle for `UnorderedBTree α`. -/
theorem inductionOn {motive : UnorderedBTree α → Prop} (t : UnorderedBTree α)
    (leaf : ∀ a, motive (.leaf a))
    (node : ∀ l r, motive l → motive r → motive (.node l r)) : motive t := by
  refine Quotient.inductionOn t fun x ↦ ?_
  induction x with
  | leaf a => exact leaf a
  | node l r ihl ihr => exact node (Quotient.mk _ l) (Quotient.mk _ r) ihl ihr

theorem leaf_ne_node (a : α) (l r : UnorderedBTree α) : leaf a ≠ node l r := by
  refine Quotient.inductionOn₂ l r fun x y h ↦ ?_
  have h' := Quotient.exact h
  cases h'

theorem leaf_injective : Function.Injective (leaf (α := α)) := by
  intro a b h
  have h' := Quotient.exact h
  cases h'
  rfl

@[simp]
theorem toUnordered_leaf (a : α) : (OrderedBTree.leaf a).toUnordered = leaf a := by
  rfl

@[simp]
theorem toUnordered_node (l r : OrderedBTree α) :
    (OrderedBTree.node l r).toUnordered = node l.toUnordered r.toUnordered := by
  rfl

theorem exists_ordered_rep (t : UnorderedBTree α) :
    ∃ o : OrderedBTree α, o.toUnordered = t :=
  Quotient.exists_rep t

/-- Two internal nodes are equal iff their unordered pairs of children agree. -/
theorem node_eq_node_iff {l₁ r₁ l₂ r₂ : UnorderedBTree α} :
    node l₁ r₁ = node l₂ r₂ ↔ (l₁ = l₂ ∧ r₁ = r₂) ∨ (l₁ = r₂ ∧ r₁ = l₂) := by
  refine Quotient.inductionOn₂ l₁ r₁ fun a₁ b₁ ↦ ?_
  refine Quotient.inductionOn₂ l₂ r₂ fun a₂ b₂ ↦ ?_
  constructor
  · intro h
    have h' := Quotient.exact h
    cases h' with
    | node hl hr => exact Or.inl ⟨Quotient.sound hl, Quotient.sound hr⟩
    | node_swap hl hr => exact Or.inr ⟨Quotient.sound hl, Quotient.sound hr⟩
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩)
    · exact Quotient.sound (.node (Quotient.exact hl) (Quotient.exact hr))
    · exact Quotient.sound (.node_swap (Quotient.exact hl) (Quotient.exact hr))

/-- Number of leaves of an unordered full binary tree. -/
def leafCount (t : UnorderedBTree α) : ℕ :=
  Quotient.lift OrderedBTree.leafCount (fun _ _ h ↦ OrderedBTree.UnorderedEquiv.leafCount_eq h) t

@[simp]
theorem leafCount_leaf (a : α) : (leaf a).leafCount = 1 := by
  rfl

@[simp]
theorem leafCount_node (l r : UnorderedBTree α) :
    (node l r).leafCount = l.leafCount + r.leafCount :=
  Quotient.inductionOn₂ l r fun _ _ ↦ rfl

theorem leafCount_pos (t : UnorderedBTree α) : 0 < t.leafCount :=
  Quotient.inductionOn t OrderedBTree.leafCount_pos

@[simp]
theorem leafCount_toUnordered (t : OrderedBTree α) : t.toUnordered.leafCount = t.leafCount := by
  rfl

/-- Total number of nodes (leaves plus internal nodes) of an unordered full binary tree. -/
def nodeCount (t : UnorderedBTree α) : ℕ :=
  Quotient.lift OrderedBTree.nodeCount (fun _ _ h ↦ OrderedBTree.UnorderedEquiv.nodeCount_eq h) t

@[simp]
theorem nodeCount_leaf (a : α) : (leaf a).nodeCount = 1 := by
  rfl

@[simp]
theorem nodeCount_node (l r : UnorderedBTree α) :
    (node l r).nodeCount = 1 + l.nodeCount + r.nodeCount :=
  Quotient.inductionOn₂ l r fun _ _ ↦ rfl

theorem nodeCount_add_one (t : UnorderedBTree α) : t.nodeCount + 1 = 2 * t.leafCount :=
  Quotient.inductionOn t OrderedBTree.nodeCount_add_one

/-- Height of an unordered full binary tree (`0` for a leaf). -/
def height (t : UnorderedBTree α) : ℕ :=
  Quotient.lift OrderedBTree.height (fun _ _ h ↦ OrderedBTree.UnorderedEquiv.height_eq h) t

@[simp]
theorem height_leaf (a : α) : (leaf a).height = 0 := by
  rfl

@[simp]
theorem height_node (l r : UnorderedBTree α) :
    (node l r).height = 1 + max l.height r.height :=
  Quotient.inductionOn₂ l r fun _ _ ↦ rfl

@[simp]
theorem height_toUnordered (t : OrderedBTree α) : t.toUnordered.height = t.height := by
  rfl

/-- Set of leaf labels of an unordered full binary tree. -/
def leaves [DecidableEq α] (t : UnorderedBTree α) : Finset α :=
  Quotient.lift OrderedBTree.leaves (fun _ _ h ↦ OrderedBTree.UnorderedEquiv.leaves_eq h) t

@[simp]
theorem leaves_leaf [DecidableEq α] (a : α) : (leaf a).leaves = {a} := by
  rfl

@[simp]
theorem leaves_node [DecidableEq α] (l r : UnorderedBTree α) :
    (node l r).leaves = l.leaves ∪ r.leaves :=
  Quotient.inductionOn₂ l r fun _ _ ↦ rfl

@[simp]
theorem leaves_toUnordered [DecidableEq α] (t : OrderedBTree α) :
    t.toUnordered.leaves = t.leaves := by
  rfl

theorem leaves_nonempty [DecidableEq α] (t : UnorderedBTree α) : t.leaves.Nonempty :=
  Quotient.inductionOn t OrderedBTree.leaves_nonempty

theorem card_leaves_le_leafCount [DecidableEq α] (t : UnorderedBTree α) :
    t.leaves.card ≤ t.leafCount :=
  Quotient.inductionOn t OrderedBTree.card_leaves_le_leafCount

/-- Every leaf label occurs at most once in `t` (equivalently, `t.leaves.card = t.leafCount`). -/
def IsUniqueLeaf [DecidableEq α] (t : UnorderedBTree α) : Prop :=
  t.leaves.card = t.leafCount

theorem IsUniqueLeaf.card_leaves [DecidableEq α] {t : UnorderedBTree α} (h : t.IsUniqueLeaf) :
    t.leaves.card = t.leafCount := h

theorem isUniqueLeaf_of_card_leaves [DecidableEq α] {t : UnorderedBTree α}
    (h : t.leaves.card = t.leafCount) : t.IsUniqueLeaf := h

theorem isUniqueLeaf_leaf [DecidableEq α] (a : α) : (leaf a).IsUniqueLeaf := by
  simp [IsUniqueLeaf]

theorem isUniqueLeaf_node_iff [DecidableEq α] {l r : UnorderedBTree α} :
    (node l r).IsUniqueLeaf ↔ l.IsUniqueLeaf ∧ r.IsUniqueLeaf ∧ Disjoint l.leaves r.leaves := by
  simp only [IsUniqueLeaf, leaves_node, leafCount_node]
  have hl := l.card_leaves_le_leafCount
  have hr := r.card_leaves_le_leafCount
  have hu := Finset.card_union_add_card_inter l.leaves r.leaves
  constructor
  · intro h
    have hint : (l.leaves ∩ r.leaves).card = 0 := by omega
    refine ⟨by omega, by omega, Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hint)⟩
  · rintro ⟨hlu, hru, hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, hlu, hru]

/-- `lcaSize t i j` is the number of leaves in the subtree of `t` rooted at the lowest common
ancestor of `i` and `j`. -/
def lcaSize [DecidableEq α] (t : UnorderedBTree α) (i j : α) : ℕ :=
  Quotient.lift (fun x ↦ x.lcaSize i j)
    (fun _ _ h ↦ OrderedBTree.UnorderedEquiv.lcaSize_eq h i j) t

@[simp]
theorem lcaSize_leaf [DecidableEq α] (a i j : α) : (leaf a).lcaSize i j = 1 := by
  rfl

theorem lcaSize_symm [DecidableEq α] (t : UnorderedBTree α) (i j : α) :
    t.lcaSize i j = t.lcaSize j i :=
  Quotient.inductionOn t fun x ↦ x.lcaSize_symm i j

theorem lcaSize_node_of_disjoint [DecidableEq α] {l r : UnorderedBTree α}
    (hdisj : Disjoint l.leaves r.leaves) (i j : α) :
    (node l r).lcaSize i j =
      if i ∈ l.leaves ∧ j ∈ l.leaves then l.lcaSize i j
      else if i ∈ r.leaves ∧ j ∈ r.leaves then r.lcaSize i j
      else l.leafCount + r.leafCount := by
  refine Quotient.inductionOn₂ l r (fun x y hdisj ↦ ?_) hdisj
  change OrderedBTree.lcaSize (.node x y) i j =
    if i ∈ x.leaves ∧ j ∈ x.leaves then x.lcaSize i j
    else if i ∈ y.leaves ∧ j ∈ y.leaves then y.lcaSize i j
    else x.leafCount + y.leafCount
  simp only [OrderedBTree.lcaSize]
  have hnotboth : ¬ ((i ∈ x.leaves ∧ j ∈ x.leaves) ∧ (i ∈ y.leaves ∧ j ∈ y.leaves)) := by
    rintro ⟨⟨hi, _⟩, ⟨hi', _⟩⟩
    exact Finset.disjoint_left.mp hdisj hi hi'
  simp [hnotboth]

theorem lcaSize_le_leafCount [DecidableEq α] (t : UnorderedBTree α) (i j : α) :
    t.lcaSize i j ≤ t.leafCount := by
  refine Quotient.inductionOn t fun x ↦ ?_
  induction x with
  | leaf _ => exact le_rfl
  | node l r ihl ihr =>
    change OrderedBTree.lcaSize (.node l r) i j ≤ l.leafCount + r.leafCount
    simp only [OrderedBTree.lcaSize]
    split_ifs
    · exact le_trans (min_le_left _ _) (le_trans ihl (Nat.le_add_right _ _))
    · exact le_trans ihl (Nat.le_add_right _ _)
    · exact le_trans ihr (Nat.le_add_left _ _)
    · exact le_rfl

theorem two_le_lcaSize_of_ne [DecidableEq α] {t : UnorderedBTree α} (hu : t.IsUniqueLeaf)
    {i j : α} (hi : i ∈ t.leaves) (hj : j ∈ t.leaves) (hne : i ≠ j) :
    2 ≤ t.lcaSize i j := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a =>
    simp only [leaves_leaf, Finset.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hne
  | node l r ihl ihr =>
    obtain ⟨hlu, hru, hdisj⟩ := isUniqueLeaf_node_iff.mp hu
    rw [lcaSize_node_of_disjoint hdisj]
    split_ifs with h1 h2
    · exact ihl hlu h1.1 h1.2
    · exact ihr hru h2.1 h2.2
    · have := l.leafCount_pos
      have := r.leafCount_pos
      omega

/-- Subtree relation on unordered full binary trees: `HasSubtree t s` means `s` appears as a
subtree of `t`. -/
inductive HasSubtree : UnorderedBTree α → UnorderedBTree α → Prop
  | refl (t : UnorderedBTree α) : HasSubtree t t
  | left {l r s : UnorderedBTree α} : HasSubtree l s → HasSubtree (.node l r) s

theorem HasSubtree.right {l r s : UnorderedBTree α} (h : HasSubtree r s) :
    HasSubtree (.node l r) s := by
  rw [node_comm]
  exact .left h

theorem HasSubtree.trans {t u s : UnorderedBTree α}
    (h₁ : HasSubtree t u) (h₂ : HasSubtree u s) : HasSubtree t s := by
  induction h₁ with
  | refl _ => exact h₂
  | left _ ih => exact .left (ih h₂)

theorem HasSubtree.leaves_subset [DecidableEq α] {t s : UnorderedBTree α}
    (h : HasSubtree t s) : s.leaves ⊆ t.leaves := by
  induction h with
  | refl _ => exact Finset.Subset.rfl
  | left _ ih =>
    rw [leaves_node]
    exact ih.trans Finset.subset_union_left

theorem HasSubtree.leafCount_le {t s : UnorderedBTree α} (h : HasSubtree t s) :
    s.leafCount ≤ t.leafCount := by
  induction h with
  | refl _ => exact le_rfl
  | left _ ih =>
    rw [leafCount_node]
    exact le_trans ih (Nat.le_add_right _ _)

theorem HasSubtree.isUniqueLeaf [DecidableEq α] {t s : UnorderedBTree α}
    (ht : t.IsUniqueLeaf) (h : HasSubtree t s) : s.IsUniqueLeaf := by
  induction h with
  | refl _ => exact ht
  | left _ ih => exact ih (isUniqueLeaf_node_iff.mp ht).1

theorem HasSubtree.eq_of_leaves_eq [DecidableEq α] {t s : UnorderedBTree α}
    (ht : t.IsUniqueLeaf) (h : HasSubtree t s) (hle : t.leaves ⊆ s.leaves) : s = t := by
  cases h with
  | refl => rfl
  | left hs =>
    rename_i l r
    obtain ⟨_, _, hdisj⟩ := isUniqueLeaf_node_iff.mp ht
    obtain ⟨a, ha⟩ := r.leaves_nonempty
    rw [leaves_node] at hle
    have ha_s : a ∈ s.leaves := hle (Finset.mem_union_right l.leaves ha)
    have ha_l : a ∈ l.leaves := hs.leaves_subset ha_s
    exact absurd ha (Finset.disjoint_left.mp hdisj ha_l)

theorem HasSubtree.leaf_iff {a : α} {s : UnorderedBTree α} :
    HasSubtree (.leaf a) s ↔ s = .leaf a := by
  constructor
  · intro h
    generalize ht : leaf a = t at h
    cases h with
    | refl => rfl
    | left _ =>
      rename_i l r _
      exact absurd ht (leaf_ne_node a l r)
  · rintro rfl
    exact .refl _

theorem HasSubtree.node_iff {l r s : UnorderedBTree α} :
    HasSubtree (.node l r) s ↔ s = .node l r ∨ HasSubtree l s ∨ HasSubtree r s := by
  constructor
  · intro h
    generalize ht : node l r = t at h
    cases h with
    | refl => exact Or.inl rfl
    | left h' =>
      rename_i l' r'
      rcases node_eq_node_iff.mp ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  · rintro (rfl | hl | hr)
    · exact .refl _
    · exact .left hl
    · exact .right hr

/-- Two subtrees of a unique-leaf tree have either disjoint leaf sets or nested leaf sets. -/
theorem HasSubtree.disjoint_or_subset [DecidableEq α] {t s₁ s₂ : UnorderedBTree α}
    (ht : t.IsUniqueLeaf) (h₁ : HasSubtree t s₁) (h₂ : HasSubtree t s₂) :
    Disjoint s₁.leaves s₂.leaves ∨ HasSubtree s₁ s₂ ∨ HasSubtree s₂ s₁ := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a =>
    rw [HasSubtree.leaf_iff] at h₁ h₂
    subst h₁; subst h₂
    exact Or.inr (Or.inl (.refl _))
  | node l r ihl ihr =>
    obtain ⟨hlu, hru, hdisj⟩ := isUniqueLeaf_node_iff.mp ht
    rw [HasSubtree.node_iff] at h₁ h₂
    rcases h₁ with rfl | h₁l | h₁r
    · rcases h₂ with rfl | h₂l | h₂r
      · exact Or.inr (Or.inl (.refl _))
      · exact Or.inr (Or.inl (.left h₂l))
      · exact Or.inr (Or.inl (.right h₂r))
    · rcases h₂ with rfl | h₂l | h₂r
      · exact Or.inr (Or.inr (.left h₁l))
      · exact ihl hlu h₁l h₂l
      · exact Or.inl (hdisj.mono h₁l.leaves_subset h₂r.leaves_subset)
    · rcases h₂ with rfl | h₂l | h₂r
      · exact Or.inr (Or.inr (.right h₁r))
      · exact Or.inl (hdisj.symm.mono h₁r.leaves_subset h₂l.leaves_subset)
      · exact ihr hru h₁r h₂r

end UnorderedBTree

/-! ### Hierarchical clustering (HC) trees (Definition 1) -/

/-- A hierarchical clustering (HC) tree of order `n` (Definition 1, `main.tex:180-181`):
an unordered full binary tree with `n` leaves uniquely labeled by `Fin n`. -/
@[ext]
structure HCTree (n : ℕ) where
  /-- The underlying unordered full binary tree with leaves in `Fin n`. -/
  toUnorderedBTree : UnorderedBTree (Fin n)
  /-- The tree has exactly `n` leaves. -/
  leafCount_eq : toUnorderedBTree.leafCount = n
  /-- Every label in `Fin n` appears as a leaf of the tree. -/
  leaves_eq_univ : toUnorderedBTree.leaves = Finset.univ

namespace HCTree

variable {n : ℕ}

instance instDecidableEq : DecidableEq (HCTree n) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.toUnorderedBTree = T₂.toUnorderedBTree)
    ⟨fun h ↦ HCTree.ext h, fun h ↦ h ▸ rfl⟩

/-- Every HC tree has unique leaf labels. -/
theorem isUniqueLeaf (T : HCTree n) : T.toUnorderedBTree.IsUniqueLeaf := by
  simp only [UnorderedBTree.IsUniqueLeaf, T.leaves_eq_univ, T.leafCount_eq, Finset.card_univ,
    Fintype.card_fin]

/-- Any HC tree of order `n` witnesses `0 < n`. -/
theorem order_pos (T : HCTree n) : 0 < n := by
  rw [← T.leafCount_eq]
  exact T.toUnorderedBTree.leafCount_pos

/-- Number of leaves in the subtree rooted at the lowest common ancestor of `i` and `j`. -/
def lcaSize (T : HCTree n) (i j : Fin n) : ℕ :=
  T.toUnorderedBTree.lcaSize i j

theorem lcaSize_symm (T : HCTree n) (i j : Fin n) : T.lcaSize i j = T.lcaSize j i :=
  T.toUnorderedBTree.lcaSize_symm i j

theorem lcaSize_le (T : HCTree n) (i j : Fin n) : T.lcaSize i j ≤ n := by
  simpa only [lcaSize, T.leafCount_eq] using T.toUnorderedBTree.lcaSize_le_leafCount i j

theorem two_le_lcaSize_of_ne (T : HCTree n) {i j : Fin n} (hne : i ≠ j) :
    2 ≤ T.lcaSize i j := by
  refine UnorderedBTree.two_le_lcaSize_of_ne T.isUniqueLeaf ?_ ?_ hne
  · rw [T.leaves_eq_univ]; exact Finset.mem_univ i
  · rw [T.leaves_eq_univ]; exact Finset.mem_univ j

end HCTree

/-! ### Pairwise weights, Dasgupta cost, and Moseley–Wang revenue -/

/-- Cut similarity weight `w(A, B) = ∑ i ∈ A, ∑ j ∈ B, w(i, j)` (`main.tex:367`). -/
def cutWeight {α : Type*} (w : α → α → ℝ) (A B : Finset α) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, w i j

theorem cutWeight_eq_sum {α : Type*} (w : α → α → ℝ) (A B : Finset α) :
    cutWeight w A B = ∑ i ∈ A, ∑ j ∈ B, w i j := by
  rfl

theorem cutWeight_symm {α : Type*} {w : α → α → ℝ} (hw : ∀ i j, w i j = w j i)
    (A B : Finset α) : cutWeight w A B = cutWeight w B A := by
  simp only [cutWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hw i j

@[simp]
theorem cutWeight_empty_left {α : Type*} (w : α → α → ℝ) (B : Finset α) :
    cutWeight w ∅ B = 0 := by
  simp [cutWeight]

@[simp]
theorem cutWeight_empty_right {α : Type*} (w : α → α → ℝ) (A : Finset α) :
    cutWeight w A ∅ = 0 := by
  simp [cutWeight]

@[simp]
theorem cutWeight_singleton {α : Type*} (w : α → α → ℝ) (a b : α) :
    cutWeight w {a} {b} = w a b := by
  simp [cutWeight]

theorem cutWeight_union_left {α : Type*} [DecidableEq α] (w : α → α → ℝ)
    {A₁ A₂ : Finset α} (h : Disjoint A₁ A₂) (B : Finset α) :
    cutWeight w (A₁ ∪ A₂) B = cutWeight w A₁ B + cutWeight w A₂ B := by
  simp only [cutWeight, Finset.sum_union h]

theorem cutWeight_union_right {α : Type*} [DecidableEq α] (w : α → α → ℝ)
    (A : Finset α) {B₁ B₂ : Finset α} (h : Disjoint B₁ B₂) :
    cutWeight w A (B₁ ∪ B₂) = cutWeight w A B₁ + cutWeight w A B₂ := by
  simp only [cutWeight, Finset.sum_union h, Finset.sum_add_distrib]

theorem cutWeight_biUnion_right {α ι : Type*} [DecidableEq α] (w : α → α → ℝ)
    (A : Finset α) (s : Finset ι) (f : ι → Finset α)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    cutWeight w A (s.biUnion f) = ∑ k ∈ s, cutWeight w A (f k) := by
  simp only [cutWeight]
  trans ∑ i ∈ A, ∑ k ∈ s, ∑ j ∈ f k, w i j
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_biUnion hdisj
  · exact Finset.sum_comm

theorem cutWeight_nonneg {α : Type*} {w : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (A B : Finset α) : 0 ≤ cutWeight w A B :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hw i j

/-- Sum of pairwise similarities `s(S) = ∑_{i < j, i, j ∈ S} w(i, j)` (`main.tex:420`). -/
def pairWeight {n : ℕ} (w : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S with i < j, w i j

/-- Total pairwise similarity `∑_{i < j} w(i, j)` over all pairs in `Fin n`. -/
def totalWeight {n : ℕ} (w : Fin n → Fin n → ℝ) : ℝ :=
  pairWeight w Finset.univ

theorem totalWeight_eq_pairWeight_univ {n : ℕ} (w : Fin n → Fin n → ℝ) :
    totalWeight w = pairWeight w Finset.univ := by
  rfl

theorem totalWeight_eq_sum_Ioi {n : ℕ} (w : Fin n → Fin n → ℝ) :
    totalWeight w = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, w i j := by
  simp only [totalWeight, pairWeight]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [Finset.mem_Ioi]

@[simp]
theorem pairWeight_singleton {n : ℕ} (w : Fin n → Fin n → ℝ) (a : Fin n) :
    pairWeight w {a} = 0 := by
  simp only [pairWeight, Finset.sum_singleton]
  have hemp : ({a} : Finset (Fin n)).filter (a < ·) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro h
    simp [h]
  simp [hemp]

/-- For disjoint sets `A` and `B` and symmetric `w`,
`s(A ∪ B) = s(A) + s(B) + w(A, B)`. -/
theorem pairWeight_union {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, w i j = w j i)
    {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    pairWeight w (A ∪ B) = pairWeight w A + pairWeight w B + cutWeight w A B := by
  simp only [pairWeight]
  have hsplit : ∀ i,
      ∑ j ∈ (A ∪ B).filter (i < ·), w i j =
        (∑ j ∈ A.filter (i < ·), w i j) + ∑ j ∈ B.filter (i < ·), w i j := fun i ↦ by
    rw [Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
  simp_rw [hsplit]
  rw [Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross :
      (∑ i ∈ A, ∑ j ∈ B.filter (i < ·), w i j) + (∑ i ∈ B, ∑ j ∈ A.filter (i < ·), w i j) =
        cutWeight w A B := by
    have hflip :
        ∑ i ∈ B, ∑ j ∈ A.filter (i < ·), w i j = ∑ i ∈ A, ∑ j ∈ B.filter (· < i), w i j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · exact hw j i
      · rfl
    rw [hflip, ← Finset.sum_add_distrib, cutWeight]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · intro hj
        have hne : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hj, hlt⟩
        · exact Or.inr ⟨hj, hgt⟩
    · rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [Finset.mem_filter] at hj₁ hj₂
      exact lt_asymm hj₁.2 hj₂.2
  linarith

/-- Dasgupta's cost function (`def:dasgupta`, `main.tex:147-150`):
`cost(T) = ∑_{i < j} w(i, j) * |T_{i,j}|`. -/
def dasguptaCost {n : ℕ} (w : Fin n → Fin n → ℝ) (T : HCTree n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, w i j * (T.lcaSize i j : ℝ)

/-- Moseley–Wang's revenue function (`def:MW`, `main.tex:155-158`):
`rev(T) = ∑_{i < j} w(i, j) * (n - |T_{i,j}|)`. -/
def mwRevenue {n : ℕ} (w : Fin n → Fin n → ℝ) (T : HCTree n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, w i j * ((n : ℝ) - (T.lcaSize i j : ℝ))

/-- Fact 2 (`fact:revcost`, `main.tex:369-372`):
For any HC tree `T` on `n` leaves, `cost(T) + rev(T) = n * ∑_{i < j} w(i, j)`. -/
theorem dasguptaCost_add_mwRevenue {n : ℕ} (w : Fin n → Fin n → ℝ) (T : HCTree n) :
    dasguptaCost w T + mwRevenue w T = (n : ℝ) * totalWeight w := by
  rw [dasguptaCost, mwRevenue, totalWeight_eq_sum_Ioi, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Universal upper bound on Moseley–Wang revenue (`main.tex:170`):
for nonnegative `w`, `rev(T) ≤ (n - 2) * ∑_{i < j} w(i, j)`. -/
theorem mwRevenue_le_optimal_upper_bound {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (T : HCTree n) :
    mwRevenue w T ≤ ((n : ℝ) - 2) * totalWeight w := by
  rw [mwRevenue, totalWeight_eq_sum_Ioi, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have htwo : (2 : ℝ) ≤ (T.lcaSize i j : ℝ) := by exact_mod_cast T.two_le_lcaSize_of_ne hne
  have hw0 : 0 ≤ w i j := hw i j
  nlinarith

/-! ### Merge-based cost and revenue formulations (`main.tex:394-410`) -/

/-- Cost of merging two disjoint clusters `A` and `B`: `(|A| + |B|) * w(A, B)`. -/
def mergeCost {α : Type*} (w : α → α → ℝ) (A B : Finset α) : ℝ :=
  ((A.card + B.card : ℕ) : ℝ) * cutWeight w A B

/-- Revenue gained by merging `A` and `B` inside a tree with `totalLeaves` leaves:
`(totalLeaves - |A| - |B|) * w(A, B)` (`eq:mergerev`, `main.tex:405`). -/
def mergeRev {α : Type*} (w : α → α → ℝ) (totalLeaves : ℕ) (A B : Finset α) : ℝ :=
  ((totalLeaves : ℝ) - (A.card : ℝ) - (B.card : ℝ)) * cutWeight w A B

/-- Merge-based Dasgupta cost on an ordered binary tree. -/
private def orderedTreeMergeCost {α : Type*} [DecidableEq α] (w : α → α → ℝ) :
    OrderedBTree α → ℝ
  | .leaf _ => 0
  | .node l r =>
    orderedTreeMergeCost w l + orderedTreeMergeCost w r +
      ((l.leafCount + r.leafCount : ℕ) : ℝ) * cutWeight w l.leaves r.leaves

/-- Merge-based Moseley–Wang revenue on an ordered binary tree relative to ambient size
`totalLeaves`. -/
private def orderedTreeMergeRev {α : Type*} [DecidableEq α] (w : α → α → ℝ) (totalLeaves : ℕ) :
    OrderedBTree α → ℝ
  | .leaf _ => 0
  | .node l r =>
    orderedTreeMergeRev w totalLeaves l + orderedTreeMergeRev w totalLeaves r +
      ((totalLeaves : ℝ) - (l.leafCount : ℝ) - (r.leafCount : ℝ)) *
        cutWeight w l.leaves r.leaves

private theorem orderedTreeMergeCost_equiv {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    (hw : ∀ i j, w i j = w j i) {t₁ t₂ : OrderedBTree α}
    (h : OrderedBTree.UnorderedEquiv t₁ t₂) :
    orderedTreeMergeCost w t₁ = orderedTreeMergeCost w t₂ := by
  induction h with
  | leaf _ => rfl
  | node hl hr ihl ihr =>
    simp only [orderedTreeMergeCost, ihl, ihr, hl.leafCount_eq, hr.leafCount_eq,
      hl.leaves_eq, hr.leaves_eq]
  | node_swap hl hr ihl ihr =>
    simp only [orderedTreeMergeCost, ihl, ihr, hl.leafCount_eq, hr.leafCount_eq,
      hl.leaves_eq, hr.leaves_eq, cutWeight_symm hw, Nat.add_comm]
    ring

private theorem orderedTreeMergeRev_equiv {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    (hw : ∀ i j, w i j = w j i) (totalLeaves : ℕ) {t₁ t₂ : OrderedBTree α}
    (h : OrderedBTree.UnorderedEquiv t₁ t₂) :
    orderedTreeMergeRev w totalLeaves t₁ = orderedTreeMergeRev w totalLeaves t₂ := by
  induction h with
  | leaf _ => rfl
  | node hl hr ihl ihr =>
    simp only [orderedTreeMergeRev, ihl, ihr, hl.leafCount_eq, hr.leafCount_eq,
      hl.leaves_eq, hr.leaves_eq]
  | node_swap hl hr ihl ihr =>
    simp only [orderedTreeMergeRev, ihl, ihr, hl.leafCount_eq, hr.leafCount_eq,
      hl.leaves_eq, hr.leaves_eq, cutWeight_symm hw]
    ring

/-- Merge-based Dasgupta cost summed over all merges in an unordered binary tree
(`main.tex:399-401`). For non-symmetric `w`, symmetrization `(w i j + w j i) / 2` makes this
well-defined unconditionally on `UnorderedBTree`; when `w` is symmetric it agrees verbatim with
`mergeCost`. -/
noncomputable def treeMergeCost {α : Type*} [DecidableEq α] (w : α → α → ℝ)
    (t : UnorderedBTree α) : ℝ :=
  Quotient.lift
    (orderedTreeMergeCost (fun i j ↦ (w i j + w j i) / 2))
    (fun _ _ h ↦ orderedTreeMergeCost_equiv (fun i j ↦ by ring) h) t

/-- Merge-based Moseley–Wang revenue summed over all merges in an unordered binary tree relative
to ambient leaf count `totalLeaves` (`main.tex:408-410`). -/
noncomputable def treeMergeRev {α : Type*} [DecidableEq α] (w : α → α → ℝ) (totalLeaves : ℕ)
    (t : UnorderedBTree α) : ℝ :=
  Quotient.lift
    (orderedTreeMergeRev (fun i j ↦ (w i j + w j i) / 2) totalLeaves)
    (fun _ _ h ↦ orderedTreeMergeRev_equiv (fun i j ↦ by ring) totalLeaves h) t

private theorem symm_weight_eq {α : Type*} {w : α → α → ℝ} (hw : ∀ i j, w i j = w j i) :
    (fun i j ↦ (w i j + w j i) / 2) = w := by
  funext i j
  rw [hw j i]
  ring

@[simp]
theorem treeMergeCost_leaf {α : Type*} [DecidableEq α] (w : α → α → ℝ) (a : α) :
    treeMergeCost w (.leaf a) = 0 := by
  rfl

theorem treeMergeCost_node {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    (hw : ∀ i j, w i j = w j i) (l r : UnorderedBTree α) :
    treeMergeCost w (.node l r) =
      treeMergeCost w l + treeMergeCost w r +
        ((l.leafCount + r.leafCount : ℕ) : ℝ) * cutWeight w l.leaves r.leaves := by
  refine Quotient.inductionOn₂ l r fun x y ↦ ?_
  change orderedTreeMergeCost (fun i j ↦ (w i j + w j i) / 2) (.node x y) =
    orderedTreeMergeCost (fun i j ↦ (w i j + w j i) / 2) x +
      orderedTreeMergeCost (fun i j ↦ (w i j + w j i) / 2) y +
      ((x.leafCount + y.leafCount : ℕ) : ℝ) * cutWeight w x.leaves y.leaves
  simp only [orderedTreeMergeCost, symm_weight_eq hw]

theorem treeMergeCost_node_of_unique {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    (hw : ∀ i j, w i j = w j i) {l r : UnorderedBTree α}
    (hl : l.IsUniqueLeaf) (hr : r.IsUniqueLeaf) :
    treeMergeCost w (.node l r) =
      treeMergeCost w l + treeMergeCost w r + mergeCost w l.leaves r.leaves := by
  rw [treeMergeCost_node hw, mergeCost, hl, hr]

@[simp]
theorem treeMergeRev_leaf {α : Type*} [DecidableEq α] (w : α → α → ℝ) (m : ℕ) (a : α) :
    treeMergeRev w m (.leaf a) = 0 := by
  rfl

theorem treeMergeRev_node {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    (hw : ∀ i j, w i j = w j i) (m : ℕ) (l r : UnorderedBTree α) :
    treeMergeRev w m (.node l r) =
      treeMergeRev w m l + treeMergeRev w m r +
        ((m : ℝ) - (l.leafCount : ℝ) - (r.leafCount : ℝ)) *
          cutWeight w l.leaves r.leaves := by
  refine Quotient.inductionOn₂ l r fun x y ↦ ?_
  change orderedTreeMergeRev (fun i j ↦ (w i j + w j i) / 2) m (.node x y) =
    orderedTreeMergeRev (fun i j ↦ (w i j + w j i) / 2) m x +
      orderedTreeMergeRev (fun i j ↦ (w i j + w j i) / 2) m y +
      ((m : ℝ) - (x.leafCount : ℝ) - (y.leafCount : ℝ)) * cutWeight w x.leaves y.leaves
  simp only [orderedTreeMergeRev, symm_weight_eq hw]

theorem treeMergeRev_node_of_unique {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    (hw : ∀ i j, w i j = w j i) (m : ℕ) {l r : UnorderedBTree α}
    (hl : l.IsUniqueLeaf) (hr : r.IsUniqueLeaf) :
    treeMergeRev w m (.node l r) =
      treeMergeRev w m l + treeMergeRev w m r + mergeRev w m l.leaves r.leaves := by
  rw [treeMergeRev_node hw, mergeRev, hl, hr]

/-- Adding `d` to the ambient leaf count increases `treeMergeRev` by `d * s(t)`. -/
theorem treeMergeRev_add_ambient {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, w i j = w j i)
    (m d : ℕ) {t : UnorderedBTree (Fin n)} (hu : t.IsUniqueLeaf) :
    treeMergeRev w (m + d) t = treeMergeRev w m t + (d : ℝ) * pairWeight w t.leaves := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a => simp
  | node l r ihl ihr =>
    obtain ⟨hlu, hru, hdisj⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
    rw [treeMergeRev_node hw, treeMergeRev_node hw, ihl hlu, ihr hru,
      UnorderedBTree.leaves_node, pairWeight_union hw hdisj]
    push_cast
    ring

/-- Sum of `cost` and `rev` on any unique-leaf subtree `t` relative to ambient size `m`. -/
theorem treeMergeCost_add_treeMergeRev {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) (m : ℕ) {t : UnorderedBTree (Fin n)} (hu : t.IsUniqueLeaf) :
    treeMergeCost w t + treeMergeRev w m t = (m : ℝ) * pairWeight w t.leaves := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a => simp
  | node l r ihl ihr =>
    obtain ⟨hlu, hru, hdisj⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
    rw [treeMergeCost_node hw, treeMergeRev_node hw, UnorderedBTree.leaves_node,
      pairWeight_union hw hdisj]
    have hl := ihl hlu
    have hr := ihr hru
    push_cast
    linarith

/-- LCA-weighted sum on a unique-leaf subtree equals `treeMergeCost`. -/
theorem sum_lcaSize_eq_treeMergeCost {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) {t : UnorderedBTree (Fin n)} (hu : t.IsUniqueLeaf) :
    (∑ i ∈ t.leaves, ∑ j ∈ t.leaves with i < j, w i j * (t.lcaSize i j : ℝ)) =
      treeMergeCost w t := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a =>
    simp only [UnorderedBTree.leaves_leaf, Finset.sum_singleton, treeMergeCost_leaf]
    have hemp : ({a} : Finset (Fin n)).filter (a < ·) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro h
      simp [h]
    simp [hemp]
  | node l r ihl ihr =>
    obtain ⟨hlu, hru, hdisj⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
    rw [treeMergeCost_node hw, ← ihl hlu, ← ihr hru, UnorderedBTree.leaves_node]
    have hsplit : ∀ i,
        ∑ j ∈ (l.leaves ∪ r.leaves).filter (i < ·), w i j * ((l.node r).lcaSize i j : ℝ) =
          (∑ j ∈ l.leaves.filter (i < ·), w i j * ((l.node r).lcaSize i j : ℝ)) +
            ∑ j ∈ r.leaves.filter (i < ·), w i j * ((l.node r).lcaSize i j : ℝ) := fun i ↦ by
      rw [Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
    simp_rw [hsplit]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hLL :
        ∑ i ∈ l.leaves, ∑ j ∈ l.leaves with i < j, w i j * ((l.node r).lcaSize i j : ℝ) =
          ∑ i ∈ l.leaves, ∑ j ∈ l.leaves with i < j, w i j * (l.lcaSize i j : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).1
      simp only [UnorderedBTree.lcaSize_node_of_disjoint hdisj, hi, hj', and_self, ↓reduceIte]
    have hRR :
        ∑ i ∈ r.leaves, ∑ j ∈ r.leaves with i < j, w i j * ((l.node r).lcaSize i j : ℝ) =
          ∑ i ∈ r.leaves, ∑ j ∈ r.leaves with i < j, w i j * (r.lcaSize i j : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).1
      have hnotL : ¬ (i ∈ l.leaves ∧ j ∈ l.leaves) :=
        fun h ↦ Finset.disjoint_left.mp hdisj h.1 hi
      simp only [UnorderedBTree.lcaSize_node_of_disjoint hdisj, hnotL, hi, hj', and_self,
        ↓reduceIte]
    have hLR :
        ∑ i ∈ l.leaves, ∑ j ∈ r.leaves with i < j, w i j * ((l.node r).lcaSize i j : ℝ) =
          ((l.leafCount + r.leafCount : ℕ) : ℝ) *
            ∑ i ∈ l.leaves, ∑ j ∈ r.leaves with i < j, w i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).1
      have hnotL : ¬ (i ∈ l.leaves ∧ j ∈ l.leaves) :=
        fun h ↦ Finset.disjoint_left.mp hdisj h.2 hj'
      have hnotR : ¬ (i ∈ r.leaves ∧ j ∈ r.leaves) :=
        fun h ↦ Finset.disjoint_left.mp hdisj hi h.1
      simp only [UnorderedBTree.lcaSize_node_of_disjoint hdisj, hnotL, hnotR, ↓reduceIte, mul_comm]
    have hRL :
        ∑ i ∈ r.leaves, ∑ j ∈ l.leaves with i < j, w i j * ((l.node r).lcaSize i j : ℝ) =
          ((l.leafCount + r.leafCount : ℕ) : ℝ) *
            ∑ i ∈ r.leaves, ∑ j ∈ l.leaves with i < j, w i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).1
      have hnotL : ¬ (i ∈ l.leaves ∧ j ∈ l.leaves) :=
        fun h ↦ Finset.disjoint_left.mp hdisj h.1 hi
      have hnotR : ¬ (i ∈ r.leaves ∧ j ∈ r.leaves) :=
        fun h ↦ Finset.disjoint_left.mp hdisj hj' h.2
      simp only [UnorderedBTree.lcaSize_node_of_disjoint hdisj, hnotL, hnotR, ↓reduceIte, mul_comm]
    have hcross :
        (∑ i ∈ l.leaves, ∑ j ∈ r.leaves with i < j, w i j) +
          (∑ i ∈ r.leaves, ∑ j ∈ l.leaves with i < j, w i j) =
          cutWeight w l.leaves r.leaves := by
      have hpu := pairWeight_union hw hdisj
      simp only [pairWeight] at hpu
      have hsp : ∀ i,
          ∑ j ∈ (l.leaves ∪ r.leaves).filter (i < ·), w i j =
            (∑ j ∈ l.leaves.filter (i < ·), w i j) + ∑ j ∈ r.leaves.filter (i < ·), w i j :=
        fun i ↦ by
          rw [Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))]
      simp_rw [hsp] at hpu
      rw [Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib] at hpu
      linarith
    rw [hLL, hRR, hLR, hRL, ← hcross]
    ring

/-- Equivalence of LCA-based and merge-based Dasgupta cost (`main.tex:399-401`). -/
theorem dasguptaCost_eq_treeMergeCost {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) (T : HCTree n) :
    dasguptaCost w T = treeMergeCost w T.toUnorderedBTree := by
  rw [← sum_lcaSize_eq_treeMergeCost hw T.isUniqueLeaf, T.leaves_eq_univ, dasguptaCost]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun j _ ↦ rfl
  ext j
  simp [Finset.mem_Ioi]

/-- Equivalence of LCA-based and merge-based Moseley–Wang revenue (`main.tex:408-410`). -/
theorem mwRevenue_eq_treeMergeRev {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) (T : HCTree n) :
    mwRevenue w T = treeMergeRev w n T.toUnorderedBTree := by
  have h1 := dasguptaCost_add_mwRevenue w T
  have h2 := treeMergeCost_add_treeMergeRev hw n T.isUniqueLeaf
  rw [T.leaves_eq_univ] at h2
  have h3 := dasguptaCost_eq_treeMergeCost hw T
  change treeMergeCost w T.toUnorderedBTree + treeMergeRev w n T.toUnorderedBTree =
    (n : ℝ) * totalWeight w at h2
  linarith

/-! ### Interchange operation, local optimality, and Observation 3 -/

/-- One nearest neighbor interchange step on an unordered full binary tree (Figure 2,
`main.tex:187-313`). At an internal edge `(x, y)` where `x = node A B` and `y = node x C`,
the interchange replaces `node (node A B) C` by `node (node A C) B` (or symmetrically
`node (node B C) A` via `UnorderedBTree.node_comm`). -/
inductive InterchangeStep {α : Type*} : UnorderedBTree α → UnorderedBTree α → Prop
  | root (A B C : UnorderedBTree α) :
      InterchangeStep (.node (.node A B) C) (.node (.node A C) B)
  | cong {l l' : UnorderedBTree α} (r : UnorderedBTree α) :
      InterchangeStep l l' → InterchangeStep (.node l r) (.node l' r)

namespace InterchangeStep

variable {α : Type*}

theorem symm {t₁ t₂ : UnorderedBTree α} (h : InterchangeStep t₁ t₂) :
    InterchangeStep t₂ t₁ := by
  induction h with
  | root A B C => exact .root A C B
  | cong r _ ih => exact .cong r ih

theorem cong_right (l : UnorderedBTree α) {r r' : UnorderedBTree α}
    (h : InterchangeStep r r') : InterchangeStep (.node l r) (.node l r') := by
  rw [UnorderedBTree.node_comm l r, UnorderedBTree.node_comm l r']
  exact .cong l h

theorem leafCount_eq {t₁ t₂ : UnorderedBTree α} (h : InterchangeStep t₁ t₂) :
    t₁.leafCount = t₂.leafCount := by
  induction h with
  | root A B C => simp only [UnorderedBTree.leafCount_node]; omega
  | cong r _ ih => simp only [UnorderedBTree.leafCount_node, ih]

theorem leaves_eq [DecidableEq α] {t₁ t₂ : UnorderedBTree α} (h : InterchangeStep t₁ t₂) :
    t₁.leaves = t₂.leaves := by
  induction h with
  | root A B C =>
    simp only [UnorderedBTree.leaves_node, Finset.union_assoc, Finset.union_comm B.leaves C.leaves]
  | cong r _ ih => simp only [UnorderedBTree.leaves_node, ih]

theorem isUniqueLeaf [DecidableEq α] {t₁ t₂ : UnorderedBTree α} (h : InterchangeStep t₁ t₂)
    (hu : t₁.IsUniqueLeaf) : t₂.IsUniqueLeaf := by
  simp only [UnorderedBTree.IsUniqueLeaf, ← h.leaves_eq, ← h.leafCount_eq]
  exact hu

/-- Exact revenue change under a root interchange `((A, B), C) ↦ ((A, C), B)`
(`main.tex:386-387`). -/
theorem treeMergeRev_root_sub {w : α → α → ℝ} [DecidableEq α] (hw : ∀ i j, w i j = w j i)
    (m : ℕ) {A B C : UnorderedBTree α}
    (hu : (UnorderedBTree.node (.node A B) C).IsUniqueLeaf) :
    treeMergeRev w m (.node (.node A C) B) - treeMergeRev w m (.node (.node A B) C) =
      (B.leafCount : ℝ) * cutWeight w A.leaves C.leaves -
        (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves := by
  obtain ⟨hABu, _, hAB_C⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
  obtain ⟨_, _, hA_B⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hABu
  have hA_C : Disjoint A.leaves C.leaves :=
    hAB_C.mono_left (by simp only [UnorderedBTree.leaves_node]; exact Finset.subset_union_left)
  simp only [treeMergeRev_node hw, UnorderedBTree.leaves_node, UnorderedBTree.leafCount_node]
  rw [cutWeight_union_left w hA_C B.leaves, cutWeight_union_left w hA_B C.leaves,
    cutWeight_symm hw C.leaves B.leaves]
  push_cast
  ring

/-- Contextual congruence preserves the revenue difference of an interchange. -/
theorem treeMergeRev_cong_sub {w : α → α → ℝ} [DecidableEq α] (hw : ∀ i j, w i j = w j i)
    (m : ℕ) {l l' : UnorderedBTree α} (r : UnorderedBTree α) (h : InterchangeStep l l') :
    treeMergeRev w m (.node l' r) - treeMergeRev w m (.node l r) =
      treeMergeRev w m l' - treeMergeRev w m l := by
  simp only [treeMergeRev_node hw, h.leafCount_eq, h.leaves_eq]
  ring

end InterchangeStep

/-- One interchange operation between two HC trees of order `n`. -/
def HCInterchange {n : ℕ} (T T' : HCTree n) : Prop :=
  InterchangeStep T.toUnorderedBTree T'.toUnorderedBTree

theorem hcInterchange_iff {n : ℕ} (T T' : HCTree n) :
    HCInterchange T T' ↔ InterchangeStep T.toUnorderedBTree T'.toUnorderedBTree := Iff.rfl

theorem HCInterchange.symm {n : ℕ} {T T' : HCTree n} (h : HCInterchange T T') :
    HCInterchange T' T :=
  InterchangeStep.symm h

/-- Construct an `HCTree n` from any `UnorderedBTree (Fin n)` obtained by an `InterchangeStep`
from `T`. -/
def HCTree.ofInterchange {n : ℕ} (T : HCTree n) {t' : UnorderedBTree (Fin n)}
    (h : InterchangeStep T.toUnorderedBTree t') : HCTree n where
  toUnorderedBTree := t'
  leafCount_eq := h.leafCount_eq.symm.trans T.leafCount_eq
  leaves_eq_univ := h.leaves_eq.symm.trans T.leaves_eq_univ

@[simp]
theorem HCTree.ofInterchange_toUnorderedBTree {n : ℕ} (T : HCTree n) {t' : UnorderedBTree (Fin n)}
    (h : InterchangeStep T.toUnorderedBTree t') :
    (T.ofInterchange h).toUnorderedBTree = t' := by
  rfl

/-- An interchange operation is profitable if it strictly increases Moseley–Wang revenue
(`def:locallyoptimal`, `main.tex:318-321`). -/
def IsProfitableInterchange {n : ℕ} (w : Fin n → Fin n → ℝ) (T T' : HCTree n) : Prop :=
  HCInterchange T T' ∧ mwRevenue w T < mwRevenue w T'

theorem IsProfitableInterchange.intro {n : ℕ} {w : Fin n → Fin n → ℝ} {T T' : HCTree n}
    (hstep : HCInterchange T T') (hlt : mwRevenue w T < mwRevenue w T') :
    IsProfitableInterchange w T T' :=
  ⟨hstep, hlt⟩

theorem IsProfitableInterchange.hcInterchange {n : ℕ} {w : Fin n → Fin n → ℝ} {T T' : HCTree n}
    (h : IsProfitableInterchange w T T') : HCInterchange T T' :=
  h.1

theorem IsProfitableInterchange.revenue_lt {n : ℕ} {w : Fin n → Fin n → ℝ} {T T' : HCTree n}
    (h : IsProfitableInterchange w T T') : mwRevenue w T < mwRevenue w T' :=
  h.2

/-- Profitability in terms of revenue is equivalent to strictly decreasing Dasgupta cost
(`def:locallyoptimal`, `main.tex:319-320`). -/
theorem isProfitableInterchange_iff_cost_lt {n : ℕ} (w : Fin n → Fin n → ℝ) (T T' : HCTree n) :
    IsProfitableInterchange w T T' ↔ HCInterchange T T' ∧ dasguptaCost w T' < dasguptaCost w T := by
  have h1 := dasguptaCost_add_mwRevenue w T
  have h2 := dasguptaCost_add_mwRevenue w T'
  constructor <;> rintro ⟨hstep, hlt⟩ <;> exact ⟨hstep, by linarith⟩

/-- An HC tree `T` is locally optimal if no interchange is profitable
(`def:locallyoptimal`, `main.tex:318-321`). -/
def IsLocallyOptimal {n : ℕ} (w : Fin n → Fin n → ℝ) (T : HCTree n) : Prop :=
  ∀ T' : HCTree n, HCInterchange T T' → mwRevenue w T' ≤ mwRevenue w T

theorem IsLocallyOptimal.intro {n : ℕ} {w : Fin n → Fin n → ℝ} {T : HCTree n}
    (h : ∀ T' : HCTree n, HCInterchange T T' → mwRevenue w T' ≤ mwRevenue w T) :
    IsLocallyOptimal w T :=
  h

theorem IsLocallyOptimal.le_of_interchange {n : ℕ} {w : Fin n → Fin n → ℝ} {T T' : HCTree n}
    (hopt : IsLocallyOptimal w T) (hstep : HCInterchange T T') :
    mwRevenue w T' ≤ mwRevenue w T :=
  hopt T' hstep

theorem isLocallyOptimal_iff_no_profitable {n : ℕ} (w : Fin n → Fin n → ℝ) (T : HCTree n) :
    IsLocallyOptimal w T ↔ ¬ ∃ T' : HCTree n, IsProfitableInterchange w T T' := by
  simp only [IsLocallyOptimal, IsProfitableInterchange, not_exists, not_and, not_lt]

/-- The edge-wise inequality condition of Observation 3 (`obs:locallyoptimal`, `main.tex:378-383`):
for every edge `(x, y)` where `x = node A B` is a non-leaf child of `y = node x C`,
`|C| * w(A, B) ≥ |A| * w(B, C)` and `|C| * w(A, B) ≥ |B| * w(A, C)`. -/
def LocalEdgeCondition {α : Type*} [DecidableEq α] (w : α → α → ℝ)
    (t : UnorderedBTree α) : Prop :=
  ∀ A B C : UnorderedBTree α, t.HasSubtree (.node (.node A B) C) →
    (A.leafCount : ℝ) * cutWeight w B.leaves C.leaves ≤
      (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves ∧
    (B.leafCount : ℝ) * cutWeight w A.leaves C.leaves ≤
      (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves

theorem LocalEdgeCondition.edge {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    {t : UnorderedBTree α} (ht : LocalEdgeCondition w t) (A B C : UnorderedBTree α)
    (hsub : t.HasSubtree (.node (.node A B) C)) :
    (A.leafCount : ℝ) * cutWeight w B.leaves C.leaves ≤
      (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves ∧
    (B.leafCount : ℝ) * cutWeight w A.leaves C.leaves ≤
      (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves :=
  ht A B C hsub

theorem LocalEdgeCondition.intro {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    {t : UnorderedBTree α}
    (h : ∀ A B C : UnorderedBTree α, t.HasSubtree (.node (.node A B) C) →
      (A.leafCount : ℝ) * cutWeight w B.leaves C.leaves ≤
        (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves ∧
      (B.leafCount : ℝ) * cutWeight w A.leaves C.leaves ≤
        (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves) :
    LocalEdgeCondition w t := h

theorem LocalEdgeCondition.of_subtree {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    {t s : UnorderedBTree α} (ht : LocalEdgeCondition w t) (hs : t.HasSubtree s) :
    LocalEdgeCondition w s :=
  fun A B C hsub ↦ ht A B C (hs.trans hsub)

/-- Replacing any subtree `s` of `t` via an `InterchangeStep s s'` lifts to an `InterchangeStep`
on `t` with identical `treeMergeRev` difference. -/
theorem exists_interchange_of_subtree {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    (hw : ∀ i j, w i j = w j i) (m : ℕ) {t s s' : UnorderedBTree α}
    (hsub : t.HasSubtree s) (hstep : InterchangeStep s s') :
    ∃ t' : UnorderedBTree α, InterchangeStep t t' ∧
      treeMergeRev w m t' - treeMergeRev w m t =
        treeMergeRev w m s' - treeMergeRev w m s := by
  induction hsub with
  | refl _ => exact ⟨s', hstep, rfl⟩
  | @left l r _ _ ih =>
    obtain ⟨l', hl', hdiff⟩ := ih hstep
    refine ⟨.node l' r, .cong r hl', ?_⟩
    rw [InterchangeStep.treeMergeRev_cong_sub hw m r hl', hdiff]

/-- Every interchange step preserves `treeMergeRev` monotonicity under `LocalEdgeCondition`. -/
theorem treeMergeRev_le_of_interchange {α : Type*} [DecidableEq α] {w : α → α → ℝ}
    (hw : ∀ i j, w i j = w j i) (m : ℕ) {t t' : UnorderedBTree α}
    (hu : t.IsUniqueLeaf) (hloc : LocalEdgeCondition w t) (hstep : InterchangeStep t t') :
    treeMergeRev w m t' ≤ treeMergeRev w m t := by
  induction hstep with
  | root A B C =>
    have hdiff := InterchangeStep.treeMergeRev_root_sub hw m hu
    have hcond := (hloc A B C (.refl _)).2
    linarith
  | cong r hstep ih =>
    rename_i l l'
    have hlu : l.IsUniqueLeaf := (UnorderedBTree.isUniqueLeaf_node_iff.mp hu).1
    have hloc_l : LocalEdgeCondition w l := hloc.of_subtree (.left (.refl l))
    have hle := ih hlu hloc_l
    have hdiff := InterchangeStep.treeMergeRev_cong_sub hw m r hstep
    linarith

/-- Revenue change formula for an interchange at any internal edge `(x, y)` of `T`
(`main.tex:386-387`): swapping `B` and `C` changes revenue by `|B| w(A, C) - |C| w(A, B)`. -/
theorem exists_interchange_revenue_change {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) (T : HCTree n) {A B C : UnorderedBTree (Fin n)}
    (hsub : T.toUnorderedBTree.HasSubtree (.node (.node A B) C)) :
    ∃ T' : HCTree n, HCInterchange T T' ∧
      mwRevenue w T' = mwRevenue w T +
        ((B.leafCount : ℝ) * cutWeight w A.leaves C.leaves -
          (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves) := by
  obtain ⟨t', hstep, hdiff⟩ := exists_interchange_of_subtree hw n hsub (.root A B C)
  have hu_sub : (UnorderedBTree.node (.node A B) C).IsUniqueLeaf :=
    hsub.isUniqueLeaf T.isUniqueLeaf
  have hroot := InterchangeStep.treeMergeRev_root_sub hw n hu_sub
  refine ⟨T.ofInterchange hstep, hstep, ?_⟩
  rw [mwRevenue_eq_treeMergeRev hw (T.ofInterchange hstep), mwRevenue_eq_treeMergeRev hw T]
  change treeMergeRev w n t' = _
  linarith

/-- Observation 3 (`obs:locallyoptimal`, `main.tex:378-383`):
`T` is locally optimal if and only if for every internal edge `(x, y)` with subtrees `A, B`
under `x` and sibling `C` under `y`, `|C| w(A, B) ≥ |A| w(B, C)` and
`|C| w(A, B) ≥ |B| w(A, C)`. -/
theorem isLocallyOptimal_iff {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) (T : HCTree n) :
    IsLocallyOptimal w T ↔ LocalEdgeCondition w T.toUnorderedBTree := by
  constructor
  · intro hopt A B C hsub
    have hsub_swap : T.toUnorderedBTree.HasSubtree (.node (.node B A) C) := by
      rwa [UnorderedBTree.node_comm B A]
    obtain ⟨T', hstep', hrev'⟩ := exists_interchange_revenue_change hw T hsub
    obtain ⟨T'', hstep'', hrev''⟩ := exists_interchange_revenue_change hw T hsub_swap
    have hle' := hopt T' hstep'
    have hle'' := hopt T'' hstep''
    rw [cutWeight_symm hw B.leaves A.leaves] at hrev''
    exact ⟨by linarith, by linarith⟩
  · intro hloc T' hstep
    rw [mwRevenue_eq_treeMergeRev hw T', mwRevenue_eq_treeMergeRev hw T]
    exact treeMergeRev_le_of_interchange hw n T.isUniqueLeaf hloc hstep

end Papers.arxiv_2405_15983
