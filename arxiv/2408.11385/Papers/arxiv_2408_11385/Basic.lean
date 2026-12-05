module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Tree.Basic

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Full Binary Trees, Feasible Set, and Unit Edge Directions

Canonical full binary trees (`BinaryTree Unit`) with `InnerVertex`, `LeafVertex`, `TreeVertex`,
and `TreeEdge`, exact vertex/edge counts (`n_v = n_l - 1`, `n_t = 2 n_l - 1`,
`n_e = 2 (n_l - 1)`), the canonical tree graph `toSimpleGraph`, feasible set `feasibleSet`,
left/right leaf paths, subtree heights, the hyperboloid characterization
`mem_feasibleSet_iff_hyperboloid`, parent indexing `parentInner`, unit edge directions
`uLeft`/`uRight`/`uUp`, regularity (`IsRegular`, `IsSingular`), and `IsLengthMinimizer` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.11385».InnerVertex`, `Papers.«arxiv-2408.11385».LeafVertex`,
  `Papers.«arxiv-2408.11385».TreeVertex`, `Papers.«arxiv-2408.11385».TreeEdge`:
  full binary tree indexing with exact counts `n_v = n_l - 1`, `n_t = 2 n_l - 1`,
  `n_e = 2 (n_l - 1)`.
- `Papers.«arxiv-2408.11385».toSimpleGraph`, `Papers.«arxiv-2408.11385».walkToRoot`,
  `Papers.«arxiv-2408.11385».toSimpleGraph_isTree`: canonical tree graph structure on a full
  binary tree.
- `Papers.«arxiv-2408.11385».edgeLen`, `Papers.«arxiv-2408.11385».totalLen`,
  `Papers.«arxiv-2408.11385».rootPathEdges`, `Papers.«arxiv-2408.11385».leftLeafPath`,
  `Papers.«arxiv-2408.11385».rightLeafPath`, `Papers.«arxiv-2408.11385».subtreeHeight`,
  `Papers.«arxiv-2408.11385».feasibleSet`,
  `Papers.«arxiv-2408.11385».mem_feasibleSet_iff_hyperboloid`: edge lengths, leaf paths, subtree
  heights, feasible set, and hyperboloid equations.
- `Papers.«arxiv-2408.11385».parentInner`, `Papers.«arxiv-2408.11385».unitDir`,
  `Papers.«arxiv-2408.11385».uLeft`, `Papers.«arxiv-2408.11385».uRight`,
  `Papers.«arxiv-2408.11385».uUp`, `Papers.«arxiv-2408.11385».IsRegular`,
  `Papers.«arxiv-2408.11385».IsSingular`, `Papers.«arxiv-2408.11385».isSingular_iff_exists`,
  `Papers.«arxiv-2408.11385».IsLengthMinimizer`: parent indexing, unit edge directions,
  regularity, singularity, and global length minimization.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secFullBinaryLEDTrees}`, `\label{secLengthMinimizingLEDTrees}`,
`\label{defRegularity}`):

- `\label{secFullBinaryLEDTrees}` (full binary trees, counts, and equal-children feasibility):
  `InnerVertex`, `LeafVertex`, `TreeVertex`, `TreeEdge`, `card_innerVertex`, `card_leafVertex`,
  `card_innerVertex_eq_card_leaf_sub_one`, `card_treeVertex_eq`, `card_treeEdge_eq`,
  `toSimpleGraph`, `walkToRoot`, `toSimpleGraph_isTree`, `mem_feasibleSet_equal_children`.
- `\label{eqHyperboloid}`: `mem_feasibleSet_iff_hyperboloid`.
- `\label{eqHypExistence}`: `dist_children_ge_abs_height_diff`.
- `\label{notBasic}`: `rootVertex`, `leftChild`, `rightChild`, `parentInner`, `unitDir`,
  `uLeft`, `uRight`, `uUp`.
- `\label{secLengthMinimizingLEDTrees}`, `\label{notBeta}`, `\label{eqOriginalMinProblem}`:
  `fullPos`, `edgeLen`, `totalLen`, `rootPathEdges`, `leftLeafPath`, `rightLeafPath`,
  `vertexHeight`, `subtreeHeight`, `feasibleSet`, `IsLengthMinimizer`.
- `\label{defRegularity}`: `IsRegular`, `IsSingular`, `isSingular_iff_not_isRegular`,
  `isSingular_iff_exists`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_11385

open SimpleGraph Finset

/-! ### 1. Full Binary Trees (`BinaryTree Unit`) and Canonical Counts -/

section FullBinaryTrees

/-- Inner vertices of a full binary tree `t : BinaryTree Unit`. -/
inductive InnerVertex : BinaryTree Unit → Type
  | root {l r : BinaryTree Unit} : InnerVertex (.node () l r)
  | left {l r : BinaryTree Unit} : InnerVertex l → InnerVertex (.node () l r)
  | right {l r : BinaryTree Unit} : InnerVertex r → InnerVertex (.node () l r)
  deriving DecidableEq

/-- Leaf vertices of a full binary tree `t : BinaryTree Unit`. -/
inductive LeafVertex : BinaryTree Unit → Type
  | here : LeafVertex .nil
  | left {l r : BinaryTree Unit} : LeafVertex l → LeafVertex (.node () l r)
  | right {l r : BinaryTree Unit} : LeafVertex r → LeafVertex (.node () l r)
  deriving DecidableEq

/-- All vertices of a full binary tree `t`: inner vertices `Sum.inl` and leaves `Sum.inr`. -/
abbrev TreeVertex (t : BinaryTree Unit) : Type := InnerVertex t ⊕ LeafVertex t

/-- Edges of a full binary tree `t`, indexed by `(i, b) : InnerVertex t × Bool` (`false` = left
child edge `e_{i_L}`, `true` = right child edge `e_{i_R}`). -/
abbrev TreeEdge (t : BinaryTree Unit) : Type := InnerVertex t × Bool

/-- Equivalence `InnerVertex .nil ≃ Empty`. -/
def innerVertexNilEquiv : InnerVertex .nil ≃ Empty where
  toFun x := nomatch x
  invFun e := e.elim
  left_inv x := nomatch x
  right_inv e := e.elim

/-- Equivalence `InnerVertex (.node () l r) ≃ Unit ⊕ InnerVertex l ⊕ InnerVertex r`. -/
def innerVertexNodeEquiv (l r : BinaryTree Unit) :
    InnerVertex (.node () l r) ≃ Unit ⊕ InnerVertex l ⊕ InnerVertex r where
  toFun
    | .root => Sum.inl ()
    | .left x => Sum.inr (Sum.inl x)
    | .right x => Sum.inr (Sum.inr x)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl x) => .left x
    | Sum.inr (Sum.inr x) => .right x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | x | x <;> rfl

/-- Equivalence `LeafVertex .nil ≃ Unit`. -/
def leafVertexNilEquiv : LeafVertex .nil ≃ Unit where
  toFun | .here => ()
  invFun | () => .here
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

/-- Equivalence `LeafVertex (.node () l r) ≃ LeafVertex l ⊕ LeafVertex r`. -/
def leafVertexNodeEquiv (l r : BinaryTree Unit) :
    LeafVertex (.node () l r) ≃ LeafVertex l ⊕ LeafVertex r where
  toFun
    | .left x => Sum.inl x
    | .right x => Sum.inr x
  invFun
    | Sum.inl x => .left x
    | Sum.inr x => .right x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintypeInnerVertex : ∀ t : BinaryTree Unit, Fintype (InnerVertex t)
  | .nil => Fintype.ofEquiv Empty innerVertexNilEquiv.symm
  | .node () l r =>
    let _ := instFintypeInnerVertex l
    let _ := instFintypeInnerVertex r
    Fintype.ofEquiv (Unit ⊕ InnerVertex l ⊕ InnerVertex r) (innerVertexNodeEquiv l r).symm

instance instFintypeLeafVertex : ∀ t : BinaryTree Unit, Fintype (LeafVertex t)
  | .nil => Fintype.ofEquiv Unit leafVertexNilEquiv.symm
  | .node () l r =>
    let _ := instFintypeLeafVertex l
    let _ := instFintypeLeafVertex r
    Fintype.ofEquiv (LeafVertex l ⊕ LeafVertex r) (leafVertexNodeEquiv l r).symm

instance instNonemptyLeafVertex (t : BinaryTree Unit) : Nonempty (LeafVertex t) := by
  induction t with
  | nil => exact ⟨.here⟩
  | node _ l r ihl _ => exact ⟨.left (Classical.arbitrary (LeafVertex l))⟩

/-- Number of inner vertices equals `t.numNodes`. -/
@[simp] theorem card_innerVertex (t : BinaryTree Unit) :
    Fintype.card (InnerVertex t) = t.numNodes := by
  induction t with
  | nil =>
    change Fintype.card (InnerVertex .nil) = 0
    exact Fintype.card_eq_zero_iff.2 ⟨fun x ↦ nomatch x⟩
  | node u l r ihl ihr =>
    cases u
    have hcard : Fintype.card (InnerVertex (.node () l r)) =
        Fintype.card (Unit ⊕ InnerVertex l ⊕ InnerVertex r) :=
      Fintype.card_congr (innerVertexNodeEquiv l r)
    rw [hcard, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, ihl, ihr,
      BinaryTree.numNodes]
    omega

/-- Number of leaves equals `t.numNodes + 1`. -/
@[simp] theorem card_leafVertex (t : BinaryTree Unit) :
    Fintype.card (LeafVertex t) = t.numNodes + 1 := by
  induction t with
  | nil =>
    have hcard : Fintype.card (LeafVertex .nil) = Fintype.card Unit :=
      Fintype.card_congr leafVertexNilEquiv
    rw [hcard, Fintype.card_unit, BinaryTree.numNodes]
  | node u l r ihl ihr =>
    cases u
    have hcard : Fintype.card (LeafVertex (.node () l r)) =
        Fintype.card (LeafVertex l ⊕ LeafVertex r) :=
      Fintype.card_congr (leafVertexNodeEquiv l r)
    rw [hcard, Fintype.card_sum, ihl, ihr, BinaryTree.numNodes]
    omega

/-- Combinatorial invariant `n_v = n_l - 1`: number of inner vertices equals leaves minus `1`. -/
theorem card_innerVertex_eq_card_leaf_sub_one (t : BinaryTree Unit) :
    Fintype.card (InnerVertex t) = Fintype.card (LeafVertex t) - 1 := by simp

/-- Combinatorial invariant `n_t = 2 n_l - 1`: total vertices equals `2 * n_l - 1`. -/
theorem card_treeVertex_eq (t : BinaryTree Unit) :
    Fintype.card (TreeVertex t) = 2 * Fintype.card (LeafVertex t) - 1 := by
  rw [Fintype.card_sum, card_innerVertex, card_leafVertex]; omega

/-- Combinatorial invariant `n_e = 2 (n_l - 1)`: total edges equals `2 * (n_l - 1)`. -/
theorem card_treeEdge_eq (t : BinaryTree Unit) :
    Fintype.card (TreeEdge t) = 2 * (Fintype.card (LeafVertex t) - 1) := by
  rw [Fintype.card_prod, Fintype.card_bool, card_innerVertex, card_leafVertex]; omega

/-- The root vertex of `t : BinaryTree Unit`. -/
def rootVertex : ∀ t : BinaryTree Unit, TreeVertex t
  | .nil => Sum.inr .here
  | .node () _ _ => Sum.inl .root

/-- The root of `.nil` is the leaf `.here`. -/
@[simp] theorem rootVertex_nil : rootVertex .nil = Sum.inr .here := rfl

/-- The root of `.node () l r` is the inner vertex `.root`. -/
@[simp] theorem rootVertex_node (l r : BinaryTree Unit) :
    rootVertex (.node () l r) = Sum.inl .root := rfl

/-- The left child of an inner vertex `i`. -/
def leftChild : ∀ {t : BinaryTree Unit}, InnerVertex t → TreeVertex t
  | .node () l _, .root => (rootVertex l).map InnerVertex.left LeafVertex.left
  | .node () _ _, .left i => (leftChild i).map InnerVertex.left LeafVertex.left
  | .node () _ _, .right i => (leftChild i).map InnerVertex.right LeafVertex.right

/-- Left child of `.root` is the embedded root of the left subtree. -/
@[simp] theorem leftChild_root (l r : BinaryTree Unit) :
    leftChild (t := .node () l r) .root =
      (rootVertex l).map InnerVertex.left LeafVertex.left := rfl

/-- Left child commutes with left subtree embedding. -/
@[simp] theorem leftChild_left {l r : BinaryTree Unit} (i : InnerVertex l) :
    leftChild (t := .node () l r) (.left i) =
      (leftChild i).map InnerVertex.left LeafVertex.left := rfl

/-- Left child commutes with right subtree embedding. -/
@[simp] theorem leftChild_right {l r : BinaryTree Unit} (i : InnerVertex r) :
    leftChild (t := .node () l r) (.right i) =
      (leftChild i).map InnerVertex.right LeafVertex.right := rfl

/-- The right child of an inner vertex `i`. -/
def rightChild : ∀ {t : BinaryTree Unit}, InnerVertex t → TreeVertex t
  | .node () _ r, .root => (rootVertex r).map InnerVertex.right LeafVertex.right
  | .node () _ _, .left i => (rightChild i).map InnerVertex.left LeafVertex.left
  | .node () _ _, .right i => (rightChild i).map InnerVertex.right LeafVertex.right

/-- Right child of `.root` is the embedded root of the right subtree. -/
@[simp] theorem rightChild_root (l r : BinaryTree Unit) :
    rightChild (t := .node () l r) .root =
      (rootVertex r).map InnerVertex.right LeafVertex.right := rfl

/-- Right child commutes with left subtree embedding. -/
@[simp] theorem rightChild_left {l r : BinaryTree Unit} (i : InnerVertex l) :
    rightChild (t := .node () l r) (.left i) =
      (rightChild i).map InnerVertex.left LeafVertex.left := rfl

/-- Right child commutes with right subtree embedding. -/
@[simp] theorem rightChild_right {l r : BinaryTree Unit} (i : InnerVertex r) :
    rightChild (t := .node () l r) (.right i) =
      (rightChild i).map InnerVertex.right LeafVertex.right := rfl

/-- The `b`-child of an inner vertex `i` (`false` = left, `true` = right). -/
def child {t : BinaryTree Unit} (i : InnerVertex t) (b : Bool) : TreeVertex t :=
  if b then rightChild i else leftChild i

/-- Unfolding lemma for `child`. -/
theorem child_def {t : BinaryTree Unit} (i : InnerVertex t) (b : Bool) :
    child i b = if b then rightChild i else leftChild i := rfl

/-- The `false`-child is `leftChild`. -/
@[simp] theorem child_false {t : BinaryTree Unit} (i : InnerVertex t) :
    child i false = leftChild i := rfl

/-- The `true`-child is `rightChild`. -/
@[simp] theorem child_true {t : BinaryTree Unit} (i : InnerVertex t) :
    child i true = rightChild i := rfl

/-- Combinatorial depth of an inner vertex from the root (`0` at `.root`). -/
def innerDepth : ∀ {t : BinaryTree Unit}, InnerVertex t → ℕ
  | .node () _ _, .root => 0
  | .node () _ _, .left i => innerDepth i + 1
  | .node () _ _, .right i => innerDepth i + 1

/-- Depth of `.root` is `0`. -/
@[simp] theorem innerDepth_root (l r : BinaryTree Unit) :
    innerDepth (t := .node () l r) .root = 0 := rfl

/-- Depth increments under left subtree embedding. -/
@[simp] theorem innerDepth_left {l r : BinaryTree Unit} (i : InnerVertex l) :
    innerDepth (t := .node () l r) (.left i) = innerDepth i + 1 := rfl

/-- Depth increments under right subtree embedding. -/
@[simp] theorem innerDepth_right {l r : BinaryTree Unit} (i : InnerVertex r) :
    innerDepth (t := .node () l r) (.right i) = innerDepth i + 1 := rfl

/-- Combinatorial depth strictly increases from an inner vertex to any inner child. -/
theorem innerDepth_lt_of_child_eq_inl :
    ∀ {t : BinaryTree Unit} (i : InnerVertex t) (b : Bool) (j : InnerVertex t),
      child i b = Sum.inl j → innerDepth i < innerDepth j := by
  intro t
  induction t with
  | nil => intro i; exact nomatch i
  | node u l r ihl ihr =>
    cases u; intro i b j h
    cases i with
    | root =>
      cases b
      · cases l with
        | nil => simp at h
        | node ul _ _ => cases ul; simp only [child_false, leftChild_root, rootVertex_node,
            Sum.map_inl, Sum.inl.injEq] at h; subst h; simp
      · cases r with
        | nil => simp at h
        | node ur _ _ => cases ur; simp only [child_true, rightChild_root, rootVertex_node,
            Sum.map_inl, Sum.inl.injEq] at h; subst h; simp
    | left i =>
      cases b
      · cases hc : leftChild i with
        | inl x =>
          rw [child_false, leftChild_left, hc] at h
          injection h with h'; subst h'; simpa using ihl i false x hc
        | inr _ => rw [child_false, leftChild_left, hc] at h; simp at h
      · cases hc : rightChild i with
        | inl x =>
          rw [child_true, rightChild_left, hc] at h
          injection h with h'; subst h'; simpa using ihl i true x hc
        | inr _ => rw [child_true, rightChild_left, hc] at h; simp at h
    | right i =>
      cases b
      · cases hc : leftChild i with
        | inl x =>
          rw [child_false, leftChild_right, hc] at h
          injection h with h'; subst h'; simpa using ihr i false x hc
        | inr _ => rw [child_false, leftChild_right, hc] at h; simp at h
      · cases hc : rightChild i with
        | inl x =>
          rw [child_true, rightChild_right, hc] at h
          injection h with h'; subst h'; simpa using ihr i true x hc
        | inr _ => rw [child_true, rightChild_right, hc] at h; simp at h

/-- Parent edge `(p, b)` of any vertex `v : TreeVertex t`, or `none` if `v = rootVertex t`. -/
def parentEdge : ∀ {t : BinaryTree Unit}, TreeVertex t → Option (TreeEdge t)
  | .nil, Sum.inr .here => none
  | .node () _ _, Sum.inl .root => none
  | .node () _ _, Sum.inl (.left i) =>
    match parentEdge (Sum.inl i) with
    | none => some (.root, false)
    | some (p, b) => some (.left p, b)
  | .node () _ _, Sum.inl (.right i) =>
    match parentEdge (Sum.inl i) with
    | none => some (.root, true)
    | some (p, b) => some (.right p, b)
  | .node () _ _, Sum.inr (.left l) =>
    match parentEdge (Sum.inr l) with
    | none => some (.root, false)
    | some (p, b) => some (.left p, b)
  | .node () _ _, Sum.inr (.right l) =>
    match parentEdge (Sum.inr l) with
    | none => some (.root, true)
    | some (p, b) => some (.right p, b)

/-- The sole leaf of `.nil` has no parent edge. -/
@[simp] theorem parentEdge_nil_inr : parentEdge (t := .nil) (Sum.inr .here) = none := rfl

/-- The root inner vertex of `.node () l r` has no parent edge. -/
@[simp] theorem parentEdge_node_root (l r : BinaryTree Unit) :
    parentEdge (t := .node () l r) (Sum.inl .root) = none := rfl

/-- `rootVertex t` has no parent edge. -/
@[simp] theorem parentEdge_rootVertex (t : BinaryTree Unit) :
    parentEdge (rootVertex t) = none := by
  cases t with
  | nil => rfl
  | node u _ _ => cases u; rfl

/-- The parent edge of `child i b` is `some (i, b)`. -/
theorem parentEdge_child {t : BinaryTree Unit} (i : InnerVertex t) (b : Bool) :
    parentEdge (child i b) = some (i, b) := by
  induction t generalizing b with
  | nil => exact nomatch i
  | node u l r ihl ihr =>
    cases u; cases i with
    | root => cases b <;> simp <;> [cases l <;> rfl; cases r <;> rfl]
    | left i =>
      cases b
      · have ih := ihl i false; simp only [child_false] at ih
        simp only [child_false, leftChild]
        cases hlc : leftChild i <;> rw [hlc] at ih <;> simp only [Sum.map_inl, Sum.map_inr,
          parentEdge, ih]
      · have ih := ihl i true; simp only [child_true] at ih
        simp only [child_true, rightChild]
        cases hrc : rightChild i <;> rw [hrc] at ih <;> simp only [Sum.map_inl, Sum.map_inr,
          parentEdge, ih]
    | right i =>
      cases b
      · have ih := ihr i false; simp only [child_false] at ih
        simp only [child_false, leftChild]
        cases hlc : leftChild i <;> rw [hlc] at ih <;> simp only [Sum.map_inl, Sum.map_inr,
          parentEdge, ih]
      · have ih := ihr i true; simp only [child_true] at ih
        simp only [child_true, rightChild]
        cases hrc : rightChild i <;> rw [hrc] at ih <;> simp only [Sum.map_inl, Sum.map_inr,
          parentEdge, ih]

/-- Two child pairs `child i₁ b₁` and `child i₂ b₂` agree iff both indices and flags match. -/
theorem child_eq_iff {t : BinaryTree Unit} {i₁ i₂ : InnerVertex t} {b₁ b₂ : Bool} :
    child i₁ b₁ = child i₂ b₂ ↔ i₁ = i₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hp := congrArg parentEdge h
    rw [parentEdge_child, parentEdge_child] at hp
    injection hp with hpair
    exact Prod.ext_iff.1 hpair
  · rintro ⟨rfl, rfl⟩; rfl

/-- No child of an inner vertex equals `rootVertex t`. -/
theorem child_ne_rootVertex {t : BinaryTree Unit} (i : InnerVertex t) (b : Bool) :
    child i b ≠ rootVertex t := by
  intro h
  have hp := congrArg parentEdge h
  rw [parentEdge_child, parentEdge_rootVertex] at hp
  contradiction

/-- Canonical simple graph on `TreeVertex t`, connecting each inner vertex `i` to `leftChild i`
and `rightChild i`. -/
def toSimpleGraph (t : BinaryTree Unit) : SimpleGraph (TreeVertex t) where
  Adj u v := (∃ i b, u = Sum.inl i ∧ v = child i b) ∨ (∃ i b, v = Sum.inl i ∧ u = child i b)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    have hnot : ∀ (i : InnerVertex t) (b : Bool), Sum.inl i ≠ child i b := fun i b heq ↦
      Nat.lt_irrefl _ (innerDepth_lt_of_child_eq_inl i b i heq.symm)
    rcases h with ⟨i, b, rfl, h⟩ | ⟨i, b, rfl, h⟩
    · exact hnot i b h
    · exact hnot i b h⟩

/-- Every inner vertex `i` is adjacent to `child i b` in `toSimpleGraph t`. -/
theorem toSimpleGraph_adj_child {t : BinaryTree Unit} (i : InnerVertex t) (b : Bool) :
    (toSimpleGraph t).Adj (Sum.inl i) (child i b) :=
  Or.inl ⟨i, b, rfl, rfl⟩

/-- Left subtree embedding preserves adjacency in `toSimpleGraph`. -/
theorem toSimpleGraph_adj_left_map {l r : BinaryTree Unit} {a b : TreeVertex l}
    (hab : (toSimpleGraph l).Adj a b) :
    (toSimpleGraph (.node () l r)).Adj (a.map InnerVertex.left LeafVertex.left)
      (b.map InnerVertex.left LeafVertex.left) := by
  dsimp only [toSimpleGraph] at hab ⊢
  rcases hab with ⟨i, b0, rfl, rfl⟩ | ⟨i, b0, rfl, rfl⟩
  · exact Or.inl ⟨.left i, b0, rfl, by cases b0 <;> rfl⟩
  · exact Or.inr ⟨.left i, b0, rfl, by cases b0 <;> rfl⟩

/-- Right subtree embedding preserves adjacency in `toSimpleGraph`. -/
theorem toSimpleGraph_adj_right_map {l r : BinaryTree Unit} {a b : TreeVertex r}
    (hab : (toSimpleGraph r).Adj a b) :
    (toSimpleGraph (.node () l r)).Adj (a.map InnerVertex.right LeafVertex.right)
      (b.map InnerVertex.right LeafVertex.right) := by
  dsimp only [toSimpleGraph] at hab ⊢
  rcases hab with ⟨i, b0, rfl, rfl⟩ | ⟨i, b0, rfl, rfl⟩
  · exact Or.inl ⟨.right i, b0, rfl, by cases b0 <;> rfl⟩
  · exact Or.inr ⟨.right i, b0, rfl, by cases b0 <;> rfl⟩

/-- Canonical walk from `rootVertex t` to any vertex `v` in `toSimpleGraph t`. -/
def walkToRoot : ∀ (t : BinaryTree Unit) (v : TreeVertex t),
    (toSimpleGraph t).Walk (rootVertex t) v
  | .nil, Sum.inr .here => Walk.nil
  | .node () _ _, Sum.inl .root => Walk.nil
  | .node () l _, Sum.inl (.left il) => Walk.cons (toSimpleGraph_adj_child .root false)
      ((walkToRoot l (Sum.inl il)).map
        ⟨Sum.map InnerVertex.left LeafVertex.left, toSimpleGraph_adj_left_map⟩)
  | .node () _ r, Sum.inl (.right ir) => Walk.cons (toSimpleGraph_adj_child .root true)
      ((walkToRoot r (Sum.inl ir)).map
        ⟨Sum.map InnerVertex.right LeafVertex.right, toSimpleGraph_adj_right_map⟩)
  | .node () l _, Sum.inr (.left ll) => Walk.cons (toSimpleGraph_adj_child .root false)
      ((walkToRoot l (Sum.inr ll)).map
        ⟨Sum.map InnerVertex.left LeafVertex.left, toSimpleGraph_adj_left_map⟩)
  | .node () _ r, Sum.inr (.right lr) => Walk.cons (toSimpleGraph_adj_child .root true)
      ((walkToRoot r (Sum.inr lr)).map
        ⟨Sum.map InnerVertex.right LeafVertex.right, toSimpleGraph_adj_right_map⟩)

/-- The canonical simple graph `toSimpleGraph t` is a tree. -/
theorem toSimpleGraph_isTree (t : BinaryTree Unit) : (toSimpleGraph t).IsTree := by
  classical
  have hconn : (toSimpleGraph t).Connected :=
    ⟨fun u v ↦ ⟨(walkToRoot t u).reverse.append (walkToRoot t v)⟩⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hedge : (toSimpleGraph t).edgeFinset =
      Finset.univ.image (fun e : TreeEdge t ↦ s(Sum.inl e.1, child e.1 e.2)) := by
    ext e
    induction e using Sym2.ind with | _ u v
    rw [mem_edgeFinset, mem_edgeSet]
    dsimp only [toSimpleGraph]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
    constructor
    · rintro (⟨i, b, rfl, rfl⟩ | ⟨i, b, rfl, rfl⟩)
      · exact ⟨(i, b), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(i, b), Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨i, b⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨i, b, rfl, rfl⟩
      · exact Or.inr ⟨i, b, rfl, rfl⟩
  have hinj : Function.Injective (fun e : TreeEdge t ↦ s(Sum.inl e.1, child e.1 e.2)) := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : i₁ = i₂ := Sum.inl.inj h1
      subst hi; obtain ⟨_, hb⟩ := child_eq_iff.1 h2; subst hb; rfl
    · exfalso
      have hl1 := innerDepth_lt_of_child_eq_inl i₂ b₂ i₁ h1.symm
      have hl2 := innerDepth_lt_of_child_eq_inl i₁ b₁ i₂ h2
      omega
  have hcard_e : Fintype.card (toSimpleGraph t).edgeSet = Fintype.card (TreeEdge t) := by
    rw [← Set.toFinset_card (toSimpleGraph t).edgeSet]
    have hts : (toSimpleGraph t).edgeSet.toFinset = (toSimpleGraph t).edgeFinset := rfl
    rw [hts, hedge, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rw [hcard_e, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, card_innerVertex,
    card_leafVertex]
  omega

end FullBinaryTrees

/-! ### 2. Feasible Set, Heights, Leaf Paths, and Hyperboloid Formulation -/

section FeasibleSet

variable {t : BinaryTree Unit} {n : ℕ}

/-- Position map of all vertices of `t` induced by leaf coordinates `leaves` and inner coordinates
`β`. -/
def fullPos (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    TreeVertex t → EuclideanSpace ℝ (Fin n)
  | Sum.inl i => β i
  | Sum.inr l => leaves l

/-- Inner vertices evaluate `fullPos` via `β`. -/
@[simp] theorem fullPos_inl (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    fullPos leaves β (Sum.inl i) = β i := rfl

/-- Leaf vertices evaluate `fullPos` via `leaves`. -/
@[simp] theorem fullPos_inr (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (l : LeafVertex t) :
    fullPos leaves β (Sum.inr l) = leaves l := rfl

/-- Length `λ_e(β)` of edge `e = (i, b)` in `Ψ_β`. -/
noncomputable def edgeLen (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) : ℝ :=
  dist (β e.1) (fullPos leaves β (child e.1 e.2))

/-- Definitional unfolding of `edgeLen`. -/
theorem edgeLen_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) :
    edgeLen leaves β e = dist (β e.1) (fullPos leaves β (child e.1 e.2)) := rfl

/-- Edge lengths are nonnegative. -/
theorem edgeLen_nonneg (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) :
    0 ≤ edgeLen leaves β e := dist_nonneg

/-- Length of the left child edge `(i, false)` from `β i` to `leftChild i`. -/
@[simp] theorem edgeLen_left (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    edgeLen leaves β (i, false) = dist (β i) (fullPos leaves β (leftChild i)) := rfl

/-- Length of the right child edge `(i, true)` from `β i` to `rightChild i`. -/
@[simp] theorem edgeLen_right (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    edgeLen leaves β (i, true) = dist (β i) (fullPos leaves β (rightChild i)) := rfl

/-- Total Euclidean length `λ(β) = ∑ e, λ_e(β)` of the tree `Ψ_β`. -/
noncomputable def totalLen (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ e : TreeEdge t, edgeLen leaves β e

/-- Definitional unfolding of `totalLen`. -/
theorem totalLen_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    totalLen leaves β = ∑ e : TreeEdge t, edgeLen leaves β e := rfl

/-- Set of edges on the root path of a vertex `v` in `t`. -/
def rootPathEdges : ∀ {t : BinaryTree Unit}, TreeVertex t → Finset (TreeEdge t)
  | .nil, Sum.inr .here => ∅
  | .node () _ _, Sum.inl .root => ∅
  | .node () _ _, Sum.inl (.left i) =>
    insert (.root, false) ((rootPathEdges (Sum.inl i)).image fun (p, b) ↦ (.left p, b))
  | .node () _ _, Sum.inl (.right i) =>
    insert (.root, true) ((rootPathEdges (Sum.inl i)).image fun (p, b) ↦ (.right p, b))
  | .node () _ _, Sum.inr (.left l) =>
    insert (.root, false) ((rootPathEdges (Sum.inr l)).image fun (p, b) ↦ (.left p, b))
  | .node () _ _, Sum.inr (.right r) =>
    insert (.root, true) ((rootPathEdges (Sum.inr r)).image fun (p, b) ↦ (.right p, b))

/-- The root path of the sole leaf of `.nil` is empty. -/
@[simp] theorem rootPathEdges_nil_inr (l : LeafVertex .nil) :
    rootPathEdges (Sum.inr l) = ∅ := by cases l; rfl

/-- The root path of `.root` is empty. -/
@[simp] theorem rootPathEdges_node_root (l r : BinaryTree Unit) :
    rootPathEdges (t := .node () l r) (Sum.inl .root) = ∅ := rfl

/-- Root path of a left inner vertex prepends `(.root, false)`. -/
@[simp] theorem rootPathEdges_node_left_inl {l r : BinaryTree Unit} (i : InnerVertex l) :
    rootPathEdges (t := .node () l r) (Sum.inl (.left i)) =
      insert (.root, false) ((rootPathEdges (Sum.inl i)).image fun (p, b) ↦ (.left p, b)) := rfl

/-- Root path of a right inner vertex prepends `(.root, true)`. -/
@[simp] theorem rootPathEdges_node_right_inl {l r : BinaryTree Unit} (i : InnerVertex r) :
    rootPathEdges (t := .node () l r) (Sum.inl (.right i)) =
      insert (.root, true) ((rootPathEdges (Sum.inl i)).image fun (p, b) ↦ (.right p, b)) := rfl

/-- Root path of a left leaf vertex prepends `(.root, false)`. -/
@[simp] theorem rootPathEdges_node_left_inr {l r : BinaryTree Unit} (lv : LeafVertex l) :
    rootPathEdges (t := .node () l r) (Sum.inr (.left lv)) =
      insert (.root, false) ((rootPathEdges (Sum.inr lv)).image fun (p, b) ↦ (.left p, b)) := rfl

/-- Root path of a right leaf vertex prepends `(.root, true)`. -/
@[simp] theorem rootPathEdges_node_right_inr {l r : BinaryTree Unit} (rv : LeafVertex r) :
    rootPathEdges (t := .node () l r) (Sum.inr (.right rv)) =
      insert (.root, true) ((rootPathEdges (Sum.inr rv)).image fun (p, b) ↦ (.right p, b)) := rfl

/-- Set of edges on the leftmost leaf path starting from a vertex `v` (`Bool.false` at every
inner vertex). -/
def leftLeafPathEdges : ∀ {t : BinaryTree Unit}, TreeVertex t → Finset (TreeEdge t)
  | .nil, Sum.inr .here => ∅
  | .node () l _, Sum.inl .root =>
    insert (.root, false)
      ((leftLeafPathEdges (rootVertex l)).image fun (p, b) ↦ (.left p, b))
  | .node () _ _, Sum.inl (.left i) =>
    (leftLeafPathEdges (Sum.inl i)).image fun (p, b) ↦ (.left p, b)
  | .node () _ _, Sum.inl (.right i) =>
    (leftLeafPathEdges (Sum.inl i)).image fun (p, b) ↦ (.right p, b)
  | .node () _ _, Sum.inr _ => ∅

/-- Left leaf path from any leaf vertex is empty. -/
@[simp] theorem leftLeafPathEdges_inr {t : BinaryTree Unit} (lv : LeafVertex t) :
    leftLeafPathEdges (Sum.inr lv) = ∅ := by
  cases t with | nil => cases lv; rfl | node _ _ _ => rfl

/-- Left leaf path from `.root` starts with `(.root, false)` and continues in the left subtree. -/
@[simp] theorem leftLeafPathEdges_node_root (l r : BinaryTree Unit) :
    leftLeafPathEdges (t := .node () l r) (Sum.inl .root) =
      insert (.root, false)
        ((leftLeafPathEdges (rootVertex l)).image fun (p, b) ↦ (.left p, b)) := rfl

/-- Left leaf path from a left inner vertex lifts from the left subtree. -/
@[simp] theorem leftLeafPathEdges_node_left_inl {l r : BinaryTree Unit} (i : InnerVertex l) :
    leftLeafPathEdges (t := .node () l r) (Sum.inl (.left i)) =
      (leftLeafPathEdges (Sum.inl i)).image fun (p, b) ↦ (.left p, b) := rfl

/-- Left leaf path from a right inner vertex lifts from the right subtree. -/
@[simp] theorem leftLeafPathEdges_node_right_inl {l r : BinaryTree Unit} (i : InnerVertex r) :
    leftLeafPathEdges (t := .node () l r) (Sum.inl (.right i)) =
      (leftLeafPathEdges (Sum.inl i)).image fun (p, b) ↦ (.right p, b) := rfl

/-- Left leaf path `I_i^L` of an inner vertex `i`
(first edge `(i, false)` followed by left turns). -/
def leftLeafPath {t : BinaryTree Unit} (i : InnerVertex t) : Finset (TreeEdge t) :=
  insert (i, false) (leftLeafPathEdges (leftChild i))

/-- Definitional unfolding of `leftLeafPath`. -/
theorem leftLeafPath_def {t : BinaryTree Unit} (i : InnerVertex t) :
    leftLeafPath i = insert (i, false) (leftLeafPathEdges (leftChild i)) := rfl

/-- Right leaf path `I_i^R` of an inner vertex `i`
(first edge `(i, true)` followed by left turns). -/
def rightLeafPath {t : BinaryTree Unit} (i : InnerVertex t) : Finset (TreeEdge t) :=
  insert (i, true) (leftLeafPathEdges (rightChild i))

/-- Definitional unfolding of `rightLeafPath`. -/
theorem rightLeafPath_def {t : BinaryTree Unit} (i : InnerVertex t) :
    rightLeafPath i = insert (i, true) (leftLeafPathEdges (rightChild i)) := rfl

/-- Height of a vertex `v` in `Ψ_β`: length of its leftmost leaf path (equals every leaf-path
length when `β ∈ Ω(H)`). -/
noncomputable def vertexHeight (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (v : TreeVertex t) : ℝ :=
  ∑ e ∈ leftLeafPathEdges v, edgeLen leaves β e

/-- Definitional unfolding of `vertexHeight`. -/
theorem vertexHeight_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (v : TreeVertex t) :
    vertexHeight leaves β v = ∑ e ∈ leftLeafPathEdges v, edgeLen leaves β e := rfl

/-- Recursive subtree height matching `vertexHeight` for any inner/leaf vertex. -/
noncomputable def subtreeHeight (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (v : TreeVertex t) : ℝ :=
  vertexHeight leaves β v

/-- Definitional unfolding of `subtreeHeight`. -/
theorem subtreeHeight_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (v : TreeVertex t) :
    subtreeHeight leaves β v = vertexHeight leaves β v := rfl

/-- The feasible set `Ω(H)` of inner vertex configurations `β` such that
`∑_{ι ∈ I_i^L} λ_ι(β) = ∑_{ι ∈ I_i^R} λ_ι(β)` for every inner vertex `i`. -/
def feasibleSet (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    Set (InnerVertex t → EuclideanSpace ℝ (Fin n)) :=
  {β | ∀ i : InnerVertex t,
    (∑ e ∈ leftLeafPath i, edgeLen leaves β e) =
      ∑ e ∈ rightLeafPath i, edgeLen leaves β e}

/-- Membership characterization for `feasibleSet`. -/
theorem mem_feasibleSet_iff (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    β ∈ feasibleSet leaves ↔
      ∀ i : InnerVertex t,
        (∑ e ∈ leftLeafPath i, edgeLen leaves β e) =
          ∑ e ∈ rightLeafPath i, edgeLen leaves β e :=
  Iff.rfl

/-- `leftLeafPathEdges` commutes with embedding a vertex into the left subtree. -/
theorem leftLeafPathEdges_left_map {l r : BinaryTree Unit} (v : TreeVertex l) :
    leftLeafPathEdges (t := .node () l r) (v.map InnerVertex.left LeafVertex.left) =
      (leftLeafPathEdges v).image fun (p, b) ↦ (.left p, b) := by
  cases v with | inr _ => simp | inl i => cases i <;> rfl

/-- `leftLeafPathEdges` commutes with embedding a vertex into the right subtree. -/
theorem leftLeafPathEdges_right_map {l r : BinaryTree Unit} (v : TreeVertex r) :
    leftLeafPathEdges (t := .node () l r) (v.map InnerVertex.right LeafVertex.right) =
      (leftLeafPathEdges v).image fun (p, b) ↦ (.right p, b) := by
  cases v with | inr _ => simp | inl i => cases i <;> rfl

/-- `leftLeafPathEdges (leftChild (.left x))` lifts from the left subtree. -/
theorem leftLeafPathEdges_leftChild_left {l r : BinaryTree Unit} (x : InnerVertex l) :
    leftLeafPathEdges (t := .node () l r) (leftChild (.left x)) =
      (leftLeafPathEdges (leftChild x)).image fun (p, b) ↦ (.left p, b) := by
  rw [leftChild_left, leftLeafPathEdges_left_map]

/-- `leftLeafPathEdges (rightChild (.left x))` lifts from the left subtree. -/
theorem leftLeafPathEdges_rightChild_left {l r : BinaryTree Unit} (x : InnerVertex l) :
    leftLeafPathEdges (t := .node () l r) (rightChild (.left x)) =
      (leftLeafPathEdges (rightChild x)).image fun (p, b) ↦ (.left p, b) := by
  rw [rightChild_left, leftLeafPathEdges_left_map]

/-- `leftLeafPathEdges (leftChild (.right x))` lifts from the right subtree. -/
theorem leftLeafPathEdges_leftChild_right {l r : BinaryTree Unit} (x : InnerVertex r) :
    leftLeafPathEdges (t := .node () l r) (leftChild (.right x)) =
      (leftLeafPathEdges (leftChild x)).image fun (p, b) ↦ (.right p, b) := by
  rw [leftChild_right, leftLeafPathEdges_right_map]

/-- `leftLeafPathEdges (rightChild (.right x))` lifts from the right subtree. -/
theorem leftLeafPathEdges_rightChild_right {l r : BinaryTree Unit} (x : InnerVertex r) :
    leftLeafPathEdges (t := .node () l r) (rightChild (.right x)) =
      (leftLeafPathEdges (rightChild x)).image fun (p, b) ↦ (.right p, b) := by
  rw [rightChild_right, leftLeafPathEdges_right_map]

/-- Every edge on `leftLeafPathEdges (Sum.inl j)` starts at depth at least `innerDepth j`. -/
theorem leftLeafPathEdges_innerDepth_le {t : BinaryTree Unit} {v : TreeVertex t} {e : TreeEdge t}
    (he : e ∈ leftLeafPathEdges v) : ∀ j, v = Sum.inl j → innerDepth j ≤ innerDepth e.1 := by
  induction t with
  | nil => intro j _; exact nomatch j
  | node u l r ihl ihr =>
    cases u; intro j hj; subst hj; cases j with
    | root =>
      rw [leftLeafPathEdges_node_root, Finset.mem_insert] at he
      rcases he with rfl | he'
      · exact le_rfl
      · rcases Finset.mem_image.1 he' with ⟨_, _, rfl⟩; simp
    | left x =>
      rw [leftLeafPathEdges_node_left_inl, Finset.mem_image] at he
      rcases he with ⟨e', he', rfl⟩; simpa using ihl he' x rfl
    | right x =>
      rw [leftLeafPathEdges_node_right_inl, Finset.mem_image] at he
      rcases he with ⟨e', he', rfl⟩; simpa using ihr he' x rfl

/-- The edge `(i, b)` cannot re-appear in the downward `leftLeafPathEdges (child i b)`. -/
theorem not_mem_leftLeafPathEdges_self {t : BinaryTree Unit} (i : InnerVertex t) (b : Bool) :
    (i, b) ∉ leftLeafPathEdges (child i b) := by
  intro hmem
  cases hch : child i b with
  | inr lv => rw [hch] at hmem; simp at hmem
  | inl c =>
    rw [hch] at hmem
    have hlt := innerDepth_lt_of_child_eq_inl i b c hch
    have hle := leftLeafPathEdges_innerDepth_le hmem c rfl
    dsimp only at hle; omega

/-- `leftLeafPath (.left x)` lifts from the left subtree. -/
theorem leftLeafPath_left {l r : BinaryTree Unit} (x : InnerVertex l) :
    leftLeafPath (t := .node () l r) (.left x) =
      (leftLeafPath x).image fun (p, b) ↦ (.left p, b) := by
  rw [leftLeafPath_def, leftLeafPath_def, leftLeafPathEdges_leftChild_left, Finset.image_insert]

/-- `rightLeafPath (.left x)` lifts from the left subtree. -/
theorem rightLeafPath_left {l r : BinaryTree Unit} (x : InnerVertex l) :
    rightLeafPath (t := .node () l r) (.left x) =
      (rightLeafPath x).image fun (p, b) ↦ (.left p, b) := by
  rw [rightLeafPath_def, rightLeafPath_def, leftLeafPathEdges_rightChild_left, Finset.image_insert]

/-- `leftLeafPath (.right x)` lifts from the right subtree. -/
theorem leftLeafPath_right {l r : BinaryTree Unit} (x : InnerVertex r) :
    leftLeafPath (t := .node () l r) (.right x) =
      (leftLeafPath x).image fun (p, b) ↦ (.right p, b) := by
  rw [leftLeafPath_def, leftLeafPath_def, leftLeafPathEdges_leftChild_right, Finset.image_insert]

/-- `rightLeafPath (.right x)` lifts from the right subtree. -/
theorem rightLeafPath_right {l r : BinaryTree Unit} (x : InnerVertex r) :
    rightLeafPath (t := .node () l r) (.right x) =
      (rightLeafPath x).image fun (p, b) ↦ (.right p, b) := by
  rw [rightLeafPath_def, rightLeafPath_def, leftLeafPathEdges_rightChild_right,
    Finset.image_insert]

/-- Left subtree edge embedding `e ↦ (.left e.1, e.2)` is injective. -/
theorem left_prod_inj {l r : BinaryTree Unit} :
    Function.Injective (fun e : TreeEdge l ↦ (InnerVertex.left (r := r) e.1, e.2)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; injection h with h1 h2; cases h1; cases h2; rfl

/-- Right subtree edge embedding `e ↦ (.right e.1, e.2)` is injective. -/
theorem right_prod_inj {l r : BinaryTree Unit} :
    Function.Injective (fun e : TreeEdge r ↦ (InnerVertex.right (l := l) e.1, e.2)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; injection h with h1 h2; cases h1; cases h2; rfl

/-- `leftLeafPathEdges` of the left child of `.root` lifts from `rootVertex l`. -/
theorem leftLeafPathEdges_rootVertex_left (l r : BinaryTree Unit) :
    leftLeafPathEdges (t := .node () l r) (leftChild (t := .node () l r) .root) =
      (leftLeafPathEdges (rootVertex l)).image fun (p, b) ↦ (.left p, b) := by
  cases l <;> rfl

/-- `leftLeafPathEdges` of the right child of `.root` lifts from `rootVertex r`. -/
theorem leftLeafPathEdges_rootVertex_right (l r : BinaryTree Unit) :
    leftLeafPathEdges (t := .node () l r) (rightChild (t := .node () l r) .root) =
      (leftLeafPathEdges (rootVertex r)).image fun (p, b) ↦ (.right p, b) := by
  cases r <;> rfl

/-- For an inner vertex `i`, `leftLeafPathEdges (Sum.inl i)` equals `leftLeafPath i`. -/
theorem leftLeafPathEdges_inl_eq_leftLeafPath :
    ∀ {t : BinaryTree Unit} (i : InnerVertex t),
      leftLeafPathEdges (Sum.inl i) = leftLeafPath i
  | .node () _ _, .root => by
    rw [leftLeafPath_def, leftLeafPathEdges_node_root, ← leftLeafPathEdges_rootVertex_left]
  | .node () _ _, .left x => by
    rw [leftLeafPath_left, leftLeafPathEdges_node_left_inl,
      leftLeafPathEdges_inl_eq_leftLeafPath x]
  | .node () _ _, .right x => by
    rw [leftLeafPath_right, leftLeafPathEdges_node_right_inl,
      leftLeafPathEdges_inl_eq_leftLeafPath x]

/-- Restriction of `fullPos` to the left subtree agrees with composing with the left embedding. -/
theorem fullPos_left_map {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (v : TreeVertex l) :
    fullPos (fun x ↦ leaves (.left x)) (fun x ↦ β (.left x)) v =
      fullPos leaves β (v.map InnerVertex.left LeafVertex.left) := by cases v <;> rfl

/-- Restriction of `fullPos` to the right subtree agrees with composing with the right embedding. -/
theorem fullPos_right_map {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (v : TreeVertex r) :
    fullPos (fun x ↦ leaves (.right x)) (fun x ↦ β (.right x)) v =
      fullPos leaves β (v.map InnerVertex.right LeafVertex.right) := by cases v <;> rfl

/-- Edge length on the left subtree agrees with `edgeLen` on `(.left e.1, e.2)`. -/
theorem edgeLen_left_map {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (e : TreeEdge l) :
    edgeLen (fun x ↦ leaves (.left x)) (fun x ↦ β (.left x)) e =
      edgeLen leaves β (.left e.1, e.2) := by
  rcases e with ⟨i, b⟩
  cases b <;> simp only [edgeLen, child_false, child_true, leftChild_left, rightChild_left,
    fullPos_left_map]

/-- Edge length on the right subtree agrees with `edgeLen` on `(.right e.1, e.2)`. -/
theorem edgeLen_right_map {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (e : TreeEdge r) :
    edgeLen (fun x ↦ leaves (.right x)) (fun x ↦ β (.right x)) e =
      edgeLen leaves β (.right e.1, e.2) := by
  rcases e with ⟨i, b⟩
  cases b <;> simp only [edgeLen, child_false, child_true, leftChild_right, rightChild_right,
    fullPos_right_map]

/-- Every leaf has `vertexHeight` equal to `0`. -/
@[simp] theorem vertexHeight_inr (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (l : LeafVertex t) :
    vertexHeight leaves β (Sum.inr l) = 0 := by simp [vertexHeight_def]

/-- Every leaf has `subtreeHeight` equal to `0`. -/
@[simp] theorem subtreeHeight_inr (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (l : LeafVertex t) :
    subtreeHeight leaves β (Sum.inr l) = 0 := by simp [subtreeHeight_def]

/-- Subtree height of an inner vertex `i` equals `edgeLen (i, false)` plus `leftChild i` height. -/
theorem subtreeHeight_inl (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    subtreeHeight leaves β (Sum.inl i) =
      edgeLen leaves β (i, false) + subtreeHeight leaves β (leftChild i) := by
  rw [subtreeHeight_def, vertexHeight_def, leftLeafPathEdges_inl_eq_leftLeafPath,
    leftLeafPath_def, Finset.sum_insert
      (by rw [← child_false]; exact not_mem_leftLeafPathEdges_self i false),
    subtreeHeight_def, vertexHeight_def]

/-- Subtree height on an embedded left subtree vertex equals the restricted left subtree height. -/
theorem subtreeHeight_left_map {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (v : TreeVertex l) :
    subtreeHeight leaves β (v.map InnerVertex.left LeafVertex.left) =
      subtreeHeight (fun x ↦ leaves (.left x)) (fun x ↦ β (.left x)) v := by
  rw [subtreeHeight_def, vertexHeight_def, leftLeafPathEdges_left_map,
    Finset.sum_image (fun _ _ _ _ h ↦ left_prod_inj h), subtreeHeight_def, vertexHeight_def]
  exact Finset.sum_congr rfl fun e _ ↦ (edgeLen_left_map leaves β e).symm

/-- Subtree height on an embedded right subtree vertex equals the restricted right height. -/
theorem subtreeHeight_right_map {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (v : TreeVertex r) :
    subtreeHeight leaves β (v.map InnerVertex.right LeafVertex.right) =
      subtreeHeight (fun x ↦ leaves (.right x)) (fun x ↦ β (.right x)) v := by
  rw [subtreeHeight_def, vertexHeight_def, leftLeafPathEdges_right_map,
    Finset.sum_image (fun _ _ _ _ h ↦ right_prod_inj h), subtreeHeight_def, vertexHeight_def]
  exact Finset.sum_congr rfl fun e _ ↦ (edgeLen_right_map leaves β e).symm

/-- Feasibility restricts to the left subtree. -/
theorem mem_feasibleSet_left_map {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)} (hβ : β ∈ feasibleSet leaves) :
    (fun x ↦ β (.left x)) ∈ feasibleSet (fun x ↦ leaves (.left x)) := by
  intro i
  have hi := hβ (.left i)
  rw [leftLeafPath_left, rightLeafPath_left,
    Finset.sum_image (fun _ _ _ _ h ↦ left_prod_inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ left_prod_inj h)] at hi
  simpa only [edgeLen_left_map leaves β] using hi

/-- Feasibility restricts to the right subtree. -/
theorem mem_feasibleSet_right_map {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)} (hβ : β ∈ feasibleSet leaves) :
    (fun x ↦ β (.right x)) ∈ feasibleSet (fun x ↦ leaves (.right x)) := by
  intro i
  have hi := hβ (.right i)
  rw [leftLeafPath_right, rightLeafPath_right,
    Finset.sum_image (fun _ _ _ _ h ↦ right_prod_inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ right_prod_inj h)] at hi
  simpa only [edgeLen_right_map leaves β] using hi

/-- Recursive node decomposition of membership in `feasibleSet`. -/
theorem mem_feasibleSet_node_iff {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) :
    β ∈ feasibleSet leaves ↔
      edgeLen leaves β (.root, false) + subtreeHeight leaves β (leftChild .root) =
        edgeLen leaves β (.root, true) + subtreeHeight leaves β (rightChild .root) ∧
      (fun x ↦ β (.left x)) ∈ feasibleSet (fun x ↦ leaves (.left x)) ∧
      (fun x ↦ β (.right x)) ∈ feasibleSet (fun x ↦ leaves (.right x)) := by
  constructor
  · intro hβ
    refine ⟨?_, mem_feasibleSet_left_map hβ, mem_feasibleSet_right_map hβ⟩
    have h0 := hβ .root
    rwa [leftLeafPath_def, rightLeafPath_def,
      Finset.sum_insert (by rw [← child_false]; exact not_mem_leftLeafPathEdges_self _ false),
      Finset.sum_insert (by rw [← child_true]; exact not_mem_leftLeafPathEdges_self _ true)]
      at h0
  · rintro ⟨h0, hL, hR⟩ i
    cases i with
    | root =>
      rwa [leftLeafPath_def, rightLeafPath_def,
        Finset.sum_insert (by rw [← child_false]; exact not_mem_leftLeafPathEdges_self _ false),
        Finset.sum_insert (by rw [← child_true]; exact not_mem_leftLeafPathEdges_self _ true)]
    | left x =>
      rw [leftLeafPath_left, rightLeafPath_left,
        Finset.sum_image (fun _ _ _ _ h ↦ left_prod_inj h),
        Finset.sum_image (fun _ _ _ _ h ↦ left_prod_inj h)]
      simpa only [← edgeLen_left_map leaves β] using hL x
    | right x =>
      rw [leftLeafPath_right, rightLeafPath_right,
        Finset.sum_image (fun _ _ _ _ h ↦ right_prod_inj h),
        Finset.sum_image (fun _ _ _ _ h ↦ right_prod_inj h)]
      simpa only [← edgeLen_right_map leaves β] using hR x

/-- Equivalence between `β ∈ feasibleSet leaves` and the hyperboloid equations:
`‖β i - pos(leftChild i)‖ - ‖β i - pos(rightChild i)‖ = h(rightChild i) - h(leftChild i)`. -/
theorem mem_feasibleSet_iff_hyperboloid (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    β ∈ feasibleSet leaves ↔
      ∀ i : InnerVertex t,
        edgeLen leaves β (i, false) - edgeLen leaves β (i, true) =
          subtreeHeight leaves β (rightChild i) - subtreeHeight leaves β (leftChild i) := by
  rw [mem_feasibleSet_iff]
  refine forall_congr' fun i ↦ ?_
  rw [leftLeafPath_def, rightLeafPath_def,
    Finset.sum_insert (by rw [← child_false]; exact not_mem_leftLeafPathEdges_self i false),
    Finset.sum_insert (by rw [← child_true]; exact not_mem_leftLeafPathEdges_self i true)]
  simp only [subtreeHeight_def, vertexHeight_def]
  constructor <;> intro h <;> linarith

/-- Triangle-inequality existence condition: for every feasible `β ∈ feasibleSet leaves` and
inner vertex `i`, `‖pos(leftChild i) - pos(rightChild i)‖ ≥ |h(rightChild i) - h(leftChild i)|`. -/
theorem dist_children_ge_abs_height_diff {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex t → EuclideanSpace ℝ (Fin n)} (hβ : β ∈ feasibleSet leaves)
    (i : InnerVertex t) :
    |subtreeHeight leaves β (rightChild i) - subtreeHeight leaves β (leftChild i)| ≤
      dist (fullPos leaves β (leftChild i)) (fullPos leaves β (rightChild i)) := by
  have heq := (mem_feasibleSet_iff_hyperboloid leaves β).1 hβ i
  rw [← heq]
  have hL : edgeLen leaves β (i, false) =
      dist (β i) (fullPos leaves β (leftChild i)) := rfl
  have hR : edgeLen leaves β (i, true) =
      dist (β i) (fullPos leaves β (rightChild i)) := rfl
  rw [hL, hR, abs_sub_le_iff]
  constructor
  · linarith [dist_triangle (β i) (fullPos leaves β (rightChild i))
      (fullPos leaves β (leftChild i)),
      dist_comm (fullPos leaves β (rightChild i)) (fullPos leaves β (leftChild i))]
  · linarith [dist_triangle (β i) (fullPos leaves β (leftChild i))
      (fullPos leaves β (rightChild i))]

/-- When the two children of the root coincide in `ℝⁿ` (`v₁ = v₂`), replacing the root position
by any `v : ℝⁿ` remains feasible. -/
theorem mem_feasibleSet_equal_children {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    (hβ : β ∈ feasibleSet leaves)
    (heq : fullPos leaves β (leftChild .root) = fullPos leaves β (rightChild .root))
    (v : EuclideanSpace ℝ (Fin n)) :
    Function.update β .root v ∈ feasibleSet leaves := by
  obtain ⟨hroot, hL, hR⟩ := (mem_feasibleSet_node_iff leaves β).1 hβ
  have hel : edgeLen leaves β (.root, false) = edgeLen leaves β (.root, true) := by
    simp only [edgeLen_def, child_false, child_true, heq]
  have hh : subtreeHeight leaves β (leftChild .root) =
      subtreeHeight leaves β (rightChild .root) := by linarith
  have hL' : (fun x ↦ Function.update β .root v (.left x)) = (fun x ↦ β (.left x)) :=
    funext fun x ↦ Function.update_of_ne (by intro h; cases h) _ _
  have hR' : (fun x ↦ Function.update β .root v (.right x)) = (fun x ↦ β (.right x)) :=
    funext fun x ↦ Function.update_of_ne (by intro h; cases h) _ _
  refine (mem_feasibleSet_node_iff leaves (Function.update β .root v)).2 ⟨?_, ?_, ?_⟩
  · have hsubL : subtreeHeight leaves (Function.update β .root v) (leftChild .root) =
        subtreeHeight leaves β (leftChild .root) := by
      rw [leftChild_root, subtreeHeight_left_map, subtreeHeight_left_map, hL']
    have hsubR : subtreeHeight leaves (Function.update β .root v) (rightChild .root) =
        subtreeHeight leaves β (rightChild .root) := by
      rw [rightChild_root, subtreeHeight_right_map, subtreeHeight_right_map, hR']
    have hfcL : fullPos leaves (Function.update β .root v) (leftChild .root) =
        fullPos leaves β (leftChild .root) := by
      rw [leftChild_root, ← fullPos_left_map, ← fullPos_left_map, hL']
    have hfcR : fullPos leaves (Function.update β .root v) (rightChild .root) =
        fullPos leaves β (rightChild .root) := by
      rw [rightChild_root, ← fullPos_right_map, ← fullPos_right_map, hR']
    simp only [edgeLen_def, child_false, child_true, hfcL, hfcR, heq, hsubL, hsubR, hh]
  · simpa only [hL'] using hL
  · simpa only [hR'] using hR

/-! ### 3. Unit Direction Vectors, Parent Edges, and Regularity -/

/-- The parent inner vertex of a non-root inner vertex `i`, if it exists
(`none` iff `i = .root`). -/
def parentInner : ∀ {t : BinaryTree Unit}, InnerVertex t → Option (InnerVertex t)
  | .node () _ _, .root => none
  | .node () _ _, .left i =>
    match parentInner i with
    | none => some .root
    | some p => some (.left p)
  | .node () _ _, .right i =>
    match parentInner i with
    | none => some .root
    | some p => some (.right p)

/-- `.root` has no parent inner vertex. -/
@[simp] theorem parentInner_root (l r : BinaryTree Unit) :
    parentInner (t := .node () l r) .root = none := rfl

/-- The parent of `.left .root` is `.root`. -/
@[simp] theorem parentInner_left_root (l₀ r₀ r : BinaryTree Unit) :
    parentInner (t := .node () (.node () l₀ r₀) r) (.left .root) = some .root := rfl

/-- The parent of `.right .root` is `.root`. -/
@[simp] theorem parentInner_right_root (l l₀ r₀ : BinaryTree Unit) :
    parentInner (t := .node () l (.node () l₀ r₀)) (.right .root) = some .root := rfl

/-- `parentInner` lifts along left subtree embedding. -/
theorem parentInner_left_of_some {l r : BinaryTree Unit} {i p : InnerVertex l}
    (hp : parentInner i = some p) :
    parentInner (t := .node () l r) (.left i) = some (.left p) := by
  simp [parentInner, hp]

/-- `parentInner` lifts along right subtree embedding. -/
theorem parentInner_right_of_some {l r : BinaryTree Unit} {i p : InnerVertex r}
    (hp : parentInner i = some p) :
    parentInner (t := .node () l r) (.right i) = some (.right p) := by
  simp [parentInner, hp]

/-- An inner vertex with `parentInner x = none` must be `.root`. -/
theorem innerVertex_eq_root_of_parentInner_none {l r : BinaryTree Unit}
    {x : InnerVertex (.node () l r)} (hx : parentInner x = none) : x = .root := by
  cases x with
  | root => rfl
  | left y => cases hp : parentInner y <;> simp [parentInner, hp] at hx
  | right y => cases hp : parentInner y <;> simp [parentInner, hp] at hx

/-- `child` commutes with left subtree embedding. -/
theorem child_left {l r : BinaryTree Unit} (i : InnerVertex l) (b : Bool) :
    child (t := .node () l r) (.left i) b = (child i b).map InnerVertex.left LeafVertex.left := by
  cases b <;> rfl

/-- `child` commutes with right subtree embedding. -/
theorem child_right {l r : BinaryTree Unit} (i : InnerVertex r) (b : Bool) :
    child (t := .node () l r) (.right i) b =
      (child i b).map InnerVertex.right LeafVertex.right := by
  cases b <;> rfl

/-- Parent-child relation: `parentInner i = some p` implies `leftChild p = Sum.inl i` or
`rightChild p = Sum.inl i`, matching `(p, b)` with `parentEdge (Sum.inl i)`. -/
theorem parentEdge_eq_parentInner {t : BinaryTree Unit} (i : InnerVertex t) :
    (parentInner i = none ↔ parentEdge (Sum.inl i) = none) ∧
      ∀ p : InnerVertex t, parentInner i = some p →
        ∃ b : Bool, parentEdge (Sum.inl i) = some (p, b) ∧ child p b = Sum.inl i := by
  induction t with
  | nil => exact nomatch i
  | node u l r ihl ihr =>
    cases u; cases i with
    | root => simp
    | left x =>
      rcases ihl x with ⟨hn, hs⟩
      simp only [parentInner, parentEdge]
      cases hp : parentInner x with
      | none =>
        rw [hn.1 hp]
        refine ⟨by simp, fun p heq ↦ ?_⟩
        injection heq with hp'; subst hp'
        cases l with
        | nil => exact nomatch x
        | node ul _ _ =>
          cases ul; cases innerVertex_eq_root_of_parentInner_none hp; exact ⟨false, rfl, rfl⟩
      | some px =>
        obtain ⟨b, hpe, hch⟩ := hs px hp
        rw [hpe]
        refine ⟨by simp, fun p heq ↦ ?_⟩
        injection heq with hp'; subst hp'
        exact ⟨b, rfl, by rw [child_left, hch]; rfl⟩
    | right x =>
      rcases ihr x with ⟨hn, hs⟩
      simp only [parentInner, parentEdge]
      cases hp : parentInner x with
      | none =>
        rw [hn.1 hp]
        refine ⟨by simp, fun p heq ↦ ?_⟩
        injection heq with hp'; subst hp'
        cases r with
        | nil => exact nomatch x
        | node ur _ _ =>
          cases ur; cases innerVertex_eq_root_of_parentInner_none hp; exact ⟨true, rfl, rfl⟩
      | some px =>
        obtain ⟨b, hpe, hch⟩ := hs px hp
        rw [hpe]
        refine ⟨by simp, fun p heq ↦ ?_⟩
        injection heq with hp'; subst hp'
        exact ⟨b, rfl, by rw [child_right, hch]; rfl⟩

/-- `parentInner i = none` iff `Sum.inl i = rootVertex t`. -/
theorem parentInner_eq_none_iff {t : BinaryTree Unit} (i : InnerVertex t) :
    parentInner i = none ↔ Sum.inl i = rootVertex t := by
  cases t with
  | nil => exact nomatch i
  | node u l r =>
    cases u; cases i with
    | root => simp
    | left x => simp [parentInner]; cases parentInner x <;> simp
    | right x => simp [parentInner]; cases parentInner x <;> simp

/-- If `child p b = Sum.inl c`, then `parentInner c = some p`. -/
theorem parentInner_child_eq_inl {t : BinaryTree Unit} {p c : InnerVertex t} {b : Bool}
    (h : child p b = Sum.inl c) : parentInner c = some p := by
  have hpe : parentEdge (Sum.inl c) = some (p, b) := by rw [← h, parentEdge_child]
  rcases parentEdge_eq_parentInner c with ⟨hn, hs⟩
  cases hc : parentInner c with
  | none => rw [hn.1 hc] at hpe; contradiction
  | some q =>
    obtain ⟨_, hpe', _⟩ := hs q hc
    rw [hpe] at hpe'
    injection hpe' with hpair
    exact congrArg some (congrArg Prod.fst hpair).symm

/-- `parentInner i = some p` iff `i` is a child of `p`. -/
theorem parentInner_eq_some_iff_child {t : BinaryTree Unit} (i p : InnerVertex t) :
    parentInner i = some p ↔ ∃ b : Bool, child p b = Sum.inl i :=
  ⟨fun h ↦ let ⟨b, _, hch⟩ := (parentEdge_eq_parentInner i).2 p h; ⟨b, hch⟩,
   fun ⟨_, hch⟩ ↦ parentInner_child_eq_inl hch⟩

/-- Combinatorial depth strictly increases from parent `p` to inner child `c`. -/
theorem innerDepth_lt_of_parentInner {t : BinaryTree Unit} {p c : InnerVertex t}
    (h : parentInner c = some p) : innerDepth p < innerDepth c := by
  obtain ⟨b, hch⟩ := (parentInner_eq_some_iff_child c p).1 h
  exact innerDepth_lt_of_child_eq_inl p b c hch

/-- Normalized unit vector `(x - y) / ‖x - y‖` in `ℝⁿ` (`0` when `x = y`). -/
noncomputable def unitDir (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖x - y‖⁻¹ • (x - y)

/-- Unfolding lemma for `unitDir`. -/
theorem unitDir_def (x y : EuclideanSpace ℝ (Fin n)) :
    unitDir x y = ‖x - y‖⁻¹ • (x - y) := rfl

/-- When `x ≠ y`, `‖unitDir x y‖ = 1`. -/
theorem norm_unitDir {x y : EuclideanSpace ℝ (Fin n)} (h : x ≠ y) :
    ‖unitDir x y‖ = 1 := by
  rw [unitDir_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h))

/-- For all `x, y`, `unitDir x y = -unitDir y x`. -/
theorem unitDir_swap (x y : EuclideanSpace ℝ (Fin n)) :
    unitDir x y = -unitDir y x := by
  rw [unitDir_def, unitDir_def, ← neg_sub x y, norm_neg, smul_neg, neg_neg]

/-- Left unit direction `u_i^L` pointing from `v_i^L` to `v_i`. -/
noncomputable def uLeft (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    EuclideanSpace ℝ (Fin n) :=
  unitDir (β i) (fullPos leaves β (leftChild i))

/-- Definitional unfolding of `uLeft`. -/
theorem uLeft_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    uLeft leaves β i = unitDir (β i) (fullPos leaves β (leftChild i)) := rfl

/-- Right unit direction `u_i^R` pointing from `v_i^R` to `v_i`. -/
noncomputable def uRight (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    EuclideanSpace ℝ (Fin n) :=
  unitDir (β i) (fullPos leaves β (rightChild i))

/-- Definitional unfolding of `uRight`. -/
theorem uRight_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    uRight leaves β i = unitDir (β i) (fullPos leaves β (rightChild i)) := rfl

/-- Parent unit direction `u_i^U` pointing from `v_i^U` to `v_i` for non-root `i`. -/
noncomputable def uUp (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    EuclideanSpace ℝ (Fin n) :=
  match parentInner i with
  | none => 0
  | some p => unitDir (β i) (β p)

/-- Definitional unfolding of `uUp`. -/
theorem uUp_def (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    uUp β i = match parentInner i with | none => 0 | some p => unitDir (β i) (β p) := rfl

/-- `uUp β .root` is `0`. -/
@[simp] theorem uUp_root (l r : BinaryTree Unit)
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) :
    uUp β .root = 0 := by simp [uUp_def]

/-- When `parentInner i = some p`, `uUp β i = unitDir (β i) (β p)`. -/
theorem uUp_eq_of_parentInner {β : InnerVertex t → EuclideanSpace ℝ (Fin n)}
    {i p : InnerVertex t} (hp : parentInner i = some p) :
    uUp β i = unitDir (β i) (β p) := by
  simp [uUp_def, hp]

/-- `uLeft` commutes with left subtree restriction. -/
@[simp] theorem uLeft_left {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (i : InnerVertex l) :
    uLeft leaves β (.left i) = uLeft (fun x ↦ leaves (.left x)) (fun x ↦ β (.left x)) i := by
  simp [uLeft_def, fullPos_left_map]

/-- `uRight` commutes with left subtree restriction. -/
@[simp] theorem uRight_left {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (i : InnerVertex l) :
    uRight leaves β (.left i) = uRight (fun x ↦ leaves (.left x)) (fun x ↦ β (.left x)) i := by
  simp [uRight_def, fullPos_left_map]

/-- `uLeft` commutes with right subtree restriction. -/
@[simp] theorem uLeft_right {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (i : InnerVertex r) :
    uLeft leaves β (.right i) = uLeft (fun x ↦ leaves (.right x)) (fun x ↦ β (.right x)) i := by
  simp [uLeft_def, fullPos_right_map]

/-- `uRight` commutes with right subtree restriction. -/
@[simp] theorem uRight_right {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) (i : InnerVertex r) :
    uRight leaves β (.right i) =
      uRight (fun x ↦ leaves (.right x)) (fun x ↦ β (.right x)) i := by
  simp [uRight_def, fullPos_right_map]

/-- If `i` is the left child of `p`, then `uUp β i = -uLeft leaves β p`. -/
theorem uUp_eq_neg_uLeft_of_leftChild {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex t → EuclideanSpace ℝ (Fin n)} {p i : InnerVertex t}
    (h : leftChild p = Sum.inl i) : uUp β i = -uLeft leaves β p := by
  rw [uUp_eq_of_parentInner (parentInner_child_eq_inl (b := false) h), uLeft_def, h, fullPos_inl,
    unitDir_swap]

/-- If `i` is the right child of `p`, then `uUp β i = -uRight leaves β p`. -/
theorem uUp_eq_neg_uRight_of_rightChild {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex t → EuclideanSpace ℝ (Fin n)} {p i : InnerVertex t}
    (h : rightChild p = Sum.inl i) : uUp β i = -uRight leaves β p := by
  rw [uUp_eq_of_parentInner (parentInner_child_eq_inl (b := true) h), uRight_def, h, fullPos_inl,
    unitDir_swap]

/-- Positive left edge length implies `‖uLeft leaves β i‖ = 1`. -/
theorem norm_uLeft {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex t → EuclideanSpace ℝ (Fin n)} {i : InnerVertex t}
    (h : 0 < edgeLen leaves β (i, false)) : ‖uLeft leaves β i‖ = 1 :=
  norm_unitDir (dist_pos.1 h)

/-- Positive right edge length implies `‖uRight leaves β i‖ = 1`. -/
theorem norm_uRight {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex t → EuclideanSpace ℝ (Fin n)} {i : InnerVertex t}
    (h : 0 < edgeLen leaves β (i, true)) : ‖uRight leaves β i‖ = 1 :=
  norm_unitDir (dist_pos.1 h)

/-- Positive parent edge length implies `‖uUp β i‖ = 1`. -/
theorem norm_uUp {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex t → EuclideanSpace ℝ (Fin n)} {i p : InnerVertex t} {b : Bool}
    (hch : child p b = Sum.inl i) (h : 0 < edgeLen leaves β (p, b)) :
    ‖uUp β i‖ = 1 := by
  rw [uUp_eq_of_parentInner (parentInner_child_eq_inl hch)]
  refine norm_unitDir (Ne.symm (dist_pos.1 ?_))
  simpa only [edgeLen_def, hch, fullPos_inl] using h

/-- Regularity criterion: `β ∈ Ω(H)` is regular if every edge has positive length `‖e_j‖ > 0`
and `u_i^L ≠ u_i^R` at every inner vertex `i`. -/
def IsRegular (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) : Prop :=
  β ∈ feasibleSet leaves ∧
    (∀ e : TreeEdge t, 0 < edgeLen leaves β e) ∧
    (∀ i : InnerVertex t, uLeft leaves β i ≠ uRight leaves β i)

/-- Definitional equality for `IsRegular`. -/
theorem isRegular_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    IsRegular leaves β = (β ∈ feasibleSet leaves ∧
      (∀ e : TreeEdge t, 0 < edgeLen leaves β e) ∧
      (∀ i : InnerVertex t, uLeft leaves β i ≠ uRight leaves β i)) := rfl

/-- Characterization of `IsRegular`. -/
@[simp, grind =] theorem isRegular_iff (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    IsRegular leaves β ↔ β ∈ feasibleSet leaves ∧
      (∀ e : TreeEdge t, 0 < edgeLen leaves β e) ∧
      (∀ i : InnerVertex t, uLeft leaves β i ≠ uRight leaves β i) := Iff.rfl

/-- A feasible configuration `β ∈ feasibleSet leaves` is singular if it is not regular
(some edge has zero length or `u_i^L = u_i^R` at some inner vertex). -/
def IsSingular (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) : Prop :=
  β ∈ feasibleSet leaves ∧ ¬ IsRegular leaves β

/-- Definitional equality for `IsSingular`. -/
theorem isSingular_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    IsSingular leaves β = (β ∈ feasibleSet leaves ∧ ¬ IsRegular leaves β) := rfl

/-- Characterization of `IsSingular`. -/
@[simp, grind =] theorem isSingular_iff (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    IsSingular leaves β ↔ β ∈ feasibleSet leaves ∧ ¬ IsRegular leaves β := Iff.rfl

/-- Under feasibility `β ∈ feasibleSet leaves`, `β` is singular iff it is not regular. -/
theorem isSingular_iff_not_isRegular {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex t → EuclideanSpace ℝ (Fin n)} (hβ : β ∈ feasibleSet leaves) :
    IsSingular leaves β ↔ ¬ IsRegular leaves β := by
  simp [hβ]

/-- Explicit characterization of singularity: a feasible configuration is singular iff some edge
has zero length or `u_i^L = u_i^R` at some inner vertex. -/
theorem isSingular_iff_exists (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    IsSingular leaves β ↔
      β ∈ feasibleSet leaves ∧
        ((∃ e : TreeEdge t, edgeLen leaves β e = 0) ∨
          ∃ i : InnerVertex t, uLeft leaves β i = uRight leaves β i) := by
  rw [isSingular_iff, isRegular_iff]
  constructor
  · rintro ⟨hβ, hnot⟩
    refine ⟨hβ, ?_⟩
    push Not at hnot
    by_cases hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e
    · right
      exact hnot hβ hpos
    · left
      push Not at hpos
      rcases hpos with ⟨e, he⟩
      exact ⟨e, le_antisymm he (edgeLen_nonneg leaves β e)⟩
  · rintro ⟨hβ, hsing⟩
    refine ⟨hβ, fun ⟨_, hpos, hdir⟩ ↦ ?_⟩
    rcases hsing with ⟨e, he⟩ | ⟨i, hi⟩
    · exact (hpos e).ne' he
    · exact hdir i hi

/-- A point `β` is a global length minimizer on `Ω(H)` if `β ∈ Ω(H)` and
`totalLen leaves β ≤ totalLen leaves β'` for all `β' ∈ Ω(H)`. -/
def IsLengthMinimizer (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) : Prop :=
  β ∈ feasibleSet leaves ∧ ∀ β' ∈ feasibleSet leaves, totalLen leaves β ≤ totalLen leaves β'

/-- Definitional equality for `IsLengthMinimizer`. -/
theorem isLengthMinimizer_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    IsLengthMinimizer leaves β =
      (β ∈ feasibleSet leaves ∧ ∀ β' ∈ feasibleSet leaves,
        totalLen leaves β ≤ totalLen leaves β') := rfl

/-- Characterization of `IsLengthMinimizer`. -/
@[simp, grind =] theorem isLengthMinimizer_iff (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    IsLengthMinimizer leaves β ↔
      β ∈ feasibleSet leaves ∧ ∀ β' ∈ feasibleSet leaves,
        totalLen leaves β ≤ totalLen leaves β' := Iff.rfl

end FeasibleSet

end Papers.arxiv_2408_11385
