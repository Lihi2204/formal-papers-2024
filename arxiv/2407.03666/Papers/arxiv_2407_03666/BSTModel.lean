module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, "Greedy BST on Permutation
   Initial Tree", arXiv:2407.03666, https://arxiv.org/abs/2407.03666. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SearchTree.Basic
public import CslibFrontier.DataStructure.SplayTree.AccessLemma
public import Papers.arxiv_2407_03666.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Tauto

/-!
# Binary Search Tree Execution Model, Conjectures, and Reconfiguration Algebra

This module formalizes the standard binary search tree (BST) reconfiguration model of Demaine,
Harmon, Iacono, Kane, and Pătraşcu (SODA 2009) on Mathlib's `BinaryTree` with the strict BST
invariant `Cslib.DataStructure.SearchTree.Ordered`, together with Definition 1 (dynamically
optimal BST), Conjecture 1 (`con:dynamic`, Sleator–Tarjan Dynamic Optimality Conjecture using
`Cslib.DataStructure.SplayTree.splaySeqTime`), and Conjecture 2 (`con:preorder`, the Preorder
Traversal Conjecture) from Akash Pareek, *"Greedy BST on Permutation Initial Tree"*
(`arXiv:2407.03666`).

## Main definitions

- `IsUpwardClosed`, `IsRootConnected`: upward-closed / root-connected subsets of a `BinaryTree`.
- `hangingSubtrees`: the left-to-right list of maximal untouched subtrees below a touched subset.
- `BSTReconfig`, `BSTStep`: single-step BST subtree reconfiguration preserving untouched subtrees.
- `BSTExecution`, `optBSTCost`: offline BST executions and optimal BST cost `OPT(S)`
  (`main.tex:670–679`).
- `OnlineBSTAlg`, `OnlineGeomAlg`: online BST algorithms and online geometric arborally satisfied
  set algorithms (`lem:bsttogeometry`, `main.tex:795–798`).
- `IsDynamicallyOptimal`, `DynamicOptimalityConjecture`, `SatisfiesTraversalConjecture`:
  Definition 1, Conjecture 1 (`con:dynamic`), and Conjecture 2 (`con:preorder`)
  (`main.tex:672–679, 715–716`).

## Main results

- `BSTReconfig.refl`, `BSTReconfig.symm`, `BSTReconfig.trans`, `BSTReconfig.node`,
  `BSTReconfig.of_all_touched`: compositional algebra for BST reconfigurations.
- `plugGaps` & `BSTReconfig.plugGaps`: lifting a reconfiguration on an upper block tree to the
  full assembled BST with untouched child block subtrees plugged into its gaps.
- `optBSTCost_le_cost`, `length_le_optBSTCost`: basic properties of offline optimal BST cost.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

section Reconfiguration

variable {α : Type*} [LinearOrder α]

/-- `IsUpwardClosed t U` states that whenever `U` meets a subtree of `t`, it contains that
subtree's root. -/
@[expose]
public def IsUpwardClosed : BinaryTree α → Finset α → Prop
  | .nil, _ => True
  | .node a l r, U =>
      ((∃ x ∈ elements (.node a l r), x ∈ U) → a ∈ U) ∧
        IsUpwardClosed l U ∧ IsUpwardClosed r U

/-- `IsRootConnected t U` states that `U` is a subset of `elements t` forming a root-connected
(possibly empty) top subtree of `t`. -/
@[expose]
public def IsRootConnected (t : BinaryTree α) (U : Finset α) : Prop :=
  U ⊆ elements t ∧ IsUpwardClosed t U

/-- The left-to-right list of maximal untouched subtrees of `t` disjoint from `U`. -/
@[expose]
public def hangingSubtrees : BinaryTree α → Finset α → List (BinaryTree α)
  | .nil, _ => []
  | .node a l r, U =>
      if a ∈ U then hangingSubtrees l U ++ hangingSubtrees r U
      else [.node a l r]

/-- `hangingSubtrees` on an empty tree is empty. -/
@[simp]
public theorem hangingSubtrees_nil (U : Finset α) : hangingSubtrees (.nil : BinaryTree α) U = [] :=
  rfl

/-- `hangingSubtrees` on a node splits on whether the root lies in `U`. -/
public theorem hangingSubtrees_node (a : α) (l r : BinaryTree α) (U : Finset α) :
    hangingSubtrees (.node a l r) U =
      if a ∈ U then hangingSubtrees l U ++ hangingSubtrees r U else [.node a l r] := rfl

/-- Every tree is upward-closed with respect to the empty set. -/
public theorem isUpwardClosed_empty (t : BinaryTree α) : IsUpwardClosed t ∅ := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr => exact ⟨fun ⟨_, _, h⟩ => absurd h (Finset.notMem_empty _), ihl, ihr⟩

/-- Every tree is upward-closed with respect to any superset of its elements. -/
public theorem isUpwardClosed_of_elements_subset {t : BinaryTree α} {U : Finset α}
    (h : elements t ⊆ U) : IsUpwardClosed t U := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    refine ⟨fun _ => h (mem_elements_node.mpr (Or.inl rfl)),
      ihl (fun x hx => h (mem_elements_node.mpr (Or.inr (Or.inl hx)))),
      ihr (fun x hx => h (mem_elements_node.mpr (Or.inr (Or.inr hx))))⟩

/-- Upward closure is preserved by union. -/
public theorem isUpwardClosed_union {t : BinaryTree α} {U₁ U₂ : Finset α}
    (h₁ : IsUpwardClosed t U₁) (h₂ : IsUpwardClosed t U₂) :
    IsUpwardClosed t (U₁ ∪ U₂) := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    refine ⟨?_, ihl h₁.2.1 h₂.2.1, ihr h₁.2.2 h₂.2.2⟩
    rintro ⟨x, hx, hxU⟩
    rcases Finset.mem_union.mp hxU with hx1 | hx2
    · exact Finset.mem_union_left _ (h₁.1 ⟨x, hx, hx1⟩)
    · exact Finset.mem_union_right _ (h₂.1 ⟨x, hx, hx2⟩)

/-- If `U₁` is disjoint from `elements t`, `IsUpwardClosed t (U₁ ∪ U₂) ↔ IsUpwardClosed t U₂`. -/
private theorem isUpwardClosed_union_of_disjoint {t : BinaryTree α} {U₁ U₂ : Finset α}
    (hdisj : Disjoint (elements t) U₁) :
    IsUpwardClosed t (U₁ ∪ U₂) ↔ IsUpwardClosed t U₂ := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    have ha : a ∉ U₁ := Finset.disjoint_left.mp hdisj (mem_elements_node.mpr (Or.inl rfl))
    have hl : Disjoint (elements l) U₁ :=
      Finset.disjoint_left.mpr fun x hx =>
        Finset.disjoint_left.mp hdisj (mem_elements_node.mpr (Or.inr (Or.inl hx)))
    have hr : Disjoint (elements r) U₁ :=
      Finset.disjoint_left.mpr fun x hx =>
        Finset.disjoint_left.mp hdisj (mem_elements_node.mpr (Or.inr (Or.inr hx)))
    simp only [IsUpwardClosed, ihl hl, ihr hr, Finset.mem_union, ha, false_or]
    constructor
    · rintro ⟨hroot, h1, h2⟩
      exact ⟨fun ⟨x, hx, hx2⟩ => hroot ⟨x, hx, Or.inr hx2⟩, h1, h2⟩
    · rintro ⟨hroot, h1, h2⟩
      refine ⟨fun ⟨x, hx, hx12⟩ => ?_, h1, h2⟩
      rcases hx12 with hx1 | hx2
      · exact absurd hx1 (Finset.disjoint_left.mp hdisj hx)
      · exact hroot ⟨x, hx, hx2⟩

/-- If `U₁` is disjoint from `elements t`, `hangingSubtrees t (U₁ ∪ U₂) = hangingSubtrees t U₂`. -/
private theorem hangingSubtrees_union_of_disjoint {t : BinaryTree α} {U₁ U₂ : Finset α}
    (hdisj : Disjoint (elements t) U₁) :
    hangingSubtrees t (U₁ ∪ U₂) = hangingSubtrees t U₂ := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    have ha : a ∉ U₁ := Finset.disjoint_left.mp hdisj (mem_elements_node.mpr (Or.inl rfl))
    have hl : Disjoint (elements l) U₁ :=
      Finset.disjoint_left.mpr fun x hx =>
        Finset.disjoint_left.mp hdisj (mem_elements_node.mpr (Or.inr (Or.inl hx)))
    have hr : Disjoint (elements r) U₁ :=
      Finset.disjoint_left.mpr fun x hx =>
        Finset.disjoint_left.mp hdisj (mem_elements_node.mpr (Or.inr (Or.inr hx)))
    simp only [hangingSubtrees, Finset.mem_union, ha, false_or, ihl hl, ihr hr]

/-- Key composition law for `hangingSubtrees`: when `IsUpwardClosed t U₁`, taking hanging
subtrees below `U₁ ∪ U₂` equals taking hanging subtrees below `U₂` of each hanging subtree below
`U₁`. -/
public theorem hangingSubtrees_union {t : BinaryTree α} {U₁ U₂ : Finset α}
    (h₁ : IsUpwardClosed t U₁) :
    hangingSubtrees t (U₁ ∪ U₂) =
      (hangingSubtrees t U₁).flatMap (fun h => hangingSubtrees h U₂) := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    by_cases ha : a ∈ U₁
    · simp only [hangingSubtrees, Finset.mem_union, ha, true_or, ↓reduceIte, List.flatMap_append,
        ihl h₁.2.1, ihr h₁.2.2]
    · have hdisj : Disjoint (elements (.node a l r)) U₁ :=
        Finset.disjoint_left.mpr fun x hx hx1 => ha (h₁.1 ⟨x, hx, hx1⟩)
      simp only [hangingSubtrees, ha, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hangingSubtrees_union_of_disjoint hdisj

/-- Upward closure for `U₁ ∪ U₂` given upward closure for `U₁` reduces to upward closure for `U₂`
on each hanging subtree below `U₁`. -/
public theorem isUpwardClosed_union_iff_hanging {t : BinaryTree α} {U₁ U₂ : Finset α}
    (h₁ : IsUpwardClosed t U₁) :
    IsUpwardClosed t (U₁ ∪ U₂) ↔ ∀ h ∈ hangingSubtrees t U₁, IsUpwardClosed h U₂ := by
  induction t with
  | nil => simp [IsUpwardClosed, hangingSubtrees]
  | node a l r ihl ihr =>
    by_cases ha : a ∈ U₁
    · simp only [IsUpwardClosed, hangingSubtrees, Finset.mem_union, ha, true_or, ↓reduceIte,
        implies_true, true_and, List.mem_append, ihl h₁.2.1, ihr h₁.2.2]
      constructor
      · rintro ⟨hl, hr⟩ h (hhl | hhr)
        · exact hl h hhl
        · exact hr h hhr
      · intro hall
        exact ⟨fun h hh => hall h (Or.inl hh), fun h hh => hall h (Or.inr hh)⟩
    · have hdisj : Disjoint (elements (.node a l r)) U₁ :=
        Finset.disjoint_left.mpr fun x hx hx1 => ha (h₁.1 ⟨x, hx, hx1⟩)
      simp only [hangingSubtrees, ha, ↓reduceIte, List.mem_singleton, forall_eq]
      exact isUpwardClosed_union_of_disjoint hdisj

/-- When `U` contains every element of `t`, there are no hanging subtrees. -/
public theorem hangingSubtrees_eq_nil_of_subset {t : BinaryTree α} {U : Finset α}
    (h : elements t ⊆ U) : hangingSubtrees t U = [] := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    have ha : a ∈ U := h (mem_elements_node.mpr (Or.inl rfl))
    simp only [hangingSubtrees, ha, ↓reduceIte,
      ihl (fun x hx => h (mem_elements_node.mpr (Or.inr (Or.inl hx)))),
      ihr (fun x hx => h (mem_elements_node.mpr (Or.inr (Or.inr hx)))), List.append_nil]

/-- A valid single-step BST reconfiguration touching a root-connected subset `U`: transforms an
ordered BST `t` into an ordered BST `t'` on the same element set while leaving all untouched
hanging subtrees identical. -/
public structure BSTReconfig (t t' : BinaryTree α) (U : Finset α) : Prop where
  /-- The initial tree is an ordered BST. -/
  ordered_src : Ordered t
  /-- The resulting tree is an ordered BST. -/
  ordered_dst : Ordered t'
  /-- The element set is preserved. -/
  elements_eq : elements t = elements t'
  /-- `U` is root-connected in `t`. -/
  rootConnected_src : IsRootConnected t U
  /-- `U` is root-connected in `t'`. -/
  rootConnected_dst : IsRootConnected t' U
  /-- The untouched hanging subtrees are unchanged. -/
  hanging_eq : hangingSubtrees t U = hangingSubtrees t' U

/-- Reflexivity of `BSTReconfig` on any root-connected subset. -/
public theorem BSTReconfig.refl {t : BinaryTree α} {U : Finset α} (ht : Ordered t)
    (hU : IsRootConnected t U) : BSTReconfig t t U :=
  ⟨ht, ht, rfl, hU, hU, rfl⟩

/-- Symmetry of `BSTReconfig`. -/
public theorem BSTReconfig.symm {t t' : BinaryTree α} {U : Finset α}
    (h : BSTReconfig t t' U) : BSTReconfig t' t U :=
  ⟨h.ordered_dst, h.ordered_src, h.elements_eq.symm, h.rootConnected_dst, h.rootConnected_src,
    h.hanging_eq.symm⟩

/-- Touching all elements of an ordered BST allows arbitrary reconfiguration into any ordered BST
on the same element set. -/
public theorem BSTReconfig.of_all_touched {t t' : BinaryTree α} (ht : Ordered t)
    (ht' : Ordered t') (heq : elements t = elements t') :
    BSTReconfig t t' (elements t) := by
  refine ⟨ht, ht', heq, ⟨Finset.Subset.rfl, isUpwardClosed_of_elements_subset Finset.Subset.rfl⟩,
    ⟨heq.subset, isUpwardClosed_of_elements_subset heq.symm.subset⟩, ?_⟩
  rw [hangingSubtrees_eq_nil_of_subset Finset.Subset.rfl,
    hangingSubtrees_eq_nil_of_subset heq.symm.subset]

/-- **Transitivity of `BSTReconfig`**: composing two consecutive reconfigurations touching `U₁`
and `U₂` yields a single reconfiguration touching `U₁ ∪ U₂`. -/
public theorem BSTReconfig.trans {t₁ t₂ t₃ : BinaryTree α} {U₁ U₂ : Finset α}
    (h₁ : BSTReconfig t₁ t₂ U₁) (h₂ : BSTReconfig t₂ t₃ U₂) :
    BSTReconfig t₁ t₃ (U₁ ∪ U₂) := by
  have hsub₁ : U₁ ∪ U₂ ⊆ elements t₁ :=
    Finset.union_subset h₁.rootConnected_src.1 (h₁.elements_eq.symm ▸ h₂.rootConnected_src.1)
  have hsub₃ : U₁ ∪ U₂ ⊆ elements t₃ :=
    Finset.union_subset (h₂.elements_eq ▸ h₁.rootConnected_dst.1) h₂.rootConnected_dst.1
  have hup₂ : IsUpwardClosed t₂ (U₁ ∪ U₂) :=
    isUpwardClosed_union h₁.rootConnected_dst.2 h₂.rootConnected_src.2
  have hup₁ : IsUpwardClosed t₁ (U₁ ∪ U₂) := by
    rw [isUpwardClosed_union_iff_hanging h₁.rootConnected_src.2, h₁.hanging_eq,
      ← isUpwardClosed_union_iff_hanging h₁.rootConnected_dst.2]
    exact hup₂
  have hup₃ : IsUpwardClosed t₃ (U₁ ∪ U₂) := by
    rw [Finset.union_comm, isUpwardClosed_union_iff_hanging h₂.rootConnected_dst.2,
      ← h₂.hanging_eq, ← isUpwardClosed_union_iff_hanging h₂.rootConnected_src.2, Finset.union_comm]
    exact hup₂
  have hhang : hangingSubtrees t₁ (U₁ ∪ U₂) = hangingSubtrees t₃ (U₁ ∪ U₂) := by
    calc
      hangingSubtrees t₁ (U₁ ∪ U₂)
          = (hangingSubtrees t₁ U₁).flatMap (fun h => hangingSubtrees h U₂) :=
            hangingSubtrees_union h₁.rootConnected_src.2
      _ = (hangingSubtrees t₂ U₁).flatMap (fun h => hangingSubtrees h U₂) := by rw [h₁.hanging_eq]
      _ = hangingSubtrees t₂ (U₁ ∪ U₂) := (hangingSubtrees_union h₁.rootConnected_dst.2).symm
      _ = hangingSubtrees t₂ (U₂ ∪ U₁) := by rw [Finset.union_comm]
      _ = (hangingSubtrees t₂ U₂).flatMap (fun h => hangingSubtrees h U₁) :=
            hangingSubtrees_union h₂.rootConnected_src.2
      _ = (hangingSubtrees t₃ U₂).flatMap (fun h => hangingSubtrees h U₁) := by rw [h₂.hanging_eq]
      _ = hangingSubtrees t₃ (U₂ ∪ U₁) := (hangingSubtrees_union h₂.rootConnected_dst.2).symm
      _ = hangingSubtrees t₃ (U₁ ∪ U₂) := by rw [Finset.union_comm]
  exact ⟨h₁.ordered_src, h₂.ordered_dst, h₁.elements_eq.trans h₂.elements_eq,
    ⟨hsub₁, hup₁⟩, ⟨hsub₃, hup₃⟩, hhang⟩

/-- Lifting reconfigurations of left and right children into a node `.node a l r`. -/
public theorem BSTReconfig.node {a : α} {l l' r r' : BinaryTree α} {Ul Ur : Finset α}
    (hl : BSTReconfig l l' Ul) (hr : BSTReconfig r r' Ur)
    (hla : ∀ x ∈ elements l, x < a) (har : ∀ x ∈ elements r, a < x) :
    BSTReconfig (.node a l r) (.node a l' r') (insert a (Ul ∪ Ur)) := by
  have hord : Ordered (.node a l r) := ⟨hl.ordered_src, hr.ordered_src, hla, har⟩
  have hord' : Ordered (.node a l' r') :=
    ⟨hl.ordered_dst, hr.ordered_dst, hl.elements_eq ▸ hla, hr.elements_eq ▸ har⟩
  have hel : elements (.node a l r) = elements (.node a l' r') := by
    ext x
    simp [mem_elements_node, hl.elements_eq, hr.elements_eq]
  have hdisj_l : Disjoint (elements l) (insert a Ur) := by
    rw [Finset.disjoint_left]
    intro x hxl hx
    rcases Finset.mem_insert.mp hx with rfl | hxr
    · exact lt_irrefl _ (hla x hxl)
    · exact lt_asymm (hla x hxl) (har x (hr.rootConnected_src.1 hxr))
  have hdisj_r : Disjoint (elements r) (insert a Ul) := by
    rw [Finset.disjoint_left]
    intro x hxr hx
    rcases Finset.mem_insert.mp hx with rfl | hxl
    · exact lt_irrefl _ (har x hxr)
    · exact lt_asymm (hla x (hl.rootConnected_src.1 hxl)) (har x hxr)
  have hU_eq_l : insert a (Ul ∪ Ur) = insert a Ur ∪ Ul := by ext x; simp; tauto
  have hU_eq_r : insert a (Ul ∪ Ur) = insert a Ul ∪ Ur := by ext x; simp
  have hsub : insert a (Ul ∪ Ur) ⊆ elements (.node a l r) := by
    intro x hx
    rw [mem_elements_node]
    rcases Finset.mem_insert.mp hx with rfl | hlr
    · exact Or.inl rfl
    · rcases Finset.mem_union.mp hlr with h1 | h2
      · exact Or.inr (Or.inl (hl.rootConnected_src.1 h1))
      · exact Or.inr (Or.inr (hr.rootConnected_src.1 h2))
  have hup_src : IsUpwardClosed (.node a l r) (insert a (Ul ∪ Ur)) := by
    refine ⟨fun _ => Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [hU_eq_l, isUpwardClosed_union_of_disjoint hdisj_l]
      exact hl.rootConnected_src.2
    · rw [hU_eq_r, isUpwardClosed_union_of_disjoint hdisj_r]
      exact hr.rootConnected_src.2
  have hup_dst : IsUpwardClosed (.node a l' r') (insert a (Ul ∪ Ur)) := by
    refine ⟨fun _ => Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [hU_eq_l, isUpwardClosed_union_of_disjoint (hl.elements_eq ▸ hdisj_l)]
      exact hl.rootConnected_dst.2
    · rw [hU_eq_r, isUpwardClosed_union_of_disjoint (hr.elements_eq ▸ hdisj_r)]
      exact hr.rootConnected_dst.2
  have hhang : hangingSubtrees (.node a l r) (insert a (Ul ∪ Ur)) =
      hangingSubtrees (.node a l' r') (insert a (Ul ∪ Ur)) := by
    simp only [hangingSubtrees, Finset.mem_insert_self, ↓reduceIte]
    congr 1
    · rw [hU_eq_l, hangingSubtrees_union_of_disjoint hdisj_l,
        hangingSubtrees_union_of_disjoint (hl.elements_eq ▸ hdisj_l), hl.hanging_eq]
    · rw [hU_eq_r, hangingSubtrees_union_of_disjoint hdisj_r,
        hangingSubtrees_union_of_disjoint (hr.elements_eq ▸ hdisj_r), hr.hanging_eq]
  exact ⟨hord, hord', hel, ⟨hsub, hup_src⟩, ⟨hel ▸ hsub, hup_dst⟩, hhang⟩

/-- Expanding the touched set of a reconfiguration by adding root-connected untouched nodes. -/
public theorem BSTReconfig.weaken {t t' : BinaryTree α} {U V : Finset α}
    (h : BSTReconfig t t' U) (hUV : U ⊆ V) (hVt : IsRootConnected t V) :
    BSTReconfig t t' V := by
  have hV_eq : U ∪ V = V := Finset.union_eq_right.mpr hUV
  have hU_t : IsUpwardClosed t U := h.rootConnected_src.2
  have hU_t' : IsUpwardClosed t' U := h.rootConnected_dst.2
  have hVt' : IsUpwardClosed t' V := by
    rw [← hV_eq, isUpwardClosed_union_iff_hanging hU_t', ← h.hanging_eq,
      ← isUpwardClosed_union_iff_hanging hU_t, hV_eq]
    exact hVt.2
  have hhang : hangingSubtrees t V = hangingSubtrees t' V := by
    rw [← hV_eq, hangingSubtrees_union hU_t, h.hanging_eq, ← hangingSubtrees_union hU_t', hV_eq]
  exact ⟨h.ordered_src, h.ordered_dst, h.elements_eq, hVt, ⟨h.elements_eq ▸ hVt.1, hVt'⟩, hhang⟩

/-! ### Plugging child subtrees into the open-interval gaps of a top tree -/

/-- Strict interval membership `x ∈ (lo, hi)` where `none` denotes an unbounded endpoint. -/
@[expose]
public def InOpenInterval (lo hi : Option α) (x : α) : Prop :=
  (∀ a, lo = some a → a < x) ∧ (∀ b, hi = some b → x < b)

/-- Every key lies in the unbounded open interval `(none, none)`. -/
@[simp]
public theorem inOpenInterval_none_none (x : α) : InOpenInterval none none x :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- Plug child trees `gap lo hi` into every `.nil` leaf of a top tree `t`, tracking the tight
open-interval bounds `(lo, hi)` at each leaf. -/
@[expose]
public def plugGaps (gap : Option α → Option α → BinaryTree α)
    (lo hi : Option α) : BinaryTree α → BinaryTree α
  | .nil => gap lo hi
  | .node a l r => .node a (plugGaps gap lo (some a) l) (plugGaps gap (some a) hi r)

omit [LinearOrder α] in
/-- Plugging gaps into `.nil` returns `gap lo hi`. -/
@[simp]
public theorem plugGaps_nil (gap : Option α → Option α → BinaryTree α) (lo hi : Option α) :
    plugGaps gap lo hi .nil = gap lo hi := rfl

omit [LinearOrder α] in
/-- Plugging gaps into a node recurses on its left and right subtrees with tightened bounds. -/
@[simp]
public theorem plugGaps_node (gap : Option α → Option α → BinaryTree α) (lo hi : Option α)
    (a : α) (l r : BinaryTree α) :
    plugGaps gap lo hi (.node a l r) =
      .node a (plugGaps gap lo (some a) l) (plugGaps gap (some a) hi r) := rfl

/-- Every element of `plugGaps gap lo hi t` lies in `(lo, hi)` and `plugGaps gap lo hi t` is
`Ordered`, provided `t` and every plugged gap are `Ordered` within their open intervals. -/
public theorem ordered_and_inOpenInterval_plugGaps {gap : Option α → Option α → BinaryTree α}
    (hgap_ord : ∀ lo hi, Ordered (gap lo hi))
    (hgap_int : ∀ lo hi x, x ∈ elements (gap lo hi) → InOpenInterval lo hi x)
    {lo hi : Option α} {t : BinaryTree α} (ht : Ordered t)
    (ht_int : ∀ x ∈ elements t, InOpenInterval lo hi x) :
    Ordered (plugGaps gap lo hi t) ∧
      ∀ x ∈ elements (plugGaps gap lo hi t), InOpenInterval lo hi x := by
  induction t generalizing lo hi with
  | nil => exact ⟨hgap_ord lo hi, fun x hx => hgap_int lo hi x hx⟩
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    have ha_int : InOpenInterval lo hi a := ht_int a (mem_elements_node.mpr (Or.inl rfl))
    have hl_int : ∀ x ∈ elements l, InOpenInterval lo (some a) x := fun x hx =>
      ⟨(ht_int x (mem_elements_node.mpr (Or.inr (Or.inl hx)))).1,
        fun b hb => by cases hb; exact hla x hx⟩
    have hr_int : ∀ x ∈ elements r, InOpenInterval (some a) hi x := fun x hx =>
      ⟨fun c hc => by cases hc; exact har x hx,
        (ht_int x (mem_elements_node.mpr (Or.inr (Or.inr hx)))).2⟩
    obtain ⟨hpl_ord, hpl_int⟩ := ihl hl hl_int
    obtain ⟨hpr_ord, hpr_int⟩ := ihr hr hr_int
    refine ⟨⟨hpl_ord, hpr_ord, ?_, ?_⟩, ?_⟩
    · intro x hx
      exact (hpl_int x hx).2 a rfl
    · intro x hx
      exact (hpr_int x hx).1 a rfl
    · intro x hx
      simp only [plugGaps, mem_elements_node] at hx
      rcases hx with rfl | hxl | hxr
      · exact ha_int
      · exact ⟨(hpl_int x hxl).1, fun b hb => lt_trans ((hpl_int x hxl).2 a rfl) (ha_int.2 b hb)⟩
      · exact ⟨fun c hc => lt_trans (ha_int.1 c hc) ((hpr_int x hxr).1 a rfl), (hpr_int x hxr).2⟩

/-- Every element of `t` belongs to `plugGaps gap lo hi t`. -/
public theorem elements_subset_plugGaps (gap : Option α → Option α → BinaryTree α)
    (lo hi : Option α) (t : BinaryTree α) :
    elements t ⊆ elements (plugGaps gap lo hi t) := by
  induction t generalizing lo hi with
  | nil => exact Finset.empty_subset _
  | node a l r ihl ihr =>
    intro x hx
    simp only [plugGaps, mem_elements_node] at hx ⊢
    rcases hx with rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ihl lo (some a) h1))
    · exact Or.inr (Or.inr (ihr (some a) hi h2))

/-- In-order traversal of a `BinaryTree`. -/
@[expose]
public def inorderList : BinaryTree α → List α
  | .nil => []
  | .node a l r => inorderList l ++ a :: inorderList r

omit [LinearOrder α] in
/-- In-order traversal of `.nil` is empty. -/
@[simp]
public theorem inorderList_nil : inorderList (.nil : BinaryTree α) = [] := rfl

omit [LinearOrder α] in
/-- In-order traversal of a node concatenates left traversal, root, and right traversal. -/
@[simp]
public theorem inorderList_node (a : α) (l r : BinaryTree α) :
    inorderList (.node a l r) = inorderList l ++ a :: inorderList r := rfl

/-- Membership in `inorderList t` equals membership in `elements t`. -/
public theorem mem_inorderList_iff (t : BinaryTree α) (x : α) :
    x ∈ inorderList t ↔ x ∈ elements t := by
  induction t with
  | nil => simp [inorderList, elements]
  | node a l r ihl ihr =>
    simp [inorderList, mem_elements_node, ihl, ihr]
    tauto

/-- The in-order traversal of an `Ordered` BST is strictly increasing. -/
public theorem pairwise_lt_inorderList {t : BinaryTree α} (ht : Ordered t) :
    (inorderList t).Pairwise (· < ·) := by
  induction t with
  | nil => simp [inorderList]
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    rw [inorderList, List.pairwise_append]
    refine ⟨ihl hl, ?_, ?_⟩
    · rw [List.pairwise_cons]
      exact ⟨fun y hy => har y ((mem_inorderList_iff r y).mp hy), ihr hr⟩
    · intro x hx y hy
      have hxa : x < a := hla x ((mem_inorderList_iff l x).mp hx)
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact hxa
      · exact lt_trans hxa (har y ((mem_inorderList_iff r y).mp hyr))

/-- Two strictly increasing lists with the same membership are equal. -/
private theorem eq_of_pairwise_lt_mem_iff {L₁ L₂ : List α}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (List.mem_cons_self)) (by simp)
  | cons a as ih =>
    cases L₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self)) (by simp)
    | cons b bs =>
      obtain ⟨ha_lt, has⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        have ha2 : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb1 : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha2 with h | ha_bs
        · exact h
        · rcases List.mem_cons.mp hb1 with h | hb_as
          · exact h.symm
          · exact absurd (lt_trans (ha_lt b hb_as) (hb_lt a ha_bs)) (lt_irrefl a)
      subst hab
      congr 1
      apply ih has hbs
      intro x
      constructor
      · intro hx
        have hx2 : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem _ hx)
        rcases List.mem_cons.mp hx2 with rfl | hx_bs
        · exact absurd (ha_lt x hx) (lt_irrefl x)
        · exact hx_bs
      · intro hx
        have hx1 : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem _ hx)
        rcases List.mem_cons.mp hx1 with rfl | hx_as
        · exact absurd (hb_lt x hx) (lt_irrefl x)
        · exact hx_as

/-- The list of consecutive open intervals `(lo, a₁), (a₁, a₂), ..., (a_k, hi)` determined by a
list of separator keys. -/
@[expose]
public def consecutiveIntervals (lo hi : Option α) : List α → List (Option α × Option α)
  | [] => [(lo, hi)]
  | a :: rest => (lo, some a) :: consecutiveIntervals (some a) hi rest

omit [LinearOrder α] in
/-- `consecutiveIntervals` on an empty separator list is `[(lo, hi)]`. -/
@[simp]
public theorem consecutiveIntervals_nil (lo hi : Option α) :
    consecutiveIntervals lo hi [] = [(lo, hi)] := rfl

omit [LinearOrder α] in
/-- `consecutiveIntervals` splits at the head separator key. -/
@[simp]
public theorem consecutiveIntervals_cons (lo hi : Option α) (a : α) (rest : List α) :
    consecutiveIntervals lo hi (a :: rest) =
      (lo, some a) :: consecutiveIntervals (some a) hi rest := rfl

omit [LinearOrder α] in
/-- Splitting `consecutiveIntervals` across an appended list with separator `a`. -/
private theorem consecutiveIntervals_append (lo hi : Option α) (L₁ L₂ : List α) (a : α) :
    consecutiveIntervals lo hi (L₁ ++ a :: L₂) =
      consecutiveIntervals lo (some a) L₁ ++ consecutiveIntervals (some a) hi L₂ := by
  induction L₁ generalizing lo with
  | nil => rfl
  | cons b bs ih =>
    simp [consecutiveIntervals, ih (some b)]

/-- All open intervals of `.nil` leaves in `t` from left to right. -/
@[expose]
public def leafIntervals (lo hi : Option α) : BinaryTree α → List (Option α × Option α)
  | .nil => [(lo, hi)]
  | .node a l r => leafIntervals lo (some a) l ++ leafIntervals (some a) hi r

omit [LinearOrder α] in
/-- `leafIntervals` on `.nil` is the singleton interval `[(lo, hi)]`. -/
@[simp]
public theorem leafIntervals_nil (lo hi : Option α) :
    leafIntervals lo hi .nil = [(lo, hi)] := rfl

omit [LinearOrder α] in
/-- `leafIntervals` on a node concatenates the left and right leaf intervals. -/
@[simp]
public theorem leafIntervals_node (lo hi : Option α) (a : α) (l r : BinaryTree α) :
    leafIntervals lo hi (.node a l r) =
      leafIntervals lo (some a) l ++ leafIntervals (some a) hi r := rfl

omit [LinearOrder α] in
/-- `leafIntervals lo hi t` equals `consecutiveIntervals lo hi (inorderList t)`. -/
private theorem leafIntervals_eq_consecutiveIntervals (lo hi : Option α) (t : BinaryTree α) :
    leafIntervals lo hi t = consecutiveIntervals lo hi (inorderList t) := by
  induction t generalizing lo hi with
  | nil => rfl
  | node a l r ihl ihr =>
    rw [leafIntervals, inorderList, consecutiveIntervals_append, ihl, ihr]

/-- Membership in `elements (plugGaps gap lo hi t)` splits into `elements t` and the plugged gap
elements over `leafIntervals lo hi t`. -/
private theorem mem_elements_plugGaps_iff (gap : Option α → Option α → BinaryTree α)
    (lo hi : Option α) (t : BinaryTree α) (x : α) :
    x ∈ elements (plugGaps gap lo hi t) ↔
      x ∈ elements t ∨ ∃ p ∈ leafIntervals lo hi t, x ∈ elements (gap p.1 p.2) := by
  induction t generalizing lo hi with
  | nil => simp [plugGaps, leafIntervals, elements]
  | node a l r ihl ihr =>
    simp only [plugGaps, mem_elements_node, leafIntervals, List.mem_append, ihl, ihr]
    constructor
    · rintro (rfl | (h | ⟨p, hp, hxp⟩) | (h | ⟨p, hp, hxp⟩))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr ⟨p, Or.inl hp, hxp⟩
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr ⟨p, Or.inr hp, hxp⟩
    · rintro ((rfl | h | h) | ⟨p, hp | hp, hxp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr ⟨p, hp, hxp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨p, hp, hxp⟩))

/-- The boundary list of `(lo, hi, sub)` pairs obtained by cutting `t` at a root-connected subset
`U`: each entry is either an empty leaf `(lo, hi, .nil)` or a maximal untouched subtree
`(lo, hi, .node a l r)`. -/
@[expose]
public def borderList (lo hi : Option α) : BinaryTree α → Finset α →
    List (Option α × Option α × BinaryTree α)
  | .nil, _ => [(lo, hi, .nil)]
  | .node a l r, U =>
      if a ∈ U then borderList lo (some a) l U ++ borderList (some a) hi r U
      else [(lo, hi, .node a l r)]

/-- In-order traversal of the touched top subtree `U` of `t`. -/
private def topInorder : BinaryTree α → Finset α → List α
  | .nil, _ => []
  | .node a l r, U => if a ∈ U then topInorder l U ++ a :: topInorder r U else []

private theorem mem_topInorder_iff {t : BinaryTree α} {U : Finset α}
    (hup : IsUpwardClosed t U) (x : α) :
    x ∈ topInorder t U ↔ x ∈ elements t ∧ x ∈ U := by
  induction t with
  | nil => simp [topInorder, elements]
  | node a l r ihl ihr =>
    by_cases ha : a ∈ U
    · simp only [topInorder, ha, ↓reduceIte, List.mem_append, List.mem_cons, mem_elements_node,
        ihl hup.2.1, ihr hup.2.2]
      constructor
      · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inr (Or.inl h1), h2⟩
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr (Or.inr h1), h2⟩
      · rintro ⟨rfl | h1 | h1, h2⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · simp only [topInorder, ha, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro hx hxU
      exact ha (hup.1 ⟨x, hx, hxU⟩)

private theorem pairwise_lt_topInorder {t : BinaryTree α} {U : Finset α}
    (ht : Ordered t) (hup : IsUpwardClosed t U) :
    (topInorder t U).Pairwise (· < ·) := by
  induction t with
  | nil => simp [topInorder]
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    by_cases ha : a ∈ U
    · simp only [topInorder, ha, ↓reduceIte, List.pairwise_append, List.pairwise_cons]
      refine ⟨ihl hl hup.2.1, ⟨fun y hy => har y ((mem_topInorder_iff hup.2.2 y).mp hy).1,
        ihr hr hup.2.2⟩, ?_⟩
      intro x hx y hy
      have hxa : x < a := hla x ((mem_topInorder_iff hup.2.1 x).mp hx).1
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact hxa
      · exact lt_trans hxa (har y ((mem_topInorder_iff hup.2.2 y).mp hyr).1)
    · simp [topInorder, ha]

private theorem borderList_intervals_eq (lo hi : Option α) (t : BinaryTree α) (U : Finset α) :
    (borderList lo hi t U).map (fun e => (e.1, e.2.1)) =
      consecutiveIntervals lo hi (topInorder t U) := by
  induction t generalizing lo hi with
  | nil => rfl
  | node a l r ihl ihr =>
    by_cases ha : a ∈ U
    · simp only [borderList, topInorder, ha, ↓reduceIte, List.map_append,
        consecutiveIntervals_append, ihl, ihr]
    · simp [borderList, topInorder, ha]

private theorem borderList_filter_nonNil (lo hi : Option α) (t : BinaryTree α) (U : Finset α) :
    ((borderList lo hi t U).map fun e => e.2.2).filter (· ≠ .nil) = hangingSubtrees t U := by
  induction t generalizing lo hi with
  | nil => rfl
  | node a l r ihl ihr =>
    by_cases ha : a ∈ U
    · simp only [borderList, hangingSubtrees, ha, ↓reduceIte, List.map_append, List.filter_append,
        ihl, ihr]
    · simp [borderList, hangingSubtrees, ha]

private theorem borderList_sub_inInterval {lo hi : Option α} {t : BinaryTree α} {U : Finset α}
    (ht : Ordered t) (hint : ∀ x ∈ elements t, InOpenInterval lo hi x) :
    ∀ e ∈ borderList lo hi t U, ∀ x ∈ elements e.2.2, InOpenInterval e.1 e.2.1 x := by
  induction t generalizing lo hi with
  | nil =>
    intro e he x hx
    simp only [borderList, List.mem_singleton] at he
    subst he
    simp [elements] at hx
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    by_cases ha : a ∈ U
    · simp only [borderList, ha, ↓reduceIte, List.mem_append]
      rintro e (heL | heR)
      · exact ihl hl (fun x hx => ⟨(hint x (mem_elements_node.mpr (Or.inr (Or.inl hx)))).1,
          fun b hb => by cases hb; exact hla x hx⟩) e heL
      · exact ihr hr (fun x hx => ⟨fun c hc => by cases hc; exact har x hx,
          (hint x (mem_elements_node.mpr (Or.inr (Or.inr hx)))).2⟩) e heR
    · intro e he
      simp only [borderList, ha, ↓reduceIte, List.mem_singleton] at he
      subst he
      exact hint

/-- Two consecutive intervals of a strictly increasing list have disjoint element containment. -/
private theorem eq_of_same_intervals_and_filter {L₁ L₂ : List (Option α × Option α × BinaryTree α)}
    {lo hi : Option α} {ks : List α}
    (hks : ks.Pairwise (· < ·))
    (hint₁ : L₁.map (fun e => (e.1, e.2.1)) = consecutiveIntervals lo hi ks)
    (hint₂ : L₂.map (fun e => (e.1, e.2.1)) = consecutiveIntervals lo hi ks)
    (hsub₁ : ∀ e ∈ L₁, ∀ x ∈ elements e.2.2, InOpenInterval e.1 e.2.1 x)
    (hsub₂ : ∀ e ∈ L₂, ∀ x ∈ elements e.2.2, InOpenInterval e.1 e.2.1 x)
    (hfilt : (L₁.map fun e => e.2.2).filter (· ≠ .nil) =
      (L₂.map fun e => e.2.2).filter (· ≠ .nil)) :
    L₁ = L₂ := by
  -- Prove by induction on `ks` generalizing `lo`, `L₁`, `L₂`.
  have hmem_head : ∀ (a : α) (rest : List α) (L : List (Option α × Option α × BinaryTree α)),
      (a :: rest).Pairwise (· < ·) →
      L.map (fun e => (e.1, e.2.1)) = consecutiveIntervals (some a) hi rest →
      (∀ e ∈ L, ∀ x ∈ elements e.2.2, InOpenInterval e.1 e.2.1 x) →
      ∀ e ∈ L, ∀ x ∈ elements e.2.2, a < x := by
    intro a rest
    induction rest generalizing a with
    | nil =>
      intro L _ hmap hsub e he x hx
      cases L with
      | nil => simp [consecutiveIntervals] at hmap
      | cons e₀ rest' =>
        cases rest' with
        | cons _ _ => simp [consecutiveIntervals] at hmap
        | nil =>
          simp only [consecutiveIntervals, List.map_cons, List.map_nil, List.cons.injEq,
            and_true] at hmap
          simp only [List.mem_singleton] at he
          subst he
          have h1 := (hsub e List.mem_cons_self x hx).1
          have hfst : e.1 = some a := congrArg Prod.fst hmap
          exact h1 a hfst
    | cons b bs ih =>
      intro L hp hmap hsub e he x hx
      obtain ⟨ha_lt, hbs⟩ := List.pairwise_cons.mp hp
      have hab : a < b := ha_lt b List.mem_cons_self
      cases L with
      | nil => simp [consecutiveIntervals] at hmap
      | cons e₀ rest' =>
        simp only [consecutiveIntervals, List.map_cons, List.cons.injEq] at hmap
        rcases List.mem_cons.mp he with rfl | he'
        · exact (hsub e List.mem_cons_self x hx).1 a (congrArg Prod.fst hmap.1)
        · exact lt_trans hab (ih b rest' hbs hmap.2 (fun e' he'' =>
            hsub e' (List.mem_cons_of_mem _ he'')) e he' x hx)
  induction ks generalizing lo L₁ L₂ with
  | nil =>
    cases L₁ with
    | nil => simp [consecutiveIntervals] at hint₁
    | cons e₁ r₁ =>
      cases r₁ with
      | cons _ _ => simp [consecutiveIntervals] at hint₁
      | nil =>
        cases L₂ with
        | nil => simp [consecutiveIntervals] at hint₂
        | cons e₂ r₂ =>
          cases r₂ with
          | cons _ _ => simp [consecutiveIntervals] at hint₂
          | nil =>
            simp only [consecutiveIntervals, List.map_cons, List.map_nil, List.cons.injEq,
              and_true] at hint₁ hint₂
            have heq12 : (e₁.1, e₁.2.1) = (e₂.1, e₂.2.1) := hint₁.trans hint₂.symm
            have htree : e₁.2.2 = e₂.2.2 := by
              simp only [List.map_cons, List.map_nil] at hfilt
              cases ht1 : e₁.2.2 <;> cases ht2 : e₂.2.2 <;>
                simp_all [List.filter]
            rcases e₁ with ⟨a1, b1, c1⟩
            rcases e₂ with ⟨a2, b2, c2⟩
            simp only [Prod.mk.injEq] at heq12 htree
            rw [heq12.1, heq12.2, htree]
  | cons a rest ih =>
    cases L₁ with
    | nil => simp [consecutiveIntervals] at hint₁
    | cons e₁ r₁ =>
      cases L₂ with
      | nil => simp [consecutiveIntervals] at hint₂
      | cons e₂ r₂ =>
        simp only [consecutiveIntervals, List.map_cons, List.cons.injEq] at hint₁ hint₂
        have htail_gt₁ : ∀ e ∈ r₁, ∀ x ∈ elements e.2.2, a < x :=
          hmem_head a rest r₁ hks hint₁.2 (fun e he => hsub₁ e (List.mem_cons_of_mem _ he))
        have htail_gt₂ : ∀ e ∈ r₂, ∀ x ∈ elements e.2.2, a < x :=
          hmem_head a rest r₂ hks hint₂.2 (fun e he => hsub₂ e (List.mem_cons_of_mem _ he))
        have he1_lt : ∀ x ∈ elements e₁.2.2, x < a := fun x hx =>
          (hsub₁ e₁ List.mem_cons_self x hx).2 a (congrArg Prod.snd hint₁.1)
        have he2_lt : ∀ x ∈ elements e₂.2.2, x < a := fun x hx =>
          (hsub₂ e₂ List.mem_cons_self x hx).2 a (congrArg Prod.snd hint₂.1)
        have htree : e₁.2.2 = e₂.2.2 ∧
            (r₁.map fun e => e.2.2).filter (· ≠ .nil) =
            (r₂.map fun e => e.2.2).filter (· ≠ .nil) := by
          simp only [List.map_cons, List.filter_cons] at hfilt
          cases ht1 : e₁.2.2 with
          | nil =>
            cases ht2 : e₂.2.2 with
            | nil => simp_all
            | node v₂ l₂ r₂' =>
              simp only [ht1, ht2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                ↓reduceIte, reduceCtorEq, not_false_eq_true, decide_true] at hfilt
              have hmem_filt : BinaryTree.node v₂ l₂ r₂' ∈
                  (r₁.map fun e => e.2.2).filter (· ≠ .nil) := by rw [hfilt]; simp
              rcases List.mem_map.mp (List.mem_filter.mp hmem_filt).1 with ⟨e', he', htree'⟩
              have hv_lt : v₂ < a :=
                he2_lt v₂ (by rw [ht2]; exact mem_elements_node.mpr (Or.inl rfl))
              have hv_gt : a < v₂ := htail_gt₁ e' he' v₂
                (by rw [htree']; exact mem_elements_node.mpr (Or.inl rfl))
              exact absurd (lt_trans hv_lt hv_gt) (lt_irrefl v₂)
          | node v₁ l₁ r₁' =>
            cases ht2 : e₂.2.2 with
            | nil =>
              simp only [ht1, ht2, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte,
                not_true_eq_false, decide_false, Bool.false_eq_true] at hfilt
              have hmem_filt : BinaryTree.node v₁ l₁ r₁' ∈
                  (r₂.map fun e => e.2.2).filter (· ≠ .nil) := by rw [← hfilt]; simp
              rcases List.mem_map.mp (List.mem_filter.mp hmem_filt).1 with ⟨e', he', htree'⟩
              have hv_lt : v₁ < a :=
                he1_lt v₁ (by rw [ht1]; exact mem_elements_node.mpr (Or.inl rfl))
              have hv_gt : a < v₁ := htail_gt₂ e' he' v₁
                (by rw [htree']; exact mem_elements_node.mpr (Or.inl rfl))
              exact absurd (lt_trans hv_lt hv_gt) (lt_irrefl v₁)
            | node v₂ l₂ r₂' =>
              simp only [ht1, ht2, ne_eq, reduceCtorEq, not_false_eq_true, decide_true,
                ↓reduceIte, List.cons.injEq] at hfilt
              exact ⟨hfilt.1, hfilt.2⟩
        have he12 : e₁ = e₂ := by
          have heq := hint₁.1.trans hint₂.1.symm
          rcases e₁ with ⟨a1, b1, c1⟩
          rcases e₂ with ⟨a2, b2, c2⟩
          simp only [Prod.mk.injEq] at heq
          have hc : c1 = c2 := htree.1
          rw [heq.1, heq.2, hc]
        rw [he12]
        congr 1
        exact ih (List.pairwise_cons.mp hks).2 hint₁.2 hint₂.2
          (fun e he => hsub₁ e (List.mem_cons_of_mem _ he))
          (fun e he => hsub₂ e (List.mem_cons_of_mem _ he)) htree.2

private theorem hangingSubtrees_plugGaps_eq_flatMap (gap : Option α → Option α → BinaryTree α)
    (lo hi : Option α) (t : BinaryTree α) (U : Finset α)
    (hgap_disj : ∀ l h, Disjoint (elements (gap l h)) U) :
    hangingSubtrees (plugGaps gap lo hi t) U =
      (borderList lo hi t U).flatMap fun e =>
        match e.2.2 with
        | .nil => match gap e.1 e.2.1 with | .nil => [] | g => [g]
        | .node a l r => [plugGaps gap e.1 e.2.1 (.node a l r)] := by
  induction t generalizing lo hi with
  | nil =>
    simp only [plugGaps, borderList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases hg : gap lo hi with
    | nil => rfl
    | node a l r =>
      have ha : a ∉ U := Finset.disjoint_left.mp (hgap_disj lo hi)
        (by rw [hg]; exact mem_elements_node.mpr (Or.inl rfl))
      simp [hangingSubtrees, ha]
  | node a l r ihl ihr =>
    by_cases ha : a ∈ U
    · simp only [plugGaps, hangingSubtrees, borderList, ha, ↓reduceIte, List.flatMap_append,
        ihl, ihr]
    · simp [plugGaps, hangingSubtrees, borderList, ha]

private theorem isUpwardClosed_plugGaps (gap : Option α → Option α → BinaryTree α)
    (lo hi : Option α) {t : BinaryTree α} {U : Finset α}
    (hup : IsUpwardClosed t U)
    (hgap_disj : ∀ l h, Disjoint (elements (gap l h)) U) :
    IsUpwardClosed (plugGaps gap lo hi t) U := by
  have hdisj_up : ∀ (g : BinaryTree α), Disjoint (elements g) U → IsUpwardClosed g U := by
    intro g hg
    induction g with
    | nil => trivial
    | node a l r ihl ihr =>
      refine ⟨fun ⟨x, hx, hxU⟩ => absurd hxU (Finset.disjoint_left.mp hg hx),
        ihl (Finset.disjoint_left.mpr fun x hx =>
          Finset.disjoint_left.mp hg (mem_elements_node.mpr (Or.inr (Or.inl hx)))),
        ihr (Finset.disjoint_left.mpr fun x hx =>
          Finset.disjoint_left.mp hg (mem_elements_node.mpr (Or.inr (Or.inr hx))))⟩
  induction t generalizing lo hi with
  | nil => exact hdisj_up (gap lo hi) (hgap_disj lo hi)
  | node a l r ihl ihr =>
    refine ⟨?_, ihl lo (some a) hup.2.1, ihr (some a) hi hup.2.2⟩
    rintro ⟨x, hx, hxU⟩
    change x ∈ elements (plugGaps gap lo hi (.node a l r)) at hx
    rw [mem_elements_plugGaps_iff] at hx
    rcases hx with hxt | ⟨p, _, hxp⟩
    · exact hup.1 ⟨x, hxt, hxU⟩
    · exact absurd hxU (Finset.disjoint_left.mp (hgap_disj p.1 p.2) hxp)

/-- **Lifting Theorem (`BSTReconfig.liftPlugGaps`)**: any reconfiguration `BSTReconfig t₁ t₂ U` on
an upper block tree lifts identically through `plugGaps gap lo hi` to a reconfiguration on the full
assembled BST whenever every plugged gap is ordered inside its open interval and disjoint from
`U`. -/
public theorem BSTReconfig.liftPlugGaps {gap : Option α → Option α → BinaryTree α}
    (hgap_ord : ∀ lo hi, Ordered (gap lo hi))
    (hgap_int : ∀ lo hi x, x ∈ elements (gap lo hi) → InOpenInterval lo hi x)
    {lo hi : Option α} {t₁ t₂ : BinaryTree α} {U : Finset α}
    (hrec : BSTReconfig t₁ t₂ U)
    (ht₁_int : ∀ x ∈ elements t₁, InOpenInterval lo hi x)
    (hgap_disj : ∀ l h, Disjoint (elements (gap l h)) U) :
    BSTReconfig (plugGaps gap lo hi t₁) (plugGaps gap lo hi t₂) U := by
  have ht₂_int : ∀ x ∈ elements t₂, InOpenInterval lo hi x := hrec.elements_eq ▸ ht₁_int
  have hord₁ := (ordered_and_inOpenInterval_plugGaps hgap_ord hgap_int hrec.ordered_src ht₁_int).1
  have hord₂ := (ordered_and_inOpenInterval_plugGaps hgap_ord hgap_int hrec.ordered_dst ht₂_int).1
  have hinorder : inorderList t₁ = inorderList t₂ :=
    eq_of_pairwise_lt_mem_iff (pairwise_lt_inorderList hrec.ordered_src)
      (pairwise_lt_inorderList hrec.ordered_dst) (fun x => by
        rw [mem_inorderList_iff, mem_inorderList_iff, hrec.elements_eq])
  have hel : elements (plugGaps gap lo hi t₁) = elements (plugGaps gap lo hi t₂) := by
    ext x
    rw [mem_elements_plugGaps_iff, mem_elements_plugGaps_iff, hrec.elements_eq,
      leafIntervals_eq_consecutiveIntervals, leafIntervals_eq_consecutiveIntervals, hinorder]
  have htop : topInorder t₁ U = topInorder t₂ U :=
    eq_of_pairwise_lt_mem_iff (pairwise_lt_topInorder hrec.ordered_src hrec.rootConnected_src.2)
      (pairwise_lt_topInorder hrec.ordered_dst hrec.rootConnected_dst.2) (fun x => by
        rw [mem_topInorder_iff hrec.rootConnected_src.2,
          mem_topInorder_iff hrec.rootConnected_dst.2, hrec.elements_eq])
  have hborder : borderList lo hi t₁ U = borderList lo hi t₂ U := by
    apply eq_of_same_intervals_and_filter
      (pairwise_lt_topInorder hrec.ordered_src hrec.rootConnected_src.2)
      (borderList_intervals_eq lo hi t₁ U)
      (by rw [borderList_intervals_eq, htop])
      (borderList_sub_inInterval hrec.ordered_src ht₁_int)
      (borderList_sub_inInterval hrec.ordered_dst ht₂_int)
    rw [borderList_filter_nonNil, borderList_filter_nonNil, hrec.hanging_eq]
  have hhang : hangingSubtrees (plugGaps gap lo hi t₁) U =
      hangingSubtrees (plugGaps gap lo hi t₂) U := by
    rw [hangingSubtrees_plugGaps_eq_flatMap gap lo hi t₁ U hgap_disj,
      hangingSubtrees_plugGaps_eq_flatMap gap lo hi t₂ U hgap_disj, hborder]
  exact ⟨hord₁, hord₂, hel,
    ⟨hrec.rootConnected_src.1.trans (elements_subset_plugGaps gap lo hi t₁),
      isUpwardClosed_plugGaps gap lo hi hrec.rootConnected_src.2 hgap_disj⟩,
    ⟨hrec.rootConnected_dst.1.trans (elements_subset_plugGaps gap lo hi t₂),
      isUpwardClosed_plugGaps gap lo hi hrec.rootConnected_dst.2 hgap_disj⟩,
    hhang⟩

end Reconfiguration

section BSTModelAndConjectures

/-- A single BST search step serving key `s`: touches a root-connected subtree `U` containing `s`
and reconfigures `t` into `t'` (`main.tex:667, 793–798`). -/
@[expose]
public def BSTStep {α : Type*} [LinearOrder α] (t t' : BinaryTree α) (s : α) (U : Finset α) :
    Prop :=
  s ∈ U ∧ BSTReconfig t t' U

/-- An offline BST execution on keys `Fin n` serving a search sequence `S : Fin m → Fin n` from
initial BST `t₀`. -/
public structure BSTExecution {n m : ℕ} (t₀ : BinaryTree (Fin n)) (S : Fin m → Fin n) where
  /-- Sequence of BST states `trees 0 = t₀, trees 1, ..., trees m`. -/
  trees : Fin (m + 1) → BinaryTree (Fin n)
  /-- Touched root-connected key set at each step `i : Fin m`. -/
  touched : Fin m → Finset (Fin n)
  /-- Execution starts from `t₀`. -/
  init_eq : trees 0 = t₀
  /-- Every step is a valid BST search step serving `S i`. -/
  step_valid : ∀ i : Fin m, BSTStep (trees i.castSucc) (trees i.succ) (S i) (touched i)

/-- The total cost of a BST execution: the sum of touched subtree cardinalities across all
steps (`main.tex:670, 797`). -/
public def BSTExecution.cost {n m : ℕ} {t₀ : BinaryTree (Fin n)} {S : Fin m → Fin n}
    (exec : BSTExecution t₀ S) : ℕ :=
  ∑ i : Fin m, (exec.touched i).card

/-- Every valid BST execution serving a sequence of length `m` has cost at least `m`. -/
public theorem BSTExecution.length_le_cost {n m : ℕ} {t₀ : BinaryTree (Fin n)} {S : Fin m → Fin n}
    (exec : BSTExecution t₀ S) : m ≤ exec.cost := by
  rw [BSTExecution.cost]
  calc
    m = ∑ _ : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (exec.touched i).card := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Finset.one_le_card.mpr ⟨S i, (exec.step_valid i).1⟩

/-- Every valid initial BST on `Fin n` admits a trivial static execution touching all `n` keys at
every step, ensuring `optBSTCost` is inhabited on all intended domains. -/
public theorem exists_bstExecution_of_ordered {n m : ℕ} {t₀ : BinaryTree (Fin n)}
    (ht₀ : Ordered t₀) (he : elements t₀ = Finset.univ) (S : Fin m → Fin n) :
    Nonempty (BSTExecution t₀ S) := by
  refine ⟨⟨fun _ => t₀, fun _ => Finset.univ, rfl, fun i => ?_⟩⟩
  refine ⟨Finset.mem_univ (S i), ?_⟩
  rw [← he]
  exact BSTReconfig.of_all_touched ht₀ ht₀ rfl

/-- The offline optimal BST cost `OPT(t₀, S)` (`main.tex:670`): minimum total cost over all valid
BST executions starting from `t₀` serving `S`. -/
public noncomputable def optBSTCost {n m : ℕ} (t₀ : BinaryTree (Fin n)) (S : Fin m → Fin n) : ℕ :=
  sInf { c : ℕ | ∃ exec : BSTExecution t₀ S, exec.cost = c }

/-- `optBSTCost t₀ S` is at most the cost of any valid BST execution. -/
public theorem optBSTCost_le_cost {n m : ℕ} {t₀ : BinaryTree (Fin n)} {S : Fin m → Fin n}
    (exec : BSTExecution t₀ S) : optBSTCost t₀ S ≤ exec.cost :=
  Nat.sInf_le ⟨exec, rfl⟩

/-- `optBSTCost t₀ S` is at least `m` on any valid initial BST. -/
public theorem length_le_optBSTCost {n m : ℕ} {t₀ : BinaryTree (Fin n)}
    (ht₀ : Ordered t₀) (he : elements t₀ = Finset.univ) (S : Fin m → Fin n) :
    m ≤ optBSTCost t₀ S := by
  obtain ⟨exec₀⟩ := exists_bstExecution_of_ordered ht₀ he S
  obtain ⟨exec, hcost⟩ := Nat.sInf_mem (s := { c | ∃ e : BSTExecution t₀ S, e.cost = c })
    ⟨exec₀.cost, exec₀, rfl⟩
  rw [optBSTCost, ← hcost]
  exact exec.length_le_cost

/-- An online BST algorithm on `n` keys (`lem:bsttogeometry`, `main.tex:677, 795–798`): given a
current tree (and internal online state, or pure history of past searches), serves each incoming
search key `s` via a valid `BSTStep` without lookahead. -/
public structure OnlineBSTAlg (n : ℕ) where
  /-- Internal online state type. -/
  State : Type
  /-- Extract the current BST from the internal state. -/
  tree : State → BinaryTree (Fin n)
  /-- Initial state produced from an initial valid BST (or canonical initial tree). -/
  init : BinaryTree (Fin n) → State
  /-- The initial state represents the given initial tree when it is valid. -/
  tree_init : ∀ t₀, Ordered t₀ → elements t₀ = Finset.univ → tree (init t₀) = t₀
  /-- Online step function taking current state and next search key `s` to
  `(nextState, touched)`. -/
  step : State → Fin n → State × Finset (Fin n)
  /-- Invariant set of valid internal states preserved across online steps. -/
  Inv : Set State
  /-- Initial state satisfies `Inv` for every valid initial BST. -/
  inv_init : ∀ t₀, Ordered t₀ → elements t₀ = Finset.univ → init t₀ ∈ Inv
  /-- Every step preserves `Inv` and performs a valid `BSTStep`. -/
  step_valid : ∀ st s, st ∈ Inv →
    (step st s).1 ∈ Inv ∧ BSTStep (tree st) (tree (step st s).1) s (step st s).2

/-- Run an online BST algorithm for `k` steps of `S`, returning the state after step `k`. -/
public def OnlineBSTAlg.runState {n m : ℕ} (A : OnlineBSTAlg n) (t₀ : BinaryTree (Fin n))
    (S : Fin m → Fin n) : (k : ℕ) → k ≤ m → A.State
  | 0, _ => A.init t₀
  | k + 1, hk => (A.step (A.runState t₀ S k (Nat.le_of_succ_le hk)) (S ⟨k, hk⟩)).1

/-- Base equation for `OnlineBSTAlg.runState`. -/
@[simp]
public theorem OnlineBSTAlg.runState_zero {n m : ℕ} (A : OnlineBSTAlg n)
    (t₀ : BinaryTree (Fin n)) (S : Fin m → Fin n) (h0 : 0 ≤ m) :
    A.runState t₀ S 0 h0 = A.init t₀ := by rfl

/-- Step equation for `OnlineBSTAlg.runState`. -/
@[simp]
public theorem OnlineBSTAlg.runState_succ {n m : ℕ} (A : OnlineBSTAlg n)
    (t₀ : BinaryTree (Fin n)) (S : Fin m → Fin n) {k : ℕ} (hk : k + 1 ≤ m) :
    A.runState t₀ S (k + 1) hk =
      (A.step (A.runState t₀ S k (Nat.le_of_succ_le hk)) (S ⟨k, hk⟩)).1 := by rfl

/-- Total cost of an online BST algorithm `A` executing `S` from initial tree `t₀`. -/
public def OnlineBSTAlg.cost {n m : ℕ} (A : OnlineBSTAlg n) (t₀ : BinaryTree (Fin n))
    (S : Fin m → Fin n) : ℕ :=
  ∑ i : Fin m, (A.step (A.runState t₀ S i.val (Nat.le_of_lt i.isLt)) (S i)).2.card

/-- Sum formula for `OnlineBSTAlg.cost`. -/
public theorem OnlineBSTAlg.cost_eq_sum {n m : ℕ} (A : OnlineBSTAlg n) (t₀ : BinaryTree (Fin n))
    (S : Fin m → Fin n) :
    A.cost t₀ S =
      ∑ i : Fin m, (A.step (A.runState t₀ S i.val (Nat.le_of_lt i.isLt)) (S i)).2.card := by rfl

/-- Every run of an `OnlineBSTAlg` from a valid initial BST produces a valid `BSTExecution` with
identical cost. -/
public def OnlineBSTAlg.toExecution {n m : ℕ} (A : OnlineBSTAlg n) {t₀ : BinaryTree (Fin n)}
    (ht₀ : Ordered t₀) (he : elements t₀ = Finset.univ) (S : Fin m → Fin n) :
    BSTExecution t₀ S := by
  have hinv : ∀ k (hk : k ≤ m), A.runState t₀ S k hk ∈ A.Inv := by
    intro k
    induction k with
    | zero => intro _; exact A.inv_init t₀ ht₀ he
    | succ k ih =>
      intro hk
      exact (A.step_valid _ _ (ih (Nat.le_of_succ_le hk))).1
  exact
    { trees := fun k => A.tree (A.runState t₀ S k.val (Nat.le_of_lt_succ k.isLt))
      touched := fun i => (A.step (A.runState t₀ S i.val (Nat.le_of_lt i.isLt)) (S i)).2
      init_eq := A.tree_init t₀ ht₀ he
      step_valid := fun i => (A.step_valid _ _ (hinv i.val (Nat.le_of_lt i.isLt))).2 }

/-- The execution extracted from an `OnlineBSTAlg` has the same cost. -/
public theorem OnlineBSTAlg.toExecution_cost {n m : ℕ} (A : OnlineBSTAlg n)
    {t₀ : BinaryTree (Fin n)} (ht₀ : Ordered t₀) (he : elements t₀ = Finset.univ)
    (S : Fin m → Fin n) :
    (A.toExecution ht₀ he S).cost = A.cost t₀ S := by rfl

/-- An online geometric arborally satisfied set algorithm on `n` keys (`lem:bsttogeometry`,
`main.tex:795–798`): given the history of searches `[s_1, ..., s_i]` (strictly online, with zero
lookahead), outputs the set of keys `row [s_1, ..., s_i]` placed on horizontal line `y = i`,
containing `s_i`, such that the resulting point set over times `1, ..., m` is arborally
satisfied. -/
public structure OnlineGeomAlg (n : ℕ) where
  /-- Online row output given the nonempty prefix of searches (in chronological order). -/
  row : List (Fin n) → Fin n → Finset (Fin n)
  /-- The searched key `s` is always included in its row. -/
  mem_row : ∀ hist s, s ∈ row hist s
  /-- For every search sequence `S : Fin m → Fin n`, the union of rows `{(x, i + 1) | x ∈ row}`
  is arborally satisfied. -/
  arborallySatisfied : ∀ {m : ℕ} (S : Fin m → Fin n),
    IsArborallySatisfied
      (Finset.univ.biUnion fun i : Fin m =>
        (row ((List.ofFn S).take i.val) (S i)).image fun x => ⟨x, (i.val : ℤ) + 1⟩)

/-- The geometric point set produced by an `OnlineGeomAlg` on `S`. -/
public def OnlineGeomAlg.points {n m : ℕ} (A : OnlineGeomAlg n) (S : Fin m → Fin n) :
    Finset (GridPoint (Fin n)) :=
  Finset.univ.biUnion fun i : Fin m =>
    (A.row ((List.ofFn S).take i.val) (S i)).image fun x => ⟨x, (i.val : ℤ) + 1⟩

/-- The cost of an `OnlineGeomAlg` on `S`: total number of points placed across all rows (equal
to `m` plus the number of extra points added, `main.tex:797`). -/
public def OnlineGeomAlg.cost {n m : ℕ} (A : OnlineGeomAlg n) (S : Fin m → Fin n) : ℕ :=
  ∑ i : Fin m, (A.row ((List.ofFn S).take i.val) (S i)).card

/-- Sum formula for `OnlineGeomAlg.cost`. -/
public theorem OnlineGeomAlg.cost_eq_sum {n m : ℕ} (A : OnlineGeomAlg n) (S : Fin m → Fin n) :
    A.cost S = ∑ i : Fin m, (A.row ((List.ofFn S).take i.val) (S i)).card := by rfl

/-- The cost of an `OnlineGeomAlg` on `S : Fin m → Fin n` is at least `m`. -/
public theorem OnlineGeomAlg.length_le_cost {n m : ℕ} (A : OnlineGeomAlg n) (S : Fin m → Fin n) :
    m ≤ A.cost S := by
  rw [OnlineGeomAlg.cost_eq_sum]
  calc
    m = ∑ _ : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (A.row ((List.ofFn S).take i.val) (S i)).card :=
      Finset.sum_le_sum fun i _ => Finset.one_le_card.mpr ⟨S i, A.mem_row _ _⟩

/-- **Definition 1 (`main.tex:677–679`)**: a family of online BST algorithms `A` is dynamically
optimal if there exists a constant `C` such that for every `n`, valid initial BST `t₀`, and
search sequence `S`, `Cost_A(t₀, S) ≤ C * OPT(t₀, S)`. -/
public def IsDynamicallyOptimal (A : ∀ n : ℕ, OnlineBSTAlg n) : Prop :=
  ∃ C : ℕ, ∀ (n m : ℕ) (t₀ : BinaryTree (Fin n)),
    Ordered t₀ → elements t₀ = Finset.univ → ∀ S : Fin m → Fin n,
      (A n).cost t₀ S ≤ C * optBSTCost t₀ S

/-- **Conjecture 1 (`con:dynamic`, `main.tex:672–673`, Sleator–Tarjan Dynamic Optimality
Conjecture)**: for Splay trees (`Cslib.DataStructure.SplayTree.splaySeqTime`), there exists a
constant `C` such that for all `n`, valid initial BSTs `t₀`, and search sequences `S`,
`splaySeqTime (List.ofFn S) t₀ ≤ C * OPT(t₀, S)`. -/
public def DynamicOptimalityConjecture : Prop :=
  ∃ C : ℕ, ∀ (n m : ℕ) (t₀ : BinaryTree (Fin n)),
    Ordered t₀ → elements t₀ = Finset.univ → ∀ S : Fin m → Fin n,
      Cslib.DataStructure.SplayTree.splaySeqTime (List.ofFn S) t₀ ≤ C * optBSTCost t₀ S

/-- **Conjecture 2 (`con:preorder`, `main.tex:715–716`, (Preorder) Traversal Conjecture)**: an
online BST algorithm family `A` satisfies the traversal conjecture if there exists a constant `C`
such that for every `n`, arbitrary valid initial BST `t₀`, and preorder sequence `S`,
`Cost_A(t₀, S) ≤ C * n`. -/
public def SatisfiesTraversalConjecture (A : ∀ n : ℕ, OnlineBSTAlg n) : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (t₀ : BinaryTree (Fin n)),
    Ordered t₀ → elements t₀ = Finset.univ →
    ∀ S : Equiv.Perm (Fin n), IsPreorderSeq S → (A n).cost t₀ (fun i => S i) ≤ C * n

end BSTModelAndConjectures

end Papers.arxiv_2407_03666
