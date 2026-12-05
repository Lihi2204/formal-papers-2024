module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajitesh Srivastava, Shang-Hua Teng,
   "Overcoming Non-Submodularity: Towards Constant Approximation for Network Immunization",
   arXiv:2410.19205, https://arxiv.org/abs/2410.19205. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19205.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Tree Live-Edge Calculus and Numerical Bounds (arXiv:2410.19205)

This module provides reusable complete binary-tree types (`BinTreeNode`, `BinLeaf`), exact
Galton–Watson recurrences (`qRec`, `rRec`) for live-edge percolation on embedded upward binary
trees (`liveProb_upTree_not_reach`, `liveProb_upTree_only_leaf`, `liveProb_upTree_unique_leaf`),
degree bounds, and certified numerical inequalities at `p = 3/4` (`λ = 7` exact) shared by the
Case-2 refutations of Lemma `lem:critcal_subset`, Theorem `thm:gen-immunization`, and Theorem
`thm:small_deg`.

## Main results

* `BinTreeNode`, `BinLeaf`, `upTreeAdj`, `upTreeLeafReaches`, `UpTreeIndep`:
  inductive binary-tree combinatorics and disjoint-edge independence structure.
* `liveProb_upTree_not_reach`, `liveProb_upTree_only_leaf`, `liveProb_upTree_unique_leaf`:
  exact inductive probability formulas for `0` and `1` surviving leaves.
* `upTreeLeafReaches_iff_treePath`: equivalence between recursive reachability and live paths
  inside `BinTreeNode h`.
* `effectiveDegree_threeQuarters_three`, `phi_seven_gt`, `approxFactor_seven_gt`,
  `phi_ge_phi_seven`, `approxFactor_ge_approxFactor_seven`: certified bounds at `λ ≤ 7`.
* `qRec_threeQuarters_le`, `rRec_threeQuarters_le`, `effectiveDegree_literal_neg`:
  recurrence bounds at `p = 3/4` and sign note on `main.tex:413`.
-/

public section

open Cslib.GameTheory.Network

namespace Papers.arxiv_2410_19205

/-! ## Complete Binary Trees and Leaf Indexing -/

section BinaryTreeDefs

/-- Vertices of a complete binary tree of depth `h`. -/
inductive BinTreeNode : ℕ → Type
  /-- Unique vertex of a depth-`0` binary tree. -/
  | leaf : BinTreeNode 0
  /-- Root of a depth-`(h + 1)` binary tree. -/
  | root {h : ℕ} : BinTreeNode (h + 1)
  /-- Vertex in the left depth-`h` subtree. -/
  | left {h : ℕ} : BinTreeNode h → BinTreeNode (h + 1)
  /-- Vertex in the right depth-`h` subtree. -/
  | right {h : ℕ} : BinTreeNode h → BinTreeNode (h + 1)
  deriving DecidableEq

/-- Leaves of a complete binary tree of depth `h` (`2^h` elements). -/
inductive BinLeaf : ℕ → Type
  /-- Unique leaf at depth `0`. -/
  | here : BinLeaf 0
  /-- Leaf in the left subtree. -/
  | l {h : ℕ} : BinLeaf h → BinLeaf (h + 1)
  /-- Leaf in the right subtree. -/
  | r {h : ℕ} : BinLeaf h → BinLeaf (h + 1)
  deriving DecidableEq

/-- Equivalence `BinTreeNode 0 ≃ Unit`. -/
def binTreeNodeZeroEquiv : BinTreeNode 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .leaf
  left_inv u := by cases u; rfl
  right_inv _ := rfl

/-- Equivalence `BinTreeNode (h + 1) ≃ Unit ⊕ (BinTreeNode h ⊕ BinTreeNode h)`. -/
def binTreeNodeSuccEquiv (h : ℕ) :
    BinTreeNode (h + 1) ≃ Unit ⊕ (BinTreeNode h ⊕ BinTreeNode h) where
  toFun
    | .root => Sum.inl ()
    | .left u => Sum.inr (Sum.inl u)
    | .right u => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl u) => .left u
    | Sum.inr (Sum.inr u) => .right u
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (u | u) <;> rfl

/-- `Fintype` instance on `BinTreeNode h`. -/
instance instFintypeBinTreeNode : (h : ℕ) → Fintype (BinTreeNode h)
  | 0 => Fintype.ofEquiv Unit binTreeNodeZeroEquiv.symm
  | h + 1 =>
    let _ := instFintypeBinTreeNode h
    Fintype.ofEquiv (Unit ⊕ (BinTreeNode h ⊕ BinTreeNode h)) (binTreeNodeSuccEquiv h).symm

/-- `Nonempty` instance on `BinTreeNode h`. -/
instance instNonemptyBinTreeNode : (h : ℕ) → Nonempty (BinTreeNode h)
  | 0 => ⟨.leaf⟩
  | _ + 1 => ⟨.root⟩

/-- Equivalence `BinLeaf 0 ≃ Unit`. -/
def binLeafZeroEquiv : BinLeaf 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .here
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Equivalence `BinLeaf (h + 1) ≃ BinLeaf h ⊕ BinLeaf h`. -/
def binLeafSuccEquiv (h : ℕ) : BinLeaf (h + 1) ≃ BinLeaf h ⊕ BinLeaf h where
  toFun
    | .l x => Sum.inl x
    | .r x => Sum.inr x
  invFun
    | Sum.inl x => .l x
    | Sum.inr x => .r x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | x <;> rfl

/-- `Fintype` instance on `BinLeaf h`. -/
instance instFintypeBinLeaf : (h : ℕ) → Fintype (BinLeaf h)
  | 0 => Fintype.ofEquiv Unit binLeafZeroEquiv.symm
  | h + 1 =>
    let _ := instFintypeBinLeaf h
    Fintype.ofEquiv (BinLeaf h ⊕ BinLeaf h) (binLeafSuccEquiv h).symm

/-- `Nonempty` instance on `BinLeaf h`. -/
instance instNonemptyBinLeaf : (h : ℕ) → Nonempty (BinLeaf h)
  | 0 => ⟨.here⟩
  | h + 1 =>
    let _ := instNonemptyBinLeaf h
    ⟨.l (Classical.arbitrary (BinLeaf h))⟩

/-- Number of leaves of a depth-`h` binary tree is `2^h`. -/
theorem card_binLeaf : ∀ h : ℕ, Fintype.card (BinLeaf h) = 2 ^ h
  | 0 => (Fintype.card_congr binLeafZeroEquiv).trans Fintype.card_unit
  | h + 1 => by
    have heq := Fintype.card_congr (binLeafSuccEquiv h)
    rw [heq, Fintype.card_sum, card_binLeaf h]
    ring

/-- Number of vertices of a depth-`h` binary tree is `2^(h + 1) - 1`. -/
theorem card_binTreeNode : ∀ h : ℕ, Fintype.card (BinTreeNode h) = 2 ^ (h + 1) - 1
  | 0 => (Fintype.card_congr binTreeNodeZeroEquiv).trans Fintype.card_unit
  | h + 1 => by
    have heq := Fintype.card_congr (binTreeNodeSuccEquiv h)
    rw [heq, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, card_binTreeNode h]
    have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
    omega

/-- Root vertex of `BinTreeNode h`. -/
@[expose] def treeRoot : (h : ℕ) → BinTreeNode h
  | 0 => .leaf
  | _ + 1 => .root

/-- Embedding of leaves `BinLeaf h` into `BinTreeNode h`. -/
@[expose] def leafNode : {h : ℕ} → BinLeaf h → BinTreeNode h
  | 0, .here => .leaf
  | _ + 1, .l x => .left (leafNode x)
  | _ + 1, .r x => .right (leafNode x)

/-- `BinTreeNode.left` is injective. -/
theorem BinTreeNode.left_injective {h : ℕ} : Function.Injective (BinTreeNode.left (h := h)) := by
  intro u v hEq; cases hEq; rfl

/-- `BinTreeNode.right` is injective. -/
theorem BinTreeNode.right_injective {h : ℕ} : Function.Injective (BinTreeNode.right (h := h)) := by
  intro u v hEq; cases hEq; rfl

/-- `BinLeaf.l` is injective. -/
theorem BinLeaf.l_injective {h : ℕ} : Function.Injective (BinLeaf.l (h := h)) := by
  intro x y hEq; cases hEq; rfl

/-- `BinLeaf.r` is injective. -/
theorem BinLeaf.r_injective {h : ℕ} : Function.Injective (BinLeaf.r (h := h)) := by
  intro x y hEq; cases hEq; rfl

/-- `leafNode` on a left-subtree leaf. -/
theorem leafNode_l {h : ℕ} (x : BinLeaf h) : leafNode (.l x) = .left (leafNode x) := rfl

/-- `leafNode` on a right-subtree leaf. -/
theorem leafNode_r {h : ℕ} (x : BinLeaf h) : leafNode (.r x) = .right (leafNode x) := rfl

/-- `leafNode` is injective. -/
theorem leafNode_injective : ∀ {h : ℕ}, Function.Injective (leafNode (h := h))
  | 0, x, y, _ => by cases x; cases y; rfl
  | h + 1, .l x, .l y, hEq =>
      congrArg BinLeaf.l (leafNode_injective (BinTreeNode.left_injective hEq))
  | h + 1, .r x, .r y, hEq =>
      congrArg BinLeaf.r (leafNode_injective (BinTreeNode.right_injective hEq))
  | _ + 1, .l _, .r _, hEq => by cases hEq
  | _ + 1, .r _, .l _, hEq => by cases hEq

/-- Upward adjacency (directed from children toward the root) on `BinTreeNode h`. -/
@[expose] def upTreeAdj : {h : ℕ} → BinTreeNode h → BinTreeNode h → Prop
  | 0, _, _ => False
  | _ + 1, u, v =>
    (u = .left (treeRoot _) ∧ v = .root) ∨
    (u = .right (treeRoot _) ∧ v = .root) ∨
    (∃ u' v', u = .left u' ∧ v = .left v' ∧ upTreeAdj u' v') ∨
    (∃ u' v', u = .right u' ∧ v = .right v' ∧ upTreeAdj u' v')

/-- Upward edge finset of an embedded binary tree `emb : BinTreeNode h → V`. -/
def upTreeEdgeFinset {V : Type*} [DecidableEq V] :
    {h : ℕ} → (BinTreeNode h → V) → Finset (V × V)
  | 0, _ => ∅
  | h + 1, emb =>
    {(emb (.left (treeRoot h)), emb .root), (emb (.right (treeRoot h)), emb .root)} ∪
      upTreeEdgeFinset (fun u ↦ emb (.left u)) ∪
      upTreeEdgeFinset (fun u ↦ emb (.right u))

/-- Every pair in `upTreeEdgeFinset emb` corresponds to an `upTreeAdj` edge under `emb`. -/
theorem mem_upTreeEdgeFinset_iff {V : Type*} [DecidableEq V] :
    ∀ {h : ℕ} {emb : BinTreeNode h → V} (_ : Function.Injective emb) {e : V × V},
      e ∈ upTreeEdgeFinset emb ↔ ∃ u v : BinTreeNode h, upTreeAdj u v ∧ e = (emb u, emb v)
  | 0, _, _, e => by simp [upTreeEdgeFinset, upTreeAdj]
  | h + 1, emb, hinj, e => by
    have hinjL : Function.Injective (fun u : BinTreeNode h ↦ emb (.left u)) :=
      fun _ _ hEq ↦ by have := hinj hEq; injection this
    have hinjR : Function.Injective (fun u : BinTreeNode h ↦ emb (.right u)) :=
      fun _ _ hEq ↦ by have := hinj hEq; injection this
    simp only [upTreeEdgeFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mem_upTreeEdgeFinset_iff hinjL, mem_upTreeEdgeFinset_iff hinjR, upTreeAdj]
    constructor
    · rintro (((rfl | rfl) | ⟨u', v', hadj, rfl⟩) | ⟨u', v', hadj, rfl⟩)
      · exact ⟨.left (treeRoot h), .root, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨.right (treeRoot h), .root, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
      · exact ⟨.left u', .left v', Or.inr (Or.inr (Or.inl ⟨u', v', rfl, rfl, hadj⟩)), rfl⟩
      · exact ⟨.right u', .right v', Or.inr (Or.inr (Or.inr ⟨u', v', rfl, rfl, hadj⟩)), rfl⟩
    · rintro ⟨u, v,
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', v', rfl, rfl, hadj⟩ | ⟨u', v', rfl, rfl, hadj⟩), rfl⟩
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr ⟨u', v', hadj, rfl⟩)
      · exact Or.inr ⟨u', v', hadj, rfl⟩

/-- `upTreeAdj` never leaves `treeRoot h`. -/
theorem not_upTreeAdj_root : ∀ {h : ℕ} (v : BinTreeNode h), ¬ upTreeAdj (treeRoot h) v
  | 0, _ => id
  | _ + 1, _ => by
    rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) <;> cases h1

/-- `upTreeAdj` never enters `leafNode l`. -/
theorem not_upTreeAdj_leaf : ∀ {h : ℕ} (u : BinTreeNode h) (l : BinLeaf h),
    ¬ upTreeAdj u (leafNode l)
  | 0, _, _ => id
  | h + 1, _, .l x => by
    rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨u', v', _, h2, hadj⟩ | ⟨_, _, _, h2, _⟩)
    · cases h2
    · cases h2
    · have hv := BinTreeNode.left_injective h2
      rw [← hv] at hadj
      exact not_upTreeAdj_leaf u' x hadj
    · cases h2
  | h + 1, _, .r x => by
    rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2, _⟩ | ⟨u', v', _, h2, hadj⟩)
    · cases h2
    · cases h2
    · cases h2
    · have hv := BinTreeNode.right_injective h2
      rw [← hv] at hadj
      exact not_upTreeAdj_leaf u' x hadj

/-- Decidability of `upTreeAdj`. -/
instance instDecidableRelUpTreeAdj : (h : ℕ) → DecidableRel (upTreeAdj (h := h))
  | 0 => fun _ _ ↦ isFalse id
  | h + 1 => fun u v ↦
    let _ := instDecidableRelUpTreeAdj h
    match u, v with
    | .left u', .root =>
      if hEq : u' = treeRoot h then
        isTrue (Or.inl ⟨congrArg BinTreeNode.left hEq, rfl⟩)
      else
        isFalse (by rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩)
                    · exact hEq (BinTreeNode.left_injective h1)
                    · cases h1
                    · cases h2
                    · cases h2)
    | .right u', .root =>
      if hEq : u' = treeRoot h then
        isTrue (Or.inr (Or.inl ⟨congrArg BinTreeNode.right hEq, rfl⟩))
      else
        isFalse (by rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩)
                    · cases h1
                    · exact hEq (BinTreeNode.right_injective h1)
                    · cases h2
                    · cases h2)
    | .left u', .left v' =>
      if hadj : upTreeAdj u' v' then
        isTrue (Or.inr (Or.inr (Or.inl ⟨u', v', rfl, rfl, hadj⟩)))
      else
        isFalse (by rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨a, b, h1, h2, hab⟩ | ⟨_, _, h1, _, _⟩)
                    · cases h2
                    · cases h2
                    · rw [← BinTreeNode.left_injective h1, ← BinTreeNode.left_injective h2] at hab
                      exact hadj hab
                    · cases h1)
    | .right u', .right v' =>
      if hadj : upTreeAdj u' v' then
        isTrue (Or.inr (Or.inr (Or.inr ⟨u', v', rfl, rfl, hadj⟩)))
      else
        isFalse (by rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h1, _, _⟩ | ⟨a, b, h1, h2, hab⟩)
                    · cases h2
                    · cases h2
                    · cases h1
                    · rw [← BinTreeNode.right_injective h1, ← BinTreeNode.right_injective h2] at hab
                      exact hadj hab)
    | .root, _ => isFalse (not_upTreeAdj_root _)
    | .left _, .right _ =>
      isFalse (by
        rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _, _⟩)
        · cases h2
        · cases h2
        · cases h2
        · cases h1)
    | .right _, .left _ =>
      isFalse (by
        rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, _, _, h2, _⟩)
        · cases h2
        · cases h2
        · cases h1
        · cases h2)

/-- Every vertex of `BinTreeNode h` has in-degree at most `2` under `upTreeAdj`. -/
theorem upTreeAdj_in_card_le_two :
    ∀ {h : ℕ} (v : BinTreeNode h),
      (Finset.univ.filter fun u : BinTreeNode h ↦ upTreeAdj u v).card ≤ 2
  | 0, v => by
    have h0 : (Finset.univ.filter fun u : BinTreeNode 0 ↦ upTreeAdj u v) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact id
    rw [h0, Finset.card_empty]
    omega
  | h + 1, .root => by
    have hsub : (Finset.univ.filter fun u : BinTreeNode (h + 1) ↦ upTreeAdj u .root) ⊆
        {.left (treeRoot h), .right (treeRoot h)} := by
      intro u hu
      have hadj := (Finset.mem_filter.mp hu).2
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · cases h2
      · cases h2
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  | h + 1, .left v' => by
    have hsub : (Finset.univ.filter fun u : BinTreeNode (h + 1) ↦ upTreeAdj u (.left v')) ⊆
        (Finset.univ.filter fun u' : BinTreeNode h ↦ upTreeAdj u' v').image BinTreeNode.left := by
      intro u hu
      have hadj := (Finset.mem_filter.mp hu).2
      rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨u', w', rfl, h2, h'⟩ | ⟨_, _, _, h2, _⟩
      · cases h2
      · cases h2
      · rw [← BinTreeNode.left_injective h2] at h'
        exact Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, rfl⟩
      · cases h2
    exact le_trans (Finset.card_le_card hsub)
      (le_trans Finset.card_image_le (upTreeAdj_in_card_le_two v'))
  | h + 1, .right v' => by
    have hsub : (Finset.univ.filter fun u : BinTreeNode (h + 1) ↦ upTreeAdj u (.right v')) ⊆
        (Finset.univ.filter fun u' : BinTreeNode h ↦ upTreeAdj u' v').image BinTreeNode.right := by
      intro u hu
      have hadj := (Finset.mem_filter.mp hu).2
      rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2, _⟩ | ⟨u', w', rfl, h2, h'⟩
      · cases h2
      · cases h2
      · cases h2
      · rw [← BinTreeNode.right_injective h2] at h'
        exact Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub)
      (le_trans Finset.card_image_le (upTreeAdj_in_card_le_two v'))

/-- Every vertex of `BinTreeNode h` has out-degree at most `1` under `upTreeAdj`. -/
theorem upTreeAdj_out_card_le_one :
    ∀ {h : ℕ} (u : BinTreeNode h),
      (Finset.univ.filter fun v : BinTreeNode h ↦ upTreeAdj u v).card ≤ 1
  | 0, u => by
    have h0 : (Finset.univ.filter fun v : BinTreeNode 0 ↦ upTreeAdj u v) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact id
    rw [h0, Finset.card_empty]
    omega
  | h + 1, .root => by
    have h0 : (Finset.univ.filter fun v : BinTreeNode (h + 1) ↦ upTreeAdj .root v) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact not_upTreeAdj_root (h := h + 1) v
    rw [h0, Finset.card_empty]; omega
  | h + 1, .left u' => by
    by_cases hr : u' = treeRoot h
    · subst hr
      have hsub : (Finset.univ.filter fun v : BinTreeNode (h + 1) ↦
            upTreeAdj (.left (treeRoot h)) v) ⊆ {.root} := by
        intro v hv
        have hadj := (Finset.mem_filter.mp hv).2
        rcases hadj with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨a, b, h1, _, hab⟩ | ⟨_, _, h1, _, _⟩
        · exact Finset.mem_singleton_self _
        · cases h1
        · rw [← BinTreeNode.left_injective h1] at hab
          exact False.elim (not_upTreeAdj_root b hab)
        · cases h1
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : (Finset.univ.filter fun v : BinTreeNode (h + 1) ↦ upTreeAdj (.left u') v) ⊆
          (Finset.univ.filter fun v' : BinTreeNode h ↦ upTreeAdj u' v').image BinTreeNode.left := by
        intro v hv
        have hadj := (Finset.mem_filter.mp hv).2
        rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨a, b, h1, rfl, hab⟩ | ⟨_, _, h1, _, _⟩
        · exact False.elim (hr (BinTreeNode.left_injective h1))
        · cases h1
        · rw [← BinTreeNode.left_injective h1] at hab
          exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
        · cases h1
      exact le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_image_le (upTreeAdj_out_card_le_one u'))
  | h + 1, .right u' => by
    by_cases hr : u' = treeRoot h
    · subst hr
      have hsub : (Finset.univ.filter fun v : BinTreeNode (h + 1) ↦
            upTreeAdj (.right (treeRoot h)) v) ⊆ {.root} := by
        intro v hv
        have hadj := (Finset.mem_filter.mp hv).2
        rcases hadj with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨a, b, h1, _, hab⟩
        · cases h1
        · exact Finset.mem_singleton_self _
        · cases h1
        · rw [← BinTreeNode.right_injective h1] at hab
          exact False.elim (not_upTreeAdj_root b hab)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : (Finset.univ.filter fun v : BinTreeNode (h + 1) ↦ upTreeAdj (.right u') v) ⊆
          (Finset.univ.filter fun v' : BinTreeNode h ↦ upTreeAdj u' v').image
            BinTreeNode.right := by
        intro v hv
        have hadj := (Finset.mem_filter.mp hv).2
        rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _, _⟩ | ⟨a, b, h1, rfl, hab⟩
        · cases h1
        · exact False.elim (hr (BinTreeNode.right_injective h1))
        · cases h1
        · rw [← BinTreeNode.right_injective h1] at hab
          exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_image_le (upTreeAdj_out_card_le_one u'))

end BinaryTreeDefs

/-! ## Inductive Live-Edge Probability Calculus on Embedded Upward Trees -/

section UpTreeCalculus

/-- Recursive predicate that leaf `l` has an active upward tree path to `emb (treeRoot h)` in `H`
and satisfies leaf activation event `leafAct l H`. -/
@[expose] def upTreeLeafReaches {V : Type*} :
    {h : ℕ} → (BinTreeNode h → V) → (BinLeaf h → Digraph V → Prop) →
      Digraph V → BinLeaf h → Prop
  | 0, _, leafAct, H, .here => leafAct .here H
  | h + 1, emb, leafAct, H, .l x =>
      upTreeLeafReaches (fun u ↦ emb (.left u)) (fun y ↦ leafAct (.l y)) H x ∧
        H.Adj (emb (.left (treeRoot h))) (emb .root)
  | h + 1, emb, leafAct, H, .r x =>
      upTreeLeafReaches (fun u ↦ emb (.right u)) (fun y ↦ leafAct (.r y)) H x ∧
        H.Adj (emb (.right (treeRoot h))) (emb .root)

/-- Left-subtree step for `upTreeLeafReaches`. -/
theorem upTreeLeafReaches_l {V : Type*} {h : ℕ} (emb : BinTreeNode (h + 1) → V)
    (leafAct : BinLeaf (h + 1) → Digraph V → Prop) (H : Digraph V) (x : BinLeaf h) :
    upTreeLeafReaches emb leafAct H (.l x) ↔
      upTreeLeafReaches (fun u ↦ emb (.left u)) (fun y ↦ leafAct (.l y)) H x ∧
        H.Adj (emb (.left (treeRoot h))) (emb .root) := Iff.rfl

/-- Right-subtree step for `upTreeLeafReaches`. -/
theorem upTreeLeafReaches_r {V : Type*} {h : ℕ} (emb : BinTreeNode (h + 1) → V)
    (leafAct : BinLeaf (h + 1) → Digraph V → Prop) (H : Digraph V) (x : BinLeaf h) :
    upTreeLeafReaches emb leafAct H (.r x) ↔
      upTreeLeafReaches (fun u ↦ emb (.right u)) (fun y ↦ leafAct (.r y)) H x ∧
        H.Adj (emb (.right (treeRoot h))) (emb .root) := Iff.rfl

/-- Equivalence between `upTreeLeafReaches` and live upward paths directly on `BinTreeNode h`. -/
theorem upTreeLeafReaches_iff_treePath {V : Type*} :
    ∀ {h : ℕ} {emb : BinTreeNode h → V} {leafAct : BinLeaf h → Digraph V → Prop}
      {H : Digraph V} (l : BinLeaf h),
      upTreeLeafReaches emb leafAct H l ↔
        leafAct l H ∧
          Relation.ReflTransGen (fun a b : BinTreeNode h ↦ upTreeAdj a b ∧ H.Adj (emb a) (emb b))
            (leafNode l) (treeRoot h)
  | 0, _, _, _, .here => by
    simp only [upTreeLeafReaches, leafNode, treeRoot, Relation.ReflTransGen.refl, and_true]
  | h + 1, emb, leafAct, H, .l x => by
    have ih := upTreeLeafReaches_iff_treePath (h := h) (emb := fun u ↦ emb (.left u))
      (leafAct := fun y ↦ leafAct (.l y)) (H := H) x
    simp only [upTreeLeafReaches, ih, leafNode]
    constructor
    · rintro ⟨⟨hact, hp⟩, hroot⟩
      refine ⟨hact, ?_⟩
      have hlift : Relation.ReflTransGen
          (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj a b ∧ H.Adj (emb a) (emb b))
          (.left (leafNode x)) (.left (treeRoot h)) :=
        hp.lift BinTreeNode.left (fun _ _ hstep ↦
          ⟨Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, hstep.1⟩)), hstep.2⟩)
      exact hlift.tail ⟨Or.inl ⟨rfl, rfl⟩, hroot⟩
    · rintro ⟨hact, hp⟩
      have hstay : ∀ {w : BinTreeNode (h + 1)},
          Relation.ReflTransGen
            (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj a b ∧ H.Adj (emb a) (emb b))
            (.left (leafNode x)) w →
          w = .root ∨ ∃ w' : BinTreeNode h, w = .left w' := by
        intro w hp'
        induction hp' with
        | refl => exact Or.inr ⟨leafNode x, rfl⟩
        | tail _ hstep ihp =>
          rcases ihp with rfl | ⟨u', rfl⟩
          · exact False.elim (not_upTreeAdj_root _ hstep.1)
          · rcases hstep.1 with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, v', _, rfl, _⟩ | ⟨_, _, h1, _, _⟩
            · exact Or.inl rfl
            · cases h1
            · exact Or.inr ⟨v', rfl⟩
            · cases h1
      have hproj : ∀ {w' : BinTreeNode h},
          Relation.ReflTransGen
            (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj a b ∧ H.Adj (emb a) (emb b))
            (.left (leafNode x)) (.left w') →
          Relation.ReflTransGen
            (fun a b : BinTreeNode h ↦ upTreeAdj a b ∧ H.Adj (emb (.left a)) (emb (.left b)))
            (leafNode x) w' := by
        intro w' hp'
        generalize hw : BinTreeNode.left w' = z at hp'
        induction hp' generalizing w' with
        | refl => exact (BinTreeNode.left_injective hw) ▸ .refl
        | tail _ hstep ihp =>
          subst hw
          rcases hstep.1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨u', v', rfl, h2, huv⟩ | ⟨_, _, _, h2, _⟩
          · cases h2
          · cases h2
          · rw [← BinTreeNode.left_injective h2] at huv
            exact (ihp rfl).tail ⟨huv, hstep.2⟩
          · cases h2
      have hne : BinTreeNode.left (leafNode x) ≠ .root := by simp
      rcases Relation.ReflTransGen.cases_tail hp with heq | ⟨b, hpb, hstep⟩
      · exact False.elim (hne heq.symm)
      · rcases hstay hpb with rfl | ⟨u', rfl⟩
        · exact False.elim (not_upTreeAdj_root .root hstep.1)
        · rcases hstep.1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩
          · have hu := BinTreeNode.left_injective h1
            subst hu
            exact ⟨⟨hact, hproj hpb⟩, hstep.2⟩
          · cases h1
          · cases h2
          · cases h2
  | h + 1, emb, leafAct, H, .r x => by
    have ih := upTreeLeafReaches_iff_treePath (h := h) (emb := fun u ↦ emb (.right u))
      (leafAct := fun y ↦ leafAct (.r y)) (H := H) x
    simp only [upTreeLeafReaches, ih, leafNode]
    constructor
    · rintro ⟨⟨hact, hp⟩, hroot⟩
      refine ⟨hact, ?_⟩
      have hlift : Relation.ReflTransGen
          (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj a b ∧ H.Adj (emb a) (emb b))
          (.right (leafNode x)) (.right (treeRoot h)) :=
        hp.lift BinTreeNode.right (fun _ _ hstep ↦
          ⟨Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, hstep.1⟩)), hstep.2⟩)
      exact hlift.tail ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hroot⟩
    · rintro ⟨hact, hp⟩
      have hstay : ∀ {w : BinTreeNode (h + 1)},
          Relation.ReflTransGen
            (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj a b ∧ H.Adj (emb a) (emb b))
            (.right (leafNode x)) w →
          w = .root ∨ ∃ w' : BinTreeNode h, w = .right w' := by
        intro w hp'
        induction hp' with
        | refl => exact Or.inr ⟨leafNode x, rfl⟩
        | tail _ hstep ihp =>
          rcases ihp with rfl | ⟨u', rfl⟩
          · exact False.elim (not_upTreeAdj_root _ hstep.1)
          · rcases hstep.1 with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, v', _, rfl, _⟩
            · cases h1
            · exact Or.inl rfl
            · cases h1
            · exact Or.inr ⟨v', rfl⟩
      have hproj : ∀ {w' : BinTreeNode h},
          Relation.ReflTransGen
            (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj a b ∧ H.Adj (emb a) (emb b))
            (.right (leafNode x)) (.right w') →
          Relation.ReflTransGen
            (fun a b : BinTreeNode h ↦ upTreeAdj a b ∧ H.Adj (emb (.right a)) (emb (.right b)))
            (leafNode x) w' := by
        intro w' hp'
        generalize hw : BinTreeNode.right w' = z at hp'
        induction hp' generalizing w' with
        | refl => exact (BinTreeNode.right_injective hw) ▸ .refl
        | tail _ hstep ihp =>
          subst hw
          rcases hstep.1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2, _⟩ | ⟨u', v', rfl, h2, huv⟩
          · cases h2
          · cases h2
          · cases h2
          · rw [← BinTreeNode.right_injective h2] at huv
            exact (ihp rfl).tail ⟨huv, hstep.2⟩
      have hne : BinTreeNode.right (leafNode x) ≠ .root := by simp
      rcases Relation.ReflTransGen.cases_tail hp with heq | ⟨b, hpb, hstep⟩
      · exact False.elim (hne heq.symm)
      · rcases hstay hpb with rfl | ⟨u', rfl⟩
        · exact False.elim (not_upTreeAdj_root .root hstep.1)
        · rcases hstep.1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩
          · cases h1
          · have hu := BinTreeNode.right_injective h1
            subst hu
            exact ⟨⟨hact, hproj hpb⟩, hstep.2⟩
          · cases h2
          · cases h2

/-- Combined edge support of an embedded upward binary tree and its leaf activation events. -/
def upTreeTotalSupport {V : Type*} [DecidableEq V] {h : ℕ}
    (emb : BinTreeNode h → V) (leafSupp : BinLeaf h → Finset (V × V)) : Finset (V × V) :=
  upTreeEdgeFinset emb ∪ Finset.univ.biUnion leafSupp

/-- `upTreeLeafReaches` depends only on `upTreeTotalSupport emb leafSupp`. -/
theorem upTreeLeafReaches_depends {V : Type*} [DecidableEq V] :
    ∀ {h : ℕ} (emb : BinTreeNode h → V) (leafSupp : BinLeaf h → Finset (V × V))
      (leafAct : BinLeaf h → Digraph V → Prop)
      (_ : ∀ l : BinLeaf h, DependsOnlyOnEdges (leafSupp l) (leafAct l))
      (l : BinLeaf h),
      DependsOnlyOnEdges (upTreeTotalSupport emb leafSupp)
        (fun H ↦ upTreeLeafReaches emb leafAct H l)
  | 0, emb, leafSupp, leafAct, hdep, .here => by
    intro H₁ H₂ h
    refine hdep .here H₁ H₂ fun e he ↦ h e ?_
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.here, Finset.mem_univ _, he⟩)
  | h + 1, emb, leafSupp, leafAct, hdep, .l x => by
    intro H₁ H₂ hEq
    have hL := upTreeLeafReaches_depends (fun u ↦ emb (.left u)) (fun y ↦ leafSupp (.l y))
      (fun y ↦ leafAct (.l y)) (fun y ↦ hdep (.l y)) x H₁ H₂ fun e he ↦ by
        refine hEq e ?_
        rcases Finset.mem_union.mp he with heT | heS
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ heT))
        · rcases Finset.mem_biUnion.mp heS with ⟨y, _, hey⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.l y, Finset.mem_univ _, hey⟩)
    have hedge : H₁.Adj (emb (.left (treeRoot h))) (emb .root) ↔
        H₂.Adj (emb (.left (treeRoot h))) (emb .root) :=
      hEq (emb (.left (treeRoot h)), emb .root)
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert_self _ _))))
    simp only [upTreeLeafReaches, hL, hedge]
  | h + 1, emb, leafSupp, leafAct, hdep, .r x => by
    intro H₁ H₂ hEq
    have hR := upTreeLeafReaches_depends (fun u ↦ emb (.right u)) (fun y ↦ leafSupp (.r y))
      (fun y ↦ leafAct (.r y)) (fun y ↦ hdep (.r y)) x H₁ H₂ fun e he ↦ by
        refine hEq e ?_
        rcases Finset.mem_union.mp he with heT | heS
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ heT)
        · rcases Finset.mem_biUnion.mp heS with ⟨y, _, hey⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.r y, Finset.mem_univ _, hey⟩)
    have hedge : H₁.Adj (emb (.right (treeRoot h))) (emb .root) ↔
        H₂.Adj (emb (.right (treeRoot h))) (emb .root) :=
      hEq (emb (.right (treeRoot h)), emb .root)
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    simp only [upTreeLeafReaches, hR, hedge]

/-- Galton–Watson extinction recurrence `q_0 = 1 - p₀`, `q_{h+1} = (1 - p + p · q_h)^2`. -/
@[expose] def qRec (p p₀ : ℝ) : ℕ → ℝ
  | 0 => 1 - p₀
  | h + 1 => (1 - p + p * qRec p p₀ h) ^ 2

/-- Base equation `qRec p p₀ 0 = 1 - p₀`. -/
theorem qRec_zero (p p₀ : ℝ) : qRec p p₀ 0 = 1 - p₀ := rfl

/-- Step equation `qRec p p₀ (h + 1) = (1 - p + p * qRec p p₀ h) ^ 2`. -/
theorem qRec_succ (p p₀ : ℝ) (h : ℕ) :
    qRec p p₀ (h + 1) = (1 - p + p * qRec p p₀ h) ^ 2 := rfl

/-- Galton–Watson single-survivor recurrence `r_0 = p₀`,
`r_{h+1} = 2 · (1 - p + p · q_h) · (p · r_h)`. -/
@[expose] def rRec (p p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | h + 1 => 2 * (1 - p + p * qRec p p₀ h) * (p * rRec p p₀ h)

/-- Base equation `rRec p p₀ 0 = p₀`. -/
theorem rRec_zero (p p₀ : ℝ) : rRec p p₀ 0 = p₀ := rfl

/-- Step equation `rRec p p₀ (h + 1) = 2 * (1 - p + p * qRec p p₀ h) * (p * rRec p p₀ h)`. -/
theorem rRec_succ (p p₀ : ℝ) (h : ℕ) :
    rRec p p₀ (h + 1) = 2 * (1 - p + p * qRec p p₀ h) * (p * rRec p p₀ h) := rfl

/-- Bundled independence hypotheses for an embedded upward binary tree in `IC`. -/
structure UpTreeIndep {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {h : ℕ}
    (emb : BinTreeNode h → V) (leafSupp : BinLeaf h → Finset (V × V))
    (leafAct : BinLeaf h → Digraph V → Prop) (p p₀ : ℝ) : Prop where
  /-- Embedding is injective on tree vertices. -/
  emb_inj : Function.Injective emb
  /-- Every upward tree edge has probability `p`. -/
  tree_prob : ∀ u v : BinTreeNode h, upTreeAdj u v → IC.edgeProb (emb u) (emb v) = p
  /-- Leaf activation events depend only on their assigned edge supports. -/
  leaf_dep : ∀ l : BinLeaf h, DependsOnlyOnEdges (leafSupp l) (leafAct l)
  /-- Leaf supports are pairwise disjoint. -/
  leaf_disj : ∀ l₁ l₂ : BinLeaf h, l₁ ≠ l₂ → Disjoint (leafSupp l₁) (leafSupp l₂)
  /-- Every leaf support is disjoint from all tree edges. -/
  leaf_tree_disj : ∀ l : BinLeaf h, Disjoint (leafSupp l) (upTreeEdgeFinset emb)
  /-- Each leaf activation event has probability `p₀`. -/
  leaf_prob : ∀ l : BinLeaf h, liveProb IC (leafAct l) = p₀

/-- Restriction of `UpTreeIndep` to the left subtree. -/
theorem UpTreeIndep.left {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    {IC : IndependentCascadeModel G} {h : ℕ} {emb : BinTreeNode (h + 1) → V}
    {leafSupp : BinLeaf (h + 1) → Finset (V × V)}
    {leafAct : BinLeaf (h + 1) → Digraph V → Prop} {p p₀ : ℝ}
    (hI : UpTreeIndep IC emb leafSupp leafAct p p₀) :
    UpTreeIndep IC (fun u ↦ emb (.left u)) (fun x ↦ leafSupp (.l x))
      (fun x ↦ leafAct (.l x)) p p₀ where
  emb_inj _ _ hEq := by have := hI.emb_inj hEq; injection this
  tree_prob u v huv :=
    hI.tree_prob (.left u) (.left v) (Or.inr (Or.inr (Or.inl ⟨u, v, rfl, rfl, huv⟩)))
  leaf_dep x := hI.leaf_dep (.l x)
  leaf_disj x y hxy := hI.leaf_disj (.l x) (.l y) (fun hEq ↦ hxy (by injection hEq))
  leaf_tree_disj x :=
    Disjoint.mono_right (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
      (hI.leaf_tree_disj (.l x))
  leaf_prob x := hI.leaf_prob (.l x)

/-- Restriction of `UpTreeIndep` to the right subtree. -/
theorem UpTreeIndep.right {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    {IC : IndependentCascadeModel G} {h : ℕ} {emb : BinTreeNode (h + 1) → V}
    {leafSupp : BinLeaf (h + 1) → Finset (V × V)}
    {leafAct : BinLeaf (h + 1) → Digraph V → Prop} {p p₀ : ℝ}
    (hI : UpTreeIndep IC emb leafSupp leafAct p p₀) :
    UpTreeIndep IC (fun u ↦ emb (.right u)) (fun x ↦ leafSupp (.r x))
      (fun x ↦ leafAct (.r x)) p p₀ where
  emb_inj _ _ hEq := by have := hI.emb_inj hEq; injection this
  tree_prob u v huv :=
    hI.tree_prob (.right u) (.right v) (Or.inr (Or.inr (Or.inr ⟨u, v, rfl, rfl, huv⟩)))
  leaf_dep x := hI.leaf_dep (.r x)
  leaf_disj x y hxy := hI.leaf_disj (.r x) (.r y) (fun hEq ↦ hxy (by injection hEq))
  leaf_tree_disj x := Disjoint.mono_right Finset.subset_union_right (hI.leaf_tree_disj (.r x))
  leaf_prob x := hI.leaf_prob (.r x)

private lemma disjoint_left_right_support {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} {IC : IndependentCascadeModel G} {h : ℕ}
    {emb : BinTreeNode (h + 1) → V} {leafSupp : BinLeaf (h + 1) → Finset (V × V)}
    {leafAct : BinLeaf (h + 1) → Digraph V → Prop} {p p₀ : ℝ}
    (hI : UpTreeIndep IC emb leafSupp leafAct p p₀) :
    Disjoint
      (insert (emb (.left (treeRoot h)), emb .root)
        (upTreeTotalSupport (fun u ↦ emb (.left u)) (fun x ↦ leafSupp (.l x))))
      (insert (emb (.right (treeRoot h)), emb .root)
        (upTreeTotalSupport (fun u ↦ emb (.right u)) (fun x ↦ leafSupp (.r x)))) := by
  have hIL := hI.left
  have hIR := hI.right
  rw [Finset.disjoint_left]
  intro e heL heR
  have hL_cases : e = (emb (.left (treeRoot h)), emb .root) ∨
      (∃ u v, upTreeAdj u v ∧ e = (emb (.left u), emb (.left v))) ∨
      (∃ x : BinLeaf h, e ∈ leafSupp (.l x)) := by
    rcases Finset.mem_insert.mp heL with rfl | he1
    · exact Or.inl rfl
    · rcases Finset.mem_union.mp he1 with heT | heS
      · exact Or.inr (Or.inl ((mem_upTreeEdgeFinset_iff hIL.emb_inj).mp heT))
      · rcases Finset.mem_biUnion.mp heS with ⟨x, _, hx⟩
        exact Or.inr (Or.inr ⟨x, hx⟩)
  have hR_cases : e = (emb (.right (treeRoot h)), emb .root) ∨
      (∃ u v, upTreeAdj u v ∧ e = (emb (.right u), emb (.right v))) ∨
      (∃ y : BinLeaf h, e ∈ leafSupp (.r y)) := by
    rcases Finset.mem_insert.mp heR with rfl | he1
    · exact Or.inl rfl
    · rcases Finset.mem_union.mp he1 with heT | heS
      · exact Or.inr (Or.inl ((mem_upTreeEdgeFinset_iff hIR.emb_inj).mp heT))
      · rcases Finset.mem_biUnion.mp heS with ⟨y, _, hy⟩
        exact Or.inr (Or.inr ⟨y, hy⟩)
  have hmem_emb_l : (emb (.left (treeRoot h)), emb .root) ∈ upTreeEdgeFinset emb :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hmem_emb_r : (emb (.right (treeRoot h)), emb .root) ∈ upTreeEdgeFinset emb :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rcases hL_cases with rfl | ⟨u, v, huv, rfl⟩ | ⟨x, hx⟩
  · rcases hR_cases with hEq | ⟨u', v', _, hEq⟩ | ⟨y, hy⟩
    · have h1 := hI.emb_inj (Prod.mk.inj hEq).1; cases h1
    · have h1 := hI.emb_inj (Prod.mk.inj hEq).1; cases h1
    · exact Finset.disjoint_left.mp (hI.leaf_tree_disj (.r y)) hy hmem_emb_l
  · have hmemT : (emb (.left u), emb (.left v)) ∈ upTreeEdgeFinset emb :=
      (mem_upTreeEdgeFinset_iff hI.emb_inj).mpr
        ⟨.left u, .left v, Or.inr (Or.inr (Or.inl ⟨u, v, rfl, rfl, huv⟩)), rfl⟩
    rcases hR_cases with hEq | ⟨u', v', _, hEq⟩ | ⟨y, hy⟩
    · have h1 := hI.emb_inj (Prod.mk.inj hEq).1; cases h1
    · have h1 := hI.emb_inj (Prod.mk.inj hEq).1; cases h1
    · exact Finset.disjoint_left.mp (hI.leaf_tree_disj (.r y)) hy hmemT
  · rcases hR_cases with rfl | ⟨u', v', huv', rfl⟩ | ⟨y, hy⟩
    · exact Finset.disjoint_left.mp (hI.leaf_tree_disj (.l x)) hx hmem_emb_r
    · have hmemT : (emb (.right u'), emb (.right v')) ∈ upTreeEdgeFinset emb :=
        (mem_upTreeEdgeFinset_iff hI.emb_inj).mpr
          ⟨.right u', .right v', Or.inr (Or.inr (Or.inr ⟨u', v', rfl, rfl, huv'⟩)), rfl⟩
      exact Finset.disjoint_left.mp (hI.leaf_tree_disj (.l x)) hx hmemT
    · exact Finset.disjoint_left.mp (hI.leaf_disj (.l x) (.r y) (by simp)) hx hy

/-- Disjointness of the left root edge from the left subtree + leaf supports. -/
theorem disjoint_rootEdge_leftSub {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} {IC : IndependentCascadeModel G} {h : ℕ}
    {emb : BinTreeNode (h + 1) → V} {leafSupp : BinLeaf (h + 1) → Finset (V × V)}
    {leafAct : BinLeaf (h + 1) → Digraph V → Prop} {p p₀ : ℝ}
    (hI : UpTreeIndep IC emb leafSupp leafAct p p₀) :
    Disjoint {(emb (.left (treeRoot h)), emb .root)}
      (upTreeTotalSupport (fun u ↦ emb (.left u)) (fun x ↦ leafSupp (.l x))) := by
  have hIL := hI.left
  rw [Finset.disjoint_singleton_left]
  intro hmem
  rcases Finset.mem_union.mp hmem with heT | heS
  · rcases (mem_upTreeEdgeFinset_iff hIL.emb_inj).mp heT with ⟨_, v, _, hEq⟩
    have h2 := hI.emb_inj (Prod.mk.inj hEq).2
    cases h2
  · rcases Finset.mem_biUnion.mp heS with ⟨x, _, hx⟩
    have hmem_emb_l : (emb (.left (treeRoot h)), emb .root) ∈ upTreeEdgeFinset emb :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    exact Finset.disjoint_left.mp (hI.leaf_tree_disj (.l x)) hx hmem_emb_l

/-- Disjointness of the right root edge from the right subtree + leaf supports. -/
theorem disjoint_rootEdge_rightSub {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} {IC : IndependentCascadeModel G} {h : ℕ}
    {emb : BinTreeNode (h + 1) → V} {leafSupp : BinLeaf (h + 1) → Finset (V × V)}
    {leafAct : BinLeaf (h + 1) → Digraph V → Prop} {p p₀ : ℝ}
    (hI : UpTreeIndep IC emb leafSupp leafAct p p₀) :
    Disjoint {(emb (.right (treeRoot h)), emb .root)}
      (upTreeTotalSupport (fun u ↦ emb (.right u)) (fun x ↦ leafSupp (.r x))) := by
  have hIR := hI.right
  rw [Finset.disjoint_singleton_left]
  intro hmem
  rcases Finset.mem_union.mp hmem with heT | heS
  · rcases (mem_upTreeEdgeFinset_iff hIR.emb_inj).mp heT with ⟨_, v, _, hEq⟩
    have h2 := hI.emb_inj (Prod.mk.inj hEq).2
    cases h2
  · rcases Finset.mem_biUnion.mp heS with ⟨x, _, hx⟩
    have hmem_emb_r : (emb (.right (treeRoot h)), emb .root) ∈ upTreeEdgeFinset emb :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact Finset.disjoint_left.mp (hI.leaf_tree_disj (.r x)) hx hmem_emb_r

/-- Exact extinction probability of an embedded upward binary tree:
`P(no leaf reaches root) = qRec p p₀ h`. -/
theorem liveProb_upTree_not_reach {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) :
    ∀ {h : ℕ} {emb : BinTreeNode h → V} {leafSupp : BinLeaf h → Finset (V × V)}
      {leafAct : BinLeaf h → Digraph V → Prop} {p p₀ : ℝ},
      UpTreeIndep IC emb leafSupp leafAct p p₀ →
      liveProb IC (fun H ↦ ∀ l : BinLeaf h, ¬ upTreeLeafReaches emb leafAct H l) = qRec p p₀ h
  | 0, emb, _, leafAct, _, _, hI => by
    have hcongr : liveProb IC (fun H ↦ ∀ l : BinLeaf 0, ¬ upTreeLeafReaches emb leafAct H l) =
        liveProb IC (fun H ↦ ¬ leafAct .here H) := by
      refine liveProb_congr IC fun H ↦ ?_
      constructor
      · intro h; exact h .here
      · intro h l; cases l; exact h
    rw [hcongr, liveProb_not, hI.leaf_prob]
    rfl
  | h + 1, emb, leafSupp, leafAct, p, p₀, hI => by
    let embL := fun u : BinTreeNode h ↦ emb (.left u)
    let embR := fun u : BinTreeNode h ↦ emb (.right u)
    let suppL := fun x : BinLeaf h ↦ leafSupp (.l x)
    let suppR := fun x : BinLeaf h ↦ leafSupp (.r x)
    let actL := fun x : BinLeaf h ↦ leafAct (.l x)
    let actR := fun x : BinLeaf h ↦ leafAct (.r x)
    let PL : Digraph V → Prop := fun H ↦
      ¬ (H.Adj (emb (.left (treeRoot h))) (emb .root) ∧
        ∃ x : BinLeaf h, upTreeLeafReaches embL actL H x)
    let PR : Digraph V → Prop := fun H ↦
      ¬ (H.Adj (emb (.right (treeRoot h))) (emb .root) ∧
        ∃ y : BinLeaf h, upTreeLeafReaches embR actR H y)
    have hEq : liveProb IC (fun H ↦ ∀ l : BinLeaf (h + 1), ¬ upTreeLeafReaches emb leafAct H l) =
        liveProb IC (fun H ↦ PL H ∧ PR H) := by
      refine liveProb_congr IC fun H ↦ ?_
      constructor
      · intro hall
        refine ⟨?_, ?_⟩
        · rintro ⟨hedge, x, hx⟩; exact hall (.l x) ⟨hx, hedge⟩
        · rintro ⟨hedge, y, hy⟩; exact hall (.r y) ⟨hy, hedge⟩
      · rintro ⟨hL, hR⟩ l
        cases l with
        | l x => rintro ⟨hx, hedge⟩; exact hL ⟨hedge, x, hx⟩
        | r y => rintro ⟨hy, hedge⟩; exact hR ⟨hedge, y, hy⟩
    have hIL := hI.left
    have hIR := hI.right
    have hdepL : DependsOnlyOnEdges
        (insert (emb (.left (treeRoot h)), emb .root) (upTreeTotalSupport embL suppL)) PL := by
      intro H₁ H₂ hEq'
      have he := hEq' (emb (.left (treeRoot h)), emb .root) (Finset.mem_insert_self _ _)
      have hex : (∃ x, upTreeLeafReaches embL actL H₁ x) ↔
          (∃ x, upTreeLeafReaches embL actL H₂ x) := by
        refine exists_congr fun x ↦ eq_iff_iff.mp
          (upTreeLeafReaches_depends embL suppL actL hIL.leaf_dep x H₁ H₂
            fun e hme ↦ hEq' e (Finset.mem_insert_of_mem hme))
      simp only [PL, he, hex]
    have hdepR : DependsOnlyOnEdges
        (insert (emb (.right (treeRoot h)), emb .root) (upTreeTotalSupport embR suppR)) PR := by
      intro H₁ H₂ hEq'
      have he := hEq' (emb (.right (treeRoot h)), emb .root) (Finset.mem_insert_self _ _)
      have hex : (∃ y, upTreeLeafReaches embR actR H₁ y) ↔
          (∃ y, upTreeLeafReaches embR actR H₂ y) := by
        refine exists_congr fun y ↦ eq_iff_iff.mp
          (upTreeLeafReaches_depends embR suppR actR hIR.leaf_dep y H₁ H₂
            fun e hme ↦ hEq' e (Finset.mem_insert_of_mem hme))
      simp only [PR, he, hex]
    rw [hEq, liveProb_and_of_disjoint_support IC (disjoint_left_right_support hI) hdepL hdepR]
    have hPL : liveProb IC PL = 1 - p + p * qRec p p₀ h := by
      rw [show PL = (fun H ↦ ¬ (H.Adj (emb (.left (treeRoot h))) (emb .root) ∧
            ∃ x : BinLeaf h, upTreeLeafReaches embL actL H x)) from rfl, liveProb_not]
      have hdepE : DependsOnlyOnEdges {(emb (.left (treeRoot h)), emb .root)}
          (fun H : Digraph V ↦ H.Adj (emb (.left (treeRoot h))) (emb .root)) :=
        fun _ _ hEq' ↦ propext (hEq' _ (Finset.mem_singleton_self _))
      have hdepSub : DependsOnlyOnEdges (upTreeTotalSupport embL suppL)
          (fun H : Digraph V ↦ ∃ x : BinLeaf h, upTreeLeafReaches embL actL H x) :=
        fun H₁ H₂ hEq' ↦ propext (exists_congr fun x ↦
          eq_iff_iff.mp (upTreeLeafReaches_depends embL suppL actL hIL.leaf_dep x H₁ H₂ hEq'))
      rw [liveProb_and_of_disjoint_support IC (disjoint_rootEdge_leftSub hI) hdepE hdepSub,
        liveProb_edge, hI.tree_prob _ _ (Or.inl ⟨rfl, rfl⟩)]
      have hnot : liveProb IC (fun H ↦ ∃ x : BinLeaf h, upTreeLeafReaches embL actL H x) =
          1 - qRec p p₀ h := by
        have h1 : liveProb IC (fun H ↦ ∀ x : BinLeaf h, ¬ upTreeLeafReaches embL actL H x) =
            1 - liveProb IC (fun H ↦ ∃ x : BinLeaf h, upTreeLeafReaches embL actL H x) := by
          rw [← liveProb_not]
          exact liveProb_congr IC fun _ ↦ by push Not; rfl
        linarith [liveProb_upTree_not_reach IC hIL]
      rw [hnot]; ring
    have hPR : liveProb IC PR = 1 - p + p * qRec p p₀ h := by
      rw [show PR = (fun H ↦ ¬ (H.Adj (emb (.right (treeRoot h))) (emb .root) ∧
            ∃ y : BinLeaf h, upTreeLeafReaches embR actR H y)) from rfl, liveProb_not]
      have hdepE : DependsOnlyOnEdges {(emb (.right (treeRoot h)), emb .root)}
          (fun H : Digraph V ↦ H.Adj (emb (.right (treeRoot h))) (emb .root)) :=
        fun _ _ hEq' ↦ propext (hEq' _ (Finset.mem_singleton_self _))
      have hdepSub : DependsOnlyOnEdges (upTreeTotalSupport embR suppR)
          (fun H : Digraph V ↦ ∃ y : BinLeaf h, upTreeLeafReaches embR actR H y) :=
        fun H₁ H₂ hEq' ↦ propext (exists_congr fun y ↦
          eq_iff_iff.mp (upTreeLeafReaches_depends embR suppR actR hIR.leaf_dep y H₁ H₂ hEq'))
      rw [liveProb_and_of_disjoint_support IC (disjoint_rootEdge_rightSub hI) hdepE hdepSub,
        liveProb_edge, hI.tree_prob _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))]
      have hnot : liveProb IC (fun H ↦ ∃ y : BinLeaf h, upTreeLeafReaches embR actR H y) =
          1 - qRec p p₀ h := by
        have h1 : liveProb IC (fun H ↦ ∀ y : BinLeaf h, ¬ upTreeLeafReaches embR actR H y) =
            1 - liveProb IC (fun H ↦ ∃ y : BinLeaf h, upTreeLeafReaches embR actR H y) := by
          rw [← liveProb_not]
          exact liveProb_congr IC fun _ ↦ by push Not; rfl
        linarith [liveProb_upTree_not_reach IC hIR]
      rw [hnot]; ring
    rw [hPL, hPR]
    simp only [qRec]; ring

/-- Probability that the left child reaches the root equals `p * (1 - qRec p p₀ h)`. -/
theorem liveProb_upTree_leftChild_reach {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {h : ℕ} {emb : BinTreeNode (h + 1) → V}
    {leafSupp : BinLeaf (h + 1) → Finset (V × V)}
    {leafAct : BinLeaf (h + 1) → Digraph V → Prop} {p p₀ : ℝ}
    (hI : UpTreeIndep IC emb leafSupp leafAct p p₀) :
    liveProb IC (fun H ↦ ∃ x : BinLeaf h, upTreeLeafReaches emb leafAct H (.l x)) =
      p * (1 - qRec p p₀ h) := by
  let embL := fun u : BinTreeNode h ↦ emb (.left u)
  let suppL := fun x : BinLeaf h ↦ leafSupp (.l x)
  let actL := fun x : BinLeaf h ↦ leafAct (.l x)
  have hIL := hI.left
  have hEq : liveProb IC (fun H ↦ ∃ x : BinLeaf h, upTreeLeafReaches emb leafAct H (.l x)) =
      liveProb IC (fun H ↦ H.Adj (emb (.left (treeRoot h))) (emb .root) ∧
        ∃ x : BinLeaf h, upTreeLeafReaches embL actL H x) := by
    refine liveProb_congr IC fun H ↦ ?_
    constructor
    · rintro ⟨x, hx, hedge⟩; exact ⟨hedge, x, hx⟩
    · rintro ⟨hedge, x, hx⟩; exact ⟨x, hx, hedge⟩
  have hdepE : DependsOnlyOnEdges {(emb (.left (treeRoot h)), emb .root)}
      (fun H : Digraph V ↦ H.Adj (emb (.left (treeRoot h))) (emb .root)) :=
    fun _ _ hEq' ↦ propext (hEq' _ (Finset.mem_singleton_self _))
  have hdepSub : DependsOnlyOnEdges (upTreeTotalSupport embL suppL)
      (fun H : Digraph V ↦ ∃ x : BinLeaf h, upTreeLeafReaches embL actL H x) :=
    fun H₁ H₂ hEq' ↦ propext (exists_congr fun x ↦
      eq_iff_iff.mp (upTreeLeafReaches_depends embL suppL actL hIL.leaf_dep x H₁ H₂ hEq'))
  rw [hEq, liveProb_and_of_disjoint_support IC (disjoint_rootEdge_leftSub hI) hdepE hdepSub,
    liveProb_edge, hI.tree_prob _ _ (Or.inl ⟨rfl, rfl⟩)]
  have h1 : liveProb IC (fun H ↦ ∀ x : BinLeaf h, ¬ upTreeLeafReaches embL actL H x) =
      1 - liveProb IC (fun H ↦ ∃ x : BinLeaf h, upTreeLeafReaches embL actL H x) := by
    rw [← liveProb_not]
    exact liveProb_congr IC fun _ ↦ by push Not; rfl
  have hq := liveProb_upTree_not_reach IC hIL
  congr 1; linarith

/-- Probability that the right child reaches the root equals `p * (1 - qRec p p₀ h)`. -/
theorem liveProb_upTree_rightChild_reach {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {h : ℕ} {emb : BinTreeNode (h + 1) → V}
    {leafSupp : BinLeaf (h + 1) → Finset (V × V)}
    {leafAct : BinLeaf (h + 1) → Digraph V → Prop} {p p₀ : ℝ}
    (hI : UpTreeIndep IC emb leafSupp leafAct p p₀) :
    liveProb IC (fun H ↦ ∃ x : BinLeaf h, upTreeLeafReaches emb leafAct H (.r x)) =
      p * (1 - qRec p p₀ h) := by
  let embR := fun u : BinTreeNode h ↦ emb (.right u)
  let suppR := fun x : BinLeaf h ↦ leafSupp (.r x)
  let actR := fun x : BinLeaf h ↦ leafAct (.r x)
  have hIR := hI.right
  have hEq : liveProb IC (fun H ↦ ∃ x : BinLeaf h, upTreeLeafReaches emb leafAct H (.r x)) =
      liveProb IC (fun H ↦ H.Adj (emb (.right (treeRoot h))) (emb .root) ∧
        ∃ x : BinLeaf h, upTreeLeafReaches embR actR H x) := by
    refine liveProb_congr IC fun H ↦ ?_
    constructor
    · rintro ⟨x, hx, hedge⟩; exact ⟨hedge, x, hx⟩
    · rintro ⟨hedge, x, hx⟩; exact ⟨x, hx, hedge⟩
  have hdepE : DependsOnlyOnEdges {(emb (.right (treeRoot h)), emb .root)}
      (fun H : Digraph V ↦ H.Adj (emb (.right (treeRoot h))) (emb .root)) :=
    fun _ _ hEq' ↦ propext (hEq' _ (Finset.mem_singleton_self _))
  have hdepSub : DependsOnlyOnEdges (upTreeTotalSupport embR suppR)
      (fun H : Digraph V ↦ ∃ x : BinLeaf h, upTreeLeafReaches embR actR H x) :=
    fun H₁ H₂ hEq' ↦ propext (exists_congr fun x ↦
      eq_iff_iff.mp (upTreeLeafReaches_depends embR suppR actR hIR.leaf_dep x H₁ H₂ hEq'))
  rw [hEq, liveProb_and_of_disjoint_support IC (disjoint_rootEdge_rightSub hI) hdepE hdepSub,
    liveProb_edge, hI.tree_prob _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))]
  have h1 : liveProb IC (fun H ↦ ∀ x : BinLeaf h, ¬ upTreeLeafReaches embR actR H x) =
      1 - liveProb IC (fun H ↦ ∃ x : BinLeaf h, upTreeLeafReaches embR actR H x) := by
    rw [← liveProb_not]
    exact liveProb_congr IC fun _ ↦ by push Not; rfl
  have hq := liveProb_upTree_not_reach IC hIR
  congr 1; linarith

/-- Exact probability that a specific leaf `l` is the **unique** active leaf reaching the root:
`P(l reaches root and no other leaf l' ≠ l does) = rRec p p₀ h / 2^h`. -/
theorem liveProb_upTree_only_leaf {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) :
    ∀ {h : ℕ} {emb : BinTreeNode h → V} {leafSupp : BinLeaf h → Finset (V × V)}
      {leafAct : BinLeaf h → Digraph V → Prop} {p p₀ : ℝ},
      UpTreeIndep IC emb leafSupp leafAct p p₀ →
      ∀ l : BinLeaf h,
        liveProb IC (fun H ↦ upTreeLeafReaches emb leafAct H l ∧
          ∀ l' : BinLeaf h, l' ≠ l → ¬ upTreeLeafReaches emb leafAct H l') =
          rRec p p₀ h / (2 : ℝ) ^ h
  | 0, emb, _, leafAct, _, _, hI, .here => by
    have hcongr : liveProb IC (fun H ↦ upTreeLeafReaches emb leafAct H .here ∧
          ∀ l' : BinLeaf 0, l' ≠ .here → ¬ upTreeLeafReaches emb leafAct H l') =
        liveProb IC (leafAct .here) := by
      refine liveProb_congr IC fun H ↦ ?_
      simp only [upTreeLeafReaches, and_iff_left_iff_imp]
      intro _ l' hl'; cases l'; exact False.elim (hl' rfl)
    rw [hcongr, hI.leaf_prob]
    simp [rRec]
  | h + 1, emb, leafSupp, leafAct, p, p₀, hI, .l x => by
    let embL := fun u : BinTreeNode h ↦ emb (.left u)
    let embR := fun u : BinTreeNode h ↦ emb (.right u)
    let suppL := fun y : BinLeaf h ↦ leafSupp (.l y)
    let suppR := fun y : BinLeaf h ↦ leafSupp (.r y)
    let actL := fun y : BinLeaf h ↦ leafAct (.l y)
    let actR := fun y : BinLeaf h ↦ leafAct (.r y)
    have hIL := hI.left
    have hIR := hI.right
    let PL : Digraph V → Prop := fun H ↦
      H.Adj (emb (.left (treeRoot h))) (emb .root) ∧
        (upTreeLeafReaches embL actL H x ∧
          ∀ x' : BinLeaf h, x' ≠ x → ¬ upTreeLeafReaches embL actL H x')
    let PR : Digraph V → Prop := fun H ↦
      ¬ (H.Adj (emb (.right (treeRoot h))) (emb .root) ∧
        ∃ y : BinLeaf h, upTreeLeafReaches embR actR H y)
    have hEq : liveProb IC (fun H ↦ upTreeLeafReaches emb leafAct H (.l x) ∧
          ∀ l' : BinLeaf (h + 1), l' ≠ .l x → ¬ upTreeLeafReaches emb leafAct H l') =
        liveProb IC (fun H ↦ PL H ∧ PR H) := by
      refine liveProb_congr IC fun H ↦ ?_
      constructor
      · rintro ⟨⟨hx, hedge⟩, hother⟩
        refine ⟨⟨hedge, hx, fun x' hx' hreach ↦
          hother (.l x') (fun hEq ↦ hx' (by injection hEq)) ⟨hreach, hedge⟩⟩, ?_⟩
        rintro ⟨hedgeR, y, hy⟩
        exact hother (.r y) (by simp) ⟨hy, hedgeR⟩
      · rintro ⟨⟨hedge, hx, hotherL⟩, hR⟩
        refine ⟨⟨hx, hedge⟩, fun l' hl' ↦ ?_⟩
        cases l' with
        | l x' =>
          rintro ⟨hx', _⟩
          exact hotherL x' (fun hEq ↦ hl' (congrArg BinLeaf.l hEq)) hx'
        | r y =>
          rintro ⟨hy, hedgeR⟩
          exact hR ⟨hedgeR, y, hy⟩
    have hdepL : DependsOnlyOnEdges
        (insert (emb (.left (treeRoot h)), emb .root) (upTreeTotalSupport embL suppL)) PL := by
      intro H₁ H₂ hEq'
      have he := hEq' (emb (.left (treeRoot h)), emb .root) (Finset.mem_insert_self _ _)
      have hsub : ∀ y, upTreeLeafReaches embL actL H₁ y ↔ upTreeLeafReaches embL actL H₂ y :=
        fun y ↦ eq_iff_iff.mp (upTreeLeafReaches_depends embL suppL actL hIL.leaf_dep y H₁ H₂
          fun e hme ↦ hEq' e (Finset.mem_insert_of_mem hme))
      simp only [PL, he, hsub]
    have hdepR : DependsOnlyOnEdges
        (insert (emb (.right (treeRoot h)), emb .root) (upTreeTotalSupport embR suppR)) PR := by
      intro H₁ H₂ hEq'
      have he := hEq' (emb (.right (treeRoot h)), emb .root) (Finset.mem_insert_self _ _)
      have hsub : ∀ y, upTreeLeafReaches embR actR H₁ y ↔ upTreeLeafReaches embR actR H₂ y :=
        fun y ↦ eq_iff_iff.mp (upTreeLeafReaches_depends embR suppR actR hIR.leaf_dep y H₁ H₂
          fun e hme ↦ hEq' e (Finset.mem_insert_of_mem hme))
      simp only [PR, he, hsub]
    rw [hEq, liveProb_and_of_disjoint_support IC (disjoint_left_right_support hI) hdepL hdepR]
    have hPL : liveProb IC PL = p * (rRec p p₀ h / (2 : ℝ) ^ h) := by
      have hdepE : DependsOnlyOnEdges {(emb (.left (treeRoot h)), emb .root)}
          (fun H : Digraph V ↦ H.Adj (emb (.left (treeRoot h))) (emb .root)) :=
        fun _ _ hEq' ↦ propext (hEq' _ (Finset.mem_singleton_self _))
      have hdepSub : DependsOnlyOnEdges (upTreeTotalSupport embL suppL)
          (fun H : Digraph V ↦ upTreeLeafReaches embL actL H x ∧
            ∀ x' : BinLeaf h, x' ≠ x → ¬ upTreeLeafReaches embL actL H x') := by
        intro H₁ H₂ hEq'
        have hsub : ∀ y, upTreeLeafReaches embL actL H₁ y ↔ upTreeLeafReaches embL actL H₂ y :=
          fun y ↦ eq_iff_iff.mp
            (upTreeLeafReaches_depends embL suppL actL hIL.leaf_dep y H₁ H₂ hEq')
        simp only [hsub]
      rw [liveProb_and_of_disjoint_support IC (disjoint_rootEdge_leftSub hI) hdepE hdepSub,
        liveProb_edge, hI.tree_prob _ _ (Or.inl ⟨rfl, rfl⟩),
        liveProb_upTree_only_leaf IC hIL x]
    have hPR : liveProb IC PR = 1 - p + p * qRec p p₀ h := by
      have hPR' : liveProb IC PR = 1 - liveProb IC
          (fun H ↦ ∃ y : BinLeaf h, upTreeLeafReaches emb leafAct H (.r y)) := by
        rw [show PR = (fun H ↦ ¬ (H.Adj (emb (.right (treeRoot h))) (emb .root) ∧
              ∃ y : BinLeaf h, upTreeLeafReaches embR actR H y)) from rfl, liveProb_not]
        congr 1
        refine liveProb_congr IC fun H ↦ ?_
        constructor
        · rintro ⟨hedge, y, hy⟩; exact ⟨y, hy, hedge⟩
        · rintro ⟨y, hy, hedge⟩; exact ⟨hedge, y, hy⟩
      rw [hPR', liveProb_upTree_rightChild_reach IC hI]; ring
    rw [hPL, hPR]
    simp only [rRec, pow_succ]
    ring
  | h + 1, emb, leafSupp, leafAct, p, p₀, hI, .r x => by
    let embL := fun u : BinTreeNode h ↦ emb (.left u)
    let embR := fun u : BinTreeNode h ↦ emb (.right u)
    let suppL := fun y : BinLeaf h ↦ leafSupp (.l y)
    let suppR := fun y : BinLeaf h ↦ leafSupp (.r y)
    let actL := fun y : BinLeaf h ↦ leafAct (.l y)
    let actR := fun y : BinLeaf h ↦ leafAct (.r y)
    have hIL := hI.left
    have hIR := hI.right
    let PL : Digraph V → Prop := fun H ↦
      ¬ (H.Adj (emb (.left (treeRoot h))) (emb .root) ∧
        ∃ y : BinLeaf h, upTreeLeafReaches embL actL H y)
    let PR : Digraph V → Prop := fun H ↦
      H.Adj (emb (.right (treeRoot h))) (emb .root) ∧
        (upTreeLeafReaches embR actR H x ∧
          ∀ x' : BinLeaf h, x' ≠ x → ¬ upTreeLeafReaches embR actR H x')
    have hEq : liveProb IC (fun H ↦ upTreeLeafReaches emb leafAct H (.r x) ∧
          ∀ l' : BinLeaf (h + 1), l' ≠ .r x → ¬ upTreeLeafReaches emb leafAct H l') =
        liveProb IC (fun H ↦ PL H ∧ PR H) := by
      refine liveProb_congr IC fun H ↦ ?_
      constructor
      · rintro ⟨⟨hx, hedge⟩, hother⟩
        refine ⟨?_, ⟨hedge, hx, fun x' hx' hreach ↦
          hother (.r x') (fun hEq ↦ hx' (by injection hEq)) ⟨hreach, hedge⟩⟩⟩
        rintro ⟨hedgeL, y, hy⟩
        exact hother (.l y) (by simp) ⟨hy, hedgeL⟩
      · rintro ⟨hL, ⟨hedge, hx, hotherR⟩⟩
        refine ⟨⟨hx, hedge⟩, fun l' hl' ↦ ?_⟩
        cases l' with
        | l y =>
          rintro ⟨hy, hedgeL⟩
          exact hL ⟨hedgeL, y, hy⟩
        | r x' =>
          rintro ⟨hx', _⟩
          exact hotherR x' (fun hEq ↦ hl' (congrArg BinLeaf.r hEq)) hx'
    have hdepL : DependsOnlyOnEdges
        (insert (emb (.left (treeRoot h)), emb .root) (upTreeTotalSupport embL suppL)) PL := by
      intro H₁ H₂ hEq'
      have he := hEq' (emb (.left (treeRoot h)), emb .root) (Finset.mem_insert_self _ _)
      have hsub : ∀ y, upTreeLeafReaches embL actL H₁ y ↔ upTreeLeafReaches embL actL H₂ y :=
        fun y ↦ eq_iff_iff.mp (upTreeLeafReaches_depends embL suppL actL hIL.leaf_dep y H₁ H₂
          fun e hme ↦ hEq' e (Finset.mem_insert_of_mem hme))
      simp only [PL, he, hsub]
    have hdepR : DependsOnlyOnEdges
        (insert (emb (.right (treeRoot h)), emb .root) (upTreeTotalSupport embR suppR)) PR := by
      intro H₁ H₂ hEq'
      have he := hEq' (emb (.right (treeRoot h)), emb .root) (Finset.mem_insert_self _ _)
      have hsub : ∀ y, upTreeLeafReaches embR actR H₁ y ↔ upTreeLeafReaches embR actR H₂ y :=
        fun y ↦ eq_iff_iff.mp (upTreeLeafReaches_depends embR suppR actR hIR.leaf_dep y H₁ H₂
          fun e hme ↦ hEq' e (Finset.mem_insert_of_mem hme))
      simp only [PR, he, hsub]
    rw [hEq, liveProb_and_of_disjoint_support IC (disjoint_left_right_support hI) hdepL hdepR]
    have hPL : liveProb IC PL = 1 - p + p * qRec p p₀ h := by
      have hPL' : liveProb IC PL = 1 - liveProb IC
          (fun H ↦ ∃ y : BinLeaf h, upTreeLeafReaches emb leafAct H (.l y)) := by
        rw [show PL = (fun H ↦ ¬ (H.Adj (emb (.left (treeRoot h))) (emb .root) ∧
              ∃ y : BinLeaf h, upTreeLeafReaches embL actL H y)) from rfl, liveProb_not]
        congr 1
        refine liveProb_congr IC fun H ↦ ?_
        constructor
        · rintro ⟨hedge, y, hy⟩; exact ⟨y, hy, hedge⟩
        · rintro ⟨y, hy, hedge⟩; exact ⟨hedge, y, hy⟩
      rw [hPL', liveProb_upTree_leftChild_reach IC hI]; ring
    have hPR : liveProb IC PR = p * (rRec p p₀ h / (2 : ℝ) ^ h) := by
      have hdepE : DependsOnlyOnEdges {(emb (.right (treeRoot h)), emb .root)}
          (fun H : Digraph V ↦ H.Adj (emb (.right (treeRoot h))) (emb .root)) :=
        fun _ _ hEq' ↦ propext (hEq' _ (Finset.mem_singleton_self _))
      have hdepSub : DependsOnlyOnEdges (upTreeTotalSupport embR suppR)
          (fun H : Digraph V ↦ upTreeLeafReaches embR actR H x ∧
            ∀ x' : BinLeaf h, x' ≠ x → ¬ upTreeLeafReaches embR actR H x') := by
        intro H₁ H₂ hEq'
        have hsub : ∀ y, upTreeLeafReaches embR actR H₁ y ↔ upTreeLeafReaches embR actR H₂ y :=
          fun y ↦ eq_iff_iff.mp
            (upTreeLeafReaches_depends embR suppR actR hIR.leaf_dep y H₁ H₂ hEq')
        simp only [hsub]
      rw [liveProb_and_of_disjoint_support IC (disjoint_rootEdge_rightSub hI) hdepE hdepSub,
        liveProb_edge, hI.tree_prob _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        liveProb_upTree_only_leaf IC hIR x]
    rw [hPL, hPR]
    simp only [rRec, pow_succ]
    ring

/-- Exact probability that **exactly one** leaf reaches the root:
`P(∃! l, reaches l) = rRec p p₀ h`. -/
theorem liveProb_upTree_unique_leaf {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {h : ℕ} {emb : BinTreeNode h → V}
    {leafSupp : BinLeaf h → Finset (V × V)} {leafAct : BinLeaf h → Digraph V → Prop}
    {p p₀ : ℝ} (hI : UpTreeIndep IC emb leafSupp leafAct p p₀) :
    liveProb IC (fun H ↦ ∃! l : BinLeaf h, upTreeLeafReaches emb leafAct H l) = rRec p p₀ h := by
  have hEq : liveProb IC (fun H ↦ ∃! l : BinLeaf h, upTreeLeafReaches emb leafAct H l) =
      liveProb IC (fun H ↦ ∃ l ∈ (Finset.univ : Finset (BinLeaf h)),
        upTreeLeafReaches emb leafAct H l ∧
          ∀ l' : BinLeaf h, l' ≠ l → ¬ upTreeLeafReaches emb leafAct H l') := by
    refine liveProb_congr IC fun H ↦ ?_
    simp only [ExistsUnique, Finset.mem_univ, true_and]
    refine exists_congr fun l ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro h l' hne hr; exact hne (h l' hr)
    · intro h l' hr; by_contra hne; exact h l' hne hr
  rw [hEq, liveProb_exists_of_pairwiseDisjoint]
  · simp_rw [liveProb_upTree_only_leaf IC hI]
    rw [Finset.sum_const, Finset.card_univ, card_binLeaf h, nsmul_eq_mul]
    have h2 : ((2 : ℝ) ^ h) ≠ 0 := by positivity
    push_cast
    field_simp [h2]
  · intro l₁ _ l₂ _ hne H ⟨⟨hr₁, _⟩, ⟨_, hnot₂⟩⟩
    exact hnot₂ l₁ hne hr₁

end UpTreeCalculus

/-! ## Certified Bounds at `p = 3/4` (`λ = 7` Exact) -/

section NumericalBounds

/-- At `p = 3/4` and maximum total degree `d = 3`, `(1 - 3/4)^(-3/2) - 1 = 7` exactly. -/
theorem effectiveDegree_threeQuarters_three :
    (1 - (3 / 4 : ℝ)) ^ (-((3 : ℝ) / 2)) - 1 = 7 := by
  have h1 : (1 - (3 / 4 : ℝ)) = (2 : ℝ) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [h1, ← Real.rpow_mul (by norm_num)]
  have hexp : (-2 : ℝ) * -((3 : ℝ) / 2) = (3 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  norm_num

/-- Certified lower bound `1 / 160 < φ(7)`. -/
theorem phi_seven_gt : (1 / 160 : ℝ) < phi 7 := by
  rw [phi_eq_div]
  have he1 : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he7 : Real.exp 7 < (1100 : ℝ) := by
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [h7]
    calc (Real.exp 1) ^ 7 < (2.7183 : ℝ) ^ 7 := by gcongr
      _ < 1100 := by norm_num
  have hden : 0 < Real.exp 7 - 1 := by
    linarith [Real.add_one_lt_exp (show (7 : ℝ) ≠ 0 by norm_num)]
  rw [div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- Certified lower bound `1 / 200 < 1 - exp(-φ(7))`. -/
theorem approxFactor_seven_gt : (1 / 200 : ℝ) < approxFactor 7 := by
  rw [approxFactor_eq_one_sub_exp]
  have hphi := phi_seven_gt
  have hexp1 : Real.exp (-phi 7) < Real.exp (-(1 / 160 : ℝ)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hexp2 : Real.exp (-(1 / 160 : ℝ)) ≤ 160 / 161 := by
    have hpos : (0 : ℝ) < 1 + 1 / 160 := by norm_num
    have hle : 1 + (1 / 160 : ℝ) ≤ Real.exp (1 / 160) := by
      linarith [Real.add_one_le_exp (1 / 160 : ℝ)]
    have hinv : (Real.exp (1 / 160))⁻¹ ≤ (1 + (1 / 160 : ℝ))⁻¹ :=
      inv_anti₀ hpos hle
    rw [← Real.exp_neg] at hinv
    linarith [show (1 + (1 / 160 : ℝ))⁻¹ = 160 / 161 by norm_num]
  linarith

/-- For `0 < lam ≤ 7`, `φ(7) ≤ φ(lam)` (and hence `1 / 160 < φ(lam)`). -/
theorem phi_ge_phi_seven {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 7) :
    phi 7 ≤ phi lam := by
  rw [phi_eq_div, phi_eq_div]
  have hden1 : 0 < Real.exp lam - 1 := by linarith [Real.add_one_lt_exp hpos.ne']
  have hden2 : 0 < Real.exp 7 - 1 := by
    linarith [Real.add_one_lt_exp (show (7 : ℝ) ≠ 0 by norm_num)]
  rcases eq_or_lt_of_le hle with rfl | _
  · exact le_rfl
  · rw [div_le_div_iff₀ hden2 hden1]
    have hconv : Real.exp lam ≤ 1 + (lam / 7) * (Real.exp 7 - 1) := by
      have ht0 : 0 ≤ lam / 7 := by positivity
      have ht1 : 0 ≤ 1 - lam / 7 := by linarith
      have hsum : (1 - lam / 7) + lam / 7 = 1 := by ring
      have hcx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (7 : ℝ)) ht1 ht0 hsum
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hcx
      have harg : lam / 7 * 7 = lam := by ring
      rw [harg] at hcx
      linarith
    nlinarith

/-- For `0 < lam ≤ 7`, `1 / 200 < approxFactor lam`. -/
theorem approxFactor_gt_of_le_seven {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 7) :
    (1 / 200 : ℝ) < approxFactor lam := by
  have hphi := phi_ge_phi_seven hpos hle
  have hapx : approxFactor 7 ≤ approxFactor lam := by
    rw [approxFactor_eq_one_sub_exp, approxFactor_eq_one_sub_exp]
    have : Real.exp (-phi lam) ≤ Real.exp (-phi 7) := Real.exp_le_exp.mpr (by linarith)
    linarith
  exact lt_of_lt_of_le approxFactor_seven_gt hapx

/-- Nonnegativity of `qRec` when `0 ≤ p ≤ 1` and `p₀ ≤ 1`. -/
theorem qRec_nonneg {p p₀ : ℝ} (hp0 : p₀ ≤ 1) : ∀ h : ℕ, 0 ≤ qRec p p₀ h
  | 0 => by simp only [qRec]; linarith
  | _ + 1 => sq_nonneg _

/-- Upper bound `qRec p p₀ h ≤ 1` when `0 ≤ p ≤ 1` and `0 ≤ p₀ ≤ 1`. -/
theorem qRec_le_one {p p₀ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ p₀) (hq1 : p₀ ≤ 1) :
    ∀ h : ℕ, qRec p p₀ h ≤ 1
  | 0 => by simp only [qRec]; linarith
  | h + 1 => by
    have ih := qRec_le_one hp0 hp1 hq0 hq1 h
    have hnn := qRec_nonneg (p := p) hq1 h
    have hs0 : 0 ≤ 1 - p + p * qRec p p₀ h := by nlinarith
    have hs1 : 1 - p + p * qRec p p₀ h ≤ 1 := by nlinarith
    simp only [qRec]
    nlinarith

/-- Nonnegativity of `rRec` when `0 ≤ p ≤ 1` and `0 ≤ p₀ ≤ 1`. -/
theorem rRec_nonneg {p p₀ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ p₀) (hq1 : p₀ ≤ 1) :
    ∀ h : ℕ, 0 ≤ rRec p p₀ h
  | 0 => hq0
  | h + 1 => by
    have ih := rRec_nonneg hp0 hp1 hq0 hq1 h
    have hqn := qRec_nonneg (p := p) hq1 h
    have hs0 : 0 ≤ 1 - p + p * qRec p p₀ h := by nlinarith
    have hpr : 0 ≤ p * rRec p p₀ h := mul_nonneg hp0 ih
    simp only [rRec]
    nlinarith

/-- For `p = p₀ = 3/4`, `qRec (3/4) (3/4) h ≤ 1/4` for all `h`. -/
theorem qRec_threeQuarters_le : ∀ h : ℕ, qRec (3 / 4) (3 / 4) h ≤ 1 / 4
  | 0 => by norm_num [qRec]
  | h + 1 => by
    have ih := qRec_threeQuarters_le h
    have hnn := qRec_nonneg (p := (3 / 4 : ℝ)) (p₀ := (3 / 4 : ℝ)) (by norm_num) h
    simp only [qRec]
    nlinarith

/-- For `p = p₀ = 3/4`, `rRec (3/4) (3/4) h ≤ (3/4) * (21/32)^h` for all `h`. -/
theorem rRec_threeQuarters_le : ∀ h : ℕ, rRec (3 / 4) (3 / 4) h ≤ (3 / 4) * (21 / 32) ^ h
  | 0 => by norm_num [rRec]
  | h + 1 => by
    have ih := rRec_threeQuarters_le h
    have hq := qRec_threeQuarters_le h
    have hrk := rRec_nonneg (p := (3 / 4 : ℝ)) (p₀ := (3 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    simp only [rRec, pow_succ]
    nlinarith

/-- Note on `main.tex:413`: the literal positive-exponent expression `(1 - p_u)^{d_u/2} - 1` is
strictly negative whenever `p_u ∈ (0, 1)` and `d_u ≥ 1`. -/
theorem effectiveDegree_literal_neg {p : ℝ} {d : ℕ} (hp0 : 0 < p) (hp1 : p < 1) (hd : 1 ≤ d) :
    (1 - p) ^ ((d : ℝ) / 2) - 1 < 0 := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hd0 : 0 < (d : ℝ) / 2 := by positivity
  have hlt : (1 - p) ^ ((d : ℝ) / 2) < 1 := Real.rpow_lt_one h1p0.le h1p1 hd0
  linarith

end NumericalBounds

end Papers.arxiv_2410_19205
