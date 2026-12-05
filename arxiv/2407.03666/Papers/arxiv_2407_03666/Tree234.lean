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

public import Papers.arxiv_2407_03666.BSTModel
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Tauto

/-!
# 2-3-4 Trees with Linear-Height Split and Inverted-Spine Finger Encoding

This module implements balanced 2-3-4 search trees (`Tree234`) together with:
- Standard binary encoding `Tree234.toBT` into Mathlib's `BinaryTree`,
- Height-preserving `joinLeftAux` and `joinRightAux` with linear height-difference `BSTReconfig`
  and node-potential bounds,
- Exact `O(h)` telescoping `split234` (preserving `height ≤ h`),
- Construction `Tree234.ofFinset` from any finite set of keys,
- Inverted-spine finger encoding (`peelLeft`, `invertLeft`, `peelRight`, `invertRight`,
  `toFingerBT`) and spine zippers (`LeftFrame`, `RightFrame`) used in `FingerSplitTree.lean` to
  prove Demaine et al.'s Lemma 2.3 (`lem:bsttogeometry`).

## Main definitions

- `Tree234`, `SizedTree`: 2-3-4 search trees and height-annotated trees.
- `Tree234.Is234`, `Tree234.size`, `Tree234.psi`, `Tree234.toBT`.
- `Tree234.joinLeftAux`, `Tree234.joinRightAux`, `Tree234.split234`, `Tree234.ofFinset`.
- `Tree234.peelLeft`, `Tree234.invertLeft`, `Tree234.peelRight`, `Tree234.invertRight`,
  `Tree234.toFingerBT`, `LeftFrame`, `RightFrame`.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

/-- A 2-3-4 search tree storing 1, 2, or 3 keys per internal node. -/
public inductive Tree234 (α : Type*) : Type _
  | leaf : Tree234 α
  | node2 (a : α) (t₁ t₂ : Tree234 α) : Tree234 α
  | node3 (a b : α) (t₁ t₂ t₃ : Tree234 α) : Tree234 α
  | node4 (a b c : α) (t₁ t₂ t₃ t₄ : Tree234 α) : Tree234 α
  deriving DecidableEq, Repr

/-- A 2-3-4 tree paired with its uniform height. -/
@[ext]
public structure SizedTree (α : Type*) where
  /-- Uniform height of the tree. -/
  height : ℕ
  /-- Underlying 2-3-4 tree. -/
  tree : Tree234 α
  deriving DecidableEq, Repr

namespace Tree234

section Basic

variable {α : Type*}

/-- Number of keys stored in a `Tree234`. -/
@[expose]
public def size : Tree234 α → ℕ
  | .leaf => 0
  | .node2 _ t₁ t₂ => 1 + t₁.size + t₂.size
  | .node3 _ _ t₁ t₂ t₃ => 2 + t₁.size + t₂.size + t₃.size
  | .node4 _ _ _ t₁ t₂ t₃ t₄ => 3 + t₁.size + t₂.size + t₃.size + t₄.size

/-- Structural node potential: `2` per 2-node, `1` per 3-node, `0` per 4-node. -/
@[expose]
public def psi : Tree234 α → ℕ
  | .leaf => 0
  | .node2 _ t₁ t₂ => 2 + t₁.psi + t₂.psi
  | .node3 _ _ t₁ t₂ t₃ => 1 + t₁.psi + t₂.psi + t₃.psi
  | .node4 _ _ _ t₁ t₂ t₃ t₄ => t₁.psi + t₂.psi + t₃.psi + t₄.psi

/-- `psi` of a leaf is `0`. -/
@[simp] public theorem psi_leaf : (Tree234.leaf : Tree234 α).psi = 0 := rfl
/-- `psi` of a 2-node. -/
@[simp] public theorem psi_node2 (a : α) (t₁ t₂ : Tree234 α) :
    (Tree234.node2 a t₁ t₂).psi = 2 + t₁.psi + t₂.psi := rfl
/-- `psi` of a 3-node. -/
@[simp] public theorem psi_node3 (a b : α) (t₁ t₂ t₃ : Tree234 α) :
    (Tree234.node3 a b t₁ t₂ t₃).psi = 1 + t₁.psi + t₂.psi + t₃.psi := rfl
/-- `psi` of a 4-node. -/
@[simp] public theorem psi_node4 (a b c : α) (t₁ t₂ t₃ t₄ : Tree234 α) :
    (Tree234.node4 a b c t₁ t₂ t₃ t₄).psi = t₁.psi + t₂.psi + t₃.psi + t₄.psi := rfl

/-- Exact uniform height predicate for a 2-3-4 tree. -/
@[expose]
public def Is234 : ℕ → Tree234 α → Prop
  | 0, .leaf => True
  | h + 1, .node2 _ t₁ t₂ => Is234 h t₁ ∧ Is234 h t₂
  | h + 1, .node3 _ _ t₁ t₂ t₃ => Is234 h t₁ ∧ Is234 h t₂ ∧ Is234 h t₃
  | h + 1, .node4 _ _ _ t₁ t₂ t₃ t₄ => Is234 h t₁ ∧ Is234 h t₂ ∧ Is234 h t₃ ∧ Is234 h t₄
  | _, _ => False

/-- Standard binary search tree encoding of a 2-3-4 tree into `BinaryTree α`. -/
@[expose]
public def toBT : Tree234 α → BinaryTree α
  | .leaf => .nil
  | .node2 a t₁ t₂ => .node a t₁.toBT t₂.toBT
  | .node3 a b t₁ t₂ t₃ => .node a t₁.toBT (.node b t₂.toBT t₃.toBT)
  | .node4 a b c t₁ t₂ t₃ t₄ => .node b (.node a t₁.toBT t₂.toBT) (.node c t₃.toBT t₄.toBT)

/-- `toBT` of a leaf is `.nil`. -/
@[simp] public theorem toBT_leaf : (Tree234.leaf : Tree234 α).toBT = .nil := rfl
/-- `toBT` of a 2-node. -/
@[simp] public theorem toBT_node2 (a : α) (t₁ t₂ : Tree234 α) :
    (Tree234.node2 a t₁ t₂).toBT = .node a t₁.toBT t₂.toBT := rfl
/-- `toBT` of a 3-node. -/
@[simp] public theorem toBT_node3 (a b : α) (t₁ t₂ t₃ : Tree234 α) :
    (Tree234.node3 a b t₁ t₂ t₃).toBT = .node a t₁.toBT (.node b t₂.toBT t₃.toBT) := rfl
/-- `toBT` of a 4-node. -/
@[simp] public theorem toBT_node4 (a b c : α) (t₁ t₂ t₃ t₄ : Tree234 α) :
    (Tree234.node4 a b c t₁ t₂ t₃ t₄).toBT =
      .node b (.node a t₁.toBT t₂.toBT) (.node c t₃.toBT t₄.toBT) := rfl

/-- `psi t ≤ 2 * size t` for every `Tree234`. -/
public theorem psi_le_two_mul_size (t : Tree234 α) : t.psi ≤ 2 * t.size := by
  induction t <;> simp [psi, size] <;> omega

/-- Every `Is234 h` tree has `2 ^ h ≤ t.size + 1`. -/
public theorem two_pow_le_size_add_one {h : ℕ} {t : Tree234 α} (ht : Is234 h t) :
    2 ^ h ≤ t.size + 1 := by
  induction h generalizing t with
  | zero => cases t <;> simp [Is234, size] at ht ⊢
  | succ h ih =>
    cases t with
    | leaf => simp [Is234] at ht
    | node2 _ t₁ t₂ =>
      have h1 := ih ht.1; have h2 := ih ht.2
      simp only [size, pow_succ]; omega
    | node3 _ _ t₁ t₂ t₃ =>
      have h1 := ih ht.1; have h2 := ih ht.2.1; have h3 := ih ht.2.2
      simp only [size, pow_succ]; omega
    | node4 _ _ _ t₁ t₂ t₃ t₄ =>
      have h1 := ih ht.1; have h2 := ih ht.2.1
      simp only [size, pow_succ]; omega

/-- Uniform height is bounded by `Nat.log 2 (t.size + 1)`. -/
public theorem height_le_log {h : ℕ} {t : Tree234 α} (ht : Is234 h t) :
    h ≤ Nat.log 2 (t.size + 1) :=
  Nat.le_log_of_pow_le (by decide) (two_pow_le_size_add_one ht)

/-- `toBT.numNodes = size`. -/
public theorem numNodes_toBT (t : Tree234 α) : t.toBT.numNodes = t.size := by
  induction t <;> simp [toBT, size, BinaryTree.numNodes, *] <;> omega

/-- `Is234 0 t ↔ t = .leaf`. -/
public theorem is234_zero_iff {t : Tree234 α} : Is234 0 t ↔ t = .leaf := by
  cases t <;> simp [Is234]

/-- `size = 0 ↔ t = .leaf`. -/
public theorem size_eq_zero_iff {t : Tree234 α} : t.size = 0 ↔ t = .leaf := by
  cases t <;> simp [size]

end Basic

section LocalReconfig

variable {α : Type*} [LinearOrder α]

/-- Card of `elements t.toBT` equals `t.size` when `Ordered t.toBT`. -/
public theorem card_elements_toBT {t : Tree234 α} (ht : Ordered t.toBT) :
    (elements t.toBT).card = t.size := by
  rw [card_elements ht, numNodes_toBT]

/-- Right-rotation reconfiguration `.node a x (.node b y z) → .node b (.node a x y) z` touching
`{a, b}`. -/
public theorem bstReconfig_rotRight {a b : α} {x y z : BinaryTree α}
    (hsrc : Ordered (.node a x (.node b y z))) :
    BSTReconfig (.node a x (.node b y z)) (.node b (.node a x y) z) {a, b} := by
  obtain ⟨hx, ⟨hy, hz, hyb, hbz⟩, hxa, habz⟩ := hsrc
  have hab : a < b := habz b (mem_elements_node.mpr (Or.inl rfl))
  have hay : ∀ u ∈ elements y, a < u := fun u hu =>
    habz u (mem_elements_node.mpr (Or.inr (Or.inl hu)))
  have haz : ∀ u ∈ elements z, a < u := fun u hu =>
    habz u (mem_elements_node.mpr (Or.inr (Or.inr hu)))
  have hxb : ∀ u ∈ elements x, u < b := fun u hu => lt_trans (hxa u hu) hab
  have hdst : Ordered (.node b (.node a x y) z) :=
    ⟨⟨hx, hy, hxa, hay⟩, hz, fun u hu => by
      rcases mem_elements_node.mp hu with rfl | h1 | h2
      · exact hab
      · exact hxb u h1
      · exact hyb u h2, hbz⟩
  have hel : elements (.node a x (.node b y z)) = elements (.node b (.node a x y) z) := by
    ext u; simp [mem_elements_node]; tauto
  have hdisj_x : Disjoint (elements x) ({a, b} : Finset α) := by
    rw [Finset.disjoint_left]; intro u hu h
    rcases Finset.mem_insert.mp h with rfl | hb
    · exact lt_irrefl _ (hxa u hu)
    · rw [Finset.mem_singleton.mp hb] at hu; exact lt_irrefl _ (hxb b hu)
  have hdisj_y : Disjoint (elements y) ({a, b} : Finset α) := by
    rw [Finset.disjoint_left]; intro u hu h
    rcases Finset.mem_insert.mp h with rfl | hb
    · exact lt_irrefl _ (hay u hu)
    · rw [Finset.mem_singleton.mp hb] at hu; exact lt_irrefl _ (hyb b hu)
  have hdisj_z : Disjoint (elements z) ({a, b} : Finset α) := by
    rw [Finset.disjoint_left]; intro u hu h
    rcases Finset.mem_insert.mp h with rfl | hb
    · exact lt_irrefl _ (haz u hu)
    · rw [Finset.mem_singleton.mp hb] at hu; exact lt_irrefl _ (hbz b hu)
  have hup_disj : ∀ (t : BinaryTree α), Disjoint (elements t) ({a, b} : Finset α) →
      IsUpwardClosed t {a, b} := by
    intro t ht
    induction t with
    | nil => trivial
    | node v l r ihl ihr =>
      refine ⟨fun ⟨u, hu, hu2⟩ => absurd hu2 (Finset.disjoint_left.mp ht hu),
        ihl (Finset.disjoint_left.mpr fun u hu =>
          Finset.disjoint_left.mp ht (mem_elements_node.mpr (Or.inr (Or.inl hu)))),
        ihr (Finset.disjoint_left.mpr fun u hu =>
          Finset.disjoint_left.mp ht (mem_elements_node.mpr (Or.inr (Or.inr hu))))⟩
  have hhang_disj : ∀ (t : BinaryTree α), Disjoint (elements t) ({a, b} : Finset α) →
      hangingSubtrees t {a, b} = match t with | .nil => [] | .node v l r => [.node v l r] := by
    intro t ht
    cases t with
    | nil => rfl
    | node v l r =>
      have hv : v ∉ ({a, b} : Finset α) :=
        Finset.disjoint_left.mp ht (mem_elements_node.mpr (Or.inl rfl))
      simp [hangingSubtrees_node, hv]
  have hsub : ({a, b} : Finset α) ⊆ elements (.node a x (.node b y z)) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hb
    · exact mem_elements_node.mpr (Or.inl rfl)
    · rw [Finset.mem_singleton.mp hb]
      exact mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inl rfl))))
  refine ⟨⟨hx, ⟨hy, hz, hyb, hbz⟩, hxa, habz⟩, hdst, hel,
    ⟨hsub, ⟨fun _ => Finset.mem_insert_self _ _, hup_disj x hdisj_x,
      ⟨fun _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        hup_disj y hdisj_y, hup_disj z hdisj_z⟩⟩⟩,
    ⟨hel ▸ hsub, ⟨fun _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      ⟨fun _ => Finset.mem_insert_self _ _, hup_disj x hdisj_x, hup_disj y hdisj_y⟩,
      hup_disj z hdisj_z⟩⟩, ?_⟩
  simp only [hangingSubtrees_node, Finset.mem_insert_self, Finset.mem_insert_of_mem,
    Finset.mem_singleton_self, ↓reduceIte, hhang_disj x hdisj_x, hhang_disj y hdisj_y,
    hhang_disj z hdisj_z, List.append_assoc]

/-- Left-rotation reconfiguration `.node b (.node a x y) z → .node a x (.node b y z)` touching
`{a, b}`. -/
public theorem bstReconfig_rotLeft {a b : α} {x y z : BinaryTree α}
    (hsrc : Ordered (.node b (.node a x y) z)) :
    BSTReconfig (.node b (.node a x y) z) (.node a x (.node b y z)) {a, b} := by
  obtain ⟨⟨hx, hy, hxa, hay⟩, hz, hxyb, hbz⟩ := hsrc
  have hab : a < b := hxyb a (mem_elements_node.mpr (Or.inl rfl))
  have hsrc' : Ordered (.node a x (.node b y z)) :=
    ⟨hx, ⟨hy, hz, fun u hu => hxyb u (mem_elements_node.mpr (Or.inr (Or.inr hu))), hbz⟩,
      hxa, fun u hu => by
        rcases mem_elements_node.mp hu with rfl | h1 | h2
        · exact hab
        · exact hay u h1
        · exact lt_trans hab (hbz u h2)⟩
  exact (bstReconfig_rotRight hsrc').symm

/-- Reconfiguration lifting into the left child of `.node a l r`. -/
public theorem bstReconfig_left {a : α} {l l' r : BinaryTree α} {Ul : Finset α}
    (hsrc : Ordered (.node a l r)) (hl : BSTReconfig l l' Ul) :
    BSTReconfig (.node a l r) (.node a l' r) (insert a Ul) := by
  have h := BSTReconfig.node hl
    (BSTReconfig.refl hsrc.2.1 ⟨Finset.empty_subset _, isUpwardClosed_empty _⟩)
    hsrc.2.2.1 hsrc.2.2.2
  simpa using h

/-- Reconfiguration lifting into the right child of `.node a l r`. -/
public theorem bstReconfig_right {a : α} {l r r' : BinaryTree α} {Ur : Finset α}
    (hsrc : Ordered (.node a l r)) (hr : BSTReconfig r r' Ur) :
    BSTReconfig (.node a l r) (.node a l r') (insert a Ur) := by
  have h := BSTReconfig.node
    (BSTReconfig.refl hsrc.1 ⟨Finset.empty_subset _, isUpwardClosed_empty _⟩) hr
    hsrc.2.2.1 hsrc.2.2.2
  simpa using h

/-- Trivial reconfiguration touching only the empty set. -/
public theorem bstReconfig_empty {t : BinaryTree α} (ht : Ordered t) :
    BSTReconfig t t ∅ :=
  BSTReconfig.refl ht ⟨Finset.empty_subset _, isUpwardClosed_empty _⟩

/-- Reconfiguration touching only the root key `a` of `.node a l r`. -/
public theorem bstReconfig_root {a : α} {l r : BinaryTree α} (ht : Ordered (.node a l r)) :
    BSTReconfig (.node a l r) (.node a l r) {a} := by
  have h := bstReconfig_left ht (bstReconfig_empty ht.1)
  simpa using h

/-- Helper: `({a, b} : Finset α).card ≤ 2`. -/
private theorem card_pair_le_two (a b : α) : ({a, b} : Finset α).card ≤ 2 := by
  calc
    ({a, b} : Finset α).card ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

/-- Compose `BSTReconfig` existentially with an additive touched-set cardinality bound. -/
public theorem exists_reconfig_trans {t₁ t₂ t₃ : BinaryTree α} {c₁ c₂ : ℕ}
    (h₁ : ∃ U₁, BSTReconfig t₁ t₂ U₁ ∧ U₁.card ≤ c₁)
    (h₂ : ∃ U₂, BSTReconfig t₂ t₃ U₂ ∧ U₂.card ≤ c₂) :
    ∃ U, BSTReconfig t₁ t₃ U ∧ U.card ≤ c₁ + c₂ := by
  obtain ⟨U₁, hr₁, hc₁⟩ := h₁
  obtain ⟨U₂, hr₂, hc₂⟩ := h₂
  exact ⟨U₁ ∪ U₂, hr₁.trans hr₂, (Finset.card_union_le U₁ U₂).trans (by omega)⟩

/-- Lift an existential `BSTReconfig` into the left child, adding at most `1` touched key. -/
public theorem exists_reconfig_left {a : α} {l l' r : BinaryTree α} {c : ℕ}
    (hsrc : Ordered (.node a l r)) (hl : ∃ U, BSTReconfig l l' U ∧ U.card ≤ c) :
    ∃ U, BSTReconfig (.node a l r) (.node a l' r) U ∧ U.card ≤ c + 1 := by
  obtain ⟨U, hU, hUc⟩ := hl
  exact ⟨insert a U, bstReconfig_left hsrc hU, (Finset.card_insert_le a U).trans (by omega)⟩

/-- Lift an existential `BSTReconfig` into the right child, adding at most `1` touched key. -/
public theorem exists_reconfig_right {a : α} {l r r' : BinaryTree α} {c : ℕ}
    (hsrc : Ordered (.node a l r)) (hr : ∃ U, BSTReconfig r r' U ∧ U.card ≤ c) :
    ∃ U, BSTReconfig (.node a l r) (.node a l r') U ∧ U.card ≤ c + 1 := by
  obtain ⟨U, hU, hUc⟩ := hr
  exact ⟨insert a U, bstReconfig_right hsrc hU, (Finset.card_insert_le a U).trans (by omega)⟩

/-- Relax the cardinality bound of an existential `BSTReconfig`. -/
public theorem exists_reconfig_le {t₁ t₂ : BinaryTree α} {c c' : ℕ}
    (h : ∃ U, BSTReconfig t₁ t₂ U ∧ U.card ≤ c) (hle : c ≤ c') :
    ∃ U, BSTReconfig t₁ t₂ U ∧ U.card ≤ c' := by
  obtain ⟨U, hU, hUc⟩ := h
  exact ⟨U, hU, hUc.trans hle⟩

/-- Compose `BSTReconfig` while preserving membership `x ∈ U` from the first step. -/
public theorem exists_reconfig_mem_trans {x : α} {t₁ t₂ t₃ : BinaryTree α} {c₁ c₂ : ℕ}
    (h₁ : ∃ U₁, x ∈ U₁ ∧ BSTReconfig t₁ t₂ U₁ ∧ U₁.card ≤ c₁)
    (h₂ : ∃ U₂, BSTReconfig t₂ t₃ U₂ ∧ U₂.card ≤ c₂) :
    ∃ U, x ∈ U ∧ BSTReconfig t₁ t₃ U ∧ U.card ≤ c₁ + c₂ := by
  obtain ⟨U₁, hx₁, hr₁, hc₁⟩ := h₁
  obtain ⟨U₂, hr₂, hc₂⟩ := h₂
  exact ⟨U₁ ∪ U₂, Finset.mem_union_left U₂ hx₁, hr₁.trans hr₂,
    (Finset.card_union_le U₁ U₂).trans (by omega)⟩

/-- Lift `x ∈ U` existential `BSTReconfig` into the left child. -/
public theorem exists_reconfig_mem_left {x a : α} {l l' r : BinaryTree α} {c : ℕ}
    (hsrc : Ordered (.node a l r)) (hl : ∃ U, x ∈ U ∧ BSTReconfig l l' U ∧ U.card ≤ c) :
    ∃ U, x ∈ U ∧ BSTReconfig (.node a l r) (.node a l' r) U ∧ U.card ≤ c + 1 := by
  obtain ⟨U, hx, hU, hUc⟩ := hl
  exact ⟨insert a U, Finset.mem_insert_of_mem hx, bstReconfig_left hsrc hU,
    (Finset.card_insert_le a U).trans (by omega)⟩

/-- Lift `x ∈ U` existential `BSTReconfig` into the right child. -/
public theorem exists_reconfig_mem_right {x a : α} {l r r' : BinaryTree α} {c : ℕ}
    (hsrc : Ordered (.node a l r)) (hr : ∃ U, x ∈ U ∧ BSTReconfig r r' U ∧ U.card ≤ c) :
    ∃ U, x ∈ U ∧ BSTReconfig (.node a l r) (.node a l r') U ∧ U.card ≤ c + 1 := by
  obtain ⟨U, hx, hU, hUc⟩ := hr
  exact ⟨insert a U, Finset.mem_insert_of_mem hx, bstReconfig_right hsrc hU,
    (Finset.card_insert_le a U).trans (by omega)⟩

/-- Relax the cardinality bound of an existential `BSTReconfig` with `x ∈ U`. -/
public theorem exists_reconfig_mem_le {x : α} {t₁ t₂ : BinaryTree α} {c c' : ℕ}
    (h : ∃ U, x ∈ U ∧ BSTReconfig t₁ t₂ U ∧ U.card ≤ c) (hle : c ≤ c') :
    ∃ U, x ∈ U ∧ BSTReconfig t₁ t₂ U ∧ U.card ≤ c' := by
  obtain ⟨U, hx, hU, hUc⟩ := h
  exact ⟨U, hx, hU, hUc.trans hle⟩

end LocalReconfig

section Join

variable {α : Type*}

/-- Result of inserting a tree into a 2-3-4 tree at the same height: either a single tree of height
`h`, or a split pair `(l, k, r)` of two height-`h` trees with separator `k`. -/
public inductive InsRes (α : Type*)
  | ok (t : Tree234 α)
  | split (l : Tree234 α) (k : α) (r : Tree234 α)

/-- Binary tree encoding of an `InsRes`. -/
@[expose]
public def InsRes.toBT : InsRes α → BinaryTree α
  | .ok t => t.toBT
  | .split l k r => .node k l.toBT r.toBT

/-- Structural potential of an `InsRes`. -/
@[expose]
public def InsRes.psi : InsRes α → ℕ
  | .ok t => t.psi
  | .split l _ r => 2 + l.psi + r.psi

/-- `InsRes.toBT` on `.ok`. -/
@[simp] public theorem InsRes.toBT_ok (t : Tree234 α) : (InsRes.ok t).toBT = t.toBT := rfl
/-- `InsRes.toBT` on `.split`. -/
@[simp] public theorem InsRes.toBT_split (l : Tree234 α) (k : α) (r : Tree234 α) :
    (InsRes.split l k r).toBT = .node k l.toBT r.toBT := rfl
/-- `InsRes.psi` on `.ok`. -/
@[simp] public theorem InsRes.psi_ok (t : Tree234 α) : (InsRes.ok t).psi = t.psi := rfl
/-- `InsRes.psi` on `.split`. -/
@[simp] public theorem InsRes.psi_split (l : Tree234 α) (k : α) (r : Tree234 α) :
    (InsRes.split l k r).psi = 2 + l.psi + r.psi := rfl

/-- Height validity of an `InsRes` at target height `h`. -/
@[expose]
public def InsRes.Is234 (h : ℕ) : InsRes α → Prop
  | .ok t => Tree234.Is234 h t
  | .split l _ r => Tree234.Is234 h l ∧ Tree234.Is234 h r

/-- Convert an `InsRes` of height `h` into a `SizedTree` of height `h` or `h + 1`. -/
@[expose]
public def InsRes.toSized (h : ℕ) : InsRes α → SizedTree α
  | .ok t => ⟨h, t⟩
  | .split l k r => ⟨h + 1, .node2 k l r⟩

/-- `InsRes.toSized` preserves binary tree encoding. -/
public theorem InsRes.toBT_toSized (h : ℕ) (r : InsRes α) : (r.toSized h).tree.toBT = r.toBT := by
  cases r <;> rfl

/-- `InsRes.toSized` preserves `psi`. -/
public theorem InsRes.psi_toSized (h : ℕ) (r : InsRes α) : (r.toSized h).tree.psi = r.psi := by
  cases r <;> rfl

/-- `InsRes.toSized` satisfies `Is234`. -/
public theorem InsRes.is234_toSized {h : ℕ} {r : InsRes α} (hr : r.Is234 h) :
    Tree234.Is234 (r.toSized h).height (r.toSized h).tree := by
  cases r <;> exact hr

/-- Height bounds of `InsRes.toSized`. -/
public theorem InsRes.height_toSized_bounds (h : ℕ) (r : InsRes α) :
    h ≤ (r.toSized h).height ∧ (r.toSized h).height ≤ h + 1 := by
  cases r <;> simp [InsRes.toSized]

variable [LinearOrder α]

/-- Insert `(t₁, a)` (height `h₁`) into the leftmost path of `t₂` (height `h₁ + d`). -/
@[expose]
public def joinLeftAux : (d : ℕ) → Tree234 α → α → Tree234 α → InsRes α
  | 0, t₁, a, t₂ => .split t₁ a t₂
  | d + 1, t₁, a, .node2 b l r =>
      match joinLeftAux d t₁ a l with
      | .ok l' => .ok (.node2 b l' r)
      | .split l₁ k l₂ => .ok (.node3 k b l₁ l₂ r)
  | d + 1, t₁, a, .node3 b c l m r =>
      match joinLeftAux d t₁ a l with
      | .ok l' => .ok (.node3 b c l' m r)
      | .split l₁ k l₂ => .ok (.node4 k b c l₁ l₂ m r)
  | d + 1, t₁, a, .node4 b c e l m₁ m₂ r =>
      match joinLeftAux d t₁ a l with
      | .ok l' => .ok (.node4 b c e l' m₁ m₂ r)
      | .split l₁ k l₂ => .split (.node2 k l₁ l₂) b (.node3 c e m₁ m₂ r)
  | _ + 1, _, _, .leaf => .ok .leaf

/-- Insert `(a, t₂)` (height `h₂`) into the rightmost path of `t₁` (height `h₂ + d`). -/
@[expose]
public def joinRightAux : (d : ℕ) → Tree234 α → α → Tree234 α → InsRes α
  | 0, t₁, a, t₂ => .split t₁ a t₂
  | d + 1, .node2 b l r, a, t₂ =>
      match joinRightAux d r a t₂ with
      | .ok r' => .ok (.node2 b l r')
      | .split r₁ k r₂ => .ok (.node3 b k l r₁ r₂)
  | d + 1, .node3 b c l m r, a, t₂ =>
      match joinRightAux d r a t₂ with
      | .ok r' => .ok (.node3 b c l m r')
      | .split r₁ k r₂ => .ok (.node4 b c k l m r₁ r₂)
  | d + 1, .node4 b c e l m₁ m₂ r, a, t₂ =>
      match joinRightAux d r a t₂ with
      | .ok r' => .ok (.node4 b c e l m₁ m₂ r')
      | .split r₁ k r₂ => .split (.node3 b c l m₁ m₂) e (.node2 k r₁ r₂)
  | _ + 1, .leaf, _, _ => .ok .leaf

/-- Complete specification of `joinLeftAux d t₁ a t₂`: exact height, `BSTReconfig` touching
`≤ 12 * d + 1` nodes, and `psi ≤ t₁.psi + t₂.psi + 4 * d + 2`. -/
public theorem joinLeftAux_spec (d h₁ : ℕ) (t₁ : Tree234 α) (a : α) (t₂ : Tree234 α)
    (ht₁_234 : Is234 h₁ t₁) (ht₂_234 : Is234 (h₁ + d) t₂)
    (hord : Ordered (.node a t₁.toBT t₂.toBT)) :
    let res := joinLeftAux d t₁ a t₂
    res.Is234 (h₁ + d) ∧
    (∃ U : Finset α, BSTReconfig (.node a t₁.toBT t₂.toBT) res.toBT U ∧ U.card ≤ 12 * d + 1) ∧
    res.psi ≤ t₁.psi + t₂.psi + 4 * d + 2 := by
  induction d generalizing t₂ with
  | zero =>
    simp only [joinLeftAux, InsRes.Is234, InsRes.toBT, InsRes.psi, Nat.add_zero]
    exact ⟨⟨ht₁_234, ht₂_234⟩, ⟨∅, bstReconfig_empty hord, by simp⟩, by omega⟩
  | succ d ih =>
    cases t₂ with
    | leaf =>
      rw [show h₁ + (d + 1) = (h₁ + d) + 1 by omega] at ht₂_234
      simp [Is234] at ht₂_234
    | node2 b l r =>
      rw [show h₁ + (d + 1) = (h₁ + d) + 1 by omega] at ht₂_234
      obtain ⟨hl234, hr234⟩ := ht₂_234
      have hrot : BSTReconfig (.node a t₁.toBT (.node b l.toBT r.toBT))
          (.node b (.node a t₁.toBT l.toBT) r.toBT) {a, b} := bstReconfig_rotRight hord
      obtain ⟨hres234, hrec₀, hpsi₀⟩ := ih l hl234 hrot.ordered_dst.1
      have hstep1 := exists_reconfig_le
        (exists_reconfig_trans ⟨{a, b}, hrot, card_pair_le_two a b⟩
          (exists_reconfig_left hrot.ordered_dst hrec₀))
        (by omega : 2 + (12 * d + 1 + 1) ≤ 12 * d + 4)
      simp only [joinLeftAux]
      cases hcall : joinLeftAux d t₁ a l with
      | ok l' =>
        rw [hcall] at hres234 hstep1 hpsi₀
        refine ⟨⟨hres234, hr234⟩, exists_reconfig_le hstep1 (by omega), ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
      | split l₁ k l₂ =>
        rw [hcall] at hres234 hstep1 hpsi₀
        obtain ⟨U, hU, hUc⟩ := hstep1
        have hrotL := bstReconfig_rotLeft hU.ordered_dst
        refine ⟨⟨hres234.1, hres234.2, hr234⟩,
          exists_reconfig_le
            (exists_reconfig_trans ⟨U, hU, hUc⟩ ⟨{k, b}, hrotL, card_pair_le_two k b⟩) (by omega),
          ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
    | node3 b c l m r =>
      rw [show h₁ + (d + 1) = (h₁ + d) + 1 by omega] at ht₂_234
      obtain ⟨hl234, hm234, hr234⟩ := ht₂_234
      have hrot : BSTReconfig (.node a t₁.toBT (.node b l.toBT (.node c m.toBT r.toBT)))
          (.node b (.node a t₁.toBT l.toBT) (.node c m.toBT r.toBT)) {a, b} :=
        bstReconfig_rotRight hord
      obtain ⟨hres234, hrec₀, hpsi₀⟩ := ih l hl234 hrot.ordered_dst.1
      have hstep1 := exists_reconfig_le
        (exists_reconfig_trans ⟨{a, b}, hrot, card_pair_le_two a b⟩
          (exists_reconfig_left hrot.ordered_dst hrec₀))
        (by omega : 2 + (12 * d + 1 + 1) ≤ 12 * d + 4)
      simp only [joinLeftAux]
      cases hcall : joinLeftAux d t₁ a l with
      | ok l' =>
        rw [hcall] at hres234 hstep1 hpsi₀
        refine ⟨⟨hres234, hm234, hr234⟩, exists_reconfig_le hstep1 (by omega), ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
      | split l₁ k l₂ =>
        rw [hcall] at hres234 hstep1 hpsi₀
        refine ⟨⟨hres234.1, hres234.2, hm234, hr234⟩, exists_reconfig_le hstep1 (by omega), ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
    | node4 b c e l m₁ m₂ r =>
      rw [show h₁ + (d + 1) = (h₁ + d) + 1 by omega] at ht₂_234
      obtain ⟨hl234, hm₁234, hm₂234, hr234⟩ := ht₂_234
      have hrot1 : BSTReconfig
          (.node a t₁.toBT (.node c (.node b l.toBT m₁.toBT) (.node e m₂.toBT r.toBT)))
          (.node c (.node a t₁.toBT (.node b l.toBT m₁.toBT)) (.node e m₂.toBT r.toBT)) {a, c} :=
        bstReconfig_rotRight hord
      have hrot2 : BSTReconfig (.node a t₁.toBT (.node b l.toBT m₁.toBT))
          (.node b (.node a t₁.toBT l.toBT) m₁.toBT) {a, b} :=
        bstReconfig_rotRight hrot1.ordered_dst.1
      obtain ⟨hres234, hrec₀, hpsi₀⟩ := ih l hl234 hrot2.ordered_dst.1
      have hleft_rec := exists_reconfig_trans ⟨{a, b}, hrot2, card_pair_le_two a b⟩
        (exists_reconfig_left hrot2.ordered_dst hrec₀)
      have hstep1 := exists_reconfig_le
        (exists_reconfig_trans ⟨{a, c}, hrot1, card_pair_le_two a c⟩
          (exists_reconfig_left hrot1.ordered_dst hleft_rec)) (by omega : _ ≤ 12 * d + 7)
      simp only [joinLeftAux]
      cases hcall : joinLeftAux d t₁ a l with
      | ok l' =>
        rw [hcall] at hres234 hstep1 hpsi₀
        refine ⟨⟨hres234, hm₁234, hm₂234, hr234⟩, exists_reconfig_le hstep1 (by omega), ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
      | split l₁ k l₂ =>
        rw [hcall] at hres234 hstep1 hpsi₀
        obtain ⟨U, hU, hUc⟩ := hstep1
        have hrotL := bstReconfig_rotLeft hU.ordered_dst
        refine ⟨⟨⟨hres234.1, hres234.2⟩, ⟨hm₁234, hm₂234, hr234⟩⟩,
          exists_reconfig_le
            (exists_reconfig_trans ⟨U, hU, hUc⟩ ⟨{b, c}, hrotL, card_pair_le_two b c⟩) (by omega),
          ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega

/-- Complete specification of `joinRightAux d t₁ a t₂`: exact height, `BSTReconfig` touching
`≤ 12 * d + 1` nodes, and `psi ≤ t₁.psi + t₂.psi + 4 * d + 2`. -/
public theorem joinRightAux_spec (d h₂ : ℕ) (t₁ : Tree234 α) (a : α) (t₂ : Tree234 α)
    (ht₁_234 : Is234 (h₂ + d) t₁) (ht₂_234 : Is234 h₂ t₂)
    (hord : Ordered (.node a t₁.toBT t₂.toBT)) :
    let res := joinRightAux d t₁ a t₂
    res.Is234 (h₂ + d) ∧
    (∃ U : Finset α, BSTReconfig (.node a t₁.toBT t₂.toBT) res.toBT U ∧ U.card ≤ 12 * d + 1) ∧
    res.psi ≤ t₁.psi + t₂.psi + 4 * d + 2 := by
  induction d generalizing t₁ with
  | zero =>
    simp only [joinRightAux, InsRes.Is234, InsRes.toBT, InsRes.psi, Nat.add_zero]
    exact ⟨⟨ht₁_234, ht₂_234⟩, ⟨∅, bstReconfig_empty hord, by simp⟩, by omega⟩
  | succ d ih =>
    cases t₁ with
    | leaf =>
      rw [show h₂ + (d + 1) = (h₂ + d) + 1 by omega] at ht₁_234
      simp [Is234] at ht₁_234
    | node2 b l r =>
      rw [show h₂ + (d + 1) = (h₂ + d) + 1 by omega] at ht₁_234
      obtain ⟨hl234, hr234⟩ := ht₁_234
      have hrot : BSTReconfig (.node a (.node b l.toBT r.toBT) t₂.toBT)
          (.node b l.toBT (.node a r.toBT t₂.toBT)) {b, a} := bstReconfig_rotLeft hord
      obtain ⟨hres234, hrec₀, hpsi₀⟩ := ih r hr234 hrot.ordered_dst.2.1
      have hstep1 := exists_reconfig_le
        (exists_reconfig_trans ⟨{b, a}, hrot, card_pair_le_two b a⟩
          (exists_reconfig_right hrot.ordered_dst hrec₀)) (by omega : _ ≤ 12 * d + 4)
      simp only [joinRightAux]
      cases hcall : joinRightAux d r a t₂ with
      | ok r' =>
        rw [hcall] at hres234 hstep1 hpsi₀
        refine ⟨⟨hl234, hres234⟩, exists_reconfig_le hstep1 (by omega), ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
      | split r₁ k r₂ =>
        rw [hcall] at hres234 hstep1 hpsi₀
        refine ⟨⟨hl234, hres234.1, hres234.2⟩, exists_reconfig_le hstep1 (by omega), ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
    | node3 b c l m r =>
      rw [show h₂ + (d + 1) = (h₂ + d) + 1 by omega] at ht₁_234
      obtain ⟨hl234, hm234, hr234⟩ := ht₁_234
      have hrot1 : BSTReconfig (.node a (.node b l.toBT (.node c m.toBT r.toBT)) t₂.toBT)
          (.node b l.toBT (.node a (.node c m.toBT r.toBT) t₂.toBT)) {b, a} :=
        bstReconfig_rotLeft hord
      have hrot2 : BSTReconfig (.node a (.node c m.toBT r.toBT) t₂.toBT)
          (.node c m.toBT (.node a r.toBT t₂.toBT)) {c, a} :=
        bstReconfig_rotLeft hrot1.ordered_dst.2.1
      obtain ⟨hres234, hrec₀, hpsi₀⟩ := ih r hr234 hrot2.ordered_dst.2.1
      have hright_rec := exists_reconfig_trans ⟨{c, a}, hrot2, card_pair_le_two c a⟩
        (exists_reconfig_right hrot2.ordered_dst hrec₀)
      have hstep1 := exists_reconfig_le
        (exists_reconfig_trans ⟨{b, a}, hrot1, card_pair_le_two b a⟩
          (exists_reconfig_right hrot1.ordered_dst hright_rec)) (by omega : _ ≤ 12 * d + 7)
      simp only [joinRightAux]
      cases hcall : joinRightAux d r a t₂ with
      | ok r' =>
        rw [hcall] at hres234 hstep1 hpsi₀
        refine ⟨⟨hl234, hm234, hres234⟩, exists_reconfig_le hstep1 (by omega), ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
      | split r₁ k r₂ =>
        rw [hcall] at hres234 hstep1 hpsi₀
        obtain ⟨U, hU, hUc⟩ := hstep1
        have hrotR := bstReconfig_rotRight hU.ordered_dst
        refine ⟨⟨hl234, hm234, hres234.1, hres234.2⟩,
          exists_reconfig_le
            (exists_reconfig_trans ⟨U, hU, hUc⟩ ⟨{b, c}, hrotR, card_pair_le_two b c⟩) (by omega),
          ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
    | node4 b c e l m₁ m₂ r =>
      rw [show h₂ + (d + 1) = (h₂ + d) + 1 by omega] at ht₁_234
      obtain ⟨hl234, hm₁234, hm₂234, hr234⟩ := ht₁_234
      have hrot1 : BSTReconfig
          (.node a (.node c (.node b l.toBT m₁.toBT) (.node e m₂.toBT r.toBT)) t₂.toBT)
          (.node c (.node b l.toBT m₁.toBT) (.node a (.node e m₂.toBT r.toBT) t₂.toBT)) {c, a} :=
        bstReconfig_rotLeft hord
      have hrot2 : BSTReconfig (.node a (.node e m₂.toBT r.toBT) t₂.toBT)
          (.node e m₂.toBT (.node a r.toBT t₂.toBT)) {e, a} :=
        bstReconfig_rotLeft hrot1.ordered_dst.2.1
      obtain ⟨hres234, hrec₀, hpsi₀⟩ := ih r hr234 hrot2.ordered_dst.2.1
      have hright_rec := exists_reconfig_trans ⟨{e, a}, hrot2, card_pair_le_two e a⟩
        (exists_reconfig_right hrot2.ordered_dst hrec₀)
      have hstep1 := exists_reconfig_le
        (exists_reconfig_trans ⟨{c, a}, hrot1, card_pair_le_two c a⟩
          (exists_reconfig_right hrot1.ordered_dst hright_rec)) (by omega : _ ≤ 12 * d + 7)
      simp only [joinRightAux]
      cases hcall : joinRightAux d r a t₂ with
      | ok r' =>
        rw [hcall] at hres234 hstep1 hpsi₀
        refine ⟨⟨hl234, hm₁234, hm₂234, hres234⟩, exists_reconfig_le hstep1 (by omega), ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega
      | split r₁ k r₂ =>
        rw [hcall] at hres234 hstep1 hpsi₀
        obtain ⟨U, hU, hUc⟩ := hstep1
        have hrotR' := bstReconfig_rotRight hU.ordered_dst
        obtain ⟨U', hU', hU'c⟩ :=
          exists_reconfig_trans ⟨U, hU, hUc⟩ ⟨{c, e}, hrotR', card_pair_le_two c e⟩
        have hrotL' := bstReconfig_rotLeft hU'.ordered_dst.1
        refine ⟨⟨⟨hl234, hm₁234, hm₂234⟩, ⟨hres234.1, hres234.2⟩⟩,
          exists_reconfig_le
            (exists_reconfig_trans ⟨U', hU', hU'c⟩
              (exists_reconfig_left hU'.ordered_dst ⟨{b, c}, hrotL', card_pair_le_two b c⟩))
            (by omega),
          ?_⟩
        simp only [InsRes.psi, psi] at hpsi₀ ⊢; omega

/-- Helper: build a valid `Tree234` from a strictly increasing list by folding `joinLeftAux` from
the right. -/
@[expose]
public def ofSortedList : List α → SizedTree α
  | [] => ⟨0, .leaf⟩
  | a :: rest =>
      let st := ofSortedList rest
      (joinLeftAux st.height .leaf a st.tree).toSized st.height

/-- `ofSortedList` produces a valid ordered 2-3-4 tree containing the exact elements of `xs`. -/
public theorem ofSortedList_spec {xs : List α} (hsort : xs.Pairwise (· < ·)) :
    let st := ofSortedList xs
    Is234 st.height st.tree ∧ Ordered st.tree.toBT ∧
      ∀ x, x ∈ elements st.tree.toBT ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [ofSortedList, Is234, Ordered, elements]
  | cons a rest ih =>
    obtain ⟨ha_lt, hrest⟩ := List.pairwise_cons.mp hsort
    obtain ⟨h234, hord, hmem⟩ := ih hrest
    let st := ofSortedList rest
    have hord_node : Ordered (.node a Tree234.leaf.toBT st.tree.toBT) :=
      ⟨trivial, hord, fun _ hx => by simp [toBT, elements] at hx,
        fun y hy => ha_lt y ((hmem y).mp hy)⟩
    have hspec := joinLeftAux_spec st.height 0 .leaf a st.tree trivial
      (by simpa using h234) hord_node
    dsimp only at hspec
    obtain ⟨hres234, ⟨U, hrec, _⟩, _⟩ := hspec
    simp only [ofSortedList]
    refine ⟨InsRes.is234_toSized (by simpa using hres234),
      by rw [InsRes.toBT_toSized]; exact hrec.ordered_dst, fun x => ?_⟩
    rw [InsRes.toBT_toSized, ← hrec.elements_eq, mem_elements_node, toBT]
    simp only [elements, Finset.notMem_empty, false_or, List.mem_cons]
    exact or_congr_right (hmem x)

/-- Construct a valid `SizedTree` on any finite set `s : Finset α`. -/
@[expose]
public def ofFinset (s : Finset α) : SizedTree α :=
  ofSortedList (s.sort (· ≤ ·))

/-- `ofFinset s` produces a valid ordered 2-3-4 tree with `elements = s`. -/
public theorem ofFinset_spec (s : Finset α) :
    let st := ofFinset s
    Is234 st.height st.tree ∧ Ordered st.tree.toBT ∧ elements st.tree.toBT = s := by
  have hsort : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  obtain ⟨h234, hord, hmem⟩ := ofSortedList_spec hsort
  refine ⟨h234, hord, ?_⟩
  ext x
  simp only [ofFinset]
  rw [hmem, Finset.mem_sort]

end Join

section Split

variable {α : Type*} [LinearOrder α]

private theorem mem_left_of_lt {a x : α} {l r : BinaryTree α}
    (hord : Ordered (.node a l r)) (hx : x ∈ elements (.node a l r)) (hlt : x < a) :
    x ∈ elements l := by
  rcases mem_elements_node.mp hx with rfl | hl | hr
  · exact absurd hlt (lt_irrefl _)
  · exact hl
  · exact absurd (lt_trans hlt (hord.2.2.2 x hr)) (lt_irrefl _)

private theorem mem_right_of_gt {a x : α} {l r : BinaryTree α}
    (hord : Ordered (.node a l r)) (hx : x ∈ elements (.node a l r)) (hgt : a < x) :
    x ∈ elements r := by
  rcases mem_elements_node.mp hx with rfl | hl | hr
  · exact absurd hgt (lt_irrefl _)
  · exact absurd (lt_trans (hord.2.2.1 x hl) hgt) (lt_irrefl _)
  · exact hr

omit [LinearOrder α] in
private theorem height_joinLeftAux_node2 (d h : ℕ) (t₁ : Tree234 α) (a b : α)
    (l r : Tree234 α) :
    ((joinLeftAux (d + 1) t₁ a (.node2 b l r)).toSized h).height = h := by
  simp only [joinLeftAux]; cases joinLeftAux d t₁ a l <;> rfl

omit [LinearOrder α] in
private theorem height_joinLeftAux_node3 (d h : ℕ) (t₁ : Tree234 α) (a b c : α)
    (l m r : Tree234 α) :
    ((joinLeftAux (d + 1) t₁ a (.node3 b c l m r)).toSized h).height = h := by
  simp only [joinLeftAux]; cases joinLeftAux d t₁ a l <;> rfl

omit [LinearOrder α] in
private theorem height_joinRightAux_node2 (d h : ℕ) (b : α) (l r : Tree234 α) (a : α)
    (t₂ : Tree234 α) :
    ((joinRightAux (d + 1) (.node2 b l r) a t₂).toSized h).height = h := by
  simp only [joinRightAux]; cases joinRightAux d r a t₂ <;> rfl

omit [LinearOrder α] in
private theorem height_joinRightAux_node3 (d h : ℕ) (b c : α) (l m r : Tree234 α) (a : α)
    (t₂ : Tree234 α) :
    ((joinRightAux (d + 1) (.node3 b c l m r) a t₂).toSized h).height = h := by
  simp only [joinRightAux]; cases joinRightAux d r a t₂ <;> rfl

/-- Split a 2-3-4 tree of uniform height `h` at key `x`, producing left and right 2-3-4 subtrees
of height `≤ h`. -/
@[expose]
public def split234 : (h : ℕ) → Tree234 α → α → SizedTree α × SizedTree α
  | 0, _, _ => (⟨0, .leaf⟩, ⟨0, .leaf⟩)
  | _ + 1, .leaf, _ => (⟨0, .leaf⟩, ⟨0, .leaf⟩)
  | h + 1, .node2 a l r, x =>
      if x < a then
        let p := split234 h l x
        (p.1, (joinLeftAux (h - p.2.height) p.2.tree a r).toSized h)
      else if a < x then
        let p := split234 h r x
        ((joinRightAux (h - p.1.height) l a p.1.tree).toSized h, p.2)
      else
        (⟨h, l⟩, ⟨h, r⟩)
  | h + 1, .node3 a b l m r, x =>
      if x < a then
        let p := split234 h l x
        (p.1, (joinLeftAux (h + 1 - p.2.height) p.2.tree a (.node2 b m r)).toSized (h + 1))
      else if x = a then
        (⟨h, l⟩, ⟨h + 1, .node2 b m r⟩)
      else if x < b then
        let p := split234 h m x
        ((joinRightAux (h - p.1.height) l a p.1.tree).toSized h,
          (joinLeftAux (h - p.2.height) p.2.tree b r).toSized h)
      else if x = b then
        (⟨h + 1, .node2 a l m⟩, ⟨h, r⟩)
      else
        let p := split234 h r x
        ((joinRightAux (h + 1 - p.1.height) (.node2 a l m) b p.1.tree).toSized (h + 1), p.2)
  | h + 1, .node4 a b c l m₁ m₂ r, x =>
      if x < a then
        let p := split234 h l x
        (p.1, (joinLeftAux (h + 1 - p.2.height) p.2.tree a (.node3 b c m₁ m₂ r)).toSized (h + 1))
      else if x = a then
        (⟨h, l⟩, ⟨h + 1, .node3 b c m₁ m₂ r⟩)
      else if x < b then
        let p := split234 h m₁ x
        ((joinRightAux (h - p.1.height) l a p.1.tree).toSized h,
          (joinLeftAux (h + 1 - p.2.height) p.2.tree b (.node2 c m₂ r)).toSized (h + 1))
      else if x = b then
        (⟨h + 1, .node2 a l m₁⟩, ⟨h + 1, .node2 c m₂ r⟩)
      else if x < c then
        let p := split234 h m₂ x
        ((joinRightAux (h + 1 - p.1.height) (.node2 a l m₁) b p.1.tree).toSized (h + 1),
          (joinLeftAux (h - p.2.height) p.2.tree c r).toSized h)
      else if x = c then
        (⟨h + 1, .node3 a b l m₁ m₂⟩, ⟨h, r⟩)
      else
        let p := split234 h r x
        ((joinRightAux (h + 1 - p.1.height) (.node3 a b l m₁ m₂) c p.1.tree).toSized (h + 1), p.2)

/-- Complete specification of `split234`: height-bounded 2-3-4 outputs, telescoping `O(h)`
`BSTReconfig` touching `x`, and telescoping `psi` bound. -/
public theorem split234_spec (h : ℕ) (t : Tree234 α) (x : α)
    (ht : Is234 h t) (hord : Ordered t.toBT) (hx : x ∈ elements t.toBT) :
    let res := split234 h t x
    res.1.height ≤ h ∧ res.2.height ≤ h ∧
    Is234 res.1.height res.1.tree ∧ Is234 res.2.height res.2.tree ∧
    (∃ U : Finset α, x ∈ U ∧
      BSTReconfig t.toBT (.node x res.1.tree.toBT res.2.tree.toBT) U ∧
      U.card ≤ 30 * h + 12 * res.1.height + 12 * res.2.height) ∧
    res.1.tree.psi + res.2.tree.psi ≤
      t.psi + 14 * h + 4 * res.1.height + 4 * res.2.height := by
  induction h generalizing t with
  | zero =>
    cases t with
    | leaf => simp [toBT, elements] at hx
    | _ => simp [Is234] at ht
  | succ h ih =>
    cases t with
    | leaf => simp [Is234] at ht
    | node2 a l r =>
      obtain ⟨hl234, hr234⟩ := ht
      simp only [split234]
      by_cases hxa : x < a
      · simp only [hxa, ↓reduceIte]
        have hxl : x ∈ elements l.toBT := mem_left_of_lt hord hx hxa
        obtain ⟨hlL_h, hlR_h, hlL_234, hlR_234, hl_rec, hl_psi⟩ := ih l hl234 hord.1 hxl
        set p := split234 h l x
        have hstep1 := exists_reconfig_mem_left hord hl_rec
        obtain ⟨U1, hx1, hU1, hU1c⟩ := hstep1
        have hrot := bstReconfig_rotLeft hU1.ordered_dst
        obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_trans ⟨U1, hx1, hU1, hU1c⟩
          ⟨{x, a}, hrot, card_pair_le_two x a⟩
        have hjoin := joinLeftAux_spec (h - p.2.height) p.2.height p.2.tree a r hlR_234
          (by rwa [Nat.add_sub_cancel' hlR_h]) hU2.ordered_dst.2.1
        dsimp only at hjoin
        obtain ⟨hj234, hjrec, hjpsi⟩ := hjoin
        set q := (joinLeftAux (h - p.2.height) p.2.tree a r).toSized h
        have hq_h : h ≤ q.height ∧ q.height ≤ h + 1 := InsRes.height_toSized_bounds h _
        have hjrec' : ∃ U, BSTReconfig (.node a p.2.tree.toBT r.toBT) q.tree.toBT U ∧
            U.card ≤ 12 * (h - p.2.height) + 1 := by
          simpa only [q, InsRes.toBT_toSized] using hjrec
        have hstep3 := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
          (exists_reconfig_right hU2.ordered_dst hjrec')
        refine ⟨by omega, hq_h.2, hlL_234,
          InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' hlR_h] at hj234),
          exists_reconfig_mem_le hstep3 (by omega), ?_⟩
        have hqpsi : q.tree.psi = (joinLeftAux (h - p.2.height) p.2.tree a r).psi :=
          InsRes.psi_toSized h _
        simp only [psi] at hl_psi ⊢; omega
      · simp only [hxa, ↓reduceIte]
        by_cases hax : a < x
        · simp only [hax, ↓reduceIte]
          have hxr : x ∈ elements r.toBT := mem_right_of_gt hord hx hax
          obtain ⟨hrL_h, hrR_h, hrL_234, hrR_234, hr_rec, hr_psi⟩ := ih r hr234 hord.2.1 hxr
          set p := split234 h r x
          obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_right hord hr_rec
          have hrot := bstReconfig_rotRight hU1.ordered_dst
          obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_trans ⟨U1, hx1, hU1, hU1c⟩
            ⟨{a, x}, hrot, card_pair_le_two a x⟩
          have hjoin := joinRightAux_spec (h - p.1.height) p.1.height l a p.1.tree
            (by rwa [Nat.add_sub_cancel' hrL_h]) hrL_234 hU2.ordered_dst.1
          dsimp only at hjoin
          obtain ⟨hj234, hjrec, hjpsi⟩ := hjoin
          set q := (joinRightAux (h - p.1.height) l a p.1.tree).toSized h
          have hq_h : h ≤ q.height ∧ q.height ≤ h + 1 := InsRes.height_toSized_bounds h _
          have hjrec' : ∃ U, BSTReconfig (.node a l.toBT p.1.tree.toBT) q.tree.toBT U ∧
              U.card ≤ 12 * (h - p.1.height) + 1 := by
            simpa only [q, InsRes.toBT_toSized] using hjrec
          have hstep3 := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
            (exists_reconfig_left hU2.ordered_dst hjrec')
          refine ⟨hq_h.2, by omega,
            InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' hrL_h] at hj234), hrR_234,
            exists_reconfig_mem_le hstep3 (by omega), ?_⟩
          have hqpsi : q.tree.psi = (joinRightAux (h - p.1.height) l a p.1.tree).psi :=
            InsRes.psi_toSized h _
          simp only [psi] at hr_psi ⊢; omega
        · simp only [hax, ↓reduceIte]
          have hxeqa : x = a := le_antisymm (not_lt.mp hax) (not_lt.mp hxa)
          subst hxeqa
          refine ⟨by omega, by omega, hl234, hr234,
            ⟨{x}, Finset.mem_singleton_self x, bstReconfig_root hord, by simp; omega⟩, ?_⟩
          simp only [psi]; omega
    | node3 a b l m r =>
      obtain ⟨hl234, hm234, hr234⟩ := ht
      simp only [split234]
      by_cases hxa : x < a
      · simp only [hxa, ↓reduceIte]
        have hxl : x ∈ elements l.toBT := mem_left_of_lt hord hx hxa
        obtain ⟨hlL_h, hlR_h, hlL_234, hlR_234, hl_rec, hl_psi⟩ := ih l hl234 hord.1 hxl
        set p := split234 h l x
        obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_left hord hl_rec
        have hrot := bstReconfig_rotLeft hU1.ordered_dst
        obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_trans ⟨U1, hx1, hU1, hU1c⟩
          ⟨{x, a}, hrot, card_pair_le_two x a⟩
        have hjoin := joinLeftAux_spec (h + 1 - p.2.height) p.2.height p.2.tree a (.node2 b m r)
          hlR_234 (by rw [Nat.add_sub_cancel' (by omega)]; exact ⟨hm234, hr234⟩)
          hU2.ordered_dst.2.1
        dsimp only at hjoin
        obtain ⟨hj234, hjrec, hjpsi⟩ := hjoin
        set q := (joinLeftAux (h + 1 - p.2.height) p.2.tree a (.node2 b m r)).toSized (h + 1)
        have hq_h : q.height = h + 1 := by
          dsimp only [q]
          rw [show h + 1 - p.2.height = (h - p.2.height) + 1 by omega]
          exact height_joinLeftAux_node2 _ _ _ _ _ _ _
        have hjrec' : ∃ U, BSTReconfig (.node a p.2.tree.toBT (Tree234.node2 b m r).toBT)
            q.tree.toBT U ∧ U.card ≤ 12 * (h + 1 - p.2.height) + 1 := by
          simpa only [q, InsRes.toBT_toSized] using hjrec
        have hstep3 := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
          (exists_reconfig_right hU2.ordered_dst hjrec')
        refine ⟨by omega, by omega, hlL_234,
          InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' (by omega)] at hj234),
          exists_reconfig_mem_le hstep3 (by omega), ?_⟩
        have hqpsi : q.tree.psi =
            (joinLeftAux (h + 1 - p.2.height) p.2.tree a (.node2 b m r)).psi :=
          InsRes.psi_toSized (h + 1) _
        simp only [psi] at hl_psi hjpsi ⊢; omega
      · simp only [hxa, ↓reduceIte]
        by_cases hxeqa : x = a
        · simp only [hxeqa, ↓reduceIte]; subst hxeqa
          refine ⟨by omega, le_rfl, hl234, ⟨hm234, hr234⟩,
            ⟨{x}, Finset.mem_singleton_self x, bstReconfig_root hord, by simp; omega⟩, ?_⟩
          simp only [psi]; omega
        · simp only [hxeqa, ↓reduceIte]
          have hax : a < x := lt_of_le_of_ne (not_lt.mp hxa) (Ne.symm hxeqa)
          have hxmr : x ∈ elements (.node b m.toBT r.toBT) := mem_right_of_gt hord hx hax
          by_cases hxb : x < b
          · simp only [hxb, ↓reduceIte]
            have hxm : x ∈ elements m.toBT := mem_left_of_lt hord.2.1 hxmr hxb
            obtain ⟨hmL_h, hmR_h, hmL_234, hmR_234, hm_rec, hm_psi⟩ := ih m hm234 hord.2.1.1 hxm
            set p := split234 h m x
            obtain ⟨U0, hx0, hU0, hU0c⟩ := exists_reconfig_mem_left hord.2.1 hm_rec
            have hrot1 := bstReconfig_rotLeft hU0.ordered_dst
            obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_trans ⟨U0, hx0, hU0, hU0c⟩
              ⟨{x, b}, hrot1, card_pair_le_two x b⟩
            obtain ⟨U2, hx2, hU2, hU2c⟩ :=
              exists_reconfig_mem_right hord ⟨U1, hx1, hU1, hU1c⟩
            have hrot2 := bstReconfig_rotRight hU2.ordered_dst
            obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
              ⟨{a, x}, hrot2, card_pair_le_two a x⟩
            have hjoinL := joinRightAux_spec (h - p.1.height) p.1.height l a p.1.tree
              (by rwa [Nat.add_sub_cancel' hmL_h]) hmL_234 hU3.ordered_dst.1
            dsimp only at hjoinL
            obtain ⟨hjL234, hjLrec, hjLpsi⟩ := hjoinL
            set qL := (joinRightAux (h - p.1.height) l a p.1.tree).toSized h
            have hqL_h : h ≤ qL.height ∧ qL.height ≤ h + 1 := InsRes.height_toSized_bounds h _
            have hjLrec' : ∃ U, BSTReconfig (.node a l.toBT p.1.tree.toBT) qL.tree.toBT U ∧
                U.card ≤ 12 * (h - p.1.height) + 1 := by
              simpa only [qL, InsRes.toBT_toSized] using hjLrec
            obtain ⟨U4, hx4, hU4, hU4c⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
              (exists_reconfig_left hU3.ordered_dst hjLrec')
            have hjoinR := joinLeftAux_spec (h - p.2.height) p.2.height p.2.tree b r hmR_234
              (by rwa [Nat.add_sub_cancel' hmR_h]) hU4.ordered_dst.2.1
            dsimp only at hjoinR
            obtain ⟨hjR234, hjRrec, hjRpsi⟩ := hjoinR
            set qR := (joinLeftAux (h - p.2.height) p.2.tree b r).toSized h
            have hqR_h : h ≤ qR.height ∧ qR.height ≤ h + 1 := InsRes.height_toSized_bounds h _
            have hjRrec' : ∃ U, BSTReconfig (.node b p.2.tree.toBT r.toBT) qR.tree.toBT U ∧
                U.card ≤ 12 * (h - p.2.height) + 1 := by
              simpa only [qR, InsRes.toBT_toSized] using hjRrec
            have hstep5 := exists_reconfig_mem_trans ⟨U4, hx4, hU4, hU4c⟩
              (exists_reconfig_right hU4.ordered_dst hjRrec')
            refine ⟨hqL_h.2, hqR_h.2,
              InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' hmL_h] at hjL234),
              InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' hmR_h] at hjR234),
              exists_reconfig_mem_le hstep5 (by omega), ?_⟩
            have hqLpsi : qL.tree.psi = (joinRightAux (h - p.1.height) l a p.1.tree).psi :=
              InsRes.psi_toSized h _
            have hqRpsi : qR.tree.psi = (joinLeftAux (h - p.2.height) p.2.tree b r).psi :=
              InsRes.psi_toSized h _
            simp only [psi] at hm_psi ⊢; omega
          · simp only [hxb, ↓reduceIte]
            by_cases hxeqb : x = b
            · simp only [hxeqb, ↓reduceIte]; subst hxeqb
              have hrot := bstReconfig_rotRight hord
              refine ⟨le_rfl, by omega, ⟨hl234, hm234⟩, hr234,
                ⟨{a, x}, Finset.mem_insert_of_mem (Finset.mem_singleton_self x), hrot,
                  (card_pair_le_two a x).trans (by omega)⟩, ?_⟩
              simp only [psi]; omega
            · simp only [hxeqb, ↓reduceIte]
              have hbx : b < x := lt_of_le_of_ne (not_lt.mp hxb) (Ne.symm hxeqb)
              have hxr : x ∈ elements r.toBT := mem_right_of_gt hord.2.1 hxmr hbx
              obtain ⟨hrL_h, hrR_h, hrL_234, hrR_234, hr_rec, hr_psi⟩ := ih r hr234 hord.2.1.2.1 hxr
              set p := split234 h r x
              obtain ⟨U0, hx0, hU0, hU0c⟩ := exists_reconfig_mem_right hord.2.1 hr_rec
              have hrot1 := bstReconfig_rotRight hU0.ordered_dst
              obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_trans ⟨U0, hx0, hU0, hU0c⟩
                ⟨{b, x}, hrot1, card_pair_le_two b x⟩
              obtain ⟨U2, hx2, hU2, hU2c⟩ :=
                exists_reconfig_mem_right hord ⟨U1, hx1, hU1, hU1c⟩
              have hrot2 := bstReconfig_rotRight hU2.ordered_dst
              obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
                ⟨{a, x}, hrot2, card_pair_le_two a x⟩
              have hrot3 := bstReconfig_rotRight hU3.ordered_dst.1
              obtain ⟨U4, hx4, hU4, hU4c⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
                (exists_reconfig_left hU3.ordered_dst ⟨{a, b}, hrot3, card_pair_le_two a b⟩)
              have hjoin := joinRightAux_spec (h + 1 - p.1.height) p.1.height (.node2 a l m) b
                p.1.tree (by rw [Nat.add_sub_cancel' (by omega)]; exact ⟨hl234, hm234⟩) hrL_234
                hU4.ordered_dst.1
              dsimp only at hjoin
              obtain ⟨hj234, hjrec, hjpsi⟩ := hjoin
              set q := (joinRightAux (h + 1 - p.1.height) (.node2 a l m) b p.1.tree).toSized (h + 1)
              have hq_h : q.height = h + 1 := by
                dsimp only [q]
                rw [show h + 1 - p.1.height = (h - p.1.height) + 1 by omega]
                exact height_joinRightAux_node2 _ _ _ _ _ _ _
              have hjrec' : ∃ U, BSTReconfig (.node b (Tree234.node2 a l m).toBT p.1.tree.toBT)
                  q.tree.toBT U ∧ U.card ≤ 12 * (h + 1 - p.1.height) + 1 := by
                simpa only [q, InsRes.toBT_toSized] using hjrec
              have hstep5 := exists_reconfig_mem_trans ⟨U4, hx4, hU4, hU4c⟩
                (exists_reconfig_left hU4.ordered_dst hjrec')
              refine ⟨by omega, by omega,
                InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' (by omega)] at hj234), hrR_234,
                exists_reconfig_mem_le hstep5 (by omega), ?_⟩
              have hqpsi : q.tree.psi =
                  (joinRightAux (h + 1 - p.1.height) (.node2 a l m) b p.1.tree).psi :=
                InsRes.psi_toSized (h + 1) _
              simp only [psi] at hr_psi hjpsi ⊢; omega
    | node4 a b c l m₁ m₂ r =>
      obtain ⟨hl234, hm₁234, hm₂234, hr234⟩ := ht
      have hab : a < b := hord.2.2.1 a (mem_elements_node.mpr (Or.inl rfl))
      have hbc : b < c := hord.2.2.2 c (mem_elements_node.mpr (Or.inl rfl))
      simp only [split234]
      by_cases hxa : x < a
      · simp only [hxa, ↓reduceIte]
        have hx1 : x ∈ elements (.node a l.toBT m₁.toBT) :=
          mem_left_of_lt hord hx (lt_trans hxa hab)
        have hxl : x ∈ elements l.toBT := mem_left_of_lt hord.1 hx1 hxa
        obtain ⟨hlL_h, hlR_h, hlL_234, hlR_234, hl_rec, hl_psi⟩ := ih l hl234 hord.1.1 hxl
        set p := split234 h l x
        obtain ⟨U0, hx0, hU0, hU0c⟩ := exists_reconfig_mem_left hord.1 hl_rec
        have hrot1 := bstReconfig_rotLeft hU0.ordered_dst
        obtain ⟨U1, hx1', hU1, hU1c⟩ := exists_reconfig_mem_trans ⟨U0, hx0, hU0, hU0c⟩
          ⟨{x, a}, hrot1, card_pair_le_two x a⟩
        obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_left hord ⟨U1, hx1', hU1, hU1c⟩
        have hrot2 := bstReconfig_rotLeft hU2.ordered_dst
        obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
          ⟨{x, b}, hrot2, card_pair_le_two x b⟩
        have hrot3 := bstReconfig_rotLeft hU3.ordered_dst.2.1
        obtain ⟨U4, hx4, hU4, hU4c⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
          (exists_reconfig_right hU3.ordered_dst ⟨{a, b}, hrot3, card_pair_le_two a b⟩)
        have hjoin := joinLeftAux_spec (h + 1 - p.2.height) p.2.height p.2.tree a
          (.node3 b c m₁ m₂ r) hlR_234
          (by rw [Nat.add_sub_cancel' (by omega)]; exact ⟨hm₁234, hm₂234, hr234⟩)
          hU4.ordered_dst.2.1
        dsimp only at hjoin
        obtain ⟨hj234, hjrec, hjpsi⟩ := hjoin
        set q := (joinLeftAux (h + 1 - p.2.height) p.2.tree a
          (.node3 b c m₁ m₂ r)).toSized (h + 1)
        have hq_h : q.height = h + 1 := by
          dsimp only [q]
          rw [show h + 1 - p.2.height = (h - p.2.height) + 1 by omega]
          exact height_joinLeftAux_node3 _ _ _ _ _ _ _ _ _
        have hjrec' : ∃ U, BSTReconfig (.node a p.2.tree.toBT (Tree234.node3 b c m₁ m₂ r).toBT)
            q.tree.toBT U ∧ U.card ≤ 12 * (h + 1 - p.2.height) + 1 := by
          simpa only [q, InsRes.toBT_toSized] using hjrec
        have hstep5 := exists_reconfig_mem_trans ⟨U4, hx4, hU4, hU4c⟩
          (exists_reconfig_right hU4.ordered_dst hjrec')
        refine ⟨by omega, by omega, hlL_234,
          InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' (by omega)] at hj234),
          exists_reconfig_mem_le hstep5 (by omega), ?_⟩
        have hqpsi : q.tree.psi =
            (joinLeftAux (h + 1 - p.2.height) p.2.tree a (.node3 b c m₁ m₂ r)).psi :=
          InsRes.psi_toSized (h + 1) _
        simp only [psi] at hl_psi hjpsi ⊢; omega
      · simp only [hxa, ↓reduceIte]
        by_cases hxeqa : x = a
        · simp only [hxeqa, ↓reduceIte]; subst hxeqa
          have hrot := bstReconfig_rotLeft hord
          refine ⟨by omega, le_rfl, hl234, ⟨hm₁234, hm₂234, hr234⟩,
            ⟨{x, b}, Finset.mem_insert_self x {b}, hrot,
              (card_pair_le_two x b).trans (by omega)⟩, ?_⟩
          simp only [psi]; omega
        · simp only [hxeqa, ↓reduceIte]
          have hax : a < x := lt_of_le_of_ne (not_lt.mp hxa) (Ne.symm hxeqa)
          by_cases hxb : x < b
          · simp only [hxb, ↓reduceIte]
            have hx1 : x ∈ elements (.node a l.toBT m₁.toBT) := mem_left_of_lt hord hx hxb
            have hxm : x ∈ elements m₁.toBT := mem_right_of_gt hord.1 hx1 hax
            obtain ⟨hmL_h, hmR_h, hmL_234, hmR_234, hm_rec, hm_psi⟩ := ih m₁ hm₁234 hord.1.2.1 hxm
            set p := split234 h m₁ x
            obtain ⟨U0, hx0, hU0, hU0c⟩ := exists_reconfig_mem_right hord.1 hm_rec
            have hrot1 := bstReconfig_rotRight hU0.ordered_dst
            obtain ⟨U1, hx1', hU1, hU1c⟩ := exists_reconfig_mem_trans ⟨U0, hx0, hU0, hU0c⟩
              ⟨{a, x}, hrot1, card_pair_le_two a x⟩
            obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_left hord ⟨U1, hx1', hU1, hU1c⟩
            have hrot2 := bstReconfig_rotLeft hU2.ordered_dst
            obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
              ⟨{x, b}, hrot2, card_pair_le_two x b⟩
            have hjoinL := joinRightAux_spec (h - p.1.height) p.1.height l a p.1.tree
              (by rwa [Nat.add_sub_cancel' hmL_h]) hmL_234 hU3.ordered_dst.1
            dsimp only at hjoinL
            obtain ⟨hjL234, hjLrec, hjLpsi⟩ := hjoinL
            set qL := (joinRightAux (h - p.1.height) l a p.1.tree).toSized h
            have hqL_h : h ≤ qL.height ∧ qL.height ≤ h + 1 := InsRes.height_toSized_bounds h _
            have hjLrec' : ∃ U, BSTReconfig (.node a l.toBT p.1.tree.toBT) qL.tree.toBT U ∧
                U.card ≤ 12 * (h - p.1.height) + 1 := by
              simpa only [qL, InsRes.toBT_toSized] using hjLrec
            obtain ⟨U4, hx4, hU4, hU4c⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
              (exists_reconfig_left hU3.ordered_dst hjLrec')
            have hjoinR := joinLeftAux_spec (h + 1 - p.2.height) p.2.height p.2.tree b
              (.node2 c m₂ r) hmR_234
              (by rw [Nat.add_sub_cancel' (by omega)]; exact ⟨hm₂234, hr234⟩)
              hU4.ordered_dst.2.1
            dsimp only at hjoinR
            obtain ⟨hjR234, hjRrec, hjRpsi⟩ := hjoinR
            set qR := (joinLeftAux (h + 1 - p.2.height) p.2.tree b (.node2 c m₂ r)).toSized (h + 1)
            have hqR_h : qR.height = h + 1 := by
              dsimp only [qR]
              rw [show h + 1 - p.2.height = (h - p.2.height) + 1 by omega]
              exact height_joinLeftAux_node2 _ _ _ _ _ _ _
            have hjRrec' : ∃ U, BSTReconfig (.node b p.2.tree.toBT (Tree234.node2 c m₂ r).toBT)
                qR.tree.toBT U ∧ U.card ≤ 12 * (h + 1 - p.2.height) + 1 := by
              simpa only [qR, InsRes.toBT_toSized] using hjRrec
            have hstep5 := exists_reconfig_mem_trans ⟨U4, hx4, hU4, hU4c⟩
              (exists_reconfig_right hU4.ordered_dst hjRrec')
            refine ⟨hqL_h.2, by omega,
              InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' hmL_h] at hjL234),
              InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' (by omega)] at hjR234),
              exists_reconfig_mem_le hstep5 (by omega), ?_⟩
            have hqLpsi : qL.tree.psi = (joinRightAux (h - p.1.height) l a p.1.tree).psi :=
              InsRes.psi_toSized h _
            have hqRpsi : qR.tree.psi =
                (joinLeftAux (h + 1 - p.2.height) p.2.tree b (.node2 c m₂ r)).psi :=
              InsRes.psi_toSized (h + 1) _
            simp only [psi] at hm_psi hjRpsi ⊢; omega
          · simp only [hxb, ↓reduceIte]
            by_cases hxeqb : x = b
            · simp only [hxeqb, ↓reduceIte]; subst hxeqb
              refine ⟨le_rfl, le_rfl, ⟨hl234, hm₁234⟩, ⟨hm₂234, hr234⟩,
                ⟨{x}, Finset.mem_singleton_self x, bstReconfig_root hord, by simp; omega⟩, ?_⟩
              simp only [psi]; omega
            · simp only [hxeqb, ↓reduceIte]
              have hbx : b < x := lt_of_le_of_ne (not_lt.mp hxb) (Ne.symm hxeqb)
              have hx2 : x ∈ elements (.node c m₂.toBT r.toBT) := mem_right_of_gt hord hx hbx
              by_cases hxc : x < c
              · simp only [hxc, ↓reduceIte]
                have hxm : x ∈ elements m₂.toBT := mem_left_of_lt hord.2.1 hx2 hxc
                obtain ⟨hmL_h, hmR_h, hmL_234, hmR_234, hm_rec, hm_psi⟩ :=
                  ih m₂ hm₂234 hord.2.1.1 hxm
                set p := split234 h m₂ x
                obtain ⟨U0, hx0, hU0, hU0c⟩ := exists_reconfig_mem_left hord.2.1 hm_rec
                have hrot1 := bstReconfig_rotLeft hU0.ordered_dst
                obtain ⟨U1, hx1', hU1, hU1c⟩ := exists_reconfig_mem_trans ⟨U0, hx0, hU0, hU0c⟩
                  ⟨{x, c}, hrot1, card_pair_le_two x c⟩
                obtain ⟨U2, hx2', hU2, hU2c⟩ :=
                  exists_reconfig_mem_right hord ⟨U1, hx1', hU1, hU1c⟩
                have hrot2 := bstReconfig_rotRight hU2.ordered_dst
                obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_trans ⟨U2, hx2', hU2, hU2c⟩
                  ⟨{b, x}, hrot2, card_pair_le_two b x⟩
                have hjoinL := joinRightAux_spec (h + 1 - p.1.height) p.1.height (.node2 a l m₁) b
                  p.1.tree (by rw [Nat.add_sub_cancel' (by omega)]; exact ⟨hl234, hm₁234⟩)
                  hmL_234 hU3.ordered_dst.1
                dsimp only at hjoinL
                obtain ⟨hjL234, hjLrec, hjLpsi⟩ := hjoinL
                set qL :=
                  (joinRightAux (h + 1 - p.1.height) (.node2 a l m₁) b p.1.tree).toSized (h + 1)
                have hqL_h : qL.height = h + 1 := by
                  dsimp only [qL]
                  rw [show h + 1 - p.1.height = (h - p.1.height) + 1 by omega]
                  exact height_joinRightAux_node2 _ _ _ _ _ _ _
                have hjLrec' : ∃ U, BSTReconfig (.node b (Tree234.node2 a l m₁).toBT p.1.tree.toBT)
                    qL.tree.toBT U ∧ U.card ≤ 12 * (h + 1 - p.1.height) + 1 := by
                  simpa only [qL, InsRes.toBT_toSized] using hjLrec
                obtain ⟨U4, hx4, hU4, hU4c⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
                  (exists_reconfig_left hU3.ordered_dst hjLrec')
                have hjoinR := joinLeftAux_spec (h - p.2.height) p.2.height p.2.tree c r hmR_234
                  (by rwa [Nat.add_sub_cancel' hmR_h]) hU4.ordered_dst.2.1
                dsimp only at hjoinR
                obtain ⟨hjR234, hjRrec, hjRpsi⟩ := hjoinR
                set qR := (joinLeftAux (h - p.2.height) p.2.tree c r).toSized h
                have hqR_h : h ≤ qR.height ∧ qR.height ≤ h + 1 := InsRes.height_toSized_bounds h _
                have hjRrec' : ∃ U, BSTReconfig (.node c p.2.tree.toBT r.toBT) qR.tree.toBT U ∧
                    U.card ≤ 12 * (h - p.2.height) + 1 := by
                  simpa only [qR, InsRes.toBT_toSized] using hjRrec
                have hstep5 := exists_reconfig_mem_trans ⟨U4, hx4, hU4, hU4c⟩
                  (exists_reconfig_right hU4.ordered_dst hjRrec')
                refine ⟨by omega, hqR_h.2,
                  InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' (by omega)] at hjL234),
                  InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' hmR_h] at hjR234),
                  exists_reconfig_mem_le hstep5 (by omega), ?_⟩
                have hqLpsi : qL.tree.psi =
                    (joinRightAux (h + 1 - p.1.height) (.node2 a l m₁) b p.1.tree).psi :=
                  InsRes.psi_toSized (h + 1) _
                have hqRpsi : qR.tree.psi = (joinLeftAux (h - p.2.height) p.2.tree c r).psi :=
                  InsRes.psi_toSized h _
                simp only [psi] at hm_psi hjLpsi ⊢; omega
              · simp only [hxc, ↓reduceIte]
                by_cases hxeqc : x = c
                · simp only [hxeqc, ↓reduceIte]; subst hxeqc
                  have hrot1 := bstReconfig_rotRight hord
                  have hrot2 := bstReconfig_rotLeft hrot1.ordered_dst.1
                  have hstep := exists_reconfig_mem_trans
                    ⟨{b, x}, Finset.mem_insert_of_mem (Finset.mem_singleton_self x), hrot1,
                      card_pair_le_two b x⟩
                    (exists_reconfig_left hrot1.ordered_dst ⟨{a, b}, hrot2, card_pair_le_two a b⟩)
                  refine ⟨le_rfl, by omega, ⟨hl234, hm₁234, hm₂234⟩, hr234,
                    exists_reconfig_mem_le hstep (by omega), ?_⟩
                  simp only [psi]; omega
                · simp only [hxeqc, ↓reduceIte]
                  have hcx : c < x := lt_of_le_of_ne (not_lt.mp hxc) (Ne.symm hxeqc)
                  have hxr : x ∈ elements r.toBT := mem_right_of_gt hord.2.1 hx2 hcx
                  obtain ⟨hrL_h, hrR_h, hrL_234, hrR_234, hr_rec, hr_psi⟩ :=
                    ih r hr234 hord.2.1.2.1 hxr
                  set p := split234 h r x
                  obtain ⟨U0, hx0, hU0, hU0c⟩ := exists_reconfig_mem_right hord.2.1 hr_rec
                  have hrot1 := bstReconfig_rotRight hU0.ordered_dst
                  obtain ⟨U1, hx1', hU1, hU1c⟩ := exists_reconfig_mem_trans ⟨U0, hx0, hU0, hU0c⟩
                    ⟨{c, x}, hrot1, card_pair_le_two c x⟩
                  obtain ⟨U2, hx2', hU2, hU2c⟩ :=
                    exists_reconfig_mem_right hord ⟨U1, hx1', hU1, hU1c⟩
                  have hrot2 := bstReconfig_rotRight hU2.ordered_dst
                  obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_trans ⟨U2, hx2', hU2, hU2c⟩
                    ⟨{b, x}, hrot2, card_pair_le_two b x⟩
                  have hrot3 := bstReconfig_rotRight hU3.ordered_dst.1
                  obtain ⟨U4, hx4, hU4, hU4c⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
                    (exists_reconfig_left hU3.ordered_dst ⟨{b, c}, hrot3, card_pair_le_two b c⟩)
                  have hrot4 := bstReconfig_rotLeft hU4.ordered_dst.1.1
                  obtain ⟨U5, hx5, hU5, hU5c⟩ := exists_reconfig_mem_trans ⟨U4, hx4, hU4, hU4c⟩
                    (exists_reconfig_left hU4.ordered_dst
                      (exists_reconfig_left hU4.ordered_dst.1
                        ⟨{a, b}, hrot4, card_pair_le_two a b⟩))
                  have hjoin := joinRightAux_spec (h + 1 - p.1.height) p.1.height
                    (.node3 a b l m₁ m₂) c p.1.tree
                    (by rw [Nat.add_sub_cancel' (by omega)]; exact ⟨hl234, hm₁234, hm₂234⟩)
                    hrL_234 hU5.ordered_dst.1
                  dsimp only at hjoin
                  obtain ⟨hj234, hjrec, hjpsi⟩ := hjoin
                  set q := (joinRightAux (h + 1 - p.1.height) (.node3 a b l m₁ m₂) c
                    p.1.tree).toSized (h + 1)
                  have hq_h : q.height = h + 1 := by
                    dsimp only [q]
                    rw [show h + 1 - p.1.height = (h - p.1.height) + 1 by omega]
                    exact height_joinRightAux_node3 _ _ _ _ _ _ _ _ _
                  have hjrec' : ∃ U, BSTReconfig
                      (.node c (Tree234.node3 a b l m₁ m₂).toBT p.1.tree.toBT) q.tree.toBT U ∧
                      U.card ≤ 12 * (h + 1 - p.1.height) + 1 := by
                    simpa only [q, InsRes.toBT_toSized] using hjrec
                  have hstep6 := exists_reconfig_mem_trans ⟨U5, hx5, hU5, hU5c⟩
                    (exists_reconfig_left hU5.ordered_dst hjrec')
                  refine ⟨by omega, by omega,
                    InsRes.is234_toSized (by rwa [Nat.add_sub_cancel' (by omega)] at hj234),
                    hrR_234, exists_reconfig_mem_le hstep6 (by omega), ?_⟩
                  have hqpsi : q.tree.psi =
                      (joinRightAux (h + 1 - p.1.height) (.node3 a b l m₁ m₂) c p.1.tree).psi :=
                    InsRes.psi_toSized (h + 1) _
                  simp only [psi] at hr_psi hjpsi ⊢; omega

/-- Helper: whenever `BSTReconfig t (.node x l r) U` holds, `l` and `r` partition `elements t \ {x}`
into keys `< x` and keys `> x`. -/
public theorem elements_split_of_reconfig {t l r : BinaryTree α} {x : α} {U : Finset α}
    (hrec : BSTReconfig t (.node x l r) U) :
    elements l = (elements t).filter (· < x) ∧
    elements r = (elements t).filter (x < ·) := by
  have hord := hrec.ordered_dst
  have hel := hrec.elements_eq
  constructor
  · ext y
    simp only [Finset.mem_filter, hel, mem_elements_node]
    constructor
    · intro hy; exact ⟨Or.inr (Or.inl hy), hord.2.2.1 y hy⟩
    · rintro ⟨rfl | hl | hr, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact hl
      · exact absurd (lt_trans hlt (hord.2.2.2 y hr)) (lt_irrefl _)
  · ext y
    simp only [Finset.mem_filter, hel, mem_elements_node]
    constructor
    · intro hy; exact ⟨Or.inr (Or.inr hy), hord.2.2.2 y hy⟩
    · rintro ⟨rfl | hl | hr, hgt⟩
      · exact absurd hgt (lt_irrefl _)
      · exact absurd (lt_trans (hord.2.2.1 y hl) hgt) (lt_irrefl _)
      · exact hr

end Split

end Tree234

end Papers.arxiv_2407_03666
