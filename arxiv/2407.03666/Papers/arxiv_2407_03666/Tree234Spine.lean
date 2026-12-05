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

public import Papers.arxiv_2407_03666.Tree234
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Inverted-Spine Finger Encoding and Spine Zippers for 2-3-4 Trees

This module defines the finger-aware binary search tree encoding `Tree234.toFingerBT` for a 2-3-4
tree, where the leftmost spine of the root's leftmost child and the rightmost spine of the root's
rightmost child are inverted so keys near either end of the block lie at depth `O(d)` proportional
to the height `d` of their distance from the endpoint.

## Main definitions

- `Tree234.peelLeft`, `Tree234.encodeRightSpine`, `Tree234.invertLeft`: inverted leftmost spine.
- `Tree234.peelRight`, `Tree234.encodeLeftSpine`, `Tree234.invertRight`: inverted rightmost spine.
- `Tree234.toFingerBT`: finger-encoded binary search tree representation of a 2-3-4 tree.
- `Tree234.LeftFrame`, `Tree234.RightFrame`, `Tree234.plugLeftZipper`, `Tree234.plugRightZipper`:
  spine zippers along the leftmost and rightmost paths of a 2-3-4 tree.

## Main results

- `Tree234.bstReconfig_encodeRightSpine_split`, `Tree234.bstReconfig_encodeRightSpine_join`,
  `Tree234.bstReconfig_encodeLeftSpine_split`, `Tree234.bstReconfig_encodeLeftSpine_join`:
  prefix split and reattachment along an inverted spine in `O(|prefix|)` touched nodes.
- `Tree234.bstReconfig_toBT_invertLeft`, `Tree234.bstReconfig_toBT_invertRight`,
  `Tree234.bstReconfig_toBT_toFingerBT`, `Tree234.bstReconfig_toFingerBT_toBT`: exact linear-height
  reconfigurations between standard and finger BST encodings.
- `Tree234.peelLeft_plugLeftZipper`, `Tree234.peelRight_plugRightZipper`: zipper-to-spine
  factorization identities.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

namespace Tree234

section SpineDefs

variable {α : Type*}

/-- Singleton list containing `t` if non-empty, or `[]` if `t = .nil`. -/
@[expose]
public def nonNilList : BinaryTree α → List (BinaryTree α)
  | .nil => []
  | .node a l r => [.node a l r]

/-- Collect `(key, rightSubtree)` pairs along the leftmost spine of a `Tree234`, bottom-to-top. -/
@[expose]
public def peelLeft : Tree234 α → List (α × BinaryTree α)
  | .leaf => []
  | .node2 a l r => peelLeft l ++ [(a, r.toBT)]
  | .node3 a b l m r => peelLeft l ++ [(a, m.toBT), (b, r.toBT)]
  | .node4 a b c l m₁ m₂ r => peelLeft l ++ [(a, m₁.toBT), (b, m₂.toBT), (c, r.toBT)]

/-- `peelLeft` on a leaf is empty. -/
@[simp] public theorem peelLeft_leaf : peelLeft (Tree234.leaf : Tree234 α) = [] := rfl
/-- `peelLeft` on a 2-node. -/
@[simp] public theorem peelLeft_node2 (a : α) (l r : Tree234 α) :
    peelLeft (.node2 a l r) = peelLeft l ++ [(a, r.toBT)] := rfl
/-- `peelLeft` on a 3-node. -/
@[simp] public theorem peelLeft_node3 (a b : α) (l m r : Tree234 α) :
    peelLeft (.node3 a b l m r) = peelLeft l ++ [(a, m.toBT), (b, r.toBT)] := rfl
/-- `peelLeft` on a 4-node. -/
@[simp] public theorem peelLeft_node4 (a b c : α) (l m₁ m₂ r : Tree234 α) :
    peelLeft (.node4 a b c l m₁ m₂ r) =
      peelLeft l ++ [(a, m₁.toBT), (b, m₂.toBT), (c, r.toBT)] := rfl

/-- Encode a bottom-to-top right-leaning spine with leftmost hanging tree `base`. -/
@[expose]
public def encodeRightSpine : BinaryTree α → List (α × BinaryTree α) → BinaryTree α
  | base, [] => base
  | base, (k, r) :: rest => .node k base (encodeRightSpine r rest)

/-- `encodeRightSpine` on an empty spine returns `base`. -/
@[simp] public theorem encodeRightSpine_nil (base : BinaryTree α) :
    encodeRightSpine base [] = base := rfl
/-- `encodeRightSpine` on a non-empty spine peels the head pair `(k, r)`. -/
@[simp] public theorem encodeRightSpine_cons (base : BinaryTree α) (k : α) (r : BinaryTree α)
    (rest : List (α × BinaryTree α)) :
    encodeRightSpine base ((k, r) :: rest) = .node k base (encodeRightSpine r rest) := rfl

/-- Inverted-left-spine binary tree encoding of a 2-3-4 tree. -/
@[expose]
public def invertLeft (t : Tree234 α) : BinaryTree α :=
  encodeRightSpine .nil (peelLeft t)

/-- Formula relating `invertLeft` to `encodeRightSpine` and `peelLeft`. -/
public theorem invertLeft_eq_encodeRightSpine (t : Tree234 α) :
    invertLeft t = encodeRightSpine .nil (peelLeft t) := rfl

/-- `invertLeft` of a leaf is `.nil`. -/
@[simp] public theorem invertLeft_leaf : invertLeft (Tree234.leaf : Tree234 α) = .nil := rfl

/-- Collect `(leftSubtree, key)` pairs along the rightmost spine of a `Tree234`, bottom-to-top. -/
@[expose]
public def peelRight : Tree234 α → List (BinaryTree α × α)
  | .leaf => []
  | .node2 a l r => peelRight r ++ [(l.toBT, a)]
  | .node3 a b l m r => peelRight r ++ [(m.toBT, b), (l.toBT, a)]
  | .node4 a b c l m₁ m₂ r => peelRight r ++ [(m₂.toBT, c), (m₁.toBT, b), (l.toBT, a)]

/-- `peelRight` on a leaf is empty. -/
@[simp] public theorem peelRight_leaf : peelRight (Tree234.leaf : Tree234 α) = [] := rfl
/-- `peelRight` on a 2-node. -/
@[simp] public theorem peelRight_node2 (a : α) (l r : Tree234 α) :
    peelRight (.node2 a l r) = peelRight r ++ [(l.toBT, a)] := rfl
/-- `peelRight` on a 3-node. -/
@[simp] public theorem peelRight_node3 (a b : α) (l m r : Tree234 α) :
    peelRight (.node3 a b l m r) = peelRight r ++ [(m.toBT, b), (l.toBT, a)] := rfl
/-- `peelRight` on a 4-node. -/
@[simp] public theorem peelRight_node4 (a b c : α) (l m₁ m₂ r : Tree234 α) :
    peelRight (.node4 a b c l m₁ m₂ r) =
      peelRight r ++ [(m₂.toBT, c), (m₁.toBT, b), (l.toBT, a)] := rfl

/-- Encode a bottom-to-top left-leaning spine with rightmost hanging tree `base`. -/
@[expose]
public def encodeLeftSpine : BinaryTree α → List (BinaryTree α × α) → BinaryTree α
  | base, [] => base
  | base, (l, k) :: rest => .node k (encodeLeftSpine l rest) base

/-- `encodeLeftSpine` on an empty spine returns `base`. -/
@[simp] public theorem encodeLeftSpine_nil (base : BinaryTree α) :
    encodeLeftSpine base [] = base := rfl
/-- `encodeLeftSpine` on a non-empty spine peels the head pair `(l, k)`. -/
@[simp] public theorem encodeLeftSpine_cons (base : BinaryTree α) (l : BinaryTree α) (k : α)
    (rest : List (BinaryTree α × α)) :
    encodeLeftSpine base ((l, k) :: rest) = .node k (encodeLeftSpine l rest) base := rfl

/-- Inverted-right-spine binary tree encoding of a 2-3-4 tree. -/
@[expose]
public def invertRight (t : Tree234 α) : BinaryTree α :=
  encodeLeftSpine .nil (peelRight t)

/-- Formula relating `invertRight` to `encodeLeftSpine` and `peelRight`. -/
public theorem invertRight_eq_encodeLeftSpine (t : Tree234 α) :
    invertRight t = encodeLeftSpine .nil (peelRight t) := rfl

/-- `invertRight` of a leaf is `.nil`. -/
@[simp] public theorem invertRight_leaf : invertRight (Tree234.leaf : Tree234 α) = .nil := rfl

/-- Finger-encoded BST representation of a 2-3-4 tree: the leftmost child of the root has its
leftmost spine inverted and the rightmost child of the root has its rightmost spine inverted. -/
@[expose]
public def toFingerBT : Tree234 α → BinaryTree α
  | .leaf => .nil
  | .node2 a l r => .node a (invertLeft l) (invertRight r)
  | .node3 a b l m r => .node a (invertLeft l) (.node b m.toBT (invertRight r))
  | .node4 a b c l m₁ m₂ r =>
      .node b (.node a (invertLeft l) m₁.toBT) (.node c m₂.toBT (invertRight r))

/-- `toFingerBT` of a leaf is `.nil`. -/
@[simp] public theorem toFingerBT_leaf : (Tree234.leaf : Tree234 α).toFingerBT = .nil := rfl
/-- `toFingerBT` of a 2-node. -/
@[simp] public theorem toFingerBT_node2 (a : α) (l r : Tree234 α) :
    (Tree234.node2 a l r).toFingerBT = .node a (invertLeft l) (invertRight r) := rfl
/-- `toFingerBT` of a 3-node. -/
@[simp] public theorem toFingerBT_node3 (a b : α) (l m r : Tree234 α) :
    (Tree234.node3 a b l m r).toFingerBT =
      .node a (invertLeft l) (.node b m.toBT (invertRight r)) := rfl
/-- `toFingerBT` of a 4-node. -/
@[simp] public theorem toFingerBT_node4 (a b c : α) (l m₁ m₂ r : Tree234 α) :
    (Tree234.node4 a b c l m₁ m₂ r).toFingerBT =
      .node b (.node a (invertLeft l) m₁.toBT) (.node c m₂.toBT (invertRight r)) := rfl

/-- Length of `peelLeft t` is at most `3 * h` for a height-`h` 2-3-4 tree. -/
public theorem peelLeft_length_le {h : ℕ} {t : Tree234 α} (ht : Is234 h t) :
    (peelLeft t).length ≤ 3 * h := by
  induction h generalizing t with
  | zero => cases t <;> simp [Is234, peelLeft] at ht ⊢
  | succ h ih =>
    cases t with
    | leaf => simp [Is234] at ht
    | node2 _ l _ => have := ih ht.1; simp [peelLeft]; omega
    | node3 _ _ l _ _ => have := ih ht.1; simp [peelLeft]; omega
    | node4 _ _ _ l _ _ _ => have := ih ht.1; simp [peelLeft]; omega

/-- Length of `peelRight t` is at most `3 * h` for a height-`h` 2-3-4 tree. -/
public theorem peelRight_length_le {h : ℕ} {t : Tree234 α} (ht : Is234 h t) :
    (peelRight t).length ≤ 3 * h := by
  induction h generalizing t with
  | zero => cases t <;> simp [Is234, peelRight] at ht ⊢
  | succ h ih =>
    cases t with
    | leaf => simp [Is234] at ht
    | node2 _ _ r => have := ih ht.2; simp [peelRight]; omega
    | node3 _ _ _ _ r => have := ih ht.2.2; simp [peelRight]; omega
    | node4 _ _ _ _ _ _ r => have := ih ht.2.2.2; simp [peelRight]; omega

end SpineDefs

section SpineReconfig

variable {α : Type*} [LinearOrder α]

/-- Keys along the leftmost spine of a `Tree234`. -/
@[expose]
public def leftSpineKeys : Tree234 α → Finset α
  | .leaf => ∅
  | .node2 a l _ => insert a (leftSpineKeys l)
  | .node3 a b l _ _ => insert a (insert b (leftSpineKeys l))
  | .node4 a b c l _ _ _ => insert a (insert b (insert c (leftSpineKeys l)))

/-- Keys along the rightmost spine of a `Tree234`. -/
@[expose]
public def rightSpineKeys : Tree234 α → Finset α
  | .leaf => ∅
  | .node2 a _ r => insert a (rightSpineKeys r)
  | .node3 a b _ _ r => insert a (insert b (rightSpineKeys r))
  | .node4 a b c _ _ _ r => insert a (insert b (insert c (rightSpineKeys r)))

/-- `leftSpineKeys t` has cardinality at most `3 * h`. -/
public theorem card_leftSpineKeys_le {h : ℕ} {t : Tree234 α} (ht : Is234 h t) :
    (leftSpineKeys t).card ≤ 3 * h := by
  induction h generalizing t with
  | zero => cases t <;> simp [Is234, leftSpineKeys] at ht ⊢
  | succ h ih =>
    cases t with
    | leaf => simp [Is234] at ht
    | node2 a l _ =>
      have := ih ht.1
      have h1 := Finset.card_insert_le a (leftSpineKeys l)
      simp only [leftSpineKeys]; omega
    | node3 a b l _ _ =>
      have := ih ht.1
      have h1 := Finset.card_insert_le a (insert b (leftSpineKeys l))
      have h2 := Finset.card_insert_le b (leftSpineKeys l)
      simp only [leftSpineKeys]; omega
    | node4 a b c l _ _ _ =>
      have := ih ht.1
      have h1 := Finset.card_insert_le a (insert b (insert c (leftSpineKeys l)))
      have h2 := Finset.card_insert_le b (insert c (leftSpineKeys l))
      have h3 := Finset.card_insert_le c (leftSpineKeys l)
      simp only [leftSpineKeys]; omega

/-- `rightSpineKeys t` has cardinality at most `3 * h`. -/
public theorem card_rightSpineKeys_le {h : ℕ} {t : Tree234 α} (ht : Is234 h t) :
    (rightSpineKeys t).card ≤ 3 * h := by
  induction h generalizing t with
  | zero => cases t <;> simp [Is234, rightSpineKeys] at ht ⊢
  | succ h ih =>
    cases t with
    | leaf => simp [Is234] at ht
    | node2 a _ r =>
      have := ih ht.2
      have h1 := Finset.card_insert_le a (rightSpineKeys r)
      simp only [rightSpineKeys]; omega
    | node3 a b _ _ r =>
      have := ih ht.2.2
      have h1 := Finset.card_insert_le a (insert b (rightSpineKeys r))
      have h2 := Finset.card_insert_le b (rightSpineKeys r)
      simp only [rightSpineKeys]; omega
    | node4 a b c _ _ _ r =>
      have := ih ht.2.2.2
      have h1 := Finset.card_insert_le a (insert b (insert c (rightSpineKeys r)))
      have h2 := Finset.card_insert_le b (insert c (rightSpineKeys r))
      have h3 := Finset.card_insert_le c (rightSpineKeys r)
      simp only [rightSpineKeys]; omega

private theorem isUpwardClosed_of_disjoint {t : BinaryTree α} {U : Finset α}
    (hdisj : Disjoint (elements t) U) : IsUpwardClosed t U := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    refine ⟨fun ⟨u, hu, huU⟩ => absurd huU (Finset.disjoint_left.mp hdisj hu),
      ihl (Finset.disjoint_left.mpr fun u hu =>
        Finset.disjoint_left.mp hdisj (mem_elements_node.mpr (Or.inr (Or.inl hu)))),
      ihr (Finset.disjoint_left.mpr fun u hu =>
        Finset.disjoint_left.mp hdisj (mem_elements_node.mpr (Or.inr (Or.inr hu))))⟩

private theorem hangingSubtrees_of_disjoint {t : BinaryTree α} {U : Finset α}
    (hdisj : Disjoint (elements t) U) : hangingSubtrees t U = nonNilList t := by
  cases t with
  | nil => rfl
  | node a l r =>
    have ha : a ∉ U := Finset.disjoint_left.mp hdisj (mem_elements_node.mpr (Or.inl rfl))
    simp [hangingSubtrees_node, nonNilList, ha]

private theorem card_pair_le_two' (a b : α) : ({a, b} : Finset α).card ≤ 2 := by
  calc
    ({a, b} : Finset α).card ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

/-- Split a prefix `ps` off `encodeRightSpine base (ps ++ (b, s) :: rest)` in `≤ 3 * ps.length + 1`
touched nodes. -/
public theorem bstReconfig_encodeRightSpine_split (base : BinaryTree α)
    (ps : List (α × BinaryTree α)) (b : α) (s : BinaryTree α) (rest : List (α × BinaryTree α))
    (hord : Ordered (encodeRightSpine base (ps ++ (b, s) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeRightSpine base (ps ++ (b, s) :: rest))
        (.node b (encodeRightSpine base ps) (encodeRightSpine s rest)) U ∧
      U.card ≤ 3 * ps.length + 1 := by
  induction ps generalizing base with
  | nil =>
    exact ⟨∅, bstReconfig_empty hord, by simp⟩
  | cons hd tail ih =>
    rcases hd with ⟨a, r⟩
    simp only [List.cons_append, encodeRightSpine] at hord ⊢
    obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_right hord (ih r hord.2.1)
    have hrot := bstReconfig_rotRight hU1.ordered_dst
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨{a, b}, hrot, card_pair_le_two' a b⟩) (by simp; omega)

/-- Reattach a prefix `ps` onto `encodeRightSpine s rest` at separator `b` in `≤ 3 * ps.length + 1`
touched nodes. -/
public theorem bstReconfig_encodeRightSpine_join (base : BinaryTree α)
    (ps : List (α × BinaryTree α)) (b : α) (s : BinaryTree α) (rest : List (α × BinaryTree α))
    (hord : Ordered (.node b (encodeRightSpine base ps) (encodeRightSpine s rest))) :
    ∃ U : Finset α,
      BSTReconfig (.node b (encodeRightSpine base ps) (encodeRightSpine s rest))
        (encodeRightSpine base (ps ++ (b, s) :: rest)) U ∧
      U.card ≤ 3 * ps.length + 1 := by
  induction ps generalizing base with
  | nil =>
    exact ⟨∅, bstReconfig_empty hord, by simp⟩
  | cons hd tail ih =>
    rcases hd with ⟨a, r⟩
    simp only [List.cons_append, encodeRightSpine] at hord ⊢
    have hrot := bstReconfig_rotLeft hord
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨{a, b}, hrot, card_pair_le_two' a b⟩
        (exists_reconfig_right hrot.ordered_dst (ih r hrot.ordered_dst.2.1))) (by simp; omega)

/-- Split a prefix `ps` off `encodeLeftSpine base (ps ++ (l, b) :: rest)` in `≤ 3 * ps.length + 1`
touched nodes. -/
public theorem bstReconfig_encodeLeftSpine_split (base : BinaryTree α)
    (ps : List (BinaryTree α × α)) (l : BinaryTree α) (b : α) (rest : List (BinaryTree α × α))
    (hord : Ordered (encodeLeftSpine base (ps ++ (l, b) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeLeftSpine base (ps ++ (l, b) :: rest))
        (.node b (encodeLeftSpine l rest) (encodeLeftSpine base ps)) U ∧
      U.card ≤ 3 * ps.length + 1 := by
  induction ps generalizing base with
  | nil =>
    exact ⟨∅, bstReconfig_empty hord, by simp⟩
  | cons hd tail ih =>
    rcases hd with ⟨s, a⟩
    simp only [List.cons_append, encodeLeftSpine] at hord ⊢
    obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_left hord (ih s hord.1)
    have hrot := bstReconfig_rotLeft hU1.ordered_dst
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨{b, a}, hrot, card_pair_le_two' b a⟩) (by simp; omega)

/-- Reattach a prefix `ps` onto `encodeLeftSpine l rest` at separator `b` in `≤ 3 * ps.length + 1`
touched nodes. -/
public theorem bstReconfig_encodeLeftSpine_join (base : BinaryTree α)
    (ps : List (BinaryTree α × α)) (l : BinaryTree α) (b : α) (rest : List (BinaryTree α × α))
    (hord : Ordered (.node b (encodeLeftSpine l rest) (encodeLeftSpine base ps))) :
    ∃ U : Finset α,
      BSTReconfig (.node b (encodeLeftSpine l rest) (encodeLeftSpine base ps))
        (encodeLeftSpine base (ps ++ (l, b) :: rest)) U ∧
      U.card ≤ 3 * ps.length + 1 := by
  induction ps generalizing base with
  | nil =>
    exact ⟨∅, bstReconfig_empty hord, by simp⟩
  | cons hd tail ih =>
    rcases hd with ⟨s, a⟩
    simp only [List.cons_append, encodeLeftSpine] at hord ⊢
    have hrot := bstReconfig_rotRight hord
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨{b, a}, hrot, card_pair_le_two' b a⟩
        (exists_reconfig_left hrot.ordered_dst (ih s hrot.ordered_dst.1))) (by simp; omega)

/-- `invertLeft t` is ordered and has the exact same elements as `t.toBT`. -/
public theorem ordered_and_elements_invertLeft {t : Tree234 α} (hord : Ordered t.toBT) :
    Ordered (invertLeft t) ∧ elements (invertLeft t) = elements t.toBT := by
  induction t with
  | leaf =>
    exact ⟨trivial, rfl⟩
  | node2 a l r ihl _ =>
    obtain ⟨hordL, helL⟩ := ihl hord.1
    have hnode : Ordered (.node a (invertLeft l) r.toBT) :=
      ⟨hordL, hord.2.1, fun u hu => hord.2.2.1 u (helL ▸ hu), hord.2.2.2⟩
    obtain ⟨_, hrec, _⟩ := bstReconfig_encodeRightSpine_join .nil (peelLeft l) a r.toBT [] hnode
    refine ⟨hrec.ordered_dst, ?_⟩
    simp only [invertLeft] at helL ⊢
    simp only [peelLeft]; rw [← hrec.elements_eq]
    ext u; simp only [encodeRightSpine, helL, mem_elements_node, toBT_node2]
  | node3 a b l m r ihl _ _ =>
    obtain ⟨hordL, helL⟩ := ihl hord.1
    have hnode : Ordered (.node a (invertLeft l) (.node b m.toBT r.toBT)) :=
      ⟨hordL, hord.2.1, fun u hu => hord.2.2.1 u (helL ▸ hu), hord.2.2.2⟩
    obtain ⟨_, hrec, _⟩ :=
      bstReconfig_encodeRightSpine_join .nil (peelLeft l) a m.toBT [(b, r.toBT)] hnode
    refine ⟨hrec.ordered_dst, ?_⟩
    simp only [invertLeft] at helL ⊢
    simp only [peelLeft]; rw [← hrec.elements_eq]
    ext u; simp only [encodeRightSpine, helL, mem_elements_node, toBT_node3]
  | node4 a b c l m₁ m₂ r ihl _ _ _ =>
    obtain ⟨hordL, helL⟩ := ihl hord.1.1
    have hrot := bstReconfig_rotLeft hord
    have hord' := hrot.ordered_dst
    have hnode : Ordered (.node a (invertLeft l) (.node b m₁.toBT (.node c m₂.toBT r.toBT))) :=
      ⟨hordL, hord'.2.1, fun u hu => hord'.2.2.1 u (helL ▸ hu), hord'.2.2.2⟩
    obtain ⟨_, hrec, _⟩ := bstReconfig_encodeRightSpine_join .nil (peelLeft l) a m₁.toBT
      [(b, m₂.toBT), (c, r.toBT)] hnode
    refine ⟨hrec.ordered_dst, ?_⟩
    simp only [invertLeft] at helL ⊢
    simp only [peelLeft]; rw [← hrec.elements_eq]
    ext u; simp only [encodeRightSpine, helL, mem_elements_node, toBT_node4, or_assoc, or_left_comm]

/-- `invertRight t` is ordered and has the exact same elements as `t.toBT`. -/
public theorem ordered_and_elements_invertRight {t : Tree234 α} (hord : Ordered t.toBT) :
    Ordered (invertRight t) ∧ elements (invertRight t) = elements t.toBT := by
  induction t with
  | leaf =>
    exact ⟨trivial, rfl⟩
  | node2 a l r _ ihr =>
    obtain ⟨hordR, helR⟩ := ihr hord.2.1
    have hnode : Ordered (.node a l.toBT (invertRight r)) :=
      ⟨hord.1, hordR, hord.2.2.1, fun u hu => hord.2.2.2 u (helR ▸ hu)⟩
    obtain ⟨_, hrec, _⟩ := bstReconfig_encodeLeftSpine_join .nil (peelRight r) l.toBT a [] hnode
    refine ⟨hrec.ordered_dst, ?_⟩
    simp only [invertRight] at helR ⊢
    simp only [peelRight]; rw [← hrec.elements_eq]
    ext u; simp only [encodeLeftSpine, helR, mem_elements_node, toBT_node2]
  | node3 a b l m r _ _ ihr =>
    obtain ⟨hordR, helR⟩ := ihr hord.2.1.2.1
    have hrot := bstReconfig_rotRight hord
    have hord' := hrot.ordered_dst
    have hnode : Ordered (.node b (.node a l.toBT m.toBT) (invertRight r)) :=
      ⟨hord'.1, hordR, hord'.2.2.1, fun u hu => hord'.2.2.2 u (helR ▸ hu)⟩
    obtain ⟨_, hrec, _⟩ :=
      bstReconfig_encodeLeftSpine_join .nil (peelRight r) m.toBT b [(l.toBT, a)] hnode
    refine ⟨hrec.ordered_dst, ?_⟩
    simp only [invertRight] at helR ⊢
    simp only [peelRight]; rw [← hrec.elements_eq]
    ext u; simp only [encodeLeftSpine, helR, mem_elements_node, toBT_node3, or_assoc, or_left_comm]
  | node4 a b c l m₁ m₂ r _ _ _ ihr =>
    obtain ⟨hordR, helR⟩ := ihr hord.2.1.2.1
    have hrot := bstReconfig_rotRight hord
    have hord' := hrot.ordered_dst
    have hnode : Ordered (.node c (.node b (.node a l.toBT m₁.toBT) m₂.toBT) (invertRight r)) :=
      ⟨hord'.1, hordR, hord'.2.2.1, fun u hu => hord'.2.2.2 u (helR ▸ hu)⟩
    obtain ⟨_, hrec, _⟩ := bstReconfig_encodeLeftSpine_join .nil (peelRight r) m₂.toBT c
      [(m₁.toBT, b), (l.toBT, a)] hnode
    refine ⟨hrec.ordered_dst, ?_⟩
    simp only [invertRight] at helR ⊢
    simp only [peelRight]; rw [← hrec.elements_eq]
    ext u; simp only [encodeLeftSpine, helR, mem_elements_node, toBT_node4, or_assoc, or_left_comm]

private theorem leftSpineKeys_subset_elements (t : Tree234 α) :
    leftSpineKeys t ⊆ elements t.toBT := by
  induction t with
  | leaf => simp [leftSpineKeys]
  | node2 a l r ihl _ =>
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact mem_elements_node.mpr (Or.inl rfl)
    · exact mem_elements_node.mpr (Or.inr (Or.inl (ihl hu')))
  | node3 a b l m r ihl _ _ =>
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · exact mem_elements_node.mpr (Or.inl rfl)
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inl rfl))))
      · exact mem_elements_node.mpr (Or.inr (Or.inl (ihl hu2)))
  | node4 a b c l m₁ m₂ r ihl _ _ _ =>
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · exact mem_elements_node.mpr (Or.inr (Or.inl (mem_elements_node.mpr (Or.inl rfl))))
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact mem_elements_node.mpr (Or.inl rfl)
      · rcases Finset.mem_insert.mp hu2 with rfl | hu3
        · exact mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inl rfl))))
        · exact mem_elements_node.mpr
            (Or.inr (Or.inl (mem_elements_node.mpr (Or.inr (Or.inl (ihl hu3))))))

private theorem rightSpineKeys_subset_elements (t : Tree234 α) :
    rightSpineKeys t ⊆ elements t.toBT := by
  induction t with
  | leaf => simp [rightSpineKeys]
  | node2 a l r _ ihr =>
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact mem_elements_node.mpr (Or.inl rfl)
    · exact mem_elements_node.mpr (Or.inr (Or.inr (ihr hu')))
  | node3 a b l m r _ _ ihr =>
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · exact mem_elements_node.mpr (Or.inl rfl)
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inl rfl))))
      · exact mem_elements_node.mpr
          (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr (ihr hu2))))))
  | node4 a b c l m₁ m₂ r _ _ _ ihr =>
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · exact mem_elements_node.mpr (Or.inr (Or.inl (mem_elements_node.mpr (Or.inl rfl))))
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact mem_elements_node.mpr (Or.inl rfl)
      · rcases Finset.mem_insert.mp hu2 with rfl | hu3
        · exact mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inl rfl))))
        · exact mem_elements_node.mpr
            (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr (ihr hu3))))))

private theorem encodeRightSpine_upwardClosed_and_hanging (base : BinaryTree α)
    (ps : List (α × BinaryTree α)) (U : Finset α)
    (hbase : Disjoint (elements base) U)
    (hps : ∀ p ∈ ps, p.1 ∈ U ∧ Disjoint (elements p.2) U) :
    IsUpwardClosed (encodeRightSpine base ps) U ∧
      hangingSubtrees (encodeRightSpine base ps) U =
        nonNilList base ++ ps.flatMap (fun p => nonNilList p.2) := by
  induction ps generalizing base with
  | nil =>
    exact ⟨isUpwardClosed_of_disjoint hbase,
      by simp [encodeRightSpine, hangingSubtrees_of_disjoint hbase]⟩
  | cons hd tail ih =>
    rcases hd with ⟨k, r⟩
    have hkd := hps (k, r) (List.mem_cons_self ..)
    have htail := ih r hkd.2 (fun p hp => hps p (List.mem_cons_of_mem _ hp))
    refine ⟨⟨fun _ => hkd.1, isUpwardClosed_of_disjoint hbase, htail.1⟩, ?_⟩
    simp only [encodeRightSpine, hangingSubtrees_node, hkd.1, ↓reduceIte,
      hangingSubtrees_of_disjoint hbase, htail.2, List.flatMap_cons]

private theorem encodeLeftSpine_upwardClosed_and_hanging (base : BinaryTree α)
    (ps : List (BinaryTree α × α)) (U : Finset α)
    (hbase : Disjoint (elements base) U)
    (hps : ∀ p ∈ ps, p.2 ∈ U ∧ Disjoint (elements p.1) U) :
    IsUpwardClosed (encodeLeftSpine base ps) U ∧
      hangingSubtrees (encodeLeftSpine base ps) U =
        ps.reverse.flatMap (fun p => nonNilList p.1) ++ nonNilList base := by
  induction ps generalizing base with
  | nil =>
    exact ⟨isUpwardClosed_of_disjoint hbase,
      by simp [encodeLeftSpine, hangingSubtrees_of_disjoint hbase]⟩
  | cons hd tail ih =>
    rcases hd with ⟨l, k⟩
    have hkd := hps (l, k) (List.mem_cons_self ..)
    have htail := ih l hkd.2 (fun p hp => hps p (List.mem_cons_of_mem _ hp))
    refine ⟨⟨fun _ => hkd.1, htail.1, isUpwardClosed_of_disjoint hbase⟩, ?_⟩
    simp only [encodeLeftSpine, hangingSubtrees_node, hkd.1, ↓reduceIte,
      hangingSubtrees_of_disjoint hbase, htail.2, List.reverse_cons, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem toBT_leftSpine_props {t : Tree234 α} {U : Finset α}
    (hord : Ordered t.toBT) (hsub : leftSpineKeys t ⊆ U)
    (hdisj_above : ∀ u ∈ elements t.toBT, u ∈ U → u ∈ leftSpineKeys t) :
    IsUpwardClosed t.toBT U ∧
    hangingSubtrees t.toBT U = (peelLeft t).flatMap (fun p => nonNilList p.2) ∧
    (∀ p ∈ peelLeft t, p.1 ∈ U ∧ Disjoint (elements p.2) U) := by
  induction t with
  | leaf =>
    exact ⟨trivial, rfl, fun _ h => by simp [peelLeft] at h⟩
  | node2 a l r ihl _ =>
    have haU : a ∈ U := hsub (Finset.mem_insert_self a _)
    have hlsub : leftSpineKeys l ⊆ U := fun u hu => hsub (Finset.mem_insert_of_mem hu)
    have hldisj : ∀ u ∈ elements l.toBT, u ∈ U → u ∈ leftSpineKeys l := by
      intro u hul huU
      have h1 := hdisj_above u (mem_elements_node.mpr (Or.inr (Or.inl hul))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact absurd (hord.2.2.1 u hul) (lt_irrefl _)
      · exact h2
    have hrdisj : Disjoint (elements r.toBT) U := by
      rw [Finset.disjoint_left]; intro u hur huU
      have h1 := hdisj_above u (mem_elements_node.mpr (Or.inr (Or.inr hur))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ (hord.2.2.2 u hur)
      · exact lt_irrefl _ (lt_trans (hord.2.2.1 u (leftSpineKeys_subset_elements l h2))
          (hord.2.2.2 u hur))
    obtain ⟨hlup, hlhang, hlpeel⟩ := ihl hord.1 hlsub hldisj
    refine ⟨⟨fun _ => haU, hlup, isUpwardClosed_of_disjoint hrdisj⟩, ?_, ?_⟩
    · simp only [toBT_node2, hangingSubtrees_node, haU, ↓reduceIte, hlhang,
      hangingSubtrees_of_disjoint hrdisj, peelLeft, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hlpeel p hp1
      · simp only [List.mem_singleton] at hp2; subst hp2; exact ⟨haU, hrdisj⟩
  | node3 a b l m r ihl _ _ =>
    have haU : a ∈ U := hsub (Finset.mem_insert_self a _)
    have hbU : b ∈ U := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have hab : a < b := hord.2.2.2 b (mem_elements_node.mpr (Or.inl rfl))
    have hlsub : leftSpineKeys l ⊆ U := fun u hu =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
    have hldisj : ∀ u ∈ elements l.toBT, u ∈ U → u ∈ leftSpineKeys l := by
      intro u hul huU
      have h1 := hdisj_above u (mem_elements_node.mpr (Or.inr (Or.inl hul))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact absurd (hord.2.2.1 u hul) (lt_irrefl _)
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact absurd (lt_trans (hord.2.2.1 u hul) hab) (lt_irrefl _)
        · exact h3
    have hmdisj : Disjoint (elements m.toBT) U := by
      rw [Finset.disjoint_left]; intro u hum huU
      have hau : a < u := hord.2.2.2 u (mem_elements_node.mpr (Or.inr (Or.inl hum)))
      have hub : u < b := hord.2.1.2.2.1 u hum
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inl hum)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ hau
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ hub
        · exact lt_irrefl _ (lt_trans (hord.2.2.1 u (leftSpineKeys_subset_elements l h3)) hau)
    have hrdisj : Disjoint (elements r.toBT) U := by
      rw [Finset.disjoint_left]; intro u hur huU
      have hbu : b < u := hord.2.1.2.2.2 u hur
      have hau : a < u := lt_trans hab hbu
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hur)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ hau
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ hbu
        · exact lt_irrefl _ (lt_trans (hord.2.2.1 u (leftSpineKeys_subset_elements l h3)) hau)
    obtain ⟨hlup, hlhang, hlpeel⟩ := ihl hord.1 hlsub hldisj
    refine ⟨⟨fun _ => haU, hlup,
      ⟨fun _ => hbU, isUpwardClosed_of_disjoint hmdisj, isUpwardClosed_of_disjoint hrdisj⟩⟩,
      ?_, ?_⟩
    · simp only [toBT_node3, hangingSubtrees_node, haU, hbU, ↓reduceIte, hlhang,
      hangingSubtrees_of_disjoint hmdisj, hangingSubtrees_of_disjoint hrdisj, peelLeft,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hlpeel p hp1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
        rcases hp2 with rfl | rfl
        · exact ⟨haU, hmdisj⟩
        · exact ⟨hbU, hrdisj⟩
  | node4 a b c l m₁ m₂ r ihl _ _ _ =>
    have haU : a ∈ U := hsub (Finset.mem_insert_self a _)
    have hbU : b ∈ U := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have hcU : c ∈ U :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self c _)))
    have hab : a < b := hord.2.2.1 a (mem_elements_node.mpr (Or.inl rfl))
    have hbc : b < c := hord.2.2.2 c (mem_elements_node.mpr (Or.inl rfl))
    have hlsub : leftSpineKeys l ⊆ U := fun u hu =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)))
    have hldisj : ∀ u ∈ elements l.toBT, u ∈ U → u ∈ leftSpineKeys l := by
      intro u hul huU
      have hua : u < a := hord.1.2.2.1 u hul
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inl (mem_elements_node.mpr (Or.inr (Or.inl hul)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact absurd hua (lt_irrefl _)
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact absurd (lt_trans hua hab) (lt_irrefl _)
        · rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact absurd (lt_trans (lt_trans hua hab) hbc) (lt_irrefl _)
          · exact h4
    have hm1disj : Disjoint (elements m₁.toBT) U := by
      rw [Finset.disjoint_left]; intro u hum huU
      have hau : a < u := hord.1.2.2.2 u hum
      have hub : u < b := hord.2.2.1 u (mem_elements_node.mpr (Or.inr (Or.inr hum)))
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inl (mem_elements_node.mpr (Or.inr (Or.inr hum)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ hau
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ hub
        · rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact lt_irrefl _ (lt_trans hub hbc)
          · exact lt_irrefl _ (lt_trans (hord.1.2.2.1 u (leftSpineKeys_subset_elements l h4)) hau)
    have hm2disj : Disjoint (elements m₂.toBT) U := by
      rw [Finset.disjoint_left]; intro u hum huU
      have hbu : b < u := hord.2.2.2 u (mem_elements_node.mpr (Or.inr (Or.inl hum)))
      have huc : u < c := hord.2.1.2.2.1 u hum
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inl hum)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ (lt_trans hab hbu)
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ hbu
        · rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact lt_irrefl _ huc
          · exact lt_irrefl _
              (lt_trans (hord.1.2.2.1 u (leftSpineKeys_subset_elements l h4)) (lt_trans hab hbu))
    have hrdisj : Disjoint (elements r.toBT) U := by
      rw [Finset.disjoint_left]; intro u hur huU
      have hcu : c < u := hord.2.1.2.2.2 u hur
      have hbu : b < u := lt_trans hbc hcu
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hur)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ (lt_trans hab hbu)
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ hbu
        · rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact lt_irrefl _ hcu
          · exact lt_irrefl _
              (lt_trans (hord.1.2.2.1 u (leftSpineKeys_subset_elements l h4)) (lt_trans hab hbu))
    obtain ⟨hlup, hlhang, hlpeel⟩ := ihl hord.1.1 hlsub hldisj
    refine ⟨⟨fun _ => hbU, ⟨fun _ => haU, hlup, isUpwardClosed_of_disjoint hm1disj⟩,
      ⟨fun _ => hcU, isUpwardClosed_of_disjoint hm2disj, isUpwardClosed_of_disjoint hrdisj⟩⟩,
      ?_, ?_⟩
    · simp only [toBT_node4, hangingSubtrees_node, haU, hbU, hcU, ↓reduceIte, hlhang,
      hangingSubtrees_of_disjoint hm1disj, hangingSubtrees_of_disjoint hm2disj,
        hangingSubtrees_of_disjoint hrdisj, peelLeft, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc]
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hlpeel p hp1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
        rcases hp2 with rfl | rfl | rfl
        · exact ⟨haU, hm1disj⟩
        · exact ⟨hbU, hm2disj⟩
        · exact ⟨hcU, hrdisj⟩

private theorem toBT_rightSpine_props {t : Tree234 α} {U : Finset α}
    (hord : Ordered t.toBT) (hsub : rightSpineKeys t ⊆ U)
    (hdisj_above : ∀ u ∈ elements t.toBT, u ∈ U → u ∈ rightSpineKeys t) :
    IsUpwardClosed t.toBT U ∧
    hangingSubtrees t.toBT U = (peelRight t).reverse.flatMap (fun p => nonNilList p.1) ∧
    (∀ p ∈ peelRight t, p.2 ∈ U ∧ Disjoint (elements p.1) U) := by
  induction t with
  | leaf =>
    exact ⟨trivial, rfl, fun _ h => by simp [peelRight] at h⟩
  | node2 a l r _ ihr =>
    have haU : a ∈ U := hsub (Finset.mem_insert_self a _)
    have hrsub : rightSpineKeys r ⊆ U := fun u hu => hsub (Finset.mem_insert_of_mem hu)
    have hrdisj : ∀ u ∈ elements r.toBT, u ∈ U → u ∈ rightSpineKeys r := by
      intro u hur huU
      have h1 := hdisj_above u (mem_elements_node.mpr (Or.inr (Or.inr hur))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact absurd (hord.2.2.2 u hur) (lt_irrefl _)
      · exact h2
    have hldisj : Disjoint (elements l.toBT) U := by
      rw [Finset.disjoint_left]; intro u hul huU
      have h1 := hdisj_above u (mem_elements_node.mpr (Or.inr (Or.inl hul))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ (hord.2.2.1 u hul)
      · exact lt_irrefl _ (lt_trans (hord.2.2.1 u hul)
          (hord.2.2.2 u (rightSpineKeys_subset_elements r h2)))
    obtain ⟨hrup, hrhang, hrpeel⟩ := ihr hord.2.1 hrsub hrdisj
    refine ⟨⟨fun _ => haU, isUpwardClosed_of_disjoint hldisj, hrup⟩, ?_, ?_⟩
    · simp only [toBT_node2, hangingSubtrees_node, haU, ↓reduceIte, hrhang,
      hangingSubtrees_of_disjoint hldisj, peelRight, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hrpeel p hp1
      · simp only [List.mem_singleton] at hp2; subst hp2; exact ⟨haU, hldisj⟩
  | node3 a b l m r _ _ ihr =>
    have haU : a ∈ U := hsub (Finset.mem_insert_self a _)
    have hbU : b ∈ U := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have hab : a < b := hord.2.2.2 b (mem_elements_node.mpr (Or.inl rfl))
    have hrsub : rightSpineKeys r ⊆ U := fun u hu =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
    have hrdisj : ∀ u ∈ elements r.toBT, u ∈ U → u ∈ rightSpineKeys r := by
      intro u hur huU
      have hbu : b < u := hord.2.1.2.2.2 u hur
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hur)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact absurd (lt_trans hab hbu) (lt_irrefl _)
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact absurd hbu (lt_irrefl _)
        · exact h3
    have hldisj : Disjoint (elements l.toBT) U := by
      rw [Finset.disjoint_left]; intro u hul huU
      have hua : u < a := hord.2.2.1 u hul
      have h1 := hdisj_above u (mem_elements_node.mpr (Or.inr (Or.inl hul))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ hua
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ (lt_trans hua hab)
        · exact lt_irrefl _ (lt_trans (lt_trans hua hab)
            (hord.2.1.2.2.2 u (rightSpineKeys_subset_elements r h3)))
    have hmdisj : Disjoint (elements m.toBT) U := by
      rw [Finset.disjoint_left]; intro u hum huU
      have hau : a < u := hord.2.2.2 u (mem_elements_node.mpr (Or.inr (Or.inl hum)))
      have hub : u < b := hord.2.1.2.2.1 u hum
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inl hum)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ hau
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ hub
        · exact lt_irrefl _ (lt_trans hub (hord.2.1.2.2.2 u (rightSpineKeys_subset_elements r h3)))
    obtain ⟨hrup, hrhang, hrpeel⟩ := ihr hord.2.1.2.1 hrsub hrdisj
    refine ⟨⟨fun _ => haU, isUpwardClosed_of_disjoint hldisj,
      ⟨fun _ => hbU, isUpwardClosed_of_disjoint hmdisj, hrup⟩⟩, ?_, ?_⟩
    · simp only [toBT_node3, hangingSubtrees_node, haU, hbU, ↓reduceIte, hrhang,
      hangingSubtrees_of_disjoint hldisj, hangingSubtrees_of_disjoint hmdisj, peelRight,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.append_assoc]
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hrpeel p hp1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
        rcases hp2 with rfl | rfl
        · exact ⟨hbU, hmdisj⟩
        · exact ⟨haU, hldisj⟩
  | node4 a b c l m₁ m₂ r _ _ _ ihr =>
    have haU : a ∈ U := hsub (Finset.mem_insert_self a _)
    have hbU : b ∈ U := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have hcU : c ∈ U :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self c _)))
    have hab : a < b := hord.2.2.1 a (mem_elements_node.mpr (Or.inl rfl))
    have hbc : b < c := hord.2.2.2 c (mem_elements_node.mpr (Or.inl rfl))
    have hrsub : rightSpineKeys r ⊆ U := fun u hu =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)))
    have hrdisj : ∀ u ∈ elements r.toBT, u ∈ U → u ∈ rightSpineKeys r := by
      intro u hur huU
      have hcu : c < u := hord.2.1.2.2.2 u hur
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hur)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact absurd (lt_trans (lt_trans hab hbc) hcu) (lt_irrefl _)
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact absurd (lt_trans hbc hcu) (lt_irrefl _)
        · rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact absurd hcu (lt_irrefl _)
          · exact h4
    have hldisj : Disjoint (elements l.toBT) U := by
      rw [Finset.disjoint_left]; intro u hul huU
      have hua : u < a := hord.1.2.2.1 u hul
      have huc : u < c := lt_trans (lt_trans hua hab) hbc
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inl (mem_elements_node.mpr (Or.inr (Or.inl hul)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ hua
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ (lt_trans hua hab)
        · rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact lt_irrefl _ huc
          · exact lt_irrefl _
              (lt_trans huc (hord.2.1.2.2.2 u (rightSpineKeys_subset_elements r h4)))
    have hm1disj : Disjoint (elements m₁.toBT) U := by
      rw [Finset.disjoint_left]; intro u hum huU
      have hau : a < u := hord.1.2.2.2 u hum
      have hub : u < b := hord.2.2.1 u (mem_elements_node.mpr (Or.inr (Or.inr hum)))
      have huc : u < c := lt_trans hub hbc
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inl (mem_elements_node.mpr (Or.inr (Or.inr hum)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ hau
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ hub
        · rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact lt_irrefl _ huc
          · exact lt_irrefl _
              (lt_trans huc (hord.2.1.2.2.2 u (rightSpineKeys_subset_elements r h4)))
    have hm2disj : Disjoint (elements m₂.toBT) U := by
      rw [Finset.disjoint_left]; intro u hum huU
      have hbu : b < u := hord.2.2.2 u (mem_elements_node.mpr (Or.inr (Or.inl hum)))
      have huc : u < c := hord.2.1.2.2.1 u hum
      have h1 := hdisj_above u
        (mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inl hum)))))) huU
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact lt_irrefl _ (lt_trans hab hbu)
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact lt_irrefl _ hbu
        · rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact lt_irrefl _ huc
          · exact lt_irrefl _
              (lt_trans huc (hord.2.1.2.2.2 u (rightSpineKeys_subset_elements r h4)))
    obtain ⟨hrup, hrhang, hrpeel⟩ := ihr hord.2.1.2.1 hrsub hrdisj
    refine ⟨⟨fun _ => hbU,
      ⟨fun _ => haU, isUpwardClosed_of_disjoint hldisj, isUpwardClosed_of_disjoint hm1disj⟩,
      ⟨fun _ => hcU, isUpwardClosed_of_disjoint hm2disj, hrup⟩⟩, ?_, ?_⟩
    · simp only [toBT_node4, hangingSubtrees_node, haU, hbU, hcU, ↓reduceIte, hrhang,
      hangingSubtrees_of_disjoint hldisj, hangingSubtrees_of_disjoint hm1disj,
        hangingSubtrees_of_disjoint hm2disj, peelRight, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.append_assoc]
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hrpeel p hp1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
        rcases hp2 with rfl | rfl | rfl
        · exact ⟨hcU, hm2disj⟩
        · exact ⟨hbU, hm1disj⟩
        · exact ⟨haU, hldisj⟩

/-- Reconfigure `t.toBT` to `invertLeft t` by touching only `leftSpineKeys t` (`≤ 3 * h`). -/
public theorem bstReconfig_toBT_invertLeft {h : ℕ} {t : Tree234 α}
    (ht : Is234 h t) (hord : Ordered t.toBT) :
    ∃ U : Finset α, BSTReconfig t.toBT (invertLeft t) U ∧ U.card ≤ 3 * h := by
  obtain ⟨hordI, helI⟩ := ordered_and_elements_invertLeft hord
  obtain ⟨hup1, hhang1, hpeel⟩ :=
    toBT_leftSpine_props hord Finset.Subset.rfl (fun _ _ hu => hu)
  obtain ⟨hup2, hhang2⟩ := encodeRightSpine_upwardClosed_and_hanging .nil (peelLeft t)
    (leftSpineKeys t) (by simp [elements]) hpeel
  refine ⟨leftSpineKeys t, ⟨hord, hordI, helI.symm,
    ⟨leftSpineKeys_subset_elements t, hup1⟩,
    ⟨helI.symm ▸ leftSpineKeys_subset_elements t, hup2⟩, ?_⟩, card_leftSpineKeys_le ht⟩
  simp only [invertLeft, hhang1, hhang2, nonNilList, List.nil_append]

/-- Reconfigure `invertLeft t` to `t.toBT` by touching at most `3 * h` keys. -/
public theorem bstReconfig_invertLeft_toBT {h : ℕ} {t : Tree234 α}
    (ht : Is234 h t) (hord : Ordered t.toBT) :
    ∃ U : Finset α, BSTReconfig (invertLeft t) t.toBT U ∧ U.card ≤ 3 * h := by
  obtain ⟨U, hU, hUc⟩ := bstReconfig_toBT_invertLeft ht hord
  exact ⟨U, hU.symm, hUc⟩

/-- Reconfigure `t.toBT` to `invertRight t` by touching only `rightSpineKeys t` (`≤ 3 * h`). -/
public theorem bstReconfig_toBT_invertRight {h : ℕ} {t : Tree234 α}
    (ht : Is234 h t) (hord : Ordered t.toBT) :
    ∃ U : Finset α, BSTReconfig t.toBT (invertRight t) U ∧ U.card ≤ 3 * h := by
  obtain ⟨hordI, helI⟩ := ordered_and_elements_invertRight hord
  obtain ⟨hup1, hhang1, hpeel⟩ :=
    toBT_rightSpine_props hord Finset.Subset.rfl (fun _ _ hu => hu)
  obtain ⟨hup2, hhang2⟩ := encodeLeftSpine_upwardClosed_and_hanging .nil (peelRight t)
    (rightSpineKeys t) (by simp [elements]) hpeel
  refine ⟨rightSpineKeys t, ⟨hord, hordI, helI.symm,
    ⟨rightSpineKeys_subset_elements t, hup1⟩,
    ⟨helI.symm ▸ rightSpineKeys_subset_elements t, hup2⟩, ?_⟩, card_rightSpineKeys_le ht⟩
  simp only [invertRight, hhang1, hhang2, nonNilList, List.append_nil]

/-- Reconfigure `invertRight t` to `t.toBT` by touching at most `3 * h` keys. -/
public theorem bstReconfig_invertRight_toBT {h : ℕ} {t : Tree234 α}
    (ht : Is234 h t) (hord : Ordered t.toBT) :
    ∃ U : Finset α, BSTReconfig (invertRight t) t.toBT U ∧ U.card ≤ 3 * h := by
  obtain ⟨U, hU, hUc⟩ := bstReconfig_toBT_invertRight ht hord
  exact ⟨U, hU.symm, hUc⟩

/-- Reconfigure `t.toBT` to `t.toFingerBT` touching at most `6 * h + 3` keys. -/
public theorem bstReconfig_toBT_toFingerBT {h : ℕ} {t : Tree234 α}
    (ht : Is234 h t) (hord : Ordered t.toBT) :
    ∃ U : Finset α, BSTReconfig t.toBT t.toFingerBT U ∧ U.card ≤ 6 * h + 3 := by
  cases h with
  | zero =>
    cases t with
    | leaf => exact ⟨∅, bstReconfig_empty hord, by simp⟩
    | _ => simp [Is234] at ht
  | succ h =>
    cases t with
    | leaf => simp [Is234] at ht
    | node2 a l r =>
      have hL := exists_reconfig_left hord (bstReconfig_toBT_invertLeft ht.1 hord.1)
      obtain ⟨UL, hUL, hULc⟩ := hL
      have hR := exists_reconfig_right hUL.ordered_dst
        (bstReconfig_toBT_invertRight ht.2 hUL.ordered_dst.2.1)
      exact exists_reconfig_le (exists_reconfig_trans ⟨UL, hUL, hULc⟩ hR) (by omega)
    | node3 a b l m r =>
      have hL := exists_reconfig_left hord (bstReconfig_toBT_invertLeft ht.1 hord.1)
      obtain ⟨UL, hUL, hULc⟩ := hL
      have hR := exists_reconfig_right hUL.ordered_dst
        (exists_reconfig_right hUL.ordered_dst.2.1
          (bstReconfig_toBT_invertRight ht.2.2 hUL.ordered_dst.2.1.2.1))
      exact exists_reconfig_le (exists_reconfig_trans ⟨UL, hUL, hULc⟩ hR) (by omega)
    | node4 a b c l m₁ m₂ r =>
      have hL := exists_reconfig_left hord
        (exists_reconfig_left hord.1 (bstReconfig_toBT_invertLeft ht.1 hord.1.1))
      obtain ⟨UL, hUL, hULc⟩ := hL
      have hR := exists_reconfig_right hUL.ordered_dst
        (exists_reconfig_right hUL.ordered_dst.2.1
          (bstReconfig_toBT_invertRight ht.2.2.2 hUL.ordered_dst.2.1.2.1))
      exact exists_reconfig_le (exists_reconfig_trans ⟨UL, hUL, hULc⟩ hR) (by omega)

/-- Reconfigure `t.toFingerBT` to `t.toBT` touching at most `6 * h + 3` keys. -/
public theorem bstReconfig_toFingerBT_toBT {h : ℕ} {t : Tree234 α}
    (ht : Is234 h t) (hord : Ordered t.toBT) :
    ∃ U : Finset α, BSTReconfig t.toFingerBT t.toBT U ∧ U.card ≤ 6 * h + 3 := by
  obtain ⟨U, hU, hUc⟩ := bstReconfig_toBT_toFingerBT ht hord
  exact ⟨U, hU.symm, hUc⟩

/-- `t.toFingerBT` is ordered and has the exact same elements as `t.toBT`. -/
public theorem ordered_and_elements_toFingerBT {h : ℕ} {t : Tree234 α}
    (ht : Is234 h t) (hord : Ordered t.toBT) :
    Ordered t.toFingerBT ∧ elements t.toFingerBT = elements t.toBT := by
  obtain ⟨_, hU, _⟩ := bstReconfig_toBT_toFingerBT ht hord
  exact ⟨hU.ordered_dst, hU.elements_eq.symm⟩

end SpineReconfig

section Zippers

variable {α : Type*}

/-- One step along the leftmost spine of a `Tree234`, missing its leftmost child. -/
public inductive LeftFrame (α : Type*)
  | f2 (a : α) (r : Tree234 α)
  | f3 (a b : α) (m r : Tree234 α)
  | f4 (a b c : α) (m₁ m₂ r : Tree234 α)

/-- Plug `sub` into the leftmost child slot of a `LeftFrame`. -/
@[expose]
public def LeftFrame.plug : LeftFrame α → Tree234 α → Tree234 α
  | .f2 a r, sub => .node2 a sub r
  | .f3 a b m r, sub => .node3 a b sub m r
  | .f4 a b c m₁ m₂ r, sub => .node4 a b c sub m₁ m₂ r

/-- Spine pairs contributed by a `LeftFrame`. -/
@[expose]
public def LeftFrame.pairs : LeftFrame α → List (α × BinaryTree α)
  | .f2 a r => [(a, r.toBT)]
  | .f3 a b m r => [(a, m.toBT), (b, r.toBT)]
  | .f4 a b c m₁ m₂ r => [(a, m₁.toBT), (b, m₂.toBT), (c, r.toBT)]

/-- `LeftFrame.pairs` on `.f2`. -/
@[simp] public theorem LeftFrame.pairs_f2 (a : α) (r : Tree234 α) :
    (LeftFrame.f2 a r).pairs = [(a, r.toBT)] := rfl
/-- `LeftFrame.pairs` on `.f3`. -/
@[simp] public theorem LeftFrame.pairs_f3 (a b : α) (m r : Tree234 α) :
    (LeftFrame.f3 a b m r).pairs = [(a, m.toBT), (b, r.toBT)] := rfl
/-- `LeftFrame.pairs` on `.f4`. -/
@[simp] public theorem LeftFrame.pairs_f4 (a b c : α) (m₁ m₂ r : Tree234 α) :
    (LeftFrame.f4 a b c m₁ m₂ r).pairs = [(a, m₁.toBT), (b, m₂.toBT), (c, r.toBT)] := rfl

/-- Potential contribution of a `LeftFrame`. -/
@[expose]
public def LeftFrame.psi : LeftFrame α → ℕ
  | .f2 _ r => 2 + r.psi
  | .f3 _ _ m r => 1 + m.psi + r.psi
  | .f4 _ _ _ m₁ m₂ r => m₁.psi + m₂.psi + r.psi

/-- `LeftFrame.psi` on `.f2`. -/
@[simp] public theorem LeftFrame.psi_f2 (a : α) (r : Tree234 α) :
    (LeftFrame.f2 a r).psi = 2 + r.psi := rfl
/-- `LeftFrame.psi` on `.f3`. -/
@[simp] public theorem LeftFrame.psi_f3 (a b : α) (m r : Tree234 α) :
    (LeftFrame.f3 a b m r).psi = 1 + m.psi + r.psi := rfl
/-- `LeftFrame.psi` on `.f4`. -/
@[simp] public theorem LeftFrame.psi_f4 (a b c : α) (m₁ m₂ r : Tree234 α) :
    (LeftFrame.f4 a b c m₁ m₂ r).psi = m₁.psi + m₂.psi + r.psi := rfl

/-- Height validity of a `LeftFrame` whose sibling subtrees all have height `h`. -/
@[expose]
public def LeftFrame.Is234 (h : ℕ) : LeftFrame α → Prop
  | .f2 _ r => Tree234.Is234 h r
  | .f3 _ _ m r => Tree234.Is234 h m ∧ Tree234.Is234 h r
  | .f4 _ _ _ m₁ m₂ r => Tree234.Is234 h m₁ ∧ Tree234.Is234 h m₂ ∧ Tree234.Is234 h r

/-- `LeftFrame.Is234` on `.f2`. -/
public theorem LeftFrame.is234_f2 (h : ℕ) (a : α) (r : Tree234 α) :
    (LeftFrame.f2 a r).Is234 h ↔ Tree234.Is234 h r := Iff.rfl
/-- `LeftFrame.Is234` on `.f3`. -/
public theorem LeftFrame.is234_f3 (h : ℕ) (a b : α) (m r : Tree234 α) :
    (LeftFrame.f3 a b m r).Is234 h ↔ Tree234.Is234 h m ∧ Tree234.Is234 h r := Iff.rfl
/-- `LeftFrame.Is234` on `.f4`. -/
public theorem LeftFrame.is234_f4 (h : ℕ) (a b c : α) (m₁ m₂ r : Tree234 α) :
    (LeftFrame.f4 a b c m₁ m₂ r).Is234 h ↔
      Tree234.Is234 h m₁ ∧ Tree234.Is234 h m₂ ∧ Tree234.Is234 h r := Iff.rfl

/-- Plug a subtree `sub` into a bottom-to-top list of `LeftFrame`s. -/
@[expose]
public def plugLeftZipper : Tree234 α → List (LeftFrame α) → Tree234 α
  | sub, [] => sub
  | sub, f :: fs => plugLeftZipper (f.plug sub) fs

/-- `plugLeftZipper` on an empty zipper returns `sub`. -/
@[simp] public theorem plugLeftZipper_nil (sub : Tree234 α) :
    plugLeftZipper sub [] = sub := rfl
/-- `plugLeftZipper` on a non-empty zipper plugs the head frame first. -/
@[simp] public theorem plugLeftZipper_cons (sub : Tree234 α) (f : LeftFrame α)
    (fs : List (LeftFrame α)) :
    plugLeftZipper sub (f :: fs) = plugLeftZipper (f.plug sub) fs := rfl

/-- Height validity of a bottom-to-top list of `LeftFrame`s starting at hole height `h`. -/
@[expose]
public def LeftZipperIs234 : ℕ → List (LeftFrame α) → Prop
  | _, [] => True
  | h, f :: fs => f.Is234 h ∧ LeftZipperIs234 (h + 1) fs

/-- Total `psi` contribution of a list of `LeftFrame`s. -/
@[expose]
public def leftZipperPsi : List (LeftFrame α) → ℕ
  | [] => 0
  | f :: fs => f.psi + leftZipperPsi fs

/-- `leftZipperPsi` of an empty zipper is `0`. -/
@[simp] public theorem leftZipperPsi_nil : leftZipperPsi ([] : List (LeftFrame α)) = 0 := rfl
/-- `leftZipperPsi` of a non-empty zipper adds the head frame's `psi`. -/
@[simp] public theorem leftZipperPsi_cons (f : LeftFrame α) (fs : List (LeftFrame α)) :
    leftZipperPsi (f :: fs) = f.psi + leftZipperPsi fs := rfl

/-- `peelLeft` factorizes cleanly over `plugLeftZipper`. -/
public theorem peelLeft_plugLeftZipper (sub : Tree234 α) (fs : List (LeftFrame α)) :
    peelLeft (plugLeftZipper sub fs) = peelLeft sub ++ fs.flatMap LeftFrame.pairs := by
  induction fs generalizing sub with
  | nil => simp [plugLeftZipper]
  | cons f fs ih =>
    simp only [plugLeftZipper, ih, List.flatMap_cons]
    cases f <;> simp [LeftFrame.plug, LeftFrame.pairs]

/-- `psi` adds cleanly over `plugLeftZipper`. -/
public theorem psi_plugLeftZipper (sub : Tree234 α) (fs : List (LeftFrame α)) :
    (plugLeftZipper sub fs).psi = sub.psi + leftZipperPsi fs := by
  induction fs generalizing sub with
  | nil => simp [plugLeftZipper, leftZipperPsi]
  | cons f fs ih =>
    simp only [plugLeftZipper, leftZipperPsi, ih]
    cases f <;> simp [LeftFrame.plug, LeftFrame.psi] <;> omega

/-- `Is234` holds for `plugLeftZipper sub fs` at height `h + fs.length`. -/
public theorem is234_plugLeftZipper {h : ℕ} {sub : Tree234 α} {fs : List (LeftFrame α)}
    (hsub : Is234 h sub) (hfs : LeftZipperIs234 h fs) :
    Is234 (h + fs.length) (plugLeftZipper sub fs) := by
  induction fs generalizing h sub with
  | nil => simpa [plugLeftZipper] using hsub
  | cons f fs ih =>
    have hf : Is234 (h + 1) (f.plug sub) := by
      cases f <;> simp only [LeftFrame.plug, Is234] at hfs ⊢
      · exact ⟨hsub, hfs.1⟩
      · exact ⟨hsub, hfs.1.1, hfs.1.2⟩
      · exact ⟨hsub, hfs.1.1, hfs.1.2.1, hfs.1.2.2⟩
    have hres := ih hf hfs.2
    simpa [plugLeftZipper, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

/-- One step along the rightmost spine of a `Tree234`, missing its rightmost child. -/
public inductive RightFrame (α : Type*)
  | f2 (a : α) (l : Tree234 α)
  | f3 (a b : α) (l m : Tree234 α)
  | f4 (a b c : α) (l m₁ m₂ : Tree234 α)

/-- Plug `sub` into the rightmost child slot of a `RightFrame`. -/
@[expose]
public def RightFrame.plug : RightFrame α → Tree234 α → Tree234 α
  | .f2 a l, sub => .node2 a l sub
  | .f3 a b l m, sub => .node3 a b l m sub
  | .f4 a b c l m₁ m₂, sub => .node4 a b c l m₁ m₂ sub

/-- Spine pairs contributed by a `RightFrame`. -/
@[expose]
public def RightFrame.pairs : RightFrame α → List (BinaryTree α × α)
  | .f2 a l => [(l.toBT, a)]
  | .f3 a b l m => [(m.toBT, b), (l.toBT, a)]
  | .f4 a b c l m₁ m₂ => [(m₂.toBT, c), (m₁.toBT, b), (l.toBT, a)]

/-- `RightFrame.pairs` on `.f2`. -/
@[simp] public theorem RightFrame.pairs_f2 (a : α) (l : Tree234 α) :
    (RightFrame.f2 a l).pairs = [(l.toBT, a)] := rfl
/-- `RightFrame.pairs` on `.f3`. -/
@[simp] public theorem RightFrame.pairs_f3 (a b : α) (l m : Tree234 α) :
    (RightFrame.f3 a b l m).pairs = [(m.toBT, b), (l.toBT, a)] := rfl
/-- `RightFrame.pairs` on `.f4`. -/
@[simp] public theorem RightFrame.pairs_f4 (a b c : α) (l m₁ m₂ : Tree234 α) :
    (RightFrame.f4 a b c l m₁ m₂).pairs = [(m₂.toBT, c), (m₁.toBT, b), (l.toBT, a)] := rfl

/-- Potential contribution of a `RightFrame`. -/
@[expose]
public def RightFrame.psi : RightFrame α → ℕ
  | .f2 _ l => 2 + l.psi
  | .f3 _ _ l m => 1 + l.psi + m.psi
  | .f4 _ _ _ l m₁ m₂ => l.psi + m₁.psi + m₂.psi

/-- `RightFrame.psi` on `.f2`. -/
@[simp] public theorem RightFrame.psi_f2 (a : α) (l : Tree234 α) :
    (RightFrame.f2 a l).psi = 2 + l.psi := rfl
/-- `RightFrame.psi` on `.f3`. -/
@[simp] public theorem RightFrame.psi_f3 (a b : α) (l m : Tree234 α) :
    (RightFrame.f3 a b l m).psi = 1 + l.psi + m.psi := rfl
/-- `RightFrame.psi` on `.f4`. -/
@[simp] public theorem RightFrame.psi_f4 (a b c : α) (l m₁ m₂ : Tree234 α) :
    (RightFrame.f4 a b c l m₁ m₂).psi = l.psi + m₁.psi + m₂.psi := rfl

/-- Height validity of a `RightFrame` whose sibling subtrees all have height `h`. -/
@[expose]
public def RightFrame.Is234 (h : ℕ) : RightFrame α → Prop
  | .f2 _ l => Tree234.Is234 h l
  | .f3 _ _ l m => Tree234.Is234 h l ∧ Tree234.Is234 h m
  | .f4 _ _ _ l m₁ m₂ => Tree234.Is234 h l ∧ Tree234.Is234 h m₁ ∧ Tree234.Is234 h m₂

/-- `RightFrame.Is234` on `.f2`. -/
public theorem RightFrame.is234_f2 (h : ℕ) (a : α) (l : Tree234 α) :
    (RightFrame.f2 a l).Is234 h ↔ Tree234.Is234 h l := Iff.rfl
/-- `RightFrame.Is234` on `.f3`. -/
public theorem RightFrame.is234_f3 (h : ℕ) (a b : α) (l m : Tree234 α) :
    (RightFrame.f3 a b l m).Is234 h ↔ Tree234.Is234 h l ∧ Tree234.Is234 h m := Iff.rfl
/-- `RightFrame.Is234` on `.f4`. -/
public theorem RightFrame.is234_f4 (h : ℕ) (a b c : α) (l m₁ m₂ : Tree234 α) :
    (RightFrame.f4 a b c l m₁ m₂).Is234 h ↔
      Tree234.Is234 h l ∧ Tree234.Is234 h m₁ ∧ Tree234.Is234 h m₂ := Iff.rfl

/-- Plug a subtree `sub` into a bottom-to-top list of `RightFrame`s. -/
@[expose]
public def plugRightZipper : Tree234 α → List (RightFrame α) → Tree234 α
  | sub, [] => sub
  | sub, f :: fs => plugRightZipper (f.plug sub) fs

/-- `plugRightZipper` on an empty zipper returns `sub`. -/
@[simp] public theorem plugRightZipper_nil (sub : Tree234 α) :
    plugRightZipper sub [] = sub := rfl
/-- `plugRightZipper` on a non-empty zipper plugs the head frame first. -/
@[simp] public theorem plugRightZipper_cons (sub : Tree234 α) (f : RightFrame α)
    (fs : List (RightFrame α)) :
    plugRightZipper sub (f :: fs) = plugRightZipper (f.plug sub) fs := rfl

/-- Height validity of a bottom-to-top list of `RightFrame`s starting at hole height `h`. -/
@[expose]
public def RightZipperIs234 : ℕ → List (RightFrame α) → Prop
  | _, [] => True
  | h, f :: fs => f.Is234 h ∧ RightZipperIs234 (h + 1) fs

/-- Total `psi` contribution of a list of `RightFrame`s. -/
@[expose]
public def rightZipperPsi : List (RightFrame α) → ℕ
  | [] => 0
  | f :: fs => f.psi + rightZipperPsi fs

/-- `rightZipperPsi` of an empty zipper is `0`. -/
@[simp] public theorem rightZipperPsi_nil : rightZipperPsi ([] : List (RightFrame α)) = 0 := rfl
/-- `rightZipperPsi` of a non-empty zipper adds the head frame's `psi`. -/
@[simp] public theorem rightZipperPsi_cons (f : RightFrame α) (fs : List (RightFrame α)) :
    rightZipperPsi (f :: fs) = f.psi + rightZipperPsi fs := rfl

/-- `peelRight` factorizes cleanly over `plugRightZipper`. -/
public theorem peelRight_plugRightZipper (sub : Tree234 α) (fs : List (RightFrame α)) :
    peelRight (plugRightZipper sub fs) = peelRight sub ++ fs.flatMap RightFrame.pairs := by
  induction fs generalizing sub with
  | nil => simp [plugRightZipper]
  | cons f fs ih =>
    simp only [plugRightZipper, ih, List.flatMap_cons]
    cases f <;> simp [RightFrame.plug, RightFrame.pairs]

/-- `psi` adds cleanly over `plugRightZipper`. -/
public theorem psi_plugRightZipper (sub : Tree234 α) (fs : List (RightFrame α)) :
    (plugRightZipper sub fs).psi = sub.psi + rightZipperPsi fs := by
  induction fs generalizing sub with
  | nil => simp [plugRightZipper, rightZipperPsi]
  | cons f fs ih =>
    simp only [plugRightZipper, rightZipperPsi, ih]
    cases f <;> simp [RightFrame.plug, RightFrame.psi] <;> omega

/-- `Is234` holds for `plugRightZipper sub fs` at height `h + fs.length`. -/
public theorem is234_plugRightZipper {h : ℕ} {sub : Tree234 α} {fs : List (RightFrame α)}
    (hsub : Is234 h sub) (hfs : RightZipperIs234 h fs) :
    Is234 (h + fs.length) (plugRightZipper sub fs) := by
  induction fs generalizing h sub with
  | nil => simpa [plugRightZipper] using hsub
  | cons f fs ih =>
    have hf : Is234 (h + 1) (f.plug sub) := by
      cases f <;> simp only [RightFrame.plug, Is234] at hfs ⊢
      · exact ⟨hfs.1, hsub⟩
      · exact ⟨hfs.1.1, hfs.1.2, hsub⟩
      · exact ⟨hfs.1.1, hfs.1.2.1, hfs.1.2.2, hsub⟩
    have hres := ih hf hfs.2
    simpa [plugRightZipper, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

end Zippers

end Tree234

end Papers.arxiv_2407_03666
