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

public import Papers.arxiv_2407_03666.Tree234Spine
import Mathlib.Data.Finset.Card

/-!
# Height-1 Underflow Repair Along Left and Right Spine Zippers

When a finger split shrinks a subtree along the inverted leftmost or rightmost spine by one level,
`fixLeftUnderflow` and `fixRightUnderflow` restore exact 2-3-4 height balance along the upper
zipper frames. Every continuing step merges a 2-node frame and a 2-node sibling into a 3-node,
dropping the structural potential `psi` by `3` while touching only `O(1)` keys in the BST.

## Main definitions

- `Tree234.LeftFixRes`, `Tree234.fixLeftUnderflow`: height-1 underflow repair on a `LeftFrame`
  zipper.
- `Tree234.RightFixRes`, `Tree234.fixRightUnderflow`: height-1 underflow repair on a `RightFrame`
  zipper.

## Main results

- `Tree234.fixLeftUnderflow_spec`, `Tree234.fixLeftUnderflow_toInvert`: validity, `BSTReconfig`
  touched-key bound `≤ 12 * h + 14 * m + 26`, and potential drop `psi' + 3 * m ≤ psi + 4`.
- `Tree234.fixRightUnderflow_spec`, `Tree234.fixRightUnderflow_toInvert`: symmetric validity,
  `BSTReconfig` touched-key bound `≤ 12 * h + 17 * m + 30`, and potential drop
  `psi' + 3 * m ≤ psi + 4`.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

namespace Tree234

section UnderflowSteps

variable {α : Type*} [LinearOrder α]

private theorem card_pair_le_two'' (a b : α) : ({a, b} : Finset α).card ≤ 2 := by
  calc
    ({a, b} : Finset α).card ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private theorem left_merge_step (t : Tree234 α) (a x : α) (u₁ u₂ : Tree234 α)
    (rest : List (α × BinaryTree α))
    (hord : Ordered (encodeRightSpine t.toBT ((a, (Tree234.node2 x u₁ u₂).toBT) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeRightSpine t.toBT ((a, (Tree234.node2 x u₁ u₂).toBT) :: rest))
        (encodeRightSpine (Tree234.node3 a x t u₁ u₂).toBT rest) U ∧ U.card ≤ 2 := by
  cases rest with
  | nil =>
    exact ⟨∅, bstReconfig_empty hord, by simp⟩
  | cons hd tl =>
    rcases hd with ⟨b, s⟩
    exact ⟨{a, b}, bstReconfig_rotRight hord, card_pair_le_two'' a b⟩

private theorem left_borrow_core (t : Tree234 α) (a x : α) (u₁ sibR : BinaryTree α)
    (rest : List (α × BinaryTree α))
    (hord : Ordered (encodeRightSpine t.toBT ((a, .node x u₁ sibR) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeRightSpine t.toBT ((a, .node x u₁ sibR) :: rest))
        (encodeRightSpine (.node a t.toBT u₁) ((x, sibR) :: rest)) U ∧ U.card ≤ 8 := by
  cases rest with
  | nil =>
    exact ⟨{a, x}, bstReconfig_rotRight hord, (card_pair_le_two'' a x).trans (by omega)⟩
  | cons hd tl =>
    rcases hd with ⟨b, s⟩
    have hrot1 := bstReconfig_rotRight hord
    have hrot2 := bstReconfig_rotRight hrot1.ordered_dst.1
    obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_trans ⟨{a, b}, hrot1, card_pair_le_two'' a b⟩
      (exists_reconfig_left hrot1.ordered_dst ⟨{a, x}, hrot2, card_pair_le_two'' a x⟩)
    have hrot3 := bstReconfig_rotLeft hU1.ordered_dst
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨{x, b}, hrot3, card_pair_le_two'' x b⟩) (by omega)

private theorem left_borrow3_step (t : Tree234 α) (a x y : α) (u₁ u₂ u₃ : Tree234 α)
    (rest : List (α × BinaryTree α))
    (hord : Ordered (encodeRightSpine t.toBT ((a, (Tree234.node3 x y u₁ u₂ u₃).toBT) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeRightSpine t.toBT ((a, (Tree234.node3 x y u₁ u₂ u₃).toBT) :: rest))
        (encodeRightSpine (Tree234.node2 a t u₁).toBT
          ((x, (Tree234.node2 y u₂ u₃).toBT) :: rest)) U ∧ U.card ≤ 12 :=
  exists_reconfig_le (left_borrow_core t a x u₁.toBT (.node y u₂.toBT u₃.toBT) rest hord) (by omega)

private theorem left_borrow4_step (t : Tree234 α) (a x y z : α) (u₁ u₂ u₃ u₄ : Tree234 α)
    (rest : List (α × BinaryTree α))
    (hord : Ordered (encodeRightSpine t.toBT
      ((a, (Tree234.node4 x y z u₁ u₂ u₃ u₄).toBT) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeRightSpine t.toBT ((a, (Tree234.node4 x y z u₁ u₂ u₃ u₄).toBT) :: rest))
        (encodeRightSpine (Tree234.node2 a t u₁).toBT
          ((x, (Tree234.node3 y z u₂ u₃ u₄).toBT) :: rest)) U ∧ U.card ≤ 12 := by
  cases rest with
  | nil =>
    have hrot0 := bstReconfig_rotLeft hord.2.1
    obtain ⟨U0, hU0, hU0c⟩ :=
      exists_reconfig_right hord ⟨{x, y}, hrot0, card_pair_le_two'' x y⟩
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U0, hU0, hU0c⟩
        (left_borrow_core t a x u₁.toBT (.node y u₂.toBT (.node z u₃.toBT u₄.toBT)) []
          hU0.ordered_dst))
      (by omega)
  | cons hd tl =>
    rcases hd with ⟨b, s⟩
    have hrot0 := bstReconfig_rotLeft hord.2.1.1
    obtain ⟨U0, hU0, hU0c⟩ := exists_reconfig_right hord
      (exists_reconfig_left hord.2.1 ⟨{x, y}, hrot0, card_pair_le_two'' x y⟩)
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U0, hU0, hU0c⟩
        (left_borrow_core t a x u₁.toBT (.node y u₂.toBT (.node z u₃.toBT u₄.toBT))
          ((b, s) :: tl) hU0.ordered_dst))
      (by omega)

private theorem right_merge_step (t : Tree234 α) (a x : α) (u₁ u₂ : Tree234 α)
    (rest : List (BinaryTree α × α))
    (hord : Ordered (encodeLeftSpine t.toBT (((Tree234.node2 x u₁ u₂).toBT, a) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeLeftSpine t.toBT (((Tree234.node2 x u₁ u₂).toBT, a) :: rest))
        (encodeLeftSpine (Tree234.node3 x a u₁ u₂ t).toBT rest) U ∧ U.card ≤ 5 := by
  cases rest with
  | nil =>
    exact ⟨{x, a}, bstReconfig_rotLeft hord, (card_pair_le_two'' x a).trans (by omega)⟩
  | cons hd tl =>
    rcases hd with ⟨s, b⟩
    have hrot1 := bstReconfig_rotLeft hord
    have hrot2 := bstReconfig_rotLeft hrot1.ordered_dst.2.1
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨{b, a}, hrot1, card_pair_le_two'' b a⟩
        (exists_reconfig_right hrot1.ordered_dst ⟨{x, a}, hrot2, card_pair_le_two'' x a⟩))
      (by omega)

private theorem right_borrow_core (t : Tree234 α) (a y : α) (sibL uR : BinaryTree α)
    (rest : List (BinaryTree α × α))
    (hord : Ordered (encodeLeftSpine t.toBT ((.node y sibL uR, a) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeLeftSpine t.toBT ((.node y sibL uR, a) :: rest))
        (encodeLeftSpine (.node a uR t.toBT) ((sibL, y) :: rest)) U ∧ U.card ≤ 8 := by
  cases rest with
  | nil =>
    exact ⟨{y, a}, bstReconfig_rotLeft hord, (card_pair_le_two'' y a).trans (by omega)⟩
  | cons hd tl =>
    rcases hd with ⟨s, b⟩
    have hrot1 := bstReconfig_rotLeft hord
    have hrot2 := bstReconfig_rotLeft hrot1.ordered_dst.2.1
    obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_trans ⟨{b, a}, hrot1, card_pair_le_two'' b a⟩
      (exists_reconfig_right hrot1.ordered_dst ⟨{y, a}, hrot2, card_pair_le_two'' y a⟩)
    have hrot3 := bstReconfig_rotRight hU1.ordered_dst
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨{b, y}, hrot3, card_pair_le_two'' b y⟩) (by omega)

private theorem right_borrow3_step (t : Tree234 α) (a x y : α) (u₁ u₂ u₃ : Tree234 α)
    (rest : List (BinaryTree α × α))
    (hord : Ordered (encodeLeftSpine t.toBT (((Tree234.node3 x y u₁ u₂ u₃).toBT, a) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeLeftSpine t.toBT (((Tree234.node3 x y u₁ u₂ u₃).toBT, a) :: rest))
        (encodeLeftSpine (Tree234.node2 a u₃ t).toBT
          (((Tree234.node2 x u₁ u₂).toBT, y) :: rest)) U ∧ U.card ≤ 16 := by
  cases rest with
  | nil =>
    have hrot0 := bstReconfig_rotRight hord.1
    obtain ⟨U0, hU0, hU0c⟩ :=
      exists_reconfig_left hord ⟨{x, y}, hrot0, card_pair_le_two'' x y⟩
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U0, hU0, hU0c⟩
        (right_borrow_core t a y (.node x u₁.toBT u₂.toBT) u₃.toBT [] hU0.ordered_dst))
      (by omega)
  | cons hd tl =>
    rcases hd with ⟨s, b⟩
    have hrot0 := bstReconfig_rotRight hord.1.2.1
    obtain ⟨U0, hU0, hU0c⟩ := exists_reconfig_left hord
      (exists_reconfig_right hord.1 ⟨{x, y}, hrot0, card_pair_le_two'' x y⟩)
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U0, hU0, hU0c⟩
        (right_borrow_core t a y (.node x u₁.toBT u₂.toBT) u₃.toBT ((s, b) :: tl) hU0.ordered_dst))
      (by omega)

private theorem right_borrow4_step (t : Tree234 α) (a x y z : α) (u₁ u₂ u₃ u₄ : Tree234 α)
    (rest : List (BinaryTree α × α))
    (hord : Ordered (encodeLeftSpine t.toBT
      (((Tree234.node4 x y z u₁ u₂ u₃ u₄).toBT, a) :: rest))) :
    ∃ U : Finset α,
      BSTReconfig (encodeLeftSpine t.toBT (((Tree234.node4 x y z u₁ u₂ u₃ u₄).toBT, a) :: rest))
        (encodeLeftSpine (Tree234.node2 a u₄ t).toBT
          (((Tree234.node3 x y u₁ u₂ u₃).toBT, z) :: rest)) U ∧ U.card ≤ 16 := by
  have hprep : ∀ (h4 : Ordered (Tree234.node4 x y z u₁ u₂ u₃ u₄).toBT),
      ∃ U, BSTReconfig (Tree234.node4 x y z u₁ u₂ u₃ u₄).toBT
        (.node z (Tree234.node3 x y u₁ u₂ u₃).toBT u₄.toBT) U ∧ U.card ≤ 5 := by
    intro h4
    have h1 := bstReconfig_rotRight h4
    have h2 := bstReconfig_rotLeft h1.ordered_dst.1
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨{y, z}, h1, card_pair_le_two'' y z⟩
        (exists_reconfig_left h1.ordered_dst ⟨{x, y}, h2, card_pair_le_two'' x y⟩))
      (by omega)
  cases rest with
  | nil =>
    obtain ⟨U0, hU0, hU0c⟩ := exists_reconfig_left hord (hprep hord.1)
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U0, hU0, hU0c⟩
        (right_borrow_core t a z (Tree234.node3 x y u₁ u₂ u₃).toBT u₄.toBT [] hU0.ordered_dst))
      (by omega)
  | cons hd tl =>
    rcases hd with ⟨s, b⟩
    obtain ⟨U0, hU0, hU0c⟩ :=
      exists_reconfig_left hord (exists_reconfig_right hord.1 (hprep hord.1.2.1))
    exact exists_reconfig_le
      (exists_reconfig_trans ⟨U0, hU0, hU0c⟩
        (right_borrow_core t a z (Tree234.node3 x y u₁ u₂ u₃).toBT u₄.toBT ((s, b) :: tl)
          hU0.ordered_dst))
      (by omega)

end UnderflowSteps

section FixUnderflow

variable {α : Type*}

/-- Outcome of height-1 underflow repair along a `LeftFrame` zipper. -/
public inductive LeftFixRes (α : Type*)
  | done (t : Tree234 α) (fs : List (LeftFrame α)) (steps : ℕ)
  | short (t : Tree234 α) (steps : ℕ)

/-- Spine binary tree encoded by a `LeftFixRes`. -/
@[expose]
public def LeftFixRes.toSpineBT : LeftFixRes α → BinaryTree α
  | .done t fs _ => encodeRightSpine t.toBT (fs.flatMap LeftFrame.pairs)
  | .short t _ => t.toBT

/-- Total `psi` of a `LeftFixRes`. -/
@[expose]
public def LeftFixRes.totalPsi : LeftFixRes α → ℕ
  | .done t fs _ => t.psi + leftZipperPsi fs
  | .short t _ => t.psi

/-- Number of continuing `f2 + node2` merge steps performed. -/
@[expose]
public def LeftFixRes.steps : LeftFixRes α → ℕ
  | .done _ _ m => m
  | .short _ m => m

/-- `LeftFixRes.toSpineBT` on `.done`. -/
@[simp] public theorem LeftFixRes.toSpineBT_done (t : Tree234 α) (fs : List (LeftFrame α)) (m : ℕ) :
    (LeftFixRes.done t fs m).toSpineBT = encodeRightSpine t.toBT (fs.flatMap LeftFrame.pairs) := rfl
/-- `LeftFixRes.toSpineBT` on `.short`. -/
@[simp] public theorem LeftFixRes.toSpineBT_short (t : Tree234 α) (m : ℕ) :
    (LeftFixRes.short t m).toSpineBT = t.toBT := rfl
/-- `LeftFixRes.totalPsi` on `.done`. -/
@[simp] public theorem LeftFixRes.totalPsi_done (t : Tree234 α) (fs : List (LeftFrame α)) (m : ℕ) :
    (LeftFixRes.done t fs m).totalPsi = t.psi + leftZipperPsi fs := rfl
/-- `LeftFixRes.totalPsi` on `.short`. -/
@[simp] public theorem LeftFixRes.totalPsi_short (t : Tree234 α) (m : ℕ) :
    (LeftFixRes.short t m).totalPsi = t.psi := rfl
/-- `LeftFixRes.steps` on `.done`. -/
@[simp] public theorem LeftFixRes.steps_done (t : Tree234 α) (fs : List (LeftFrame α)) (m : ℕ) :
    (LeftFixRes.done t fs m).steps = m := rfl
/-- `LeftFixRes.steps` on `.short`. -/
@[simp] public theorem LeftFixRes.steps_short (t : Tree234 α) (m : ℕ) :
    (LeftFixRes.short t m).steps = m := rfl

/-- Repair a height-1 underflow at `t` along a bottom-to-top list of `LeftFrame`s. -/
@[expose]
public def fixLeftUnderflow : Tree234 α → List (LeftFrame α) → LeftFixRes α
  | t, [] => .short t 0
  | t, .f2 a (.node2 x u₁ u₂) :: fs =>
      match fixLeftUnderflow (.node3 a x t u₁ u₂) fs with
      | .done t' fs' m => .done t' fs' (m + 1)
      | .short t' m => .short t' (m + 1)
  | t, .f2 a (.node3 x y u₁ u₂ u₃) :: fs =>
      .done (.node2 a t u₁) (.f2 x (.node2 y u₂ u₃) :: fs) 0
  | t, .f2 a (.node4 x y z u₁ u₂ u₃ u₄) :: fs =>
      .done (.node2 a t u₁) (.f2 x (.node3 y z u₂ u₃ u₄) :: fs) 0
  | t, .f2 _ .leaf :: _ => .short t 0
  | t, .f3 a b (.node2 x u₁ u₂) r :: fs =>
      .done (.node3 a x t u₁ u₂) (.f2 b r :: fs) 0
  | t, .f3 a b (.node3 x y u₁ u₂ u₃) r :: fs =>
      .done (.node2 a t u₁) (.f3 x b (.node2 y u₂ u₃) r :: fs) 0
  | t, .f3 a b (.node4 x y z u₁ u₂ u₃ u₄) r :: fs =>
      .done (.node2 a t u₁) (.f3 x b (.node3 y z u₂ u₃ u₄) r :: fs) 0
  | t, .f3 _ _ .leaf _ :: _ => .short t 0
  | t, .f4 a b c (.node2 x u₁ u₂) m₂ r :: fs =>
      .done (.node3 a x t u₁ u₂) (.f3 b c m₂ r :: fs) 0
  | t, .f4 a b c (.node3 x y u₁ u₂ u₃) m₂ r :: fs =>
      .done (.node2 a t u₁) (.f4 x b c (.node2 y u₂ u₃) m₂ r :: fs) 0
  | t, .f4 a b c (.node4 x y z u₁ u₂ u₃ u₄) m₂ r :: fs =>
      .done (.node2 a t u₁) (.f4 x b c (.node3 y z u₂ u₃ u₄) m₂ r :: fs) 0
  | t, .f4 _ _ _ .leaf _ _ :: _ => .short t 0

/-- Outcome of height-1 underflow repair along a `RightFrame` zipper. -/
public inductive RightFixRes (α : Type*)
  | done (t : Tree234 α) (fs : List (RightFrame α)) (steps : ℕ)
  | short (t : Tree234 α) (steps : ℕ)

/-- Spine binary tree encoded by a `RightFixRes`. -/
@[expose]
public def RightFixRes.toSpineBT : RightFixRes α → BinaryTree α
  | .done t fs _ => encodeLeftSpine t.toBT (fs.flatMap RightFrame.pairs)
  | .short t _ => t.toBT

/-- Total `psi` of a `RightFixRes`. -/
@[expose]
public def RightFixRes.totalPsi : RightFixRes α → ℕ
  | .done t fs _ => t.psi + rightZipperPsi fs
  | .short t _ => t.psi

/-- Number of continuing `f2 + node2` merge steps performed. -/
@[expose]
public def RightFixRes.steps : RightFixRes α → ℕ
  | .done _ _ m => m
  | .short _ m => m

/-- `RightFixRes.toSpineBT` on `.done`. -/
@[simp] public theorem RightFixRes.toSpineBT_done (t : Tree234 α) (fs : List (RightFrame α))
    (m : ℕ) :
    (RightFixRes.done t fs m).toSpineBT =
      encodeLeftSpine t.toBT (fs.flatMap RightFrame.pairs) := rfl
/-- `RightFixRes.toSpineBT` on `.short`. -/
@[simp] public theorem RightFixRes.toSpineBT_short (t : Tree234 α) (m : ℕ) :
    (RightFixRes.short t m).toSpineBT = t.toBT := rfl
/-- `RightFixRes.totalPsi` on `.done`. -/
@[simp] public theorem RightFixRes.totalPsi_done (t : Tree234 α) (fs : List (RightFrame α))
    (m : ℕ) :
    (RightFixRes.done t fs m).totalPsi = t.psi + rightZipperPsi fs := rfl
/-- `RightFixRes.totalPsi` on `.short`. -/
@[simp] public theorem RightFixRes.totalPsi_short (t : Tree234 α) (m : ℕ) :
    (RightFixRes.short t m).totalPsi = t.psi := rfl
/-- `RightFixRes.steps` on `.done`. -/
@[simp] public theorem RightFixRes.steps_done (t : Tree234 α) (fs : List (RightFrame α)) (m : ℕ) :
    (RightFixRes.done t fs m).steps = m := rfl
/-- `RightFixRes.steps` on `.short`. -/
@[simp] public theorem RightFixRes.steps_short (t : Tree234 α) (m : ℕ) :
    (RightFixRes.short t m).steps = m := rfl

/-- Repair a height-1 underflow at `t` along a bottom-to-top list of `RightFrame`s. -/
@[expose]
public def fixRightUnderflow : Tree234 α → List (RightFrame α) → RightFixRes α
  | t, [] => .short t 0
  | t, .f2 a (.node2 x u₁ u₂) :: fs =>
      match fixRightUnderflow (.node3 x a u₁ u₂ t) fs with
      | .done t' fs' m => .done t' fs' (m + 1)
      | .short t' m => .short t' (m + 1)
  | t, .f2 a (.node3 x y u₁ u₂ u₃) :: fs =>
      .done (.node2 a u₃ t) (.f2 y (.node2 x u₁ u₂) :: fs) 0
  | t, .f2 a (.node4 x y z u₁ u₂ u₃ u₄) :: fs =>
      .done (.node2 a u₄ t) (.f2 z (.node3 x y u₁ u₂ u₃) :: fs) 0
  | t, .f2 _ .leaf :: _ => .short t 0
  | t, .f3 a b l (.node2 x u₁ u₂) :: fs =>
      .done (.node3 x b u₁ u₂ t) (.f2 a l :: fs) 0
  | t, .f3 a b l (.node3 x y u₁ u₂ u₃) :: fs =>
      .done (.node2 b u₃ t) (.f3 a y l (.node2 x u₁ u₂) :: fs) 0
  | t, .f3 a b l (.node4 x y z u₁ u₂ u₃ u₄) :: fs =>
      .done (.node2 b u₄ t) (.f3 a z l (.node3 x y u₁ u₂ u₃) :: fs) 0
  | t, .f3 _ _ _ .leaf :: _ => .short t 0
  | t, .f4 a b c l m₁ (.node2 x u₁ u₂) :: fs =>
      .done (.node3 x c u₁ u₂ t) (.f3 a b l m₁ :: fs) 0
  | t, .f4 a b c l m₁ (.node3 x y u₁ u₂ u₃) :: fs =>
      .done (.node2 c u₃ t) (.f4 a b y l m₁ (.node2 x u₁ u₂) :: fs) 0
  | t, .f4 a b c l m₁ (.node4 x y z u₁ u₂ u₃ u₄) :: fs =>
      .done (.node2 c u₄ t) (.f4 a b z l m₁ (.node3 x y u₁ u₂ u₃) :: fs) 0
  | t, .f4 _ _ _ _ _ .leaf :: _ => .short t 0

/-- Height validity invariant of a `LeftFixRes` starting from height `h` and zipper length `L`. -/
@[expose]
public def LeftFixRes.Valid (h L : ℕ) : LeftFixRes α → Prop
  | .done t fs m => Is234 (h + 1 + m) t ∧ LeftZipperIs234 (h + 1 + m) fs ∧
      m + fs.length = L ∧ fs ≠ []
  | .short t m => Is234 (h + m) t ∧ m = L

/-- `LeftFixRes.Valid` on `.done`. -/
public theorem LeftFixRes.valid_done (h L : ℕ) (t : Tree234 α) (fs : List (LeftFrame α)) (m : ℕ) :
    (LeftFixRes.done t fs m).Valid h L ↔
      Is234 (h + 1 + m) t ∧ LeftZipperIs234 (h + 1 + m) fs ∧ m + fs.length = L ∧ fs ≠ [] := Iff.rfl
/-- `LeftFixRes.Valid` on `.short`. -/
public theorem LeftFixRes.valid_short (h L : ℕ) (t : Tree234 α) (m : ℕ) :
    (LeftFixRes.short t m).Valid h L ↔ Is234 (h + m) t ∧ m = L := Iff.rfl

/-- Height validity invariant of a `RightFixRes` starting from height `h` and zipper length `L`. -/
@[expose]
public def RightFixRes.Valid (h L : ℕ) : RightFixRes α → Prop
  | .done t fs m => Is234 (h + 1 + m) t ∧ RightZipperIs234 (h + 1 + m) fs ∧
      m + fs.length = L ∧ fs ≠ []
  | .short t m => Is234 (h + m) t ∧ m = L

/-- `RightFixRes.Valid` on `.done`. -/
public theorem RightFixRes.valid_done (h L : ℕ) (t : Tree234 α) (fs : List (RightFrame α))
    (m : ℕ) :
    (RightFixRes.done t fs m).Valid h L ↔
      Is234 (h + 1 + m) t ∧ RightZipperIs234 (h + 1 + m) fs ∧ m + fs.length = L ∧ fs ≠ [] := Iff.rfl
/-- `RightFixRes.Valid` on `.short`. -/
public theorem RightFixRes.valid_short (h L : ℕ) (t : Tree234 α) (m : ℕ) :
    (RightFixRes.short t m).Valid h L ↔ Is234 (h + m) t ∧ m = L := Iff.rfl

variable [LinearOrder α]

/-- Complete specification of `fixLeftUnderflow`: validity, `BSTReconfig` touching `≤ 2 * m + 12`
keys, and structural potential drop `totalPsi + 3 * m ≤ t.psi + leftZipperPsi fs + 4`. -/
public theorem fixLeftUnderflow_spec (h : ℕ) (t : Tree234 α) (fs : List (LeftFrame α))
    (ht : Is234 h t) (hfs : LeftZipperIs234 (h + 1) fs)
    (hord : Ordered (encodeRightSpine t.toBT (fs.flatMap LeftFrame.pairs))) :
    let res := fixLeftUnderflow t fs
    res.Valid h fs.length ∧
    (∃ U : Finset α,
      BSTReconfig (encodeRightSpine t.toBT (fs.flatMap LeftFrame.pairs)) res.toSpineBT U ∧
      U.card ≤ 2 * res.steps + 12) ∧
    res.totalPsi + 3 * res.steps ≤ t.psi + leftZipperPsi fs + 4 := by
  induction fs generalizing h t with
  | nil =>
    simp only [fixLeftUnderflow, LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi,
      LeftFixRes.steps, List.length_nil, List.flatMap_nil, encodeRightSpine_nil,
        leftZipperPsi_nil]
    exact ⟨⟨ht, trivial⟩, ⟨∅, bstReconfig_empty hord, by simp⟩, by omega⟩
  | cons f fs ih =>
    obtain ⟨hf234, hfs234⟩ := hfs
    cases f with
    | f2 a r =>
      cases r with
      | leaf => simp [LeftFrame.is234_f2, Is234] at hf234
      | node2 x u₁ u₂ =>
        obtain ⟨hu₁, hu₂⟩ := hf234
        simp only [List.flatMap_cons, LeftFrame.pairs_f2,
          List.singleton_append] at hord
        obtain ⟨U0, hU0, hU0c⟩ := left_merge_step t a x u₁ u₂ (fs.flatMap LeftFrame.pairs) hord
        have hrec := ih (h + 1) (.node3 a x t u₁ u₂) ⟨ht, hu₁, hu₂⟩ hfs234 hU0.ordered_dst
        dsimp only at hrec
        obtain ⟨hval, hbst, hpsi⟩ := hrec
        have hstep := exists_reconfig_trans ⟨U0, hU0, hU0c⟩ hbst
        simp only [fixLeftUnderflow]
        cases hcall : fixLeftUnderflow (.node3 a x t u₁ u₂) fs with
        | done t' fs' m =>
          rw [hcall] at hval hstep hpsi
          simp only [LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi, LeftFixRes.steps,
            List.length_cons, leftZipperPsi_cons, LeftFrame.psi_f2,
              psi] at hval hstep hpsi ⊢
          refine ⟨⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hval.1,
            by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hval.2.1,
            by omega, hval.2.2.2⟩,
            exists_reconfig_le (by simpa using hstep) (by omega), by omega⟩
        | short t' m =>
          rw [hcall] at hval hstep hpsi
          simp only [LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi, LeftFixRes.steps,
            List.length_cons, leftZipperPsi_cons, LeftFrame.psi_f2,
              psi] at hval hstep hpsi ⊢
          refine ⟨⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hval.1,
            by omega⟩,
            exists_reconfig_le (by simpa using hstep) (by omega), by omega⟩
      | node3 x y u₁ u₂ u₃ =>
        obtain ⟨hu₁, hu₂, hu₃⟩ := hf234
        simp only [fixLeftUnderflow, LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi,
          LeftFixRes.steps, List.length_cons, List.flatMap_cons, LeftFrame.pairs_f2,
            List.singleton_append,
              leftZipperPsi_cons, LeftFrame.psi_f2,
                psi] at hord ⊢
        refine ⟨⟨⟨ht, hu₁⟩, ⟨⟨hu₂, hu₃⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          left_borrow3_step t a x y u₁ u₂ u₃ (fs.flatMap LeftFrame.pairs) hord, by omega⟩
      | node4 x y z u₁ u₂ u₃ u₄ =>
        obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := hf234
        simp only [fixLeftUnderflow, LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi,
          LeftFixRes.steps, List.length_cons, List.flatMap_cons, LeftFrame.pairs_f2,
            List.singleton_append,
              leftZipperPsi_cons, LeftFrame.psi_f2,
                psi] at hord ⊢
        refine ⟨⟨⟨ht, hu₁⟩, ⟨⟨hu₂, hu₃, hu₄⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          left_borrow4_step t a x y z u₁ u₂ u₃ u₄ (fs.flatMap LeftFrame.pairs) hord, by omega⟩
    | f3 a b m r =>
      obtain ⟨hm234, hr234⟩ := hf234
      cases m with
      | leaf => simp [Is234] at hm234
      | node2 x u₁ u₂ =>
        obtain ⟨hu₁, hu₂⟩ := hm234
        simp only [fixLeftUnderflow, LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi,
          LeftFixRes.steps, List.length_cons, List.flatMap_cons, LeftFrame.pairs_f2,
            LeftFrame.pairs_f3, List.cons_append, List.nil_append,
              leftZipperPsi_cons, LeftFrame.psi_f2, LeftFrame.psi_f3,
                psi] at hord ⊢
        refine ⟨⟨⟨ht, hu₁, hu₂⟩, ⟨hr234, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          exists_reconfig_le (left_merge_step t a x u₁ u₂ ((b,
            r.toBT) :: fs.flatMap LeftFrame.pairs)
            hord) (by omega), by omega⟩
      | node3 x y u₁ u₂ u₃ =>
        obtain ⟨hu₁, hu₂, hu₃⟩ := hm234
        simp only [fixLeftUnderflow, LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi,
          LeftFixRes.steps, List.length_cons, List.flatMap_cons,
            LeftFrame.pairs_f3, List.cons_append, List.nil_append,
              leftZipperPsi_cons, LeftFrame.psi_f3,
                psi] at hord ⊢
        refine ⟨⟨⟨ht, hu₁⟩, ⟨⟨⟨hu₂, hu₃⟩, hr234⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          left_borrow3_step t a x y u₁ u₂ u₃ ((b, r.toBT) :: fs.flatMap LeftFrame.pairs) hord,
          by omega⟩
      | node4 x y z u₁ u₂ u₃ u₄ =>
        obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := hm234
        simp only [fixLeftUnderflow, LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi,
          LeftFixRes.steps, List.length_cons, List.flatMap_cons,
            LeftFrame.pairs_f3, List.cons_append, List.nil_append,
              leftZipperPsi_cons, LeftFrame.psi_f3,
                psi] at hord ⊢
        refine ⟨⟨⟨ht, hu₁⟩, ⟨⟨⟨hu₂, hu₃, hu₄⟩, hr234⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          left_borrow4_step t a x y z u₁ u₂ u₃ u₄ ((b, r.toBT) :: fs.flatMap LeftFrame.pairs) hord,
          by omega⟩
    | f4 a b c m₁ m₂ r =>
      obtain ⟨hm₁234, hm₂234, hr234⟩ := hf234
      cases m₁ with
      | leaf => simp [Is234] at hm₁234
      | node2 x u₁ u₂ =>
        obtain ⟨hu₁, hu₂⟩ := hm₁234
        simp only [fixLeftUnderflow, LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi,
          LeftFixRes.steps, List.length_cons, List.flatMap_cons,
            LeftFrame.pairs_f3, LeftFrame.pairs_f4, List.cons_append, List.nil_append,
              leftZipperPsi_cons, LeftFrame.psi_f3,
                LeftFrame.psi_f4, psi] at hord ⊢
        refine ⟨⟨⟨ht, hu₁, hu₂⟩, ⟨⟨hm₂234, hr234⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          exists_reconfig_le (left_merge_step t a x u₁ u₂
            ((b, m₂.toBT) :: (c, r.toBT) :: fs.flatMap LeftFrame.pairs) hord) (by omega), by omega⟩
      | node3 x y u₁ u₂ u₃ =>
        obtain ⟨hu₁, hu₂, hu₃⟩ := hm₁234
        simp only [fixLeftUnderflow, LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi,
          LeftFixRes.steps, List.length_cons, List.flatMap_cons,
            LeftFrame.pairs_f4, List.cons_append, List.nil_append,
              leftZipperPsi_cons,
                LeftFrame.psi_f4, psi] at hord ⊢
        refine ⟨⟨⟨ht, hu₁⟩, ⟨⟨⟨hu₂, hu₃⟩, hm₂234, hr234⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          left_borrow3_step t a x y u₁ u₂ u₃
            ((b, m₂.toBT) :: (c, r.toBT) :: fs.flatMap LeftFrame.pairs) hord, by omega⟩
      | node4 x y z u₁ u₂ u₃ u₄ =>
        obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := hm₁234
        simp only [fixLeftUnderflow, LeftFixRes.Valid, LeftFixRes.toSpineBT, LeftFixRes.totalPsi,
          LeftFixRes.steps, List.length_cons, List.flatMap_cons,
            LeftFrame.pairs_f4, List.cons_append, List.nil_append,
              leftZipperPsi_cons,
                LeftFrame.psi_f4, psi] at hord ⊢
        refine ⟨⟨⟨ht, hu₁⟩, ⟨⟨⟨hu₂, hu₃, hu₄⟩, hm₂234, hr234⟩, hfs234⟩, by omega,
          List.cons_ne_nil _ _⟩,
          left_borrow4_step t a x y z u₁ u₂ u₃ u₄
            ((b, m₂.toBT) :: (c, r.toBT) :: fs.flatMap LeftFrame.pairs) hord, by omega⟩

/-- Complete specification of `fixRightUnderflow`: validity, `BSTReconfig` touching `≤ 5 * m + 16`
keys, and structural potential drop `totalPsi + 3 * m ≤ t.psi + rightZipperPsi fs + 4`. -/
public theorem fixRightUnderflow_spec (h : ℕ) (t : Tree234 α) (fs : List (RightFrame α))
    (ht : Is234 h t) (hfs : RightZipperIs234 (h + 1) fs)
    (hord : Ordered (encodeLeftSpine t.toBT (fs.flatMap RightFrame.pairs))) :
    let res := fixRightUnderflow t fs
    res.Valid h fs.length ∧
    (∃ U : Finset α,
      BSTReconfig (encodeLeftSpine t.toBT (fs.flatMap RightFrame.pairs)) res.toSpineBT U ∧
      U.card ≤ 5 * res.steps + 16) ∧
    res.totalPsi + 3 * res.steps ≤ t.psi + rightZipperPsi fs + 4 := by
  induction fs generalizing h t with
  | nil =>
    simp only [fixRightUnderflow, RightFixRes.Valid, RightFixRes.toSpineBT, RightFixRes.totalPsi,
      RightFixRes.steps, List.length_nil, List.flatMap_nil, encodeLeftSpine_nil,
        rightZipperPsi_nil]
    exact ⟨⟨ht, trivial⟩, ⟨∅, bstReconfig_empty hord, by simp⟩, by omega⟩
  | cons f fs ih =>
    obtain ⟨hf234, hfs234⟩ := hfs
    cases f with
    | f2 a l =>
      cases l with
      | leaf => simp [RightFrame.is234_f2, Is234] at hf234
      | node2 x u₁ u₂ =>
        obtain ⟨hu₁, hu₂⟩ := hf234
        simp only [List.flatMap_cons, RightFrame.pairs_f2,
          List.singleton_append] at hord
        obtain ⟨U0, hU0, hU0c⟩ := right_merge_step t a x u₁ u₂ (fs.flatMap RightFrame.pairs) hord
        have hrec := ih (h + 1) (.node3 x a u₁ u₂ t) ⟨hu₁, hu₂, ht⟩ hfs234 hU0.ordered_dst
        dsimp only at hrec
        obtain ⟨hval, hbst, hpsi⟩ := hrec
        have hstep := exists_reconfig_trans ⟨U0, hU0, hU0c⟩ hbst
        simp only [fixRightUnderflow]
        cases hcall : fixRightUnderflow (.node3 x a u₁ u₂ t) fs with
        | done t' fs' m =>
          rw [hcall] at hval hstep hpsi
          simp only [RightFixRes.Valid, RightFixRes.toSpineBT, RightFixRes.totalPsi,
            RightFixRes.steps, List.length_cons, rightZipperPsi_cons,
              RightFrame.psi_f2, psi] at hval hstep hpsi ⊢
          refine ⟨⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hval.1,
            by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hval.2.1,
            by omega, hval.2.2.2⟩,
            exists_reconfig_le (by simpa using hstep) (by omega), by omega⟩
        | short t' m =>
          rw [hcall] at hval hstep hpsi
          simp only [RightFixRes.Valid, RightFixRes.toSpineBT, RightFixRes.totalPsi,
            RightFixRes.steps, List.length_cons, rightZipperPsi_cons,
              RightFrame.psi_f2, psi] at hval hstep hpsi ⊢
          refine ⟨⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hval.1,
            by omega⟩,
            exists_reconfig_le (by simpa using hstep) (by omega), by omega⟩
      | node3 x y u₁ u₂ u₃ =>
        obtain ⟨hu₁, hu₂, hu₃⟩ := hf234
        simp only [fixRightUnderflow, RightFixRes.Valid, RightFixRes.toSpineBT,
          RightFixRes.totalPsi, RightFixRes.steps, List.length_cons, List.flatMap_cons,
            RightFrame.pairs_f2, List.singleton_append,
              rightZipperPsi_cons, RightFrame.psi_f2,
                psi] at hord ⊢
        refine ⟨⟨⟨hu₃, ht⟩, ⟨⟨hu₁, hu₂⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          right_borrow3_step t a x y u₁ u₂ u₃ (fs.flatMap RightFrame.pairs) hord, by omega⟩
      | node4 x y z u₁ u₂ u₃ u₄ =>
        obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := hf234
        simp only [fixRightUnderflow, RightFixRes.Valid, RightFixRes.toSpineBT,
          RightFixRes.totalPsi, RightFixRes.steps, List.length_cons, List.flatMap_cons,
            RightFrame.pairs_f2, List.singleton_append,
              rightZipperPsi_cons, RightFrame.psi_f2,
                psi] at hord ⊢
        refine ⟨⟨⟨hu₄, ht⟩, ⟨⟨hu₁, hu₂, hu₃⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          right_borrow4_step t a x y z u₁ u₂ u₃ u₄ (fs.flatMap RightFrame.pairs) hord, by omega⟩
    | f3 a b l m =>
      obtain ⟨hl234, hm234⟩ := hf234
      cases m with
      | leaf => simp [Is234] at hm234
      | node2 x u₁ u₂ =>
        obtain ⟨hu₁, hu₂⟩ := hm234
        simp only [fixRightUnderflow, RightFixRes.Valid, RightFixRes.toSpineBT,
          RightFixRes.totalPsi, RightFixRes.steps, List.length_cons, List.flatMap_cons,
            RightFrame.pairs_f2, RightFrame.pairs_f3, List.cons_append,
              List.nil_append, rightZipperPsi_cons, RightFrame.psi_f2,
                RightFrame.psi_f3, psi] at hord ⊢
        refine ⟨⟨⟨hu₁, hu₂, ht⟩, ⟨hl234, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          exists_reconfig_le (right_merge_step t b x u₁ u₂ ((l.toBT,
            a) :: fs.flatMap RightFrame.pairs)
            hord) (by omega), by omega⟩
      | node3 x y u₁ u₂ u₃ =>
        obtain ⟨hu₁, hu₂, hu₃⟩ := hm234
        simp only [fixRightUnderflow, RightFixRes.Valid, RightFixRes.toSpineBT,
          RightFixRes.totalPsi, RightFixRes.steps, List.length_cons, List.flatMap_cons,
            RightFrame.pairs_f3, List.cons_append,
              List.nil_append, rightZipperPsi_cons,
                RightFrame.psi_f3, psi] at hord ⊢
        refine ⟨⟨⟨hu₃, ht⟩, ⟨⟨hl234, ⟨hu₁, hu₂⟩⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          right_borrow3_step t b x y u₁ u₂ u₃ ((l.toBT, a) :: fs.flatMap RightFrame.pairs) hord,
          by omega⟩
      | node4 x y z u₁ u₂ u₃ u₄ =>
        obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := hm234
        simp only [fixRightUnderflow, RightFixRes.Valid, RightFixRes.toSpineBT,
          RightFixRes.totalPsi, RightFixRes.steps, List.length_cons, List.flatMap_cons,
            RightFrame.pairs_f3, List.cons_append,
              List.nil_append, rightZipperPsi_cons,
                RightFrame.psi_f3, psi] at hord ⊢
        refine ⟨⟨⟨hu₄, ht⟩, ⟨⟨hl234, ⟨hu₁, hu₂, hu₃⟩⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          right_borrow4_step t b x y z u₁ u₂ u₃ u₄ ((l.toBT,
            a) :: fs.flatMap RightFrame.pairs) hord,
          by omega⟩
    | f4 a b c l m₁ m₂ =>
      obtain ⟨hl234, hm₁234, hm₂234⟩ := hf234
      cases m₂ with
      | leaf => simp [Is234] at hm₂234
      | node2 x u₁ u₂ =>
        obtain ⟨hu₁, hu₂⟩ := hm₂234
        simp only [fixRightUnderflow, RightFixRes.Valid, RightFixRes.toSpineBT,
          RightFixRes.totalPsi, RightFixRes.steps, List.length_cons, List.flatMap_cons,
            RightFrame.pairs_f3, RightFrame.pairs_f4, List.cons_append,
              List.nil_append, rightZipperPsi_cons,
                RightFrame.psi_f3, RightFrame.psi_f4, psi] at hord ⊢
        refine ⟨⟨⟨hu₁, hu₂, ht⟩, ⟨⟨hl234, hm₁234⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          exists_reconfig_le (right_merge_step t c x u₁ u₂
            ((m₁.toBT, b) :: (l.toBT, a) :: fs.flatMap RightFrame.pairs) hord) (by omega), by omega⟩
      | node3 x y u₁ u₂ u₃ =>
        obtain ⟨hu₁, hu₂, hu₃⟩ := hm₂234
        simp only [fixRightUnderflow, RightFixRes.Valid, RightFixRes.toSpineBT,
          RightFixRes.totalPsi, RightFixRes.steps, List.length_cons, List.flatMap_cons,
            RightFrame.pairs_f4, List.cons_append,
              List.nil_append, rightZipperPsi_cons,
                RightFrame.psi_f4, psi] at hord ⊢
        refine ⟨⟨⟨hu₃, ht⟩, ⟨⟨hl234, hm₁234, ⟨hu₁, hu₂⟩⟩, hfs234⟩, by omega, List.cons_ne_nil _ _⟩,
          right_borrow3_step t c x y u₁ u₂ u₃
            ((m₁.toBT, b) :: (l.toBT, a) :: fs.flatMap RightFrame.pairs) hord, by omega⟩
      | node4 x y z u₁ u₂ u₃ u₄ =>
        obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := hm₂234
        simp only [fixRightUnderflow, RightFixRes.Valid, RightFixRes.toSpineBT,
          RightFixRes.totalPsi, RightFixRes.steps, List.length_cons, List.flatMap_cons,
            RightFrame.pairs_f4, List.cons_append,
              List.nil_append, rightZipperPsi_cons,
                RightFrame.psi_f4, psi] at hord ⊢
        refine ⟨⟨⟨hu₄, ht⟩, ⟨⟨hl234, hm₁234, ⟨hu₁, hu₂, hu₃⟩⟩, hfs234⟩, by omega,
          List.cons_ne_nil _ _⟩,
          right_borrow4_step t c x y z u₁ u₂ u₃ u₄
            ((m₁.toBT, b) :: (l.toBT, a) :: fs.flatMap RightFrame.pairs) hord, by omega⟩

/-- Extract the resulting `Tree234` from a `LeftFixRes`. -/
@[expose]
public def LeftFixRes.toTree : LeftFixRes α → Tree234 α
  | .done t fs _ => plugLeftZipper t fs
  | .short t _ => t

omit [LinearOrder α] in
/-- `LeftFixRes.toTree` on `.done`. -/
@[simp] public theorem LeftFixRes.toTree_done (t : Tree234 α) (fs : List (LeftFrame α)) (m : ℕ) :
    (LeftFixRes.done t fs m).toTree = plugLeftZipper t fs := rfl
omit [LinearOrder α] in
/-- `LeftFixRes.toTree` on `.short`. -/
@[simp] public theorem LeftFixRes.toTree_short (t : Tree234 α) (m : ℕ) :
    (LeftFixRes.short t m).toTree = t := rfl

/-- Extract the resulting `Tree234` from a `RightFixRes`. -/
@[expose]
public def RightFixRes.toTree : RightFixRes α → Tree234 α
  | .done t fs _ => plugRightZipper t fs
  | .short t _ => t

omit [LinearOrder α] in
/-- `RightFixRes.toTree` on `.done`. -/
@[simp] public theorem RightFixRes.toTree_done (t : Tree234 α) (fs : List (RightFrame α)) (m : ℕ) :
    (RightFixRes.done t fs m).toTree = plugRightZipper t fs := rfl
omit [LinearOrder α] in
/-- `RightFixRes.toTree` on `.short`. -/
@[simp] public theorem RightFixRes.toTree_short (t : Tree234 α) (m : ℕ) :
    (RightFixRes.short t m).toTree = t := rfl

omit [LinearOrder α] in
/-- `LeftFixRes.toTree` has exact `psi = totalPsi`. -/
public theorem LeftFixRes.psi_toTree (res : LeftFixRes α) : res.toTree.psi = res.totalPsi := by
  cases res with
  | done t fs _ => exact psi_plugLeftZipper t fs
  | short _ _ => rfl

omit [LinearOrder α] in
/-- `RightFixRes.toTree` has exact `psi = totalPsi`. -/
public theorem RightFixRes.psi_toTree (res : RightFixRes α) : res.toTree.psi = res.totalPsi := by
  cases res with
  | done t fs _ => exact psi_plugRightZipper t fs
  | short _ _ => rfl

/-- Re-invert a `LeftFixRes` spine tree into `invertLeft res.toTree` touching
`≤ 12 * h + 14 * m + 26` total keys (including the underflow repair). -/
public theorem fixLeftUnderflow_toInvert (h : ℕ) (t : Tree234 α) (fs : List (LeftFrame α))
    (ht : Is234 h t) (hfs : LeftZipperIs234 (h + 1) fs)
    (hord : Ordered (encodeRightSpine t.toBT (fs.flatMap LeftFrame.pairs))) :
    let res := fixLeftUnderflow t fs
    (match res with
      | .done _ _ _ => Is234 (h + 1 + fs.length) res.toTree
      | .short _ m => Is234 (h + fs.length) res.toTree ∧ m = fs.length) ∧
    (∃ U : Finset α,
      BSTReconfig (encodeRightSpine t.toBT (fs.flatMap LeftFrame.pairs))
        (invertLeft res.toTree) U ∧
      U.card ≤ 12 * h + 14 * res.steps + 26) ∧
    res.toTree.psi + 3 * res.steps ≤ t.psi + leftZipperPsi fs + 4 := by
  have hspec := fixLeftUnderflow_spec h t fs ht hfs hord
  dsimp only at hspec
  obtain ⟨hval, ⟨U1, hU1, hU1c⟩, hpsi⟩ := hspec
  have hpsi' : (fixLeftUnderflow t fs).toTree.psi + 3 * (fixLeftUnderflow t fs).steps ≤
      t.psi + leftZipperPsi fs + 4 := by
    rwa [LeftFixRes.psi_toTree]
  cases hcall : fixLeftUnderflow t fs with
  | short t' m =>
    rw [hcall] at hval hU1 hU1c hpsi'
    simp only [LeftFixRes.toTree, LeftFixRes.steps] at hU1 hU1c hpsi' ⊢
    obtain ⟨ht'234, hm⟩ := hval
    have hinv := bstReconfig_toBT_invertLeft ht'234 hU1.ordered_dst
    refine ⟨⟨by simpa [hm] using ht'234, hm⟩,
      exists_reconfig_le (exists_reconfig_trans ⟨U1, hU1, hU1c⟩ hinv) (by omega), hpsi'⟩
  | done t' fs' m =>
    rw [hcall] at hval hU1 hU1c hpsi'
    simp only [LeftFixRes.toTree, LeftFixRes.steps] at hU1 hU1c hpsi' ⊢
    obtain ⟨ht'234, hfs'234, hlen, hne⟩ := hval
    have htree234 : Is234 (h + 1 + fs.length) (plugLeftZipper t' fs') := by
      have h1 := is234_plugLeftZipper ht'234 hfs'234
      rwa [show h + 1 + m + fs'.length = h + 1 + fs.length by omega] at h1
    cases hfs'eq : fs' with
    | nil => exact absurd hfs'eq hne
    | cons f₀ ftl =>
      subst hfs'eq
      have hne_pairs : (f₀ :: ftl).flatMap LeftFrame.pairs ≠ [] := by
        cases f₀ <;> simp
      rcases List.exists_cons_of_ne_nil hne_pairs with ⟨⟨b, s⟩, rest, hpeq⟩
      have hord_spine : Ordered (.node b t'.toBT (encodeRightSpine s rest)) := by
        have := hU1.ordered_dst
        simp only [LeftFixRes.toSpineBT, hpeq, encodeRightSpine_cons] at this
        exact this
      have hinv := exists_reconfig_left hord_spine (bstReconfig_toBT_invertLeft ht'234 hord_spine.1)
      obtain ⟨U2, hU2, hU2c⟩ := hinv
      have hjoin := bstReconfig_encodeRightSpine_join .nil (peelLeft t') b s rest hU2.ordered_dst
      have hplen := peelLeft_length_le ht'234
      obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ hjoin
      have hU3' : BSTReconfig (LeftFixRes.done t' (f₀ :: ftl) m).toSpineBT
          (invertLeft (plugLeftZipper t' (f₀ :: ftl))) U3 := by
        simpa only [LeftFixRes.toSpineBT, invertLeft_eq_encodeRightSpine, invertLeft_leaf,
          peelLeft_plugLeftZipper, hpeq, encodeRightSpine_nil, encodeRightSpine_cons] using hU3
      refine ⟨htree234,
        exists_reconfig_le (exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U3, hU3', hU3c⟩) (by omega),
        hpsi'⟩

/-- Re-invert a `RightFixRes` spine tree into `invertRight res.toTree` touching
`≤ 12 * h + 17 * m + 30` total keys (including the underflow repair). -/
public theorem fixRightUnderflow_toInvert (h : ℕ) (t : Tree234 α) (fs : List (RightFrame α))
    (ht : Is234 h t) (hfs : RightZipperIs234 (h + 1) fs)
    (hord : Ordered (encodeLeftSpine t.toBT (fs.flatMap RightFrame.pairs))) :
    let res := fixRightUnderflow t fs
    (match res with
      | .done _ _ _ => Is234 (h + 1 + fs.length) res.toTree
      | .short _ m => Is234 (h + fs.length) res.toTree ∧ m = fs.length) ∧
    (∃ U : Finset α,
      BSTReconfig (encodeLeftSpine t.toBT (fs.flatMap RightFrame.pairs))
        (invertRight res.toTree) U ∧
      U.card ≤ 12 * h + 17 * res.steps + 30) ∧
    res.toTree.psi + 3 * res.steps ≤ t.psi + rightZipperPsi fs + 4 := by
  have hspec := fixRightUnderflow_spec h t fs ht hfs hord
  dsimp only at hspec
  obtain ⟨hval, ⟨U1, hU1, hU1c⟩, hpsi⟩ := hspec
  have hpsi' : (fixRightUnderflow t fs).toTree.psi + 3 * (fixRightUnderflow t fs).steps ≤
      t.psi + rightZipperPsi fs + 4 := by
    rwa [RightFixRes.psi_toTree]
  cases hcall : fixRightUnderflow t fs with
  | short t' m =>
    rw [hcall] at hval hU1 hU1c hpsi'
    simp only [RightFixRes.toTree, RightFixRes.steps] at hU1 hU1c hpsi' ⊢
    obtain ⟨ht'234, hm⟩ := hval
    have hinv := bstReconfig_toBT_invertRight ht'234 hU1.ordered_dst
    refine ⟨⟨by simpa [hm] using ht'234, hm⟩,
      exists_reconfig_le (exists_reconfig_trans ⟨U1, hU1, hU1c⟩ hinv) (by omega), hpsi'⟩
  | done t' fs' m =>
    rw [hcall] at hval hU1 hU1c hpsi'
    simp only [RightFixRes.toTree, RightFixRes.steps] at hU1 hU1c hpsi' ⊢
    obtain ⟨ht'234, hfs'234, hlen, hne⟩ := hval
    have htree234 : Is234 (h + 1 + fs.length) (plugRightZipper t' fs') := by
      have h1 := is234_plugRightZipper ht'234 hfs'234
      rwa [show h + 1 + m + fs'.length = h + 1 + fs.length by omega] at h1
    cases hfs'eq : fs' with
    | nil => exact absurd hfs'eq hne
    | cons f₀ ftl =>
      subst hfs'eq
      have hne_pairs : (f₀ :: ftl).flatMap RightFrame.pairs ≠ [] := by
        cases f₀ <;> simp
      rcases List.exists_cons_of_ne_nil hne_pairs with ⟨⟨s, b⟩, rest, hpeq⟩
      have hord_spine : Ordered (.node b (encodeLeftSpine s rest) t'.toBT) := by
        have := hU1.ordered_dst
        simp only [RightFixRes.toSpineBT, hpeq, encodeLeftSpine_cons] at this
        exact this
      have hinv :=
        exists_reconfig_right hord_spine (bstReconfig_toBT_invertRight ht'234 hord_spine.2.1)
      obtain ⟨U2, hU2, hU2c⟩ := hinv
      have hjoin := bstReconfig_encodeLeftSpine_join .nil (peelRight t') s b rest hU2.ordered_dst
      have hplen := peelRight_length_le ht'234
      obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ hjoin
      have hU3' : BSTReconfig (RightFixRes.done t' (f₀ :: ftl) m).toSpineBT
          (invertRight (plugRightZipper t' (f₀ :: ftl))) U3 := by
        simpa only [RightFixRes.toSpineBT, invertRight_eq_encodeLeftSpine, invertRight_leaf,
          peelRight_plugRightZipper, hpeq, encodeLeftSpine_nil, encodeLeftSpine_cons] using hU3
      refine ⟨htree234,
        exists_reconfig_le (exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U3, hU3', hU3c⟩) (by omega),
        hpsi'⟩

end FixUnderflow

end Tree234

end Papers.arxiv_2407_03666
