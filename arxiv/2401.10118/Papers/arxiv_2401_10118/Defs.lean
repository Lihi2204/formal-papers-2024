module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scala, "Techniques for
   Authenticating Quantile Digests", arXiv:2401.10118, https://arxiv.org/abs/2401.10118.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantile Digests (`arXiv:2401.10118`, Section 1)

This module formalizes the foundational definitions and properties of quantile digests
(q-digests) from Section 1 (`sec:background`) of Alessandro Scala, *Techniques for
Authenticating Quantile Digests* (`arXiv:2401.10118`).

## Main definitions

- `Papers.arxiv_2401_10118.parent`, `leftChild`, `rightChild`, `sibling`:
  breadth-first (1-indexed heap) binary tree navigation on `{1, ..., 2σ - 1}`.
- `Papers.arxiv_2401_10118.IsNode`, `IsInternal`, `IsLeaf`, `InSubtree`:
  node classification and subtree membership in the binary partition tree.
- `Papers.arxiv_2401_10118.QTree`: finite count assignment on the nodes `{1, ..., 2σ - 1}`
  of a q-digest tree over domain `[1, σ]`.
- `Papers.arxiv_2401_10118.QTree.nabla` (`def:nablaRelation`): bottom-up neighborhood count
  `∇_Q(b)`.
- `Papers.arxiv_2401_10118.QTree.delta`: top-down neighborhood count `Δ_b`.
- `Papers.arxiv_2401_10118.QTree.SatisfiesProp1` (`eq:qdigestProperty1`),
  `QTree.SatisfiesProp2` (`eq:qdigestProperty2`), and `QTree.IsQDigest` (`def:qdigest`).
- `Papers.arxiv_2401_10118.QTree.add` (`def:qsum`): pointwise sum of two q-digests.
- `Papers.arxiv_2401_10118.QTree.mergeAt`: local compression step merging two children into
  their parent.
- `Papers.arxiv_2401_10118.QTree.ConstructionInvariant` (`eq:constructionInvariant`):
  antichain property of buckets created from frequencies.

## Main results

- `Papers.arxiv_2401_10118.QTree.totalCount_add`: total count additivity `n_{Q₁+Q₂} = n₁ + n₂`.
- `Papers.arxiv_2401_10118.QTree.satisfiesProp1_add`: preservation of Property 1 under sum.
- `Papers.arxiv_2401_10118.QTree.nabla_eq_delta_parent`: identity `∇_Q(b) = Δ_{b.parent}`
  for every non-root node `b`.
- `Papers.arxiv_2401_10118.QTree.constructionInvariant_parent_not_mem`
  (`cor:constructionInvariantCorollary`): under the construction invariant, no bucket has its
  parent in `Q`.
- `Papers.arxiv_2401_10118.qdigest_nonempty_witness`: non-degenerate inhabitation witness
  for `QTree.IsQDigest`.
-/

public section

namespace Papers.arxiv_2401_10118

/-! ### Breadth-first indexed binary partition tree -/

/-- Parent index `⌊b / 2⌋` of node `b` in a 1-indexed breadth-first binary tree. -/
@[expose] def parent (b : ℕ) : ℕ := b / 2

/-- Left child index `2b` of node `b` in a 1-indexed breadth-first binary tree. -/
@[expose] def leftChild (b : ℕ) : ℕ := 2 * b

/-- Right child index `2b + 1` of node `b` in a 1-indexed breadth-first binary tree. -/
@[expose] def rightChild (b : ℕ) : ℕ := 2 * b + 1

/-- Sibling index of a non-root node `b` in a 1-indexed breadth-first binary tree:
`b + 1` if `b` is a left child (even), and `b - 1` if `b` is a right child (odd). -/
@[expose] def sibling (b : ℕ) : ℕ :=
  if b % 2 = 0 then b + 1 else b - 1

/-- Predicate stating that `b` is a valid node index in the full binary partition tree
over `[1, σ]`, which has `2σ - 1` nodes indexed `1, ..., 2σ - 1`. -/
@[expose] def IsNode (σ b : ℕ) : Prop :=
  1 ≤ b ∧ b ≤ 2 * σ - 1

/-- Predicate stating that `b` is an internal (non-leaf) node of the binary partition tree
over `[1, σ]`, i.e., `1 ≤ b < σ`. -/
@[expose] def IsInternal (σ b : ℕ) : Prop :=
  1 ≤ b ∧ b < σ

/-- Predicate stating that `b` is a leaf node of the binary partition tree over `[1, σ]`,
i.e., `σ ≤ b ≤ 2σ - 1`. -/
@[expose] def IsLeaf (σ b : ℕ) : Prop :=
  σ ≤ b ∧ b ≤ 2 * σ - 1

/-- Predicate stating that `b` lies in the subtree rooted at `r` within the binary partition
tree over `[1, σ]`. -/
def InSubtree (σ r b : ℕ) : Prop :=
  IsNode σ b ∧ ∃ d : ℕ, r * 2 ^ d ≤ b ∧ b < (r + 1) * 2 ^ d

/-- Arithmetic formula for `parent`. -/
theorem parent_eq (b : ℕ) : parent b = b / 2 := rfl

/-- Arithmetic formula for `leftChild`. -/
theorem leftChild_eq (b : ℕ) : leftChild b = 2 * b := rfl

/-- Arithmetic formula for `rightChild`. -/
theorem rightChild_eq (b : ℕ) : rightChild b = 2 * b + 1 := rfl

/-- Characterization of `IsNode`. -/
theorem isNode_iff {σ b : ℕ} : IsNode σ b ↔ 1 ≤ b ∧ b ≤ 2 * σ - 1 := Iff.rfl

/-- Characterization of `IsInternal`. -/
theorem isInternal_iff {σ b : ℕ} : IsInternal σ b ↔ 1 ≤ b ∧ b < σ := Iff.rfl

/-- Characterization of `IsLeaf`. -/
theorem isLeaf_iff {σ b : ℕ} : IsLeaf σ b ↔ σ ≤ b ∧ b ≤ 2 * σ - 1 := Iff.rfl

/-- The left child of `b` has parent `b`. -/
@[simp] theorem parent_leftChild (b : ℕ) : parent (leftChild b) = b := by
  simp only [parent, leftChild]; omega

/-- The right child of `b` has parent `b`. -/
@[simp] theorem parent_rightChild (b : ℕ) : parent (rightChild b) = b := by
  simp only [parent, rightChild]; omega

/-- The sibling of a left child `2b` is the right child `2b + 1`. -/
@[simp] theorem sibling_leftChild (b : ℕ) : sibling (leftChild b) = rightChild b := by
  have h : (2 * b) % 2 = 0 := by omega
  simp only [sibling, leftChild, rightChild, h, ↓reduceIte]

/-- The sibling of a right child `2b + 1` is the left child `2b`. -/
@[simp] theorem sibling_rightChild (b : ℕ) : sibling (rightChild b) = leftChild b := by
  have h : (2 * b + 1) % 2 ≠ 0 := by omega
  simp only [sibling, leftChild, rightChild, h, ↓reduceIte]
  omega

/-- Taking the sibling of a non-root node twice returns the node itself. -/
@[simp] theorem sibling_sibling {b : ℕ} (hb : 2 ≤ b) : sibling (sibling b) = b := by
  simp only [sibling]; split_ifs <;> omega

/-- A non-root node is distinct from its sibling. -/
theorem sibling_ne_self {b : ℕ} (hb : 2 ≤ b) : sibling b ≠ b := by
  simp only [sibling]; split_ifs <;> omega

/-- A node and its sibling share the same parent. -/
theorem parent_sibling (b : ℕ) : parent (sibling b) = parent b := by
  simp only [parent, sibling]; split_ifs <;> omega

/-- Every natural number `b` is either the left child or the right child of its parent. -/
theorem eq_leftChild_or_rightChild (b : ℕ) :
    b = leftChild (parent b) ∨ b = rightChild (parent b) := by
  simp only [leftChild, rightChild, parent]; omega

/-- Every non-root node has an internal parent. -/
theorem isInternal_parent {σ b : ℕ} (hb : IsNode σ b) (hroot : b ≠ 1) :
    IsInternal σ (parent b) := by
  rcases hb with ⟨h1, h2⟩
  exact ⟨by simp only [parent]; omega, by simp only [parent]; omega⟩

/-- Every non-root node has a non-root sibling in the tree. -/
theorem isNode_sibling {σ b : ℕ} (hb : IsNode σ b) (hroot : b ≠ 1) :
    IsNode σ (sibling b) := by
  rcases hb with ⟨h1, h2⟩
  simp only [IsNode, sibling]
  split_ifs <;> omega

/-- The sibling of a non-root node is also a non-root node. -/
theorem sibling_ne_one {b : ℕ} (hb : 2 ≤ b) : sibling b ≠ 1 := by
  simp only [sibling]; split_ifs <;> omega

/-- The left child of an internal node is a non-root node in the tree. -/
theorem isNode_leftChild {σ b : ℕ} (hb : IsInternal σ b) : IsNode σ (leftChild b) := by
  rcases hb with ⟨h1, h2⟩
  exact ⟨by simp only [leftChild]; omega, by simp only [leftChild]; omega⟩

/-- The right child of an internal node is a non-root node in the tree. -/
theorem isNode_rightChild {σ b : ℕ} (hb : IsInternal σ b) : IsNode σ (rightChild b) := by
  rcases hb with ⟨h1, h2⟩
  exact ⟨by simp only [rightChild]; omega, by simp only [rightChild]; omega⟩

/-- A node in the tree belongs to its own subtree. -/
theorem inSubtree_self {σ r : ℕ} (hr : IsNode σ r) : InSubtree σ r r :=
  ⟨hr, 0, by simp, by simp⟩

/-- Every node in the tree belongs to the subtree of the root `1`. -/
theorem inSubtree_root_iff {σ b : ℕ} : InSubtree σ 1 b ↔ IsNode σ b := by
  constructor
  · exact fun h ↦ h.1
  · intro hb
    refine ⟨hb, Nat.log 2 b, ?_, ?_⟩
    · rw [one_mul]
      exact Nat.pow_log_le_self 2 (by have := hb.1; omega)
    · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
      simpa [pow_succ'] using hlt

/-- Characterization of subtree membership: `b` is in the subtree of `r` iff `b = r` or `b`
is in the subtree of `2r` or `2r + 1`. -/
theorem inSubtree_iff_eq_or_children {σ r b : ℕ} (hr : IsNode σ r) :
    InSubtree σ r b ↔
      b = r ∨ InSubtree σ (leftChild r) b ∨ InSubtree σ (rightChild r) b := by
  constructor
  · rintro ⟨hb, d, hlo, hhi⟩
    cases d with
    | zero =>
      left
      simp only [pow_zero, mul_one] at hlo hhi
      omega
    | succ d =>
      right
      rw [pow_succ'] at hlo hhi
      by_cases hmid : b < (2 * r + 1) * 2 ^ d
      · left
        exact ⟨hb, d, by simp only [leftChild]; linarith, hmid⟩
      · right
        exact ⟨hb, d, by simp only [rightChild]; omega, by simp only [rightChild]; linarith⟩
  · rintro (rfl | ⟨hb, d, hlo, hhi⟩ | ⟨hb, d, hlo, hhi⟩)
    · exact inSubtree_self hr
    · refine ⟨hb, d + 1, ?_, ?_⟩
      · simp only [leftChild] at hlo; rw [pow_succ']; linarith
      · simp only [leftChild] at hhi; rw [pow_succ']
        have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
        nlinarith
    · refine ⟨hb, d + 1, ?_, ?_⟩
      · simp only [rightChild] at hlo; rw [pow_succ']
        have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
        nlinarith
      · simp only [rightChild] at hhi; rw [pow_succ']; linarith

/-- Subtree membership is transitive. -/
theorem InSubtree.trans {σ r s b : ℕ} (hrs : InSubtree σ r s) (hsb : InSubtree σ s b) :
    InSubtree σ r b := by
  rcases hrs with ⟨_, d₁, hlo₁, hhi₁⟩
  rcases hsb with ⟨hb, d₂, hlo₂, hhi₂⟩
  refine ⟨hb, d₁ + d₂, ?_, ?_⟩
  · rw [pow_add, ← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right (2 ^ d₂) hlo₁) hlo₂
  · rw [pow_add, ← mul_assoc]
    have hs1 : s + 1 ≤ (r + 1) * 2 ^ d₁ := hhi₁
    exact lt_of_lt_of_le hhi₂ (Nat.mul_le_mul_right (2 ^ d₂) hs1)

/-- If `b` is in the subtree of `r`, then `b` is a valid node in `{1, ..., 2σ - 1}`. -/
theorem InSubtree.isNode {σ r b : ℕ} (h : InSubtree σ r b) : IsNode σ b := h.1

/-- If `b` is in the subtree of `r`, then `r ≤ b`. -/
theorem InSubtree.le {σ r b : ℕ} (h : InSubtree σ r b) : r ≤ b := by
  rcases h with ⟨_, d, hlo, _⟩
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  nlinarith

/-- The left and right child subtrees of any node `r ≥ 1` are disjoint. -/
theorem not_inSubtree_left_and_right {σ r b : ℕ} (hr : 1 ≤ r)
    (hL : InSubtree σ (leftChild r) b) (hR : InSubtree σ (rightChild r) b) : False := by
  rcases hL with ⟨_, d₁, hlo₁, hhi₁⟩
  rcases hR with ⟨_, d₂, hlo₂, hhi₂⟩
  simp only [leftChild] at hlo₁ hhi₁
  simp only [rightChild] at hlo₂ hhi₂
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · have hpow : 2 ^ d₁ ≤ 2 ^ d₂ := Nat.pow_le_pow_right (by decide) hlt.le
    have : (2 * r + 1) * 2 ^ d₁ ≤ (2 * r + 1) * 2 ^ d₂ := Nat.mul_le_mul_left _ hpow
    omega
  · omega
  · have hpow : 2 ^ (d₂ + 1) ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by decide) hgt
    rw [pow_succ] at hpow
    have h1 : (2 * r + 1 + 1) * 2 ^ d₂ = (r + 1) * (2 ^ d₂ * 2) := by ring
    have h2 : (r + 1) * (2 ^ d₂ * 2) ≤ (r + 1) * 2 ^ d₁ := Nat.mul_le_mul_left _ hpow
    have h3 : (r + 1) * 2 ^ d₁ ≤ (2 * r) * 2 ^ d₁ :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- A node `r ≥ 1` is neither in its left child's subtree nor in its right child's subtree. -/
theorem not_inSubtree_leftChild_self {σ r : ℕ} (hr : 1 ≤ r) :
    ¬ InSubtree σ (leftChild r) r := by
  intro h
  have := h.le
  simp only [leftChild] at this
  omega

/-- A node `r ≥ 1` is not in its right child's subtree. -/
theorem not_inSubtree_rightChild_self {σ r : ℕ} (hr : 1 ≤ r) :
    ¬ InSubtree σ (rightChild r) r := by
  intro h
  have := h.le
  simp only [rightChild] at this
  omega

/-- A leaf node has no strict descendants in the binary partition tree. -/
theorem eq_of_inSubtree_of_isLeaf {σ r b : ℕ} (hr : IsLeaf σ r) (hb : InSubtree σ r b) :
    b = r := by
  rcases hb with ⟨⟨_, hbhi⟩, d, hlo, hhi⟩
  cases d with
  | zero =>
    simp only [pow_zero, mul_one] at hlo hhi
    omega
  | succ d =>
    have hpow : 2 ≤ 2 ^ (d + 1) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      rw [pow_succ]; omega
    have hmul : 2 * r ≤ r * 2 ^ (d + 1) := by
      rw [mul_comm 2 r]
      exact Nat.mul_le_mul_left r hpow
    have : 2 * σ ≤ 2 * r := by have := hr.1; omega
    omega

/-- The parent of any strict descendant of `r` (for `r ≥ 1`) lies in the subtree of `r`. -/
theorem inSubtree_parent_of_ne {σ r b : ℕ} (hr : 1 ≤ r) (h : InSubtree σ r b) (hne : b ≠ r) :
    InSubtree σ r (parent b) := by
  rcases h with ⟨hb, d, hlo, hhi⟩
  cases d with
  | zero =>
    simp only [pow_zero, mul_one] at hlo hhi
    exact absurd (by omega) hne
  | succ d =>
    have hpow : 2 ≤ 2 ^ (d + 1) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      rw [pow_succ]; omega
    have hb2 : 2 ≤ b := by nlinarith
    refine ⟨⟨by simp only [parent]; omega, by have := hb.2; simp only [parent]; omega⟩, d, ?_, ?_⟩
    · rw [pow_succ] at hlo
      have hmul : r * (2 ^ d * 2) = 2 * (r * 2 ^ d) := by ring
      simp only [parent]; omega
    · rw [pow_succ] at hhi
      have hmul : (r + 1) * (2 ^ d * 2) = 2 * ((r + 1) * 2 ^ d) := by ring
      simp only [parent]; omega

/-- The sibling of any strict descendant of `r` (for `r ≥ 1`) lies in the subtree of `r`. -/
theorem inSubtree_sibling_of_ne {σ r b : ℕ} (hr : 1 ≤ r) (h : InSubtree σ r b) (hne : b ≠ r) :
    InSubtree σ r (sibling b) := by
  rcases h with ⟨hb, d, hlo, hhi⟩
  cases d with
  | zero =>
    simp only [pow_zero, mul_one] at hlo hhi
    exact absurd (by omega) hne
  | succ d =>
    have hpow : 2 ≤ 2 ^ (d + 1) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      rw [pow_succ]; omega
    have hb2 : 2 ≤ b := by nlinarith
    refine ⟨isNode_sibling hb (by omega), d + 1, ?_, ?_⟩
    · rw [pow_succ] at hlo ⊢
      have hmul : r * (2 ^ d * 2) = 2 * (r * 2 ^ d) := by ring
      simp only [sibling]; split_ifs <;> omega
    · rw [pow_succ] at hhi ⊢
      have hmul : (r + 1) * (2 ^ d * 2) = 2 * ((r + 1) * 2 ^ d) := by ring
      simp only [sibling]; split_ifs <;> omega

/-! ### Q-Digest trees and properties -/

/-- A count assignment on the nodes `{1, ..., 2σ - 1}` of the full binary partition tree over
`[1, σ]`. Nodes outside `[1, 2σ - 1]` have count `0`. A node `b` with `count b > 0` is called
a *bucket* (`sec:background`, lines 200–204). -/
@[ext]
structure QTree (σ : ℕ) where
  /-- Multiplicity stored at node `i` (with `0` for empty or out-of-range nodes). -/
  count : ℕ → ℕ
  /-- Every nonzero bucket lies in `{1, ..., 2σ - 1}`. -/
  support_subset : ∀ i, count i ≠ 0 → IsNode σ i

namespace QTree

variable {σ : ℕ}

/-- The empty q-digest tree with zero count at every node. -/
@[expose] def zero (σ : ℕ) : QTree σ where
  count _ := 0
  support_subset _ h := absurd rfl h

instance : Inhabited (QTree σ) := ⟨zero σ⟩

/-- Build a `QTree σ` from an explicit list of `(index, count)` pairs, ignoring entries
outside `[1, 2σ - 1]` and summing repeated indices. -/
@[expose] def ofList (σ : ℕ) (entries : List (ℕ × ℕ)) : QTree σ where
  count i :=
    if 1 ≤ i ∧ i ≤ 2 * σ - 1 then
      (entries.filter (fun p ↦ p.1 = i)).foldl (fun acc p ↦ acc + p.2) 0
    else
      0
  support_subset i hi := by
    by_cases h : 1 ≤ i ∧ i ≤ 2 * σ - 1
    · exact h
    · simp only [h, ↓reduceIte] at hi
      exact absurd rfl hi

/-- Count formula for `QTree.ofList`. -/
theorem count_ofList (σ : ℕ) (entries : List (ℕ × ℕ)) (i : ℕ) :
    (ofList σ entries).count i =
      if 1 ≤ i ∧ i ≤ 2 * σ - 1 then
        (entries.filter (fun p ↦ p.1 = i)).foldl (fun acc p ↦ acc + p.2) 0
      else 0 := rfl

/-- Count of an out-of-range node is `0`. -/
theorem count_eq_zero_of_not_isNode (q : QTree σ) {i : ℕ} (hi : ¬ IsNode σ i) :
    q.count i = 0 := by
  by_contra h
  exact hi (q.support_subset i h)

/-- Count at index `0` is always `0`. -/
@[simp] theorem count_zero (q : QTree σ) : q.count 0 = 0 :=
  q.count_eq_zero_of_not_isNode (by simp [IsNode])

/-- The finite set of buckets (nodes with strictly positive count) of `q`. -/
@[expose] def buckets (q : QTree σ) : Finset ℕ :=
  (Finset.Icc 1 (2 * σ - 1)).filter (fun i ↦ 0 < q.count i)

/-- Every bucket lies in the valid node range `Finset.Icc 1 (2 * σ - 1)`. -/
theorem buckets_subset_Icc (q : QTree σ) : q.buckets ⊆ Finset.Icc 1 (2 * σ - 1) :=
  Finset.filter_subset _ _

/-- A node index belongs to `q.buckets` iff its count is strictly positive. -/
theorem mem_buckets_iff (q : QTree σ) {i : ℕ} : i ∈ q.buckets ↔ 0 < q.count i := by
  simp only [buckets, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hpos
  exact q.support_subset i (Nat.ne_of_gt hpos)

/-- Every bucket is a valid node in `{1, ..., 2σ - 1}`. -/
theorem isNode_of_mem_buckets (q : QTree σ) {i : ℕ} (hi : i ∈ q.buckets) : IsNode σ i :=
  q.support_subset i (Nat.ne_of_gt ((q.mem_buckets_iff).mp hi))

/-- The size `|Q|` of a q-digest: the number of non-empty buckets (`sec:background`, L204). -/
@[expose] def size (q : QTree σ) : ℕ := q.buckets.card

/-- `q.size` equals the cardinality of `q.buckets`. -/
theorem size_eq_card_buckets (q : QTree σ) : q.size = q.buckets.card := rfl

/-- The total number of values `n` stored in `q`. -/
@[expose] def totalCount (q : QTree σ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (2 * σ - 1), q.count i

/-- The total count equals the sum of counts over the non-empty buckets. -/
theorem totalCount_eq_sum_buckets (q : QTree σ) :
    q.totalCount = ∑ i ∈ q.buckets, q.count i := by
  unfold totalCount buckets
  symm
  refine Finset.sum_filter_of_ne ?_
  intro i _ hi
  exact Nat.pos_of_ne_zero hi

/-- Every individual node count is bounded above by the total count. -/
theorem count_le_totalCount (q : QTree σ) (i : ℕ) : q.count i ≤ q.totalCount := by
  by_cases hi : IsNode σ i
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr hi)
  · rw [q.count_eq_zero_of_not_isNode hi]
    exact Nat.zero_le _

/-- If `q` has a non-empty bucket, its total count is strictly positive. -/
theorem totalCount_pos_of_mem_buckets (q : QTree σ) {i : ℕ} (hi : i ∈ q.buckets) :
    0 < q.totalCount :=
  lt_of_lt_of_le ((q.mem_buckets_iff).mp hi) (q.count_le_totalCount i)

/-- The bottom-up neighborhood sum `∇_Q(b)` (`Definition 1`, `def:nablaRelation`):
`b.cnt` at the root (`b = 1`), and `b.cnt + b.parent.cnt + b.sibling.cnt` otherwise. -/
@[expose] def nabla (q : QTree σ) (b : ℕ) : ℕ :=
  if b = 1 then q.count 1
  else q.count b + q.count (parent b) + q.count (sibling b)

/-- The top-down neighborhood sum `Δ_b = b.cnt + b.left.cnt + b.right.cnt`
(`sec:background`, L221). -/
@[expose] def delta (q : QTree σ) (b : ℕ) : ℕ :=
  q.count b + q.count (leftChild b) + q.count (rightChild b)

/-- Additive expansion of `q.delta b`. -/
theorem delta_eq_add (q : QTree σ) (b : ℕ) :
    q.delta b = q.count b + q.count (leftChild b) + q.count (rightChild b) := rfl

/-- `∇_Q(1) = Q.count 1` at the root. -/
@[simp] theorem nabla_one (q : QTree σ) : q.nabla 1 = q.count 1 := by
  simp [nabla]

/-- Explicit formula for `∇_Q(b)` at a non-root node `b ≠ 1`. -/
theorem nabla_of_ne_one (q : QTree σ) {b : ℕ} (hb : b ≠ 1) :
    q.nabla b = q.count b + q.count (parent b) + q.count (sibling b) := by
  simp [nabla, hb]

/-- For every non-root node `b ≥ 2`, `∇_Q(b) = Δ_{b.parent}`. -/
theorem nabla_eq_delta_parent (q : QTree σ) {b : ℕ} (hb : 2 ≤ b) :
    q.nabla b = q.delta (parent b) := by
  have hne : b ≠ 1 := by omega
  simp only [nabla, hne, ↓reduceIte, delta]
  rcases eq_leftChild_or_rightChild b with h | h
  · rw [h, parent_leftChild, sibling_leftChild]; omega
  · rw [h, parent_rightChild, sibling_rightChild]; omega

/-- `∇_Q(2b) = Δ_b` for every `b ≥ 1`. -/
theorem nabla_leftChild (q : QTree σ) {b : ℕ} (hb : 1 ≤ b) :
    q.nabla (leftChild b) = q.delta b := by
  rw [nabla_eq_delta_parent q (by simp only [leftChild]; omega), parent_leftChild]

/-- `∇_Q(2b + 1) = Δ_b` for every `b ≥ 1`. -/
theorem nabla_rightChild (q : QTree σ) {b : ℕ} (hb : 1 ≤ b) :
    q.nabla (rightChild b) = q.delta b := by
  rw [nabla_eq_delta_parent q (by simp only [rightChild]; omega), parent_rightChild]

/-- Property 1 of `Definition 2` (`eq:qdigestProperty1`): every non-leaf bucket `b` satisfies
`b.cnt ≤ ⌊n / k⌋`. -/
@[expose] def SatisfiesProp1 (q : QTree σ) (k : ℕ) : Prop :=
  ∀ b ∈ q.buckets, b < σ → q.count b ≤ q.totalCount / k

/-- Property 2 of `Definition 2` (`eq:qdigestProperty2`): every non-root bucket `b` satisfies
`∇_Q(b) > ⌊n / k⌋`. -/
@[expose] def SatisfiesProp2 (q : QTree σ) (k : ℕ) : Prop :=
  ∀ b ∈ q.buckets, b ≠ 1 → q.totalCount / k < q.nabla b

/-- A `QTree σ` is a valid q-digest with compression parameter `k` (`Definition 2`,
`def:qdigest`) iff it satisfies both Property 1 and Property 2. -/
@[expose] def IsQDigest (q : QTree σ) (k : ℕ) : Prop :=
  q.SatisfiesProp1 k ∧ q.SatisfiesProp2 k

/-- Computable decidability of Property 1. -/
instance instDecidableSatisfiesProp1 (q : QTree σ) (k : ℕ) :
    Decidable (q.SatisfiesProp1 k) := by
  unfold SatisfiesProp1
  infer_instance

/-- Computable decidability of Property 2. -/
instance instDecidableSatisfiesProp2 (q : QTree σ) (k : ℕ) :
    Decidable (q.SatisfiesProp2 k) := by
  unfold SatisfiesProp2
  infer_instance

/-- Computable decidability of `IsQDigest`. -/
instance instDecidableIsQDigest (q : QTree σ) (k : ℕ) :
    Decidable (q.IsQDigest k) := by
  unfold IsQDigest
  infer_instance

/-- Equivalent formulation of Property 1 over all internal nodes `1 ≤ b < σ` (since empty
nodes have count `0 ≤ ⌊n / k⌋`). -/
theorem satisfiesProp1_iff_forall_internal (q : QTree σ) (k : ℕ) :
    q.SatisfiesProp1 k ↔ ∀ b, IsInternal σ b → q.count b ≤ q.totalCount / k := by
  constructor
  · intro h b hb
    by_cases hpos : 0 < q.count b
    · exact h b ((q.mem_buckets_iff).mpr hpos) hb.2
    · have h0 : q.count b = 0 := by omega
      rw [h0]
      exact Nat.zero_le _
  · intro h b hb hlt
    exact h b ⟨(q.isNode_of_mem_buckets hb).1, hlt⟩

/-- Equivalent formulation of Property 2 in terms of internal nodes: whenever a child of an
internal node `b` is a non-empty bucket, `Δ_b > ⌊n / k⌋`. -/
theorem satisfiesProp2_iff_forall_internal (q : QTree σ) (k : ℕ) :
    q.SatisfiesProp2 k ↔
      ∀ b, IsInternal σ b →
        (0 < q.count (leftChild b) ∨ 0 < q.count (rightChild b)) →
          q.totalCount / k < q.delta b := by
  constructor
  · intro h b hb hch
    rcases hch with hL | hR
    · rw [← q.nabla_leftChild hb.1]
      exact h (leftChild b) ((q.mem_buckets_iff).mpr hL)
        (by simp only [leftChild]; have := hb.1; omega)
    · rw [← q.nabla_rightChild hb.1]
      exact h (rightChild b) ((q.mem_buckets_iff).mpr hR)
        (by simp only [rightChild]; have := hb.1; omega)
  · intro h b hb hne
    have hnode := q.isNode_of_mem_buckets hb
    have hb2 : 2 ≤ b := by have := hnode.1; omega
    have hpar := isInternal_parent hnode hne
    rw [q.nabla_eq_delta_parent hb2]
    refine h (parent b) hpar ?_
    have hpos := (q.mem_buckets_iff).mp hb
    rcases eq_leftChild_or_rightChild b with hEq | hEq
    · left; rwa [← hEq]
    · right; rwa [← hEq]

/-- Pointwise sum `Q₁ + Q₂` of two q-digest trees with the same domain size `σ`
(`Definition 3`, `def:qsum`). -/
@[expose] def add (q₁ q₂ : QTree σ) : QTree σ where
  count i := q₁.count i + q₂.count i
  support_subset i hi := by
    by_cases h1 : q₁.count i ≠ 0
    · exact q₁.support_subset i h1
    · push Not at h1
      have h2 : q₂.count i ≠ 0 := by omega
      exact q₂.support_subset i h2

/-- Pointwise count formula for `QTree.add`. -/
@[simp] theorem count_add (q₁ q₂ : QTree σ) (i : ℕ) :
    (q₁.add q₂).count i = q₁.count i + q₂.count i := rfl

/-- The buckets of `Q₁ + Q₂` are the union of the buckets of `Q₁` and `Q₂`. -/
theorem buckets_add (q₁ q₂ : QTree σ) :
    (q₁.add q₂).buckets = q₁.buckets ∪ q₂.buckets := by
  ext i
  simp only [mem_buckets_iff, Finset.mem_union, count_add]
  omega

/-- The number of buckets of `Q₁ + Q₂` is at most `|Q₁| + |Q₂|`. -/
theorem size_add_le (q₁ q₂ : QTree σ) :
    (q₁.add q₂).size ≤ q₁.size + q₂.size := by
  simp only [size, buckets_add]
  exact Finset.card_union_le _ _

/-- Total count additivity (`sec:background`, L250): `n_{Q₁ + Q₂} = n_{Q₁} + n_{Q₂}`. -/
theorem totalCount_add (q₁ q₂ : QTree σ) :
    (q₁.add q₂).totalCount = q₁.totalCount + q₂.totalCount := by
  simp only [totalCount, count_add, Finset.sum_add_distrib]

/-- Property 1 is preserved under q-digest sum (`sec:background`, L252–259). -/
theorem satisfiesProp1_add {q₁ q₂ : QTree σ} {k : ℕ}
    (h₁ : q₁.SatisfiesProp1 k) (h₂ : q₂.SatisfiesProp1 k) :
    (q₁.add q₂).SatisfiesProp1 k := by
  rw [satisfiesProp1_iff_forall_internal] at h₁ h₂ ⊢
  intro b hb
  rw [count_add, totalCount_add]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1b := h₁ b hb; have h2b := h₂ b hb
    simp only [Nat.div_zero] at h1b h2b ⊢
    omega
  · calc q₁.count b + q₂.count b
        ≤ q₁.totalCount / k + q₂.totalCount / k := Nat.add_le_add (h₁ b hb) (h₂ b hb)
      _ ≤ (q₁.totalCount + q₂.totalCount) / k := by
          rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
          exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

/-- Local compression step merging the two children `2b` and `2b + 1` of an internal node `b`
into `b`. Leaves `q` unchanged if `b` is not an internal node. -/
@[expose] def mergeAt (q : QTree σ) (b : ℕ) : QTree σ where
  count i :=
    if 1 ≤ b ∧ b < σ then
      if i = b then q.delta b
      else if i = leftChild b ∨ i = rightChild b then 0
      else q.count i
    else
      q.count i
  support_subset i hi := by
    split_ifs at hi with hb hEq hCh
    · subst hEq
      exact ⟨hb.1, by omega⟩
    · exact absurd rfl hi
    · exact q.support_subset i hi
    · exact q.support_subset i hi

/-- `mergeAt` at a non-internal node is a no-op. -/
theorem mergeAt_of_not_isInternal (q : QTree σ) {b : ℕ} (hb : ¬ IsInternal σ b) :
    q.mergeAt b = q := by
  ext i
  simp only [mergeAt, IsInternal] at hb ⊢
  simp [hb]

/-- Count at `b` after `mergeAt q b` for an internal node `b`. -/
theorem count_mergeAt_self (q : QTree σ) {b : ℕ} (hb : IsInternal σ b) :
    (q.mergeAt b).count b = q.delta b := by
  simp only [mergeAt, IsInternal] at hb ⊢
  simp [hb]

/-- Count at the left child `2b` after `mergeAt q b` is `0`. -/
theorem count_mergeAt_leftChild (q : QTree σ) {b : ℕ} (hb : IsInternal σ b) :
    (q.mergeAt b).count (leftChild b) = 0 := by
  simp only [mergeAt, IsInternal, leftChild] at hb ⊢
  have hne : 2 * b ≠ b := by omega
  simp [hb, hne]

/-- Count at the right child `2b + 1` after `mergeAt q b` is `0`. -/
theorem count_mergeAt_rightChild (q : QTree σ) {b : ℕ} (hb : IsInternal σ b) :
    (q.mergeAt b).count (rightChild b) = 0 := by
  simp only [mergeAt, IsInternal, rightChild, leftChild] at hb ⊢
  have hne : 2 * b + 1 ≠ b := by omega
  simp [hb, hne]

/-- `mergeAt q b` leaves the count of every node outside `{b, 2b, 2b + 1}` unchanged. -/
theorem count_mergeAt_other (q : QTree σ) {b i : ℕ}
    (hb : i ≠ b) (hL : i ≠ leftChild b) (hR : i ≠ rightChild b) :
    (q.mergeAt b).count i = q.count i := by
  simp only [mergeAt]
  split_ifs <;> simp_all

/-- `mergeAt q b` only modifies nodes in the subtree rooted at `b`. -/
theorem count_mergeAt_of_not_inSubtree (q : QTree σ) {b i : ℕ} (hb : IsInternal σ b)
    (hi : ¬ InSubtree σ b i) : (q.mergeAt b).count i = q.count i := by
  have hbnode : IsNode σ b := ⟨hb.1, by rcases hb with ⟨h1, h2⟩; omega⟩
  apply count_mergeAt_other
  · intro h; subst h; exact hi (inSubtree_self hbnode)
  · intro h; subst h
    exact hi ((inSubtree_iff_eq_or_children hbnode).mpr
      (Or.inr (Or.inl (inSubtree_self (isNode_leftChild hb)))))
  · intro h; subst h
    exact hi ((inSubtree_iff_eq_or_children hbnode).mpr
      (Or.inr (Or.inr (inSubtree_self (isNode_rightChild hb)))))

/-- Merging children into their parent preserves the total count `n`. -/
theorem totalCount_mergeAt (q : QTree σ) (b : ℕ) : (q.mergeAt b).totalCount = q.totalCount := by
  by_cases hb : IsInternal σ b
  · have hmem_b : b ∈ Finset.Icc 1 (2 * σ - 1) :=
      Finset.mem_Icc.mpr ⟨hb.1, by rcases hb with ⟨h1, h2⟩; omega⟩
    have hmem_L : leftChild b ∈ Finset.Icc 1 (2 * σ - 1) :=
      Finset.mem_Icc.mpr (isNode_leftChild hb)
    have hmem_R : rightChild b ∈ Finset.Icc 1 (2 * σ - 1) :=
      Finset.mem_Icc.mpr (isNode_rightChild hb)
    have hne_bL : b ≠ leftChild b := by simp only [leftChild]; have := hb.1; omega
    have hne_bR : b ≠ rightChild b := by simp only [rightChild]; have := hb.1; omega
    have hne_LR : leftChild b ≠ rightChild b := by simp only [leftChild, rightChild]; omega
    let S : Finset ℕ := {b, leftChild b, rightChild b}
    have hSsub : S ⊆ Finset.Icc 1 (2 * σ - 1) := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsplit (t : QTree σ) :
        t.totalCount = (∑ i ∈ S, t.count i) + ∑ i ∈ Finset.Icc 1 (2 * σ - 1) \ S, t.count i :=
      (Finset.sum_sdiff hSsub).symm.trans (add_comm _ _)
    rw [hsplit (q.mergeAt b), hsplit q]
    have hrest :
        ∑ i ∈ Finset.Icc 1 (2 * σ - 1) \ S, (q.mergeAt b).count i =
          ∑ i ∈ Finset.Icc 1 (2 * σ - 1) \ S, q.count i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hiS
      exact count_mergeAt_other q hiS.1 hiS.2.1 hiS.2.2
    rw [hrest]
    congr 1
    have hnot1 : b ∉ ({leftChild b, rightChild b} : Finset ℕ) := by simp [hne_bL, hne_bR]
    have hnot2 : leftChild b ∉ ({rightChild b} : Finset ℕ) := by simp [hne_LR]
    change ∑ i ∈ insert b (insert (leftChild b) {rightChild b}), (q.mergeAt b).count i =
      ∑ i ∈ insert b (insert (leftChild b) {rightChild b}), q.count i
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
      Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
      count_mergeAt_self q hb, count_mergeAt_leftChild q hb, count_mergeAt_rightChild q hb, delta]
    omega
  · rw [mergeAt_of_not_isInternal q hb]

/-- If `q` satisfies an upper bound `lim` on all internal nodes and `q.delta b ≤ lim`, then
`q.mergeAt b` preserves the bound `lim` on all internal nodes. -/
theorem count_le_of_mergeAt {q : QTree σ} {lim b : ℕ}
    (h1 : ∀ i, IsInternal σ i → q.count i ≤ lim) (hδ : q.delta b ≤ lim) :
    ∀ i, IsInternal σ i → (q.mergeAt b).count i ≤ lim := by
  intro i hi
  by_cases hb : IsInternal σ b
  · by_cases hEq : i = b
    · subst hEq; rwa [count_mergeAt_self q hb]
    · by_cases hL : i = leftChild b
      · subst hL; rw [count_mergeAt_leftChild q hb]; exact Nat.zero_le _
      · by_cases hR : i = rightChild b
        · subst hR; rw [count_mergeAt_rightChild q hb]; exact Nat.zero_le _
        · rw [count_mergeAt_other q hEq hL hR]; exact h1 i hi
  · rw [mergeAt_of_not_isInternal q hb]
    exact h1 i hi

/-- Predicate stating that all nonzero counts lie at the leaves (an initial frequency
distribution over `[1, σ]`). -/
@[expose] def IsLeafOnly (q : QTree σ) : Prop :=
  ∀ i, i < σ → q.count i = 0

/-- The **Construction Invariant** (`Theorem 1`, `eq:constructionInvariant`):
no bucket in `Q` has its left or right child in `Q`. -/
@[expose] def ConstructionInvariant (q : QTree σ) : Prop :=
  ∀ b ∈ q.buckets, leftChild b ∉ q.buckets ∧ rightChild b ∉ q.buckets

/-- Computable decidability of `ConstructionInvariant`. -/
instance instDecidableConstructionInvariant (q : QTree σ) :
    Decidable q.ConstructionInvariant := by
  unfold ConstructionInvariant
  infer_instance

/-- **Corollary 1** (`cor:constructionInvariantCorollary`, L292–297):
if the construction invariant holds for `Q`, then no bucket `b ∈ Q` has its parent in `Q`. -/
theorem constructionInvariant_parent_not_mem {q : QTree σ}
    (hinv : q.ConstructionInvariant) {b : ℕ} (hb : b ∈ q.buckets) :
    parent b ∉ q.buckets := by
  intro hpar
  have hnode := q.isNode_of_mem_buckets hb
  by_cases h1 : b = 1
  · subst h1
    have h0 : parent 1 = 0 := rfl
    rw [h0, mem_buckets_iff, count_zero] at hpar
    omega
  · have hchildren := hinv (parent b) hpar
    rcases eq_leftChild_or_rightChild b with hEq | hEq
    · exact hchildren.1 (hEq ▸ hb)
    · exact hchildren.2 (hEq ▸ hb)

/-- Every bucket's sibling and parent in `QTree.nabla` has count zero at the parent under the
construction invariant. -/
theorem count_parent_eq_zero_of_constructionInvariant {q : QTree σ}
    (hinv : q.ConstructionInvariant) {b : ℕ} (hb : b ∈ q.buckets) :
    q.count (parent b) = 0 := by
  have hnot := constructionInvariant_parent_not_mem hinv hb
  rw [mem_buckets_iff] at hnot
  omega

/-- Non-degenerate inhabitation witness for `QTree.IsQDigest` and `ConstructionInvariant`:
a 4-bucket q-digest on domain `σ = 4` (`k = 3, n = 11, ⌊n/k⌋ = 3`) with leaf buckets
`(4, 3), (5, 3), (6, 2), (7, 3)`. -/
theorem qdigest_nonempty_witness :
    ∃ (q : QTree 4), q.IsQDigest 3 ∧ q.ConstructionInvariant ∧ q.size = 4 ∧ q.totalCount = 11 := by
  let q : QTree 4 := ofList 4 [(4, 3), (5, 3), (6, 2), (7, 3)]
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b hb hlt
    have hpos := (q.mem_buckets_iff).mp hb
    have hnode := q.isNode_of_mem_buckets hb
    have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by have := hnode.1; omega
    rcases hb_cases with rfl | rfl | rfl <;> simp [q, ofList] at hpos
  · intro b hb hne
    have hpos := (q.mem_buckets_iff).mp hb
    have hnode := q.isNode_of_mem_buckets hb
    have htot : q.totalCount = 11 := by
      simp only [totalCount, q, ofList]
      decide
    rw [htot]
    have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
      rcases hnode with ⟨h1, h2⟩; omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [q, ofList] at hpos
    · simp [q, ofList] at hpos
    · simp only [nabla, parent, sibling, q, ofList]; decide
    · simp only [nabla, parent, sibling, q, ofList]; decide
    · simp only [nabla, parent, sibling, q, ofList]; decide
    · simp only [nabla, parent, sibling, q, ofList]; decide
  · intro b hb
    have hpos := (q.mem_buckets_iff).mp hb
    have hnode := q.isNode_of_mem_buckets hb
    have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
      rcases hnode with ⟨h1, h2⟩; omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [q, ofList] at hpos
    · simp [q, ofList] at hpos
    · simp [q, ofList] at hpos
    · constructor <;> simp [mem_buckets_iff, leftChild, rightChild, q, ofList]
    · constructor <;> simp [mem_buckets_iff, leftChild, rightChild, q, ofList]
    · constructor <;> simp [mem_buckets_iff, leftChild, rightChild, q, ofList]
    · constructor <;> simp [mem_buckets_iff, leftChild, rightChild, q, ofList]
  · simp only [size, buckets, q, ofList]; decide
  · simp only [totalCount, q, ofList]; decide

end QTree

end Papers.arxiv_2401_10118
