module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalosh B. Ekhad and Doron Zeilberger, "Exploring Werner Krandick's Binary Tree Jump Statistics",
arXiv:2407.12218 (v2), https://arxiv.org/abs/2407.12218. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2407_12218/README.md.
-/

public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Tree Jump Statistics and Moment Operators

This module defines Werner Krandick's planar binary tree traversal statistics and their finite-size
moment operators over the Catalan sets `BinaryTree.treesOfNumNodesEq n` under standard Lean axioms,
establishing the foundational combinatorial identities and symmetry laws from Shalosh B. Ekhad and
Doron Zeilberger, *Exploring Werner Krandick's Binary Tree Jump Statistics* (`arXiv:2407.12218v2`).

## Main declarations

* `Papers.arxiv_2407_12218.numJumps`: depth-first search jump count $J(T)$ on `BinaryTree Unit`,
  with bridge `Papers.arxiv_2407_12218.numJumps_eq_rightLeafExcess` to
  `BinaryTree.rightLeafExcess`, mirror duality
  `Papers.arxiv_2407_12218.numJumps_add_numJumps_mirror`, and upper bound
  `Papers.arxiv_2407_12218.numJumps_le_pred_numNodes`.
* `Papers.arxiv_2407_12218.rightLeafDepth`: rightmost-leaf depth $D(T)$ on `BinaryTree Unit`,
  together with `Papers.arxiv_2407_12218.rightLeafDepth_pos_iff_ne_nil`,
  `Papers.arxiv_2407_12218.rightLeafDepth_eq_zero_iff`, and
  `Papers.arxiv_2407_12218.rightLeafDepth_le_numNodes`.
* `Papers.arxiv_2407_12218.sumJumpDist`: sum of jump distances $JD(T)$ on `BinaryTree Unit`,
  satisfying Krandick's identity `Papers.arxiv_2407_12218.sumJumpDist_add_rightLeafDepth`
  ($JD(T) + D(T) = V(T)$) and
  `Papers.arxiv_2407_12218.sumJumpDist_eq_numNodes_sub_rightLeafDepth`.
* Catalan enumeration formulas and recurrences:
  `Papers.arxiv_2407_12218.catalan_pos`, `Papers.arxiv_2407_12218.catalan_ne_zero`,
  `Papers.arxiv_2407_12218.catalan_cast_pos`, `Papers.arxiv_2407_12218.catalan_cast_ne_zero`,
  `Papers.arxiv_2407_12218.treesOfNumNodesEq_nonempty`,
  `Papers.arxiv_2407_12218.card_treesOfNumNodesEq_pos`,
  `Papers.arxiv_2407_12218.catalan_mul_factorial_mul_succ_factorial`,
  `Papers.arxiv_2407_12218.factorial_mul_succ_factorial_cast_ne_zero`,
  `Papers.arxiv_2407_12218.catalan_cast_eq_factorial_div`,
  `Papers.arxiv_2407_12218.succ_succ_mul_catalan_succ`,
  `Papers.arxiv_2407_12218.succ_succ_mul_catalan_succ_cast`, and recursive sum decomposition
  `Papers.arxiv_2407_12218.sum_treesOfNumNodesEq_succ`.
* Power sums, binomial sums, moments, variance, standard deviation, and scaled central moments:
  `Papers.arxiv_2407_12218.statPowerSum`, `Papers.arxiv_2407_12218.statBinomSum`,
  `Papers.arxiv_2407_12218.succ_mul_choose_succ_cast`,
  `Papers.arxiv_2407_12218.choose_mul_factorial_cast`,
  `Papers.arxiv_2407_12218.choose_cast_eq_prod_div_factorial`,
  `Papers.arxiv_2407_12218.rawMoment`, `Papers.arxiv_2407_12218.binomMoment`,
  `Papers.arxiv_2407_12218.expectation`, `Papers.arxiv_2407_12218.centralMoment`,
  `Papers.arxiv_2407_12218.centralMoment_eq_sum_rawMoment`,
  `Papers.arxiv_2407_12218.variance`,
  `Papers.arxiv_2407_12218.variance_eq_rawMoment_two_sub_sq`,
  `Papers.arxiv_2407_12218.variance_nonneg`, `Papers.arxiv_2407_12218.stdDev`,
  `Papers.arxiv_2407_12218.scaledCentralMoment`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_even`,
  `Papers.arxiv_2407_12218.skewness`, and `Papers.arxiv_2407_12218.kurtosis`.
* Affine reflection laws linking $JD$ and $D$:
  `Papers.arxiv_2407_12218.expectation_sumJumpDist_add_rightLeafDepth`,
  `Papers.arxiv_2407_12218.centralMoment_sumJumpDist_eq_neg_pow_rightLeafDepth`,
  `Papers.arxiv_2407_12218.variance_sumJumpDist_eq_rightLeafDepth`,
  `Papers.arxiv_2407_12218.stdDev_sumJumpDist_eq_rightLeafDepth`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_eq_neg_rightLeafDepth`, and
  `Papers.arxiv_2407_12218.kurtosis_sumJumpDist_eq_rightLeafDepth`.
* Mirror symmetry consequences for $J(T)$ on non-empty trees ($n \ge 1$):
  `Papers.arxiv_2407_12218.sum_treesOfNumNodesEq_mirror`,
  `Papers.arxiv_2407_12218.statPowerSum_one_numJumps`,
  `Papers.arxiv_2407_12218.expectation_numJumps`,
  `Papers.arxiv_2407_12218.centralMoment_numJumps_odd_eq_zero`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_numJumps_odd_eq_zero`, and
  `Papers.arxiv_2407_12218.skewness_numJumps_eq_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.12218v2`):
* Definitions of $V(T)$, $J(T)$, $D(T)$, $JD(T)$, and Krandick's identity $JD(T) + D(T) = V(T)$
  (lines 65–115).
* Factorial formula $b_n = \frac{(2n)!}{n!(n+1)!}$ for Catalan numbers (lines 135–140).
* Definitions of raw moments $j_n^{(r)} / b_n$, central moments, variance, skewness, kurtosis,
  and higher scaled central moments, together with the expectation $(n - 1) / 2$ and vanishing of
  odd central and scaled central moments of $J(T)$ for $n \ge 1$ (lines 234–257, 274–278).

Formalization note on non-degeneracy bounds: following Krandick [K, Theorem 11], the formula
$(n - 1) / 2$ in `expectation_numJumps` and the odd-moment symmetry theorems carry the explicit
non-degeneracy hypothesis `1 ≤ n` alongside `expectation_numJumps_zero` at `n = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2407_12218

open Finset
open scoped BinaryTree

/-! ### Recursive tree jump statistics and Krandick's identity -/

/-- The number of jumps `J(T)` encountered during depth-first search traversal of a planar binary
tree `T`. It equals `0` on the empty leaf tree `.nil`, and on `l △ r` it equals `numJumps r` when
`l = .nil` and `numJumps l + numJumps r + 1` when `l ≠ .nil`. -/
def numJumps : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => if l = .nil then numJumps r else numJumps l + numJumps r + 1

/-- Unfolding equation for `numJumps` by cases on a planar binary tree. -/
theorem numJumps_def (T : BinaryTree Unit) :
    numJumps T = match T with
      | .nil => 0
      | .node _ l r => if l = .nil then numJumps r else numJumps l + numJumps r + 1 := by
  cases T <;> rfl

@[simp, grind =]
theorem numJumps_nil : numJumps .nil = 0 := rfl

/-- Recursive formula for `numJumps` on an internal node `l △ r`. -/
theorem numJumps_node (l r : BinaryTree Unit) :
    numJumps (l △ r) = if l = .nil then numJumps r else numJumps l + numJumps r + 1 := rfl

@[simp, grind =]
theorem numJumps_nil_node (r : BinaryTree Unit) : numJumps (.nil △ r) = numJumps r := rfl

/-- When the left subtree `l` is non-empty, grafting `l △ r` adds one jump to
`numJumps l + numJumps r`. -/
theorem numJumps_node_of_ne_nil {l r : BinaryTree Unit} (hl : l ≠ .nil) :
    numJumps (l △ r) = numJumps l + numJumps r + 1 := by
  simp [numJumps_node, hl]

@[simp, grind =]
theorem numJumps_corolla : numJumps BinaryTree.corolla = 0 := by
  rw [BinaryTree.corolla_def, numJumps_nil_node, numJumps_nil]

/-- The depth-first jump count `numJumps T` coincides for every planar binary tree `T` with the
right-leaf excess `T.rightLeafExcess`. -/
theorem numJumps_eq_rightLeafExcess (T : BinaryTree Unit) :
    numJumps T = T.rightLeafExcess := by
  induction T using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr =>
    cases l using BinaryTree.unitRecOn with
    | base =>
      rw [numJumps_nil_node, BinaryTree.rightLeafExcess_nil_node, ihr]
    | ind ll lr =>
      have hl : ll △ lr ≠ .nil := by simp
      rw [numJumps_node_of_ne_nil hl]
      cases r using BinaryTree.unitRecOn with
      | base =>
        rw [numJumps_nil, add_zero, BinaryTree.rightLeafExcess_node_nil hl, ihl]
      | ind rl rr =>
        have hr : rl △ rr ≠ .nil := by simp
        rw [BinaryTree.rightLeafExcess_node_of_ne_nil hl hr, ihl, ihr]

@[simp, grind =]
theorem numJumps_leftComb (n : ℕ) : numJumps (BinaryTree.leftComb n) = n - 1 := by
  rw [numJumps_eq_rightLeafExcess, BinaryTree.rightLeafExcess_leftComb]

@[simp, grind =]
theorem numJumps_rightComb (n : ℕ) : numJumps (BinaryTree.rightComb n) = 0 := by
  rw [numJumps_eq_rightLeafExcess, BinaryTree.rightLeafExcess_rightComb]

/-- Mirror duality for depth-first jumps: for every non-empty planar binary tree `T ≠ .nil`,
`numJumps T + numJumps T.mirror` equals `T.numNodes - 1`. -/
theorem numJumps_add_numJumps_mirror {T : BinaryTree Unit} (hT : T ≠ .nil) :
    numJumps T + numJumps T.mirror = T.numNodes - 1 := by
  induction T using BinaryTree.unitRecOn with
  | base => exact absurd rfl hT
  | ind l r ihl ihr =>
    rw [BinaryTree.mirror_node]
    cases l using BinaryTree.unitRecOn with
    | base =>
      rw [BinaryTree.mirror_nil, numJumps_nil_node]
      cases r using BinaryTree.unitRecOn with
      | base => simp
      | ind rl rr =>
        have hr : rl △ rr ≠ .nil := by simp
        have hrm : (rl △ rr).mirror ≠ .nil := mt BinaryTree.mirror_eq_nil_iff.mp hr
        have hr_pos : 1 ≤ (rl △ rr).numNodes := BinaryTree.one_le_numNodes_iff_ne_nil.mpr hr
        have hihr := ihr hr
        rw [numJumps_node_of_ne_nil hrm, numJumps_nil]
        simp only [BinaryTree.numNodes] at hr_pos hihr ⊢
        omega
    | ind ll lr =>
      have hl : ll △ lr ≠ .nil := by simp
      have hl_pos : 1 ≤ (ll △ lr).numNodes := BinaryTree.one_le_numNodes_iff_ne_nil.mpr hl
      have hihl := ihl hl
      rw [numJumps_node_of_ne_nil hl]
      cases r using BinaryTree.unitRecOn with
      | base =>
        rw [BinaryTree.mirror_nil, numJumps_nil, numJumps_nil_node]
        simp only [BinaryTree.numNodes] at hl_pos hihl ⊢
        omega
      | ind rl rr =>
        have hr : rl △ rr ≠ .nil := by simp
        have hrm : (rl △ rr).mirror ≠ .nil := mt BinaryTree.mirror_eq_nil_iff.mp hr
        have hr_pos : 1 ≤ (rl △ rr).numNodes := BinaryTree.one_le_numNodes_iff_ne_nil.mpr hr
        have hihr := ihr hr
        rw [numJumps_node_of_ne_nil hrm]
        simp only [BinaryTree.numNodes] at hl_pos hr_pos hihl hihr ⊢
        omega

/-- For any non-empty planar binary tree `T ≠ .nil`, `numJumps T` is at most `T.numNodes - 1`. -/
theorem numJumps_le_pred_numNodes {T : BinaryTree Unit} (hT : T ≠ .nil) :
    numJumps T ≤ T.numNodes - 1 := by
  have h := numJumps_add_numJumps_mirror hT
  omega

/-- The depth `D(T)` of the rightmost leaf of a planar binary tree `T`, defined recursively by
`rightLeafDepth .nil = 0` and `rightLeafDepth (l △ r) = 1 + rightLeafDepth r`. -/
def rightLeafDepth : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ _ r => 1 + rightLeafDepth r

/-- Unfolding equation for `rightLeafDepth` by cases on a planar binary tree. -/
theorem rightLeafDepth_def (T : BinaryTree Unit) :
    rightLeafDepth T = match T with
      | .nil => 0
      | .node _ _ r => 1 + rightLeafDepth r := by
  cases T <;> rfl

@[simp, grind =]
theorem rightLeafDepth_nil : rightLeafDepth .nil = 0 := rfl

@[simp, grind =]
theorem rightLeafDepth_node (l r : BinaryTree Unit) :
    rightLeafDepth (l △ r) = 1 + rightLeafDepth r := rfl

@[simp, grind =]
theorem rightLeafDepth_corolla : rightLeafDepth BinaryTree.corolla = 1 := by
  rw [BinaryTree.corolla_def, rightLeafDepth_node, rightLeafDepth_nil]

@[simp, grind =]
theorem rightLeafDepth_eq_zero_iff {T : BinaryTree Unit} :
    rightLeafDepth T = 0 ↔ T = .nil := by
  cases T using BinaryTree.unitRecOn <;> simp

@[simp, grind =]
theorem rightLeafDepth_pos_iff_ne_nil {T : BinaryTree Unit} :
    0 < rightLeafDepth T ↔ T ≠ .nil := by
  rw [Nat.pos_iff_ne_zero, ne_eq, rightLeafDepth_eq_zero_iff]

/-- The depth of the rightmost leaf never exceeds the number of internal vertices. -/
theorem rightLeafDepth_le_numNodes (T : BinaryTree Unit) :
    rightLeafDepth T ≤ T.numNodes := by
  induction T using BinaryTree.unitRecOn with
  | base => simp
  | ind l r _ ihr =>
    simp only [rightLeafDepth_node, BinaryTree.numNodes]
    omega

@[simp, grind =]
theorem rightLeafDepth_rightComb (n : ℕ) :
    rightLeafDepth (BinaryTree.rightComb n) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [BinaryTree.rightComb_succ, rightLeafDepth_node, ih]
    omega

/-- Every non-empty left comb `BinaryTree.leftComb (n + 1)` has rightmost-leaf depth `1`. -/
@[grind =]
theorem rightLeafDepth_leftComb_succ (n : ℕ) :
    rightLeafDepth (BinaryTree.leftComb (n + 1)) = 1 := by
  simp

/-- The sum of jump distances `JD(T)` of a planar binary tree `T`, defined recursively by
`sumJumpDist .nil = 0` and `sumJumpDist (l △ r) = sumJumpDist l + sumJumpDist r + rightLeafDepth l`.
-/
def sumJumpDist : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => sumJumpDist l + sumJumpDist r + rightLeafDepth l

/-- Unfolding equation for `sumJumpDist` by cases on a planar binary tree. -/
theorem sumJumpDist_def (T : BinaryTree Unit) :
    sumJumpDist T = match T with
      | .nil => 0
      | .node _ l r => sumJumpDist l + sumJumpDist r + rightLeafDepth l := by
  cases T <;> rfl

@[simp, grind =]
theorem sumJumpDist_nil : sumJumpDist .nil = 0 := rfl

@[simp, grind =]
theorem sumJumpDist_node (l r : BinaryTree Unit) :
    sumJumpDist (l △ r) = sumJumpDist l + sumJumpDist r + rightLeafDepth l := rfl

/-- When the left subtree is `.nil`, grafting `.nil △ r` preserves `sumJumpDist`. -/
@[grind =]
theorem sumJumpDist_nil_node (r : BinaryTree Unit) :
    sumJumpDist (.nil △ r) = sumJumpDist r := by
  simp

@[simp, grind =]
theorem sumJumpDist_corolla : sumJumpDist BinaryTree.corolla = 0 := by
  rw [BinaryTree.corolla_def]
  simp

/-- Krandick's identity: for every planar binary tree `T`, the sum of jump distances plus the depth
of the rightmost leaf equals the number of internal vertices `T.numNodes`. -/
theorem sumJumpDist_add_rightLeafDepth (T : BinaryTree Unit) :
    sumJumpDist T + rightLeafDepth T = T.numNodes := by
  induction T using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr =>
    simp only [sumJumpDist_node, rightLeafDepth_node, BinaryTree.numNodes]
    omega

/-- Expresses `sumJumpDist T` as `T.numNodes - rightLeafDepth T`. -/
theorem sumJumpDist_eq_numNodes_sub_rightLeafDepth (T : BinaryTree Unit) :
    sumJumpDist T = T.numNodes - rightLeafDepth T := by
  have h := sumJumpDist_add_rightLeafDepth T
  omega

@[simp, grind =]
theorem sumJumpDist_rightComb (n : ℕ) :
    sumJumpDist (BinaryTree.rightComb n) = 0 := by
  rw [sumJumpDist_eq_numNodes_sub_rightLeafDepth, BinaryTree.numNodes_rightComb,
    rightLeafDepth_rightComb, Nat.sub_self]

@[simp, grind =]
theorem sumJumpDist_leftComb (n : ℕ) :
    sumJumpDist (BinaryTree.leftComb n) = n - 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sumJumpDist_eq_numNodes_sub_rightLeafDepth, BinaryTree.numNodes_leftComb,
      rightLeafDepth_leftComb_succ, Nat.add_sub_cancel]

/-! ### Catalan enumeration, factorial formula, recurrence, and tree decompositions -/

/-- Every Catalan number `catalan n` is strictly positive. -/
theorem catalan_pos (n : ℕ) : 0 < catalan n := by
  have hcb : 0 < n.centralBinom := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom n] at hcb
  exact Nat.pos_of_mul_pos_left hcb

/-- Every Catalan number `catalan n` is nonzero. -/
theorem catalan_ne_zero (n : ℕ) : catalan n ≠ 0 :=
  (catalan_pos n).ne'

/-- Every Catalan number `catalan n` is strictly positive in `ℚ`. -/
theorem catalan_cast_pos (n : ℕ) : 0 < (catalan n : ℚ) :=
  Nat.cast_pos.mpr (catalan_pos n)

/-- Every Catalan number `catalan n` is nonzero in `ℚ`. -/
theorem catalan_cast_ne_zero (n : ℕ) : (catalan n : ℚ) ≠ 0 :=
  (catalan_cast_pos n).ne'

/-- For every `n : ℕ`, the finite set `BinaryTree.treesOfNumNodesEq n` of planar binary trees with
`n` internal vertices is nonempty (witnessed by `BinaryTree.leftComb n`). -/
theorem treesOfNumNodesEq_nonempty (n : ℕ) :
    (BinaryTree.treesOfNumNodesEq n).Nonempty :=
  ⟨BinaryTree.leftComb n, BinaryTree.mem_treesOfNumNodesEq.mpr (BinaryTree.numNodes_leftComb n)⟩

/-- The cardinality of `BinaryTree.treesOfNumNodesEq n` is strictly positive for every `n : ℕ`. -/
theorem card_treesOfNumNodesEq_pos (n : ℕ) :
    0 < #(BinaryTree.treesOfNumNodesEq n) := by
  rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  exact catalan_pos n

/-- Multiplicative factorial identity `catalan n * n! * (n + 1)! = (2 * n)!`. -/
theorem catalan_mul_factorial_mul_succ_factorial (n : ℕ) :
    catalan n * n.factorial * (n + 1).factorial = (2 * n).factorial := by
  have hle : n ≤ 2 * n := by omega
  have hsub : 2 * n - n = n := by omega
  have hbinom := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hbinom
  calc
    catalan n * n.factorial * (n + 1).factorial
      = ((n + 1) * catalan n) * n.factorial * n.factorial := by
          rw [Nat.factorial_succ]
          ring
    _ = (2 * n).choose n * n.factorial * n.factorial := by
          rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    _ = (2 * n).factorial := hbinom

/-- The denominator `n! * (n + 1)!` of the Catalan factorial formula is nonzero in `ℚ`. -/
theorem factorial_mul_succ_factorial_cast_ne_zero (n : ℕ) :
    (n.factorial : ℚ) * ((n + 1).factorial : ℚ) ≠ 0 := by
  have h1 : 0 < n.factorial := Nat.factorial_pos n
  have h2 : 0 < (n + 1).factorial := Nat.factorial_pos (n + 1)
  positivity

/-- Explicit factorial formula `(catalan n : ℚ) = (2 * n)! / (n! * (n + 1)!)`. -/
theorem catalan_cast_eq_factorial_div (n : ℕ) :
    (catalan n : ℚ) = ((2 * n).factorial : ℚ) / ((n.factorial : ℚ) * ((n + 1).factorial : ℚ)) := by
  rw [eq_div_iff (factorial_mul_succ_factorial_cast_ne_zero n)]
  have h := catalan_mul_factorial_mul_succ_factorial n
  calc
    (catalan n : ℚ) * ((n.factorial : ℚ) * ((n + 1).factorial : ℚ))
      = ((catalan n * n.factorial * (n + 1).factorial : ℕ) : ℚ) := by push_cast; ring
    _ = ((2 * n).factorial : ℚ) := by rw [h]

/-- First-order Catalan recurrence `(n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n`. -/
theorem succ_succ_mul_catalan_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  apply Nat.mul_left_cancel (Nat.succ_pos n)
  calc
    (n + 1) * ((n + 2) * catalan (n + 1))
      = (n + 1) * (n + 1).centralBinom := by rw [succ_mul_catalan_eq_centralBinom (n + 1)]
    _ = 2 * (2 * n + 1) * n.centralBinom := Nat.succ_mul_centralBinom_succ n
    _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [succ_mul_catalan_eq_centralBinom n]
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by ring

/-- Rational cast form of the first-order Catalan recurrence
`((n : ℚ) + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n`. -/
theorem succ_succ_mul_catalan_succ_cast (n : ℕ) :
    ((n : ℚ) + 2) * (catalan (n + 1) : ℚ) = 2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by
  exact_mod_cast succ_succ_mul_catalan_succ n

/-- Decomposes any sum over `BinaryTree.treesOfNumNodesEq (n + 1)` into a double sum over left and
right subtrees indexed by `Finset.antidiagonal n`. -/
theorem sum_treesOfNumNodesEq_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : BinaryTree Unit → M) :
    ∑ T ∈ BinaryTree.treesOfNumNodesEq (n + 1), f T =
      ∑ ij ∈ antidiagonal n,
        ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
          ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, f (l △ r) := by
  rw [BinaryTree.treesOfNumNodesEq_succ, sum_biUnion]
  · refine sum_congr rfl fun ij _ ↦ ?_
    rw [sum_map, sum_product]
    rfl
  · intro x hx y hy hxy s hsx hsy T hT
    have hxT := hsx hT
    have hyT := hsy hT
    simp only [BinaryTree.pairwiseNode, mem_map, mem_product, BinaryTree.mem_treesOfNumNodesEq]
      at hxT hyT
    rcases hxT with ⟨⟨l₁, r₁⟩, ⟨hl₁, hr₁⟩, hTeq₁⟩
    rcases hyT with ⟨⟨l₂, r₂⟩, ⟨hl₂, hr₂⟩, hTeq₂⟩
    have hinj : l₁ △ r₁ = l₂ △ r₂ := hTeq₁.trans hTeq₂.symm
    simp only [BinaryTree.node.injEq, true_and] at hinj
    rcases hinj with ⟨rfl, rfl⟩
    exact (hxy (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))).elim

/-! ### Power sums, binomial sums, moments, variance, and scaled central moments -/

/-- The `r`-th power sum `∑_{T ∈ treesOfNumNodesEq n} stat(T)^r` of a tree statistic `stat` over
all planar binary trees with `n` internal vertices. -/
def statPowerSum (stat : BinaryTree Unit → ℕ) (r n : ℕ) : ℚ :=
  ∑ T ∈ BinaryTree.treesOfNumNodesEq n, (stat T : ℚ) ^ r

/-- Unfolding equation for `statPowerSum`. -/
theorem statPowerSum_def (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    statPowerSum stat r n = ∑ T ∈ BinaryTree.treesOfNumNodesEq n, (stat T : ℚ) ^ r := rfl

@[simp, grind =]
theorem statPowerSum_zero (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    statPowerSum stat 0 n = (catalan n : ℚ) := by
  simp [statPowerSum, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- First power sum `statPowerSum stat 1 n` as the sum of `(stat T : ℚ)` over trees of size `n`. -/
theorem statPowerSum_one (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    statPowerSum stat 1 n = ∑ T ∈ BinaryTree.treesOfNumNodesEq n, (stat T : ℚ) := by
  simp [statPowerSum]

/-- The `r`-th binomial sum `∑_{T ∈ treesOfNumNodesEq n} (stat(T).choose r)` of a tree statistic
`stat` over all planar binary trees with `n` internal vertices. -/
def statBinomSum (stat : BinaryTree Unit → ℕ) (r n : ℕ) : ℚ :=
  ∑ T ∈ BinaryTree.treesOfNumNodesEq n, (Nat.choose (stat T) r : ℚ)

/-- Unfolding equation for `statBinomSum`. -/
theorem statBinomSum_def (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    statBinomSum stat r n = ∑ T ∈ BinaryTree.treesOfNumNodesEq n, (Nat.choose (stat T) r : ℚ) :=
  rfl

@[simp, grind =]
theorem statBinomSum_zero (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    statBinomSum stat 0 n = (catalan n : ℚ) := by
  simp [statBinomSum, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

@[simp, grind =]
theorem statBinomSum_one (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    statBinomSum stat 1 n = statPowerSum stat 1 n := by
  simp [statBinomSum, statPowerSum]

/-- Absorption identity `((r : ℚ) + 1) * k.choose (r + 1) = (k - r) * k.choose r` in `ℚ`, valid
unconditionally for all `k r : ℕ` (including `k ≤ r`). -/
theorem succ_mul_choose_succ_cast (k r : ℕ) :
    ((r : ℚ) + 1) * (Nat.choose k (r + 1) : ℚ) = ((k : ℚ) - r) * (Nat.choose k r : ℚ) := by
  rcases lt_trichotomy k r with hlt | rfl | hgt
  · have h1 : Nat.choose k (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose k r = 0 := Nat.choose_eq_zero_of_lt hlt
    simp [h1, h2]
  · simp
  · have hnat : Nat.choose k (r + 1) * (r + 1) = Nat.choose k r * (k - r) :=
      Nat.choose_succ_right_eq k r
    have hle : r ≤ k := by omega
    have hcast : ((Nat.choose k (r + 1) * (r + 1) : ℕ) : ℚ) =
        ((Nat.choose k r * (k - r) : ℕ) : ℚ) := by rw [hnat]
    push_cast [hle] at hcast
    linarith

/-- Falling-factorial polynomial representation `(k.choose r : ℚ) * r! = ∏_{i < r} (k - i)` valid
for all `k r : ℕ`. -/
theorem choose_mul_factorial_cast (k r : ℕ) :
    (Nat.choose k r : ℚ) * (r.factorial : ℚ) = ∏ i ∈ range r, ((k : ℚ) - i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, ← ih, Nat.factorial_succ]
    push_cast
    calc
      (Nat.choose k (r + 1) : ℚ) * (((r : ℚ) + 1) * (r.factorial : ℚ))
        = (((r : ℚ) + 1) * (Nat.choose k (r + 1) : ℚ)) * (r.factorial : ℚ) := by ring
      _ = (((k : ℚ) - r) * (Nat.choose k r : ℚ)) * (r.factorial : ℚ) := by
          rw [succ_mul_choose_succ_cast]
      _ = (Nat.choose k r : ℚ) * (r.factorial : ℚ) * ((k : ℚ) - r) := by ring

/-- Polynomial form `(k.choose r : ℚ) = (∏_{i < r} (k - i)) / r!` valid for all `k r : ℕ`. -/
theorem choose_cast_eq_prod_div_factorial (k r : ℕ) :
    (Nat.choose k r : ℚ) = (∏ i ∈ range r, ((k : ℚ) - i)) / (r.factorial : ℚ) := by
  have hfac : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [eq_div_iff hfac]
  exact choose_mul_factorial_cast k r

/-- Converts a pointwise binomial-basis decomposition of `k^r` into the same linear combination of
`statBinomSum` values. -/
theorem statPowerSum_eq_sum_statBinomSum_of_forall (stat : BinaryTree Unit → ℕ) (r m n : ℕ)
    (c : ℕ → ℚ)
    (hc : ∀ k : ℕ, (k : ℚ) ^ r = ∑ j ∈ range m, c j * (Nat.choose k j : ℚ)) :
    statPowerSum stat r n = ∑ j ∈ range m, c j * statBinomSum stat j n := by
  simp_rw [statPowerSum_def, statBinomSum_def, hc, mul_sum]
  exact sum_comm

/-- The `r`-th raw moment `statPowerSum stat r n / #(treesOfNumNodesEq n)` of `stat` over planar
binary trees with `n` internal vertices. -/
def rawMoment (stat : BinaryTree Unit → ℕ) (r n : ℕ) : ℚ :=
  statPowerSum stat r n / (#(BinaryTree.treesOfNumNodesEq n) : ℚ)

/-- Unfolding equation for `rawMoment`. -/
theorem rawMoment_def (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    rawMoment stat r n = statPowerSum stat r n / (#(BinaryTree.treesOfNumNodesEq n) : ℚ) := rfl

/-- Expresses `rawMoment stat r n` with denominator `(catalan n : ℚ)`. -/
theorem rawMoment_eq_div_catalan (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    rawMoment stat r n = statPowerSum stat r n / (catalan n : ℚ) := by
  rw [rawMoment_def, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

@[simp, grind =]
theorem rawMoment_zero (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    rawMoment stat 0 n = 1 := by
  rw [rawMoment_eq_div_catalan, statPowerSum_zero, div_self (catalan_cast_ne_zero n)]

/-- The `r`-th binomial moment `statBinomSum stat r n / #(treesOfNumNodesEq n)` of `stat` over
planar binary trees with `n` internal vertices. -/
def binomMoment (stat : BinaryTree Unit → ℕ) (r n : ℕ) : ℚ :=
  statBinomSum stat r n / (#(BinaryTree.treesOfNumNodesEq n) : ℚ)

/-- Unfolding equation for `binomMoment`. -/
theorem binomMoment_def (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    binomMoment stat r n = statBinomSum stat r n / (#(BinaryTree.treesOfNumNodesEq n) : ℚ) := rfl

/-- Expresses `binomMoment stat r n` with denominator `(catalan n : ℚ)`. -/
theorem binomMoment_eq_div_catalan (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    binomMoment stat r n = statBinomSum stat r n / (catalan n : ℚ) := by
  rw [binomMoment_def, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

@[simp, grind =]
theorem binomMoment_zero (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    binomMoment stat 0 n = 1 := by
  rw [binomMoment_eq_div_catalan, statBinomSum_zero, div_self (catalan_cast_ne_zero n)]

@[simp, grind =]
theorem binomMoment_one (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    binomMoment stat 1 n = rawMoment stat 1 n := by
  rw [binomMoment_def, rawMoment_def, statBinomSum_one]

/-- Converts a pointwise binomial-basis decomposition of `k^r` into the corresponding linear
combination of `binomMoment` values. -/
theorem rawMoment_eq_sum_binomMoment_of_forall (stat : BinaryTree Unit → ℕ) (r m n : ℕ)
    (c : ℕ → ℚ)
    (hc : ∀ k : ℕ, (k : ℚ) ^ r = ∑ j ∈ range m, c j * (Nat.choose k j : ℚ)) :
    rawMoment stat r n = ∑ j ∈ range m, c j * binomMoment stat j n := by
  rw [rawMoment_eq_div_catalan, statPowerSum_eq_sum_statBinomSum_of_forall stat r m n c hc,
    sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_assoc, ← binomMoment_eq_div_catalan]

/-- The expectation (mean) of a tree statistic `stat` over planar binary trees with `n` internal
vertices. -/
def expectation (stat : BinaryTree Unit → ℕ) (n : ℕ) : ℚ :=
  rawMoment stat 1 n

/-- Unfolding equation for `expectation`. -/
theorem expectation_def (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    expectation stat n = rawMoment stat 1 n := rfl

/-- Expresses `expectation stat n` as `(∑_{T ∈ treesOfNumNodesEq n} stat T) / catalan n`. -/
theorem expectation_eq_sum_div_catalan (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    expectation stat n =
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n, (stat T : ℚ)) / (catalan n : ℚ) := by
  rw [expectation_def, rawMoment_eq_div_catalan, statPowerSum_one]

/-- The `r`-th central moment (moment about the mean) of a tree statistic `stat` over planar binary
trees with `n` internal vertices. -/
def centralMoment (stat : BinaryTree Unit → ℕ) (r n : ℕ) : ℚ :=
  (∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((stat T : ℚ) - expectation stat n) ^ r) /
    (#(BinaryTree.treesOfNumNodesEq n) : ℚ)

/-- Unfolding equation for `centralMoment`. -/
theorem centralMoment_def (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    centralMoment stat r n =
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((stat T : ℚ) - expectation stat n) ^ r) /
        (#(BinaryTree.treesOfNumNodesEq n) : ℚ) := rfl

/-- Expresses `centralMoment stat r n` with denominator `(catalan n : ℚ)`. -/
theorem centralMoment_eq_sum_div_catalan (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    centralMoment stat r n =
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((stat T : ℚ) - expectation stat n) ^ r) /
        (catalan n : ℚ) := by
  rw [centralMoment_def, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

@[simp, grind =]
theorem centralMoment_zero (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    centralMoment stat 0 n = 1 := by
  rw [centralMoment_eq_sum_div_catalan]
  simp [BinaryTree.treesOfNumNodesEq_card_eq_catalan, div_self (catalan_cast_ne_zero n)]

@[simp, grind =]
theorem centralMoment_one (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    centralMoment stat 1 n = 0 := by
  rw [centralMoment_eq_sum_div_catalan, expectation_eq_sum_div_catalan]
  have hc : (catalan n : ℚ) ≠ 0 := catalan_cast_ne_zero n
  simp only [pow_one, sum_sub_distrib, sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan,
    nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hc, sub_self, zero_div]

/-- Even central moments are always nonnegative. -/
theorem centralMoment_even_nonneg (stat : BinaryTree Unit → ℕ) (k n : ℕ) :
    0 ≤ centralMoment stat (2 * k) n := by
  rw [centralMoment_eq_sum_div_catalan]
  refine div_nonneg (sum_nonneg fun T _ ↦ ?_) (catalan_cast_pos n).le
  rw [mul_comm, pow_mul]
  exact sq_nonneg _

/-- Binomial expansion of the `r`-th central moment in terms of raw moments `0, ..., r`. -/
theorem centralMoment_eq_sum_rawMoment (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    centralMoment stat r n =
      ∑ j ∈ range (r + 1),
        (Nat.choose r j : ℚ) * (-expectation stat n) ^ (r - j) * rawMoment stat j n := by
  rw [centralMoment_eq_sum_div_catalan]
  have hsum :
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((stat T : ℚ) - expectation stat n) ^ r) =
        ∑ j ∈ range (r + 1),
          (Nat.choose r j : ℚ) * (-expectation stat n) ^ (r - j) * statPowerSum stat j n := by
    calc
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((stat T : ℚ) - expectation stat n) ^ r)
        = ∑ T ∈ BinaryTree.treesOfNumNodesEq n,
            ∑ j ∈ range (r + 1),
              (stat T : ℚ) ^ j * (-expectation stat n) ^ (r - j) * (Nat.choose r j : ℚ) := by
          refine sum_congr rfl fun T _ ↦ ?_
          rw [sub_eq_add_neg, add_pow]
      _ = ∑ j ∈ range (r + 1),
            ∑ T ∈ BinaryTree.treesOfNumNodesEq n,
              ((Nat.choose r j : ℚ) * (-expectation stat n) ^ (r - j)) * (stat T : ℚ) ^ j := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ ↦ sum_congr rfl fun T _ ↦ ?_
          ring
      _ = ∑ j ∈ range (r + 1),
            (Nat.choose r j : ℚ) * (-expectation stat n) ^ (r - j) * statPowerSum stat j n := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [← mul_sum, statPowerSum_def]
  rw [hsum, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_assoc, ← rawMoment_eq_div_catalan]

/-- Converts a pointwise binomial-basis decomposition of `(k - expectation stat n)^r` directly into
a linear combination of `binomMoment` values. -/
theorem centralMoment_eq_sum_binomMoment_of_forall (stat : BinaryTree Unit → ℕ) (r m n : ℕ)
    (c : ℕ → ℚ)
    (hc : ∀ k : ℕ, ((k : ℚ) - expectation stat n) ^ r =
      ∑ j ∈ range m, c j * (Nat.choose k j : ℚ)) :
    centralMoment stat r n = ∑ j ∈ range m, c j * binomMoment stat j n := by
  rw [centralMoment_eq_sum_div_catalan]
  have hsum :
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((stat T : ℚ) - expectation stat n) ^ r) =
        ∑ j ∈ range m, c j * statBinomSum stat j n := by
    simp_rw [hc, statBinomSum_def, mul_sum]
    exact sum_comm
  rw [hsum, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_assoc, ← binomMoment_eq_div_catalan]

/-- The variance `centralMoment stat 2 n` of a tree statistic `stat` over planar binary trees with
`n` internal vertices. -/
def variance (stat : BinaryTree Unit → ℕ) (n : ℕ) : ℚ :=
  centralMoment stat 2 n

/-- Unfolding equation for `variance`. -/
theorem variance_def (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    variance stat n = centralMoment stat 2 n := rfl

/-- Standard König–Huygens identity `variance stat n = rawMoment stat 2 n - expectation stat n ^ 2`.
-/
theorem variance_eq_rawMoment_two_sub_sq (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    variance stat n = rawMoment stat 2 n - (expectation stat n) ^ 2 := by
  rw [variance_def, centralMoment_eq_sum_rawMoment]
  simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_self,
    Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub,
    tsub_self, pow_zero, pow_one, rawMoment_zero, ← expectation_def]
  ring

/-- Variance is always nonnegative. -/
theorem variance_nonneg (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    0 ≤ variance stat n := by
  simpa [variance_def] using centralMoment_even_nonneg stat 1 n

/-- The standard deviation `√(variance stat n)` of a tree statistic `stat` over planar binary trees
with `n` internal vertices. -/
noncomputable def stdDev (stat : BinaryTree Unit → ℕ) (n : ℕ) : ℝ :=
  √(variance stat n : ℝ)

/-- Unfolding equation for `stdDev`. -/
theorem stdDev_def (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    stdDev stat n = √(variance stat n : ℝ) := rfl

/-- Standard deviation is always nonnegative. -/
theorem stdDev_nonneg (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    0 ≤ stdDev stat n :=
  Real.sqrt_nonneg _

/-- Squaring `stdDev stat n` recovers `(variance stat n : ℝ)`. -/
theorem stdDev_sq (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    stdDev stat n ^ 2 = (variance stat n : ℝ) :=
  Real.sq_sqrt (Rat.cast_nonneg.mpr (variance_nonneg stat n))

/-- Expresses `stdDev stat n ^ 3` as `(variance stat n : ℝ) * √(variance stat n : ℝ)`. -/
theorem stdDev_pow_three (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    stdDev stat n ^ 3 = (variance stat n : ℝ) * √(variance stat n : ℝ) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, stdDev_sq, stdDev_def]

/-- The `r`-th scaled central moment `centralMoment stat r n / (stdDev stat n)^r` of a tree
statistic `stat` over planar binary trees with `n` internal vertices. -/
noncomputable def scaledCentralMoment (stat : BinaryTree Unit → ℕ) (r n : ℕ) : ℝ :=
  (centralMoment stat r n : ℝ) / (stdDev stat n) ^ r

/-- Unfolding equation for `scaledCentralMoment`. -/
theorem scaledCentralMoment_def (stat : BinaryTree Unit → ℕ) (r n : ℕ) :
    scaledCentralMoment stat r n = (centralMoment stat r n : ℝ) / (stdDev stat n) ^ r := rfl

@[simp, grind =]
theorem scaledCentralMoment_zero (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    scaledCentralMoment stat 0 n = 1 := by
  simp [scaledCentralMoment]

@[simp, grind =]
theorem scaledCentralMoment_one (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    scaledCentralMoment stat 1 n = 0 := by
  simp [scaledCentralMoment]

/-- Every even scaled central moment `scaledCentralMoment stat (2 * k) n` is the real cast of the
rational ratio `centralMoment stat (2 * k) n / variance stat n ^ k`. -/
theorem scaledCentralMoment_even (stat : BinaryTree Unit → ℕ) (k n : ℕ) :
    scaledCentralMoment stat (2 * k) n =
      ((centralMoment stat (2 * k) n / variance stat n ^ k : ℚ) : ℝ) := by
  rw [scaledCentralMoment_def, pow_mul, stdDev_sq, Rat.cast_div, Rat.cast_pow]

/-- The skewness (`3`-rd scaled central moment) of a tree statistic `stat` over planar binary trees
with `n` internal vertices. -/
noncomputable def skewness (stat : BinaryTree Unit → ℕ) (n : ℕ) : ℝ :=
  scaledCentralMoment stat 3 n

/-- Unfolding equation for `skewness`. -/
theorem skewness_def (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    skewness stat n = scaledCentralMoment stat 3 n := rfl

/-- Expresses `skewness stat n` as `centralMoment stat 3 n / (variance stat n * √variance stat n)`.
-/
theorem skewness_eq_div (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    skewness stat n =
      (centralMoment stat 3 n : ℝ) / ((variance stat n : ℝ) * √(variance stat n : ℝ)) := by
  rw [skewness_def, scaledCentralMoment_def, stdDev_pow_three]

/-- The kurtosis (`4`-th scaled central moment) of a tree statistic `stat` over planar binary trees
with `n` internal vertices. -/
noncomputable def kurtosis (stat : BinaryTree Unit → ℕ) (n : ℕ) : ℝ :=
  scaledCentralMoment stat 4 n

/-- Unfolding equation for `kurtosis`. -/
theorem kurtosis_def (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    kurtosis stat n = scaledCentralMoment stat 4 n := rfl

/-- Expresses `kurtosis stat n` as the real cast of `centralMoment stat 4 n / variance stat n ^ 2`.
-/
theorem kurtosis_eq_rat_cast (stat : BinaryTree Unit → ℕ) (n : ℕ) :
    kurtosis stat n = ((centralMoment stat 4 n / variance stat n ^ 2 : ℚ) : ℝ) := by
  simpa [kurtosis_def] using scaledCentralMoment_even stat 2 n

/-! ### Affine reflection laws between `sumJumpDist` and `rightLeafDepth` -/

/-- By Krandick's identity `JD(T) + D(T) = V(T)`, the expectations of `sumJumpDist` and
`rightLeafDepth` over trees with `n` internal vertices sum to `n`. -/
theorem expectation_sumJumpDist_add_rightLeafDepth (n : ℕ) :
    expectation sumJumpDist n + expectation rightLeafDepth n = n := by
  rw [expectation_eq_sum_div_catalan, expectation_eq_sum_div_catalan, ← add_div, ← sum_add_distrib]
  have hsum :
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((sumJumpDist T : ℚ) + (rightLeafDepth T : ℚ))) =
        (catalan n : ℚ) * (n : ℚ) := by
    calc
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((sumJumpDist T : ℚ) + (rightLeafDepth T : ℚ)))
        = ∑ T ∈ BinaryTree.treesOfNumNodesEq n, (n : ℚ) := by
            refine sum_congr rfl fun T hT ↦ ?_
            have hnodes : T.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp hT
            have hk := sumJumpDist_add_rightLeafDepth T
            exact_mod_cast hk.trans hnodes
      _ = (catalan n : ℚ) * (n : ℚ) := by
            simp [BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  rw [hsum, mul_div_cancel_left₀ _ (catalan_cast_ne_zero n)]

/-- Expresses `expectation sumJumpDist n` as `n - expectation rightLeafDepth n`. -/
theorem expectation_sumJumpDist_eq_sub_rightLeafDepth (n : ℕ) :
    expectation sumJumpDist n = (n : ℚ) - expectation rightLeafDepth n := by
  linarith [expectation_sumJumpDist_add_rightLeafDepth n]

/-- Central moments of `sumJumpDist` and `rightLeafDepth` differ by `(-1)^r`. -/
theorem centralMoment_sumJumpDist_eq_neg_pow_rightLeafDepth (r n : ℕ) :
    centralMoment sumJumpDist r n = (-1 : ℚ) ^ r * centralMoment rightLeafDepth r n := by
  rw [centralMoment_eq_sum_div_catalan, centralMoment_eq_sum_div_catalan, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT ↦ ?_
  have hnodes : T.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp hT
  have hk : (sumJumpDist T : ℚ) + (rightLeafDepth T : ℚ) = (n : ℚ) :=
    mod_cast (sumJumpDist_add_rightLeafDepth T).trans hnodes
  have hexp := expectation_sumJumpDist_add_rightLeafDepth n
  have hdiff :
      (sumJumpDist T : ℚ) - expectation sumJumpDist n =
        (-1 : ℚ) * ((rightLeafDepth T : ℚ) - expectation rightLeafDepth n) := by
    linarith
  rw [hdiff, mul_pow]

/-- `sumJumpDist` and `rightLeafDepth` have identical variance for every `n : ℕ`. -/
theorem variance_sumJumpDist_eq_rightLeafDepth (n : ℕ) :
    variance sumJumpDist n = variance rightLeafDepth n := by
  rw [variance_def, variance_def, centralMoment_sumJumpDist_eq_neg_pow_rightLeafDepth]
  ring

/-- `sumJumpDist` and `rightLeafDepth` have identical standard deviation for every `n : ℕ`. -/
theorem stdDev_sumJumpDist_eq_rightLeafDepth (n : ℕ) :
    stdDev sumJumpDist n = stdDev rightLeafDepth n := by
  rw [stdDev_def, stdDev_def, variance_sumJumpDist_eq_rightLeafDepth]

/-- Scaled central moments of `sumJumpDist` and `rightLeafDepth` differ by `(-1)^r`. -/
theorem scaledCentralMoment_sumJumpDist_eq_neg_pow_rightLeafDepth (r n : ℕ) :
    scaledCentralMoment sumJumpDist r n =
      (-1 : ℝ) ^ r * scaledCentralMoment rightLeafDepth r n := by
  rw [scaledCentralMoment_def, scaledCentralMoment_def,
    centralMoment_sumJumpDist_eq_neg_pow_rightLeafDepth, stdDev_sumJumpDist_eq_rightLeafDepth]
  push_cast
  ring

/-- The skewness of `sumJumpDist` is the negative of the skewness of `rightLeafDepth`. -/
theorem skewness_sumJumpDist_eq_neg_rightLeafDepth (n : ℕ) :
    skewness sumJumpDist n = -skewness rightLeafDepth n := by
  rw [skewness_def, skewness_def, scaledCentralMoment_sumJumpDist_eq_neg_pow_rightLeafDepth]
  ring

/-- `sumJumpDist` and `rightLeafDepth` have identical kurtosis for every `n : ℕ`. -/
theorem kurtosis_sumJumpDist_eq_rightLeafDepth (n : ℕ) :
    kurtosis sumJumpDist n = kurtosis rightLeafDepth n := by
  rw [kurtosis_def, kurtosis_def, scaledCentralMoment_sumJumpDist_eq_neg_pow_rightLeafDepth]
  ring

/-! ### Mirror symmetry consequences for `numJumps` -/

/-- Reindexing a sum over `BinaryTree.treesOfNumNodesEq n` along the mirror involution
`BinaryTree.mirror` leaves the sum unchanged. -/
theorem sum_treesOfNumNodesEq_mirror {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : BinaryTree Unit → M) :
    ∑ T ∈ BinaryTree.treesOfNumNodesEq n, g T.mirror =
      ∑ T ∈ BinaryTree.treesOfNumNodesEq n, g T := by
  refine Finset.sum_bijective BinaryTree.mirror BinaryTree.mirror_involutive.bijective ?_ ?_
  · intro T
    simp [BinaryTree.numNodes_mirror]
  · intro _ _
    rfl

/-- For `1 ≤ n`, the sum of `numJumps T` over all planar binary trees with `n` internal vertices
equals `catalan n * (n - 1) / 2`. -/
theorem statPowerSum_one_numJumps {n : ℕ} (hn : 1 ≤ n) :
    statPowerSum numJumps 1 n = (catalan n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have h2 :
      2 * statPowerSum numJumps 1 n = (catalan n : ℚ) * ((n : ℚ) - 1) := by
    calc
      2 * statPowerSum numJumps 1 n
        = (∑ T ∈ BinaryTree.treesOfNumNodesEq n, (numJumps T : ℚ)) +
            (∑ T ∈ BinaryTree.treesOfNumNodesEq n, (numJumps T.mirror : ℚ)) := by
            rw [sum_treesOfNumNodesEq_mirror n (fun T ↦ (numJumps T : ℚ)), statPowerSum_one]
            ring
      _ = ∑ T ∈ BinaryTree.treesOfNumNodesEq n,
            ((numJumps T : ℚ) + (numJumps T.mirror : ℚ)) := (sum_add_distrib).symm
      _ = ∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((n : ℚ) - 1) := by
            refine sum_congr rfl fun T hT ↦ ?_
            have hnodes : T.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp hT
            have hne : T ≠ .nil :=
              BinaryTree.one_le_numNodes_iff_ne_nil.mp (hnodes.symm ▸ hn)
            have hmir := numJumps_add_numJumps_mirror hne
            rw [hnodes] at hmir
            have hcast : ((numJumps T + numJumps T.mirror : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) := by
              rw [hmir]
            push_cast [hn] at hcast
            exact hcast
      _ = (catalan n : ℚ) * ((n : ℚ) - 1) := by
            simp only [sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]
  linarith

@[simp, grind =]
theorem expectation_numJumps_zero : expectation numJumps 0 = 0 := by
  simp [expectation_eq_sum_div_catalan]

/-- For `1 ≤ n`, the expected number of jumps among all planar binary trees with `n` internal
vertices is `(n - 1) / 2`. -/
theorem expectation_numJumps {n : ℕ} (hn : 1 ≤ n) :
    expectation numJumps n = ((n : ℚ) - 1) / 2 := by
  rw [expectation_def, rawMoment_eq_div_catalan, statPowerSum_one_numJumps hn]
  have hc : (catalan n : ℚ) ≠ 0 := catalan_cast_ne_zero n
  field_simp

/-- By mirror symmetry, every odd central moment of `numJumps` vanishes for `1 ≤ n`. -/
theorem centralMoment_numJumps_odd_eq_zero {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    centralMoment numJumps (2 * r + 1) n = 0 := by
  rw [centralMoment_eq_sum_div_catalan]
  suffices hsum :
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n,
        ((numJumps T : ℚ) - expectation numJumps n) ^ (2 * r + 1)) = 0 by
    rw [hsum, zero_div]
  have h2 :
      2 * (∑ T ∈ BinaryTree.treesOfNumNodesEq n,
            ((numJumps T : ℚ) - expectation numJumps n) ^ (2 * r + 1)) = 0 := by
    calc
      2 * (∑ T ∈ BinaryTree.treesOfNumNodesEq n,
            ((numJumps T : ℚ) - expectation numJumps n) ^ (2 * r + 1))
        = (∑ T ∈ BinaryTree.treesOfNumNodesEq n,
            ((numJumps T : ℚ) - expectation numJumps n) ^ (2 * r + 1)) +
          (∑ T ∈ BinaryTree.treesOfNumNodesEq n,
            ((numJumps T.mirror : ℚ) - expectation numJumps n) ^ (2 * r + 1)) := by
            rw [sum_treesOfNumNodesEq_mirror n
              (fun T ↦ ((numJumps T : ℚ) - expectation numJumps n) ^ (2 * r + 1))]
            ring
      _ = ∑ T ∈ BinaryTree.treesOfNumNodesEq n,
            (((numJumps T : ℚ) - expectation numJumps n) ^ (2 * r + 1) +
             ((numJumps T.mirror : ℚ) - expectation numJumps n) ^ (2 * r + 1)) :=
            (sum_add_distrib).symm
      _ = 0 := by
            refine Finset.sum_eq_zero fun T hT ↦ ?_
            have hnodes : T.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp hT
            have hne : T ≠ .nil :=
              BinaryTree.one_le_numNodes_iff_ne_nil.mp (hnodes.symm ▸ hn)
            have hmir := numJumps_add_numJumps_mirror hne
            rw [hnodes] at hmir
            have hcast : ((numJumps T + numJumps T.mirror : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) := by
              rw [hmir]
            push_cast [hn] at hcast
            have hdiff :
                (numJumps T.mirror : ℚ) - expectation numJumps n =
                  -((numJumps T : ℚ) - expectation numJumps n) := by
              rw [expectation_numJumps hn]
              linarith
            rw [hdiff, Odd.neg_pow ⟨r, rfl⟩, add_neg_cancel]
  linarith

/-- Every odd scaled central moment of `numJumps` vanishes for `1 ≤ n`. -/
theorem scaledCentralMoment_numJumps_odd_eq_zero {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    scaledCentralMoment numJumps (2 * r + 1) n = 0 := by
  rw [scaledCentralMoment_def, centralMoment_numJumps_odd_eq_zero hn r, Rat.cast_zero, zero_div]

/-- The skewness of `numJumps` vanishes for `1 ≤ n`. -/
theorem skewness_numJumps_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    skewness numJumps n = 0 := by
  simpa [skewness_def] using scaledCentralMoment_numJumps_odd_eq_zero hn 1

end Papers.arxiv_2407_12218
