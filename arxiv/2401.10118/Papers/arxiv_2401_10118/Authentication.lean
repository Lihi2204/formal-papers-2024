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

public import Mathlib.Algebra.Order.Ring.Rat
public import Papers.arxiv_2401_10118.SizeBound

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Authentication Foundations and Key-Value Commitments (`arXiv:2401.10118`, Sections 4, 5.1)

This module formalizes post-order tree traversal, quantile query evaluation, Whole Digest
Authentication (Section 4, `sec:wda`), and abstract Key-Value Commitments (Section 5.1,
`def:kvc`, `Property 1`, `alg:membershipQuery`) from Alessandro Scala, *Techniques for
Authenticating Quantile Digests* (`arXiv:2401.10118`).

## Main definitions

- `Papers.arxiv_2401_10118.postOrderSubtree`, `postOrder`, `nodeMin`, `nodeMax`
- `Papers.arxiv_2401_10118.prefixThrough`, `prefixBefore`, `suffixAfter`
- `Papers.arxiv_2401_10118.findQuantileNode`, `quantileQuery`
- `Papers.arxiv_2401_10118.wdaVerify` (Section 4)
- `Papers.arxiv_2401_10118.KVC`, `KVC.insertAll`, `KVC.commit`, `KVC.member`
  (`def:kvc`, `alg:membershipQuery`)
- `Papers.arxiv_2401_10118.IsAdditiveKVC`, `canonicalAdditiveKVC`,
  `IsExplicitKeyKVC`, `canonicalExplicitKeyKVC` (`Property 1`)

## Main results

- `Papers.arxiv_2401_10118.length_postOrder`, `sum_map_count_postOrder`, `nodeMin_le_nodeMax`
- `Papers.arxiv_2401_10118.findQuantileNode_spec`, `findQuantileNode_eq_some_of_le_sum`,
  `findQuantileNode_unique`
- `Papers.arxiv_2401_10118.wdaVerify_complete`, `wdaVerify_sound`
- `Papers.arxiv_2401_10118.KVC.member_complete_explicit`, `KVC.member_sound_explicit`
-/

public section

namespace Papers.arxiv_2401_10118

/-! ### Post-order traversal and bucket ranges -/

/-- Post-order traversal of the subtree rooted at node `r` in the binary partition tree
over `[1, σ]`. -/
@[expose] def postOrderSubtree (σ r : ℕ) : List ℕ :=
  if 1 ≤ r ∧ r < σ then
    postOrderSubtree σ (leftChild r) ++ postOrderSubtree σ (rightChild r) ++ [r]
  else if 1 ≤ r ∧ r ≤ 2 * σ - 1 then
    [r]
  else
    []
termination_by 2 * σ - r
decreasing_by
  all_goals simp only [leftChild_eq, rightChild_eq]; omega

/-- Post-order traversal of the entire q-digest tree over `[1, σ]` (rooted at `1`). -/
@[expose] def postOrder (σ : ℕ) : List ℕ :=
  postOrderSubtree σ 1

/-- `postOrder σ` is `postOrderSubtree σ 1`. -/
theorem postOrder_eq_subtree (σ : ℕ) : postOrder σ = postOrderSubtree σ 1 := rfl

/-- Post-order recurrence at an internal node `r` (`1 ≤ r < σ`). -/
theorem postOrderSubtree_of_isInternal {σ r : ℕ} (hr : IsInternal σ r) :
    postOrderSubtree σ r =
      postOrderSubtree σ (leftChild r) ++ postOrderSubtree σ (rightChild r) ++ [r] := by
  rw [postOrderSubtree]
  have h1 : 1 ≤ r ∧ r < σ := isInternal_iff.mp hr
  simp only [h1, and_self, ↓reduceIte]

/-- Post-order value at a leaf node `r` (`σ ≤ r ≤ 2σ - 1`, `σ ≥ 1`). -/
theorem postOrderSubtree_of_isLeaf {σ r : ℕ} (hσ : 1 ≤ σ) (hr : IsLeaf σ r) :
    postOrderSubtree σ r = [r] := by
  rw [postOrderSubtree]
  have hleaf : σ ≤ r ∧ r ≤ 2 * σ - 1 := isLeaf_iff.mp hr
  have hnot : ¬ r < σ := by omega
  have hnd : 1 ≤ r ∧ r ≤ 2 * σ - 1 := by omega
  simp only [hnot, and_false, hnd, and_self, ↓reduceIte]

/-- Explicit post-order list for `σ = 8` (`2 ^ 3`):
`[8, 9, 4, 10, 11, 5, 2, 12, 13, 6, 14, 15, 7, 3, 1]`. -/
theorem postOrder_eight :
    postOrder 8 = [8, 9, 4, 10, 11, 5, 2, 12, 13, 6, 14, 15, 7, 3, 1] := by
  have hleaf (r : ℕ) (hlo : 8 ≤ r) (hhi : r ≤ 15) : postOrderSubtree 8 r = [r] :=
    postOrderSubtree_of_isLeaf (by decide) (isLeaf_iff.mpr ⟨hlo, hhi⟩)
  have hint (r : ℕ) (hlo : 1 ≤ r) (hhi : r < 8) :
      postOrderSubtree 8 r =
        postOrderSubtree 8 (2 * r) ++ postOrderSubtree 8 (2 * r + 1) ++ [r] := by
    simpa only [leftChild_eq, rightChild_eq] using
      postOrderSubtree_of_isInternal (isInternal_iff.mpr ⟨hlo, hhi⟩)
  rw [postOrder_eq_subtree,
    hint 1 (by decide) (by decide), hint 2 (by decide) (by decide),
    hint 3 (by decide) (by decide), hint 4 (by decide) (by decide),
    hint 5 (by decide) (by decide), hint 6 (by decide) (by decide),
    hint 7 (by decide) (by decide),
    hleaf 8 (by decide) (by decide), hleaf 9 (by decide) (by decide),
    hleaf 10 (by decide) (by decide), hleaf 11 (by decide) (by decide),
    hleaf 12 (by decide) (by decide), hleaf 13 (by decide) (by decide),
    hleaf 14 (by decide) (by decide), hleaf 15 (by decide) (by decide)]
  rfl

/-- Membership in `postOrderSubtree σ r` is equivalent to `InSubtree σ r` for any valid
node `r`. -/
theorem mem_postOrderSubtree_iff (σ r : ℕ) (hr : IsNode σ r) :
    ∀ x, x ∈ postOrderSubtree σ r ↔ InSubtree σ r x := by
  induction r using WellFounded.induction (measure (fun u ↦ 2 * σ - u)).wf with
  | h r ih =>
    intro x
    rw [postOrderSubtree]
    by_cases hInt : 1 ≤ r ∧ r < σ
    · have hInt' : IsInternal σ r := hInt
      have hdecL : 2 * σ - leftChild r < 2 * σ - r := by simp only [leftChild_eq]; omega
      have hdecR : 2 * σ - rightChild r < 2 * σ - r := by simp only [rightChild_eq]; omega
      simp only [hInt, and_self, ↓reduceIte, List.mem_append, List.mem_singleton]
      rw [ih (leftChild r) hdecL (isNode_leftChild hInt'),
        ih (rightChild r) hdecR (isNode_rightChild hInt'),
        inSubtree_iff_eq_or_children hr]
      tauto
    · simp only [hInt, ↓reduceIte]
      have hnd : 1 ≤ r ∧ r ≤ 2 * σ - 1 := hr
      simp only [hnd, and_self, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; exact inSubtree_self hr
      · intro hx
        have hleaf : IsLeaf σ r := ⟨by omega, hr.2⟩
        exact eq_of_inSubtree_of_isLeaf hleaf hx

/-- `postOrderSubtree σ r` has no duplicate nodes. -/
theorem postOrderSubtree_nodup (σ r : ℕ) : (postOrderSubtree σ r).Nodup := by
  induction r using WellFounded.induction (measure (fun u ↦ 2 * σ - u)).wf with
  | h r ih =>
    rw [postOrderSubtree]
    by_cases hInt : 1 ≤ r ∧ r < σ
    · have hInt' : IsInternal σ r := hInt
      have hdecL : 2 * σ - leftChild r < 2 * σ - r := by simp only [leftChild_eq]; omega
      have hdecR : 2 * σ - rightChild r < 2 * σ - r := by simp only [rightChild_eq]; omega
      simp only [hInt, and_self, ↓reduceIte]
      have hndL := ih (leftChild r) hdecL
      have hndR := ih (rightChild r) hdecR
      have hdisjLR : (postOrderSubtree σ (leftChild r)).Disjoint
          (postOrderSubtree σ (rightChild r)) := by
        intro x hxL hxR
        rw [mem_postOrderSubtree_iff σ (leftChild r) (isNode_leftChild hInt')] at hxL
        rw [mem_postOrderSubtree_iff σ (rightChild r) (isNode_rightChild hInt')] at hxR
        exact not_inSubtree_left_and_right hInt.1 hxL hxR
      have hnotMem : r ∉ postOrderSubtree σ (leftChild r) ++ postOrderSubtree σ (rightChild r) := by
        simp only [List.mem_append, not_or]
        constructor
        · rw [mem_postOrderSubtree_iff σ (leftChild r) (isNode_leftChild hInt')]
          exact not_inSubtree_leftChild_self hInt.1
        · rw [mem_postOrderSubtree_iff σ (rightChild r) (isNode_rightChild hInt')]
          exact not_inSubtree_rightChild_self hInt.1
      rw [List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨hndL, hndR,
          fun a ha b hb hEq ↦ hdisjLR ha (hEq ▸ hb)⟩, List.nodup_singleton r, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro hEq
      subst hEq
      exact hnotMem hx
    · simp only [hInt, ↓reduceIte]
      split_ifs
      · exact List.nodup_singleton r
      · exact List.nodup_nil

/-- Membership in `postOrder σ` is equivalent to `IsNode σ` for `σ ≥ 1`. -/
theorem mem_postOrder_iff {σ : ℕ} (hσ : 1 ≤ σ) (x : ℕ) :
    x ∈ postOrder σ ↔ IsNode σ x := by
  have h1 : IsNode σ 1 := ⟨le_refl 1, by omega⟩
  exact (mem_postOrderSubtree_iff σ 1 h1 x).trans inSubtree_root_iff

/-- `postOrder σ` contains no duplicate node indices. -/
theorem postOrder_nodup (σ : ℕ) : (postOrder σ).Nodup :=
  postOrderSubtree_nodup σ 1

/-- The finite set of nodes in `postOrder σ` is `Finset.Icc 1 (2σ - 1)` (for `σ ≥ 1`). -/
theorem toFinset_postOrder {σ : ℕ} (hσ : 1 ≤ σ) :
    (postOrder σ).toFinset = Finset.Icc 1 (2 * σ - 1) := by
  ext x
  simp only [List.mem_toFinset, mem_postOrder_iff hσ, Finset.mem_Icc, isNode_iff]

/-- For `σ ≥ 1`, `postOrder σ` has length `2σ - 1`. -/
theorem length_postOrder {σ : ℕ} (hσ : 1 ≤ σ) : (postOrder σ).length = 2 * σ - 1 := by
  have hcard := List.toFinset_card_of_nodup (postOrder_nodup σ)
  rw [toFinset_postOrder hσ, Nat.card_Icc] at hcard
  omega

/-- Summing `q.count` along `postOrder σ` equals `q.totalCount` (for `σ ≥ 1`). -/
theorem sum_map_count_postOrder {σ : ℕ} (hσ : 1 ≤ σ) (q : QTree σ) :
    ((postOrder σ).map q.count).sum = q.totalCount := by
  have h := List.sum_toFinset q.count (postOrder_nodup σ)
  rw [toFinset_postOrder hσ] at h
  exact h.symm

/-- For `σ = 2^(h + 1)`, the left subtree `postOrderSubtree (2^(h + 1)) 2` has length
`2^(h + 1) - 1 = σ - 1`, and `postOrderSubtree (2^(h + 1)) 3` has the same length. -/
theorem length_postOrderSubtree_pow {h : ℕ} :
    ∀ (k r : ℕ), k ≤ h → 2 ^ (h - k) ≤ r → r < 2 ^ (h - k + 1) →
      (postOrderSubtree (2 ^ h) r).length = 2 ^ (k + 1) - 1 := by
  intro k
  induction k with
  | zero =>
    intro r _ hlo hhi
    simp only [Nat.sub_zero, zero_add, pow_one] at hlo hhi ⊢
    rw [postOrderSubtree]
    have hlt : ¬ r < 2 ^ h := by omega
    have hnd : 1 ≤ r ∧ r ≤ 2 * 2 ^ h - 1 := by
      have : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
      rw [pow_succ'] at hhi
      omega
    simp only [hlt, and_false, ↓reduceIte, hnd, and_self, List.length_singleton]
  | succ k ih =>
    intro r hkh hlo hhi
    have hpow : 2 ^ (h - (k + 1) + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 ≤ r := le_trans (Nat.one_le_pow _ 2 (by decide)) hlo
    have hlt : r < 2 ^ h := lt_of_lt_of_le hhi hpow
    have hInt : 1 ≤ r ∧ r < 2 ^ h := ⟨h1, hlt⟩
    rw [postOrderSubtree]
    simp only [hInt, and_self, ↓reduceIte, List.length_append, List.length_singleton]
    have hsub : h - (k + 1) + 1 = h - k := by omega
    have hL := ih (leftChild r) (by omega)
      (by simp only [leftChild_eq]; rw [← hsub, pow_succ']; omega)
      (by simp only [leftChild_eq]; rw [pow_succ', ← hsub]; omega)
    have hR := ih (rightChild r) (by omega)
      (by simp only [rightChild_eq]; rw [← hsub, pow_succ']; omega)
      (by simp only [rightChild_eq]; rw [pow_succ', ← hsub]; omega)
    rw [hL, hR]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by decide)
    rw [pow_succ']
    omega

/-- Upper endpoint `b.max` of the value range `[x, y] ⊆ [1, 2^h]` represented by node `b`
in a binary partition tree of height `h` (`σ = 2^h`). -/
@[expose] def nodeMax (h b : ℕ) : ℕ :=
  (b + 1) * 2 ^ (h - Nat.log 2 b) - 2 ^ h

/-- Lower endpoint `b.min` of the value range `[x, y] ⊆ [1, 2^h]` represented by node `b`
in a binary partition tree of height `h` (`σ = 2^h`). -/
@[expose] def nodeMin (h b : ℕ) : ℕ :=
  b * 2 ^ (h - Nat.log 2 b) - 2 ^ h + 1

/-- Every valid node `b` of a height-`h` binary partition tree represents a non-empty subrange
`[nodeMin h b, nodeMax h b] ⊆ [1, 2^h]`. -/
theorem nodeMin_le_nodeMax {h b : ℕ} (hb : IsNode (2 ^ h) b) :
    1 ≤ nodeMin h b ∧ nodeMin h b ≤ nodeMax h b ∧ nodeMax h b ≤ 2 ^ h := by
  have hlog_le : Nat.log 2 b ≤ h := by
    have h2 : b ≤ 2 * 2 ^ h - 1 := hb.2
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
    have hlt : b < 2 ^ (h + 1) := by rw [pow_succ']; omega
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by have := hb.1; omega) hlt)
  have hlo : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 (by have := hb.1; omega)
  have hhi : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
  have hpow_add : 2 ^ Nat.log 2 b * 2 ^ (h - Nat.log 2 b) = 2 ^ h := by
    rw [← pow_add, Nat.add_sub_of_le hlog_le]
  have hge : 2 ^ h ≤ b * 2 ^ (h - Nat.log 2 b) := by
    calc 2 ^ h = 2 ^ Nat.log 2 b * 2 ^ (h - Nat.log 2 b) := hpow_add.symm
      _ ≤ b * 2 ^ (h - Nat.log 2 b) := Nat.mul_le_mul_right _ hlo
  have hle : (b + 1) * 2 ^ (h - Nat.log 2 b) ≤ 2 * 2 ^ h := by
    have hb1 : b + 1 ≤ 2 * 2 ^ Nat.log 2 b := by rw [pow_succ'] at hhi; omega
    calc (b + 1) * 2 ^ (h - Nat.log 2 b)
        ≤ (2 * 2 ^ Nat.log 2 b) * 2 ^ (h - Nat.log 2 b) := Nat.mul_le_mul_right _ hb1
      _ = 2 * (2 ^ Nat.log 2 b * 2 ^ (h - Nat.log 2 b)) := by ring
      _ = 2 * 2 ^ h := by rw [hpow_add]
  have h1 : 1 ≤ 2 ^ (h - Nat.log 2 b) := Nat.one_le_pow _ 2 (by decide)
  simp only [nodeMin, nodeMax]
  have hstep : b * 2 ^ (h - Nat.log 2 b) + 1 ≤ (b + 1) * 2 ^ (h - Nat.log 2 b) := by
    rw [Nat.add_mul, one_mul]; omega
  omega

/-! ### Prefix/suffix splitting and exact quantile query evaluation -/

/-- Prefix of `l` up to and including the first occurrence of `target` (or all of `l` if
`target ∉ l`). -/
@[expose] def prefixThrough (target : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = target then [x] else x :: prefixThrough target xs

/-- Base equation for `prefixThrough` on `[]`. -/
@[simp] theorem prefixThrough_nil (target : ℕ) : prefixThrough target [] = [] := rfl

/-- Step equation for `prefixThrough` on `x :: xs`. -/
theorem prefixThrough_cons (target x : ℕ) (xs : List ℕ) :
    prefixThrough target (x :: xs) =
      if x = target then [x] else x :: prefixThrough target xs := rfl

/-- Strict prefix of `l` strictly before the first occurrence of `target`. -/
@[expose] def prefixBefore (target : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = target then [] else x :: prefixBefore target xs

/-- Suffix of `l` strictly after the first occurrence of `target` (or `[]` if `target ∉ l`). -/
@[expose] def suffixAfter (target : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = target then xs else suffixAfter target xs

/-- `prefixThrough target l ++ suffixAfter target l = l`. -/
theorem prefixThrough_append_suffixAfter (target : ℕ) :
    ∀ l : List ℕ, prefixThrough target l ++ suffixAfter target l = l
  | [] => rfl
  | x :: xs => by
    simp only [prefixThrough, suffixAfter]
    split_ifs with h
    · rfl
    · simp only [List.cons_append, prefixThrough_append_suffixAfter target xs]

/-- When `target ∈ l`, `prefixThrough target l = prefixBefore target l ++ [target]`. -/
theorem prefixThrough_eq_prefixBefore_append (target : ℕ) :
    ∀ l : List ℕ, target ∈ l → prefixThrough target l = prefixBefore target l ++ [target]
  | [], h => absurd h (List.not_mem_nil)
  | x :: xs, h => by
    simp only [prefixThrough, prefixBefore]
    split_ifs with hEq
    · subst hEq; rfl
    · have hxs : target ∈ xs := by
        simp only [List.mem_cons] at h
        exact h.resolve_left (Ne.symm hEq)
      simp only [List.cons_append, prefixThrough_eq_prefixBefore_append target xs hxs]

/-- Length of `prefixThrough target l` never exceeds `l.length`. -/
theorem length_prefixThrough_le (target : ℕ) (l : List ℕ) :
    (prefixThrough target l).length ≤ l.length := by
  have h := congrArg List.length (prefixThrough_append_suffixAfter target l)
  rw [List.length_append] at h
  omega

/-- If `target ∈ l₁`, then `prefixThrough target (l₁ ++ l₂) = prefixThrough target l₁`. -/
theorem prefixThrough_append_of_mem_left {target : ℕ} :
    ∀ {l₁ l₂ : List ℕ}, target ∈ l₁ → prefixThrough target (l₁ ++ l₂) = prefixThrough target l₁
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, l₂, h => by
    simp only [List.cons_append, prefixThrough]
    split_ifs with hEq
    · rfl
    · have hxs : target ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hEq)
      rw [prefixThrough_append_of_mem_left hxs]

/-- If `target ∉ l₁`, then `prefixThrough target (l₁ ++ l₂) = l₁ ++ prefixThrough target l₂`. -/
theorem prefixThrough_append_of_not_mem_left {target : ℕ} :
    ∀ {l₁ l₂ : List ℕ}, target ∉ l₁ →
      prefixThrough target (l₁ ++ l₂) = l₁ ++ prefixThrough target l₂
  | [], _, _ => rfl
  | x :: xs, l₂, h => by
    simp only [List.mem_cons, not_or] at h
    have hne : x ≠ target := Ne.symm h.1
    simp only [List.cons_append, prefixThrough, hne, ↓reduceIte]
    rw [prefixThrough_append_of_not_mem_left h.2]

/-- Every element of `prefixThrough target l` belongs to `l`. -/
theorem mem_of_mem_prefixThrough {target x : ℕ} {l : List ℕ}
    (hx : x ∈ prefixThrough target l) : x ∈ l := by
  rw [← prefixThrough_append_suffixAfter target l]
  exact List.mem_append_left _ hx

/-- `prefixThrough target l` is duplicate-free whenever `l` is. -/
theorem nodup_prefixThrough {target : ℕ} {l : List ℕ} (hl : l.Nodup) :
    (prefixThrough target l).Nodup := by
  rw [← prefixThrough_append_suffixAfter target l] at hl
  exact (List.nodup_append.mp hl).1

/-- `suffixAfter target l` is duplicate-free whenever `l` is. -/
theorem nodup_suffixAfter {target : ℕ} {l : List ℕ} (hl : l.Nodup) :
    (suffixAfter target l).Nodup := by
  rw [← prefixThrough_append_suffixAfter target l] at hl
  exact (List.nodup_append.mp hl).2.1

/-- `prefixThrough target l` and `suffixAfter target l` are disjoint when `l.Nodup`. -/
theorem disjoint_prefixThrough_suffixAfter {target : ℕ} {l : List ℕ} (hl : l.Nodup) :
    (prefixThrough target l).Disjoint (suffixAfter target l) := by
  rw [← prefixThrough_append_suffixAfter target l] at hl
  intro x hx1 hx2
  exact (List.nodup_append.mp hl).2.2 x hx1 x hx2 rfl

/-- Scans `nodes` in order, accumulating `f x`, and returns the first node `b` with `0 < f b`
at which the running sum reaches `≥ threshold`. -/
@[expose] def findQuantileNode (f : ℕ → ℕ) (threshold : ℚ) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | x :: xs, acc =>
    let acc' := acc + f x
    if 0 < f x ∧ threshold ≤ (acc' : ℚ) then some x
    else findQuantileNode f threshold xs acc'

/-- Base equation for `findQuantileNode` on `[]`. -/
@[simp] theorem findQuantileNode_nil (f : ℕ → ℕ) (threshold : ℚ) (acc : ℕ) :
    findQuantileNode f threshold [] acc = none := rfl

/-- Step equation for `findQuantileNode` on `x :: xs`. -/
theorem findQuantileNode_cons (f : ℕ → ℕ) (threshold : ℚ) (x : ℕ) (xs : List ℕ) (acc : ℕ) :
    findQuantileNode f threshold (x :: xs) acc =
      if 0 < f x ∧ threshold ≤ ((acc + f x : ℕ) : ℚ) then some x
      else findQuantileNode f threshold xs (acc + f x) := rfl

/-- Specification of `findQuantileNode` on a duplicate-free list `l`: starting from `acc`
below `threshold` (when `0 < threshold`), if `findQuantileNode f threshold l acc = some b`,
then `b ∈ l`, `0 < f b`, the cumulative sum through `b` is `≥ threshold`, and the cumulative
sum strictly before `b` is `< threshold` (when `0 < threshold`) or `0` (when `threshold ≤ 0`). -/
theorem findQuantileNode_spec (f : ℕ → ℕ) (threshold : ℚ) :
    ∀ (l : List ℕ) (acc b : ℕ), l.Nodup →
      (0 < threshold → (acc : ℚ) < threshold) →
      findQuantileNode f threshold l acc = some b →
      b ∈ l ∧ 0 < f b ∧
      threshold ≤ ((acc + ((prefixThrough b l).map f).sum : ℕ) : ℚ) ∧
      ((0 < threshold → ((acc + ((prefixBefore b l).map f).sum : ℕ) : ℚ) < threshold) ∧
       (threshold ≤ 0 → ((prefixBefore b l).map f).sum = 0))
  | [], _, _, _, _, h => by simp [findQuantileNode] at h
  | x :: xs, acc, b, hnd, hacc, h => by
    simp only [List.nodup_cons] at hnd
    simp only [findQuantileNode] at h
    split_ifs at h with hcond
    · cases h
      simp only [prefixThrough, prefixBefore, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.mem_cons, true_or, true_and]
      exact ⟨hcond.1, hcond.2, ⟨hacc, fun _ ↦ trivial⟩⟩
    · have hacc' : 0 < threshold → ((acc + f x : ℕ) : ℚ) < threshold := by
        intro hpos
        by_cases hfx : 0 < f x
        · by_contra hge
          push Not at hge
          exact hcond ⟨hfx, hge⟩
        · have h0 : f x = 0 := by omega
          simpa [h0] using hacc hpos
      have hrec := findQuantileNode_spec f threshold xs (acc + f x) b hnd.2 hacc' h
      rcases hrec with ⟨hbxs, hfb, hge, hlt, hzero⟩
      have hne : x ≠ b := fun hEq ↦ hnd.1 (hEq ▸ hbxs)
      simp only [prefixThrough, prefixBefore, hne, ↓reduceIte, List.map_cons, List.sum_cons,
        List.mem_cons, hbxs, or_true, true_and]
      refine ⟨hfb, ?_, ?_, ?_⟩
      · simpa [Nat.add_assoc] using hge
      · intro hpos
        simpa [Nat.add_assoc] using hlt hpos
      · intro hle0
        have hfx0 : f x = 0 := by
          by_contra hne0
          have hpos : 0 < f x := Nat.pos_of_ne_zero hne0
          have hge0 : threshold ≤ ((acc + f x : ℕ) : ℚ) :=
            le_trans hle0 (Nat.cast_nonneg _)
          exact hcond ⟨hpos, hge0⟩
        rw [hfx0, zero_add, hzero hle0]

/-- Existence of a stopping node: whenever `0 < (l.map f).sum` and
`threshold ≤ acc + (l.map f).sum`, `findQuantileNode f threshold l acc` returns `some b`. -/
theorem findQuantileNode_eq_some_of_le_sum (f : ℕ → ℕ) (threshold : ℚ) :
    ∀ (l : List ℕ) (acc : ℕ), 0 < (l.map f).sum →
      threshold ≤ ((acc + (l.map f).sum : ℕ) : ℚ) →
      ∃ b, findQuantileNode f threshold l acc = some b
  | [], _, hpos, _ => by simp at hpos
  | x :: xs, acc, hpos, hle => by
    simp only [findQuantileNode]
    split_ifs with hcond
    · exact ⟨x, rfl⟩
    · simp only [List.map_cons, List.sum_cons] at hpos hle
      have hxs_pos : 0 < (xs.map f).sum := by
        by_contra h0
        have hxs0 : (xs.map f).sum = 0 := by omega
        have hfx_pos : 0 < f x := by omega
        rw [hxs0, add_zero] at hle
        exact hcond ⟨hfx_pos, hle⟩
      exact findQuantileNode_eq_some_of_le_sum f threshold xs (acc + f x) hxs_pos
        (by simpa [Nat.add_assoc] using hle)

/-- Uniqueness of the stopping node on a duplicate-free list `l`: any `b ∈ l` with `0 < f b`,
prefix sum through `b` at least `threshold`, and strict-prefix sum either `< threshold` or
`0` (when `threshold ≤ 0`) MUST be the unique output of `findQuantileNode f threshold l 0`. -/
theorem findQuantileNode_unique (f : ℕ → ℕ) (threshold : ℚ) :
    ∀ (l : List ℕ) (acc b : ℕ), l.Nodup → b ∈ l → 0 < f b →
      threshold ≤ ((acc + ((prefixThrough b l).map f).sum : ℕ) : ℚ) →
      (((acc + ((prefixBefore b l).map f).sum : ℕ) : ℚ) < threshold ∨
        (threshold ≤ 0 ∧ ((prefixBefore b l).map f).sum = 0)) →
      findQuantileNode f threshold l acc = some b
  | [], _, _, _, hb, _, _, _ => absurd hb List.not_mem_nil
  | x :: xs, acc, b, hnd, hb, hfb, hge, hprev => by
    simp only [List.nodup_cons] at hnd
    simp only [findQuantileNode]
    by_cases hEq : x = b
    · subst hEq
      simp only [prefixThrough, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at hge
      have hcond : 0 < f x ∧ threshold ≤ ((acc + f x : ℕ) : ℚ) := ⟨hfb, hge⟩
      simp only [hcond, and_self, ↓reduceIte]
    · have hbxs : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hEq)
      simp only [prefixThrough, prefixBefore, hEq, ↓reduceIte, List.map_cons, List.sum_cons]
        at hge hprev
      have hnot : ¬ (0 < f x ∧ threshold ≤ ((acc + f x : ℕ) : ℚ)) := by
        rintro ⟨hfx, hge_x⟩
        rcases hprev with hlt | ⟨_, hzero⟩
        · have hle_nat : acc + f x ≤ acc + (f x + ((prefixBefore b xs).map f).sum) := by omega
          have hle_q : ((acc + f x : ℕ) : ℚ) ≤
              ((acc + (f x + ((prefixBefore b xs).map f).sum) : ℕ) : ℚ) := by
            exact_mod_cast hle_nat
          linarith
        · omega
      simp only [hnot, ↓reduceIte]
      refine findQuantileNode_unique f threshold xs (acc + f x) b hnd.2 hbxs hfb
        (by simpa [Nat.add_assoc] using hge) ?_
      rcases hprev with hlt | ⟨hle0, hzero⟩
      · left; simpa [Nat.add_assoc] using hlt
      · right; exact ⟨hle0, by omega⟩

/-- Exact post-order quantile query on a q-digest `q : QTree (2 ^ h)` for quantile `ratio : ℚ`:
finds the first bucket `b` in post-order where the cumulative count reaches `≥ ratio * n`, and
returns `some (nodeMax h b)`. -/
@[expose] def quantileQuery (h : ℕ) (q : QTree (2 ^ h)) (ratio : ℚ) : Option ℕ :=
  (findQuantileNode q.count (ratio * (q.totalCount : ℚ)) (postOrder (2 ^ h)) 0).map (nodeMax h)

/-- Equation relating `quantileQuery` to `findQuantileNode`. -/
theorem quantileQuery_eq_map (h : ℕ) (q : QTree (2 ^ h)) (ratio : ℚ) :
    quantileQuery h q ratio =
      (findQuantileNode q.count (ratio * (q.totalCount : ℚ)) (postOrder (2 ^ h)) 0).map
        (nodeMax h) := rfl

/-! ### Section 4: Whole Digest Authentication (WDA) -/

/-- **Whole Digest Authentication (WDA)** verification (`sec:wda`, L685–686): checks that
`hash qr = expectedHash` and optionally that `qr` is a valid q-digest with parameter `k`. -/
@[expose] def wdaVerify {σ : ℕ} {Hash : Type*} [DecidableEq Hash]
    (hash : QTree σ → Hash) (expectedHash : Hash) (k : ℕ) (qr : QTree σ) : Bool :=
  decide (hash qr = expectedHash ∧ qr.IsQDigest k)

/-- **WDA Completeness**: an honest responder sending a valid q-digest `q` passes WDA. -/
theorem wdaVerify_complete {σ k : ℕ} {Hash : Type*} [DecidableEq Hash]
    (hash : QTree σ → Hash) {q : QTree σ} (hq : q.IsQDigest k) :
    wdaVerify hash (hash q) k q = true := by
  simp [wdaVerify, hq]

/-- **WDA Soundness**: if `hash` has no collision with `q`, then any `qr` passing WDA equals
`q`, is a valid q-digest, and satisfies the size bound `|qr| ≤ 4k + 1` (L686). -/
theorem wdaVerify_sound {σ k : ℕ} {Hash : Type*} [DecidableEq Hash]
    (hash : QTree σ → Hash) {q qr : QTree σ} (hk : 0 < k)
    (hNoColl : ∀ t, hash t = hash q → t = q)
    (hver : wdaVerify hash (hash q) k qr = true) :
    qr = q ∧ qr.IsQDigest k ∧ qr.size ≤ 4 * k + 1 := by
  simp only [wdaVerify, decide_eq_true_eq] at hver
  exact ⟨hNoColl qr hver.1, hver.2, QTree.size_le_four_mul_add_one hk hver.2⟩

/-! ### Section 5.1: Key-Value Commitments (KVC) and Algorithm 3 (`Member`) -/

/-- **Definition 5** (`def:kvc`, L703–709): abstract Key-Value Commitment equipped with
`init` (`Initialize() → C`) and `insert` (`Insert(C, ⟨key, value⟩) → C'`). -/
@[ext]
structure KVC (Key Val Comm : Type*) where
  /-- Initializes an empty commitment `Initialize()`. -/
  init : Comm
  /-- Inserts a key-value pair `Insert(C, ⟨key, value⟩)`. -/
  insert : Comm → Key → Val → Comm

namespace KVC

variable {Key Val Comm : Type*}

/-- Sequentially inserts a list of key-value pairs into an existing commitment `c`. -/
@[expose] def insertAll (kvc : KVC Key Val Comm) : Comm → List (Key × Val) → Comm
  | c, [] => c
  | c, (k, v) :: xs => kvc.insertAll (kvc.insert c k v) xs

/-- Commits a list of key-value pairs starting from `kvc.init`. -/
@[expose] def commit (kvc : KVC Key Val Comm) (xs : List (Key × Val)) : Comm :=
  kvc.insertAll kvc.init xs

/-- `kvc.commit xs` equals `kvc.insertAll kvc.init xs`. -/
theorem commit_eq_insertAll (kvc : KVC Key Val Comm) (xs : List (Key × Val)) :
    kvc.commit xs = kvc.insertAll kvc.init xs := rfl

/-- `insertAll` distributes over list concatenation. -/
theorem insertAll_append (kvc : KVC Key Val Comm) :
    ∀ (c : Comm) (xs ys : List (Key × Val)),
      kvc.insertAll c (xs ++ ys) = kvc.insertAll (kvc.insertAll c xs) ys
  | _, [], _ => rfl
  | c, (k, v) :: xs, ys => by
    simp only [List.cons_append, insertAll]
    exact insertAll_append kvc (kvc.insert c k v) xs ys

/-- **Algorithm 3** (`alg:membershipQuery`, L734–743): verifies membership of `(k, v)` in `C`
using proof `P` by checking `C = Insert(P, (k, v))`. -/
@[expose] def member [DecidableEq Comm] (kvc : KVC Key Val Comm)
    (C P : Comm) (k : Key) (v : Val) : Bool :=
  decide (C = kvc.insert P k v)

end KVC

/-- **Additive / Increment-Only KVC semantics** (`KVC-Inc`, L800 & `Property 1`, L719–726):
each commitment uniquely represents a key-value map `Key → ℕ` (unset keys have value `0`),
`init` represents the zero map, `insert c k v` adds `v` to key `k`, and commitments are binding
(`eval` is injective). -/
structure IsAdditiveKVC {Key Comm : Type*} [DecidableEq Key]
    (kvc : KVC Key ℕ Comm) (eval : Comm → Key → ℕ) : Prop where
  /-- `init` commits to the all-zero map. -/
  eval_init : ∀ x, eval kvc.init x = 0
  /-- `insert c k v` increments key `k` by `v`. -/
  eval_insert : ∀ c k v x, eval (kvc.insert c k v) x = eval c x + if x = k then v else 0
  /-- Binding (`Property 1`): equal commitments represent equal key-value maps (and order
  independence holds). -/
  eval_injective : Function.Injective eval

/-- Canonical concrete instance of `IsAdditiveKVC` (proving non-vacuity). -/
@[expose] def canonicalAdditiveKVC (Key : Type*) [DecidableEq Key] : KVC Key ℕ (Key → ℕ) where
  init _ := 0
  insert f k v x := f x + if x = k then v else 0

/-- `canonicalAdditiveKVC` satisfies `IsAdditiveKVC`. -/
theorem isAdditiveKVC_canonical (Key : Type*) [DecidableEq Key] :
    IsAdditiveKVC (canonicalAdditiveKVC Key) id where
  eval_init _ := rfl
  eval_insert _ _ _ _ := rfl
  eval_injective _ _ h := h

/-- In an additive KVC, inserting value `0` leaves the commitment unchanged (`insert c k 0 = c`). -/
theorem IsAdditiveKVC.insert_zero {Key Comm : Type*} [DecidableEq Key]
    {kvc : KVC Key ℕ Comm} {eval : Comm → Key → ℕ}
    (h : IsAdditiveKVC kvc eval) (c : Comm) (k : Key) :
    kvc.insert c k 0 = c := by
  apply h.eval_injective
  funext x
  rw [h.eval_insert]
  split_ifs <;> omega

/-- Evaluating `insertAll` in an additive KVC sums the inserted values per key. -/
theorem IsAdditiveKVC.eval_insertAll {Key Comm : Type*} [DecidableEq Key]
    {kvc : KVC Key ℕ Comm} {eval : Comm → Key → ℕ}
    (h : IsAdditiveKVC kvc eval) :
    ∀ (c : Comm) (xs : List (Key × ℕ)) (x : Key),
      eval (kvc.insertAll c xs) x =
        eval c x + (xs.map (fun p ↦ if x = p.1 then p.2 else 0)).sum
  | _, [], _ => by simp [KVC.insertAll]
  | c, (k, v) :: xs, x => by
    simp only [KVC.insertAll, List.map_cons, List.sum_cons]
    rw [h.eval_insertAll (kvc.insert c k v) xs x, h.eval_insert]
    omega

/-- **Explicit-Key Disjoint-Insert KVC semantics** (`Property 1`, L719–726):
each valid commitment represents a partial map `Key → Option Val` (`some m`), where unset keys
(`none`) are distinguished from keys explicitly committed to `0` (`some 0`), duplicate-key
insertions transition to a conflict state (`none`), and commitments are binding (`eval` is
injective). -/
structure IsExplicitKeyKVC {Key Val Comm : Type*} [DecidableEq Key]
    (kvc : KVC Key Val Comm) (eval : Comm → Option (Key → Option Val)) : Prop where
  /-- `init` commits to the empty partial map. -/
  eval_init : eval kvc.init = some (fun _ ↦ none)
  /-- `insert c k v` binds `k ↦ some v` when `c` is valid and `k` is currently unset, and
  otherwise yields conflict (`none`). -/
  eval_insert : ∀ c k v,
    eval (kvc.insert c k v) =
      match eval c with
      | some m => if m k = none then some (Function.update m k (some v)) else none
      | none => none
  /-- Binding (`Property 1`): equal commitments represent equal states. -/
  eval_injective : Function.Injective eval

/-- Canonical concrete instance of `IsExplicitKeyKVC` (proving non-vacuity). -/
@[expose] def canonicalExplicitKeyKVC (Key Val : Type*) [DecidableEq Key] :
    KVC Key Val (Option (Key → Option Val)) where
  init := some (fun _ ↦ none)
  insert c k v :=
    match c with
    | some m => if m k = none then some (Function.update m k (some v)) else none
    | none => none

/-- `canonicalExplicitKeyKVC` satisfies `IsExplicitKeyKVC`. -/
theorem isExplicitKeyKVC_canonical (Key Val : Type*) [DecidableEq Key] :
    IsExplicitKeyKVC (canonicalExplicitKeyKVC Key Val) id where
  eval_init := rfl
  eval_insert _ _ _ := rfl
  eval_injective _ _ h := h

/-- Inserting a duplicate-free list of key-value pairs into a valid disjoint explicit-key KVC
produces the updated valid partial map. -/
theorem IsExplicitKeyKVC.eval_insertAll_of_disjoint {Key Val Comm : Type*} [DecidableEq Key]
    {kvc : KVC Key Val Comm} {eval : Comm → Option (Key → Option Val)}
    (h : IsExplicitKeyKVC kvc eval) :
    ∀ (c : Comm) (m : Key → Option Val) (xs : List (Key × Val)),
      eval c = some m →
      (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, m p.1 = none) →
      ∃ m', eval (kvc.insertAll c xs) = some m' ∧
        (∀ k, (∀ p ∈ xs, p.1 ≠ k) → m' k = m k) ∧
        (∀ p ∈ xs, m' p.1 = some p.2)
  | c, m, [], hc, _, _ => ⟨m, hc, fun _ _ ↦ rfl, fun _ hp ↦ absurd hp List.not_mem_nil⟩
  | c, m, (k, v) :: xs, hc, hnd, hdisj => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hmk : m k = none := hdisj (k, v) (List.mem_cons_self ..)
    have hstep : eval (kvc.insert c k v) = some (Function.update m k (some v)) := by
      simp only [h.eval_insert, hc, hmk, ↓reduceIte]
    have hdisj' : ∀ p ∈ xs, Function.update m k (some v) p.1 = none := by
      intro p hp
      have hne : p.1 ≠ k := fun hEq ↦ hnd.1 (List.mem_map.mpr ⟨p, hp, hEq⟩)
      rw [Function.update_of_ne hne]
      exact hdisj p (List.mem_cons_of_mem _ hp)
    obtain ⟨m', hm', hkeep, hset⟩ :=
      h.eval_insertAll_of_disjoint (kvc.insert c k v) (Function.update m k (some v)) xs
        hstep hnd.2 hdisj'
    refine ⟨m', hm', ?_, ?_⟩
    · intro x hx
      have hxne : x ≠ k := fun hEq ↦ hx (k, v) (List.mem_cons_self ..) hEq.symm
      rw [hkeep x (fun p hp ↦ hx p (List.mem_cons_of_mem _ hp)), Function.update_of_ne hxne]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [hkeep k (fun q hq hEq ↦ hnd.1 (List.mem_map.mpr ⟨q, hq, hEq⟩)),
          Function.update_self]
      · exact hset p hp'

/-- In an explicit-key KVC, once a commitment becomes invalid (`none`), any further insertions
remain invalid (`none`). -/
theorem IsExplicitKeyKVC.eval_insertAll_none {Key Val Comm : Type*} [DecidableEq Key]
    {kvc : KVC Key Val Comm} {eval : Comm → Option (Key → Option Val)}
    (h : IsExplicitKeyKVC kvc eval) :
    ∀ (c : Comm) (xs : List (Key × Val)),
      eval c = none → eval (kvc.insertAll c xs) = none
  | _, [], hc => hc
  | c, (k, v) :: xs, hc => by
    simp only [KVC.insertAll]
    apply h.eval_insertAll_none
    simp only [h.eval_insert, hc]

/-- If `eval (kvc.insertAll c xs) = some m'`, then every `(k, v) ∈ xs` is mapped to `some v`
in `m'`. -/
theorem IsExplicitKeyKVC.eval_insertAll_some_mem {Key Val Comm : Type*} [DecidableEq Key]
    {kvc : KVC Key Val Comm} {eval : Comm → Option (Key → Option Val)}
    (h : IsExplicitKeyKVC kvc eval) :
    ∀ (c : Comm) (xs : List (Key × Val)) (m' : Key → Option Val),
      eval (kvc.insertAll c xs) = some m' →
      ∀ p ∈ xs, m' p.1 = some p.2
  | _, [], _, _, _, hp => absurd hp List.not_mem_nil
  | c, (k, v) :: xs, m', hres, p, hp => by
    simp only [KVC.insertAll] at hres
    cases hstep : eval (kvc.insert c k v) with
    | none =>
      rw [h.eval_insertAll_none _ xs hstep] at hres
      cases hres
    | some m₁ =>
      have hmk : m₁ k = some v := by
        rw [h.eval_insert] at hstep
        cases hc : eval c with
        | none =>
          simp only [hc] at hstep
          cases hstep
        | some m₀ =>
          simp only [hc] at hstep
          split_ifs at hstep with h0
          cases hstep; exact Function.update_self k (some v) m₀
      rcases List.mem_cons.mp hp with rfl | hp'
      · have hpres : ∀ (c' : Comm) (ys : List (Key × Val)) (m₀ m₂ : Key → Option Val),
            eval c' = some m₀ → m₀ k = some v → eval (kvc.insertAll c' ys) = some m₂ →
            m₂ k = some v := by
          intro c' ys
          induction ys generalizing c' with
          | nil =>
            intro m₀ m₂ h1 h2 h3
            simp only [KVC.insertAll] at h3
            rw [h1] at h3; cases h3; exact h2
          | cons q qs ih =>
            intro m₀ m₂ h1 h2 h3
            simp only [KVC.insertAll] at h3
            cases hq : eval (kvc.insert c' q.1 q.2) with
            | none =>
              rw [h.eval_insertAll_none _ qs hq] at h3
              cases h3
            | some m_next =>
              simp only [h.eval_insert, h1] at hq
              split_ifs at hq with hq0
              cases hq
              have hne : k ≠ q.1 := by
                intro hEq; subst hEq; rw [h2] at hq0; cases hq0
              exact ih (kvc.insert c' q.1 q.2) (Function.update m₀ q.1 (some q.2)) m₂
                (by simp only [h.eval_insert, h1, hq0, ↓reduceIte])
                (by rw [Function.update_of_ne hne]; exact h2) h3
        exact hpres (kvc.insert c k v) xs m₁ m' hstep hmk hres
      · exact h.eval_insertAll_some_mem (kvc.insert c k v) xs m' hres p hp'

/-- **Algorithm 3 Completeness** (`alg:membershipQuery`, L730–743):
under an explicit-key binding KVC, if `P` commits `M \ {(k, v)}` and `C` commits `M`
(with `k` fresh in `P`), then `kvc.member C P k v = true`. -/
theorem KVC.member_complete_explicit {Key Val Comm : Type*} [DecidableEq Key] [DecidableEq Comm]
    {kvc : KVC Key Val Comm} {eval : Comm → Option (Key → Option Val)}
    (h : IsExplicitKeyKVC kvc eval) {C P : Comm} {m : Key → Option Val} {k : Key} {v : Val}
    (hP : eval P = some m) (hfresh : m k = none)
    (hC : eval C = some (Function.update m k (some v))) :
    kvc.member C P k v = true := by
  simp only [KVC.member, decide_eq_true_eq]
  apply h.eval_injective
  simp only [hC, h.eval_insert, hP, hfresh, ↓reduceIte]

/-- **Algorithm 3 Soundness** (`alg:membershipQuery`, L730–743):
under an explicit-key binding KVC, if `C` commits a valid map `m` and `kvc.member C P k v = true`,
then `(k, v)` truly belongs to `m` (`m k = some v`). -/
theorem KVC.member_sound_explicit {Key Val Comm : Type*} [DecidableEq Key] [DecidableEq Comm]
    {kvc : KVC Key Val Comm} {eval : Comm → Option (Key → Option Val)}
    (h : IsExplicitKeyKVC kvc eval) {C P : Comm} {m : Key → Option Val} {k : Key} {v : Val}
    (hC : eval C = some m) (hver : kvc.member C P k v = true) :
    m k = some v := by
  simp only [KVC.member, decide_eq_true_eq] at hver
  have h1 : eval (kvc.insertAll P [(k, v)]) = some m := by
    simpa [KVC.insertAll, ← hver] using hC
  exact h.eval_insertAll_some_mem P [(k, v)] m h1 (k, v) (List.mem_cons_self ..)


end Papers.arxiv_2401_10118
