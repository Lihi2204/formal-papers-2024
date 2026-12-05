module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berry Schoenmakers, "Amortized Analysis of
   Leftist Heaps", arXiv:2411.11051, https://arxiv.org/abs/2411.11051, DOI:
   https://doi.org/10.1007/978-3-031-75783-9_3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11051.Defs

import Mathlib.Tactic.Linarith

/-!
# Reachability of Leftist and Skew Heaps (Appendix A)

This module formalizes Appendix A of Berry Schoenmakers,
*Amortized Analysis of Leftist Heaps* (`arXiv:2411.11051`):

- Inductive characterization `Reachable s x` of heaps generated from `empty`, `single`, and
  `meld s`.
- **Lemma 2**: every rank-biased heap `x` admits a rank-biased heap `y`
  with `⟨⟩ ⋈ y = x`.
- **Theorem 3**: every rank-biased heap can be generated using `empty`,
  `single`, and `meld`.
- The analogous reachability theorems for weight-biased leftist heaps and skew heaps noted at the
  end of Appendix A (`main.tex:831`).
-/

public section

namespace Papers.arxiv_2411_11051

universe u

/-- A heap is `Reachable s x` if it can be generated from `empty`, `single`, and `meld s`
(Appendix A). -/
inductive Reachable {α : Type u} [LinearOrder α] (s : Strategy) : BinaryTree α → Prop
  /-- The empty heap is reachable. -/
  | empty : Reachable s empty
  /-- Every singleton heap `single a` is reachable. -/
  | single (a : α) : Reachable s (single a)
  /-- Melding two reachable heaps yields a reachable heap. -/
  | meld {x y : BinaryTree α} : Reachable s x → Reachable s y → Reachable s (meld s x y)

private theorem numNodes_pos_of_ne_nil {α : Type u} {t : BinaryTree α} (ht : t ≠ .nil) :
    0 < t.numNodes := by
  cases t with
  | nil => exact absurd rfl ht
  | node _ _ _ => simp

private theorem numNodes_eq_of_meld_nil {α : Type u} [LinearOrder α] {s : Strategy}
    {y t : BinaryTree α} (h : meld s .nil y = t) : y.numNodes = t.numNodes := by
  have hn := numNodes_meld s .nil y
  rw [h, BinaryTree.numNodes, zero_add] at hn
  exact hn.symm

private theorem heapMin_eq_of_meld_nil {α : Type u} [LinearOrder α] {s : Strategy}
    {y t : BinaryTree α} (h : meld s .nil y = t) : heapMin y = heapMin t := by
  have hm := heapMin_meld s .nil y
  rw [h, heapMin_nil, min_top_left] at hm
  exact hm.symm

private theorem reachable_of_meld_left_nil {α : Type u} [LinearOrder α] {s : Strategy}
    {P : BinaryTree α → Prop} {n : ℕ}
    (ih : ∀ m < n, ∀ z : BinaryTree α, z.numNodes = m → P z → Reachable s z)
    {a : α} {t u l r y : BinaryTree α}
    (hxn : (BinaryTree.node a t u).numNodes = n)
    (hr_pos : 0 < r.numNodes) (hsum : l.numNodes + r.numNodes = t.numNodes + u.numNodes)
    (hz : P (.node a l .nil)) (hy : P y)
    (hym : meld s .nil y = r)
    (har : (a : WithTop α) ≤ heapMin r)
    (hbal : bal s a l r = .node a t u) :
    Reachable s (.node a t u) := by
  have hz_sz : (BinaryTree.node a l .nil).numNodes < n := by
    simp only [BinaryTree.numNodes] at hxn ⊢; omega
  have hy_sz : y.numNodes < n := by
    have := numNodes_eq_of_meld_nil hym
    simp only [BinaryTree.numNodes] at hxn; omega
  have hcomb : meld s (.node a l .nil) y = .node a t u := by
    rw [meld_node_left s a l .nil y ((heapMin_eq_of_meld_nil hym) ▸ har), hym, hbal]
  rw [← hcomb]
  exact Reachable.meld (ih _ hz_sz (.node a l .nil) rfl hz) (ih _ hy_sz y rfl hy)

/-! ## Rank-biased reachability (Lemma 2 and Theorem 3) -/

/-- Melding `.nil` on the left preserves the rank of any rank-biased tree. -/
theorem rank_meld_nil_rankBiased {α : Type u} [LinearOrder α] {y : BinaryTree α}
    (hy : IsRankBiased y) : rank (meld .rankBiased .nil y) = rank y := by
  induction y with
  | nil => simp
  | node a t u _ ihu =>
    rcases isRankBiased_node_iff.mp hy with ⟨hru, _, hu⟩
    rw [meld_node_right .rankBiased .nil a t u (by simp), rank_bal_rankBiased, ihu hu,
      Nat.min_eq_right hru, rank_node]

/-- **Lemma 2** (`\label{lem:anyheap}`, Appendix A): For every rank-biased heap `x`, there exists
a rank-biased heap `y` such that `⟨⟩ ⋈ y = x`. -/
theorem lemma_exists_meld_nil_rankBiased {α : Type u} [LinearOrder α] {x : BinaryTree α}
    (hx : IsRankBiasedHeap x) :
    ∃ y : BinaryTree α, IsRankBiasedHeap y ∧ meld .rankBiased .nil y = x := by
  induction x with
  | nil => exact ⟨.nil, ⟨isHeap_nil, isRankBiased_nil⟩, meld_nil_nil .rankBiased⟩
  | node a t u iht ihu =>
    rcases hx with ⟨hheap, hrb⟩
    rcases isHeap_node_iff.mp hheap with ⟨hat, hau, htH, huH⟩
    rcases isRankBiased_node_iff.mp hrb with ⟨hru, htR, huR⟩
    by_cases heq : rank t = rank u
    · obtain ⟨z, hz, hzm⟩ := iht ⟨htH, htR⟩
      have hzr : rank z = rank t := by
        have := rank_meld_nil_rankBiased hz.2
        rw [hzm] at this
        exact this.symm
      have hzmin : heapMin z = heapMin t := heapMin_eq_of_meld_nil hzm
      refine ⟨.node a u z, ⟨?_, ?_⟩, ?_⟩
      · exact isHeap_node_iff.mpr ⟨hau, hzmin ▸ hat, huH, hz.1⟩
      · exact isRankBiased_node_iff.mpr ⟨by omega, huR, hz.2⟩
      · rw [meld_node_right .rankBiased .nil a u z (by simp), hzm]
        exact bal_rankBiased_of_le a (by omega)
    · have hlt : rank u < rank t := lt_of_le_of_ne hru (Ne.symm heq)
      obtain ⟨z, hz, hzm⟩ := ihu ⟨huH, huR⟩
      have hzr : rank z = rank u := by
        have := rank_meld_nil_rankBiased hz.2
        rw [hzm] at this
        exact this.symm
      have hzmin : heapMin z = heapMin u := heapMin_eq_of_meld_nil hzm
      refine ⟨.node a t z, ⟨?_, ?_⟩, ?_⟩
      · exact isHeap_node_iff.mpr ⟨hat, hzmin ▸ hau, htH, hz.1⟩
      · exact isRankBiased_node_iff.mpr ⟨by omega, htR, hz.2⟩
      · rw [meld_node_right .rankBiased .nil a t z (by simp), hzm]
        exact bal_rankBiased_of_gt a hlt

/-- **Theorem 3** (`\label{thm:anyheap}`, Appendix A): Any rank-biased heap can be generated using
`empty`, `single`, and `meld`. -/
theorem theorem_reachable_rankBiased {α : Type u} [LinearOrder α] {x : BinaryTree α}
    (hx : IsRankBiasedHeap x) : Reachable .rankBiased x := by
  suffices ∀ n : ℕ, ∀ x : BinaryTree α, x.numNodes = n → IsRankBiasedHeap x →
      Reachable .rankBiased x from this x.numNodes x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hxn hx
    cases x with
    | nil => exact Reachable.empty
    | node a t u =>
      rcases hx with ⟨hheap, hrb⟩
      rcases isHeap_node_iff.mp hheap with ⟨hat, hau, htH, huH⟩
      rcases isRankBiased_node_iff.mp hrb with ⟨hru, htR, huR⟩
      by_cases hu0 : u = .nil
      · subst hu0
        by_cases ht0 : t = .nil
        · subst ht0
          exact Reachable.single a
        · obtain ⟨y, hy, hym⟩ := lemma_exists_meld_nil_rankBiased ⟨htH, htR⟩
          have hy_sz : y.numNodes < n := by
            have := numNodes_eq_of_meld_nil hym
            simp only [BinaryTree.numNodes] at hxn; omega
          have hreach_y : Reachable .rankBiased y := ih y.numNodes hy_sz y rfl hy
          have hymin : heapMin y = heapMin t := heapMin_eq_of_meld_nil hym
          have hcomb : meld .rankBiased (single a) y = .node a t .nil := by
            rw [single_eq_node, meld_node_left .rankBiased a .nil .nil y (hymin ▸ hat), hym,
              bal_nil_left]
          rw [← hcomb]
          exact Reachable.meld (Reachable.single a) hreach_y
      · have hu_pos : 0 < u.numNodes := numNodes_pos_of_ne_nil hu0
        by_cases heq : rank t = rank u
        · have ht_ne : t ≠ .nil := by
            intro hnil
            have : rank u = 0 := by rw [← heq, hnil, rank_nil]
            exact hu0 (rank_eq_zero_iff.mp this)
          obtain ⟨y, hy, hym⟩ := lemma_exists_meld_nil_rankBiased ⟨htH, htR⟩
          exact reachable_of_meld_left_nil ih hxn (numNodes_pos_of_ne_nil ht_ne) (Nat.add_comm _ _)
            ⟨isHeap_node_iff.mpr ⟨hau, le_top, huH, isHeap_nil⟩,
             isRankBiased_node_iff.mpr ⟨Nat.zero_le _, huR, isRankBiased_nil⟩⟩
            hy hym hat (bal_rankBiased_of_le a (by omega))
        · have hlt : rank u < rank t := lt_of_le_of_ne hru (Ne.symm heq)
          obtain ⟨y, hy, hym⟩ := lemma_exists_meld_nil_rankBiased ⟨huH, huR⟩
          exact reachable_of_meld_left_nil ih hxn hu_pos rfl
            ⟨isHeap_node_iff.mpr ⟨hat, le_top, htH, isHeap_nil⟩,
             isRankBiased_node_iff.mpr ⟨Nat.zero_le _, htR, isRankBiased_nil⟩⟩
            hy hym hau (bal_rankBiased_of_gt a hlt)

/-! ## Analogous reachability for weight-biased heaps and skew heaps (Appendix A remark) -/

/-- For every weight-biased heap `x`, there exists a weight-biased heap `y` with `⟨⟩ ⋈ y = x`. -/
theorem lemma_exists_meld_nil_weightBiased {α : Type u} [LinearOrder α] {x : BinaryTree α}
    (hx : IsWeightBiasedHeap x) :
    ∃ y : BinaryTree α, IsWeightBiasedHeap y ∧ meld .weightBiased .nil y = x := by
  induction x with
  | nil => exact ⟨.nil, ⟨isHeap_nil, isWeightBiased_nil⟩, meld_nil_nil .weightBiased⟩
  | node a t u iht ihu =>
    rcases hx with ⟨hheap, hwb⟩
    rcases isHeap_node_iff.mp hheap with ⟨hat, hau, htH, huH⟩
    rcases isWeightBiased_node_iff.mp hwb with ⟨hwu, htW, huW⟩
    by_cases heq : t.numNodes = u.numNodes
    · obtain ⟨z, hz, hzm⟩ := iht ⟨htH, htW⟩
      have hzw : z.numNodes = t.numNodes := numNodes_eq_of_meld_nil hzm
      have hzmin : heapMin z = heapMin t := heapMin_eq_of_meld_nil hzm
      refine ⟨.node a u z, ⟨?_, ?_⟩, ?_⟩
      · exact isHeap_node_iff.mpr ⟨hau, hzmin ▸ hat, huH, hz.1⟩
      · exact isWeightBiased_node_iff.mpr ⟨by omega, huW, hz.2⟩
      · rw [meld_node_right .weightBiased .nil a u z (by simp), hzm]
        exact bal_weightBiased_of_le a (by omega)
    · have hlt : u.numNodes < t.numNodes := lt_of_le_of_ne hwu (Ne.symm heq)
      obtain ⟨z, hz, hzm⟩ := ihu ⟨huH, huW⟩
      have hzw : z.numNodes = u.numNodes := numNodes_eq_of_meld_nil hzm
      have hzmin : heapMin z = heapMin u := heapMin_eq_of_meld_nil hzm
      refine ⟨.node a t z, ⟨?_, ?_⟩, ?_⟩
      · exact isHeap_node_iff.mpr ⟨hat, hzmin ▸ hau, htH, hz.1⟩
      · exact isWeightBiased_node_iff.mpr ⟨by omega, htW, hz.2⟩
      · rw [meld_node_right .weightBiased .nil a t z (by simp), hzm]
        exact bal_weightBiased_of_gt a hlt

/-- Appendix A remark (`main.tex:831`): Any weight-biased heap can be generated using `empty`,
`single`, and `meld`. -/
theorem theorem_reachable_weightBiased {α : Type u} [LinearOrder α] {x : BinaryTree α}
    (hx : IsWeightBiasedHeap x) : Reachable .weightBiased x := by
  suffices ∀ n : ℕ, ∀ x : BinaryTree α, x.numNodes = n → IsWeightBiasedHeap x →
      Reachable .weightBiased x from this x.numNodes x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hxn hx
    cases x with
    | nil => exact Reachable.empty
    | node a t u =>
      rcases hx with ⟨hheap, hwb⟩
      rcases isHeap_node_iff.mp hheap with ⟨hat, hau, htH, huH⟩
      rcases isWeightBiased_node_iff.mp hwb with ⟨hwu, htW, huW⟩
      by_cases hu0 : u = .nil
      · subst hu0
        by_cases ht0 : t = .nil
        · subst ht0
          exact Reachable.single a
        · obtain ⟨y, hy, hym⟩ := lemma_exists_meld_nil_weightBiased ⟨htH, htW⟩
          have hy_sz : y.numNodes < n := by
            have := numNodes_eq_of_meld_nil hym
            simp only [BinaryTree.numNodes] at hxn; omega
          have hreach_y := ih _ hy_sz y rfl hy
          have hymin : heapMin y = heapMin t := heapMin_eq_of_meld_nil hym
          have hcomb : meld .weightBiased (single a) y = .node a t .nil := by
            rw [single_eq_node, meld_node_left .weightBiased a .nil .nil y (hymin ▸ hat), hym,
              bal_nil_left]
          rw [← hcomb]
          exact Reachable.meld (Reachable.single a) hreach_y
      · have hu_pos : 0 < u.numNodes := numNodes_pos_of_ne_nil hu0
        by_cases heq : t.numNodes = u.numNodes
        · obtain ⟨y, hy, hym⟩ := lemma_exists_meld_nil_weightBiased ⟨htH, htW⟩
          exact reachable_of_meld_left_nil ih hxn (by omega) (Nat.add_comm _ _)
            ⟨isHeap_node_iff.mpr ⟨hau, le_top, huH, isHeap_nil⟩,
             isWeightBiased_node_iff.mpr ⟨Nat.zero_le _, huW, isWeightBiased_nil⟩⟩
            hy hym hat (bal_weightBiased_of_le a (by omega))
        · have hlt : u.numNodes < t.numNodes := lt_of_le_of_ne hwu (Ne.symm heq)
          obtain ⟨y, hy, hym⟩ := lemma_exists_meld_nil_weightBiased ⟨huH, huW⟩
          exact reachable_of_meld_left_nil ih hxn hu_pos rfl
            ⟨isHeap_node_iff.mpr ⟨hat, le_top, htH, isHeap_nil⟩,
             isWeightBiased_node_iff.mpr ⟨Nat.zero_le _, htW, isWeightBiased_nil⟩⟩
            hy hym hau (bal_weightBiased_of_gt a hlt)

/-- For every min-heap `x`, there exists a min-heap `y` with `⟨⟩ ⋈_skew y = x`. -/
theorem lemma_exists_meld_nil_skew {α : Type u} [LinearOrder α] {x : BinaryTree α}
    (hx : IsHeap x) :
    ∃ y : BinaryTree α, IsHeap y ∧ meld .skew .nil y = x := by
  induction x with
  | nil => exact ⟨.nil, isHeap_nil, meld_nil_nil .skew⟩
  | node a t u iht _ =>
    rcases isHeap_node_iff.mp hx with ⟨hat, hau, htH, huH⟩
    obtain ⟨z, hz, hzm⟩ := iht htH
    have hzmin : heapMin z = heapMin t := heapMin_eq_of_meld_nil hzm
    refine ⟨.node a u z, isHeap_node_iff.mpr ⟨hau, hzmin ▸ hat, huH, hz⟩, ?_⟩
    rw [meld_node_right .skew .nil a u z (by simp), hzm, bal_skew]

/-- Appendix A remark (`main.tex:831`): Any min-heap can be generated as a skew heap using `empty`,
`single`, and `meld`. -/
theorem theorem_reachable_skew {α : Type u} [LinearOrder α] {x : BinaryTree α}
    (hx : IsHeap x) : Reachable .skew x := by
  suffices ∀ n : ℕ, ∀ x : BinaryTree α, x.numNodes = n → IsHeap x →
      Reachable .skew x from this x.numNodes x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hxn hx
    cases x with
    | nil => exact Reachable.empty
    | node a t u =>
      rcases isHeap_node_iff.mp hx with ⟨hat, hau, htH, huH⟩
      by_cases ht0 : t = .nil
      · subst ht0
        by_cases hu0 : u = .nil
        · subst hu0
          exact Reachable.single a
        · obtain ⟨y, hy, hym⟩ := lemma_exists_meld_nil_skew huH
          have hy_sz : y.numNodes < n := by
            have := numNodes_eq_of_meld_nil hym
            simp only [BinaryTree.numNodes] at hxn; omega
          have hreach_y := ih _ hy_sz y rfl hy
          have hymin : heapMin y = heapMin u := heapMin_eq_of_meld_nil hym
          have h1 : meld .skew (single a) y = .node a u .nil := by
            rw [single_eq_node, meld_node_left .skew a .nil .nil y (hymin ▸ hau), hym, bal_skew]
          have h2 : meld .skew empty (.node a u .nil) = .node a .nil u := by
            rw [empty_eq_nil, meld_node_right .skew .nil a u .nil (by simp), meld_nil_nil, bal_skew]
          rw [← h2, ← h1]
          exact Reachable.meld Reachable.empty (Reachable.meld (Reachable.single a) hreach_y)
      · obtain ⟨y, hy, hym⟩ := lemma_exists_meld_nil_skew htH
        exact reachable_of_meld_left_nil ih hxn (numNodes_pos_of_ne_nil ht0) (Nat.add_comm _ _)
          (isHeap_node_iff.mpr ⟨hau, le_top, huH, isHeap_nil⟩) hy hym hat (bal_skew a u t)

end Papers.arxiv_2411_11051
