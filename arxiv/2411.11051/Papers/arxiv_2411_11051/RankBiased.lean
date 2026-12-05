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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2411_11051.Defs
public import Papers.arxiv_2411_11051.WeightBiased

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amortized Analysis of Rank-Biased Leftist Heaps (Section 5 & Appendix B)

This module formalizes Section 5 and Appendix B of Berry Schoenmakers, *Amortized Analysis of
Leftist Heaps*
(`arXiv:2411.11051`):

- **Lemma 1**: the four rank and minor-rank inequalities for rank-biased
  heaps under `meld`, and the resulting amortized bounds for `Φ(x) = ‡x`.
- The family of rank-biased heaps `W_k = ⟨T_k, 0, U_k⟩` (`k ≥ 2`) built from perfect binary trees
  `B_k^a`, and `V_k = delmin W_k = T_k ⋈ U_k`, showing `†V_k = k`, `T[delmin](W_k) = 2k`,
  `A_†[delmin](W_k) = 2k - 1`, `A_‡[delmin](W_k) = 2k`, and `¬ IsWeightBiased (V_k)` (`k ≥ 3`).
- Verification of the Formalization Note for `main.tex:494–495`: `T_k`, `U_k`, and
  `⟨U_k, 0, T_k⟩` are weight-biased, whereas `W_k = ⟨T_k, 0, U_k⟩` is not weight-biased because
  `|T_k| = 2^(k+1) - 4 < 2^(k+1) - 2 = |U_k|`.
- The skewed view of binary trees (`X ≃ List (X × α)`) and the proof of **Equation (4)** for the
  unclipped potential `φ(t, u) = log_β(β|u| / (|t| + |u|))`.
-/

public section

namespace Papers.arxiv_2411_11051

universe u

/-! ## Lemma 1 and minor-rank potential bounds -/

/-- Lemma 1(i), first inequality: for a rank-biased tree `x`, `†x ≤ ‡x`. -/
theorem rank_le_minorRank_of_isRankBiased {α : Type u} {x : BinaryTree α}
    (hx : IsRankBiased x) : rank x ≤ minorRank x := by
  cases x with
  | nil => simp
  | node a t u =>
    have hru := (isRankBiased_node_iff.mp hx).1
    simp only [rank_node, minorRank_node]
    omega

/-- Lemma 1(i), second inequality: for a rank-biased tree `x`, `‡x ≤ log_2 |x| + 1`. -/
theorem minorRank_le_logb_two_add_one_of_isRankBiased {α : Type u} {x : BinaryTree α}
    (hx : IsRankBiased x) : (minorRank x : ℝ) ≤ Real.logb 2 (x.numLeaves : ℝ) + 1 := by
  cases x with
  | nil => simp
  | node a t u =>
    have ht := (isRankBiased_node_iff.mp hx).2.1
    have h1 := rank_le_logb_two_of_isRankBiased ht
    have h2 : Real.logb 2 (t.numLeaves : ℝ) ≤
        Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast t.numLeaves_pos) (by simp)
    simp only [minorRank_node, Nat.cast_add, Nat.cast_one]
    linarith

/-- Lemma 1(ii), lower bound: for rank-biased trees `x, y`, `min(†x, †y) ≤ †(x ⋈ y)`. -/
theorem min_rank_le_rank_meld_rankBiased {α : Type u} [LinearOrder α] {x y : BinaryTree α}
    (hx : IsRankBiased x) (hy : IsRankBiased y) :
    min (rank x) (rank y) ≤ rank (meld .rankBiased x y) := by
  fun_induction meld .rankBiased x y with
  | case1 => simp
  | case2 a t u ih => simp
  | case3 b t' u' ih => simp
  | case4 a t u b t' u' hab ih =>
    rcases isRankBiased_node_iff.mp hx with ⟨hru, _, hu⟩
    rw [rank_bal_rankBiased]
    have hih := ih hu hy
    simp only [rank_node] at hih ⊢
    omega
  | case5 a t u b t' u' hab ih =>
    rcases isRankBiased_node_iff.mp hy with ⟨hru', _, hu'⟩
    rw [rank_bal_rankBiased]
    have hih := ih hx hu'
    simp only [rank_node] at hih ⊢
    omega

/-- Lemma 1(ii), upper bound: `†(x ⋈ y) ≤ †x + †y` (for all binary trees `x, y`). -/
theorem rank_meld_rankBiased_le_add {α : Type u} [LinearOrder α] (x y : BinaryTree α) :
    rank (meld .rankBiased x y) ≤ rank x + rank y := by
  fun_induction meld .rankBiased x y with
  | case1 => simp
  | case2 a t u ih =>
    rw [rank_bal_rankBiased]
    simp only [rank_node, rank_nil] at ih ⊢
    omega
  | case3 b t' u' ih =>
    rw [rank_bal_rankBiased]
    simp only [rank_node, rank_nil] at ih ⊢
    omega
  | case4 a t u b t' u' hab ih =>
    rw [rank_bal_rankBiased]
    simp only [rank_node] at ih ⊢
    omega
  | case5 a t u b t' u' hab ih =>
    rw [rank_bal_rankBiased]
    simp only [rank_node] at ih ⊢
    omega

/-- Lemma 1(iii): `†(x ⋈ y) ≤ max(‡x, ‡y)`. -/
theorem rank_meld_rankBiased_le_max_minorRank {α : Type u} [LinearOrder α] (x y : BinaryTree α) :
    rank (meld .rankBiased x y) ≤ max (minorRank x) (minorRank y) := by
  cases x with
  | nil =>
    cases y with
    | nil => simp
    | node b t' u' =>
      rw [meld_node_right .rankBiased .nil b t' u' (by simp), rank_bal_rankBiased]
      simp only [minorRank_nil, minorRank_node]
      omega
  | node a t u =>
    cases y with
    | nil =>
      rw [meld_node_left .rankBiased a t u .nil le_top, rank_bal_rankBiased]
      simp only [minorRank_nil, minorRank_node]
      omega
    | node b t' u' =>
      by_cases hab : a ≤ b
      · rw [meld_node_left .rankBiased a t u (.node b t' u') (WithTop.coe_le_coe.mpr hab),
          rank_bal_rankBiased]
        simp only [minorRank_node]
        omega
      · rw [meld_node_right .rankBiased (.node a t u) b t' u'
            (fun h => hab (WithTop.coe_le_coe.mp h)), rank_bal_rankBiased]
        simp only [minorRank_node]
        omega

/-- Lemma 1(iv), lower bound: `min(‡x, ‡y) ≤ ‡(x ⋈ y)`. -/
theorem min_minorRank_le_minorRank_meld_rankBiased {α : Type u} [LinearOrder α]
    (x y : BinaryTree α) :
    min (minorRank x) (minorRank y) ≤ minorRank (meld .rankBiased x y) := by
  cases x with
  | nil => simp
  | node a t u =>
    cases y with
    | nil => simp
    | node b t' u' =>
      by_cases hab : a ≤ b
      · rw [meld_node_left .rankBiased a t u (.node b t' u') (WithTop.coe_le_coe.mpr hab),
          minorRank_bal_rankBiased]
        simp only [minorRank_node]
        omega
      · rw [meld_node_right .rankBiased (.node a t u) b t' u'
            (fun h => hab (WithTop.coe_le_coe.mp h)), minorRank_bal_rankBiased]
        simp only [minorRank_node]
        omega

/-- Lemma 1(iv), upper bound: for rank-biased trees `x, y`, `‡(x ⋈ y) ≤ ‡x + ‡y`. -/
theorem minorRank_meld_rankBiased_le_add {α : Type u} [LinearOrder α] {x y : BinaryTree α}
    (hx : IsRankBiased x) (hy : IsRankBiased y) :
    minorRank (meld .rankBiased x y) ≤ minorRank x + minorRank y := by
  cases x with
  | nil =>
    cases y with
    | nil => simp
    | node b t' u' =>
      rcases isRankBiased_node_iff.mp hy with ⟨hru', _, _⟩
      rw [meld_node_right .rankBiased .nil b t' u' (by simp), minorRank_bal_rankBiased]
      have h1 := rank_meld_rankBiased_le_add .nil u'
      simp only [rank_nil, minorRank_nil, minorRank_node] at h1 ⊢
      omega
  | node a t u =>
    cases y with
    | nil =>
      rcases isRankBiased_node_iff.mp hx with ⟨hru, _, _⟩
      rw [meld_node_left .rankBiased a t u .nil le_top, minorRank_bal_rankBiased]
      have h1 := rank_meld_rankBiased_le_add u .nil
      simp only [rank_nil, minorRank_nil, minorRank_node] at h1 ⊢
      omega
    | node b t' u' =>
      by_cases hab : a ≤ b
      · rcases isRankBiased_node_iff.mp hx with ⟨hru, _, _⟩
        have hy_le := rank_le_minorRank_of_isRankBiased hy
        rw [meld_node_left .rankBiased a t u (.node b t' u') (WithTop.coe_le_coe.mpr hab),
          minorRank_bal_rankBiased]
        have h1 := rank_meld_rankBiased_le_add u (.node b t' u')
        simp only [minorRank_node] at hy_le ⊢
        omega
      · rcases isRankBiased_node_iff.mp hy with ⟨hru', _, _⟩
        have hx_le := rank_le_minorRank_of_isRankBiased hx
        rw [meld_node_right .rankBiased (.node a t u) b t' u'
            (fun h => hab (WithTop.coe_le_coe.mp h)), minorRank_bal_rankBiased]
        have h1 := rank_meld_rankBiased_le_add (.node a t u) u'
        simp only [minorRank_node] at hx_le ⊢
        omega

/-- **Lemma 1** (`\label{lem:rankmeld}`, Section 5): Combined statement of properties (i)–(iv)
for rank-biased heaps `x` and `y`. -/
theorem lemma_rankMeld {α : Type u} [LinearOrder α] {x y : BinaryTree α}
    (hx : IsRankBiasedHeap x) (hy : IsRankBiasedHeap y) :
    (rank x ≤ minorRank x ∧ (minorRank x : ℝ) ≤ Real.logb 2 (x.numLeaves : ℝ) + 1) ∧
    (min (rank x) (rank y) ≤ rank (meld .rankBiased x y) ∧
      rank (meld .rankBiased x y) ≤ rank x + rank y) ∧
    (rank (meld .rankBiased x y) ≤ max (minorRank x) (minorRank y)) ∧
    (min (minorRank x) (minorRank y) ≤ minorRank (meld .rankBiased x y) ∧
      minorRank (meld .rankBiased x y) ≤ minorRank x + minorRank y) :=
  ⟨⟨rank_le_minorRank_of_isRankBiased hx.2, minorRank_le_logb_two_add_one_of_isRankBiased hx.2⟩,
   ⟨min_rank_le_rank_meld_rankBiased hx.2 hy.2, rank_meld_rankBiased_le_add x y⟩,
   rank_meld_rankBiased_le_max_minorRank x y,
   ⟨min_minorRank_le_minorRank_meld_rankBiased x y, minorRank_meld_rankBiased_le_add hx.2 hy.2⟩⟩

/-- Section 5 bound for `Φ(x) = ‡x`: `A_‡[meld](x, y) ≤ log_2 |x ⋈ y| + 1`. -/
theorem amortizedMeld_minorRank_le_logb_two_add_one {α : Type u} [LinearOrder α]
    {x y : BinaryTree α} (hx : IsRankBiased x) (hy : IsRankBiased y) :
    amortizedMeld (fun t => (minorRank t : ℝ)) .rankBiased x y ≤
      Real.logb 2 ((meld .rankBiased x y).numLeaves : ℝ) + 1 := by
  rw [amortizedMeld_eq]
  have h1 : (rank x : ℝ) ≤ (minorRank x : ℝ) := by
    exact_mod_cast rank_le_minorRank_of_isRankBiased hx
  have h2 : (rank y : ℝ) ≤ (minorRank y : ℝ) := by
    exact_mod_cast rank_le_minorRank_of_isRankBiased hy
  have h3 := minorRank_le_logb_two_add_one_of_isRankBiased (isRankBiased_meld hx hy)
  linarith

/-- Section 5 bound for `Φ(x) = ‡x`: `A_‡[delmin](x) ≤ 2 log_2 |x|`. -/
theorem amortizedDelmin_minorRank_le_two_mul_logb_two {α : Type u} [LinearOrder α]
    {x : BinaryTree α} (hx : IsRankBiased x) :
    amortizedDelmin (fun t => (minorRank t : ℝ)) .rankBiased x ≤
      2 * Real.logb 2 (x.numLeaves : ℝ) := by
  cases x with
  | nil => simp
  | node a t u =>
    rw [amortizedDelmin_node, minorRank_node, Nat.cast_add, Nat.cast_one]
    rcases isRankBiased_node_iff.mp hx with ⟨_, ht, hu⟩
    have h1 := rank_le_logb_two_of_isRankBiased hu
    have h2 : Real.logb 2 (u.numLeaves : ℝ) ≤
        Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast u.numLeaves_pos) (by simp)
    have h3 := minorRank_le_logb_two_add_one_of_isRankBiased (isRankBiased_meld ht hu)
    have h4 : Real.logb 2 ((meld .rankBiased t u).numLeaves : ℝ) ≤
        Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) := by
      refine Real.logb_le_logb_of_le (by norm_num)
        (by exact_mod_cast (meld .rankBiased t u).numLeaves_pos) ?_
      have := numLeaves_meld_add_one .rankBiased t u
      simp only [BinaryTree.numLeaves]
      exact_mod_cast (by omega : (meld .rankBiased t u).numLeaves ≤ t.numLeaves + u.numLeaves)
    linarith

/-! ## The rank-biased family `B_k^a`, `T_k`, `U_k`, `W_k`, and `V_k = delmin W_k` -/

/-- Perfect binary tree `B_k^a` of height `k` with all nodes labeled `a` (Section 5). -/
@[expose] def perfectTree {α : Type u} (a : α) : ℕ → BinaryTree α
  | 0 => .nil
  | k + 1 => .node a (perfectTree a k) (perfectTree a k)

@[simp] theorem perfectTree_zero {α : Type u} (a : α) : perfectTree a 0 = .nil := rfl

@[simp] theorem perfectTree_succ {α : Type u} (a : α) (k : ℕ) :
    perfectTree a (k + 1) = .node a (perfectTree a k) (perfectTree a k) := rfl

@[simp] theorem rank_perfectTree {α : Type u} (a : α) (k : ℕ) :
    rank (perfectTree a k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] theorem numLeaves_perfectTree {α : Type u} (a : α) (k : ℕ) :
    (perfectTree a k).numLeaves = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih, pow_succ]; omega

theorem heapMin_perfectTree_succ {α : Type u} (a : α) (k : ℕ) :
    heapMin (perfectTree a (k + 1)) = (a : WithTop α) := rfl

theorem isHeap_perfectTree {α : Type u} [Preorder α] (a : α) (k : ℕ) :
    IsHeap (perfectTree a k) := by
  induction k with
  | zero => exact isHeap_nil
  | succ k ih =>
    refine isHeap_node_iff.mpr ⟨?_, ?_, ih, ih⟩
    · cases k <;> simp
    · cases k <;> simp

theorem isRankBiased_perfectTree {α : Type u} (a : α) (k : ℕ) :
    IsRankBiased (perfectTree a k) := by
  induction k with
  | zero => exact isRankBiased_nil
  | succ k ih => exact isRankBiased_node_iff.mpr ⟨le_rfl, ih, ih⟩

theorem isWeightBiased_perfectTree {α : Type u} (a : α) (k : ℕ) :
    IsWeightBiased (perfectTree a k) := by
  induction k with
  | zero => exact isWeightBiased_nil
  | succ k ih => exact isWeightBiased_node_iff.mpr ⟨le_rfl, ih, ih⟩

/-- Trees `T_k` for `k ≥ 2` (Section 5): `T_2 = ⟨⟨0⟩, 0, ⟨2⟩⟩`, `T_k = ⟨B_k^0, 0, T_{k-1}⟩`. -/
@[expose] def treeT : ℕ → BinaryTree ℕ
  | 0 | 1 | 2 => .node 0 (single 0) (single 2)
  | k + 3 => .node 0 (perfectTree 0 (k + 3)) (treeT (k + 2))

/-- Trees `U_k` for `k ≥ 2` (Section 5): `U_2 = ⟨B_2^1, 1, ⟨1⟩⟩`, `U_k = ⟨B_k^1, 1, U_{k-1}⟩`. -/
@[expose] def treeU : ℕ → BinaryTree ℕ
  | 0 | 1 | 2 => .node 1 (perfectTree 1 2) (single 1)
  | k + 3 => .node 1 (perfectTree 1 (k + 3)) (treeU (k + 2))

/-- Trees `W_k = ⟨T_k, 0, U_k⟩` for `k ≥ 2` (Section 5). -/
@[expose] def treeW (k : ℕ) : BinaryTree ℕ :=
  .node 0 (treeT k) (treeU k)

/-- Trees `V_k = delmin W_k = T_k ⋈_rank U_k` for `k ≥ 2` (Section 5). -/
@[expose] def treeV (k : ℕ) : BinaryTree ℕ :=
  delmin .rankBiased (treeW k)

theorem treeT_two : treeT 2 = .node 0 (single 0) (single 2) := rfl

theorem treeT_succ {k : ℕ} (hk : 2 ≤ k) :
    treeT (k + 1) = .node 0 (perfectTree 0 (k + 1)) (treeT k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m + 1 = m + 3 by omega, treeT, show m + 2 = 2 + m by omega]

theorem treeU_two : treeU 2 = .node 1 (perfectTree 1 2) (single 1) := rfl

theorem treeU_succ {k : ℕ} (hk : 2 ≤ k) :
    treeU (k + 1) = .node 1 (perfectTree 1 (k + 1)) (treeU k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m + 1 = m + 3 by omega, treeU, show m + 2 = 2 + m by omega]

@[simp] theorem heapMin_treeT (k : ℕ) : heapMin (treeT k) = (0 : WithTop ℕ) := by
  rcases k with _ | _ | _ | k <;> rfl

@[simp] theorem heapMin_treeU (k : ℕ) : heapMin (treeU k) = (1 : WithTop ℕ) := by
  rcases k with _ | _ | _ | k <;> rfl

theorem rank_treeT {k : ℕ} (hk : 2 ≤ k) : rank (treeT k) = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeT_succ (by omega), rank_node, ih]

theorem rank_treeU {k : ℕ} (hk : 2 ≤ k) : rank (treeU k) = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeU_succ (by omega), rank_node, ih]

theorem rank_treeW {k : ℕ} (hk : 2 ≤ k) : rank (treeW k) = k + 1 := by
  simp [treeW, rank_treeU hk]

theorem minorRank_treeW {k : ℕ} (hk : 2 ≤ k) : minorRank (treeW k) = k + 1 := by
  simp [treeW, rank_treeT hk]

theorem numLeaves_treeT {k : ℕ} (hk : 2 ≤ k) : (treeT k).numLeaves = 2 ^ (k + 1) - 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeT_succ (by omega), BinaryTree.numLeaves,
      numLeaves_perfectTree, ih]
    have hpow : 4 ≤ 2 ^ (2 + m + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 + m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 2 + m + 1 + 1 = (2 + m + 1) + 1 by omega, pow_succ]
    omega

theorem numLeaves_treeU {k : ℕ} (hk : 2 ≤ k) : (treeU k).numLeaves = 2 ^ (k + 1) - 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeU_succ (by omega), BinaryTree.numLeaves,
      numLeaves_perfectTree, ih]
    have hpow : 2 ≤ 2 ^ (2 + m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 + m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 2 + m + 1 + 1 = (2 + m + 1) + 1 by omega, pow_succ]
    omega

theorem numLeaves_treeW {k : ℕ} (hk : 2 ≤ k) : (treeW k).numLeaves = 2 ^ (k + 2) - 6 := by
  rw [treeW, BinaryTree.numLeaves, numLeaves_treeT hk, numLeaves_treeU hk]
  have hpow : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
  omega

theorem isHeap_treeT {k : ℕ} (hk : 2 ≤ k) : IsHeap (treeT k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    rw [treeT_two]
    refine isHeap_node_iff.mpr ⟨?_, ?_, isHeap_single 0, isHeap_single 2⟩ <;> simp
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeT_succ (by omega)]
    exact isHeap_node_iff.mpr ⟨by rw [heapMin_perfectTree_succ],
      by rw [heapMin_treeT]; exact le_rfl, isHeap_perfectTree 0 _, ih⟩

theorem isHeap_treeU {k : ℕ} (hk : 2 ≤ k) : IsHeap (treeU k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    rw [treeU_two]
    exact isHeap_node_iff.mpr ⟨by rw [heapMin_perfectTree_succ], by simp,
      isHeap_perfectTree 1 2, isHeap_single 1⟩
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeU_succ (by omega)]
    exact isHeap_node_iff.mpr ⟨by rw [heapMin_perfectTree_succ],
      by rw [heapMin_treeU]; exact le_rfl, isHeap_perfectTree 1 _, ih⟩

theorem isRankBiased_treeT {k : ℕ} (hk : 2 ≤ k) : IsRankBiased (treeT k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    rw [treeT_two]
    exact isRankBiased_node_iff.mpr ⟨by simp, isRankBiased_single 0, isRankBiased_single 2⟩
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeT_succ (by omega)]
    exact isRankBiased_node_iff.mpr
      ⟨by rw [rank_perfectTree, rank_treeT (by omega)]; omega, isRankBiased_perfectTree 0 _, ih⟩

theorem isRankBiased_treeU {k : ℕ} (hk : 2 ≤ k) : IsRankBiased (treeU k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    rw [treeU_two]
    exact isRankBiased_node_iff.mpr ⟨by simp, isRankBiased_perfectTree 1 2, isRankBiased_single 1⟩
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeU_succ (by omega)]
    exact isRankBiased_node_iff.mpr
      ⟨by rw [rank_perfectTree, rank_treeU (by omega)]; omega, isRankBiased_perfectTree 1 _, ih⟩

/-- Section 5: `W_k` is a rank-biased leftist heap for every `k ≥ 2`. -/
theorem isRankBiasedHeap_treeW {k : ℕ} (hk : 2 ≤ k) : IsRankBiasedHeap (treeW k) := by
  refine ⟨?_, ?_⟩
  · exact isHeap_node_iff.mpr ⟨by rw [heapMin_treeT]; exact le_rfl,
      by rw [heapMin_treeU]; decide, isHeap_treeT hk, isHeap_treeU hk⟩
  · exact isRankBiased_node_iff.mpr
      ⟨by rw [rank_treeT hk, rank_treeU hk], isRankBiased_treeT hk, isRankBiased_treeU hk⟩

/-- `T_k` is weight-biased for all `k ≥ 2`. -/
theorem isWeightBiased_treeT {k : ℕ} (hk : 2 ≤ k) : IsWeightBiased (treeT k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    rw [treeT_two]
    exact isWeightBiased_node_iff.mpr ⟨by simp, isWeightBiased_single 0, isWeightBiased_single 2⟩
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeT_succ (by omega)]
    refine isWeightBiased_node_iff.mpr ⟨?_, isWeightBiased_perfectTree 0 _, ih⟩
    have h1 := (treeT (2 + m)).numLeaves_eq_numNodes_succ
    have h2 := (perfectTree 0 (2 + m + 1)).numLeaves_eq_numNodes_succ
    rw [numLeaves_treeT (by omega)] at h1
    rw [numLeaves_perfectTree] at h2
    omega

/-- `U_k` is weight-biased for all `k ≥ 2`. -/
theorem isWeightBiased_treeU {k : ℕ} (hk : 2 ≤ k) : IsWeightBiased (treeU k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    rw [treeU_two]
    refine isWeightBiased_node_iff.mpr
      ⟨by decide, isWeightBiased_perfectTree 1 2, isWeightBiased_single 1⟩
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeU_succ (by omega)]
    refine isWeightBiased_node_iff.mpr ⟨?_, isWeightBiased_perfectTree 1 _, ih⟩
    have h1 := (treeU (2 + m)).numLeaves_eq_numNodes_succ
    have h2 := (perfectTree 1 (2 + m + 1)).numLeaves_eq_numNodes_succ
    rw [numLeaves_treeU (by omega)] at h1
    rw [numLeaves_perfectTree] at h2
    omega

/-- Formalization Note witness (`main.tex:494–495`): `W_k = ⟨T_k, 0, U_k⟩` is **not**
weight-biased for any `k ≥ 2`, because `#T_k = 2^(k+1) - 5 < 2^(k+1) - 3 = #U_k`. -/
theorem not_isWeightBiased_treeW {k : ℕ} (hk : 2 ≤ k) : ¬ IsWeightBiased (treeW k) := by
  intro hwb
  have hle := (isWeightBiased_node_iff.mp hwb).1
  have hT := (treeT k).numLeaves_eq_numNodes_succ
  have hU := (treeU k).numLeaves_eq_numNodes_succ
  rw [numLeaves_treeT hk] at hT
  rw [numLeaves_treeU hk] at hU
  have hpow : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Swapping the two root subtrees of `W_k` to `⟨U_k, 0, T_k⟩` produces a weight-biased heap. -/
theorem isWeightBiased_treeW_swapped {k : ℕ} (hk : 2 ≤ k) :
    IsWeightBiased (.node 0 (treeU k) (treeT k)) := by
  refine isWeightBiased_node_iff.mpr ⟨?_, isWeightBiased_treeU hk, isWeightBiased_treeT hk⟩
  have hT := (treeT k).numLeaves_eq_numNodes_succ
  have hU := (treeU k).numLeaves_eq_numNodes_succ
  rw [numLeaves_treeT hk] at hT
  rw [numLeaves_treeU hk] at hU
  omega

/-! ## Explicit structure of `V_k = T_k ⋈_rank U_k` and Section 5 rank/cost results -/

/-- Auxiliary tree `S_k := ⟨2⟩ ⋈_rank U_k` appearing in Appendix B (`U'_k ++ [⟨[2], 1⟩]`). -/
private def treeS (k : ℕ) : BinaryTree ℕ :=
  meld .rankBiased (single 2) (treeU k)

private theorem meld_single_two_single_one :
    meld .rankBiased (single 2) (single 1) = .node 1 (single 2) .nil := by
  rw [single_eq_node (1 : ℕ),
    meld_node_right .rankBiased (single 2) 1 .nil .nil (by simp),
    meld_single_nil .rankBiased 2, bal_nil_left]

private theorem treeS_two :
    treeS 2 = .node 1 (perfectTree 1 2) (.node 1 (single 2) .nil) := by
  unfold treeS
  rw [treeU_two, meld_node_right .rankBiased (single 2) 1 (perfectTree 1 2) (single 1) (by simp),
    meld_single_two_single_one]
  have hgt : rank (.node 1 (single 2) .nil) < rank (perfectTree 1 2) := by
    rw [rank_perfectTree]; simp
  exact bal_rankBiased_of_gt 1 hgt

private theorem rank_treeS {k : ℕ} (hk : 2 ≤ k) : rank (treeS k) = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => rw [add_zero, treeS_two]; rfl
  | succ m ih =>
    have hm : 2 ≤ 2 + m := by omega
    have hstep : treeS (2 + m + 1) = .node 1 (perfectTree 1 (2 + m + 1)) (treeS (2 + m)) := by
      unfold treeS
      rw [treeU_succ hm, meld_node_right .rankBiased (single 2) 1 _ _ (by simp)]
      change bal .rankBiased 1 (perfectTree 1 (2 + m + 1)) (treeS (2 + m)) = _
      have hgt : rank (treeS (2 + m)) < rank (perfectTree 1 (2 + m + 1)) := by
        rw [rank_perfectTree, ih]; omega
      exact bal_rankBiased_of_gt 1 hgt
    rw [show 2 + (m + 1) = 2 + m + 1 by omega, hstep, rank_node, ih]

private theorem treeS_succ {k : ℕ} (hk : 2 ≤ k) :
    treeS (k + 1) = .node 1 (perfectTree 1 (k + 1)) (treeS k) := by
  unfold treeS
  rw [treeU_succ hk, meld_node_right .rankBiased (single 2) 1 _ _ (by simp)]
  change bal .rankBiased 1 (perfectTree 1 (k + 1)) (treeS k) = _
  have hgt : rank (treeS k) < rank (perfectTree 1 (k + 1)) := by
    rw [rank_perfectTree, rank_treeS hk]; omega
  exact bal_rankBiased_of_gt 1 hgt

private theorem numLeaves_treeS {k : ℕ} (hk : 2 ≤ k) :
    (treeS k).numLeaves = 2 ^ (k + 1) - 1 := by
  unfold treeS
  have h := numLeaves_meld_add_one .rankBiased (single 2) (treeU k)
  rw [numLeaves_single, numLeaves_treeU hk] at h
  have hpow : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem meld_treeT_two_treeU {k : ℕ} (hk : 2 ≤ k) :
    meld .rankBiased (treeT 2) (treeU k) = .node 0 (treeS k) (single 0) := by
  rw [treeT_two, meld_node_left .rankBiased 0 (single 0) (single 2) (treeU k)
    (by rw [heapMin_treeU]; decide)]
  change bal .rankBiased 0 (single 0) (treeS k) = _
  have hle : rank (single 0) ≤ rank (treeS k) := by
    rw [rank_single, rank_treeS hk]; omega
  exact bal_rankBiased_of_le 0 hle

private theorem rank_meld_treeT_treeU {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    rank (meld .rankBiased (treeT m) (treeU k)) = m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction j with
  | zero =>
    rw [add_zero, meld_treeT_two_treeU hk]
    rfl
  | succ j ih =>
    have hj : 2 ≤ 2 + j := by omega
    rw [show 2 + (j + 1) = (2 + j) + 1 by omega, treeT_succ hj,
      meld_node_left .rankBiased 0 _ _ (treeU k) (by rw [heapMin_treeU]; decide),
      rank_bal_rankBiased, rank_perfectTree, ih]
    omega

private theorem meld_treeT_succ_treeU {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    meld .rankBiased (treeT (m + 1)) (treeU k) =
      .node 0 (perfectTree 0 (m + 1)) (meld .rankBiased (treeT m) (treeU k)) := by
  rw [treeT_succ hm,
    meld_node_left .rankBiased 0 _ _ (treeU k) (by rw [heapMin_treeU]; decide)]
  have hgt : rank (meld .rankBiased (treeT m) (treeU k)) < rank (perfectTree 0 (m + 1)) := by
    rw [rank_perfectTree, rank_meld_treeT_treeU hm hk]; omega
  exact bal_rankBiased_of_gt 0 hgt

/-- Section 5: `†V_k = k` for all `k ≥ 2`. -/
theorem rank_treeV {k : ℕ} (hk : 2 ≤ k) : rank (treeV k) = k :=
  rank_meld_treeT_treeU hk hk

/-- Section 5: `‡V_k = k + 1` for all `k ≥ 2`. -/
theorem minorRank_treeV {k : ℕ} (hk : 2 ≤ k) : minorRank (treeV k) = k + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  cases m with
  | zero =>
    rw [add_zero, treeV, treeW, delmin_node, meld_treeT_two_treeU le_rfl, minorRank_node,
      rank_treeS le_rfl]
  | succ m =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeV, treeW, delmin_node,
      meld_treeT_succ_treeU (by omega) (by omega), minorRank_node, rank_perfectTree]

/-- Section 5: `T[delmin](W_k) = 2k` for all `k ≥ 2`. -/
theorem delminCost_treeW {k : ℕ} (hk : 2 ≤ k) : delminCost (treeW k) = 2 * k := by
  rw [treeW, delminCost_node, rank_treeT hk, rank_treeU hk]
  omega

/-- Section 5 (`main.tex:500`): For `Φ(x) = †x`, `A[delmin](W_k) = 2k - 1` for all `k ≥ 2`. -/
theorem amortizedDelmin_rank_treeW {k : ℕ} (hk : 2 ≤ k) :
    amortizedDelmin (fun t => (rank t : ℝ)) .rankBiased (treeW k) = 2 * (k : ℝ) - 1 := by
  rw [treeW, amortizedDelmin_node]
  change (rank (treeT k) : ℝ) + (rank (treeU k) : ℝ) + (rank (treeV k) : ℝ) -
    (rank (treeW k) : ℝ) = _
  rw [rank_treeT hk, rank_treeU hk, rank_treeV hk, rank_treeW hk]
  push_cast
  ring

/-- Section 5: For `Φ(x) = ‡x`, `A[delmin](W_k) = 2k` for all `k ≥ 2`. -/
theorem amortizedDelmin_minorRank_treeW {k : ℕ} (hk : 2 ≤ k) :
    amortizedDelmin (fun t => (minorRank t : ℝ)) .rankBiased (treeW k) = 2 * (k : ℝ) := by
  rw [treeW, amortizedDelmin_node]
  change (rank (treeT k) : ℝ) + (rank (treeU k) : ℝ) + (minorRank (treeV k) : ℝ) -
    (minorRank (treeW k) : ℝ) = _
  rw [rank_treeT hk, rank_treeU hk, minorRank_treeV hk, minorRank_treeW hk]
  push_cast
  ring

/-- Section 5 (`main.tex:529`): `V_k` is not weight-biased for `k ≥ 3`. -/
theorem not_isWeightBiased_treeV {k : ℕ} (hk : 3 ≤ k) : ¬ IsWeightBiased (treeV k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  intro hwb
  have hvk : treeV (3 + m) =
      .node 0 (perfectTree 0 (3 + m)) (meld .rankBiased (treeT (2 + m)) (treeU (3 + m))) := by
    rw [treeV, treeW, delmin_node, show 3 + m = (2 + m) + 1 by omega]
    exact meld_treeT_succ_treeU (by omega) (by omega)
  rw [hvk] at hwb
  have hle := (isWeightBiased_node_iff.mp hwb).1
  have hleft := (perfectTree 0 (3 + m)).numLeaves_eq_numNodes_succ
  have hright := (meld .rankBiased (treeT (2 + m)) (treeU (3 + m))).numLeaves_eq_numNodes_succ
  have hsum := numLeaves_meld_add_one .rankBiased (treeT (2 + m)) (treeU (3 + m))
  rw [numLeaves_perfectTree] at hleft
  rw [numLeaves_treeT (by omega), numLeaves_treeU (by omega)] at hsum
  have hpow : 8 ≤ 2 ^ (3 + m) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow2 : 2 ^ (3 + m + 1) = 2 * 2 ^ (3 + m) := by rw [pow_succ]; omega
  rw [show 2 + m + 1 = 3 + m by omega] at hsum
  omega

/-- For `k = 2`, `V_2` is weight-biased (while `V_k` fails weight-biasedness for all `k ≥ 3`). -/
theorem isWeightBiased_treeV_two : IsWeightBiased (treeV 2) := by
  rw [treeV, treeW, delmin_node, meld_treeT_two_treeU le_rfl, treeS_two]
  refine isWeightBiased_node_iff.mpr ⟨by decide, ?_, isWeightBiased_single 0⟩
  refine isWeightBiased_node_iff.mpr ⟨by decide, isWeightBiased_perfectTree 1 2, ?_⟩
  exact isWeightBiased_node_iff.mpr ⟨by decide, isWeightBiased_single 2, isWeightBiased_nil⟩

/-! ## Appendix B: Skewed view of binary trees and Proof of Equation (4) -/

/-- Skewed view of a binary tree (`X = [X × A]`, Appendix B): exposes the rightmost path as a list
of `(leftSubtree, rootValue)` pairs. -/
def toSkewed {α : Type u} : BinaryTree α → List (BinaryTree α × α)
  | .nil => []
  | .node a t u => (t, a) :: toSkewed u

/-- Inverse of `toSkewed`, rebuilding a binary tree from its skewed list representation. -/
def ofSkewed {α : Type u} : List (BinaryTree α × α) → BinaryTree α
  | [] => .nil
  | (t, a) :: rest => .node a t (ofSkewed rest)

/-- Round-trip identity `ofSkewed (toSkewed x) = x` (Appendix B). -/
@[simp] theorem ofSkewed_toSkewed {α : Type u} (x : BinaryTree α) :
    ofSkewed (toSkewed x) = x := by
  induction x with
  | nil => rfl
  | node a t u _ ihu => simp [toSkewed, ofSkewed, ihu]

/-- Round-trip identity `toSkewed (ofSkewed xs) = xs` (Appendix B). -/
@[simp] theorem toSkewed_ofSkewed {α : Type u} (xs : List (BinaryTree α × α)) :
    toSkewed (ofSkewed xs) = xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨t, a⟩
    simp [ofSkewed, toSkewed, ih]

/-- The unclipped node potential `f(|t|, |u|) = log_β (β |u| / (|t| + |u|))` of Section 5 and
Appendix B (`main.tex:532, 851`). -/
noncomputable def unclippedPairPot {α : Type u} (t u : BinaryTree α) : ℝ :=
  Real.logb betaBase (betaBase * (u.numLeaves : ℝ) / ((t.numLeaves : ℝ) + (u.numLeaves : ℝ)))

/-- The unclipped tree potential `Φ` of Section 5 and Appendix B (`main.tex:532–536, 851–880`). -/
noncomputable def unclippedPotential {α : Type u} : BinaryTree α → ℝ
  | .nil => 0
  | .node _ t u => unclippedPotential t + unclippedPairPot t u + unclippedPotential u

@[simp] theorem unclippedPotential_nil {α : Type u} :
    unclippedPotential (.nil : BinaryTree α) = 0 := by
  rw [unclippedPotential]

@[simp] theorem unclippedPotential_node {α : Type u} (a : α) (t u : BinaryTree α) :
    unclippedPotential (.node a t u) =
      unclippedPotential t + unclippedPairPot t u + unclippedPotential u := by
  rw [unclippedPotential]

private theorem unclippedPairPot_sub {α : Type u} (t₁ u₁ t₂ u₂ : BinaryTree α) :
    unclippedPairPot t₁ u₁ - unclippedPairPot t₂ u₂ =
      Real.logb betaBase
        (((u₁.numLeaves : ℝ) * ((t₂.numLeaves : ℝ) + (u₂.numLeaves : ℝ))) /
         (((t₁.numLeaves : ℝ) + (u₁.numLeaves : ℝ)) * (u₂.numLeaves : ℝ))) := by
  have ht₁ : (0 : ℝ) < t₁.numLeaves := by exact_mod_cast t₁.numLeaves_pos
  have hu₁ : (0 : ℝ) < u₁.numLeaves := by exact_mod_cast u₁.numLeaves_pos
  have ht₂ : (0 : ℝ) < t₂.numLeaves := by exact_mod_cast t₂.numLeaves_pos
  have hu₂ : (0 : ℝ) < u₂.numLeaves := by exact_mod_cast u₂.numLeaves_pos
  have h1 : 0 < betaBase * (u₁.numLeaves : ℝ) / ((t₁.numLeaves : ℝ) + (u₁.numLeaves : ℝ)) :=
    div_pos (mul_pos betaBase_pos hu₁) (add_pos ht₁ hu₁)
  have h2 : 0 < betaBase * (u₂.numLeaves : ℝ) / ((t₂.numLeaves : ℝ) + (u₂.numLeaves : ℝ)) :=
    div_pos (mul_pos betaBase_pos hu₂) (add_pos ht₂ hu₂)
  unfold unclippedPairPot
  rw [← Real.logb_div (ne_of_gt h1) (ne_of_gt h2)]
  congr 1
  field_simp [ne_of_gt betaBase_pos, ne_of_gt (add_pos ht₁ hu₁),
    ne_of_gt (add_pos ht₂ hu₂), ne_of_gt hu₂]

private theorem two_pow_ge_eight {k : ℕ} (hk : 2 ≤ k) : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
  have h : 8 ≤ 2 ^ (k + 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h

/-- Telescoping sum along `U'_k ++ [1]` (Appendix B):
`Φ(S_k) - Φ(U_k) - Φ(⟨2⟩) = log_β ((2^(k+1) - 2) / (2^(k+1) - 1))`. -/
private theorem unclippedPotential_treeS_sub_treeU {k : ℕ} (hk : 2 ≤ k) :
    unclippedPotential (treeS k) - unclippedPotential (treeU k) - unclippedPotential (single 2) =
      Real.logb betaBase (((2 : ℝ) ^ (k + 1) - 2) / ((2 : ℝ) ^ (k + 1) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    rw [add_zero, treeS_two, treeU_two]
    have hs1 : unclippedPotential (single (1 : ℕ)) =
        unclippedPairPot (.nil : BinaryTree ℕ) .nil := by
      rw [single_eq_node, unclippedPotential_node, unclippedPotential_nil, zero_add, add_zero]
    have hdiff :
        unclippedPotential (.node 1 (perfectTree 1 2) (.node 1 (single 2) .nil)) -
          unclippedPotential (.node 1 (perfectTree 1 2) (single 1)) -
          unclippedPotential (single 2) =
        (unclippedPairPot (perfectTree 1 2) (.node 1 (single 2) .nil) -
          unclippedPairPot (perfectTree 1 2) (single 1)) +
        (unclippedPairPot (single 2) .nil - unclippedPairPot (.nil : BinaryTree ℕ) .nil) := by
      simp only [unclippedPotential_node, unclippedPotential_nil, hs1]
      ring
    rw [hdiff, unclippedPairPot_sub, unclippedPairPot_sub]
    have hlv1 : (perfectTree (1 : ℕ) 2).numLeaves = 4 := by decide
    have hlv2 : (BinaryTree.node (1 : ℕ) (single 2) .nil).numLeaves = 3 := by decide
    have hlv3 : (single (1 : ℕ)).numLeaves = 2 := rfl
    have hlv4 : (single (2 : ℕ)).numLeaves = 2 := rfl
    rw [hlv1, hlv2, hlv3, hlv4, BinaryTree.numLeaves]
    rw [← Real.logb_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  | succ m ih =>
    have hm : 2 ≤ 2 + m := by omega
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, treeS_succ hm, treeU_succ hm]
    have hdiff :
        unclippedPotential (.node 1 (perfectTree 1 (2 + m + 1)) (treeS (2 + m))) -
          unclippedPotential (.node 1 (perfectTree 1 (2 + m + 1)) (treeU (2 + m))) -
          unclippedPotential (single 2) =
        (unclippedPotential (treeS (2 + m)) - unclippedPotential (treeU (2 + m)) -
          unclippedPotential (single 2)) +
        (unclippedPairPot (perfectTree 1 (2 + m + 1)) (treeS (2 + m)) -
          unclippedPairPot (perfectTree 1 (2 + m + 1)) (treeU (2 + m))) := by
      simp only [unclippedPotential_node]
      ring
    rw [hdiff, ih, unclippedPairPot_sub]
    have h8 := two_pow_ge_eight hm
    have hS : ((treeS (2 + m)).numLeaves : ℝ) = (2 : ℝ) ^ (2 + m + 1) - 1 := by
      rw [numLeaves_treeS hm, Nat.cast_sub (by
        calc 1 ≤ 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 + m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))]
      push_cast; ring
    have hU : ((treeU (2 + m)).numLeaves : ℝ) = (2 : ℝ) ^ (2 + m + 1) - 2 := by
      rw [numLeaves_treeU hm, Nat.cast_sub (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 + m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))]
      push_cast; ring
    have hB : ((perfectTree 1 (2 + m + 1)).numLeaves : ℝ) = (2 : ℝ) ^ (2 + m + 1) := by
      rw [numLeaves_perfectTree]; push_cast; rfl
    rw [hS, hU, hB]
    set P : ℝ := (2 : ℝ) ^ (2 + m + 1)
    have hP2 : (2 : ℝ) ^ (2 + m + 1 + 1) = 2 * P := by
      simp only [P, pow_succ]; ring
    rw [hP2]
    have hpos1 : (0 : ℝ) < (P - 2) / (P - 1) := div_pos (by linarith) (by linarith)
    have hpos2 : (0 : ℝ) < ((P - 1) * (P + (P - 2))) / ((P + (P - 1)) * (P - 2)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    rw [← Real.logb_mul (ne_of_gt hpos1) (ne_of_gt hpos2)]
    congr 1
    rw [div_mul_div_comm, div_eq_div_iff
      (ne_of_gt (mul_pos (by linarith) (mul_pos (by linarith) (by linarith))))
      (ne_of_gt (by linarith))]
    ring

/-- Telescoping sum along `T'_k ++ [⟨[0], 0⟩, [2]]` (Appendix B): exact formula for
`Φ(T_m ⋈_rank U_k) - Φ(T_m) - Φ(U_k)` for all `m ≥ 2` and `k ≥ 2`. -/
private theorem unclippedPotential_meld_treeT_treeU_sub {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    unclippedPotential (meld .rankBiased (treeT m) (treeU k)) -
      unclippedPotential (treeT m) - unclippedPotential (treeU k) =
      Real.logb betaBase
        ((((2 : ℝ) ^ (m + 1) - 4) * ((2 : ℝ) ^ (k + 1) - 2)) /
         (((2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (k + 1) - 7) * ((2 : ℝ) ^ (k + 1) - 1))) := by
  have hK8 := two_pow_ge_eight hk
  set K : ℝ := (2 : ℝ) ^ (k + 1)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction j with
  | zero =>
    rw [add_zero, meld_treeT_two_treeU hk, treeT_two]
    have hdiff :
        unclippedPotential (.node 0 (treeS k) (single 0)) -
          unclippedPotential (.node 0 (single 0) (single 2)) - unclippedPotential (treeU k) =
        (unclippedPotential (treeS k) - unclippedPotential (treeU k) -
          unclippedPotential (single 2)) +
        (unclippedPairPot (treeS k) (single 0) - unclippedPairPot (single 0) (single 2)) := by
      simp only [unclippedPotential_node]
      ring
    rw [hdiff, unclippedPotential_treeS_sub_treeU hk, unclippedPairPot_sub]
    have hS : ((treeS k).numLeaves : ℝ) = K - 1 := by
      rw [numLeaves_treeS hk, Nat.cast_sub (by
        calc 1 ≤ 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))]
      push_cast; rfl
    rw [hS, numLeaves_single, numLeaves_single]
    have hpos1 : (0 : ℝ) < (K - 2) / (K - 1) := div_pos (by linarith) (by linarith)
    have hpos2 : (0 : ℝ) < (2 * (2 + 2)) / ((K - 1 + 2) * 2) :=
      div_pos (by norm_num) (mul_pos (by linarith) (by norm_num))
    push_cast
    rw [← Real.logb_mul (ne_of_gt hpos1) (ne_of_gt hpos2)]
    congr 1
    rw [div_mul_div_comm, div_eq_div_iff
      (ne_of_gt (mul_pos (by linarith) (mul_pos (by linarith) (by norm_num))))
      (ne_of_gt (mul_pos (by linarith) (by linarith)))]
    ring
  | succ j ih =>
    have hj : 2 ≤ 2 + j := by omega
    rw [show 2 + (j + 1) = (2 + j) + 1 by omega, meld_treeT_succ_treeU hj hk, treeT_succ hj]
    have hdiff :
        unclippedPotential
          (.node 0 (perfectTree 0 (2 + j + 1)) (meld .rankBiased (treeT (2 + j)) (treeU k))) -
          unclippedPotential (.node 0 (perfectTree 0 (2 + j + 1)) (treeT (2 + j))) -
          unclippedPotential (treeU k) =
        (unclippedPotential (meld .rankBiased (treeT (2 + j)) (treeU k)) -
          unclippedPotential (treeT (2 + j)) - unclippedPotential (treeU k)) +
        (unclippedPairPot (perfectTree 0 (2 + j + 1))
            (meld .rankBiased (treeT (2 + j)) (treeU k)) -
          unclippedPairPot (perfectTree 0 (2 + j + 1)) (treeT (2 + j))) := by
      simp only [unclippedPotential_node]
      ring
    rw [hdiff, ih, unclippedPairPot_sub]
    have hM8 := two_pow_ge_eight hj
    set M : ℝ := (2 : ℝ) ^ (2 + j + 1)
    have hM2 : (2 : ℝ) ^ (2 + j + 1 + 1) = 2 * M := by
      simp only [M, pow_succ]; ring
    have hB : ((perfectTree 0 (2 + j + 1)).numLeaves : ℝ) = M := by
      rw [numLeaves_perfectTree]; push_cast; rfl
    have hT : ((treeT (2 + j)).numLeaves : ℝ) = M - 4 := by
      rw [numLeaves_treeT hj, Nat.cast_sub (by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 + j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))]
      push_cast; rfl
    have hTU : ((meld .rankBiased (treeT (2 + j)) (treeU k)).numLeaves : ℝ) = M + K - 7 := by
      have hsum := numLeaves_meld_add_one .rankBiased (treeT (2 + j)) (treeU k)
      have hcast : ((meld .rankBiased (treeT (2 + j)) (treeU k)).numLeaves : ℝ) + 1 =
          ((treeT (2 + j)).numLeaves : ℝ) + ((treeU k).numLeaves : ℝ) := by
        exact_mod_cast hsum
      have hU : ((treeU k).numLeaves : ℝ) = K - 2 := by
        rw [numLeaves_treeU hk, Nat.cast_sub (by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))]
        push_cast; rfl
      linarith
    rw [hB, hT, hTU, hM2]
    have hpos1 : (0 : ℝ) < ((M - 4) * (K - 2)) / ((M + K - 7) * (K - 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    have hpos2 : (0 : ℝ) < ((M + K - 7) * (M + (M - 4))) / ((M + (M + K - 7)) * (M - 4)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    rw [← Real.logb_mul (ne_of_gt hpos1) (ne_of_gt hpos2)]
    congr 1
    rw [div_mul_div_comm, div_eq_div_iff
      (ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith))
        (mul_pos (by linarith) (by linarith))))
      (ne_of_gt (mul_pos (by linarith) (by linarith)))]
    ring

/-- **Equation (4)** (`\label{eq:potdiff}`, Section 5 & Appendix B): For the unclipped potential
`Φ` with `φ(t, u) = log_β (β |u| / (|t| + |u|))` and all `k ≥ 2`,
`Φ(V_k) - Φ(W_k) = -1 + log_β (((2^(k+2) - 6) * (2^(k+1) - 4)) / ((2^(k+2) - 7) * (2^(k+1) - 1)))`.
-/
theorem unclippedPotential_treeV_sub_treeW {k : ℕ} (hk : 2 ≤ k) :
    unclippedPotential (treeV k) - unclippedPotential (treeW k) =
      -1 + Real.logb betaBase
        ((((2 : ℝ) ^ (k + 2) - 6) * ((2 : ℝ) ^ (k + 1) - 4)) /
         (((2 : ℝ) ^ (k + 2) - 7) * ((2 : ℝ) ^ (k + 1) - 1))) := by
  have hdiff :
      unclippedPotential (treeV k) - unclippedPotential (treeW k) =
        (unclippedPotential (meld .rankBiased (treeT k) (treeU k)) -
          unclippedPotential (treeT k) - unclippedPotential (treeU k)) -
        unclippedPairPot (treeT k) (treeU k) := by
    simp only [treeV, treeW, delmin_node, unclippedPotential_node]
    ring
  rw [hdiff, unclippedPotential_meld_treeT_treeU_sub hk hk]
  have hK8 := two_pow_ge_eight hk
  set K : ℝ := (2 : ℝ) ^ (k + 1)
  have hK2 : (2 : ℝ) ^ (k + 2) = 2 * K := by
    simp only [K, show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
  have hT : ((treeT k).numLeaves : ℝ) = K - 4 := by
    rw [numLeaves_treeT hk, Nat.cast_sub (by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))]
    push_cast; rfl
  have hU : ((treeU k).numLeaves : ℝ) = K - 2 := by
    rw [numLeaves_treeU hk, Nat.cast_sub (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))]
    push_cast; rfl
  have hpair : unclippedPairPot (treeT k) (treeU k) =
      1 + Real.logb betaBase ((K - 2) / (2 * K - 6)) := by
    unfold unclippedPairPot
    rw [hT, hU]
    have harg :
        betaBase * (K - 2) / ((K - 4) + (K - 2)) = betaBase * ((K - 2) / (2 * K - 6)) := by
      rw [mul_div_assoc]
      congr 2
      ring
    rw [harg,
      Real.logb_mul (ne_of_gt betaBase_pos) (ne_of_gt (div_pos (by linarith) (by linarith))),
      Real.logb_self_eq_one one_lt_betaBase]
  rw [hpair, hK2]
  have hpos1 : (0 : ℝ) < ((K - 4) * (K - 2)) / ((K + K - 7) * (K - 1)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have hpos2 : (0 : ℝ) < (K - 2) / (2 * K - 6) := div_pos (by linarith) (by linarith)
  have hsub :
      Real.logb betaBase (((K - 4) * (K - 2)) / ((K + K - 7) * (K - 1))) -
        Real.logb betaBase ((K - 2) / (2 * K - 6)) =
      Real.logb betaBase (((2 * K - 6) * (K - 4)) / ((2 * K - 7) * (K - 1))) := by
    rw [← Real.logb_div (ne_of_gt hpos1) (ne_of_gt hpos2)]
    congr 1
    rw [div_div_div_eq, div_eq_div_iff
      (ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)))
      (ne_of_gt (mul_pos (by linarith) (by linarith)))]
    ring
  linarith

end Papers.arxiv_2411_11051
