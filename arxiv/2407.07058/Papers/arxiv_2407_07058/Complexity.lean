module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangli Liu, "An efficient implementation
   for solving the all pairs minimax path problem in an undirected dense graph",
   arXiv:2407.07058, https://arxiv.org/abs/2407.07058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2407_07058.Algorithm4
public import Papers.arxiv_2407_07058.Defs
public import Papers.arxiv_2407_07058.MSTMinimax
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Complexity Analysis of Algorithm 4 (`O(n²)`), Modified Floyd–Warshall (`O(n³)`), and Witnesses

Formalizes the complexity theorems, exact cell-access counting identities, modified
Floyd–Warshall comparison, and concrete intended-domain witnesses for Gangli Liu, *An efficient
implementation for solving the all pairs minimax path problem in an undirected dense graph*
(`arXiv:2407.07058`).

## Main definitions

* `Papers.arxiv_2407_07058.mergeSortCost`: exact balanced merge-sort comparison recurrence.
* `Papers.arxiv_2407_07058.algo4TotalOps`: full operation count of Algorithm 4 summing Prim's
  MST construction, merge-sorting the `n - 1` MST edges, adjacency-list traversals of `tree1` and
  `tree2`, and all matrix cell writes (`main.tex:198-202`).
* `Papers.arxiv_2407_07058.ascComp1`, `ascComp2`, `ascCells`: component sizes and cell
  write-sets for the ascending edge-addition variant (`main.tex:203`).
* `Papers.arxiv_2407_07058.MinMaxVal`, `minimaxAdjMatrix`, `mmFwStep`, `minimaxOracle`:
  `(min, max)` semiring instance bridging `Cslib.Query.floydWarshall` (`main.tex:86, 140`).

## Main results

* `Papers.arxiv_2407_07058.algo4_cell_access_count_eq_one`,
  `Papers.arxiv_2407_07058.sum_algo4_ordered_writes_eq`,
  `Papers.arxiv_2407_07058.sum_algo4_unordered_pairs_eq`: every off-diagonal APPD cell is
  written exactly once, summing to `n(n - 1)` ordered writes and `n(n - 1) / 2` unordered pairs
  (`main.tex:105, 198-200`).
* `Papers.arxiv_2407_07058.sum_algo4Ascending_ordered_writes_eq` and
  `Papers.arxiv_2407_07058.sum_algo4Ascending_unordered_pairs_eq`: matching exact write counts
  for the ascending edge-addition variant (`main.tex:203`).
* `Papers.arxiv_2407_07058.primOps_isBigO_sq`,
  `Papers.arxiv_2407_07058.mergeSortCost_le_mul_clog`,
  `Papers.arxiv_2407_07058.algo4TotalOps_le_seven_sq`, and
  `Papers.arxiv_2407_07058.algo4TotalOps_isBigO_sq`: full `O(n²)` complexity of Prim's
  algorithm and Algorithm 4 (`main.tex:56, 86, 105, 198-202, 246`).
* `Papers.arxiv_2407_07058.appd_output_size_eq_sq`: the `n × n` APPD matrix has `n²` cells
  (`Ω(n²)` output lower bound, `main.tex:246`).
* `Papers.arxiv_2407_07058.floydWarshall_minimax_correct`,
  `Papers.arxiv_2407_07058.floydWarshall_minimax_eq_algo4`, and
  `Papers.arxiv_2407_07058.floydWarshall_minimax_cost`: correctness and exact `n³` query
  complexity of the minimax Floyd–Warshall variant (`main.tex:86, 140, 158, 211`).
* `Papers.arxiv_2407_07058.completeK4_all_algorithms_witness`: unconditional non-degenerate
  intended-domain witness on `K₄` verifying exact ground values of `algo4`, `algo4Ascending`,
  `algo13ApplyOrder`, `floydWarshall`, `algo4Widest`, and exact cell-write counts.
-/

public section

namespace Papers.arxiv_2407_07058

open SimpleGraph

/-! ### Exact cell-access counting identities (`main.tex:105, 198-200, 203`) -/

section CellCounting

variable {n : ℕ}

/-- At every step `k` of Algorithm 4, `tree1` and `tree2` are disjoint (`main.tex:229`). -/
theorem algo13Tree1_disjoint_algo13Tree2 {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {es : List (Fin n × Fin n)}
    (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) (k : Fin es.length) :
    Disjoint (algo13Tree1 T es k) (algo13Tree2 T es k) := by
  let L := es.map edgePairToSym2
  have hk_L : k.1 < L.length := by simp [L]
  have hLk : L[k.1]'hk_L = s(es[k].1, es[k].2) := by simp [L, edgePairToSym2_eq]
  have he_mem : s(es[k].1, es[k].2) ∈ (forestAfter T L k.1).edgeSet := by
    rw [← hLk]
    exact getElem_mem_forestAfter_edgeSet hL_nodup hL_mem hk_L
  have hadj := (forestAfter T L k.1).mem_edgeSet.mp he_mem
  have hsucc : forestAfter T L (k.1 + 1) =
      (forestAfter T L k.1).deleteEdges {s(es[k].1, es[k].2)} := by
    rw [forestAfter_succ T L hk_L, hLk]
  obtain ⟨_, _, _, hdisj, _, _, _⟩ :=
    forest_deleteEdge_split (forestAfter_isAcyclic hT L k.1) hadj
  rw [Finset.disjoint_left]
  intro z h1 h2
  rw [mem_algo13Tree1_iff] at h1
  rw [mem_algo13Tree2_iff] at h2
  change (forestAfter T L (k.1 + 1)).Reachable es[k].1 z at h1
  change (forestAfter T L (k.1 + 1)).Reachable es[k].2 z at h2
  rw [hsucc] at h1 h2
  exact Set.disjoint_left.mp hdisj h1 h2

/-- Number of ordered matrix cells written at step `k` equals `2 * |tree1_k| * |tree2_k|`. -/
theorem card_algo13Cells_eq {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T.IsTree)
    {es : List (Fin n × Fin n)} (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) (k : Fin es.length) :
    (algo13Cells T es k).card = 2 * (algo13Tree1 T es k).card * (algo13Tree2 T es k).card := by
  have hdisj_trees := algo13Tree1_disjoint_algo13Tree2 hT hL_nodup hL_mem k
  have hdisj_prod : Disjoint (algo13Tree1 T es k ×ˢ algo13Tree2 T es k)
      (algo13Tree2 T es k ×ˢ algo13Tree1 T es k) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    rw [Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp hdisj_trees h1.1 h2.1
  rw [algo13Cells_eq_union, Finset.card_union_of_disjoint hdisj_prod, Finset.card_product,
    Finset.card_product]
  ring

/-- **Single-access property of Algorithm 4 (`main.tex:199`)**: for any tree `T` and any edge
ordering `es`, every off-diagonal cell `(p, q)` (`p ≠ q`) of the APPD matrix is written in
exactly one iteration of the outer for-loop. -/
theorem algo4_cell_access_count_eq_one {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {es : List (Fin n × Fin n)}
    (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) {p q : Fin n} (hpq : p ≠ q) :
    (Finset.univ.filter fun k : Fin es.length => (p, q) ∈ algo13Cells T es k).card = 1 := by
  obtain ⟨⟨k, hk⟩, hsep, _⟩ := existsUnique_separatesAt hT hL_mem hpq
  have hk' : k < es.length := by simpa using hk
  let kf : Fin es.length := ⟨k, hk'⟩
  have hfilt :
      (Finset.univ.filter fun j : Fin es.length => (p, q) ∈ algo13Cells T es j) = {kf} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      have hkf_mem : (p, q) ∈ algo13Cells T es kf :=
        (mem_algo13Cells_iff_separatesAt hT hL_nodup hL_mem kf p q).mpr hsep
      exact Finset.disjoint_left.mp (algo13Cells_disjoint hT hL_nodup hL_mem hne) hj hkf_mem
    · rintro rfl
      exact (mem_algo13Cells_iff_separatesAt hT hL_nodup hL_mem kf p q).mpr hsep
  rw [hfilt, Finset.card_singleton]

/-- **Exact ordered cell-write count (`main.tex:105, 198-200`)**: across all `n - 1` iterations
of Algorithm 4, the three nested for-loops perform exactly `n(n - 1)` off-diagonal matrix cell
writes (for any tree `T` and any edge ordering `es`). -/
theorem sum_algo4_ordered_writes_eq {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {es : List (Fin n × Fin n)}
    (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) :
    ∑ k : Fin es.length, 2 * (algo13Tree1 T es k).card * (algo13Tree2 T es k).card =
      n * (n - 1) := by
  have hsum_cells : ∑ k : Fin es.length, (algo13Cells T es k).card =
      (Finset.univ.biUnion (algo13Cells T es)).card := by
    symm
    apply Finset.card_biUnion
    intro k₁ _ k₂ _ hne
    exact algo13Cells_disjoint hT hL_nodup hL_mem hne
  have hcards : ∑ k : Fin es.length, 2 * (algo13Tree1 T es k).card * (algo13Tree2 T es k).card =
      ∑ k : Fin es.length, (algo13Cells T es k).card :=
    Finset.sum_congr rfl fun k _ => (card_algo13Cells_eq hT hL_nodup hL_mem k).symm
  rw [hcards, hsum_cells, algo13Cells_biUnion_eq_offDiag hT hL_nodup hL_mem,
    Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  cases n with
  | zero => rfl
  | succ m =>
    have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
      rw [Nat.mul_succ, Nat.add_sub_cancel]
    simpa [Nat.succ_sub_one] using this

/-- **Exact unordered pair count (`main.tex:198-200`)**: the sum of `|tree1_k| * |tree2_k|` over
all `n - 1` iterations of Algorithm 4 is identically `n(n - 1) / 2`. -/
theorem sum_algo4_unordered_pairs_eq {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {es : List (Fin n × Fin n)}
    (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) :
    ∑ k : Fin es.length, (algo13Tree1 T es k).card * (algo13Tree2 T es k).card =
      n * (n - 1) / 2 := by
  have h2 := sum_algo4_ordered_writes_eq hT hL_nodup hL_mem
  have hmul : 2 * ∑ k : Fin es.length, (algo13Tree1 T es k).card * (algo13Tree2 T es k).card =
      n * (n - 1) := by
    rw [Finset.mul_sum]
    simpa [mul_assoc] using h2
  omega

/-- Decidable adjacency on `graphBeforeAdd L k` for `Fin n`. -/
local instance instDecidableRelGraphBeforeAdd (L : List (Sym2 (Fin n))) (k : ℕ) :
    DecidableRel (graphBeforeAdd L k).Adj := fun a b =>
  decidable_of_iff (s(a, b) ∈ L.take k ∧ a ≠ b) (graphBeforeAdd_adj L k a b).symm

/-- Component `C₁` of `es[k].1` before adding edge `es[k]` in the ascending edge-addition
variant (`main.tex:203`). -/
def ascComp1 (es : List (Fin n × Fin n)) (k : Fin es.length) : Finset (Fin n) :=
  bfsComp (graphBeforeAdd (es.map edgePairToSym2) k.1) es[k].1

/-- Component `C₂` of `es[k].2` before adding edge `es[k]` in the ascending edge-addition
variant (`main.tex:203`). -/
def ascComp2 (es : List (Fin n × Fin n)) (k : Fin es.length) : Finset (Fin n) :=
  bfsComp (graphBeforeAdd (es.map edgePairToSym2) k.1) es[k].2

/-- Matrix cells updated at step `k` of the ascending edge-addition variant (`main.tex:203`). -/
def ascCells (es : List (Fin n × Fin n)) (k : Fin es.length) : Finset (Fin n × Fin n) :=
  (ascComp1 es k ×ˢ ascComp2 es k) ∪ (ascComp2 es k ×ˢ ascComp1 es k)

/-- **Exact ordered cell-write count for the ascending variant (`main.tex:203`)**: every
off-diagonal APPD cell is also written exactly once (`n(n - 1)` total ordered writes). -/
theorem sum_algo4Ascending_ordered_writes_eq {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {es : List (Fin n × Fin n)} (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) :
    ∑ k : Fin es.length, 2 * (ascComp1 es k).card * (ascComp2 es k).card = n * (n - 1) := by
  let L := es.map edgePairToSym2
  have hmem_cell : ∀ (k : Fin es.length) (p q : Fin n),
      (p, q) ∈ ascCells es k ↔ ConnectsAt L k.1 p q := by
    intro k p q
    have hk_L : k.1 < L.length := by simp [L]
    have hLk : L[k.1]'hk_L = s(es[k].1, es[k].2) := by simp [L, edgePairToSym2_eq]
    rw [connectsAt_iff_components hT hL_nodup hL_mem hk_L hLk p q]
    simp only [ascCells, ascComp1, ascComp2, Finset.mem_union, Finset.mem_product,
      mem_bfsComp_iff_reachable]
  have hdisj_cells : ∀ k₁ k₂ : Fin es.length, k₁ ≠ k₂ →
      Disjoint (ascCells es k₁) (ascCells es k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ h1 h2
    have hc1 := (hmem_cell k₁ p q).mp h1
    have hc2 := (hmem_cell k₂ p q).mp h2
    have hpq : p ≠ q := fun heq => hc1.2.1 (heq ▸ Reachable.refl p)
    obtain ⟨_, _, huniq⟩ := existsUnique_connectsAt hT hL_mem hpq
    have hu1 := huniq ⟨k₁.1, by simp⟩ hc1
    have hu2 := huniq ⟨k₂.1, by simp⟩ hc2
    exact hne (Fin.ext (by simpa using congrArg Fin.val (hu1.trans hu2.symm)))
  have hdisj_comp : ∀ k : Fin es.length, Disjoint (ascComp1 es k) (ascComp2 es k) := by
    intro k
    rw [Finset.disjoint_left]
    intro z h1 h2
    rw [ascComp1, mem_bfsComp_iff_reachable] at h1
    rw [ascComp2, mem_bfsComp_iff_reachable] at h2
    have hreach : (graphBeforeAdd L k.1).Reachable es[k].1 es[k].2 := h1.trans h2.symm
    have hconn : ConnectsAt L k.1 es[k].1 es[k].2 :=
      (hmem_cell k es[k].1 es[k].2).mp (by
        simp [ascCells, ascComp1, ascComp2, mem_bfsComp_iff_reachable])
    exact hconn.2.1 hreach
  have hcard_k : ∀ k : Fin es.length,
      (ascCells es k).card = 2 * (ascComp1 es k).card * (ascComp2 es k).card := by
    intro k
    have hdp : Disjoint (ascComp1 es k ×ˢ ascComp2 es k) (ascComp2 es k ×ˢ ascComp1 es k) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      rw [Finset.mem_product] at h1 h2
      exact Finset.disjoint_left.mp (hdisj_comp k) h1.1 h2.1
    rw [ascCells, Finset.card_union_of_disjoint hdp, Finset.card_product, Finset.card_product]
    ring
  have hbiUnion :
      Finset.univ.biUnion (ascCells es) = Finset.offDiag (Finset.univ : Finset (Fin n)) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_offDiag]
    constructor
    · rintro ⟨k, hk⟩
      have hc := (hmem_cell k p q).mp hk
      exact fun heq => hc.2.1 (heq ▸ Reachable.refl p)
    · intro hpq
      obtain ⟨⟨k, hk⟩, hc, _⟩ := existsUnique_connectsAt hT hL_mem hpq
      have hk' : k < es.length := by simpa [L] using hk
      exact ⟨⟨k, hk'⟩, (hmem_cell ⟨k, hk'⟩ p q).mpr hc⟩
  have hsum : ∑ k : Fin es.length, (ascCells es k).card =
      (Finset.univ.biUnion (ascCells es)).card := by
    symm
    exact Finset.card_biUnion fun k₁ _ k₂ _ hne => hdisj_cells k₁ k₂ hne
  have hcards : ∑ k : Fin es.length, 2 * (ascComp1 es k).card * (ascComp2 es k).card =
      ∑ k : Fin es.length, (ascCells es k).card :=
    Finset.sum_congr rfl fun k _ => (hcard_k k).symm
  rw [hcards, hsum, hbiUnion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  cases n with
  | zero => rfl
  | succ m =>
    have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
      rw [Nat.mul_succ, Nat.add_sub_cancel]
    simpa [Nat.succ_sub_one] using this

/-- **Exact unordered pair count for the ascending variant (`main.tex:203`)**:
`∑ |C₁_k| · |C₂_k| = n(n - 1) / 2`. -/
theorem sum_algo4Ascending_unordered_pairs_eq {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {es : List (Fin n × Fin n)} (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) :
    ∑ k : Fin es.length, (ascComp1 es k).card * (ascComp2 es k).card = n * (n - 1) / 2 := by
  have h2 := sum_algo4Ascending_ordered_writes_eq hT hL_nodup hL_mem
  have hmul : 2 * ∑ k : Fin es.length, (ascComp1 es k).card * (ascComp2 es k).card =
      n * (n - 1) := by
    rw [Finset.mul_sum]
    simpa [mul_assoc] using h2
  omega

end CellCounting

/-! ### Full `O(n²)` complexity of Algorithm 4 and `Ω(n²)` output size (`main.tex:198-202, 246`) -/

section FullComplexity

/-- Asymptotic `O(n²)` complexity of dense-graph Prim's algorithm (`main.tex:201`). -/
theorem primOps_isBigO_sq :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (primOps n : ℝ)) (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.Eventually.of_forall fun n => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast primOps_le_two_sq n

/-- Exact worst-case comparison count of balanced merge sort on a list of length `m`. -/
def mergeSortCost : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
    let half := (m + 2) / 2
    mergeSortCost half + mergeSortCost (m + 2 - half) + (m + 2)
termination_by m => m

/-- Balanced merge sort performs at most `m * ⌈log₂ m⌉` comparisons (`O(m log m)`). -/
theorem mergeSortCost_le_mul_clog : ∀ m : ℕ, mergeSortCost m ≤ m * Nat.clog 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [mergeSortCost]
    | 1 => simp [mergeSortCost]
    | k + 2 =>
      rw [mergeSortCost]
      set n := k + 2
      set a := n / 2
      set b := n - a
      have ha_lt : a < n := by omega
      have hb_lt : b < n := by omega
      have hclog_pos : 1 ≤ Nat.clog 2 n := by
        have h1 : Nat.clog 2 2 ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (by omega)
        have h2 : Nat.clog 2 2 = 1 := Nat.clog_eq_one le_rfl le_rfl
        omega
      have hpow : n ≤ 2 ^ Nat.clog 2 n := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
      have hpow_half : 2 * 2 ^ (Nat.clog 2 n - 1) = 2 ^ Nat.clog 2 n := by
        conv_rhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ, mul_comm]
      have ha_pow : a ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
      have hb_pow : b ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
      have ha_clog : Nat.clog 2 a ≤ Nat.clog 2 n - 1 := Nat.clog_le_of_le_pow ha_pow
      have hb_clog : Nat.clog 2 b ≤ Nat.clog 2 n - 1 := Nat.clog_le_of_le_pow hb_pow
      have h1 : mergeSortCost a ≤ a * (Nat.clog 2 n - 1) :=
        (ih a ha_lt).trans (Nat.mul_le_mul_left a ha_clog)
      have h2 : mergeSortCost b ≤ b * (Nat.clog 2 n - 1) :=
        (ih b hb_lt).trans (Nat.mul_le_mul_left b hb_clog)
      have hsum : a * (Nat.clog 2 n - 1) + b * (Nat.clog 2 n - 1) + n = n * Nat.clog 2 n := by
        rw [← add_mul]
        have hab : a + b = n := by omega
        rw [hab]
        conv_rhs => rw [← Nat.sub_add_cancel hclog_pos, mul_add, mul_one]
      omega

/-- Merge-sorting `n - 1` MST edges takes at most `n²` operations. -/
theorem mergeSortCost_pred_le_sq (n : ℕ) : mergeSortCost (n - 1) ≤ n ^ 2 := by
  have h1 := mergeSortCost_le_mul_clog (n - 1)
  have hclog : Nat.clog 2 (n - 1) ≤ n - 1 :=
    Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self))
  have h2 : (n - 1) * Nat.clog 2 (n - 1) ≤ (n - 1) * (n - 1) := Nat.mul_le_mul_left _ hclog
  have h3 : (n - 1) * (n - 1) ≤ n * n := Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 1)
  rw [sq]
  exact (h1.trans h2).trans h3

/-- Full elementary operation count of Algorithm 4 (`main.tex:198-202`):
1. Dense-graph Prim's MST (`primOps n`),
2. Merge-sorting the `n - 1` MST edges (`mergeSortCost es.length`),
3. Adjacency-list traversal of `tree1_k` and `tree2_k` at each edge removal
   (`≤ 3 * (|tree1_k| + |tree2_k|)` vertices + directed edges),
4. All matrix cell writes in the two inner for-loops (`2 * |tree1_k| * |tree2_k|`). -/
def algo4TotalOps {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (es : List (Fin n × Fin n)) : ℕ :=
  primOps n + mergeSortCost es.length +
    (∑ k : Fin es.length, 3 * ((algo13Tree1 T es k).card + (algo13Tree2 T es k).card)) +
    (∑ k : Fin es.length, 2 * (algo13Tree1 T es k).card * (algo13Tree2 T es k).card)

/-- Explicit worst-case quadratic upper-bound envelope for Algorithm 4 as a function of `n`. -/
def algo4OpsUpperBound (n : ℕ) : ℕ :=
  primOps n + mergeSortCost (n - 1) + 3 * n * (n - 1) + n * (n - 1)

private theorem algo4OpsUpperBound_le_seven_sq (n : ℕ) : algo4OpsUpperBound n ≤ 7 * n ^ 2 := by
  unfold algo4OpsUpperBound
  have hp := primOps_le_two_sq n
  have hs := mergeSortCost_pred_le_sq n
  have hnn : n * (n - 1) ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have h3nn : 3 * n * (n - 1) ≤ 3 * n ^ 2 := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 3 hnn
  omega

/-- **Exact quadratic bound for Algorithm 4 (`main.tex:56, 105, 198-202`)**: for every `n`, every
tree `T` on `Fin n`, and every edge ordering `es` of `T`, `algo4TotalOps T es` is bounded by
`algo4OpsUpperBound n` and by `7 * n²`. -/
theorem algo4TotalOps_le_seven_sq {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {es : List (Fin n × Fin n)}
    (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) :
    algo4TotalOps T es ≤ algo4OpsUpperBound n ∧ algo4TotalOps T es ≤ 7 * n ^ 2 := by
  have hlen : es.length = n - 1 := by
    have hfin : (es.map edgePairToSym2).toFinset = T.edgeFinset := by
      ext e
      simp [hL_mem]
    have hcard : es.length = T.edgeFinset.card := by
      have h1 := List.toFinset_card_of_nodup hL_nodup
      rw [hfin, List.length_map] at h1
      exact h1.symm
    have htree := hT.card_edgeFinset
    rw [Fintype.card_fin] at htree
    omega
  have htrav : ∑ k : Fin es.length, 3 * ((algo13Tree1 T es k).card + (algo13Tree2 T es k).card) ≤
      3 * n * (n - 1) := by
    have hstep : ∀ k : Fin es.length,
        3 * ((algo13Tree1 T es k).card + (algo13Tree2 T es k).card) ≤ 3 * n := by
      intro k
      have hdisj := algo13Tree1_disjoint_algo13Tree2 hT hL_nodup hL_mem k
      have hunion_le : (algo13Tree1 T es k ∪ algo13Tree2 T es k).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (algo13Tree1 T es k ∪ algo13Tree2 T es k)
      rw [Finset.card_union_of_disjoint hdisj] at hunion_le
      omega
    calc ∑ k : Fin es.length, 3 * ((algo13Tree1 T es k).card + (algo13Tree2 T es k).card)
        ≤ ∑ _k : Fin es.length, (3 * n) := Finset.sum_le_sum fun k _ => hstep k
      _ = es.length * (3 * n) := by simp
      _ = 3 * n * (n - 1) := by rw [hlen]; ring
  have hwrites := sum_algo4_ordered_writes_eq hT hL_nodup hL_mem
  have hsort : mergeSortCost es.length = mergeSortCost (n - 1) := by rw [hlen]
  have hupper : algo4TotalOps T es ≤ algo4OpsUpperBound n := by
    unfold algo4TotalOps algo4OpsUpperBound
    rw [hsort, hwrites]
    omega
  exact ⟨hupper, hupper.trans (algo4OpsUpperBound_le_seven_sq n)⟩

/-- **Asymptotic `O(n²)` complexity of Algorithm 4 (`main.tex:56, 86, 105, 198-202, 246`)**. -/
theorem algo4TotalOps_isBigO_sq :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (algo4OpsUpperBound n : ℝ)) (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, Filter.Eventually.of_forall fun n => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast algo4OpsUpperBound_le_seven_sq n

/-- **APPD output-size lower bound (`main.tex:246`)**: the `n × n` APPD matrix has `n²` cells
(and `n(n - 1)` off-diagonal cells), so any algorithm outputting the APPD matrix has complexity
at least `Ω(n²)`. -/
theorem appd_output_size_eq_sq (n : ℕ) :
    Fintype.card (Fin n × Fin n) = n ^ 2 ∧
      (Finset.offDiag (Finset.univ : Finset (Fin n))).card = n * (n - 1) := by
  refine ⟨by simp [sq], ?_⟩
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  cases n with
  | zero => rfl
  | succ m =>
    have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
      rw [Nat.mul_succ, Nat.add_sub_cancel]
    simpa [Nat.succ_sub_one] using this

end FullComplexity

/-! ### Modified Floyd–Warshall algorithm for APPD (`main.tex:86, 140, 158, 211`) -/

section MinimaxFloydWarshall

open Cslib Cslib.Algorithms.ShortestPaths Cslib.Query

/-- Value carrier `WithTop (WithBot W)` for the `(min, max)` minimax semiring, where `1` is the
empty-walk weight `(⊥ : WithBot W)` and `⊤` represents absence of an edge/path. -/
@[ext]
structure MinMaxVal (W : Type) where
  /-- Underlying extended weight in `WithTop (WithBot W)`. -/
  val : WithTop (WithBot W)

instance {W : Type} : One (MinMaxVal W) :=
  ⟨⟨((⊥ : WithBot W) : WithTop (WithBot W))⟩⟩

/-- Adjacency matrix in `MinMaxVal W` for a finite simple weighted graph `(G, w)` (`⊤` off
edges, `↑↑(w s(i, j))` on edges). -/
def minimaxAdjMatrix {V : Type*} {W : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) : Matrix V V (MinMaxVal W) :=
  Matrix.of fun i j =>
    if G.Adj i j then ⟨((w s(i, j) : WithBot W) : WithTop (WithBot W))⟩ else ⟨⊤⟩

/-- One round of the minimax Floyd–Warshall algorithm with pivot `k` (`main.tex:86, 140`):
`D'(i, j) = min (D(i, j)) (max (D(i, k)) (D(k, j)))`. -/
def mmFwStep {V : Type*} {W : Type} [LinearOrder W] (D : Matrix V V (MinMaxVal W)) (k : V) :
    Matrix V V (MinMaxVal W) :=
  Matrix.of fun i j => ⟨min (D i j).val (max (D i k).val (D k j).val)⟩

/-- Arithmetic query oracle implementing the `(min, max)` minimax semiring operations for
`Cslib.Query.floydWarshall`. -/
def minimaxOracle {W : Type} [LinearOrder W] : {ι : Type} → ArithQuery (MinMaxVal W) ι → ι
  | _, .add a b => ⟨min a.val b.val⟩
  | _, .sub a _ => a
  | _, .mul a b => ⟨max a.val b.val⟩

/-- Evaluating one round of `Cslib.Query.fwRound` under `minimaxOracle` equals `mmFwStep`. -/
theorem eval_fwRound_minimaxOracle {n : ℕ} {W : Type} [LinearOrder W]
    (D : Matrix (Fin n) (Fin n) (MinMaxVal W)) (k : Fin n) :
    (fwRound D k).eval minimaxOracle = mmFwStep D k := by
  rw [fwRound, FreeM.eval_tabulateMatrix]
  ext i j
  simp [FreeM.eval_bind, FreeM.eval_lift, minimaxOracle, mmFwStep]

/-- Evaluating `Cslib.Query.floydWarshall` under `minimaxOracle` executes `mmFwStep` across all
pivots `0, …, n - 1`. -/
theorem eval_floydWarshall_minimaxOracle {n : ℕ} {W : Type} [LinearOrder W]
    (A : Matrix (Fin n) (Fin n) (MinMaxVal W)) :
    (floydWarshall n A).eval minimaxOracle =
      (List.finRange n).foldl mmFwStep (withOneDiag A) := by
  rw [floydWarshall, FreeM.eval_foldlM minimaxOracle fwRound mmFwStep
    (eval_fwRound_minimaxOracle)]

/-- **Exact `O(n³)` query complexity of minimax Floyd–Warshall (`main.tex:86, 140, 158, 211`)**:
directly instantiates `Cslib.Query.cost_floydWarshall` on `minimaxAdjMatrix G w`. -/
theorem floydWarshall_minimax_cost {n : ℕ} {W : Type} [LinearOrder W]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W) (cAdd cMul : ℕ) :
    (floydWarshall n (minimaxAdjMatrix G w)).cost minimaxOracle (ArithQuery.weight cAdd cMul) =
      n ^ 3 * (cAdd + cMul) :=
  cost_floydWarshall minimaxOracle cAdd cMul n (minimaxAdjMatrix G w)

private def listWalkMax {V : Type*} {W : Type} [LinearOrder W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W) : V → List V → WithTop (WithBot W)
  | _, [] => ((⊥ : WithBot W) : WithTop (WithBot W))
  | i, v :: l => max (minimaxAdjMatrix G w i v).val (listWalkMax G w v l)

private theorem listWalkMax_append {V : Type*} {W : Type} [LinearOrder W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W) (i : V) (l₁ l₂ : List V) :
    listWalkMax G w i (l₁ ++ l₂) =
      max (listWalkMax G w i l₁) (listWalkMax G w (l₁.getLastD i) l₂) := by
  induction l₁ generalizing i with
  | nil =>
    simp only [List.nil_append, listWalkMax, List.getLastD_nil]
    have hle : ((⊥ : WithBot W) : WithTop (WithBot W)) ≤ listWalkMax G w i l₂ := by
      cases h : listWalkMax G w i l₂ with
      | top => exact le_top
      | coe x => exact WithTop.coe_le_coe.mpr bot_le
    exact (max_eq_right hle).symm
  | cons v l ih =>
    simp only [List.cons_append, listWalkMax, ih, List.getLastD_cons, max_assoc]

private theorem walk_of_listWalkMax_ne_top {V : Type*} {W : Type} [LinearOrder W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → W} :
    ∀ (i : V) (l : List V), listWalkMax G w i l ≠ ⊤ →
      ∃ p : G.Walk i (l.getLastD i),
        ((walkMaxWeight w p : WithBot W) : WithTop (WithBot W)) = listWalkMax G w i l
  | i, [], _ =>
      ⟨Walk.nil, by
        change ((walkMaxWeight w (.nil : G.Walk i i) : WithBot W) : WithTop (WithBot W)) = _
        rw [walkMaxWeight_nil, listWalkMax]⟩
  | i, v :: l, hne => by
    simp only [listWalkMax] at hne ⊢
    have h1 : (minimaxAdjMatrix G w i v).val ≠ ⊤ := fun ht =>
      hne (by rw [ht, max_eq_left le_top])
    have h2 : listWalkMax G w v l ≠ ⊤ := fun ht =>
      hne (by rw [ht, max_eq_right le_top])
    have hadj : G.Adj i v := by
      by_contra hna
      apply h1
      simp [minimaxAdjMatrix, hna]
    obtain ⟨q, hq⟩ := walk_of_listWalkMax_ne_top v l h2
    rw [List.getLastD_cons]
    refine ⟨Walk.cons hadj q, ?_⟩
    simp only [walkMaxWeight_cons, WithTop.coe_max, hq, minimaxAdjMatrix, Matrix.of_apply, hadj,
      ↓reduceIte]

private theorem listWalkMax_of_walk {V : Type*} {W : Type} [LinearOrder W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : Sym2 V → W) {u v : V} (p : G.Walk u v) :
    ∃ l : List V, (u :: l) = p.support ∧ l.getLastD u = v ∧
      listWalkMax G w u l = ((walkMaxWeight w p : WithBot W) : WithTop (WithBot W)) := by
  induction p with
  | nil => exact ⟨[], rfl, rfl, by simp [listWalkMax]⟩
  | @cons a b c hadj q ih =>
    obtain ⟨l, hsupp, hlast, hmax⟩ := ih
    refine ⟨b :: l, by rw [Walk.support_cons, hsupp], by rw [List.getLastD_cons, hlast], ?_⟩
    simp only [listWalkMax, minimaxAdjMatrix, Matrix.of_apply, hadj, ↓reduceIte, hmax,
      walkMaxWeight_cons, WithTop.coe_max]

private structure MMFWInv {V : Type*} {W : Type} [LinearOrder W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W) (S : Set V)
    (D : Matrix V V (MinMaxVal W)) : Prop where
  sound : ∀ i j, (D i j).val = ⊤ ∨
    ∃ l : List V, l.getLastD i = j ∧ listWalkMax G w i l = (D i j).val
  complete : ∀ i (l : List V), (i :: l).Nodup → (∀ v ∈ l.dropLast, v ∈ S) →
    (D i (l.getLastD i)).val ≤ listWalkMax G w i l

private theorem mmFwInv_withOneDiag {V : Type*} [DecidableEq V] {W : Type} [LinearOrder W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W) :
    MMFWInv G w ∅ (withOneDiag (minimaxAdjMatrix G w)) where
  sound i j := by
    rcases eq_or_ne i j with rfl | h
    · exact .inr ⟨[], rfl, by simp [withOneDiag, listWalkMax]; rfl⟩
    · refine .inr ⟨[j], rfl, ?_⟩
      simp only [listWalkMax, withOneDiag, h, ↓reduceIte]
      have hle : ((⊥ : WithBot W) : WithTop (WithBot W)) ≤ (minimaxAdjMatrix G w i j).val := by
        cases (minimaxAdjMatrix G w i j).val with
        | top => exact le_top
        | coe x => exact WithTop.coe_le_coe.mpr bot_le
      exact max_eq_left hle
  complete i l hnd hS := by
    match l, hnd, hS with
    | [], _, _ => simp [withOneDiag, listWalkMax]; rfl
    | [v], hnd, _ =>
      have hiv : i ≠ v := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
      simp only [List.getLastD_cons, List.getLastD_nil, withOneDiag, hiv, ↓reduceIte, listWalkMax]
      exact le_max_left _ _
    | v :: u :: rest, _, hS =>
      exact absurd (hS v (by simp)) (Set.notMem_empty _)

private theorem MMFWInv.step {V : Type*} {W : Type} [LinearOrder W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → W} {S : Set V}
    {D : Matrix V V (MinMaxVal W)} (h : MMFWInv G w S D) (k : V) :
    MMFWInv G w (insert k S) (mmFwStep D k) where
  sound i j := by
    dsimp only [mmFwStep, Matrix.of_apply]
    rcases min_choice (D i j).val (max (D i k).val (D k j).val) with he | he <;> rw [he]
    · exact h.sound i j
    · rcases h.sound i k with h1 | ⟨l₁, hl₁, hw₁⟩
      · left; rw [h1, max_eq_left le_top]
      rcases h.sound k j with h2 | ⟨l₂, hl₂, hw₂⟩
      · left; rw [h2, max_eq_right le_top]
      right
      refine ⟨l₁ ++ l₂, by rw [List.getLastD_append, hl₁, hl₂], ?_⟩
      rw [listWalkMax_append, hl₁, hw₁, hw₂]
  complete i l hnd hS := by
    dsimp only [mmFwStep, Matrix.of_apply]
    by_cases hk : k ∈ l
    · obtain ⟨s, u, rfl⟩ := List.append_of_mem hk
      have hlast₁ : (s ++ [k]).getLastD i = k := by simp
      have hnd₂ : (k :: u).Nodup := hnd.sublist (by simp)
      have hS₁ : ∀ v ∈ (s ++ [k]).dropLast, v ∈ S := fun v hv => by
        rw [List.dropLast_concat] at hv
        have hvk : v ≠ k := fun he =>
          (List.nodup_append.1 (List.nodup_cons.1 hnd).2).2.2 k (he ▸ hv) k List.mem_cons_self rfl
        have hmem : v ∈ (s ++ k :: u).dropLast := by
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          exact List.mem_append_left _ hv
        exact (Set.mem_insert_iff.1 (hS v hmem)).resolve_left hvk
      have hS₂ : ∀ v ∈ u.dropLast, v ∈ S := fun v hv => by
        have hvk : v ≠ k := fun he => (List.nodup_cons.1 hnd₂).1 (he ▸ List.dropLast_subset _ hv)
        have hmem : v ∈ (s ++ k :: u).dropLast := by
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_cons_of_ne_nil (by rintro rfl; simp at hv)]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
        exact (Set.mem_insert_iff.1 (hS v hmem)).resolve_left hvk
      have h1 := hlast₁ ▸ h.complete i (s ++ [k]) (hnd.sublist (by simp)) hS₁
      have h2 := h.complete k u hnd₂ hS₂
      rw [List.append_cons, List.getLastD_append, hlast₁, listWalkMax_append, hlast₁]
      exact (min_le_right _ _).trans (max_le_max h1 h2)
    · have hS' : ∀ v ∈ l.dropLast, v ∈ S := by
        intro v hv
        have hvk : v ≠ k := fun h' => hk (h' ▸ List.dropLast_subset _ hv)
        simpa [hvk] using hS v hv
      exact (min_le_left _ _).trans (h.complete i l hnd hS')

private theorem MMFWInv.foldl {V : Type*} {W : Type} [LinearOrder W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → W} {S : Set V}
    {D : Matrix V V (MinMaxVal W)} (h : MMFWInv G w S D) (ks : List V) :
    MMFWInv G w (S ∪ { v | v ∈ ks }) (ks.foldl mmFwStep D) := by
  induction ks generalizing S D with
  | nil => simpa using h
  | cons k ks ih =>
    have he : S ∪ { v | v ∈ k :: ks } = insert k S ∪ { v | v ∈ ks } :=
      Set.ext fun _ => by simp [or_left_comm, or_assoc]
    rw [List.foldl_cons, he]
    exact ih (h.step k)

/-- **Correctness of the minimax Floyd–Warshall variant (`main.tex:86, 140, 158, 211`)**:
evaluating `Cslib.Query.floydWarshall` on `minimaxAdjMatrix G w` under `minimaxOracle` yields the
exact all-pairs minimax path distance matrix `appdMatrix G hconn w`. -/
theorem floydWarshall_minimax_correct {n : ℕ} {W : Type} [LinearOrder W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (w : Sym2 (Fin n) → W) (u v : Fin n) :
    ((floydWarshall n (minimaxAdjMatrix G w)).eval minimaxOracle u v).val =
      ((appdMatrix G hconn w u v : WithBot W) : WithTop (WithBot W)) := by
  rw [eval_floydWarshall_minimaxOracle, appdMatrix_apply]
  have hinv := (mmFwInv_withOneDiag G w).foldl (List.finRange n)
  let D := (List.finRange n).foldl mmFwStep (withOneDiag (minimaxAdjMatrix G w))
  have hle : (D u v).val ≤ ((minimaxDist G hconn w u v : WithBot W) : WithTop (WithBot W)) := by
    obtain ⟨p, hp⟩ := minimaxDist_exists_path G hconn w u v
    obtain ⟨l, hsupp, hlast, hmax⟩ := listWalkMax_of_walk w p.1
    have hnd : (u :: l).Nodup := hsupp ▸ p.2.support_nodup
    have hS : ∀ x ∈ l.dropLast, x ∈ (∅ : Set (Fin n)) ∪ { y | y ∈ List.finRange n } :=
      fun x _ => .inr (List.mem_finRange x)
    have hc := hinv.complete u l hnd hS
    rw [hlast, hmax, hp] at hc
    exact hc
  have hge : ((minimaxDist G hconn w u v : WithBot W) : WithTop (WithBot W)) ≤ (D u v).val := by
    rcases hinv.sound u v with htop | ⟨l, hlast, hmax⟩
    · rw [htop]; exact le_top
    · by_cases hdt : (D u v).val = ⊤
      · rw [hdt]; exact le_top
      · obtain ⟨p, hp⟩ := walk_of_listWalkMax_ne_top u l (hmax.symm ▸ hdt)
        rw [← hmax, ← hp]
        subst hlast
        exact WithTop.coe_le_coe.mpr (minimaxDist_le_walkMaxWeight G hconn w p)
  exact le_antisymm hle hge

/-- **Exact equivalence of Algorithm 4 (`O(n²)`) and modified Floyd–Warshall (`O(n³)`)
(`main.tex:86, 140, 195-202`)**: both algorithms compute the identical APPD matrix. -/
theorem floydWarshall_minimax_eq_algo4 {n : ℕ} {W : Type} [AddCancelCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (w : Sym2 (Fin n) → W) (hn : 0 < n) (u v : Fin n) :
    ((floydWarshall n (minimaxAdjMatrix G w)).eval minimaxOracle u v).val =
      ((algo4 G w hn u v : WithBot W) : WithTop (WithBot W)) := by
  rw [floydWarshall_minimax_correct hconn w u v, algo4_correct hconn w hn]

end MinimaxFloydWarshall

/-! ### Non-degenerate intended-domain witness on `K₄` -/

section ConcreteWitness

/-- Integer-valued lift of `mbstCounterexampleWeight` on `K₄` for testing widest-path
Algorithm 4. -/
def intK4Weight : Sym2 (Fin 4) → ℤ :=
  fun e => (mbstCounterexampleWeight e : ℤ)

private theorem k4_edge_from_two_ge (v : Fin 4) (hv : (2 : Fin 4) ≠ v) :
    (2 : ℕ) ≤ mbstCounterexampleWeight s(2, v) := by
  fin_cases v
  · rw [Sym2.eq_swap]; simp
  · rw [Sym2.eq_swap]; simp
  · exact absurd rfl hv
  · simp

private theorem k4_edge_from_three_ge (v : Fin 4) (hv : (3 : Fin 4) ≠ v) :
    (4 : ℕ) ≤ mbstCounterexampleWeight s(3, v) := by
  fin_cases v
  · rw [Sym2.eq_swap]; simp
  · rw [Sym2.eq_swap]; simp
  · rw [Sym2.eq_swap]; simp
  · exact absurd rfl hv

private theorem k4_edge_from_zero_le (v : Fin 4) (hv : (0 : Fin 4) ≠ v) :
    intK4Weight s(0, v) ≤ (5 : ℤ) := by
  fin_cases v
  · exact absurd rfl hv
  · simp [intK4Weight]
  · simp [intK4Weight]
  · simp [intK4Weight]

/-- **Unconditional non-degenerate intended-domain witness**: on the complete dense graph `K₄`
with strictly distinct positive edge weights `1, 2, 3, 4, 5, 6`, verifies:
1. `algo4`, `algo4Ascending`, `algo13ApplyOrder` (in reverse processor order), and minimax
   `floydWarshall` all compute the exact `appdMatrix`,
2. non-trivial minimax values (`M(0, 2) = 2 < 3 = w(0, 2)` via path `0-1-2`, `M(0, 3) = 4 < 5`),
3. non-trivial widest-path value (`W(0, 1) = 5 > 1 = w(0, 1)` via path `0-3-1`) via `algo4Widest`,
4. exact cell-write sum `6 = 4 * 3 / 2` unordered pairs (`12 = 4 * 3` ordered writes) and
   `algo4TotalOps ≤ 7 * 4² = 112`. -/
theorem completeK4_all_algorithms_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    let w := mbstCounterexampleWeight
    let hconn : G.Connected := connected_top
    let hn : 0 < 4 := by decide
    let M := algo4 G w hn
    M = appdMatrix G hconn w ∧
      algo4Ascending G w hn = M ∧
      M 0 2 = (2 : WithBot ℕ) ∧
      M 0 3 = (4 : WithBot ℕ) ∧
      M 1 2 = (2 : WithBot ℕ) ∧
      M 0 0 = ⊥ ∧
      algo4Widest G intK4Weight hn 0 1 = (5 : WithTop ℤ) ∧
      (∀ u v : Fin 4,
        ((Cslib.Query.floydWarshall 4 (minimaxAdjMatrix G w)).eval minimaxOracle u v).val =
          ((M u v : WithBot ℕ) : WithTop (WithBot ℕ))) ∧
      (let es := sortOrientedEdgesDesc w (primOrientedEdges G w hn)
       let T := primTree G w hn
       algo13ApplyOrder T w es (List.finRange es.length).reverse = M ∧
         (∑ k : Fin es.length, (algo13Tree1 T es k).card * (algo13Tree2 T es k).card) = 6 ∧
         algo4TotalOps T es ≤ 112) := by
  dsimp only
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := connected_top
  have hn : 0 < 4 := by decide
  have hM : algo4 (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn =
      appdMatrix (⊤ : SimpleGraph (Fin 4)) hconn mbstCounterexampleWeight :=
    algo4_correct hconn mbstCounterexampleWeight hn
  have hasc : algo4Ascending (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn =
      algo4 (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn :=
    algo4Ascending_eq_algo4 hconn mbstCounterexampleWeight hn
  have hfw : ∀ u v : Fin 4,
      ((Cslib.Query.floydWarshall 4
          (minimaxAdjMatrix (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight)).eval
        minimaxOracle u v).val =
        ((algo4 (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn u v : WithBot ℕ) :
          WithTop (WithBot ℕ)) :=
    floydWarshall_minimax_eq_algo4 hconn mbstCounterexampleWeight hn
  have h01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
  have h12_adj : (⊤ : SimpleGraph (Fin 4)).Adj 1 2 := by decide
  have h23 : (⊤ : SimpleGraph (Fin 4)).Adj 2 3 := by decide
  have h03_adj : (⊤ : SimpleGraph (Fin 4)).Adj 0 3 := by decide
  have h31 : (⊤ : SimpleGraph (Fin 4)).Adj 3 1 := by decide
  have h02 : algo4 (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn 0 2 = (2 : WithBot ℕ) := by
    rw [hM, appdMatrix_apply]
    apply minimaxDist_eq_of_walk_of_le
    · refine ⟨Walk.cons h01 (Walk.cons h12_adj Walk.nil), ?_⟩
      simp only [walkMaxWeight_cons, walkMaxWeight_nil, mbstCounterexampleWeight_01,
        mbstCounterexampleWeight_12]
      decide
    · intro q
      cases hr : q.reverse with
      | @cons _ x _ hadj _ =>
        have hle := k4_edge_from_two_ge x hadj.ne
        have hmem : s(2, x) ∈ q.edges := by
          have : s(2, x) ∈ q.reverse.edges := by rw [hr]; simp
          simpa [Walk.edges_reverse] using this
        exact (WithBot.coe_le_coe.mpr hle).trans (le_walkMaxWeight_of_mem_edges hmem)
  have h03 : algo4 (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn 0 3 = (4 : WithBot ℕ) := by
    rw [hM, appdMatrix_apply]
    apply minimaxDist_eq_of_walk_of_le
    · refine ⟨Walk.cons h01 (Walk.cons h12_adj (Walk.cons h23 Walk.nil)), ?_⟩
      simp only [walkMaxWeight_cons, walkMaxWeight_nil, mbstCounterexampleWeight_01,
        mbstCounterexampleWeight_12, mbstCounterexampleWeight_23]
      decide
    · intro q
      cases hr : q.reverse with
      | @cons _ x _ hadj _ =>
        have hle := k4_edge_from_three_ge x hadj.ne
        have hmem : s(3, x) ∈ q.edges := by
          have : s(3, x) ∈ q.reverse.edges := by rw [hr]; simp
          simpa [Walk.edges_reverse] using this
        exact (WithBot.coe_le_coe.mpr hle).trans (le_walkMaxWeight_of_mem_edges hmem)
  have h12 : algo4 (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn 1 2 = (2 : WithBot ℕ) := by
    rw [hM, appdMatrix_apply]
    apply minimaxDist_eq_of_walk_of_le
    · refine ⟨Walk.cons h12_adj Walk.nil, ?_⟩
      simp only [walkMaxWeight_cons, walkMaxWeight_nil, mbstCounterexampleWeight_12]
      decide
    · intro q
      cases hr : q.reverse with
      | @cons _ x _ hadj _ =>
        have hle := k4_edge_from_two_ge x hadj.ne
        have hmem : s(2, x) ∈ q.edges := by
          have : s(2, x) ∈ q.reverse.edges := by rw [hr]; simp
          simpa [Walk.edges_reverse] using this
        exact (WithBot.coe_le_coe.mpr hle).trans (le_walkMaxWeight_of_mem_edges hmem)
  have h00 : algo4 (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn 0 0 = ⊥ := by
    rw [hM, appdMatrix_apply, minimaxDist_self]
  have hwid : algo4Widest (⊤ : SimpleGraph (Fin 4)) intK4Weight hn 0 1 = (5 : WithTop ℤ) := by
    rw [algo4Widest_correct hconn intK4Weight hn, widestAppdMatrix_apply]
    apply widestPathDist_eq_of_walk_of_ge
    · refine ⟨Walk.cons h03_adj (Walk.cons h31 Walk.nil), ?_⟩
      simp only [walkMinWeight_cons, walkMinWeight_nil, intK4Weight,
        show s((3 : Fin 4), (1 : Fin 4)) = s(1, 3) from Sym2.eq_swap,
        mbstCounterexampleWeight_03, mbstCounterexampleWeight_13]
      decide
    · intro q
      cases q with
      | @cons _ x _ hadj _ =>
        have hle := k4_edge_from_zero_le x hadj.ne
        exact (walkMinWeight_le_of_mem_edges (by simp)).trans (WithTop.coe_le_coe.mpr hle)
  refine ⟨hM, hasc, h02, h03, h12, h00, hwid, hfw, ?_⟩
  obtain ⟨hMST, hnodup, _, hmem⟩ := primTree_isMST hconn mbstCounterexampleWeight hn
  rw [primEdges_eq_map] at hnodup hmem
  let es := sortOrientedEdgesDesc mbstCounterexampleWeight
    (primOrientedEdges (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn)
  let T := primTree (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn
  have hperm := sortOrientedEdgesDesc_perm mbstCounterexampleWeight
    (primOrientedEdges (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn)
  have hL_perm := hperm.map edgePairToSym2
  have hL_nodup : (es.map edgePairToSym2).Nodup := hL_perm.nodup_iff.mpr hnodup
  have hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet :=
    fun e => hL_perm.mem_iff.trans (hmem e)
  have hdesc := sortOrientedEdgesDesc_isDescending mbstCounterexampleWeight
    (primOrientedEdges (⊤ : SimpleGraph (Fin 4)) mbstCounterexampleWeight hn)
  refine ⟨?_, ?_, ?_⟩
  · rw [algo13ApplyOrder_correct hMST hL_nodup hL_mem hdesc (List.reverse_perm _), ← hM]
  · simpa using sum_algo4_unordered_pairs_eq hMST.1.2 hL_nodup hL_mem
  · exact (algo4TotalOps_le_seven_sq hMST.1.2 hL_nodup hL_mem).2

end ConcreteWitness

end Papers.arxiv_2407_07058
