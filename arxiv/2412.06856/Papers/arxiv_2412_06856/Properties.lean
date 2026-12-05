module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Neubauer, Harmony Vargas, "A note
   on Diagonal sequences of integer partitions", arXiv:2412.06856 (v1),
   https://arxiv.org/abs/2412.06856. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06856.Defs
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Extremal Representatives and Properties of Diagonal Sequences

This module formalizes the first part of Section 2 of Michael Neubauer and Harmony Vargas,
*A note on Diagonal sequences of integer partitions* (`arXiv:2412.06856v1`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2412_06856.seqPeak`, `Papers.arxiv_2412_06856.seqTailMult`: constructive peak
  and tail-multiplicity extractors directly on diagonal sequence lists `d : List ℕ`.
* `Papers.arxiv_2412_06856.upperPartitionFromBlocks`,
  `Papers.arxiv_2412_06856.upperPartition`, `Papers.arxiv_2412_06856.upperPartitionOfDiag`:
  the distinct-parts representative $\overline{\alpha}$ of a diagonal equivalence class $[d]$, its
  part formula, strict decrease, diagonal sequence recovery, gap inversion, and uniqueness among
  partitions into distinct parts (`eq_upperPartition_iff_mem_distincts`).
* `Papers.arxiv_2412_06856.diagSeqSetEquivDistincts`,
  `Papers.arxiv_2412_06856.card_diagSeqSet_eq_card_distincts`,
  `Papers.arxiv_2412_06856.card_diagSeqSet_eq_card_odds`: explicit bijection between $\Delta(n)$
  and partitions of $n$ into distinct parts, and equality of $|\Delta(n)|$ with the numbers of
  distinct-part and odd-part partitions of $n$.
* `Papers.arxiv_2412_06856.lowerPartition`, `Papers.arxiv_2412_06856.lowerPartitionOfDiag`,
  `Papers.arxiv_2412_06856.sort_parts_lowerPartition`,
  `Papers.arxiv_2412_06856.coe_diagList_eq_parts_lowerPartition`,
  `Papers.arxiv_2412_06856.ne_upperPartition_iff_exists_Icc`,
  `Papers.arxiv_2412_06856.ne_lowerPartition_iff_exists_Icc`: the conjugate representative
  $\underline{\alpha} = \overline{\alpha}^*$, its explicit block decomposition, equality of the
  multiset of entries of $\delta(\alpha)$ with the multiset of parts of $\underline{\alpha}$, and
  adjacent-part characterizations of $\alpha \neq \overline{\alpha}$ and
  $\alpha \neq \underline{\alpha}$.

## Source correspondence

* `main.tex`, Section 2, `\label{prop:s}` (lines 232–306):
  `upperPartitionFromBlocks`, `card_parts_upperPartitionFromBlocks`,
  `partAt_upperPartitionFromBlocks`, `partAt_upperPartitionFromBlocks_strictAnti`,
  `upperPartitionFromBlocks_mem_distincts`, `diagList_upperPartitionFromBlocks`,
  `sub_partAt_upperPartitionFromBlocks`, `partAt_upperPartitionFromBlocks_last`.
* `main.tex`, Section 2, unlabelled corollary (lines 311–317):
  `diagSeqSetEquivDistincts`, `card_diagSeqSet_eq_card_distincts`, `card_diagSeqSet_eq_card_odds`.
* `main.tex`, Section 2, `\label{cor:twoalphasequal}` (lines 321–337):
  `lowerPartition`, `sort_parts_lowerPartition`, `count_parts_lowerPartition`,
  `coe_diagList_eq_parts_lowerPartition`, `ne_upperPartition_iff_exists_Ico`,
  `ne_upperPartition_iff_exists_Icc`, `ne_lowerPartition_iff_exists_Icc`.
-/

public section

namespace Papers.arxiv_2412_06856

open scoped Finset

/-! ### Constructive block-parameter extractors on sequence lists -/

/-- The maximum entry of a list `d` of natural numbers (equal to `0` on `[]`). -/
def seqPeak (d : List ℕ) : ℕ :=
  d.foldr max 0

/-- Unfolding lemma for `seqPeak`. -/
theorem seqPeak_def (d : List ℕ) : seqPeak d = d.foldr max 0 := by
  rfl

@[simp, grind =]
theorem seqPeak_nil : seqPeak [] = 0 := by
  rfl

/-- The tail multiplicity of `k` in a diagonal sequence list `d`, equal to `d.count k - 1` for
`1 ≤ k ≤ seqPeak d` and `0` otherwise. -/
def seqTailMult (d : List ℕ) (k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k ≤ seqPeak d then d.count k - 1 else 0

/-- Unfolding lemma for `seqTailMult`. -/
theorem seqTailMult_def (d : List ℕ) (k : ℕ) :
    seqTailMult d k = if 1 ≤ k ∧ k ≤ seqPeak d then d.count k - 1 else 0 := by
  rfl

@[simp, grind =]
theorem seqPeak_diagList {n : ℕ} (α : n.Partition) : seqPeak (diagList α) = diagPeak α := by
  rw [seqPeak_def, diagPeak_def]

@[simp, grind =]
theorem seqTailMult_diagList {n : ℕ} (α : n.Partition) :
    seqTailMult (diagList α) = diagTailMult α := by
  funext k; rw [seqTailMult_def, seqPeak_diagList, diagTailMult_def]

private theorem le_seqPeak_of_mem {d : List ℕ} {x : ℕ} (hx : x ∈ d) : x ≤ seqPeak d := by
  rw [seqPeak_def]
  induction d with
  | nil => cases hx
  | cons a l ih =>
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_max_left x _
    · exact (ih hx).trans (Nat.le_max_right a _)

private theorem seqPeak_le_of_forall_le {d : List ℕ} {b : ℕ} (h : ∀ x ∈ d, x ≤ b) :
    seqPeak d ≤ b := by
  rw [seqPeak_def]
  induction d with
  | nil => exact Nat.zero_le b
  | cons a l ih =>
    exact max_le (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

@[simp, grind =]
theorem seqPeak_diagFromBlocks (q : ℕ) (s : ℕ → ℕ) : seqPeak (diagFromBlocks q s) = q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · apply le_antisymm
    · apply seqPeak_le_of_forall_le
      intro x hx
      by_contra hgt
      have hcnt : (diagFromBlocks q s).count x = 0 := count_diagFromBlocks_of_gt s (by omega)
      exact (List.count_pos_iff.mpr hx).ne' hcnt
    · have hcnt : (diagFromBlocks q s).count q = s q + 1 := count_diagFromBlocks s hq le_rfl
      exact le_seqPeak_of_mem (List.count_pos_iff.mp (by omega))

/-- Recovering `s k` from `diagFromBlocks q s` via `seqTailMult` on `1 ≤ k ≤ q`. -/
theorem seqTailMult_diagFromBlocks {q k : ℕ} (s : ℕ → ℕ) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    seqTailMult (diagFromBlocks q s) k = s k := by
  rw [seqTailMult_def, seqPeak_diagFromBlocks, count_diagFromBlocks s hk1 hkq]
  simp [hk1, hkq]

/-- Every `d ∈ diagSeqSet n` equals `diagFromBlocks (seqPeak d) (seqTailMult d)`. -/
theorem eq_diagFromBlocks_of_mem_diagSeqSet {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    d = diagFromBlocks (seqPeak d) (seqTailMult d) := by
  rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩
  rw [seqPeak_diagList, seqTailMult_diagList]
  exact diagList_eq_diagFromBlocks α

/-- For `0 < n`, any `d ∈ diagSeqSet n` has positive peak `seqPeak d`. -/
theorem seqPeak_pos_of_mem_diagSeqSet {n : ℕ} (hn : 0 < n) {d : List ℕ}
    (hd : d ∈ diagSeqSet n) : 0 < seqPeak d := by
  rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩
  rw [seqPeak_diagList]; exact diagPeak_pos hn α

/-- Triangular-number plus weighted tail-multiplicity identity for any `d ∈ diagSeqSet n`. -/
theorem seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet {n : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) :
    seqPeak d * (seqPeak d + 1) / 2 +
      ∑ k ∈ Finset.Icc 1 (seqPeak d), k * seqTailMult d k = n := by
  rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩
  rw [seqPeak_diagList, seqTailMult_diagList]; exact diagPeak_triangular_add_sum_eq α

/-! ### The upper partition $\overline{\alpha}$ and distinct-part partitions -/

private def upperPartsList (q : ℕ) (s : ℕ → ℕ) : List ℕ :=
  (List.range q).map fun j ↦ q - j + ∑ k ∈ Finset.Icc (j + 1) q, s k

private theorem length_upperPartsList (q : ℕ) (s : ℕ → ℕ) :
    (upperPartsList q s).length = q := by simp [upperPartsList]

private theorem pos_of_mem_upperPartsList {q : ℕ} {s : ℕ → ℕ} {x : ℕ}
    (hx : x ∈ upperPartsList q s) : 0 < x := by
  rw [upperPartsList, List.mem_map] at hx
  rcases hx with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; omega

private theorem sum_Icc_succ_right {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]

private theorem sum_Icc_succ_left {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]

private theorem upperPartsList_succ (q : ℕ) (s : ℕ → ℕ) :
    upperPartsList (q + 1) s =
      (upperPartsList q s).map (· + (1 + s (q + 1))) ++ [1 + s (q + 1)] := by
  rw [upperPartsList, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · rw [upperPartsList, List.map_map]
    apply List.map_congr_left
    intro j hj; rw [List.mem_range] at hj
    dsimp only [Function.comp_apply]; rw [sum_Icc_succ_right (by omega)]; omega
  · simp

private theorem sum_map_add_const (l : List ℕ) (c : ℕ) :
    (l.map (· + c)).sum = l.sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.succ_mul]
    omega

private theorem triangular_succ (q : ℕ) :
    q * (q + 1) / 2 + (q + 1) = (q + 1) * (q + 2) / 2 := by
  have h2 : 2 * (q * (q + 1) / 2) = q * (q + 1) := by
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hmul : (m + m) * (m + m + 1) = 2 * (m * (2 * m + 1)) := by ring
      omega
    · have hmul : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
      omega
  have hprod : (q + 1) * (q + 2) = q * (q + 1) + 2 * (q + 1) := by ring
  omega

private theorem sum_upperPartsList (q : ℕ) (s : ℕ → ℕ) :
    (upperPartsList q s).sum = q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k := by
  induction q with
  | zero => simp [upperPartsList]
  | succ q ih =>
    rw [upperPartsList_succ, List.sum_append, List.sum_singleton, sum_map_add_const,
      length_upperPartsList, ih, sum_Icc_succ_right (by omega), ← triangular_succ q]
    have hmul : q * (1 + s (q + 1)) + (1 + s (q + 1)) = (q + 1) + (q + 1) * s (q + 1) := by ring
    omega

private theorem pairwise_gt_upperPartsList (q : ℕ) (s : ℕ → ℕ) :
    (upperPartsList q s).Pairwise (· > ·) := by
  rw [upperPartsList, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := q))
  intro j₁ j₂ hj₁ hj₂ hlt; rw [List.mem_range] at hj₁ hj₂
  have hsub : Finset.Icc (j₂ + 1) q ⊆ Finset.Icc (j₁ + 1) q :=
    Finset.Icc_subset_Icc_left (by omega)
  have hsum : ∑ k ∈ Finset.Icc (j₂ + 1) q, s k ≤ ∑ k ∈ Finset.Icc (j₁ + 1) q, s k :=
    Finset.sum_le_sum_of_subset hsub
  omega

private theorem upperPartsList_congr {q : ℕ} {s₁ s₂ : ℕ → ℕ}
    (h : ∀ k ∈ Finset.Icc 1 q, s₁ k = s₂ k) :
    upperPartsList q s₁ = upperPartsList q s₂ := by
  simp only [upperPartsList]
  apply List.map_congr_left
  intro j hj; rw [List.mem_range] at hj; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; exact h k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)

/-- The upper partition $\overline{\alpha} \in \mathcal{P}(n)$ constructed from block parameters
`q` and `s` satisfying $q(q + 1)/2 + \sum_{k=1}^q k s_k = n$, with $i$-th part
$q - i + 1 + \sum_{k=i}^q s_k$ for $1 \le i \le q$. -/
def upperPartitionFromBlocks (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) : n.Partition where
  parts := (upperPartsList q s : Multiset ℕ)
  parts_pos hx := pos_of_mem_upperPartsList (Multiset.mem_coe.mp hx)
  parts_sum := by rw [Multiset.sum_coe, sum_upperPartsList, hn]

/-- The non-increasing sorted parts list of `upperPartitionFromBlocks q s hn`. -/
theorem sort_parts_upperPartitionFromBlocks (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) :
    (upperPartitionFromBlocks q s hn).parts.sort (· ≥ ·) =
      (List.range q).map fun j ↦ q - j + ∑ k ∈ Finset.Icc (j + 1) q, s k := by
  change (upperPartsList q s : Multiset ℕ).sort (· ≥ ·) = upperPartsList q s
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ ((pairwise_gt_upperPartsList q s).imp le_of_lt)

/-- `upperPartitionFromBlocks q s hn` has exactly `q` parts. -/
@[simp, grind =]
theorem card_parts_upperPartitionFromBlocks (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) :
    (upperPartitionFromBlocks q s hn).parts.card = q := by
  change (upperPartsList q s : Multiset ℕ).card = q
  rw [Multiset.coe_card, length_upperPartsList]

/-- Formula for the `i`-th part of `upperPartitionFromBlocks q s hn` on `1 ≤ i ≤ q`. -/
theorem partAt_upperPartitionFromBlocks (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) {i : ℕ}
    (hi1 : 1 ≤ i) (hiq : i ≤ q) :
    partAt (upperPartitionFromBlocks q s hn) i = q - i + 1 + ∑ k ∈ Finset.Icc i q, s k := by
  rw [partAt_eq_getD_sort _ hi1, sort_parts_upperPartitionFromBlocks]
  have hlt : i - 1 < ((List.range q).map fun j ↦ q - j + ∑ k ∈ Finset.Icc (j + 1) q, s k).length :=
    by simp; omega
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [List.getElem_map, List.getElem_range]
  rw [Nat.sub_add_cancel hi1]; omega

/-- Beyond index `q`, `partAt (upperPartitionFromBlocks q s hn) i` vanishes. -/
theorem partAt_upperPartitionFromBlocks_of_gt (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) {i : ℕ} (hiq : q < i) :
    partAt (upperPartitionFromBlocks q s hn) i = 0 :=
  partAt_eq_zero_iff.mpr (Or.inr (by rw [card_parts_upperPartitionFromBlocks]; exact hiq))

/-- The parts of `upperPartitionFromBlocks q s hn` are strictly decreasing on `1, ..., q`. -/
theorem partAt_upperPartitionFromBlocks_strictAnti (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjq : j ≤ q) :
    partAt (upperPartitionFromBlocks q s hn) j < partAt (upperPartitionFromBlocks q s hn) i := by
  rw [partAt_upperPartitionFromBlocks q s hn (by omega) hjq,
    partAt_upperPartitionFromBlocks q s hn hi1 (by omega)]
  have hsub : Finset.Icc j q ⊆ Finset.Icc i q := Finset.Icc_subset_Icc_left (le_of_lt hij)
  have hsum : ∑ k ∈ Finset.Icc j q, s k ≤ ∑ k ∈ Finset.Icc i q, s k :=
    Finset.sum_le_sum_of_subset hsub
  omega

/-- `upperPartitionFromBlocks q s hn` belongs to `Nat.Partition.distincts n`. -/
theorem upperPartitionFromBlocks_mem_distincts (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) :
    upperPartitionFromBlocks q s hn ∈ Nat.Partition.distincts n := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  change (upperPartsList q s : Multiset ℕ).Nodup
  exact Multiset.coe_nodup.mpr ((pairwise_gt_upperPartsList q s).imp ne_of_gt)

/-- Adjacent-part gap inversion for `upperPartitionFromBlocks`: for `1 ≤ i < q`,
$\overline{\alpha}_i - \overline{\alpha}_{i+1} - 1 = s_i$. -/
theorem sub_partAt_upperPartitionFromBlocks (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) {i : ℕ}
    (hi1 : 1 ≤ i) (hiq : i < q) :
    partAt (upperPartitionFromBlocks q s hn) i -
      partAt (upperPartitionFromBlocks q s hn) (i + 1) - 1 = s i := by
  rw [partAt_upperPartitionFromBlocks q s hn hi1 (le_of_lt hiq),
    partAt_upperPartitionFromBlocks q s hn (by omega) hiq,
    sum_Icc_succ_left (le_of_lt hiq)]
  simp only [Nat.succ_eq_add_one]
  have hsub : q - i = q - (i + 1) + 1 := by omega
  rw [hsub]
  omega

/-- Last-part formula for `upperPartitionFromBlocks`: for `1 ≤ q`,
$\overline{\alpha}_q - 1 = s_q$. -/
theorem partAt_upperPartitionFromBlocks_last (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) (hq : 1 ≤ q) :
    partAt (upperPartitionFromBlocks q s hn) q - 1 = s q := by
  rw [partAt_upperPartitionFromBlocks q s hn hq le_rfl]; simp

private theorem count_map_range (m : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    ((List.range m).map f).count r = ((Finset.range m).filter fun j ↦ f j = r).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
      List.count_singleton, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : f m = r
    · simp [h]
    · simp [h]

theorem diagSeq_upperPartitionFromBlocks_le (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkq : k ≤ q) : diagSeq (upperPartitionFromBlocks q s hn) k = k := by
  rw [diagSeq_def]
  have hfilt :
      ((Finset.Icc 1 k).filter
        fun i ↦ k ≤ partAt (upperPartitionFromBlocks q s hn) i + i - 1) = Finset.Icc 1 k := by
    apply Finset.filter_eq_self.mpr
    intro i hi; rw [Finset.mem_Icc] at hi
    rw [partAt_upperPartitionFromBlocks q s hn hi.1 (hi.2.trans hkq)]; omega
  rw [hfilt, Nat.card_Icc]; omega

theorem diagSeq_upperPartitionFromBlocks_gt (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) {k : ℕ} (hqk : q < k) :
    diagSeq (upperPartitionFromBlocks q s hn) k =
      ((Finset.Icc 1 q).filter fun i ↦ k ≤ q + ∑ m ∈ Finset.Icc i q, s m).card := by
  rw [diagSeq_def]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hi1, _⟩, hcond⟩
    rcases le_or_gt i q with hiq | hgt
    · rw [partAt_upperPartitionFromBlocks q s hn hi1 hiq] at hcond; exact ⟨⟨hi1, hiq⟩, by omega⟩
    · rw [partAt_upperPartitionFromBlocks_of_gt q s hn hgt] at hcond; omega
  · rintro ⟨⟨hi1, hiq⟩, hcond⟩
    rw [partAt_upperPartitionFromBlocks q s hn hi1 hiq]
    exact ⟨⟨hi1, hiq.trans (le_of_lt hqk)⟩, by omega⟩

/-- The trimmed diagonal list of `upperPartitionFromBlocks q s hn` is `diagFromBlocks q s`. -/
@[simp, grind =]
theorem diagList_upperPartitionFromBlocks (q : ℕ) (s : ℕ → ℕ) {n : ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) :
    diagList (upperPartitionFromBlocks q s hn) = diagFromBlocks q s := by
  let u := upperPartitionFromBlocks q s hn
  change diagList u = diagFromBlocks q s
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hn0 : n = 0 := by simpa using hn.symm
    subst hn0; simp
  · let V : ℕ → ℕ := fun i ↦ q + ∑ m ∈ Finset.Icc i q, s m
    have hV_anti : ∀ {i₁ i₂}, 1 ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ q → V i₂ ≤ V i₁ := fun _ hi₁₂ _ ↦
      Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hi₁₂)) q
    have hpeak : diagPeak u = q := by
      rw [← seqPeak_diagList]; apply le_antisymm
      · apply seqPeak_le_of_forall_le
        intro x hx; rw [diagList_def, List.mem_map] at hx; rcases hx with ⟨j, _, rfl⟩
        rcases le_or_gt (j + 1) q with hjq | hjq
        · rw [diagSeq_upperPartitionFromBlocks_le q s hn (by omega) hjq]; exact hjq
        · rw [diagSeq_upperPartitionFromBlocks_gt q s hn hjq]
          exact (Finset.card_filter_le _ _).trans_eq (by simp)
      · have hdq : diagSeq u q = q := diagSeq_upperPartitionFromBlocks_le q s hn hq le_rfl
        have hqL : q ≤ diagLength u := (diagSeq_pos_iff_le_diagLength u hq).mp (by omega)
        have hmem : q ∈ diagList u := by
          rw [diagList_def, List.mem_map]
          exact ⟨q - 1, List.mem_range.mpr (by omega), by simpa [Nat.sub_add_cancel hq] using hdq⟩
        exact le_seqPeak_of_mem hmem
    have htail : ∀ r ∈ Finset.Icc 1 q, diagTailMult u r = s r := by
      intro r hr; rw [Finset.mem_Icc] at hr; rcases hr with ⟨hr1, hrq⟩
      let low : ℕ := if r = q then q else V (r + 1)
      have hq_le_low : q ≤ low := by dsimp only [low, V]; split_ifs <;> omega
      have hlow_add : low + s r = V r := by
        dsimp only [low, V]; split_ifs with hr_eq
        · subst hr_eq; simp
        · have hlt : r < q := lt_of_le_of_ne hrq hr_eq
          rw [sum_Icc_succ_left (le_of_lt hlt)]
          omega
      have hiff : ∀ k, 1 ≤ k → (diagSeq u k = r ↔ k = r ∨ (low < k ∧ k ≤ V r)) := by
        intro k hk1
        rcases le_or_gt k q with hkq | hqk
        · rw [diagSeq_upperPartitionFromBlocks_le q s hn hk1 hkq]
          constructor
          · exact Or.inl
          · rintro (hkr | ⟨_, _⟩)
            · exact hkr
            · omega
        · rw [diagSeq_upperPartitionFromBlocks_gt q s hn hqk]
          have hk_ne_r : k ≠ r := by omega
          constructor
          · intro hcard; right; constructor
            · by_contra hle_low
              have hlt_q : r < q := by
                by_contra hnr
                have hr_eq : r = q := by omega
                dsimp only [low] at hle_low; simp only [hr_eq, ↓reduceIte] at hle_low; omega
              have hlow_eq : low = V (r + 1) := by dsimp only [low]; simp [ne_of_lt hlt_q]
              have hsub : Finset.Icc 1 (r + 1) ⊆ (Finset.Icc 1 q).filter fun i ↦ k ≤ V i := by
                intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_filter, Finset.mem_Icc]
                have hVi := hV_anti hi.1 hi.2 (by omega)
                exact ⟨⟨hi.1, by omega⟩, by omega⟩
              have hcard_ge := Finset.card_le_card hsub; rw [Nat.card_Icc] at hcard_ge
              have hcard_eq : ((Finset.Icc 1 q).filter fun i ↦ k ≤ V i).card = r := hcard
              have hle_c : r + 1 ≤ r := by
                calc
                  r + 1 = r + 1 + 1 - 1 := by omega
                  _ ≤ ((Finset.Icc 1 q).filter fun i ↦ k ≤ V i).card := hcard_ge
                  _ = r := hcard_eq
              omega
            · by_contra hgt_Vr
              have hsub : (Finset.Icc 1 q).filter (fun i ↦ k ≤ V i) ⊆ Finset.Icc 1 (r - 1) := by
                intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi; rw [Finset.mem_Icc]
                refine ⟨hi.1.1, ?_⟩; by_contra hri
                have hVi := hV_anti hr1 (by omega) hi.1.2; omega
              have hcard_le := Finset.card_le_card hsub; rw [Nat.card_Icc] at hcard_le
              have hcard_eq : ((Finset.Icc 1 q).filter fun i ↦ k ≤ V i).card = r := hcard
              have hle_c : r ≤ r - 1 := by
                calc
                  r = ((Finset.Icc 1 q).filter fun i ↦ k ≤ V i).card := hcard_eq.symm
                  _ ≤ r - 1 + 1 - 1 := hcard_le
                  _ = r - 1 := by omega
              omega
          · rintro (hkr | ⟨hgt, hle⟩)
            · exact absurd hkr hk_ne_r
            · have hfilt_eq :
                  ((Finset.Icc 1 q).filter fun i ↦ k ≤ V i) = Finset.Icc 1 r := by
                ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
                constructor
                · rintro ⟨⟨hi1, hiq⟩, hkV⟩; refine ⟨hi1, ?_⟩; by_contra hri
                  have hlt_q : r < q := by omega
                  have hlow_eq : low = V (r + 1) := by dsimp only [low]; simp [ne_of_lt hlt_q]
                  have hVi : V i ≤ V (r + 1) := hV_anti (i₁ := r + 1) (by omega) (by omega) hiq
                  rw [hlow_eq] at hgt
                  omega
                · rintro ⟨hi1, hir⟩; exact ⟨⟨hi1, hir.trans hrq⟩, hle.trans (hV_anti hi1 hir hrq)⟩
              rw [hfilt_eq, Nat.card_Icc]; omega
      have hcnt : (diagList u).count r = s r + 1 := by
        rw [diagList_def, count_map_range]
        have hbij :
            ((Finset.range (diagLength u)).filter fun j ↦ diagSeq u (j + 1) = r).card =
              (insert r (Finset.Ioc low (V r))).card := by
          refine Finset.card_bij (fun j _ ↦ j + 1) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
            rw [hiff (j + 1) (by omega)] at hj; simpa [Finset.mem_insert, Finset.mem_Ioc] using hj.2
          · intro _ _ _ _ heq; omega
          · intro k hk; simp only [Finset.mem_insert, Finset.mem_Ioc] at hk
            have hk1 : 1 ≤ k := by omega
            have hdk : diagSeq u k = r := (hiff k hk1).mpr hk
            have hkL : k ≤ diagLength u := (diagSeq_pos_iff_le_diagLength u hk1).mp (by omega)
            refine ⟨k - 1, ?_, Nat.sub_add_cancel hk1⟩
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by simpa [Nat.sub_add_cancel hk1] using hdk⟩
        have hnotmem : r ∉ Finset.Ioc low (V r) := by simp [Finset.mem_Ioc]; omega
        rw [hbij, Finset.card_insert_of_notMem hnotmem, Nat.card_Ioc]; omega
      rw [diagTailMult_def, hpeak, hcnt]; simp [hr1, hrq]
    rw [diagList_eq_diagFromBlocks u, hpeak]; exact diagFromBlocks_congr htail

/-- The upper partition $\overline{\alpha}$ associated with a partition $\alpha \in \mathcal{P}(n)$:
the unique partition into distinct parts sharing the diagonal sequence of `α`. -/
def upperPartition {n : ℕ} (α : n.Partition) : n.Partition :=
  upperPartitionFromBlocks (diagPeak α) (diagTailMult α) (diagPeak_triangular_add_sum_eq α)

/-- Unfolding lemma for `upperPartition`. -/
theorem upperPartition_def {n : ℕ} (α : n.Partition) :
    upperPartition α =
      upperPartitionFromBlocks (diagPeak α) (diagTailMult α)
        (diagPeak_triangular_add_sum_eq α) := by
  rfl

/-- Constructive upper partition $\overline{\alpha} \in [d]$ associated with a diagonal sequence
`d ∈ diagSeqSet n`. -/
def upperPartitionOfDiag {n : ℕ} (d : List ℕ) (hd : d ∈ diagSeqSet n) : n.Partition :=
  upperPartitionFromBlocks (seqPeak d) (seqTailMult d)
    (seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet hd)

/-- Unfolding lemma for `upperPartitionOfDiag`. -/
theorem upperPartitionOfDiag_def {n : ℕ} (d : List ℕ) (hd : d ∈ diagSeqSet n) :
    upperPartitionOfDiag d hd =
      upperPartitionFromBlocks (seqPeak d) (seqTailMult d)
        (seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet hd) := by
  rfl

@[simp, grind =]
theorem upperPartitionOfDiag_diagList {n : ℕ} (α : n.Partition)
    (hd : diagList α ∈ diagSeqSet n := mem_diagSeqSet.mpr ⟨α, rfl⟩) :
    upperPartitionOfDiag (diagList α) hd = upperPartition α := by
  apply Nat.Partition.ext
  change (upperPartsList (seqPeak (diagList α)) (seqTailMult (diagList α)) : Multiset ℕ) =
    (upperPartsList (diagPeak α) (diagTailMult α) : Multiset ℕ)
  rw [seqPeak_diagList, seqTailMult_diagList]

@[simp, grind =]
theorem diagList_upperPartition {n : ℕ} (α : n.Partition) :
    diagList (upperPartition α) = diagList α := by
  rw [upperPartition_def, diagList_upperPartitionFromBlocks, ← diagList_eq_diagFromBlocks]

@[simp, grind =]
theorem diagList_upperPartitionOfDiag {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    diagList (upperPartitionOfDiag d hd) = d := by
  rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩
  rw [upperPartitionOfDiag_diagList, diagList_upperPartition]

/-- `upperPartition α` belongs to the diagonal class `diagClass n (diagList α)`. -/
theorem upperPartition_mem_diagClass {n : ℕ} (α : n.Partition) :
    upperPartition α ∈ diagClass n (diagList α) :=
  mem_diagClass.mpr (diagList_upperPartition α)

/-- `upperPartitionOfDiag d hd` belongs to the diagonal class `diagClass n d`. -/
theorem upperPartitionOfDiag_mem_diagClass {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    upperPartitionOfDiag d hd ∈ diagClass n d :=
  mem_diagClass.mpr (diagList_upperPartitionOfDiag hd)

/-- `upperPartition α` has distinct parts. -/
theorem upperPartition_mem_distincts {n : ℕ} (α : n.Partition) :
    upperPartition α ∈ Nat.Partition.distincts n :=
  upperPartitionFromBlocks_mem_distincts _ _ _

/-- `upperPartitionOfDiag d hd` has distinct parts. -/
theorem upperPartitionOfDiag_mem_distincts {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    upperPartitionOfDiag d hd ∈ Nat.Partition.distincts n :=
  upperPartitionFromBlocks_mem_distincts _ _ _

/-- Two partitions with the same diagonal list have the same `upperPartition`. -/
theorem upperPartition_eq_of_diagList_eq {n : ℕ} {α β : n.Partition}
    (h : diagList α = diagList β) : upperPartition α = upperPartition β := by
  have hpeak : diagPeak α = diagPeak β := by rw [diagPeak_def, diagPeak_def, h]
  have htail : diagTailMult α = diagTailMult β := by
    funext k; rw [diagTailMult_def, diagTailMult_def, h, hpeak]
  apply Nat.Partition.ext
  change (upperPartsList (diagPeak α) (diagTailMult α) : Multiset ℕ) =
    (upperPartsList (diagPeak β) (diagTailMult β) : Multiset ℕ)
  rw [hpeak, htail]

@[simp, grind =]
theorem upperPartition_conjugate {n : ℕ} (α : n.Partition) :
    upperPartition α.conjugate = upperPartition α :=
  upperPartition_eq_of_diagList_eq (diagList_conjugate α)

@[simp, grind =]
theorem upperPartition_upperPartition {n : ℕ} (α : n.Partition) :
    upperPartition (upperPartition α) = upperPartition α :=
  upperPartition_eq_of_diagList_eq (diagList_upperPartition α)

private theorem pairwise_gt_of_pairwise_ge_of_nodup {l : List ℕ}
    (hpw : l.Pairwise (· ≥ ·)) (hnd : l.Nodup) : l.Pairwise (· > ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw ⊢; rw [List.nodup_cons] at hnd
    exact ⟨fun b hb ↦ lt_of_le_of_ne (hpw.1 b hb) (fun heq ↦ hnd.1 (heq ▸ hb)), ih hpw.2 hnd.2⟩

private theorem getD_gt_of_pairwise_gt {l : List ℕ} (hpw : l.Pairwise (· > ·)) :
    ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ < l.length → l.getD j₂ 0 < l.getD j₁ 0 := by
  induction l with
  | nil => intro _ _ _ hj₂; simp at hj₂
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw; intro j₁ j₂ hj₁₂ hj₂
    cases j₂ with
    | zero => omega
    | succ j₂ =>
      simp only [List.length_cons] at hj₂
      cases j₁ with
      | zero =>
        have hj₂_lt : j₂ < l.length := by omega
        rw [List.getD_cons_zero, List.getD_cons_succ, List.getD_eq_getElem _ _ hj₂_lt]
        exact hpw.1 l[j₂] (List.getElem_mem hj₂_lt)
      | succ j₁ =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih hpw.2 (by omega) (by omega)

private theorem nodup_sort_ge_iff {s : Multiset ℕ} : (s.sort (· ≥ ·)).Nodup ↔ s.Nodup := by
  rw [← Multiset.coe_nodup, Multiset.sort_eq]

/-- A partition `α` of `n` has distinct parts if and only if `α = upperPartition α`. -/
theorem eq_upperPartition_iff_mem_distincts {n : ℕ} {α : n.Partition} :
    α ∈ Nat.Partition.distincts n ↔ α = upperPartition α := by
  constructor
  · intro hmem
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    let t := α.parts.card; let l := α.parts.sort (· ≥ ·)
    have hl_len : l.length = t := Multiset.length_sort _
    have hl_gt : l.Pairwise (· > ·) :=
      pairwise_gt_of_pairwise_ge_of_nodup (Multiset.pairwise_sort α.parts (· ≥ ·))
        (nodup_sort_ge_iff.mpr hmem)
    have hp_gt : ∀ {i : ℕ}, 1 ≤ i → i < t → partAt α (i + 1) < partAt α i := by
      intro i hi1 hit
      rw [partAt_eq_getD_sort α (by omega), partAt_eq_getD_sort α hi1]
      exact getD_gt_of_pairwise_gt hl_gt (by omega) (by rw [hl_len]; omega)
    let s' : ℕ → ℕ := fun i ↦ if i < t then partAt α i - partAt α (i + 1) - 1 else partAt α t - 1
    have hrec : ∀ m, m < t →
        m + 1 + ∑ k ∈ Finset.Icc (t - m) t, s' k = partAt α (t - m) := by
      intro m hmt; induction m with
      | zero =>
        have hpt : 0 < partAt α t := partAt_pos_iff.mpr ⟨by omega, le_rfl⟩
        simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton]
        dsimp only [s']; simp only [lt_irrefl, ↓reduceIte]; omega
      | succ m ih =>
        have hm_lt : m < t := by omega
        have hi_lt : t - (m + 1) < t := by omega
        have hsucc_idx : t - (m + 1) + 1 = t - m := by omega
        rw [sum_Icc_succ_left (by omega), hsucc_idx]
        have hstep := ih hm_lt; have hgt := hp_gt (by omega) hi_lt
        rw [hsucc_idx] at hgt
        have hs_val : s' (t - (m + 1)) = partAt α (t - (m + 1)) - partAt α (t - m) - 1 := by
          dsimp only [s']; simp [hi_lt, hsucc_idx]
        rw [hs_val]
        omega
    have hlist_eq : upperPartsList t s' = l := by
      apply List.ext_getElem
      · rw [length_upperPartsList, hl_len]
      · intro j hj₁ hj₂; rw [length_upperPartsList] at hj₁
        have hget : l[j] = partAt α (j + 1) := by
          rw [partAt_eq_getD_sort α (by omega)]
          change l[j] = l.getD (j + 1 - 1) 0
          rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj₂]
        simp only [upperPartsList, List.getElem_map, List.getElem_range]
        have hm : t - 1 - j < t := by omega
        have hidx : t - (t - 1 - j) = j + 1 := by omega
        have hr := hrec (t - 1 - j) hm; rw [hidx] at hr; rw [hget]; omega
    have hn' : t * (t + 1) / 2 + ∑ k ∈ Finset.Icc 1 t, k * s' k = n := by
      rw [← sum_upperPartsList, hlist_eq]; exact Nat.Partition.sum_sort_parts α
    have hα_eq : α = upperPartitionFromBlocks t s' hn' := by
      apply Nat.Partition.ext; change α.parts = (upperPartsList t s' : Multiset ℕ)
      rw [hlist_eq, Multiset.sort_eq]
    have hdlist : diagList α = diagFromBlocks t s' := by
      rw [hα_eq, diagList_upperPartitionFromBlocks]
    obtain ⟨ht_eq, hs_eq⟩ := eq_diagPeak_and_diagTailMult_of_diagList_eq hdlist
    rw [hα_eq, upperPartition_def]
    let β := upperPartitionFromBlocks t s' hn'
    have hpeakβ : diagPeak β = t := by
      rw [← seqPeak_diagList, show diagList β = diagFromBlocks t s' from
        diagList_upperPartitionFromBlocks t s' hn', seqPeak_diagFromBlocks]
    have htailβ : ∀ k ∈ Finset.Icc 1 t, diagTailMult β k = s' k := fun k hk ↦ by
      rw [← seqTailMult_diagList, show diagList β = diagFromBlocks t s' from
        diagList_upperPartitionFromBlocks t s' hn']
      exact seqTailMult_diagFromBlocks s' (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    apply partAt_ext; intro i hi1
    rcases le_or_gt i t with hit | hgt
    · rw [partAt_upperPartitionFromBlocks t s' hn' hi1 hit,
        partAt_upperPartitionFromBlocks (diagPeak β) (diagTailMult β) _ hi1 (hpeakβ ▸ hit)]
      have hsub1 : diagPeak β - i + 1 = t - i + 1 := by rw [hpeakβ]
      have hsum : ∑ k ∈ Finset.Icc i (diagPeak β), diagTailMult β k =
          ∑ k ∈ Finset.Icc i t, s' k := by
        rw [hpeakβ]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        exact htailβ k (Finset.mem_Icc.mpr ⟨hi1.trans hk.1, hk.2⟩)
      rw [hsub1, hsum]
    · rw [partAt_upperPartitionFromBlocks_of_gt t s' hn' hgt,
        partAt_upperPartitionFromBlocks_of_gt (diagPeak β) (diagTailMult β) _ (hpeakβ ▸ hgt)]
  · intro heq; rw [heq]; exact upperPartition_mem_distincts α

/-! ### Cardinality of $\Delta(n)$ via distinct-part and odd-part partitions -/

/-- Explicit constructive equivalence between diagonal sequences $\Delta(n)$ and partitions of `n`
into distinct parts, sending $d \mapsto \overline{\alpha}$ and $\alpha \mapsto \delta(\alpha)$. -/
def diagSeqSetEquivDistincts (n : ℕ) : diagSeqSet n ≃ Nat.Partition.distincts n where
  toFun d := ⟨upperPartitionOfDiag d.1 d.2, upperPartitionOfDiag_mem_distincts d.2⟩
  invFun α := ⟨diagList α.1, mem_diagSeqSet.mpr ⟨α.1, rfl⟩⟩
  left_inv d := Subtype.ext (diagList_upperPartitionOfDiag d.2)
  right_inv α := Subtype.ext <| by
    change upperPartitionOfDiag (diagList α.1) (mem_diagSeqSet.mpr ⟨α.1, rfl⟩) = α.1
    rw [upperPartitionOfDiag_diagList]
    exact (eq_upperPartition_iff_mem_distincts.mp α.2).symm

@[simp, grind =]
theorem coe_diagSeqSetEquivDistincts_apply {n : ℕ} (d : diagSeqSet n) :
    (diagSeqSetEquivDistincts n d : n.Partition) = upperPartitionOfDiag d.1 d.2 := by
  rfl

@[simp, grind =]
theorem coe_diagSeqSetEquivDistincts_symm_apply {n : ℕ} (α : Nat.Partition.distincts n) :
    ((diagSeqSetEquivDistincts n).symm α : List ℕ) = diagList α.1 := by
  rfl

/-- The number of diagonal sequences $|\Delta(n)|$ equals the number of partitions of `n` into
distinct parts. -/
theorem card_diagSeqSet_eq_card_distincts (n : ℕ) :
    #(diagSeqSet n) = #(Nat.Partition.distincts n) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (diagSeqSetEquivDistincts n)

/-- The number of diagonal sequences $|\Delta(n)|$ equals the number of partitions of `n` into odd
parts. -/
theorem card_diagSeqSet_eq_card_odds (n : ℕ) :
    #(diagSeqSet n) = #(Nat.Partition.odds n) := by
  rw [card_diagSeqSet_eq_card_distincts, Nat.Partition.card_odds_eq_card_distincts]

/-! ### The lower partition $\underline{\alpha} = \overline{\alpha}^*$ and adjacent-part gaps -/

/-- The lower partition $\underline{\alpha} = \overline{\alpha}^*$ associated with `α`. -/
def lowerPartition {n : ℕ} (α : n.Partition) : n.Partition :=
  (upperPartition α).conjugate

/-- Unfolding lemma for `lowerPartition`. -/
theorem lowerPartition_def {n : ℕ} (α : n.Partition) :
    lowerPartition α = (upperPartition α).conjugate := by
  rfl

/-- Constructive lower partition $\underline{\alpha} = \overline{\alpha}^* \in [d]$ associated with
`d ∈ diagSeqSet n`. -/
def lowerPartitionOfDiag {n : ℕ} (d : List ℕ) (hd : d ∈ diagSeqSet n) : n.Partition :=
  (upperPartitionOfDiag d hd).conjugate

/-- Unfolding lemma for `lowerPartitionOfDiag`. -/
theorem lowerPartitionOfDiag_def {n : ℕ} (d : List ℕ) (hd : d ∈ diagSeqSet n) :
    lowerPartitionOfDiag d hd = (upperPartitionOfDiag d hd).conjugate := by
  rfl

@[simp, grind =]
theorem lowerPartitionOfDiag_diagList {n : ℕ} (α : n.Partition)
    (hd : diagList α ∈ diagSeqSet n := mem_diagSeqSet.mpr ⟨α, rfl⟩) :
    lowerPartitionOfDiag (diagList α) hd = lowerPartition α := by
  rw [lowerPartitionOfDiag_def, upperPartitionOfDiag_diagList, lowerPartition_def]

@[simp, grind =]
theorem diagList_lowerPartition {n : ℕ} (α : n.Partition) :
    diagList (lowerPartition α) = diagList α := by
  rw [lowerPartition_def, diagList_conjugate, diagList_upperPartition]

@[simp, grind =]
theorem diagList_lowerPartitionOfDiag {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    diagList (lowerPartitionOfDiag d hd) = d := by
  rw [lowerPartitionOfDiag_def, diagList_conjugate, diagList_upperPartitionOfDiag]

/-- `lowerPartition α` belongs to `diagClass n (diagList α)`. -/
theorem lowerPartition_mem_diagClass {n : ℕ} (α : n.Partition) :
    lowerPartition α ∈ diagClass n (diagList α) :=
  mem_diagClass.mpr (diagList_lowerPartition α)

/-- `lowerPartitionOfDiag d hd` belongs to `diagClass n d`. -/
theorem lowerPartitionOfDiag_mem_diagClass {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    lowerPartitionOfDiag d hd ∈ diagClass n d :=
  mem_diagClass.mpr (diagList_lowerPartitionOfDiag hd)

/-- Two partitions with the same diagonal list have the same `lowerPartition`. -/
theorem lowerPartition_eq_of_diagList_eq {n : ℕ} {α β : n.Partition}
    (h : diagList α = diagList β) : lowerPartition α = lowerPartition β := by
  rw [lowerPartition_def, lowerPartition_def, upperPartition_eq_of_diagList_eq h]

@[simp, grind =]
theorem lowerPartition_conjugate {n : ℕ} (α : n.Partition) :
    lowerPartition α.conjugate = lowerPartition α :=
  lowerPartition_eq_of_diagList_eq (diagList_conjugate α)

@[simp, grind =]
theorem lowerPartition_lowerPartition {n : ℕ} (α : n.Partition) :
    lowerPartition (lowerPartition α) = lowerPartition α :=
  lowerPartition_eq_of_diagList_eq (diagList_lowerPartition α)

@[simp, grind =]
theorem lowerPartition_upperPartition {n : ℕ} (α : n.Partition) :
    lowerPartition (upperPartition α) = lowerPartition α :=
  lowerPartition_eq_of_diagList_eq (diagList_upperPartition α)

@[simp, grind =]
theorem upperPartition_lowerPartition {n : ℕ} (α : n.Partition) :
    upperPartition (lowerPartition α) = upperPartition α :=
  upperPartition_eq_of_diagList_eq (diagList_lowerPartition α)

private theorem count_conjugate_parts {n : ℕ} (μ : n.Partition) {k : ℕ} (hk : 1 ≤ k) :
    μ.conjugate.parts.count k = partAt μ k - partAt μ (k + 1) := by
  rw [Nat.Partition.conjugate_parts, Multiset.coe_count, YoungDiagram.rowLens,
    YoungDiagram.colLen_transpose, count_map_range]
  have hfilt :
      ((Finset.range ((YoungDiagram.ofPartition μ).rowLen 0)).filter
        fun j ↦ (YoungDiagram.ofPartition μ).transpose.rowLen j = k) =
        Finset.Ico (partAt μ (k + 1)) (partAt μ k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, YoungDiagram.rowLen_transpose, Finset.mem_Ico]
    have h1 : k ≤ (YoungDiagram.ofPartition μ).colLen j ↔ j < partAt μ k := by
      rw [partAt_of_pos μ hk, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      omega
    have h2 : k + 1 ≤ (YoungDiagram.ofPartition μ).colLen j ↔ j < partAt μ (k + 1) := by
      rw [partAt_succ, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      omega
    have htop : partAt μ k ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by
      rw [← partAt_succ]; exact partAt_anti μ le_rfl hk
    omega
  rw [hfilt, Nat.card_Ico]

/-- Multiplicity of `k` (`1 ≤ k ≤ q`) in `lowerPartition α` when `diagList α = diagFromBlocks q s`:
each `k` appears `s k + 1` times. -/
theorem count_parts_lowerPartition {n q k : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    (h : diagList α = diagFromBlocks q s) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    (lowerPartition α).parts.count k = s k + 1 := by
  obtain ⟨rfl, hs⟩ := eq_diagPeak_and_diagTailMult_of_diagList_eq h
  rw [lowerPartition_def, count_conjugate_parts _ hk1, upperPartition_def]
  have hsk : s k = diagTailMult α k := hs k (Finset.mem_Icc.mpr ⟨hk1, hkq⟩)
  rcases eq_or_lt_of_le hkq with hkeq | hlt
  · have hk_gt : diagPeak α < k + 1 := by omega
    rw [partAt_upperPartitionFromBlocks_of_gt _ _ _ hk_gt, Nat.sub_zero]
    have hlast := partAt_upperPartitionFromBlocks_last (diagPeak α) (diagTailMult α)
      (diagPeak_triangular_add_sum_eq α) (by omega)
    have hpos : 0 < partAt (upperPartitionFromBlocks (diagPeak α) (diagTailMult α)
        (diagPeak_triangular_add_sum_eq α)) (diagPeak α) :=
      partAt_pos_iff.mpr ⟨by omega, by rw [card_parts_upperPartitionFromBlocks]⟩
    have hpk_eq :
        partAt (upperPartitionFromBlocks (diagPeak α) (diagTailMult α)
          (diagPeak_triangular_add_sum_eq α)) k =
          partAt (upperPartitionFromBlocks (diagPeak α) (diagTailMult α)
            (diagPeak_triangular_add_sum_eq α)) (diagPeak α) := by
      rw [hkeq]
    have htail_eq : diagTailMult α k = diagTailMult α (diagPeak α) := by rw [hkeq]
    omega
  · have hsub := sub_partAt_upperPartitionFromBlocks (diagPeak α) (diagTailMult α)
      (diagPeak_triangular_add_sum_eq α) hk1 hlt
    have hanti := partAt_upperPartitionFromBlocks_strictAnti (diagPeak α) (diagTailMult α)
      (diagPeak_triangular_add_sum_eq α) hk1 (Nat.lt_succ_self k) hlt
    simp only [Nat.succ_eq_add_one] at hanti
    omega

/-- No part strictly larger than `q` appears in `lowerPartition α` when
`diagList α = diagFromBlocks q s`. -/
theorem count_parts_lowerPartition_of_gt {n q k : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    (h : diagList α = diagFromBlocks q s) (hqk : q < k) :
    (lowerPartition α).parts.count k = 0 := by
  obtain ⟨rfl, -⟩ := eq_diagPeak_and_diagTailMult_of_diagList_eq h
  rw [lowerPartition_def, count_conjugate_parts _ (by omega), upperPartition_def,
    partAt_upperPartitionFromBlocks_of_gt _ _ _ hqk,
    partAt_upperPartitionFromBlocks_of_gt _ _ _ (by omega)]

private def lowerBlocksList (q : ℕ) (s : ℕ → ℕ) : List ℕ :=
  (List.range q).reverse.flatMap fun j ↦ List.replicate (s (j + 1) + 1) (j + 1)

private theorem lowerBlocksList_succ (q : ℕ) (s : ℕ → ℕ) :
    lowerBlocksList (q + 1) s =
      List.replicate (s (q + 1) + 1) (q + 1) ++ lowerBlocksList q s := by
  simp [lowerBlocksList, List.range_succ]

private theorem count_lowerBlocksList (q r : ℕ) (s : ℕ → ℕ) :
    (lowerBlocksList q s).count r = if 1 ≤ r ∧ r ≤ q then s r + 1 else 0 := by
  induction q with
  | zero =>
    simp only [lowerBlocksList, List.range_zero, List.reverse_nil, List.flatMap_nil, List.count_nil]
    split_ifs <;> omega
  | succ q ih =>
    rw [lowerBlocksList_succ, List.count_append, List.count_replicate, ih]
    rcases eq_or_ne (q + 1) r with rfl | hne
    · simp [show 1 ≤ q + 1 by omega]
    · have hbeq : ((q + 1) == r) = false := beq_false_of_ne hne
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; split_ifs <;> omega

private theorem pairwise_ge_lowerBlocksList (q : ℕ) (s : ℕ → ℕ) :
    (lowerBlocksList q s).Pairwise (· ≥ ·) := by
  induction q with
  | zero => simp [lowerBlocksList]
  | succ q ih =>
    rw [lowerBlocksList_succ, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih, ?_⟩
    intro a ha b hb; rw [List.mem_replicate] at ha
    have hb_cnt : (lowerBlocksList q s).count b ≠ 0 := (List.count_pos_iff.mpr hb).ne'
    rw [count_lowerBlocksList] at hb_cnt
    split_ifs at hb_cnt with hbq <;> [omega; contradiction]

/-- Explicit sorted-parts formula for $\underline{\alpha}$: if `diagList α = diagFromBlocks q s`,
then the non-increasing parts of `lowerPartition α` are
$(q^{(s_q+1)}, (q-1)^{(s_{q-1}+1)}, \dots, 1^{(s_1+1)})$. -/
theorem sort_parts_lowerPartition {n q : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    (h : diagList α = diagFromBlocks q s) :
    (lowerPartition α).parts.sort (· ≥ ·) =
      (List.range q).reverse.flatMap fun j ↦ List.replicate (s (j + 1) + 1) (j + 1) := by
  change (lowerPartition α).parts.sort (· ≥ ·) = lowerBlocksList q s
  have hparts : (lowerPartition α).parts = (lowerBlocksList q s : Multiset ℕ) := by
    apply Multiset.ext.mpr; intro k; rw [Multiset.coe_count, count_lowerBlocksList]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte]
      exact Multiset.count_eq_zero.mpr fun h0 ↦ ((lowerPartition α).parts_pos h0).ne' rfl
    · split_ifs with hkq
      · exact count_parts_lowerPartition h hk1 hkq.2
      · exact count_parts_lowerPartition_of_gt h (by omega)
  rw [hparts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (pairwise_ge_lowerBlocksList q s)

/-- The multiset of entries of `diagList α` equals the multiset of parts of `lowerPartition α`. -/
theorem coe_diagList_eq_parts_lowerPartition {n : ℕ} (α : n.Partition) :
    (diagList α : Multiset ℕ) = (lowerPartition α).parts := by
  have hd := diagList_eq_diagFromBlocks α
  apply Multiset.ext.mpr; intro k; rw [Multiset.coe_count]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have h0_diag : (diagList α).count 0 = 0 :=
      List.count_eq_zero_of_not_mem fun hmem ↦ (pos_of_mem_diagList hmem).ne' rfl
    have h0_low : (lowerPartition α).parts.count 0 = 0 :=
      Multiset.count_eq_zero.mpr fun hmem ↦ ((lowerPartition α).parts_pos hmem).ne' rfl
    rw [h0_diag, h0_low]
  · rcases le_or_gt k (diagPeak α) with hkq | hqk
    · rw [hd, count_diagFromBlocks _ hk1 hkq, count_parts_lowerPartition hd hk1 hkq]
    · rw [hd, count_diagFromBlocks_of_gt _ hqk, count_parts_lowerPartition_of_gt hd hqk]

/-- The multiset of entries of `diagList (upperPartition α)` equals `(lowerPartition α).parts`. -/
theorem coe_diagList_upperPartition_eq_parts_lowerPartition {n : ℕ} (α : n.Partition) :
    (diagList (upperPartition α) : Multiset ℕ) = (lowerPartition α).parts := by
  rw [diagList_upperPartition, coe_diagList_eq_parts_lowerPartition]

/-- The multiset of entries of `diagList (lowerPartition α)` equals `(lowerPartition α).parts`. -/
theorem coe_diagList_lowerPartition_eq_parts_lowerPartition {n : ℕ} (α : n.Partition) :
    (diagList (lowerPartition α) : Multiset ℕ) = (lowerPartition α).parts := by
  rw [diagList_lowerPartition, coe_diagList_eq_parts_lowerPartition]

private theorem nodup_of_adj_ne {l : List ℕ} (hpw : l.Pairwise (· ≥ ·))
    (hadj : ∀ j, j + 1 < l.length → l.getD j 0 ≠ l.getD (j + 1) 0) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw; rw [List.nodup_cons]
    refine ⟨?_, ih hpw.2 fun j hj ↦ ?_⟩
    · cases l with
      | nil => simp
      | cons b t =>
        intro hmem; have hne0 : a ≠ b := by simpa using hadj 0 (by simp)
        rw [List.mem_cons] at hmem; rcases hmem with rfl | ht
        · exact hne0 rfl
        · rw [List.pairwise_cons] at hpw
          exact hne0 (le_antisymm (hpw.2.1 a ht) (hpw.1 b List.mem_cons_self))
    · simpa [List.getD_cons_succ] using hadj (j + 1) (by simpa using Nat.succ_lt_succ hj)

/-- `α ≠ upperPartition α` holds if and only if some adjacent pair of non-zero parts satisfies
`partAt α i = partAt α (i + 1)` (`1 ≤ i < α.parts.card`). -/
theorem ne_upperPartition_iff_exists_Ico {n : ℕ} {α : n.Partition} :
    α ≠ upperPartition α ↔
      ∃ i ∈ Finset.Ico 1 α.parts.card, partAt α i = partAt α (i + 1) := by
  rw [← not_iff_not]; push Not; rw [← eq_upperPartition_iff_mem_distincts]
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
  let l := α.parts.sort (· ≥ ·); have hl_len : l.length = α.parts.card := Multiset.length_sort _
  have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort α.parts (· ≥ ·)
  rw [← nodup_sort_ge_iff]
  change l.Nodup ↔ ∀ i, 1 ≤ i ∧ i < α.parts.card → partAt α i ≠ partAt α (i + 1)
  constructor
  · intro hnd i ⟨hi1, hit⟩
    have hgt := getD_gt_of_pairwise_gt (pairwise_gt_of_pairwise_ge_of_nodup hpw hnd)
      (j₁ := i - 1) (j₂ := i) (by omega) (by rw [hl_len]; exact hit)
    rw [partAt_eq_getD_sort α hi1, partAt_eq_getD_sort α (by omega)]
    change l.getD (i - 1) 0 ≠ l.getD (i + 1 - 1) 0
    rw [Nat.add_sub_cancel]
    exact ne_of_gt hgt
  · intro hall; refine nodup_of_adj_ne hpw fun j hj ↦ ?_; rw [hl_len] at hj
    have hne := hall (j + 1) ⟨by omega, hj⟩
    rw [partAt_eq_getD_sort α (by omega), partAt_eq_getD_sort α (by omega)] at hne
    simpa [show j + 1 + 1 - 1 = j + 1 by omega] using hne

/-- `α ≠ upperPartition α` holds if and only if `partAt α i = partAt α (i + 1)` for some
`1 ≤ i ≤ α.parts.card` (with the padded convention `partAt α (α.parts.card + 1) = 0`). -/
theorem ne_upperPartition_iff_exists_Icc {n : ℕ} {α : n.Partition} :
    α ≠ upperPartition α ↔
      ∃ i ∈ Finset.Icc 1 α.parts.card, partAt α i = partAt α (i + 1) := by
  rw [ne_upperPartition_iff_exists_Ico]
  constructor
  · rintro ⟨i, hi, heq⟩; rw [Finset.mem_Ico] at hi
    exact ⟨i, Finset.mem_Icc.mpr ⟨hi.1, le_of_lt hi.2⟩, heq⟩
  · rintro ⟨i, hi, heq⟩; rw [Finset.mem_Icc] at hi
    rcases eq_or_lt_of_le hi.2 with hi_eq | hlt
    · have hpos : 0 < partAt α i := partAt_pos_iff.mpr ⟨hi.1, hi.2⟩
      have hzero : partAt α (i + 1) = 0 := partAt_eq_zero_iff.mpr (Or.inr (by omega)); omega
    · exact ⟨i, Finset.mem_Ico.mpr ⟨hi.1, hlt⟩, heq⟩

/-- `α = lowerPartition α` holds if and only if every adjacent gap satisfies
`partAt α i - partAt α (i + 1) ≤ 1` for `1 ≤ i ≤ α.parts.card` (with
`partAt α (α.parts.card + 1) = 0`). -/
theorem eq_lowerPartition_iff_forall_sub_le_one {n : ℕ} {α : n.Partition} :
    α = lowerPartition α ↔
      ∀ i ∈ Finset.Icc 1 α.parts.card, partAt α i - partAt α (i + 1) ≤ 1 := by
  have hconj : α = lowerPartition α ↔ α.conjugate = upperPartition α.conjugate := by
    rw [lowerPartition_def, upperPartition_conjugate]
    exact ⟨fun h ↦ by simpa using congrArg Nat.Partition.conjugate h,
      fun h ↦ by simpa using congrArg Nat.Partition.conjugate h⟩
  rw [hconj, ← eq_upperPartition_iff_mem_distincts]
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
    Multiset.nodup_iff_count_le_one]
  constructor
  · intro hall i hi; rw [Finset.mem_Icc] at hi
    rw [← count_conjugate_parts α hi.1]; exact hall i
  · intro hall k; rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h0 : α.conjugate.parts.count 0 = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ (α.conjugate.parts_pos hmem).ne' rfl
      omega
    · rw [count_conjugate_parts α hk1]
      rcases le_or_gt k α.parts.card with hkt | hgt
      · exact hall k (Finset.mem_Icc.mpr ⟨hk1, hkt⟩)
      · have hp0 : partAt α k = 0 := partAt_eq_zero_iff.mpr (Or.inr hgt); omega

/-- `α ≠ lowerPartition α` holds if and only if `1 < partAt α i - partAt α (i + 1)` for some
`1 ≤ i ≤ α.parts.card` (with `partAt α (α.parts.card + 1) = 0`). -/
theorem ne_lowerPartition_iff_exists_Icc {n : ℕ} {α : n.Partition} :
    α ≠ lowerPartition α ↔
      ∃ i ∈ Finset.Icc 1 α.parts.card, 1 < partAt α i - partAt α (i + 1) := by
  rw [← not_iff_not]; push Not; exact eq_lowerPartition_iff_forall_sub_le_one

end Papers.arxiv_2412_06856
