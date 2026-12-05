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

public import Papers.arxiv_2412_06856.Classification
import Mathlib.Tactic.Ring

/-!
# Classification of Diagonal Equivalence Classes of Cardinality Four

This module formalizes Corollary 4.7 (4) of Michael Neubauer and Harmony Vargas, *A note on
Diagonal sequences of integer partitions* (`arXiv:2412.06856v1`), classifying diagonal sequences
$d \in \Delta(n)$ and their equivalence classes $[d]$ when $|[d]| = 4$, together with the
compiling erratum witness for `main.tex` line 582.

## Main declarations

* `Papers.arxiv_2412_06856.card_diagClass_eq_four_of_four_a`,
  `card_diagClass_eq_four_of_four_b`, `card_diagClass_eq_four_of_four_c`,
  `card_diagClass_eq_four_of_four_d`, `card_diagClass_eq_four_of_four_e`: sufficiency for all
  five families of Corollary 4.7 (4).
* `Papers.arxiv_2412_06856.card_diagClass_eq_four_iff`: full characterization of
  `#(diagClass n d) = 4`.
* `Papers.arxiv_2412_06856.classification_four_c_printed_first_partition_sum`: erratum witness
  for Corollary 4.7 (4)(c) (`main.tex`, line 582).

## Formalization Notes (`main.tex`, `arXiv:2412.06856v1`)

* Line 580 (Corollary 4.7 (4)(b)): `$[\,d\,] = (1, 2, 3, 3)$` is a notation typo for
  $d = (1, 2, 3, 3)$.
* Line 582 (Corollary 4.7 (4)(c)): for $d = (1, 2, \dots, q, 2^{(k)}, 1^{(l)})$ ($q, k, l \ge 2$,
  $n = \binom{q+1}{2} + 2k + l$), the printed first partition
  $(q + k + l, q + k, q - 2, \dots, 1)$ sums to $n + 1$ (e.g. `[6, 4]` sums to `10 ≠ 9` at
  `q = k = l = 2`); replacing $q + k$ by $q - 1 + k$ yields a valid partition in `[d]`.
* Lines 576–587 (Corollary 4.7 (4)): necessity also includes the boundary cases
  $d = (1, 2, 3, 3)$ ($q = 3, k = 1$), $d = (1, 2, 2, 1^{(k)})$ ($q = 2, k = 1$), and
  $d = (1, 2, 3, 1)$ ($b_{L-1} = 2, b_L = 1$, $n = 7$).
-/

public section

namespace Papers.arxiv_2412_06856

open scoped Finset

private theorem mem_diagClass_of_three_filter {n q k : ℕ} {α : n.Partition} {d : List ℕ}
    (hd_eq : d = diagFromBlocks q (fun i ↦ if i = 3 then k else 0))
    (hn' : q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * (if i = 3 then k else 0) = n)
    (hq : 3 ≤ q)
    (h_le : ∀ m, 1 ≤ m → m ≤ q → ∀ i, 1 ≤ i → i ≤ m → m ≤ partAt α i + i - 1)
    (h_mid : ∀ m, q < m → m ≤ q + k → ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 m ∧ S.card = 3 ∧
        ∀ i, 1 ≤ i → i ≤ m → (m ≤ partAt α i + i - 1 ↔ i ∈ S))
    (h_gt : ∀ m, q + k < m → ∀ i, 1 ≤ i → i ≤ m → ¬ m ≤ partAt α i + i - 1) :
    α ∈ diagClass n d := by
  refine mem_diagClass_of_diagFromBlocks hd_eq hn'
    (fun m hm1 hmq ↦ (diagSeq_eq_card_of_filter_eq α (Finset.Icc 1 m) (Finset.Subset.refl _)
      fun i hi1 him ↦ by rw [Finset.mem_Icc]; exact ⟨fun _ ↦ ⟨hi1, him⟩,
        fun _ ↦ h_le m hm1 hmq i hi1 him⟩).trans (by simp [Nat.card_Icc]))
    (fun m hqm ↦ ?_)
  rw [card_filter_Icc_single_block (by omega) hq hqm]
  rcases le_or_gt m (q + k) with hmqk | hgt_qk
  · rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
    rcases h_mid m hqm hmqk with ⟨S, hS, hScard, hS_iff⟩
    exact (diagSeq_eq_card_of_filter_eq α S hS hS_iff).trans hScard
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    exact (diagSeq_eq_card_of_filter_eq α ∅ (Finset.empty_subset _) fun i hi1 him ↦ by
      simp only [Finset.notMem_empty, iff_false]; exact h_gt m hgt_qk i hi1 him).trans
      Finset.card_empty

private theorem triple_subset_Icc_card_three {a b c : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset ℕ) ⊆ Finset.Icc 1 c ∧ ({a, b, c} : Finset ℕ).card = 3 :=
  ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢; omega,
    by rw [Finset.card_insert_of_notMem, Finset.card_pair]; all_goals simp; omega⟩

private theorem card_diagClass_eq_four_of_four_a_gen {n q k : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
    (hqk : q = 3 ∨ 2 ≤ k) (hn : n = q * (q + 1) / 2 + 3 * k)
    {d : List ℕ} (hd_eq : d = diagFromBlocks q (fun i ↦ if i = 3 then k else 0))
    (hd : d ∈ diagSeqSet n) : #(diagClass n d) = 4 ∧ HasFourSortedParts n d
      ((q + k) :: (q - 1 + k) :: (q - 2 + k) :: (List.range' 1 (q - 3)).reverse)
      ((q + k) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse ++ List.replicate k 1)
      ((q + k) :: (List.range' 3 (q - 3)).reverse ++ List.replicate (k + 1) 2 ++ [1])
      ((List.range' 4 (q - 3)).reverse ++ List.replicate (k + 1) 3 ++ [2, 1]) := by
  let s : ℕ → ℕ := fun i ↦ if i = 3 then k else 0
  have hn' : q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * s i = n := by
    rw [sum_Icc_single_block q 3 k (by omega) hq]; omega
  have hcard : #(diagClass n d) = 4 :=
    card_diagClass_single_jump_of_blocks (by omega) hq hk hqk hd_eq hd
  let α₁ := upperPartitionOfDiag d hd; let α₄ := lowerPartitionOfDiag d hd
  have hsort₁ : α₁.parts.sort (· ≥ ·) =
      (q + k) :: (q - 1 + k) :: (q - 2 + k) :: (List.range' 1 (q - 3)).reverse := by
    have h := sort_parts_upper_three_step hd hq s hd_eq hn' (fun r hr _ ↦ by simp [s]; omega)
    dsimp only [α₁, s] at h ⊢; simpa using h
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have hsort₄ : α₄.parts.sort (· ≥ ·) =
      (List.range' 4 m).reverse ++ List.replicate (k + 1) 3 ++ [2, 1] := by
    dsimp only [α₄]; rw [lowerPartitionOfDiag_eq_lowerPartition hd,
      sort_parts_lowerPartition (by rw [diagList_upperPartitionOfDiag hd, hd_eq]),
      flatMap_reverse_range_split 3 m s (fun j hj ↦ by simp [s, show j + 1 ≠ 3 by omega])]
    simp [s, List.range_succ, add_comm]
  let l₂ := (m + 3 + k) :: (m + 3 - 1 + k) :: (List.range' 1 (m + 1)).reverse ++
    List.replicate k 1
  have hl₂_pw : l₂.Pairwise (· ≥ ·) := List.pairwise_cons.mpr
    ⟨fun x hx ↦ by simp at hx; omega, List.pairwise_cons.mpr
      ⟨fun x hx ↦ by simp at hx; omega, pairwise_ge_append_replicate
        (pairwise_ge_reverse_range' 1 _) k 1
        (fun y hy ↦ (mem_reverse_range'_iff.mp hy).1)⟩⟩
  have hl₂_pos : ∀ x ∈ l₂, 0 < x := fun x hx ↦ by dsimp only [l₂] at hx; simp at hx; omega
  have hl₂_sum : l₂.sum = n := by
    simp only [l₂, List.cons_append, List.sum_cons, List.sum_append, sum_reverse_range'_one,
      List.sum_replicate, smul_eq_mul]
    have htri : (m + 3) * (m + 3 + 1) = (m + 1) * (m + 1 + 1) + 2 * (2 * m + 5) := by ring
    omega
  let α₂ := partitionOfSortedList l₂ hl₂_pw hl₂_pos hl₂_sum
  have hpart₂ : ∀ i, 1 ≤ i → partAt α₂ i = if i = 1 then m + 3 + k else if i = 2 then m + 3 - 1 + k
      else if i ≤ m + 3 then m + 3 + 1 - i else if i ≤ m + 3 + k then 1 else 0 := by
    intro i hi; rw [partAt_partitionOfSortedList _ _ _ _ hi]
    rcases i with _ | _ | _ | j
    · omega
    · simp [l₂]
    · simp [l₂]
    · dsimp only [l₂]; rw [List.cons_append, List.cons_append,
        show j + 1 + 1 + 1 - 1 = (j + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
        getD_append_nat, List.length_reverse, List.length_range', getD_reverse_range',
        getD_replicate_nat]; split_ifs <;> omega
  have hmem₂ : α₂ ∈ diagClass n d := mem_diagClass_of_three_filter hd_eq hn' hq
    (fun r hr1 hrm i hi1 hir ↦ by rw [hpart₂ i hi1]; split_ifs <;> omega)
    (fun r hrm hrmk ↦ let ht := triple_subset_Icc_card_three le_rfl (by omega) (by omega : 2 < r)
      ⟨{1, 2, r}, ht.1, ht.2, fun i hi1 hir ↦ by rw [hpart₂ i hi1]; simp; split_ifs <;> omega⟩)
    (fun r hgt i hi1 hir ↦ by rw [hpart₂ i hi1]; split_ifs <;> omega)
  let l₃ := (m + 3 + k) :: (List.range' 3 m).reverse ++ List.replicate (k + 1) 2 ++ [1]
  have hl₃_pw : l₃.Pairwise (· ≥ ·) := by
    dsimp only [l₃]; rw [List.cons_append, List.cons_append]
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ by simp at hx; omega,
      pairwise_ge_append_replicate (pairwise_ge_append_replicate (pairwise_ge_reverse_range' 3 _)
        (k + 1) 2 (fun y hy ↦ by have := (mem_reverse_range'_iff.mp hy).1; omega)) 1 1
        (fun y hy ↦ by simp at hy; omega)⟩
  have hl₃_pos : ∀ x ∈ l₃, 0 < x := fun x hx ↦ by dsimp only [l₃] at hx; simp at hx; omega
  have hl₃_sum : l₃.sum = n := by
    simp only [l₃, List.sum_append, List.sum_cons, sum_reverse_range'_three, List.sum_replicate,
      smul_eq_mul, List.sum_nil]
    have htri : (m + 3) * (m + 3 + 1) = m * (m + 5) + 2 * (m + 6) := by ring
    omega
  let α₃ := partitionOfSortedList l₃ hl₃_pw hl₃_pos hl₃_sum
  have hpart₃ : ∀ i, 1 ≤ i → partAt α₃ i = if i = 1 then m + 3 + k
      else if i ≤ m + 3 - 2 then m + 3 + 1 - i else if i ≤ m + 3 + k - 1 then 2
      else if i = m + 3 + k then 1 else 0 := by
    intro i hi; rw [partAt_partitionOfSortedList _ _ _ _ hi]; dsimp only [l₃]
    rcases i with _ | _ | j
    · omega
    · simp
    · rw [List.cons_append, List.cons_append, Nat.add_sub_cancel,
        List.getD_cons_succ, getD_append_nat, getD_append_nat, List.length_append,
        List.length_reverse, List.length_range', List.length_replicate,
        getD_reverse_range', getD_replicate_nat]
      split_ifs <;>
        (try (rcases hdiff : j - (m + (k + 1)) with _ | _ <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hdiff ⊢)) <;>
        omega
  have hmem₃ : α₃ ∈ diagClass n d := mem_diagClass_of_three_filter hd_eq hn' hq
    (fun r hr1 hrm i hi1 hir ↦ by rw [hpart₃ i hi1]; split_ifs <;> omega)
    (fun r hrm hrmk ↦ by
      have ht := triple_subset_Icc_card_three le_rfl (by omega) (by omega : r - 1 < r)
      exact ⟨{1, r - 1, r}, ht.1, ht.2,
        fun i hi1 hir ↦ by rw [hpart₃ i hi1]; simp; split_ifs <;> omega⟩)
    (fun r hgt i hi1 hir ↦ by rw [hpart₃ i hi1]; split_ifs <;> omega)
  have hsort₂ : α₂.parts.sort (· ≥ ·) =
      (m + 3 + k) :: (m + 3 - 1 + k) :: (List.range' 1 (m + 3 - 2)).reverse ++
        List.replicate k 1 :=
    (sort_parts_partitionOfSortedList _ _ _ _).trans
      (by dsimp only [l₂]; rw [show m + 3 - 2 = m + 1 by omega, List.cons_append, List.cons_append])
  have hsort₃ : α₃.parts.sort (· ≥ ·) =
      (m + 3 + k) :: (List.range' 3 m).reverse ++ List.replicate (k + 1) 2 ++ [1] :=
    sort_parts_partitionOfSortedList _ _ _ _
  have h12 : α₁ ≠ α₂ := ne_of_sort_parts_ne fun heq ↦ by
    rw [hsort₁, hsort₂] at heq; have h := congrArg List.length heq; simp at h; omega
  have h13 : α₁ ≠ α₃ := ne_of_sort_parts_ne fun heq ↦ by
    rw [hsort₁, hsort₃] at heq; have h := congrArg (fun l ↦ l.getD 1 0) heq
    simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at h
    rw [getD_append_nat, getD_append_nat, List.length_append, List.length_reverse,
      List.length_range', List.length_replicate, getD_reverse_range', getD_replicate_nat] at h
    split_ifs at h <;> omega
  have h23 : α₂ ≠ α₃ := ne_of_sort_parts_ne fun heq ↦ by
    rw [hsort₂, hsort₃] at heq; have h := congrArg (fun l ↦ l.getD 1 0) heq
    simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at h
    rw [getD_append_nat, getD_append_nat, List.length_append, List.length_reverse,
      List.length_range', List.length_replicate, getD_reverse_range', getD_replicate_nat] at h
    split_ifs at h <;> omega
  have hlt4 : ∀ x ∈ (List.range' 4 m).reverse ++ List.replicate (k + 1) 3 ++ [2, 1],
      x < m + 3 + k := fun x hx ↦ by simp at hx; omega
  rw [show m + 3 - 3 = m by omega] at hsort₁ ⊢
  exact ⟨hcard, hasFourSortedParts_of_mem (upperPartitionOfDiag_mem_diagClass hd)
    hmem₂ hmem₃ (lowerPartitionOfDiag_mem_diagClass hd) h12 h13
    (ne_of_head_gt_all hsort₁ hsort₄ hlt4) h23
    (ne_of_head_gt_all (List.cons_append ▸ hsort₂) hsort₄ hlt4)
    (ne_of_head_gt_all (List.cons_append ▸ List.cons_append ▸ hsort₃) hsort₄ hlt4)
    hsort₁ hsort₂ hsort₃ hsort₄ hcard⟩

/-- Sufficiency for the cubic-jump four-element family: for `3 ≤ q`, `2 ≤ k`,
$n = q(q + 1)/2 + 3k$, and $d = (1, 2, \dots, q, 3^{(k)})$, `#(diagClass n d) = 4` and `[d]`
consists of the four partitions with sorted parts listed in the conclusion. -/
theorem card_diagClass_eq_four_of_four_a {n q k : ℕ} (hq : 3 ≤ q) (hk : 2 ≤ k)
    (hn : n = q * (q + 1) / 2 + 3 * k)
    {d : List ℕ} (hd_eq : d = diagFromBlocks q (fun i ↦ if i = 3 then k else 0))
    (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 4 ∧ HasFourSortedParts n d
      ((q + k) :: (q - 1 + k) :: (q - 2 + k) :: (List.range' 1 (q - 3)).reverse)
      ((q + k) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse ++ List.replicate k 1)
      ((q + k) :: (List.range' 3 (q - 3)).reverse ++ List.replicate (k + 1) 2 ++ [1])
      ((List.range' 4 (q - 3)).reverse ++ List.replicate (k + 1) 3 ++ [2, 1]) :=
  card_diagClass_eq_four_of_four_a_gen hq (by omega) (Or.inr hk) hn hd_eq hd

/-- Sufficiency for the sporadic $n = 9$ four-element case: for $n = 9$ and $d = (1, 2, 3, 3)$,
`#(diagClass 9 [1, 2, 3, 3]) = 4` and
`[d] = {[4, 3, 2], [4, 3, 1, 1], [4, 2, 2, 1], [3, 3, 2, 1]}`. -/
theorem card_diagClass_eq_four_of_four_b {n : ℕ} (hn : n = 9) {d : List ℕ}
    (hd_eq : d = [1, 2, 3, 3]) (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 4 ∧
      HasFourSortedParts n d [4, 3, 2] [4, 3, 1, 1] [4, 2, 2, 1] [3, 3, 2, 1] := by
  subst hn; subst hd_eq
  have hd_b : ([1, 2, 3, 3] : List ℕ) = diagFromBlocks 3 (fun i ↦ if i = 3 then 1 else 0) := by
    rw [diagFromBlocks_single_block 3 3 1 (by omega) le_rfl]; decide
  have h := card_diagClass_eq_four_of_four_a_gen le_rfl le_rfl (Or.inl rfl) (by decide) hd_b hd
  exact ⟨h.1, h.2.congr_lists (by decide) (by decide) (by decide) (by decide)⟩

private theorem card_diagClass_eq_four_of_four_c_gen {n q k l : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hl : 2 ≤ l) (hqk : q = 2 ∨ 2 ≤ k) (hn : n = q * (q + 1) / 2 + 2 * k + l)
    {d : List ℕ}
    (hd_eq : d = diagFromBlocks q (fun i ↦ if i = 2 then k else if i = 1 then l else 0))
    (hd : d ∈ diagSeqSet n) : #(diagClass n d) = 4 ∧ HasFourSortedParts n d
      ((q + k + l) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse)
      ((q + k + l) :: (List.range' 1 (q - 1)).reverse ++ List.replicate k 1)
      ((q + k) :: (List.range' 1 (q - 1)).reverse ++ List.replicate (k + l) 1)
      ((List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++
        List.replicate (l + 1) 1) := by
  let s : ℕ → ℕ := fun i ↦ if i = 2 then k else if i = 1 then l else 0
  have hn' : q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * s i = n := by
    rw [sum_Icc_two_one q k l hq]; omega
  have hj_eval : ∀ i, q ≤ i → diagJump d i =
      if i = q then q - 2 else if i = q + k then 1 else if i = q + k + l then 1 else 0 :=
    fun i hqi ↦ by rw [hd_eq, diagJump_two_one q k l i hq hk (by omega) hqi]
  have hcard : #(diagClass n d) = 4 :=
    card_diagClass_two_jumps hd (by rw [hd_eq, seqPeak_diagFromBlocks]) hk hl
      (by rw [hd_eq, diagFromBlocks_two_one q k l hq]; simp; omega)
      (fun i _ _ ↦ by rw [hj_eval i (by omega)]; split_ifs <;> omega)
      (by rw [hj_eval _ (by omega)]; rcases hqk with rfl | hk2 <;> split_ifs <;> omega)
      (by rw [hj_eval _ (by omega)]; split_ifs <;> omega)
      (fun i _ _ ↦ by rw [hj_eval i (by omega)]; split_ifs <;> omega)
      (by rw [hj_eval _ (by omega)]; split_ifs <;> omega)
  let α₁ := upperPartitionOfDiag d hd; let α₄ := lowerPartitionOfDiag d hd
  have hsort₁ : α₁.parts.sort (· ≥ ·) =
      (q + k + l) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse := by
    have h := sort_parts_upper_two_step hd hq s hd_eq hn'
      (fun r hr _ ↦ by simp [s, show r ≠ 2 by omega, show r ≠ 1 by omega])
    dsimp only [α₁, s] at h ⊢; simp only [OfNat.one_ne_ofNat, ↓reduceIte] at h
    rw [h, List.cons.injEq]; exact ⟨by omega, rfl⟩
  have hsort₄ : α₄.parts.sort (· ≥ ·) =
      (List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ List.replicate (l + 1) 1 := by
    have h := sort_parts_lower_two_block hd hq s hd_eq
      (fun r hr ↦ by simp [s, show r ≠ 2 by omega, show r ≠ 1 by omega])
    dsimp only [α₄, s] at h ⊢; simpa using h
  let l₂ := (q + k + l) :: (List.range' 1 (q - 1)).reverse ++ List.replicate k 1
  let l₃ := (q + k) :: (List.range' 1 (q - 1)).reverse ++ List.replicate (k + l) 1
  have hl₂_pw : l₂.Pairwise (· ≥ ·) := List.pairwise_cons.mpr ⟨fun x hx ↦ by simp at hx; omega,
    pairwise_ge_append_replicate (pairwise_ge_reverse_range' 1 _) k 1
      (fun y hy ↦ (mem_reverse_range'_iff.mp hy).1)⟩
  have hl₂_pos : ∀ x ∈ l₂, 0 < x := fun x hx ↦ by dsimp only [l₂] at hx; simp at hx; omega
  have hl₃_pw : l₃.Pairwise (· ≥ ·) := List.pairwise_cons.mpr ⟨fun x hx ↦ by simp at hx; omega,
    pairwise_ge_append_replicate (pairwise_ge_reverse_range' 1 _) (k + l) 1
      (fun y hy ↦ (mem_reverse_range'_iff.mp hy).1)⟩
  have hl₃_pos : ∀ x ∈ l₃, 0 < x := fun x hx ↦ by dsimp only [l₃] at hx; simp at hx; omega
  have hl₂_sum : l₂.sum = n := by
    rw [hn]; obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    simp only [l₂, List.sum_append, List.sum_cons, sum_reverse_range'_one, List.sum_replicate,
      smul_eq_mul, show m + 2 - 1 = m + 1 by omega]
    have hmul : (m + 2) * (m + 2 + 1) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
    have heq_g : (m + 1) * (m + 2) = (m + 1) * (m + 1 + 1) := by ring
    omega
  have hl₃_sum : l₃.sum = n := by
    rw [hn]; obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    simp only [l₃, List.sum_append, List.sum_cons, sum_reverse_range'_one, List.sum_replicate,
      smul_eq_mul, show m + 2 - 1 = m + 1 by omega]
    have hmul : (m + 2) * (m + 2 + 1) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
    have heq_g : (m + 1) * (m + 2) = (m + 1) * (m + 1 + 1) := by ring
    omega
  let α₂ := partitionOfSortedList l₂ hl₂_pw hl₂_pos hl₂_sum
  let α₃ := partitionOfSortedList l₃ hl₃_pw hl₃_pos hl₃_sum
  have hrhs_gt : ∀ m, q < m →
      ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ r ∈ Finset.Icc i q, s r).card =
        (if m ≤ q + k + l then 1 else 0) + (if m ≤ q + k then 1 else 0) := by
    have h0 : ∀ a, 3 ≤ a → ∑ r ∈ Finset.Icc a q, s r = 0 := fun a ha ↦ Finset.sum_eq_zero fun r hr ↦
      by rw [Finset.mem_Icc] at hr; simp [s, show r ≠ 2 by omega, show r ≠ 1 by omega]
    have hs2 : ∑ r ∈ Finset.Icc 2 q, s r = k := by
      rw [sum_Icc_succ_left_local hq, h0 3 le_rfl]; simp [s]
    have hs1 : ∑ r ∈ Finset.Icc 1 q, s r = l + k := by
      rw [sum_Icc_succ_left_local (by omega : 1 ≤ q), hs2]; simp [s]
    intro m hqm
    have hset : ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ r ∈ Finset.Icc i q, s r) =
        if m ≤ q + k then {1, 2} else if m ≤ q + k + l then {1} else ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; split_ifs with h1 h2
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hi1, _⟩, hle⟩ ↦ ?_, by rintro (rfl | rfl) <;> simp [hs1, hs2] <;> omega⟩
        by_contra hnot; push Not at hnot; rw [h0 i (by omega)] at hle; omega
      · simp only [Finset.mem_singleton]
        refine ⟨fun ⟨⟨hi1, _⟩, hle⟩ ↦ ?_, by rintro rfl; simp [hs1]; omega⟩
        by_contra hne1; rcases eq_or_lt_of_le (show 2 ≤ i by omega) with rfl | hi3 <;>
          [rw [hs2] at hle; rw [h0 i hi3] at hle] <;> omega
      · simp only [Finset.notMem_empty, iff_false, not_and, not_le]; intro ⟨hi1, _⟩
        have := Finset.sum_le_sum_of_subset (f := s) (Finset.Icc_subset_Icc_left (b := q) hi1)
        omega
    rw [hset]; split_ifs <;> simp; omega
  have hpart_gen : ∀ (a c : ℕ) (l_ac : List ℕ) (hpw : l_ac.Pairwise (· ≥ ·))
      (hpos : ∀ x ∈ l_ac, 0 < x) (hsum : l_ac.sum = n),
      l_ac = a :: (List.range' 1 (q - 1)).reverse ++ List.replicate c 1 →
      ∀ i, 1 ≤ i → partAt (partitionOfSortedList l_ac hpw hpos hsum) i =
        if i = 1 then a else if i ≤ q then q + 1 - i else if i ≤ q + c then 1 else 0 := by
    intro a c l_ac hpw hpos hsum hl_eq i hi
    rw [partAt_partitionOfSortedList _ _ _ _ hi, hl_eq]
    cases i with
    | zero => omega
    | succ j =>
      cases j with
      | zero => simp
      | succ j =>
        rw [List.cons_append, Nat.add_sub_cancel, List.getD_cons_succ, getD_append_nat,
          List.length_reverse, List.length_range', getD_reverse_range', getD_replicate_nat]
        split_ifs <;> omega
  have hmem₂ : α₂ ∈ diagClass n d := by
    refine mem_diagClass_of_diagFromBlocks hd_eq hn'
      (fun m hm1 hmq ↦ (diagSeq_eq_card_of_filter_eq α₂ (Finset.Icc 1 m) (Finset.Subset.refl _)
        fun i hi1 him ↦ by
          rw [Finset.mem_Icc, hpart_gen _ _ l₂ _ _ _ rfl i hi1]
          split_ifs <;> omega).trans (by simp [Nat.card_Icc]))
      (fun m hqm ↦ ?_)
    change diagSeq α₂ m = ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ r ∈ Finset.Icc i q, s r).card
    rw [hrhs_gt m hqm]
    let S : Finset ℕ := (if m ≤ q + k + l then {1} else ∅) ∪ (if m ≤ q + k then {m} else ∅)
    refine (diagSeq_eq_card_of_filter_eq α₂ S (fun x hx ↦ ?_) (fun i hi1 him ↦ ?_)).trans ?_
    · rcases Finset.mem_union.mp hx with hx1 | hx2
      · split_ifs at hx1 with h1 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hx1
        rw [hx1, Finset.mem_Icc]; omega
      · split_ifs at hx2 with h2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hx2
        rw [hx2, Finset.mem_Icc]; omega
    · rw [hpart_gen _ _ l₂ _ _ _ rfl i hi1]
      by_cases h1 : m ≤ q + k + l <;> by_cases h2 : m ≤ q + k <;> simp [S, h1, h2] <;>
        split_ifs <;> omega
    · by_cases h1 : m ≤ q + k + l <;> by_cases h2 : m ≤ q + k
      · simp only [S, h1, h2, ↓reduceIte]; exact Finset.card_pair (by omega)
      · simp [S, h1, h2]
      · simp [S, h1, h2]
      · simp [S, h1, h2]
  have hmem₃ : α₃ ∈ diagClass n d := by
    refine mem_diagClass_of_diagFromBlocks hd_eq hn'
      (fun m hm1 hmq ↦ (diagSeq_eq_card_of_filter_eq α₃ (Finset.Icc 1 m) (Finset.Subset.refl _)
        fun i hi1 him ↦ by
          rw [Finset.mem_Icc, hpart_gen _ _ l₃ _ _ _ rfl i hi1]
          split_ifs <;> omega).trans (by simp [Nat.card_Icc]))
      (fun m hqm ↦ ?_)
    change diagSeq α₃ m = ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ r ∈ Finset.Icc i q, s r).card
    rw [hrhs_gt m hqm, Nat.add_assoc, add_comm]
    let S : Finset ℕ := (if m ≤ q + k then {1} else ∅) ∪ (if m ≤ q + k + l then {m} else ∅)
    refine (diagSeq_eq_card_of_filter_eq α₃ S (fun x hx ↦ ?_) (fun i hi1 him ↦ ?_)).trans ?_
    · rcases Finset.mem_union.mp hx with hx1 | hx2
      · split_ifs at hx1 with h1 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hx1
        rw [hx1, Finset.mem_Icc]; omega
      · split_ifs at hx2 with h2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hx2
        rw [hx2, Finset.mem_Icc]; omega
    · rw [hpart_gen _ _ l₃ _ _ _ rfl i hi1]
      by_cases h1 : m ≤ q + k <;> by_cases h2 : m ≤ q + k + l <;> simp [S, h1, h2] <;>
        split_ifs <;> omega
    · by_cases h1 : m ≤ q + k <;> by_cases h2 : m ≤ q + k + l
      · simp only [S, h1, h2, ↓reduceIte, Finset.singleton_union]
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
        exact Finset.card_pair (by omega : (1 : ℕ) ≠ m)
      · omega
      · simp [S, h1, h2]; omega
      · simp [S, h1, h2]; omega
  have hsort₂ : α₂.parts.sort (· ≥ ·) =
      (q + k + l) :: (List.range' 1 (q - 1)).reverse ++ List.replicate k 1 :=
    sort_parts_partitionOfSortedList l₂ _ _ _
  have hsort₃ : α₃.parts.sort (· ≥ ·) =
      (q + k) :: (List.range' 1 (q - 1)).reverse ++ List.replicate (k + l) 1 :=
    sort_parts_partitionOfSortedList l₃ _ _ _
  have hne_len : ∀ {β γ : n.Partition} {l₁ l₂ : List ℕ},
      β.parts.sort (· ≥ ·) = l₁ → γ.parts.sort (· ≥ ·) = l₂ → l₁.length ≠ l₂.length → β ≠ γ :=
    fun h₁ h₂ hl ↦ ne_of_sort_parts_ne fun heq ↦ hl (by rw [← h₁, ← h₂, heq])
  have hlt4 : ∀ x ∈ (List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++
      List.replicate (l + 1) 1, x < q + k := fun x hx ↦ by simp at hx; omega
  exact ⟨hcard, hasFourSortedParts_of_mem (upperPartitionOfDiag_mem_diagClass hd)
    hmem₂ hmem₃ (lowerPartitionOfDiag_mem_diagClass hd)
    (hne_len hsort₁ hsort₂ (by simp; omega)) (hne_len hsort₁ hsort₃ (by simp; omega))
    (ne_of_head_gt_all hsort₁ hsort₄ fun x hx ↦ by have := hlt4 x hx; omega)
    (hne_len hsort₂ hsort₃ (by simp; omega))
    (ne_of_head_gt_all (List.cons_append ▸ hsort₂) hsort₄ fun x hx ↦ by have := hlt4 x hx; omega)
    (ne_of_head_gt_all (List.cons_append ▸ hsort₃) hsort₄ hlt4)
    hsort₁ hsort₂ hsort₃ hsort₄ hcard⟩

/-- Sufficiency for the two-step four-element family: for `2 ≤ q`, `2 ≤ k`, `2 ≤ l`,
$n = q(q + 1)/2 + 2k + l$, and $d = (1, 2, \dots, q, 2^{(k)}, 1^{(l)})$, `#(diagClass n d) = 4`
and `[d]` consists of the four partitions with sorted parts listed in the conclusion (having
second part $q - 1 + k$ in the first partition). -/
theorem card_diagClass_eq_four_of_four_c {n q k l : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hn : n = q * (q + 1) / 2 + 2 * k + l)
    {d : List ℕ}
    (hd_eq : d = diagFromBlocks q (fun i ↦ if i = 2 then k else if i = 1 then l else 0))
    (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 4 ∧ HasFourSortedParts n d
      ((q + k + l) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse)
      ((q + k + l) :: (List.range' 1 (q - 1)).reverse ++ List.replicate k 1)
      ((q + k) :: (List.range' 1 (q - 1)).reverse ++ List.replicate (k + l) 1)
      ((List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ List.replicate (l + 1) 1) :=
  card_diagClass_eq_four_of_four_c_gen hq (by omega) hl (Or.inr hk) hn hd_eq hd

/-- Sufficiency for the $q = 2$ two-step four-element family: for `2 ≤ k`, $n = k + 5$, and
$d = (1, 2, 2, 1^{(k)})$, `#(diagClass n d) = 4` and `[d]` consists of $(k + 3, 2)$,
$(k + 3, 1, 1)$, $(3, 1^{(k+2)})$, and $(2, 2, 1^{(k+1)})$. -/
theorem card_diagClass_eq_four_of_four_d {n k : ℕ} (hk : 2 ≤ k) (hn : n = k + 5)
    {d : List ℕ}
    (hd_eq : d = diagFromBlocks 2 (fun i ↦ if i = 2 then 1 else if i = 1 then k else 0))
    (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 4 ∧ HasFourSortedParts n d [k + 3, 2] [k + 3, 1, 1]
      (3 :: List.replicate (k + 2) 1) (2 :: 2 :: List.replicate (k + 1) 1) := by
  have h := card_diagClass_eq_four_of_four_c_gen le_rfl le_rfl hk (Or.inl rfl) (by omega) hd_eq hd
  refine ⟨h.1, h.2.congr_lists (by simp [show 2 + 1 + k = k + 3 by omega])
    (by simp [show 2 + 1 + k = k + 3 by omega]) ?_ (by simp)⟩
  have h1 : List.range' 1 (2 - 1) = [1] := by decide
  rw [h1, List.reverse_singleton, List.cons_append, List.singleton_append, ← List.replicate_succ,
    show 1 + k + 1 = k + 2 by omega]

private theorem list_eq_of_getD_eq_of_pos {l₁ l₂ : List ℕ}
    (h1 : ∀ x ∈ l₁, 0 < x) (h2 : ∀ x ∈ l₂, 0 < x)
    (hget : ∀ m, l₁.getD m 0 = l₂.getD m 0) : l₁ = l₂ := by
  have hlen : l₁.length = l₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha := hget l₁.length
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt] at ha
      have := h2 _ (List.getElem_mem hlt); omega
    · have ha := hget l₂.length
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hgt] at ha
      have := h1 _ (List.getElem_mem hgt); omega
  apply List.ext_getElem hlen; intro i hi1 hi2
  have ha := hget i; rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at ha

private theorem concrete_mem_diagClass_four {n : ℕ} (l d : List ℕ)
    (hd_pos : ∀ x ∈ d, 0 < x)
    (h : l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n)
    (hdiag : ∀ m, 1 ≤ m →
      ((Finset.Icc 1 m).filter fun i ↦ m ≤ l.getD (i - 1) 0 + i - 1).card = d.getD (m - 1) 0) :
    partitionOfSortedList l h.1 h.2.1 h.2.2 ∈ diagClass n d := by
  rw [mem_diagClass]
  refine list_eq_of_getD_eq_of_pos (fun _ hx ↦ pos_of_mem_diagList hx) hd_pos fun m ↦ ?_
  have h1 := getD_diagList (partitionOfSortedList l h.1 h.2.1 h.2.2) (k := m + 1) (by omega)
  rw [Nat.add_sub_cancel] at h1
  rw [h1, diagSeq_def]
  have heq : ((Finset.Icc 1 (m + 1)).filter fun i ↦
      m + 1 ≤ partAt (partitionOfSortedList l h.1 h.2.1 h.2.2) i + i - 1) =
      ((Finset.Icc 1 (m + 1)).filter fun i ↦ m + 1 ≤ l.getD (i - 1) 0 + i - 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hi, hle⟩ ↦
      ⟨hi, by rwa [partAt_partitionOfSortedList l h.1 h.2.1 h.2.2 hi.1] at hle⟩,
      fun ⟨hi, hle⟩ ↦ ⟨hi, by rwa [partAt_partitionOfSortedList l h.1 h.2.1 h.2.2 hi.1]⟩⟩
  rw [heq, hdiag (m + 1) (by omega), Nat.add_sub_cancel]

/-- Sufficiency for the boundary case `(4)(e)` (`b_{L-1} = 2, b_L = 1`): for $n = 7$ and
$d = (1, 2, 3, 1)$, `#(diagClass 7 [1, 2, 3, 1]) = 4` and
`[d] = {[4, 2, 1], [3, 3, 1], [3, 2, 2], [3, 2, 1, 1]}`. -/
theorem card_diagClass_eq_four_of_four_e {n : ℕ} (hn : n = 7) {d : List ℕ}
    (hd_eq : d = [1, 2, 3, 1]) (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 4 ∧
      HasFourSortedParts n d [4, 2, 1] [3, 3, 1] [3, 2, 2] [3, 2, 1, 1] := by
  subst hn; subst hd_eq; let s : ℕ → ℕ := fun i ↦ if i = 1 then 1 else 0
  have hd_b : ([1, 2, 3, 1] : List ℕ) = diagFromBlocks 3 s := by
    rw [diagFromBlocks_single_block 3 1 1 le_rfl (by omega)]; decide
  have hn' : 3 * (3 + 1) / 2 + ∑ i ∈ Finset.Icc 1 3, i * s i = 7 := by
    rw [sum_Icc_single_block 3 1 1 le_rfl (by omega)]
  have hcard : #(diagClass 7 [1, 2, 3, 1]) = 4 := card_diagClass_peak_step (by omega) hd_b hd
  have h421 : [4, 2, 1].Pairwise (· ≥ ·) ∧ (∀ x ∈ [4, 2, 1], 0 < x) ∧ [4, 2, 1].sum = 7 := by decide
  have h331 : [3, 3, 1].Pairwise (· ≥ ·) ∧ (∀ x ∈ [3, 3, 1], 0 < x) ∧ [3, 3, 1].sum = 7 := by decide
  have h322 : [3, 2, 2].Pairwise (· ≥ ·) ∧ (∀ x ∈ [3, 2, 2], 0 < x) ∧ [3, 2, 2].sum = 7 := by decide
  have h3211 : [3, 2, 1, 1].Pairwise (· ≥ ·) ∧
      (∀ x ∈ [3, 2, 1, 1], 0 < x) ∧ [3, 2, 1, 1].sum = 7 := by
    decide
  have hmem_fn : ∀ l : List ℕ, l ∈ [[4, 2, 1], [3, 3, 1], [3, 2, 2], [3, 2, 1, 1]] →
      ∀ m, 1 ≤ m →
        ((Finset.Icc 1 m).filter fun i ↦ m ≤ l.getD (i - 1) 0 + i - 1).card =
          ([1, 2, 3, 1] : List ℕ).getD (m - 1) 0 := by
    intro l hl m hm1
    rcases m with _ | _ | _ | _ | _ | m
    · omega
    · revert l hl; decide
    · revert l hl; decide
    · revert l hl; decide
    · revert l hl; decide
    · have hempty :
          ((Finset.Icc 1 (m + 5)).filter fun i ↦ m + 5 ≤ l.getD (i - 1) 0 + i - 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i hi; rw [Finset.mem_Icc] at hi
        rcases i with _ | _ | _ | _ | _ | i
        · omega
        · have hle4 : l.getD 0 0 ≤ 4 := by revert l hl; decide
          simp only [Nat.sub_self] at hi ⊢; omega
        · have hle3 : l.getD 1 0 ≤ 3 := by revert l hl; decide
          simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub]; omega
        · have hle2 : l.getD 2 0 ≤ 2 := by revert l hl; decide
          simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub]; omega
        · have hle1 : l.getD 3 0 ≤ 1 := by revert l hl; decide
          simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub]; omega
        · have hlen4 : l.length ≤ 4 := by revert l hl; decide
          have h0 : l.getD (i + 5 - 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
          rw [h0]; omega
      rw [hempty, Finset.card_empty, List.getD_eq_default _ _ (by simp)]
  have hd_pos : ∀ x ∈ ([1, 2, 3, 1] : List ℕ), 0 < x := by decide
  exact ⟨hcard, hasFourSortedParts_of_mem
    (concrete_mem_diagClass_four [4, 2, 1] [1, 2, 3, 1] hd_pos h421 (hmem_fn _ (by decide)))
    (concrete_mem_diagClass_four [3, 3, 1] [1, 2, 3, 1] hd_pos h331 (hmem_fn _ (by decide)))
    (concrete_mem_diagClass_four [3, 2, 2] [1, 2, 3, 1] hd_pos h322 (hmem_fn _ (by decide)))
    (concrete_mem_diagClass_four [3, 2, 1, 1] [1, 2, 3, 1] hd_pos h3211 (hmem_fn _ (by decide)))
    (ne_of_sort_parts_ne fun h ↦ by
      rw [sort_parts_partitionOfSortedList _ h421.1 h421.2.1 h421.2.2,
        sort_parts_partitionOfSortedList _ h331.1 h331.2.1 h331.2.2] at h; cases h)
    (ne_of_sort_parts_ne fun h ↦ by
      rw [sort_parts_partitionOfSortedList _ h421.1 h421.2.1 h421.2.2,
        sort_parts_partitionOfSortedList _ h322.1 h322.2.1 h322.2.2] at h; cases h)
    (ne_of_sort_parts_ne fun h ↦ by
      rw [sort_parts_partitionOfSortedList _ h421.1 h421.2.1 h421.2.2,
        sort_parts_partitionOfSortedList _ h3211.1 h3211.2.1 h3211.2.2] at h; cases h)
    (ne_of_sort_parts_ne fun h ↦ by
      rw [sort_parts_partitionOfSortedList _ h331.1 h331.2.1 h331.2.2,
        sort_parts_partitionOfSortedList _ h322.1 h322.2.1 h322.2.2] at h; cases h)
    (ne_of_sort_parts_ne fun h ↦ by
      rw [sort_parts_partitionOfSortedList _ h331.1 h331.2.1 h331.2.2,
        sort_parts_partitionOfSortedList _ h3211.1 h3211.2.1 h3211.2.2] at h; cases h)
    (ne_of_sort_parts_ne fun h ↦ by
      rw [sort_parts_partitionOfSortedList _ h322.1 h322.2.1 h322.2.2,
        sort_parts_partitionOfSortedList _ h3211.1 h3211.2.1 h3211.2.2] at h; cases h)
    (sort_parts_partitionOfSortedList _ h421.1 h421.2.1 h421.2.2)
    (sort_parts_partitionOfSortedList _ h331.1 h331.2.1 h331.2.2)
    (sort_parts_partitionOfSortedList _ h322.1 h322.2.1 h322.2.2)
    (sort_parts_partitionOfSortedList _ h3211.1 h3211.2.1 h3211.2.2) hcard⟩

/-- Classification of diagonal classes of cardinality `4`: for `d ∈ diagSeqSet n`,
`#(diagClass n d) = 4` iff one of five disjoint families holds: (a) `3 ≤ q`, `2 ≤ k`,
$n = q(q + 1)/2 + 3k$, $d = (1, \dots, q, 3^{(k)})$; (b) $n = 9$, $d = (1, 2, 3, 3)$;
(c) `2 ≤ q, k, l`, $n = q(q + 1)/2 + 2k + l$, $d = (1, \dots, q, 2^{(k)}, 1^{(l)})$;
(d) `2 ≤ k`, $n = k + 5$, $d = (1, 2, 2, 1^{(k)})$; or (e) $n = 7$, $d = (1, 2, 3, 1)$. -/
theorem card_diagClass_eq_four_iff {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 4 ↔ (∃ q ≥ 3, ∃ k ≥ 2, n = q * (q + 1) / 2 + 3 * k ∧
        d = diagFromBlocks q (fun i ↦ if i = 3 then k else 0) ∧
        HasFourSortedParts n d
          ((q + k) :: (q - 1 + k) :: (q - 2 + k) :: (List.range' 1 (q - 3)).reverse)
          ((q + k) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse ++ List.replicate k 1)
          ((q + k) :: (List.range' 3 (q - 3)).reverse ++ List.replicate (k + 1) 2 ++ [1])
          ((List.range' 4 (q - 3)).reverse ++ List.replicate (k + 1) 3 ++ [2, 1])) ∨
      (n = 9 ∧ d = [1, 2, 3, 3] ∧
        HasFourSortedParts n d [4, 3, 2] [4, 3, 1, 1] [4, 2, 2, 1] [3, 3, 2, 1]) ∨
      (∃ q ≥ 2, ∃ k ≥ 2, ∃ l ≥ 2, n = q * (q + 1) / 2 + 2 * k + l ∧
        d = diagFromBlocks q (fun i ↦ if i = 2 then k else if i = 1 then l else 0) ∧
        HasFourSortedParts n d
          ((q + k + l) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse)
          ((q + k + l) :: (List.range' 1 (q - 1)).reverse ++ List.replicate k 1)
          ((q + k) :: (List.range' 1 (q - 1)).reverse ++ List.replicate (k + l) 1)
          ((List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++
            List.replicate (l + 1) 1)) ∨
      (∃ k ≥ 2, n = k + 5 ∧
        d = diagFromBlocks 2 (fun i ↦ if i = 2 then 1 else if i = 1 then k else 0) ∧
        HasFourSortedParts n d [k + 3, 2] [k + 3, 1, 1]
          (3 :: List.replicate (k + 2) 1) (2 :: 2 :: List.replicate (k + 1) 1)) ∨
      (n = 7 ∧ d = [1, 2, 3, 1] ∧
        HasFourSortedParts n d [4, 2, 1] [3, 3, 1] [3, 2, 2] [3, 2, 1, 1]) := by
  constructor
  · intro hcard; obtain ⟨q, hq_def⟩ : ∃ q, seqPeak d = q := ⟨seqPeak d, rfl⟩
    have hprod := card_diagClass hd; rw [hcard, hq_def] at hprod
    rcases prod_eq_four_of_pos (fun i _ ↦ Nat.choose_pos (by omega)) hprod.symm with
      ⟨j, hj, hj4, hrest⟩ | ⟨j₁, hj₁, j₂, hj₂, hj12, h2₁, h2₂, hrest⟩
    · have hq_pos : 1 ≤ q := seqPeak_pos_of_mem_Ico hd hq_def hj
      have hj_eq := last_jump_eq_of_others_one hd hq_def hj hrest
      rw [Finset.mem_Ico] at hj; rw [hj_eq] at hj hj4 hrest
      rcases (jump_choose_eq_four_iff _ _).mp hj4 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ d.length)] at hb2
        obtain ⟨k, hk_def⟩ : ∃ k, d.length - q = k := ⟨d.length - q, rfl⟩
        have hk1 : 1 ≤ k := by omega
        have hle_q := getD_le_peak_of_ge hd hq_pos hq_def hj.1
        have hb2_val : d.getD (d.length - 1) 0 = 3 := by
          simpa [diagJump_def, List.getD_eq_default _ _ le_rfl] using hb2
        have hq3 : 3 ≤ q := by omega
        have hqk : q = 3 ∨ 2 ≤ k :=
          hk_def ▸ peak_eq_or_two_le_of_last_jump hd hq_pos hq_def (by omega) hb1 hb2
        obtain ⟨hn_eq, hd_eq⟩ := eq_diagFromBlocks_of_single_jump hd hq_def (by omega) hq3 hk1 hqk
          (by omega) hrest hb1 hb2
        rcases le_or_gt 2 k with hk2 | hk_lt2
        · exact Or.inl ⟨q, hq3, k, hk2, hn_eq, hd_eq,
            (card_diagClass_eq_four_of_four_a_gen hq3 hk1 hqk hn_eq hd_eq hd).2⟩
        · have hkq : k = 1 ∧ q = 3 := ⟨by omega, by omega⟩; rcases hkq with ⟨rfl, rfl⟩
          have hd_lit : d = [1, 2, 3, 3] := by
            rw [hd_eq, diagFromBlocks_single_block 3 3 1 (by omega) le_rfl]; decide
          exact Or.inr (Or.inl ⟨by omega, hd_lit,
            (card_diagClass_eq_four_of_four_b (by omega) hd_lit hd).2⟩)
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ d.length)] at hb2
        have hconst0 : ∀ r, q + 1 ≤ r → r ≤ d.length - 1 → diagJump d r = 0 := fun r hr1 hr2 ↦ by
          have hb0 := (jump_choose_eq_one_iff _ _).mp (hrest (r - 1)
            (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega))
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hb0
        have hq_eq_len : q = d.length - 1 := by
          by_contra hne
          have := hconst0 (d.length - 1) (by omega) le_rfl; omega
        have hd_q := getD_peak_eq_peak hd hq_pos hq_def
        rw [diagJump_def, List.getD_eq_default _ _ le_rfl, Nat.sub_zero, ← hq_eq_len] at hb2
        rw [diagJump_def, ← hq_eq_len] at hb1
        have hq_eq3 : q = 3 := by omega
        obtain ⟨_, hd_eq, hn_eq⟩ :=
          peak_step_boundary_params hd (by omega) hq_def (by omega) hrest
            (by rw [diagJump_def, ← hq_eq_len]; omega)
            (by rw [diagJump_def, List.getD_eq_default _ _ le_rfl, ← hq_eq_len]; omega)
        rw [hq_eq3] at hn_eq
        have hd_lit : d = [1, 2, 3, 1] := by
          rw [hd_eq, hq_eq3, diagFromBlocks_single_block 3 1 1 le_rfl (by omega)]; decide
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hd_lit,
          (card_diagClass_eq_four_of_four_e (by omega) hd_lit hd).2⟩)))
    · have hq_pos : 1 ≤ q := seqPeak_pos_of_mem_Ico hd hq_def hj₁
      obtain ⟨hj1_ge, hj1_lt'⟩ := Finset.mem_Ico.mp hj₁
      obtain ⟨hj2_ge, hj2_lt'⟩ := Finset.mem_Ico.mp hj₂
      have hj₂_eq : j₂ = d.length - 1 := by
        by_contra hne
        have hb0 := (jump_choose_eq_one_iff _ _).mp (hrest (d.length - 1)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega) (by omega))
        rw [Nat.sub_add_cancel (by omega : 1 ≤ d.length)] at hb0
        have hpos := diagJump_last_pos hd (by omega); omega
      subst hj₂_eq; have hpair1 := (jump_choose_eq_two_iff _ _).mp h2₁
      have hpair2 := (jump_choose_eq_two_iff _ _).mp h2₂
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d.length)] at hpair2
      have hj1_ne : j₁ + 1 ≠ d.length - 1 := fun heq ↦ by
        have h1 := hpair1.2; rw [heq, hpair2.1] at h1; omega
      obtain ⟨k, hk_def⟩ : ∃ k, j₁ + 1 - q = k := ⟨j₁ + 1 - q, rfl⟩
      obtain ⟨l, hl_def⟩ : ∃ l, d.length - (j₁ + 1) = l := ⟨d.length - (j₁ + 1), rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hl2 : 2 ≤ l := by omega
      have hlen_qkl : d.length = q + k + l := by omega
      have hj1_eq : j₁ = q + k - 1 := by omega
      have hdj1 : d.getD (j₁ + 1) 0 = d.getD j₁ 0 - 1 := by
        have h1 := hpair1.2; rw [diagJump_def, Nat.add_sub_cancel] at h1
        have hanti := getD_antitone_of_mem_diagSeqSet hd (i := j₁ + 1) (by rw [hq_def]; omega)
        rw [Nat.add_sub_cancel] at hanti; omega
      have hdL1 : d.getD (d.length - 1) 0 = 1 := by
        have hbL := hpair2.2
        rw [diagJump_def, List.getD_eq_default _ _ le_rfl, Nat.sub_zero] at hbL; exact hbL
      have hconst : ∀ r m,
          d.length - 1 - m = r → j₁ + 1 ≤ m → m ≤ d.length - 1 → d.getD m 0 = 1 := by
        intro r; induction r with
        | zero => intro m hr _ _; exact (show m = d.length - 1 by omega) ▸ hdL1
        | succ r ih =>
          intro m hr hm1 hm2
          have hb0 := (jump_choose_eq_one_iff _ _).mp (hrest m
            (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega) (by omega))
          have hanti := getD_antitone_of_mem_diagSeqSet hd (i := m + 1) (by rw [hq_def]; omega)
          rw [diagJump_def] at hb0; rw [Nat.add_sub_cancel] at hb0 hanti
          exact (show d.getD m 0 = d.getD (m + 1) 0 by omega).trans
            (ih (m + 1) (by omega) (by omega) (by omega))
      have hdj1_eq1 : d.getD (j₁ + 1) 0 = 1 := hconst _ (j₁ + 1) rfl le_rfl (by omega)
      have hle_q := getD_le_peak_of_ge hd hq_pos hq_def hj1_ge
      have hd_q := getD_peak_eq_peak hd hq_pos hq_def
      have hq2 : 2 ≤ q := by omega
      have hqk : q = 2 ∨ 2 ≤ k := by
        by_contra hnot; push Not at hnot; have hj1_q : j₁ = q := by omega
        have h0 : diagJump d q = 0 := by rw [← hj1_q]; exact hpair1.1
        rw [diagJump_def, hd_q] at h0; rw [hj1_q] at hdj1 hdj1_eq1; omega
      obtain ⟨hn_eq, hd_eq⟩ := eq_diagFromBlocks_of_two_jumps hd hq_def hq2 hk1 hl2 hlen_qkl
        (fun i hi h1 h2 ↦ hrest i hi (by omega) h2) (hj1_eq ▸ hpair1.1)
        (by rw [← Nat.sub_add_cancel (by omega : 1 ≤ q + k), ← hj1_eq]; exact hpair1.2)
        hpair2.1 hpair2.2
      rcases le_or_gt 2 k with hk2 | hk_lt2
      · exact Or.inr (Or.inr (Or.inl ⟨q, hq2, k, hk2, l, hl2, hn_eq, hd_eq,
          (card_diagClass_eq_four_of_four_c_gen hq2 hk1 hl2 hqk hn_eq hd_eq hd).2⟩))
      · have hkq : k = 1 ∧ q = 2 := ⟨by omega, by omega⟩; rcases hkq with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl2, by omega, hd_eq,
          (card_diagClass_eq_four_of_four_d hl2 (by omega) hd_eq hd).2⟩)))
  · rintro (⟨q, hq, k, hk, hn, hd_eq, _⟩ | ⟨hn, hd_eq, _⟩ |
      ⟨q, hq, k, hk, l, hl, hn, hd_eq, _⟩ | ⟨k, hk, hn, hd_eq, _⟩ | ⟨hn, hd_eq, _⟩)
    exacts [(card_diagClass_eq_four_of_four_a hq hk hn hd_eq hd).1,
      (card_diagClass_eq_four_of_four_b hn hd_eq hd).1,
      (card_diagClass_eq_four_of_four_c hq hk hl hn hd_eq hd).1,
      (card_diagClass_eq_four_of_four_d hk hn hd_eq hd).1,
      (card_diagClass_eq_four_of_four_e hn hd_eq hd).1]

/-! ### Source discrepancies verification (`main.tex`, line 582) -/

/-- Sum witness for the two-step four-element family: for $q, k, l \ge 2$ and
$n = q(q + 1)/2 + 2k + l$, the candidate $(q + k + l, q + k, q - 2, \dots, 2, 1)$ has sum
$n + 1 \ne n$ (in particular, `[6, 4]` sums to `10 ≠ 9` at `q = k = l = 2`), while replacing the
second part $q + k$ by $q - 1 + k$ yields a valid partition of $n$. -/
theorem classification_four_c_printed_first_partition_sum {q k l : ℕ}
    (hq : 2 ≤ q) (_hk : 2 ≤ k) (_hl : 2 ≤ l) :
    ((q + k + l) :: (q + k) :: (List.range' 1 (q - 2)).reverse).sum =
      q * (q + 1) / 2 + 2 * k + l + 1 ∧
    ((q + k + l) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse).sum =
      q * (q + 1) / 2 + 2 * k + l := by
  simp only [List.sum_cons, sum_reverse_range'_one]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩; rw [show m + 2 - 2 = m by omega]
  have hmul : (m + 2) * (m + 2 + 1) = m * (m + 1) + 2 * (2 * m + 3) := by ring
  omega

/-- Small boundary witnesses: the boundary diagonal sequences $d = (1, 1) \in \Delta(2)$,
$d = (1, 2, 2) \in \Delta(5)$, and $d = (1, 2, 3, 1) \in \Delta(7)$ have diagonal equivalence
classes of cardinalities `2`, `3`, and `4`, respectively. -/
theorem classification_small_boundary_examples :
    ([1, 1] : List ℕ) ∈ diagSeqSet 2 ∧
    ([1, 2, 2] : List ℕ) ∈ diagSeqSet 5 ∧
    ([1, 2, 3, 1] : List ℕ) ∈ diagSeqSet 7 ∧
    #(diagClass 2 [1, 1]) = 2 ∧
    HasTwoSortedParts 2 [1, 1] [2] [1, 1] ∧
    #(diagClass 5 [1, 2, 2]) = 3 ∧
    HasThreeSortedParts 5 [1, 2, 2] [3, 2] [3, 1, 1] [2, 2, 1] ∧
    #(diagClass 7 [1, 2, 3, 1]) = 4 ∧
    HasFourSortedParts 7 [1, 2, 3, 1] [4, 2, 1] [3, 3, 1] [3, 2, 2] [3, 2, 1, 1] := by
  have hd2_b : ([1, 1] : List ℕ) = diagFromBlocks 1 (fun i ↦ if i = 1 then 1 else 0) := by
    rw [diagFromBlocks_single_block 1 1 1 le_rfl le_rfl]; decide
  have hn2 : 1 * (1 + 1) / 2 + ∑ i ∈ Finset.Icc 1 1, i * (if i = 1 then 1 else 0) = 2 := by
    rw [sum_Icc_single_block 1 1 1 le_rfl le_rfl]
  have hd2 : ([1, 1] : List ℕ) ∈ diagSeqSet 2 :=
    hn2 ▸ hd2_b ▸ diagFromBlocks_mem_diagSeqSet 1 _
  have hd3_b : ([1, 2, 2] : List ℕ) = diagFromBlocks 2 (fun i ↦ if i = 2 then 1 else 0) := by
    rw [diagFromBlocks_single_block 2 2 1 (by omega) le_rfl]; decide
  have hn3 : 2 * (2 + 1) / 2 + ∑ i ∈ Finset.Icc 1 2, i * (if i = 2 then 1 else 0) = 5 := by
    rw [sum_Icc_single_block 2 2 1 (by omega) le_rfl]
  have hd3 : ([1, 2, 2] : List ℕ) ∈ diagSeqSet 5 :=
    hn3 ▸ hd3_b ▸ diagFromBlocks_mem_diagSeqSet 2 _
  have hd4_b : ([1, 2, 3, 1] : List ℕ) = diagFromBlocks 3 (fun i ↦ if i = 1 then 1 else 0) := by
    rw [diagFromBlocks_single_block 3 1 1 le_rfl (by omega)]; decide
  have hn4 : 3 * (3 + 1) / 2 + ∑ i ∈ Finset.Icc 1 3, i * (if i = 1 then 1 else 0) = 7 := by
    rw [sum_Icc_single_block 3 1 1 le_rfl (by omega)]
  have hd4 : ([1, 2, 3, 1] : List ℕ) ∈ diagSeqSet 7 :=
    hn4 ▸ hd4_b ▸ diagFromBlocks_mem_diagSeqSet 3 _
  have h2 := card_diagClass_eq_two_of_family le_rfl le_rfl (Or.inl rfl) (by decide) hd2_b hd2
  have h3 := card_diagClass_eq_three_of_three_a (by decide) le_rfl (Or.inl rfl) (by decide)
    hd3_b hd3
  have h4 := card_diagClass_eq_four_of_four_e rfl rfl hd4
  refine ⟨hd2, hd3, hd4, h2.1, ?_, h3.1, ?_, h4.1, h4.2⟩
  · simpa using h2.2
  · simpa using h3.2

end Papers.arxiv_2412_06856
