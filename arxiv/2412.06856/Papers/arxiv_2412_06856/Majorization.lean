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

public import Papers.arxiv_2412_06856.Peeling
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Majorization Order on Diagonal Equivalence Classes and Stratified Upper Extrema

This module formalizes the first half of Section 3 of Michael Neubauer and Harmony Vargas,
*A note on Diagonal sequences of integer partitions* (`arXiv:2412.06856v1`), proved in Lean with
standard axioms on `Nat.Partition.Dominates` from `TauCeti`.

## Main declarations

* `Papers.arxiv_2412_06856.dominates_iff_forall_sum_Icc_partAt`,
  `Papers.arxiv_2412_06856.dominates_iff_forall_Icc_min_parts`: equivalence between canonical
  `Nat.Partition.Dominates` and the prefix-sum characterization up to $\min(s, t)$.
* `Papers.arxiv_2412_06856.upperPartition_dominates`,
  `Papers.arxiv_2412_06856.dominates_lowerPartition`,
  `Papers.arxiv_2412_06856.upperPartitionOfDiag_dominates`,
  `Papers.arxiv_2412_06856.dominates_lowerPartitionOfDiag`,
  `Papers.arxiv_2412_06856.eq_upperPartitionOfDiag_of_forall_dominates`,
  `Papers.arxiv_2412_06856.eq_lowerPartitionOfDiag_of_forall_dominated`: proof that
  $\overline{\alpha} \succ \alpha \succ \underline{\alpha}$ for every $\alpha \in [d]$ and
  uniqueness of the maximum $\overline{\alpha}$ and minimum $\underline{\alpha}$ of $[d]$.
* `Papers.arxiv_2412_06856.dominates_peelFirstColOfLength_iff`,
  `Papers.arxiv_2412_06856.dominates_unpeelFirstCol_iff`: order preservation and reflection of
  dominance under first-column peeling and unpeeling on $\mathcal{P}(n, k)$.
* `Papers.arxiv_2412_06856.stratumMaxOfLength`, `Papers.arxiv_2412_06856.stratumMinWithMaxPart`:
  the unique maximum $\overline{\alpha}(k)$ of $[d]_k$ and unique minimum $\overline{\alpha}(k)^*$
  of $[d]_k^*$.

## Source correspondence

* `main.tex`, Section 3 (lines 382–404):
  - Majorization order definition (line 384): `dominates_iff_forall_Icc_min_parts`.
  - Proposition (`\overline{\alpha} \succ \alpha \succ \underline{\alpha}`, lines 387–397):
    `upperPartition_dominates`, `dominates_lowerPartition`, `upperPartitionOfDiag_dominates`,
    `dominates_lowerPartitionOfDiag`, `eq_upperPartitionOfDiag_of_forall_dominates`,
    `eq_lowerPartitionOfDiag_of_forall_dominated`.
  - Stratified upper/lower extrema $\overline{\alpha}(k) \in [d]_k$ and $\overline{\alpha}(k)^*
    \in [d]_k^*$ (line 403): `stratumMaxOfLength`, `stratumMaxOfLength_mem`,
    `stratumMaxOfLength_dominates`, `stratumMinWithMaxPart`, `stratumMinWithMaxPart_mem`,
    `dominates_stratumMinWithMaxPart`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06856

open scoped Finset

/-! ### Prefix-sum characterizations of `Nat.Partition.Dominates` -/

/-- `α.Dominates β` holds if and only if for every `k : ℕ`, the sum of the first `k` 1-indexed
parts of `β` is at most that of `α`. -/
theorem dominates_iff_forall_sum_Icc_partAt {n : ℕ} {α β : n.Partition} :
    α.Dominates β ↔
      ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, partAt β i ≤ ∑ i ∈ Finset.Icc 1 k, partAt α i := by
  rw [Nat.Partition.dominates_iff]
  refine forall_congr' fun k ↦ ?_
  rw [sum_Icc_partAt_eq_sum_take_sort α k, sum_Icc_partAt_eq_sum_take_sort β k]

private theorem sum_Icc_partAt_mono {n : ℕ} (α : n.Partition) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc 1 a, partAt α i ≤ ∑ i ∈ Finset.Icc 1 b, partAt α i :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

private theorem sum_Icc_partAt_eq_n_of_ge {n : ℕ} (α : n.Partition) {k : ℕ}
    (hk : α.parts.card ≤ k) : ∑ i ∈ Finset.Icc 1 k, partAt α i = n :=
  sum_Icc_partAt α k hk

private theorem sum_Icc_partAt_le_n {n : ℕ} (α : n.Partition) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, partAt α i ≤ n := by
  have hle := sum_Icc_partAt_mono α (le_max_left k α.parts.card)
  rwa [sum_Icc_partAt_eq_n_of_ge α (le_max_right k α.parts.card)] at hle

/-- `α.Dominates β` is equivalent to comparing partial sums of 1-indexed parts over
`1 ≤ k ≤ min α.parts.card β.parts.card`. -/
theorem dominates_iff_forall_Icc_min_parts {n : ℕ} {α β : n.Partition} :
    α.Dominates β ↔
      ∀ k ∈ Finset.Icc 1 (min α.parts.card β.parts.card),
        ∑ i ∈ Finset.Icc 1 k, partAt β i ≤ ∑ i ∈ Finset.Icc 1 k, partAt α i := by
  rw [dominates_iff_forall_sum_Icc_partAt]
  constructor
  · intro hall k _
    exact hall k
  · intro hmin k
    rcases Nat.eq_zero_or_pos β.parts.card with ht0 | ht_pos
    · have h0 : ∀ i ∈ Finset.Icc 1 k, partAt β i = 0 := fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        exact partAt_eq_zero_iff.mpr (Or.inr (by omega))
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
    · have hn_pos : 0 < n := by
        have hp1 : 0 < partAt β 1 := partAt_pos_iff.mpr ⟨le_rfl, ht_pos⟩
        have hle := sum_Icc_partAt_le_n β 1
        simp only [Finset.Icc_self, Finset.sum_singleton] at hle
        omega
      have hs_pos : 0 < α.parts.card := by
        by_contra hs0
        have h0 : α.parts = 0 := Multiset.card_eq_zero.mp (by omega)
        have hsum := α.parts_sum
        rw [h0, Multiset.sum_zero] at hsum
        omega
      have hs_le_t : α.parts.card ≤ β.parts.card := by
        by_contra hgt
        have hts : β.parts.card < α.parts.card := by omega
        have hmin_eq : min α.parts.card β.parts.card = β.parts.card := min_eq_right (le_of_lt hts)
        have ht_mem : β.parts.card ∈ Finset.Icc 1 (min α.parts.card β.parts.card) := by
          rw [hmin_eq, Finset.mem_Icc]; exact ⟨ht_pos, le_rfl⟩
        have hle_t := hmin β.parts.card ht_mem
        rw [sum_Icc_partAt_eq_n_of_ge β le_rfl] at hle_t
        have hsplit : Finset.Icc 1 α.parts.card =
            insert α.parts.card (Finset.Icc 1 (α.parts.card - 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : α.parts.card ∉ Finset.Icc 1 (α.parts.card - 1) := by
          simp only [Finset.mem_Icc]; omega
        have hsum_α := sum_Icc_partAt_eq_n_of_ge α le_rfl
        rw [hsplit, Finset.sum_insert hnotmem] at hsum_α
        have hle_prev := sum_Icc_partAt_mono α (show β.parts.card ≤ α.parts.card - 1 by omega)
        have hlast : 0 < partAt α α.parts.card := partAt_pos_iff.mpr ⟨hs_pos, le_rfl⟩
        omega
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · rcases le_or_gt k α.parts.card with hks | hsk
        · exact hmin k (Finset.mem_Icc.mpr ⟨hk1, le_min hks (hks.trans hs_le_t)⟩)
        · rw [sum_Icc_partAt_eq_n_of_ge α (le_of_lt hsk)]
          exact sum_Icc_partAt_le_n β k

/-! ### Young-diagram proof of $\overline{\alpha} \succ \alpha \succ \underline{\alpha}$ -/

private theorem sum_Icc_partAt_eq_card_filter_fst {n : ℕ} (α : n.Partition) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, partAt α i =
      ((YoungDiagram.ofPartition α).cells.filter fun c ↦ c.1 < k).card := by
  rw [sum_Icc_partAt_eq_sum_take_sort, ← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    YoungDiagram.sum_take_rowLens_eq_card_filter_fst]

private theorem card_cells_filter_fst_eq_sum_antidiag {n : ℕ} (α : n.Partition) (k : ℕ) :
    ((YoungDiagram.ofPartition α).cells.filter fun c ↦ c.1 < k).card =
      ∑ m ∈ Finset.Icc 1 (diagLength α),
        ((YoungDiagram.ofPartition α).cells.filter
          fun c ↦ c.1 < k ∧ c.1 + c.2 + 1 = m).card := by
  let D := YoungDiagram.ofPartition α
  let S := D.cells.filter fun c ↦ c.1 < k
  have hmaps : ∀ c ∈ S, c.1 + c.2 + 1 ∈ Finset.Icc 1 (diagLength α) := by
    rintro ⟨i, j⟩ hc
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    rw [Finset.mem_Icc]
    have hdiag_pos : 0 < diagSeq α (i + j + 1) := by
      rw [diagSeq_eq_card_cells_antidiag α (by omega), Finset.card_pos]
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨by simp [D, hc.1], rfl⟩⟩
    exact ⟨by omega, (diagSeq_pos_iff_le_diagLength α (by omega)).mp hdiag_pos⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1; ext c; simp only [S, Finset.mem_filter]; tauto

private theorem card_cells_filter_fst_antidiag_le {n : ℕ} (α : n.Partition) (k m : ℕ)
    (hm : 1 ≤ m) :
    ((YoungDiagram.ofPartition α).cells.filter fun c ↦ c.1 < k ∧ c.1 + c.2 + 1 = m).card ≤
      min k (diagSeq α m) := by
  let D := YoungDiagram.ofPartition α
  let F := D.cells.filter fun c ↦ c.1 < k ∧ c.1 + c.2 + 1 = m
  apply le_min
  · calc
      F.card ≤ (Finset.range k).card := by
        refine Finset.card_le_card_of_injOn (·.1) ?_ ?_
        · intro c hc; rw [Finset.mem_coe, Finset.mem_filter] at hc
          exact Finset.mem_range.mpr hc.2.1
        · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          dsimp only at heq
          ext <;> [exact heq; omega]
      _ = k := Finset.card_range k
  · rw [diagSeq_eq_card_cells_antidiag α hm]
    refine Finset.card_le_card fun c hc ↦ ?_
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.2⟩

private theorem filter_Icc_eq_Icc_card_of_downward {m : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ m → P i₂ → P i₁) :
    (Finset.Icc 1 m).filter P = Finset.Icc 1 ((Finset.Icc 1 m).filter P).card := by
  let S := (Finset.Icc 1 m).filter P
  have hsub1 : ∀ i, i ∈ S → i ≤ S.card := by
    intro i hi
    have hIcc : Finset.Icc 1 i ⊆ S := by
      intro x hx; rw [Finset.mem_Icc] at hx
      rw [Finset.mem_filter] at hi ⊢; rw [Finset.mem_Icc] at hi
      exact ⟨Finset.mem_Icc.mpr ⟨hx.1, hx.2.trans hi.1.2⟩,
        hdown x i hx.1 hx.2 hi.1.2 hi.2⟩
    have hcard := Finset.card_le_card hIcc
    simpa [Nat.card_Icc] using hcard
  have hS_sub : S ⊆ Finset.Icc 1 S.card := fun i hi ↦ by
    have hmem_S : i ∈ S := hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    exact Finset.mem_Icc.mpr ⟨hi.1.1, hsub1 i hmem_S⟩
  have hcard_le : (Finset.Icc 1 S.card).card ≤ S.card := by simp [Nat.card_Icc]
  exact Finset.eq_of_subset_of_card_le hS_sub hcard_le

private theorem card_cells_filter_fst_antidiag_upperPartition {n : ℕ} (α : n.Partition) (k m : ℕ)
    (hm : 1 ≤ m) :
    ((YoungDiagram.ofPartition (upperPartition α)).cells.filter fun c ↦
        c.1 < k ∧ c.1 + c.2 + 1 = m).card =
      min k (diagSeq (upperPartition α) m) := by
  let u := upperPartition α
  let q := diagPeak α
  let s := diagTailMult α
  have hu_def : u = upperPartitionFromBlocks q s (diagPeak_triangular_add_sum_eq α) :=
    upperPartition_def α
  let F := (YoungDiagram.ofPartition u).cells.filter fun c ↦ c.1 < k ∧ c.1 + c.2 + 1 = m
  let S := (Finset.Icc 1 m).filter fun i ↦ m ≤ partAt u i + i - 1
  have hS_down : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ m →
      m ≤ partAt u i₂ + i₂ - 1 → m ≤ partAt u i₁ + i₁ - 1 := by
    intro i₁ i₂ hi₁ hi₁₂ hi₂m hcond
    have hpos : 0 < partAt u i₂ := by omega
    have hi₂q : i₂ ≤ q := by
      have hcard := (partAt_pos_iff (α := u) (i := i₂)).mp hpos
      rw [hu_def, card_parts_upperPartitionFromBlocks] at hcard
      exact hcard.2
    rw [hu_def, partAt_upperPartitionFromBlocks q s _ (by omega) hi₂q] at hcond
    rw [hu_def, partAt_upperPartitionFromBlocks q s _ hi₁ (hi₁₂.trans hi₂q)]
    have hsum : ∑ k ∈ Finset.Icc i₂ q, s k ≤ ∑ k ∈ Finset.Icc i₁ q, s k :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hi₁₂)
    omega
  have hS_eq : S = Finset.Icc 1 (diagSeq u m) := by
    simpa [S, diagSeq_def] using filter_Icc_eq_Icc_card_of_downward hS_down
  have hbij : F.card = (S ∩ Finset.Icc 1 k).card := by
    refine Finset.card_bij (fun c _ ↦ c.1 + 1) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hc
      simp only [F, Finset.mem_filter, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, ← partAt_succ] at hc
      rcases hc with ⟨hj, hik, hij⟩
      simp only [Finset.mem_inter, S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
    · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      simp only [F, Finset.mem_filter] at h₁ h₂
      dsimp only at heq
      ext <;> omega
    · intro i hi
      simp only [Finset.mem_inter, S, Finset.mem_filter, Finset.mem_Icc] at hi
      rcases hi with ⟨⟨⟨hi1, him⟩, hcond⟩, _, hik⟩
      refine ⟨(i - 1, m - i), ?_, by omega⟩
      simp only [F, Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
      rw [← partAt_succ, show i - 1 + 1 = i by omega]
      exact ⟨by omega, by omega, by omega⟩
  rw [hbij, hS_eq]
  have hinter : Finset.Icc 1 (diagSeq u m) ∩ Finset.Icc 1 k =
      Finset.Icc 1 (min k (diagSeq u m)) := by
    ext i; simp only [Finset.mem_inter, Finset.mem_Icc]; omega
  rw [hinter, Nat.card_Icc]; dsimp only [u]; omega

/-- For every partition `α : n.Partition`, its upper representative `upperPartition α` majorizes
`α` ($\overline{\alpha} \succ \alpha$). -/
theorem upperPartition_dominates {n : ℕ} (α : n.Partition) :
    (upperPartition α).Dominates α := by
  rw [dominates_iff_forall_sum_Icc_partAt]
  intro k
  let u := upperPartition α
  have hdiag : diagSeq α = diagSeq u := by
    simpa [u] using (diagList_eq_iff.mp (diagList_upperPartition α)).symm
  have hlen : diagLength α = diagLength u := by rw [diagLength_def, diagLength_def, hdiag]
  rw [sum_Icc_partAt_eq_card_filter_fst α k, sum_Icc_partAt_eq_card_filter_fst u k,
    card_cells_filter_fst_eq_sum_antidiag α k, card_cells_filter_fst_eq_sum_antidiag u k, ← hlen]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  calc
    ((YoungDiagram.ofPartition α).cells.filter fun c ↦ c.1 < k ∧ c.1 + c.2 + 1 = m).card
        ≤ min k (diagSeq α m) := card_cells_filter_fst_antidiag_le α k m hm.1
    _ = min k (diagSeq u m) := by rw [hdiag]
    _ = ((YoungDiagram.ofPartition u).cells.filter fun c ↦ c.1 < k ∧ c.1 + c.2 + 1 = m).card :=
        (card_cells_filter_fst_antidiag_upperPartition α k m hm.1).symm

/-- For every partition `α : n.Partition`, `α` majorizes its lower representative
`lowerPartition α` ($\alpha \succ \underline{\alpha}$). -/
theorem dominates_lowerPartition {n : ℕ} (α : n.Partition) :
    α.Dominates (lowerPartition α) := by
  rw [lowerPartition_def, ← Nat.Partition.conjugate_dominates_conjugate_iff,
    Nat.Partition.conjugate_conjugate, ← upperPartition_conjugate α]
  exact upperPartition_dominates α.conjugate

/-- For `d ∈ diagSeqSet n`, `upperPartitionOfDiag d hd` dominates every `α ∈ diagClass n d`. -/
theorem upperPartitionOfDiag_dominates {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    {α : n.Partition} (hα : α ∈ diagClass n d) :
    (upperPartitionOfDiag d hd).Dominates α := by
  have hd_eq : diagList α = d := mem_diagClass.mp hα
  subst hd_eq
  rw [upperPartitionOfDiag_diagList α]
  exact upperPartition_dominates α

/-- For `d ∈ diagSeqSet n`, every `α ∈ diagClass n d` dominates `lowerPartitionOfDiag d hd`. -/
theorem dominates_lowerPartitionOfDiag {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    {α : n.Partition} (hα : α ∈ diagClass n d) :
    α.Dominates (lowerPartitionOfDiag d hd) := by
  have hd_eq : diagList α = d := mem_diagClass.mp hα
  subst hd_eq
  rw [lowerPartitionOfDiag_diagList α]
  exact dominates_lowerPartition α

/-- Uniqueness of the maximal element of `diagClass n d`: any element of `[d]` that dominates all
elements of `[d]` equals `upperPartitionOfDiag d hd`. -/
theorem eq_upperPartitionOfDiag_of_forall_dominates {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    {μ : n.Partition} (hμ : μ ∈ diagClass n d)
    (hmax : ∀ α ∈ diagClass n d, μ.Dominates α) :
    μ = upperPartitionOfDiag d hd :=
  (hmax _ (upperPartitionOfDiag_mem_diagClass hd)).antisymm
    (upperPartitionOfDiag_dominates hd hμ)

/-- Uniqueness of the minimal element of `diagClass n d`: any element of `[d]` dominated by all
elements of `[d]` equals `lowerPartitionOfDiag d hd`. -/
theorem eq_lowerPartitionOfDiag_of_forall_dominated {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    {ν : n.Partition} (hν : ν ∈ diagClass n d)
    (hmin : ∀ α ∈ diagClass n d, α.Dominates ν) :
    ν = lowerPartitionOfDiag d hd :=
  (dominates_lowerPartitionOfDiag hd hν).antisymm
    (hmin _ (lowerPartitionOfDiag_mem_diagClass hd))

/-! ### Dominance compatibility with first-column peeling and stratified upper extrema -/

private theorem sum_Icc_partAt_peelFirstColOfLength {n k : ℕ} (α : n.Partition)
    (hk : α.parts.card = k) {r : ℕ} (hr : r ≤ k) :
    ∑ i ∈ Finset.Icc 1 r, partAt (peelFirstColOfLength α hk) i + r =
      ∑ i ∈ Finset.Icc 1 r, partAt α i := by
  have hcongr : ∑ i ∈ Finset.Icc 1 r, partAt (peelFirstColOfLength α hk) i =
      ∑ i ∈ Finset.Icc 1 r, (partAt α i - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partAt_peelFirstColOfLength]
  rw [hcongr]
  have hadd : ∑ i ∈ Finset.Icc 1 r, (partAt α i - 1) + ∑ _i ∈ Finset.Icc 1 r, 1 =
      ∑ i ∈ Finset.Icc 1 r, partAt α i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hpos : 0 < partAt α i := partAt_pos_iff.mpr ⟨hi.1, by omega⟩
    omega
  simpa [Nat.card_Icc] using hadd

/-- First-column peeling on `partitionsOfLength n k` preserves and reflects dominance order. -/
theorem dominates_peelFirstColOfLength_iff {n k : ℕ} {α β : n.Partition}
    (hα : α.parts.card = k) (hβ : β.parts.card = k) :
    (peelFirstColOfLength α hα).Dominates (peelFirstColOfLength β hβ) ↔ α.Dominates β := by
  rw [dominates_iff_forall_sum_Icc_partAt, dominates_iff_forall_sum_Icc_partAt]
  constructor
  · intro hall r
    rcases le_or_gt r k with hrk | hkr
    · have h1 := sum_Icc_partAt_peelFirstColOfLength α hα hrk
      have h2 := sum_Icc_partAt_peelFirstColOfLength β hβ hrk
      have hr := hall r
      omega
    · rw [sum_Icc_partAt_eq_n_of_ge α (by omega)]
      exact sum_Icc_partAt_le_n β r
  · intro hall r
    rcases le_or_gt r k with hrk | hkr
    · have h1 := sum_Icc_partAt_peelFirstColOfLength α hα hrk
      have h2 := sum_Icc_partAt_peelFirstColOfLength β hβ hrk
      have hr := hall r
      omega
    · rw [sum_Icc_partAt_eq_n_of_ge (peelFirstColOfLength α hα)
        ((card_parts_peelFirstColOfLength_le α hα).trans (le_of_lt hkr))]
      exact sum_Icc_partAt_le_n (peelFirstColOfLength β hβ) r

/-- Adding a first column of height `k` via `unpeelFirstCol` preserves and reflects dominance order.
-/
theorem dominates_unpeelFirstCol_iff {n : ℕ} (k : ℕ) (hkn : k ≤ n) {α β : (n - k).Partition}
    (hα : α.parts.card ≤ k) (hβ : β.parts.card ≤ k) :
    (unpeelFirstCol k hkn α hα).Dominates (unpeelFirstCol k hkn β hβ) ↔ α.Dominates β := by
  rw [← dominates_peelFirstColOfLength_iff
      (card_parts_unpeelFirstCol k hkn α hα) (card_parts_unpeelFirstCol k hkn β hβ),
    peelFirstColOfLength_unpeelFirstCol, peelFirstColOfLength_unpeelFirstCol]

/-- Whenever `diagClassOfLength n d k` is non-empty, `peelFirstColDiag k d` belongs to
`diagSeqSet (n - k)`. -/
theorem peelFirstColDiag_mem_diagSeqSet {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) :
    peelFirstColDiag k d ∈ diagSeqSet (n - k) := by
  rcases hne with ⟨α, hα⟩
  rcases mem_diagClassOfLength.mp hα with ⟨rfl, hk⟩
  exact mem_diagSeqSet.mpr ⟨peelFirstColOfLength α hk, diagList_peelFirstColOfLength α hk⟩

/-- The upper representative of the peeled diagonal sequence `peelFirstColDiag k d` has at most
`k` parts whenever `diagClassOfLength n d k` is non-empty. -/
theorem card_parts_upperPartitionOfDiag_peelFirstColDiag_le {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) :
    (upperPartitionOfDiag (peelFirstColDiag k d)
      (peelFirstColDiag_mem_diagSeqSet hne)).parts.card ≤ k := by
  rcases hne with ⟨α, hα⟩
  rcases mem_diagClassOfLength.mp hα with ⟨rfl, hk⟩
  let β := peelFirstColOfLength α hk
  have hu : upperPartitionOfDiag (peelFirstColDiag k (diagList α))
      (peelFirstColDiag_mem_diagSeqSet ⟨α, hα⟩) = upperPartition β := by
    have hpeel : peelFirstColDiag k (diagList α) = diagList β :=
      (diagList_peelFirstColOfLength α hk).symm
    have heq := upperPartitionOfDiag_diagList β
    simp [hpeel]
  rw [hu, upperPartition_def, card_parts_upperPartitionFromBlocks]
  have hmem := card_parts_mem_allowedFirstParts (diagList_eq_diagFromBlocks β)
  exact (le_of_mem_allowedFirstParts hmem).trans (card_parts_peelFirstColOfLength_le α hk)

/-- Whenever `diagClassOfLength n d k` is non-empty, `k ≤ n`. -/
theorem le_n_of_nonempty_diagClassOfLength {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) : k ≤ n := by
  rcases hne with ⟨α, hα⟩
  rw [← (mem_diagClassOfLength.mp hα).2]
  exact Nat.Partition.card_parts_le α

/-- The stratified maximum partition $\overline{\alpha}(k) \in [d]_k$, obtained by unpeeling a
column of height `k` onto the upper representative $\overline{\alpha}'$ of the peeled diagonal
sequence `peelFirstColDiag k d`. -/
def stratumMaxOfLength {n k : ℕ} {d : List ℕ} (hne : (diagClassOfLength n d k).Nonempty) :
    n.Partition :=
  unpeelFirstCol k (le_n_of_nonempty_diagClassOfLength hne)
    (upperPartitionOfDiag (peelFirstColDiag k d) (peelFirstColDiag_mem_diagSeqSet hne))
    (card_parts_upperPartitionOfDiag_peelFirstColDiag_le hne)

/-- Unfolding lemma for `stratumMaxOfLength`. -/
theorem stratumMaxOfLength_def {n k : ℕ} {d : List ℕ} (hne : (diagClassOfLength n d k).Nonempty) :
    stratumMaxOfLength hne =
      unpeelFirstCol k (le_n_of_nonempty_diagClassOfLength hne)
        (upperPartitionOfDiag (peelFirstColDiag k d) (peelFirstColDiag_mem_diagSeqSet hne))
        (card_parts_upperPartitionOfDiag_peelFirstColDiag_le hne) := by
  rfl

/-- `stratumMaxOfLength hne` belongs to the length stratum `diagClassOfLength n d k`. -/
theorem stratumMaxOfLength_mem {n k : ℕ} {d : List ℕ} (hne : (diagClassOfLength n d k).Nonempty) :
    stratumMaxOfLength hne ∈ diagClassOfLength n d k := by
  rcases id hne with ⟨α₀, hα₀⟩
  rcases mem_diagClassOfLength.mp hα₀ with ⟨hd₀, hk₀⟩
  let hd' := peelFirstColDiag_mem_diagSeqSet hne
  let u' := upperPartitionOfDiag (peelFirstColDiag k d) hd'
  have hu'_diag : diagList u' = peelFirstColDiag k d := diagList_upperPartitionOfDiag hd'
  have hcond := (diagList_eq_peelFirstColDiag_iff hne).mp hu'_diag
  let α := stratumMaxOfLength hne
  have hcard : α.parts.card = k := card_parts_unpeelFirstCol k _ u' _
  refine mem_diagClassOfLength.mpr ⟨?_, hcard⟩
  suffices diagList α = diagList α₀ from this.trans hd₀
  apply diagList_eq_iff.mpr
  funext r
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr1) with h1 | _
    · rw [← h1]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · rw [diagSeq_one α hn_pos, diagSeq_one α₀ hn_pos]
    · let m := r - 1
      have hm1 : 1 ≤ m := by omega
      have hrm : r = m + 1 := by omega
      rw [hrm]
      have hpeel_α := diagSeq_peelFirstColOfLength
        (unpeelFirstCol k (le_n_of_nonempty_diagClassOfLength hne) u'
          (card_parts_upperPartitionOfDiag_peelFirstColDiag_le hne))
        (card_parts_unpeelFirstCol k (le_n_of_nonempty_diagClassOfLength hne) u'
          (card_parts_upperPartitionOfDiag_peelFirstColDiag_le hne)) hm1
      rw [peelFirstColOfLength_unpeelFirstCol] at hpeel_α
      change diagSeq u' m =
        if m + 1 ≤ k then diagSeq α (m + 1) - 1 else diagSeq α (m + 1) at hpeel_α
      have hβm := hcond m hm1
      have hget : d.getD m 0 = diagSeq α₀ (m + 1) := by
        rw [← hd₀]
        simpa using getD_diagList α₀ (k := m + 1) (by omega)
      rw [hget] at hβm
      rw [hβm] at hpeel_α
      split_ifs at hpeel_α with hmk
      · have hp_α : 0 < diagSeq α (m + 1) := by
          rw [diagSeq_def, Finset.card_pos]
          refine ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
          have hpos : 0 < partAt α (m + 1) := partAt_pos_iff.mpr ⟨by omega, by omega⟩
          omega
        have hp_α₀ : 0 < diagSeq α₀ (m + 1) := by
          rw [diagSeq_def, Finset.card_pos]
          refine ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
          have hpos : 0 < partAt α₀ (m + 1) := partAt_pos_iff.mpr ⟨by omega, by omega⟩
          omega
        omega
      · exact hpeel_α.symm

/-- `stratumMaxOfLength hne` majorizes every partition in `diagClassOfLength n d k`. -/
theorem stratumMaxOfLength_dominates {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) {α : n.Partition}
    (hα : α ∈ diagClassOfLength n d k) :
    (stratumMaxOfLength hne).Dominates α := by
  let hd' := peelFirstColDiag_mem_diagSeqSet hne
  let u' := upperPartitionOfDiag (peelFirstColDiag k d) hd'
  have hkα : α.parts.card = k := (mem_diagClassOfLength.mp hα).2
  have hpeel_mem : peelFirstColOfLength α hkα ∈ diagClass (n - k) (peelFirstColDiag k d) := by
    rw [mem_diagClass, diagList_peelFirstColOfLength, (mem_diagClassOfLength.mp hα).1]
  have hdom : u'.Dominates (peelFirstColOfLength α hkα) :=
    upperPartitionOfDiag_dominates hd' hpeel_mem
  have hkn := le_n_of_nonempty_diagClassOfLength hne
  rw [← dominates_unpeelFirstCol_iff k hkn (card_parts_upperPartitionOfDiag_peelFirstColDiag_le hne)
      (card_parts_peelFirstColOfLength_le α hkα),
    unpeelFirstCol_peelFirstColOfLength] at hdom
  exact hdom

/-- Uniqueness of the maximal element of `diagClassOfLength n d k`. -/
theorem eq_stratumMaxOfLength_of_forall_dominates {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) {μ : n.Partition}
    (hμ : μ ∈ diagClassOfLength n d k)
    (hmax : ∀ α ∈ diagClassOfLength n d k, μ.Dominates α) :
    μ = stratumMaxOfLength hne :=
  (hmax _ (stratumMaxOfLength_mem hne)).antisymm (stratumMaxOfLength_dominates hne hμ)

/-- The stratified minimum partition $\overline{\alpha}(k)^* \in [d]_k^*$ on the largest-part
stratum, defined as the conjugate of `stratumMaxOfLength`. -/
def stratumMinWithMaxPart {n k : ℕ} {d : List ℕ} (hne : (diagClassOfLength n d k).Nonempty) :
    n.Partition :=
  (stratumMaxOfLength hne).conjugate

/-- Unfolding lemma for `stratumMinWithMaxPart`. -/
theorem stratumMinWithMaxPart_def {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) :
    stratumMinWithMaxPart hne = (stratumMaxOfLength hne).conjugate := by
  rfl

/-- `stratumMinWithMaxPart hne` belongs to the largest-part stratum `diagClassWithMaxPart n d k`.
-/
theorem stratumMinWithMaxPart_mem {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) :
    stratumMinWithMaxPart hne ∈ diagClassWithMaxPart n d k := by
  rcases mem_diagClassOfLength.mp (stratumMaxOfLength_mem hne) with ⟨hd, hk⟩
  rw [stratumMinWithMaxPart_def, mem_diagClassWithMaxPart]
  exact ⟨by rw [diagList_conjugate, hd], by rw [partAt_conjugate_one, hk]⟩

/-- Every partition in `diagClassWithMaxPart n d k` dominates `stratumMinWithMaxPart hne`. -/
theorem dominates_stratumMinWithMaxPart {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) {α : n.Partition}
    (hα : α ∈ diagClassWithMaxPart n d k) :
    α.Dominates (stratumMinWithMaxPart hne) := by
  rw [stratumMinWithMaxPart_def, ← Nat.Partition.conjugate_dominates_conjugate_iff,
    Nat.Partition.conjugate_conjugate]
  rcases mem_diagClassWithMaxPart.mp hα with ⟨hd, hk⟩
  exact stratumMaxOfLength_dominates hne
    (mem_diagClassOfLength.mpr ⟨by rw [diagList_conjugate, hd], by rw [card_parts_conjugate, hk]⟩)

/-- Uniqueness of the minimal element of `diagClassWithMaxPart n d k`. -/
theorem eq_stratumMinWithMaxPart_of_forall_dominated {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) {ν : n.Partition}
    (hν : ν ∈ diagClassWithMaxPart n d k)
    (hmin : ∀ α ∈ diagClassWithMaxPart n d k, α.Dominates ν) :
    ν = stratumMinWithMaxPart hne :=
  (dominates_stratumMinWithMaxPart hne hν).antisymm
    (hmin _ (stratumMinWithMaxPart_mem hne))

end Papers.arxiv_2412_06856
