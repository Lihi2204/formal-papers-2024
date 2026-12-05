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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Multiset.Sort
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Diagonal sequences of integer partitions: definitions and structural decomposition

This module formalizes the foundational definitions and initial structural properties of diagonal
sequences of integer partitions from Michael Neubauer and Harmony Vargas, *A note on Diagonal
sequences of integer partitions* (`arXiv:2412.06856v1`), proved under standard Lean axioms on
Mathlib's `Nat.Partition` and `YoungDiagram`.

## Main declarations

* `Papers.arxiv_2412_06856.partAt`: 1-indexed non-increasing part $\alpha_i$ of a partition
  $\alpha \in \mathcal{P}(n)$, padded by $0$ at $i = 0$ and past the number of parts.
* `Papers.arxiv_2412_06856.partitionsOfLength`, `Papers.arxiv_2412_06856.partitionsWithMaxPart`,
  `Papers.arxiv_2412_06856.partitionsOfLengthEquivWithMaxPart`: the families $\mathcal{P}(n, k)$
  and $\mathcal{P}(n, k)^*$ and their conjugation equivalence.
* `Papers.arxiv_2412_06856.diagSeq`: the diagonal sequence
  $d_k(\alpha) = |\{i \mid 1 \le i \le k \text{ and } \alpha_i + i - 1 \ge k\}|$, together with its
  antidiagonal Young-diagram cell count `diagSeq_eq_card_cells_antidiag` and conjugation invariance
  `diagSeq_conjugate`.
* `Papers.arxiv_2412_06856.diagSeq_succ_sub_le_one`,
  `Papers.arxiv_2412_06856.diagSeq_succ_sub_eq_one_iff`,
  `Papers.arxiv_2412_06856.diagSeq_succ_le_of_le`: step bound $d_{k+1} - d_k \le 1$, equality
  characterization, and monotonicity past the peak.
* `Papers.arxiv_2412_06856.diagLength`, `Papers.arxiv_2412_06856.diagList`,
  `Papers.arxiv_2412_06856.diagSeqSet`: the trimmed finite diagonal sequence without trailing
  zeros and the image set $\Delta(n)$, together with surjectivity and non-injectivity at $n = 4$.
* `Papers.arxiv_2412_06856.diagSetoid`, `Papers.arxiv_2412_06856.diagClass`,
  `Papers.arxiv_2412_06856.diagClassOfLength`, `Papers.arxiv_2412_06856.diagClassWithMaxPart`,
  `Papers.arxiv_2412_06856.diagClassOfLengthEquivWithMaxPart`: the diagonal equivalence relation,
  its equivalence classes $[d]$, and the length and largest-part strata $[d]_k$ and $[d]_k^*$.
* `Papers.arxiv_2412_06856.diagFromBlocks`, `Papers.arxiv_2412_06856.diagPeak`,
  `Papers.arxiv_2412_06856.diagTailMult`, `Papers.arxiv_2412_06856.existsUnique_diagFromBlocks`:
  unique block decomposition $(1, 2, \dots, q, q^{(s_q)}, \dots, 1^{(s_1)})$ of $\delta(\alpha)$
  with $\frac{q(q + 1)}{2} + \sum_{k=1}^q k s_k = n$.

## Source correspondence

* `main.tex`, Section 1 (lines 148–200): $\mathcal{P}(n, k)$,
  $\mathcal{P}(n, k)^*$, $\delta(\alpha) = (d_k)_{k \ge 1}$, $\Delta(n)$, conjugation invariance,
  and equivalence classes $[d]$ (plus $[d]_k$ and $[d]_k^*$ from Section 3, line 403).
* `main.tex`, Section 2, `\label{lemma:delta}` (lines 206–217):
  `diagSeq_succ_le_of_lt`, `diagSeq_succ_le_add_one`, `diagSeq_succ_sub_le_one`,
  `diagSeq_succ_eq_add_one_iff`, `diagSeq_succ_sub_eq_one_iff`, and `diagSeq_succ_le_of_le`.
* `main.tex`, Section 2, `\label{cor:ds}` (lines 219–228):
  `diagFromBlocks`, `diagPeak`, `diagTailMult`, `diagList_eq_diagFromBlocks`,
  `diagPeak_triangular_add_sum_eq`, `eq_diagPeak_and_diagTailMult_of_diagList_eq`, and
  `existsUnique_diagFromBlocks`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06856

/-! ### 1-indexed parts and partition families -/

/-- The `i`-th part (1-indexed, in non-increasing order) of an integer partition `α`, equal to `0`
at `i = 0` and for indices exceeding the number of parts of `α`. -/
def partAt {n : ℕ} (α : n.Partition) (i : ℕ) : ℕ :=
  if i = 0 then 0 else (YoungDiagram.ofPartition α).rowLen (i - 1)

/-- Unfolding lemma for `partAt`. -/
theorem partAt_def {n : ℕ} (α : n.Partition) (i : ℕ) :
    partAt α i = if i = 0 then 0 else (YoungDiagram.ofPartition α).rowLen (i - 1) := by
  rfl

@[simp, grind =]
theorem partAt_zero {n : ℕ} (α : n.Partition) : partAt α 0 = 0 := by
  rfl

/-- Row-length characterization of `partAt α (i + 1)`. -/
theorem partAt_succ {n : ℕ} (α : n.Partition) (i : ℕ) :
    partAt α (i + 1) = (YoungDiagram.ofPartition α).rowLen i := by
  simp [partAt]

/-- For positive `i`, `partAt α i` is row length `i - 1` of the Young diagram of `α`. -/
theorem partAt_of_pos {n : ℕ} (α : n.Partition) {i : ℕ} (hi : 0 < i) :
    partAt α i = (YoungDiagram.ofPartition α).rowLen (i - 1) := by
  have hi0 : i ≠ 0 := hi.ne'
  simp [partAt, hi0]

/-- For `1 ≤ i`, `partAt α i` reads entry `i - 1` of the non-increasingly sorted parts of `α`
with default `0`. -/
theorem partAt_eq_getD_sort {n : ℕ} (α : n.Partition) {i : ℕ} (hi : 1 ≤ i) :
    partAt α i = (α.parts.sort (· ≥ ·)).getD (i - 1) 0 := by
  rw [partAt_of_pos α hi, YoungDiagram.rowLen_ofPartition]

/-- `partAt α i` is positive if and only if `1 ≤ i ≤ α.parts.card`. -/
theorem partAt_pos_iff {n : ℕ} {α : n.Partition} {i : ℕ} :
    0 < partAt α i ↔ 1 ≤ i ∧ i ≤ α.parts.card := by
  cases i with
  | zero => simp
  | succ k =>
    rw [partAt_succ, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.colLen_zero_ofPartition]
    omega

/-- `partAt α i` vanishes if and only if `i = 0` or `α.parts.card < i`. -/
theorem partAt_eq_zero_iff {n : ℕ} {α : n.Partition} {i : ℕ} :
    partAt α i = 0 ↔ i = 0 ∨ α.parts.card < i := by
  rw [← not_iff_not]
  have h := partAt_pos_iff (α := α) (i := i)
  omega

/-- The 1-indexed parts of a partition are non-increasing on positive indices. -/
theorem partAt_anti {n : ℕ} (α : n.Partition) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    partAt α j ≤ partAt α i := by
  rw [partAt_of_pos α (by omega), partAt_of_pos α hi]
  exact (YoungDiagram.ofPartition α).rowLen_anti (i - 1) (j - 1) (by omega)

/-- Partial sums of `partAt α` over `1, ..., k` agree with prefix sums of the sorted parts. -/
theorem sum_Icc_partAt_eq_sum_take_sort {n : ℕ} (α : n.Partition) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, partAt α i = ((α.parts.sort (· ≥ ·)).take k).sum := by
  have hbij : ∑ i ∈ Finset.Icc 1 k, partAt α i =
      ∑ j ∈ Finset.range k, (YoungDiagram.ofPartition α).rowLen j := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact partAt_of_pos α hi.1
  rw [hbij, YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
    ← YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts]

/-- Summing `partAt α` over `1, ..., m` for any `m` at least the number of parts recovers `n`. -/
theorem sum_Icc_partAt {n : ℕ} (α : n.Partition) (m : ℕ) (hm : α.parts.card ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, partAt α i = n := by
  rw [sum_Icc_partAt_eq_sum_take_sort, List.take_of_length_le (by simpa using hm),
    Nat.Partition.sum_sort_parts]

/-- Two partitions of `n` with the same 1-indexed parts are equal. -/
theorem partAt_ext {n : ℕ} {α β : n.Partition} (h : ∀ i ≥ 1, partAt α i = partAt β i) :
    α = β := by
  apply YoungDiagram.ofPartition_injective
  apply YoungDiagram.rowLen_injective
  funext j
  simpa [partAt_succ] using h (j + 1) (by omega)

/-- The largest part of the conjugate partition `α.conjugate` equals the number of parts of `α`. -/
@[simp, grind =]
theorem partAt_conjugate_one {n : ℕ} (α : n.Partition) :
    partAt α.conjugate 1 = α.parts.card := by
  change partAt α.conjugate (0 + 1) = α.parts.card
  rw [partAt_succ, YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_zero_ofPartition]

/-- The number of parts of `α.conjugate` equals the largest part `partAt α 1` of `α`. -/
@[grind =]
theorem card_parts_conjugate {n : ℕ} (α : n.Partition) :
    α.conjugate.parts.card = partAt α 1 := by
  rw [← partAt_conjugate_one α.conjugate, α.conjugate_conjugate]

/-- The finset $\mathcal{P}(n, k)$ of partitions of `n` with exactly `k` parts. -/
def partitionsOfLength (n k : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun α ↦ α.parts.card = k

/-- Unfolding lemma for `partitionsOfLength`. -/
theorem partitionsOfLength_def (n k : ℕ) :
    partitionsOfLength n k = Finset.univ.filter fun α ↦ α.parts.card = k := by
  rfl

@[simp, grind =]
theorem mem_partitionsOfLength {n k : ℕ} {α : n.Partition} :
    α ∈ partitionsOfLength n k ↔ α.parts.card = k := by
  simp [partitionsOfLength]

/-- The finset $\mathcal{P}(n, k)^*$ of partitions of `n` whose largest part equals `k`. -/
def partitionsWithMaxPart (n k : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun α ↦ partAt α 1 = k

/-- Unfolding lemma for `partitionsWithMaxPart`. -/
theorem partitionsWithMaxPart_def (n k : ℕ) :
    partitionsWithMaxPart n k = Finset.univ.filter fun α ↦ partAt α 1 = k := by
  rfl

@[simp, grind =]
theorem mem_partitionsWithMaxPart {n k : ℕ} {α : n.Partition} :
    α ∈ partitionsWithMaxPart n k ↔ partAt α 1 = k := by
  simp [partitionsWithMaxPart]

/-- Conjugation maps $\mathcal{P}(n, k)$ onto $\mathcal{P}(n, k)^*$. -/
theorem image_conjugate_partitionsOfLength (n k : ℕ) :
    (partitionsOfLength n k).image Nat.Partition.conjugate = partitionsWithMaxPart n k := by
  ext α
  simp only [Finset.mem_image, mem_partitionsOfLength, mem_partitionsWithMaxPart]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [partAt_conjugate_one, hβ]
  · intro hα
    exact ⟨α.conjugate, by rw [card_parts_conjugate, hα], α.conjugate_conjugate⟩

/-- Conjugation gives a bijection between partitions of `n` with `k` parts and partitions of `n`
with largest part `k`. -/
def partitionsOfLengthEquivWithMaxPart (n k : ℕ) :
    partitionsOfLength n k ≃ partitionsWithMaxPart n k where
  toFun α := ⟨α.1.conjugate, mem_partitionsWithMaxPart.mpr <| by
    rw [partAt_conjugate_one, mem_partitionsOfLength.mp α.2]⟩
  invFun α := ⟨α.1.conjugate, mem_partitionsOfLength.mpr <| by
    rw [card_parts_conjugate, mem_partitionsWithMaxPart.mp α.2]⟩
  left_inv α := Subtype.ext α.1.conjugate_conjugate
  right_inv α := Subtype.ext α.1.conjugate_conjugate

@[simp, grind =]
theorem coe_partitionsOfLengthEquivWithMaxPart_apply {n k : ℕ} (α : partitionsOfLength n k) :
    (partitionsOfLengthEquivWithMaxPart n k α : n.Partition) = α.1.conjugate := by
  rfl

@[simp, grind =]
theorem coe_partitionsOfLengthEquivWithMaxPart_symm_apply {n k : ℕ}
    (α : partitionsWithMaxPart n k) :
    ((partitionsOfLengthEquivWithMaxPart n k).symm α : n.Partition) = α.1.conjugate := by
  rfl

/-! ### Diagonal sequence, Young-diagram antidiagonals, and conjugation invariance -/

/-- The `k`-th entry $d_k(\alpha)$ of the diagonal sequence of a partition `α`, counting indices
`1 ≤ i ≤ k` with `k ≤ partAt α i + i - 1` (and equal to `0` at `k = 0`). -/
def diagSeq {n : ℕ} (α : n.Partition) (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun i ↦ k ≤ partAt α i + i - 1).card

/-- Unfolding lemma for `diagSeq`. -/
theorem diagSeq_def {n : ℕ} (α : n.Partition) (k : ℕ) :
    diagSeq α k = ((Finset.Icc 1 k).filter fun i ↦ k ≤ partAt α i + i - 1).card := by
  rfl

@[simp, grind =]
theorem diagSeq_zero {n : ℕ} (α : n.Partition) : diagSeq α 0 = 0 := by
  simp [diagSeq]

/-- The `k`-th diagonal entry is at most `k`. -/
theorem diagSeq_le_self {n : ℕ} (α : n.Partition) (k : ℕ) : diagSeq α k ≤ k := by
  calc
    diagSeq α k ≤ (Finset.Icc 1 k).card := Finset.card_filter_le _ _
    _ = k := by simp

/-- Every partition of a positive integer `n` has first diagonal entry `1`. -/
theorem diagSeq_one {n : ℕ} (α : n.Partition) (hn : 0 < n) : diagSeq α 1 = 1 := by
  have hcard : 1 ≤ α.parts.card := by
    by_contra h
    have h0 : α.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := α.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  have hp1 : 0 < partAt α 1 := partAt_pos_iff.mpr ⟨le_rfl, hcard⟩
  have hfilt : ((Finset.Icc 1 1).filter fun i ↦ 1 ≤ partAt α i + i - 1) = {1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · omega
    · rintro rfl
      omega
  rw [diagSeq_def, hfilt, Finset.card_singleton]

/-- Every diagonal entry of the empty partition of `0` vanishes. -/
@[simp]
theorem diagSeq_eq_zero_of_zero (α : (0 : ℕ).Partition) (k : ℕ) : diagSeq α k = 0 := by
  rw [diagSeq_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcards0 : α.parts.card = 0 := by simp
  have hp0 : partAt α i = 0 := partAt_eq_zero_iff.mpr (Or.inr (by omega))
  omega

/-- Antidiagonal Young-diagram characterization: for `1 ≤ k`, `diagSeq α k` counts the cells
`(r, c)` of the Young diagram of `α` lying on the `k`-th antidiagonal `r + c + 1 = k`. -/
theorem diagSeq_eq_card_cells_antidiag {n : ℕ} (α : n.Partition) {k : ℕ} (hk : 1 ≤ k) :
    diagSeq α k = ((YoungDiagram.ofPartition α).cells.filter fun c ↦ c.1 + c.2 + 1 = k).card := by
  rw [diagSeq_def]
  refine Finset.card_bij (fun i _ ↦ (i - 1, k - i)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    rcases hi with ⟨⟨hi1, hik⟩, hcond⟩
    rw [partAt_of_pos α hi1] at hcond
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
    have h1 : i₁ - 1 = i₂ - 1 := congrArg Prod.fst heq
    omega
  · rintro ⟨r, c⟩ hc
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hc
    refine ⟨r + 1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc, partAt_succ]
      omega
    · apply Prod.ext <;> (dsimp only; omega)

/-- Every cell of the Young diagram of `α` lies on one of the first
`α.parts.card + partAt α 1 - 1` antidiagonals, so `diagSeq α k = 0` for
`α.parts.card + partAt α 1 ≤ k`. -/
theorem diagSeq_eq_zero_of_ge {n : ℕ} (α : n.Partition) {k : ℕ}
    (hk : α.parts.card + partAt α 1 ≤ k) :
    diagSeq α k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact diagSeq_zero α
  · rw [diagSeq_eq_card_cells_antidiag α hkpos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨r, c⟩ hmem
    rw [YoungDiagram.mem_cells] at hmem
    have hr : r < α.parts.card := by
      rw [← YoungDiagram.colLen_zero_ofPartition]
      exact YoungDiagram.lt_colLen_zero_of_mem hmem
    have hc : c < partAt α 1 := by
      have hc' : c < (YoungDiagram.ofPartition α).rowLen r :=
        YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have htop := (YoungDiagram.ofPartition α).rowLen_anti 0 r (Nat.zero_le r)
      rw [← partAt_succ] at htop
      exact lt_of_lt_of_le hc' htop
    omega

/-- Summing the diagonal entries `diagSeq α k` over any prefix containing all antidiagonals of the
Young diagram of `α` yields `n`. -/
theorem sum_diagSeq_eq {n : ℕ} (α : n.Partition) {N : ℕ}
    (hN : α.parts.card + partAt α 1 ≤ N + 1) :
    ∑ k ∈ Finset.Icc 1 N, diagSeq α k = n := by
  have hcongr : ∑ k ∈ Finset.Icc 1 N, diagSeq α k =
      ∑ k ∈ Finset.Icc 1 N,
        ((YoungDiagram.ofPartition α).cells.filter fun c ↦ c.1 + c.2 + 1 = k).card := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact diagSeq_eq_card_cells_antidiag α (Finset.mem_Icc.mp hk).1
  rw [hcongr]
  have hfib : (YoungDiagram.ofPartition α).cells.card =
      ∑ k ∈ Finset.Icc 1 N,
        ((YoungDiagram.ofPartition α).cells.filter fun c ↦ c.1 + c.2 + 1 = k).card := by
    apply Finset.card_eq_sum_card_fiberwise
    rintro ⟨r, c⟩ hmem
    rw [Finset.mem_coe, YoungDiagram.mem_cells] at hmem
    have hr : r < α.parts.card := by
      rw [← YoungDiagram.colLen_zero_ofPartition]
      exact YoungDiagram.lt_colLen_zero_of_mem hmem
    have hc : c < partAt α 1 := by
      have htop := (YoungDiagram.ofPartition α).rowLen_anti 0 r (Nat.zero_le r)
      rw [← partAt_succ] at htop
      exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hmem) htop
    rw [Finset.mem_coe, Finset.mem_Icc]
    dsimp only
    omega
  rw [← hfib]
  exact YoungDiagram.card_ofPartition α

/-- A partition and its conjugate have the exact same diagonal sequence. -/
@[simp, grind =]
theorem diagSeq_conjugate {n : ℕ} (α : n.Partition) : diagSeq α.conjugate = diagSeq α := by
  funext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [diagSeq_eq_card_cells_antidiag α.conjugate hk, diagSeq_eq_card_cells_antidiag α hk,
      YoungDiagram.ofPartition_conjugate]
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨r, c⟩
    simp [add_comm]

/-! ### Step bounds and monotonicity past the peak -/

/-- If `1 ≤ k` and `diagSeq α k < k`, then `diagSeq α (k + 1) ≤ diagSeq α k`. -/
theorem diagSeq_succ_le_of_lt {n : ℕ} (α : n.Partition) {k : ℕ} (hk : 1 ≤ k)
    (hlt : diagSeq α k < k) :
    diagSeq α (k + 1) ≤ diagSeq α k := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨k₀, rfl⟩
  let S : ℕ → Finset ℕ := fun m ↦ (Finset.Icc 1 m).filter fun i ↦ m ≤ partAt α i + i - 1
  change (S (k₀ + 1 + 1)).card ≤ (S (k₀ + 1)).card
  have hex : ∃ j ∈ Finset.Icc 1 (k₀ + 1), j ∉ S (k₀ + 1) := by
    by_contra! hall
    have hcard := Finset.card_le_card (fun j hj ↦ hall j hj)
    rw [Nat.card_Icc] at hcard
    change (S (k₀ + 1)).card < k₀ + 1 at hlt
    omega
  rcases hex with ⟨j, hjIcc, hjnot⟩
  have hjbounds : 1 ≤ j ∧ j ≤ k₀ + 1 := Finset.mem_Icc.mp hjIcc
  have hjlt : partAt α j + j - 1 < k₀ + 1 := by
    simp only [S, Finset.mem_filter, hjIcc, true_and, not_le] at hjnot
    exact hjnot
  have hanti_j : partAt α (j + 1) ≤ partAt α j := partAt_anti α hjbounds.1 (by omega)
  refine Finset.card_le_card_of_injOn (fun i ↦ if i ≤ j then i else i - 1) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    rcases hi with ⟨⟨hi1, hik1⟩, hicond⟩
    have hij_ne : i ≠ j := by
      rintro rfl
      omega
    have hij1_ne : i ≠ j + 1 := by
      rintro rfl
      omega
    split_ifs with hij
    · exact ⟨⟨hi1, by omega⟩, by omega⟩
    · have hanti_i : partAt α i ≤ partAt α (i - 1) :=
        partAt_anti α (by omega) (by omega)
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
    have hi₁_ne : i₁ ≠ j + 1 := by
      rintro rfl
      omega
    have hi₂_ne : i₂ ≠ j + 1 := by
      rintro rfl
      omega
    split_ifs at heq <;> omega

private theorem diagSeq_lt_self_of_lt_self {n : ℕ} (α : n.Partition) {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j ≤ m) (hlt : diagSeq α j < j) :
    diagSeq α m < m := by
  induction m, hjm using Nat.le_induction with
  | base => exact hlt
  | succ m hjm ih =>
    exact (diagSeq_succ_le_of_lt α (hj.trans hjm) ih).trans_lt (by omega)

private theorem diagSeq_eq_self_of_eq_self {n : ℕ} (α : n.Partition) {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j ≤ m) (heq : diagSeq α m = m) :
    diagSeq α j = j := by
  have hle : diagSeq α j ≤ j := diagSeq_le_self α j
  by_contra hne
  have hlt : diagSeq α m < m := diagSeq_lt_self_of_lt_self α hj hjm (by omega)
  omega

/-- Consecutive diagonal entries satisfy `diagSeq α (k + 1) ≤ diagSeq α k + 1`. -/
theorem diagSeq_succ_le_add_one {n : ℕ} (α : n.Partition) (k : ℕ) :
    diagSeq α (k + 1) ≤ diagSeq α k + 1 := by
  let S : ℕ → Finset ℕ := fun m ↦ (Finset.Icc 1 m).filter fun i ↦ m ≤ partAt α i + i - 1
  change (S (k + 1)).card ≤ (S k).card + 1
  have hsub : S (k + 1) ⊆ insert (k + 1) (S k) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hi ⊢
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Integer-difference form of the step bound: `diagSeq α (k + 1) - diagSeq α k ≤ 1`. -/
theorem diagSeq_succ_sub_le_one {n : ℕ} (α : n.Partition) (k : ℕ) :
    (diagSeq α (k + 1) : ℤ) - diagSeq α k ≤ 1 := by
  have h := diagSeq_succ_le_add_one α k
  omega

/-- For `1 ≤ k`, `diagSeq α (k + 1) = diagSeq α k + 1` holds if and only if `diagSeq α j = j`
for every `1 ≤ j ≤ k + 1`. -/
theorem diagSeq_succ_eq_add_one_iff {n : ℕ} (α : n.Partition) {k : ℕ} (hk : 1 ≤ k) :
    diagSeq α (k + 1) = diagSeq α k + 1 ↔ ∀ j ∈ Finset.Icc 1 (k + 1), diagSeq α j = j := by
  constructor
  · intro h
    have hk_eq : diagSeq α k = k := by
      have hle : diagSeq α k ≤ k := diagSeq_le_self α k
      by_contra hne
      have hstep := diagSeq_succ_le_of_lt α hk (by omega)
      omega
    have hk1_eq : diagSeq α (k + 1) = k + 1 := by omega
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact diagSeq_eq_self_of_eq_self α hj.1 hj.2 hk1_eq
  · intro hall
    have hk_eq : diagSeq α k = k := hall k (Finset.mem_Icc.mpr ⟨hk, by omega⟩)
    have hk1_eq : diagSeq α (k + 1) = k + 1 :=
      hall (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    omega

/-- Integer-difference characterization of unit upward steps: for `1 ≤ k`,
`(diagSeq α (k + 1) : ℤ) - diagSeq α k = 1` holds if and only if `diagSeq α j = j` for all
`1 ≤ j ≤ k + 1`. -/
theorem diagSeq_succ_sub_eq_one_iff {n : ℕ} (α : n.Partition) {k : ℕ} (hk : 1 ≤ k) :
    (diagSeq α (k + 1) : ℤ) - diagSeq α k = 1 ↔
      ∀ j ∈ Finset.Icc 1 (k + 1), diagSeq α j = j := by
  rw [← diagSeq_succ_eq_add_one_iff α hk]
  omega

/-- Once the diagonal sequence stops increasing (`diagSeq α (k + 1) ≤ diagSeq α k` with `1 ≤ k`),
it remains non-increasing at the next step (`diagSeq α (k + 2) ≤ diagSeq α (k + 1)`). -/
theorem diagSeq_succ_le_of_le {n : ℕ} (α : n.Partition) {k : ℕ} (hk : 1 ≤ k)
    (hle : diagSeq α (k + 1) ≤ diagSeq α k) :
    diagSeq α (k + 2) ≤ diagSeq α (k + 1) := by
  have hk_le : diagSeq α k ≤ k := diagSeq_le_self α k
  exact diagSeq_succ_le_of_lt α (by omega) (by omega)

/-! ### Trimmed finite diagonal list, $\Delta(n)$, and equivalence classes -/

private theorem diagSeq_pos_of_le {n : ℕ} (α : n.Partition) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hpos : 0 < diagSeq α k) :
    0 < diagSeq α m := by
  by_contra hnotpos
  have hzero : ∀ t, m ≤ t → diagSeq α t = 0 := by
    intro t hmt
    induction t, hmt using Nat.le_induction with
    | base => omega
    | succ t _ ih =>
      have hle := diagSeq_succ_le_of_lt α (by omega) (by omega : diagSeq α t < t)
      omega
  have hk0 := hzero k hmk
  omega

private theorem le_of_diagSeq_pos {n : ℕ} (α : n.Partition) {k : ℕ} (hpos : 0 < diagSeq α k) :
    k ≤ n := by
  let N := max k (α.parts.card + partAt α 1)
  have hsum : ∑ m ∈ Finset.Icc 1 N, diagSeq α m = n := sum_diagSeq_eq α (by omega)
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (le_max_left _ _)
  calc
    k = ∑ _m ∈ Finset.Icc 1 k, 1 := by simp
    _ ≤ ∑ m ∈ Finset.Icc 1 k, diagSeq α m := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      exact diagSeq_pos_of_le α hm.1 hm.2 hpos
    _ ≤ ∑ m ∈ Finset.Icc 1 N, diagSeq α m := Finset.sum_le_sum_of_subset hsub
    _ = n := hsum

/-- The number of positive entries in the diagonal sequence of `α` (the length of the trimmed
diagonal sequence). -/
def diagLength {n : ℕ} (α : n.Partition) : ℕ :=
  ((Finset.range (n + 1)).filter fun j ↦ 0 < diagSeq α (j + 1)).card

/-- Unfolding lemma for `diagLength`. -/
theorem diagLength_def {n : ℕ} (α : n.Partition) :
    diagLength α = ((Finset.range (n + 1)).filter fun j ↦ 0 < diagSeq α (j + 1)).card := by
  rfl

private theorem filter_diagSeq_pos_eq_range {n : ℕ} (α : n.Partition) :
    ((Finset.range (n + 1)).filter fun j ↦ 0 < diagSeq α (j + 1)) =
      Finset.range (diagLength α) := by
  let F := (Finset.range (n + 1)).filter fun j ↦ 0 < diagSeq α (j + 1)
  change F = Finset.range F.card
  rcases F.eq_empty_or_nonempty with hF | hF
  · simp [hF]
  · let m := F.max' hF
    have hm : m ∈ F := Finset.max'_mem F hF
    have hFeq : F = Finset.range (m + 1) := by
      ext j
      rw [Finset.mem_range]
      constructor
      · intro hj
        exact Nat.lt_succ_of_le (Finset.le_max' F j hj)
      · intro hj
        simp only [F, Finset.mem_filter, Finset.mem_range] at hm ⊢
        exact ⟨by omega, diagSeq_pos_of_le α (by omega) (by omega) hm.2⟩
    rw [hFeq, Finset.card_range]

/-- For `1 ≤ k`, `diagSeq α k` is positive if and only if `k ≤ diagLength α`. -/
theorem diagSeq_pos_iff_le_diagLength {n : ℕ} (α : n.Partition) {k : ℕ} (hk : 1 ≤ k) :
    0 < diagSeq α k ↔ k ≤ diagLength α := by
  have hF := filter_diagSeq_pos_eq_range α
  constructor
  · intro hpos
    have hkn : k ≤ n := le_of_diagSeq_pos α hpos
    have hmem : k - 1 ∈ (Finset.range (n + 1)).filter fun j ↦ 0 < diagSeq α (j + 1) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simpa [Nat.sub_add_cancel hk] using hpos
    rw [hF, Finset.mem_range] at hmem
    omega
  · intro hkle
    have hmem : k - 1 ∈ Finset.range (diagLength α) := Finset.mem_range.mpr (by omega)
    rw [← hF, Finset.mem_filter] at hmem
    simpa [Nat.sub_add_cancel hk] using hmem.2

/-- The trimmed finite diagonal sequence $\delta(\alpha) = (d_1, \dots, d_L)$ omitting trailing
zeros. -/
def diagList {n : ℕ} (α : n.Partition) : List ℕ :=
  (List.range (diagLength α)).map fun j ↦ diagSeq α (j + 1)

/-- Unfolding lemma for `diagList`. -/
theorem diagList_def {n : ℕ} (α : n.Partition) :
    diagList α = (List.range (diagLength α)).map fun j ↦ diagSeq α (j + 1) := by
  rfl

@[simp, grind =]
theorem length_diagList {n : ℕ} (α : n.Partition) :
    (diagList α).length = diagLength α := by
  simp [diagList]

/-- Reading entry `k - 1` of `diagList α` with default `0` recovers `diagSeq α k` for `1 ≤ k`. -/
theorem getD_diagList {n : ℕ} (α : n.Partition) {k : ℕ} (hk : 1 ≤ k) :
    (diagList α).getD (k - 1) 0 = diagSeq α k := by
  by_cases hlt : k - 1 < (diagList α).length
  · rw [List.getD_eq_getElem _ _ hlt]
    simp [diagList, Nat.sub_add_cancel hk]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    rw [length_diagList] at hlt
    have hnotpos : ¬ 0 < diagSeq α k := by
      rw [diagSeq_pos_iff_le_diagLength α hk]
      omega
    omega

/-- Every entry of the trimmed diagonal list `diagList α` is positive. -/
theorem pos_of_mem_diagList {n : ℕ} {α : n.Partition} {x : ℕ} (hx : x ∈ diagList α) :
    0 < x := by
  rw [diagList, List.mem_map] at hx
  rcases hx with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj
  exact (diagSeq_pos_iff_le_diagLength α (by omega)).mpr (by omega)

private theorem sum_Icc_one_succ (f : ℕ → ℕ) (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 (L + 1), f k = (∑ k ∈ Finset.Icc 1 L, f k) + f (L + 1) := by
  have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : L + 1 ∉ Finset.Icc 1 L := by
    simp [Finset.mem_Icc]
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

/-- The entries of `diagList α` sum to `n`. -/
@[simp]
theorem sum_diagList {n : ℕ} (α : n.Partition) : (diagList α).sum = n := by
  have hlist : ∀ L : ℕ, ((List.range L).map fun j ↦ diagSeq α (j + 1)).sum =
      ∑ k ∈ Finset.Icc 1 L, diagSeq α k := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, sum_Icc_one_succ]
      simp
  rw [diagList_def, hlist]
  let N := max (diagLength α) (α.parts.card + partAt α 1)
  have hsumN : ∑ k ∈ Finset.Icc 1 N, diagSeq α k = n := sum_diagSeq_eq α (N := N) (by omega)
  refine Eq.trans ?_ hsumN
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun k hk hknot ↦ ?_
  rw [Finset.mem_Icc] at hk hknot
  have hnotpos : ¬ 0 < diagSeq α k := by
    rw [diagSeq_pos_iff_le_diagLength α hk.1]
    omega
  omega

@[simp]
theorem diagList_eq_nil_iff {n : ℕ} {α : n.Partition} : diagList α = [] ↔ n = 0 := by
  constructor
  · intro h
    have hsum := sum_diagList α
    rw [h, List.sum_nil] at hsum
    exact hsum.symm
  · intro hn
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have hpos : 0 < x := pos_of_mem_diagList hx
    have hle : x ≤ (diagList α).sum := List.le_sum_of_mem hx
    rw [sum_diagList, hn] at hle
    omega

/-- Two partitions of `n` have the same trimmed diagonal list if and only if they have the same
full diagonal sequence. -/
theorem diagList_eq_iff {n : ℕ} {α β : n.Partition} :
    diagList α = diagList β ↔ diagSeq α = diagSeq β := by
  constructor
  · intro h
    funext k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [← getD_diagList α hk, ← getD_diagList β hk, h]
  · intro h
    have hlen : diagLength α = diagLength β := by
      simp [diagLength, h]
    simp [diagList, h, hlen]

@[simp, grind =]
theorem diagList_conjugate {n : ℕ} (α : n.Partition) :
    diagList α.conjugate = diagList α :=
  diagList_eq_iff.mpr (diagSeq_conjugate α)

/-- The finite set $\Delta(n) = \{\delta(\alpha) \mid \alpha \in \mathcal{P}(n)\}$ of all trimmed
diagonal sequences of partitions of `n`. -/
def diagSeqSet (n : ℕ) : Finset (List ℕ) :=
  Finset.univ.image (diagList (n := n))

/-- Unfolding lemma for `diagSeqSet`. -/
theorem diagSeqSet_def (n : ℕ) :
    diagSeqSet n = Finset.univ.image (diagList (n := n)) := by
  rfl

@[simp, grind =]
theorem mem_diagSeqSet {n : ℕ} {d : List ℕ} :
    d ∈ diagSeqSet n ↔ ∃ α : n.Partition, diagList α = d := by
  simp [diagSeqSet]

/-- The canonical map $\delta : \mathcal{P}(n) \to \Delta(n)$ sending `α` to its diagonal sequence
in `diagSeqSet n`. -/
def toDiagSeqSet {n : ℕ} (α : n.Partition) : diagSeqSet n :=
  ⟨diagList α, mem_diagSeqSet.mpr ⟨α, rfl⟩⟩

/-- Unfolding lemma for `toDiagSeqSet`. -/
theorem toDiagSeqSet_def {n : ℕ} (α : n.Partition) :
    toDiagSeqSet α = ⟨diagList α, mem_diagSeqSet.mpr ⟨α, rfl⟩⟩ := by
  rfl

@[simp, grind =]
theorem coe_toDiagSeqSet {n : ℕ} (α : n.Partition) :
    (toDiagSeqSet α : List ℕ) = diagList α := by
  rfl

/-- The diagonal sequence map $\mathcal{P}(n) \to \Delta(n)$ is surjective. -/
theorem surjective_toDiagSeqSet (n : ℕ) : Function.Surjective (toDiagSeqSet (n := n)) := by
  rintro ⟨d, hd⟩
  rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩
  exact ⟨α, rfl⟩

/-- The diagonal sequence map on $\mathcal{P}(4)$ is not injective: `(3, 1)` and `(2, 2)` both
have diagonal sequence `[1, 2, 1]`. -/
theorem not_injective_diagList_four : ¬ Function.Injective (diagList (n := 4)) := by
  intro hinj
  let α : (4 : ℕ).Partition := TauCeti.Nat.Partition.singletonSecondRow 2
  let β : (4 : ℕ).Partition := ⟨2 ::ₘ {2}, by simp, by simp⟩
  have hsortα : α.parts.sort (· ≥ ·) = [3, 1] :=
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow 2
  have hsortβ : β.parts.sort (· ≥ ·) = [2, 2] := by
    have hlen : (β.parts.sort (· ≥ ·)).length = 2 := by simp [β]
    have hmem : ∀ x ∈ β.parts.sort (· ≥ ·), x = 2 := by
      intro x hx
      rw [Multiset.mem_sort] at hx
      simpa [β] using hx
    rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
    rw [hab] at hmem ⊢
    rw [hmem a (by simp), hmem b (by simp)]
  have hpα1 : partAt α 1 = 3 := by rw [partAt_eq_getD_sort α le_rfl, hsortα]; rfl
  have hpα2 : partAt α 2 = 1 := by rw [partAt_eq_getD_sort α (by omega), hsortα]; rfl
  have hpα_ge : ∀ i ≥ 3, partAt α i = 0 := by
    intro i hi
    have hcard : α.parts.card = 2 := by
      rw [← Multiset.length_sort (r := (· ≥ ·)), hsortα]
      rfl
    exact partAt_eq_zero_iff.mpr (Or.inr (by omega))
  have hpβ1 : partAt β 1 = 2 := by rw [partAt_eq_getD_sort β le_rfl, hsortβ]; rfl
  have hpβ2 : partAt β 2 = 2 := by rw [partAt_eq_getD_sort β (by omega), hsortβ]; rfl
  have hpβ_ge : ∀ i ≥ 3, partAt β i = 0 := by
    intro i hi
    have hcard : β.parts.card = 2 := by simp [β]
    exact partAt_eq_zero_iff.mpr (Or.inr (by omega))
  have hseq : diagSeq α = diagSeq β := by
    funext k
    match k with
    | 0 => simp
    | 1 => rw [diagSeq_one α (by omega), diagSeq_one β (by omega)]
    | 2 =>
      have hα2 : ((Finset.Icc 1 2).filter fun i ↦ 2 ≤ partAt α i + i - 1) = {1, 2} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · omega
        · rintro (rfl | rfl)
          · rw [hpα1]; omega
          · rw [hpα2]; omega
      have hβ2 : ((Finset.Icc 1 2).filter fun i ↦ 2 ≤ partAt β i + i - 1) = {1, 2} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · omega
        · rintro (rfl | rfl)
          · rw [hpβ1]; omega
          · rw [hpβ2]; omega
      rw [diagSeq_def, diagSeq_def, hα2, hβ2]
    | 3 =>
      have hα3 : ((Finset.Icc 1 3).filter fun i ↦ 3 ≤ partAt α i + i - 1) = {1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hi1, hi3⟩, hcond⟩
          rcases eq_or_ne i 1 with rfl | hne1
          · rfl
          · rcases eq_or_ne i 2 with rfl | hne2
            · rw [hpα2] at hcond; omega
            · have hi_eq : i = 3 := by omega
              subst hi_eq
              rw [hpα_ge 3 le_rfl] at hcond; omega
        · rintro rfl
          rw [hpα1]; omega
      have hβ3 : ((Finset.Icc 1 3).filter fun i ↦ 3 ≤ partAt β i + i - 1) = {2} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hi1, hi3⟩, hcond⟩
          rcases eq_or_ne i 2 with rfl | hne2
          · rfl
          · rcases eq_or_ne i 1 with rfl | hne1
            · rw [hpβ1] at hcond; omega
            · have hi_eq : i = 3 := by omega
              subst hi_eq
              rw [hpβ_ge 3 le_rfl] at hcond; omega
        · rintro rfl
          rw [hpβ2]; omega
      rw [diagSeq_def, diagSeq_def, hα3, hβ3, Finset.card_singleton, Finset.card_singleton]
    | k + 4 =>
      have hα0 : diagSeq α (k + 4) = 0 := by
        rw [diagSeq_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi
        rw [Finset.mem_Icc] at hi
        rcases eq_or_ne i 1 with rfl | hi1
        · rw [hpα1]; omega
        · rcases eq_or_ne i 2 with rfl | hi2
          · rw [hpα2]; omega
          · rw [hpα_ge i (by omega)]; omega
      have hβ0 : diagSeq β (k + 4) = 0 := by
        apply diagSeq_eq_zero_of_ge
        have hcardβ : β.parts.card = 2 := by simp [β]
        rw [hcardβ, hpβ1]
        omega
      rw [hα0, hβ0]
  have heq : α = β := hinj (diagList_eq_iff.mpr hseq)
  have hsort_eq : α.parts.sort (· ≥ ·) = β.parts.sort (· ≥ ·) :=
    congrArg (fun γ : (4 : ℕ).Partition ↦ γ.parts.sort (· ≥ ·)) heq
  rw [hsortα, hsortβ] at hsort_eq
  injection hsort_eq with h32
  omega

/-- The equivalence relation on $\mathcal{P}(n)$ relating two partitions when they have the same
diagonal sequence. -/
def diagSetoid (n : ℕ) : Setoid n.Partition where
  r α β := diagSeq α = diagSeq β
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

@[simp, grind =]
theorem diagSetoid_rel_iff {n : ℕ} {α β : n.Partition} :
    (diagSetoid n).r α β ↔ diagSeq α = diagSeq β := by
  rfl

/-- Two partitions are diagonal-equivalent if and only if their trimmed diagonal lists agree. -/
theorem diagSetoid_rel_iff_diagList_eq {n : ℕ} {α β : n.Partition} :
    (diagSetoid n).r α β ↔ diagList α = diagList β :=
  diagList_eq_iff.symm

/-- The equivalence class $[d] = \{\alpha \in \mathcal{P}(n) \mid \delta(\alpha) = d\}$ of
partitions of `n` having trimmed diagonal sequence `d`. -/
def diagClass (n : ℕ) (d : List ℕ) : Finset n.Partition :=
  Finset.univ.filter fun α ↦ diagList α = d

/-- Unfolding lemma for `diagClass`. -/
theorem diagClass_def (n : ℕ) (d : List ℕ) :
    diagClass n d = Finset.univ.filter fun α ↦ diagList α = d := by
  rfl

@[simp, grind =]
theorem mem_diagClass {n : ℕ} {d : List ℕ} {α : n.Partition} :
    α ∈ diagClass n d ↔ diagList α = d := by
  simp [diagClass]

/-- The stratum $[d]_k = [d] \cap \mathcal{P}(n, k)$ of partitions of `n` with diagonal sequence
`d` and exactly `k` parts. -/
def diagClassOfLength (n : ℕ) (d : List ℕ) (k : ℕ) : Finset n.Partition :=
  diagClass n d ∩ partitionsOfLength n k

/-- Unfolding lemma for `diagClassOfLength`. -/
theorem diagClassOfLength_def (n : ℕ) (d : List ℕ) (k : ℕ) :
    diagClassOfLength n d k = diagClass n d ∩ partitionsOfLength n k := by
  rfl

@[simp, grind =]
theorem mem_diagClassOfLength {n : ℕ} {d : List ℕ} {k : ℕ} {α : n.Partition} :
    α ∈ diagClassOfLength n d k ↔ diagList α = d ∧ α.parts.card = k := by
  simp [diagClassOfLength]

/-- The stratum $[d]_k^* = [d] \cap \mathcal{P}(n, k)^*$ of partitions of `n` with diagonal
sequence `d` and largest part `k`. -/
def diagClassWithMaxPart (n : ℕ) (d : List ℕ) (k : ℕ) : Finset n.Partition :=
  diagClass n d ∩ partitionsWithMaxPart n k

/-- Unfolding lemma for `diagClassWithMaxPart`. -/
theorem diagClassWithMaxPart_def (n : ℕ) (d : List ℕ) (k : ℕ) :
    diagClassWithMaxPart n d k = diagClass n d ∩ partitionsWithMaxPart n k := by
  rfl

@[simp, grind =]
theorem mem_diagClassWithMaxPart {n : ℕ} {d : List ℕ} {k : ℕ} {α : n.Partition} :
    α ∈ diagClassWithMaxPart n d k ↔ diagList α = d ∧ partAt α 1 = k := by
  simp [diagClassWithMaxPart]

/-- Conjugation gives a bijection between $[d]_k$ and $[d]_k^*$. -/
def diagClassOfLengthEquivWithMaxPart (n : ℕ) (d : List ℕ) (k : ℕ) :
    diagClassOfLength n d k ≃ diagClassWithMaxPart n d k where
  toFun α := ⟨α.1.conjugate, by
    rcases mem_diagClassOfLength.mp α.2 with ⟨hd, hk⟩
    exact mem_diagClassWithMaxPart.mpr ⟨by rw [diagList_conjugate, hd],
      by rw [partAt_conjugate_one, hk]⟩⟩
  invFun α := ⟨α.1.conjugate, by
    rcases mem_diagClassWithMaxPart.mp α.2 with ⟨hd, hk⟩
    exact mem_diagClassOfLength.mpr ⟨by rw [diagList_conjugate, hd],
      by rw [card_parts_conjugate, hk]⟩⟩
  left_inv α := Subtype.ext α.1.conjugate_conjugate
  right_inv α := Subtype.ext α.1.conjugate_conjugate

@[simp, grind =]
theorem coe_diagClassOfLengthEquivWithMaxPart_apply {n : ℕ} {d : List ℕ} {k : ℕ}
    (α : diagClassOfLength n d k) :
    (diagClassOfLengthEquivWithMaxPart n d k α : n.Partition) = α.1.conjugate := by
  rfl

@[simp, grind =]
theorem coe_diagClassOfLengthEquivWithMaxPart_symm_apply {n : ℕ} {d : List ℕ} {k : ℕ}
    (α : diagClassWithMaxPart n d k) :
    ((diagClassOfLengthEquivWithMaxPart n d k).symm α : n.Partition) = α.1.conjugate := by
  rfl

/-! ### Block decomposition of diagonal sequences -/

private def diagTailBlocks (q : ℕ) (s : ℕ → ℕ) : List ℕ :=
  (List.range q).reverse.flatMap fun j ↦ List.replicate (s (j + 1)) (j + 1)

private theorem diagTailBlocks_zero (s : ℕ → ℕ) : diagTailBlocks 0 s = [] :=
  rfl

private theorem diagTailBlocks_succ (q : ℕ) (s : ℕ → ℕ) :
    diagTailBlocks (q + 1) s = List.replicate (s (q + 1)) (q + 1) ++ diagTailBlocks q s := by
  simp [diagTailBlocks, List.range_succ]

private theorem length_diagTailBlocks (q : ℕ) (s : ℕ → ℕ) :
    (diagTailBlocks q s).length = ∑ k ∈ Finset.Icc 1 q, s k := by
  induction q with
  | zero => simp [diagTailBlocks_zero]
  | succ q ih =>
    rw [diagTailBlocks_succ, List.length_append, List.length_replicate, ih,
      sum_Icc_one_succ, add_comm]

private theorem sum_diagTailBlocks (q : ℕ) (s : ℕ → ℕ) :
    (diagTailBlocks q s).sum = ∑ k ∈ Finset.Icc 1 q, k * s k := by
  induction q with
  | zero => simp [diagTailBlocks_zero]
  | succ q ih =>
    rw [diagTailBlocks_succ, List.sum_append, List.sum_replicate, smul_eq_mul, ih,
      sum_Icc_one_succ, mul_comm (s (q + 1)) (q + 1), add_comm]

private theorem count_diagTailBlocks (q r : ℕ) (s : ℕ → ℕ) :
    (diagTailBlocks q s).count r = if 1 ≤ r ∧ r ≤ q then s r else 0 := by
  induction q with
  | zero =>
    rw [diagTailBlocks_zero, List.count_nil]
    split_ifs <;> omega
  | succ q ih =>
    rw [diagTailBlocks_succ, List.count_append, List.count_replicate, ih]
    rcases eq_or_ne (q + 1) r with rfl | hne
    · have hyes : 1 ≤ q + 1 ∧ q + 1 ≤ q + 1 := ⟨by omega, le_rfl⟩
      simp [hyes]
    · have hbeq : ((q + 1) == r) = false := beq_false_of_ne hne
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      split_ifs <;> omega

private theorem pairwise_diagTailBlocks (q : ℕ) (s : ℕ → ℕ) :
    (diagTailBlocks q s).Pairwise (· ≥ ·) := by
  induction q with
  | zero => simp [diagTailBlocks_zero]
  | succ q ih =>
    rw [diagTailBlocks_succ, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih, ?_⟩
    intro a ha b hb
    rw [List.mem_replicate] at ha
    have hb_cnt : (diagTailBlocks q s).count b ≠ 0 := List.count_pos_iff.mpr hb |>.ne'
    rw [count_diagTailBlocks] at hb_cnt
    split_ifs at hb_cnt with hbq
    · omega
    · contradiction

private theorem sum_range'_one (q : ℕ) : (List.range' 1 q).sum = q * (q + 1) / 2 := by
  have h2 : 2 * (List.range' 1 q).sum = q * (q + 1) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range'_concat, List.sum_append, List.sum_singleton]
      calc
        2 * ((List.range' 1 q).sum + (1 + 1 * q))
            = 2 * (List.range' 1 q).sum + 2 * (q + 1) := by omega
        _ = q * (q + 1) + 2 * (q + 1) := by rw [ih]
        _ = (q + 1) * (q + 2) := by
          rw [Nat.add_comm q 2, Nat.mul_add (q + 1) 2 q, Nat.mul_comm (q + 1) 2,
            Nat.mul_comm (q + 1) q, add_comm]
  omega

/-- The block sequence $(1, 2, \dots, q, q^{(s_q)}, (q - 1)^{(s_{q-1})}, \dots, 1^{(s_1)})$ built
from peak `q` and tail multiplicities `s`. -/
def diagFromBlocks (q : ℕ) (s : ℕ → ℕ) : List ℕ :=
  List.range' 1 q ++
    ((List.range q).reverse.flatMap fun j ↦ List.replicate (s (j + 1)) (j + 1))

/-- Unfolding lemma for `diagFromBlocks`. -/
theorem diagFromBlocks_def (q : ℕ) (s : ℕ → ℕ) :
    diagFromBlocks q s =
      List.range' 1 q ++
        ((List.range q).reverse.flatMap fun j ↦ List.replicate (s (j + 1)) (j + 1)) := by
  rfl

@[simp]
theorem diagFromBlocks_zero (s : ℕ → ℕ) : diagFromBlocks 0 s = [] := by
  rfl

/-- Length of `diagFromBlocks q s`. -/
theorem length_diagFromBlocks (q : ℕ) (s : ℕ → ℕ) :
    (diagFromBlocks q s).length = q + ∑ k ∈ Finset.Icc 1 q, s k := by
  rw [diagFromBlocks_def, ← diagTailBlocks, List.length_append, List.length_range',
    length_diagTailBlocks]

/-- Sum of the entries of `diagFromBlocks q s`. -/
theorem sum_diagFromBlocks (q : ℕ) (s : ℕ → ℕ) :
    (diagFromBlocks q s).sum = q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k := by
  rw [diagFromBlocks_def, ← diagTailBlocks, List.sum_append, sum_range'_one, sum_diagTailBlocks]

/-- Each integer `1 ≤ r ≤ q` appears in `diagFromBlocks q s` with multiplicity `s r + 1`. -/
theorem count_diagFromBlocks {q r : ℕ} (s : ℕ → ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    (diagFromBlocks q s).count r = s r + 1 := by
  have hmem : r ∈ List.range' 1 q := List.mem_range'_1.mpr ⟨hr1, by omega⟩
  have hcnt1 : (List.range' 1 q).count r = 1 := List.count_eq_one_of_mem List.nodup_range' hmem
  rw [diagFromBlocks_def, ← diagTailBlocks, List.count_append, hcnt1, count_diagTailBlocks]
  simp [hr1, hrq, add_comm]

/-- No integer strictly greater than `q` appears in `diagFromBlocks q s`. -/
theorem count_diagFromBlocks_of_gt {q r : ℕ} (s : ℕ → ℕ) (hr : q < r) :
    (diagFromBlocks q s).count r = 0 := by
  have hnotmem : r ∉ List.range' 1 q := by
    rw [List.mem_range'_1]
    omega
  rw [diagFromBlocks_def, ← diagTailBlocks, List.count_append,
    List.count_eq_zero_of_not_mem hnotmem, count_diagTailBlocks]
  have hnot : ¬ (1 ≤ r ∧ r ≤ q) := by omega
  simp [hnot]

/-- `diagFromBlocks q s` depends on `s` only on `Finset.Icc 1 q`. -/
theorem diagFromBlocks_congr {q : ℕ} {s₁ s₂ : ℕ → ℕ}
    (h : ∀ k ∈ Finset.Icc 1 q, s₁ k = s₂ k) :
    diagFromBlocks q s₁ = diagFromBlocks q s₂ := by
  rw [diagFromBlocks_def, diagFromBlocks_def]
  congr 1
  apply List.flatMap_congr
  intro j hj
  rw [List.mem_reverse, List.mem_range] at hj
  rw [h (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- Two positive-peak block sequences are equal if and only if they have the same peak `q` and the
same tail multiplicities on `1, ..., q`. -/
theorem diagFromBlocks_eq_iff {q₁ q₂ : ℕ} {s₁ s₂ : ℕ → ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    diagFromBlocks q₁ s₁ = diagFromBlocks q₂ s₂ ↔
      q₁ = q₂ ∧ ∀ k ∈ Finset.Icc 1 q₁, s₁ k = s₂ k := by
  constructor
  · intro h
    have hq : q₁ = q₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := count_diagFromBlocks_of_gt s₁ hlt
        have h2 := count_diagFromBlocks s₂ hq₂ le_rfl
        have hc := congrArg (List.count q₂) h
        omega
      · have h1 := count_diagFromBlocks s₁ hq₁ le_rfl
        have h2 := count_diagFromBlocks_of_gt s₂ hgt
        have hc := congrArg (List.count q₁) h
        omega
    subst hq
    refine ⟨rfl, fun k hk ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    have h1 := count_diagFromBlocks s₁ hk.1 hk.2
    have h2 := count_diagFromBlocks s₂ hk.1 hk.2
    have hc := congrArg (List.count k) h
    omega
  · rintro ⟨rfl, hs⟩
    exact diagFromBlocks_congr hs

/-- The peak value $q = \max_k d_k(\alpha)$ of the diagonal sequence of `α` (equal to `0` at
`n = 0`). -/
def diagPeak {n : ℕ} (α : n.Partition) : ℕ :=
  (diagList α).foldr max 0

/-- Unfolding lemma for `diagPeak`. -/
theorem diagPeak_def {n : ℕ} (α : n.Partition) :
    diagPeak α = (diagList α).foldr max 0 := by
  rfl

@[simp, grind =]
theorem diagPeak_conjugate {n : ℕ} (α : n.Partition) :
    diagPeak α.conjugate = diagPeak α := by
  simp [diagPeak]

/-- The tail multiplicity $s_k(\alpha)$ of `k` after the initial staircase `1, ..., q` in
`diagList α`, equal to `(diagList α).count k - 1` for `1 ≤ k ≤ diagPeak α` and `0` otherwise. -/
def diagTailMult {n : ℕ} (α : n.Partition) (k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k ≤ diagPeak α then (diagList α).count k - 1 else 0

/-- Unfolding lemma for `diagTailMult`. -/
theorem diagTailMult_def {n : ℕ} (α : n.Partition) (k : ℕ) :
    diagTailMult α k = if 1 ≤ k ∧ k ≤ diagPeak α then (diagList α).count k - 1 else 0 := by
  rfl

private theorem le_foldr_max_zero {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_max_left x _
    · exact (ih hx).trans (Nat.le_max_right a _)

private theorem foldr_max_zero_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) :
    l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le b
  | cons a l ih =>
    exact max_le (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- For `0 < n`, the diagonal peak `diagPeak α` is strictly positive. -/
theorem diagPeak_pos {n : ℕ} (hn : 0 < n) (α : n.Partition) : 0 < diagPeak α := by
  have hd1 : diagSeq α 1 = 1 := diagSeq_one α hn
  have h1le : 1 ≤ diagLength α := (diagSeq_pos_iff_le_diagLength α le_rfl).mp (by omega)
  have hmem : 1 ∈ diagList α := by
    rw [diagList_def, List.mem_map]
    exact ⟨0, List.mem_range.mpr h1le, by simpa using hd1⟩
  exact lt_of_lt_of_le Nat.zero_lt_one (le_foldr_max_zero hmem)

private theorem diagPeak_spec {n : ℕ} (hn : 0 < n) (α : n.Partition) :
    (∀ k, 1 ≤ k → k ≤ diagPeak α → diagSeq α k = k) ∧
      (∀ k₁ k₂, diagPeak α ≤ k₁ → k₁ ≤ k₂ → diagSeq α k₂ ≤ diagSeq α k₁) := by
  let P := (Finset.Icc 1 n).filter fun j ↦ diagSeq α j = j
  have h1P : 1 ∈ P := by
    simp [P, Nat.succ_le_of_lt hn, diagSeq_one α hn]
  let q₀ := P.max' ⟨1, h1P⟩
  have hq₀P : q₀ ∈ P := Finset.max'_mem P ⟨1, h1P⟩
  simp only [P, Finset.mem_filter, Finset.mem_Icc] at hq₀P
  rcases hq₀P with ⟨⟨hq₀1, hq₀n⟩, hq₀eq⟩
  have hprefix : ∀ k, 1 ≤ k → k ≤ q₀ → diagSeq α k = k := fun k hk1 hkq₀ ↦
    diagSeq_eq_self_of_eq_self α hk1 hkq₀ hq₀eq
  have hnext : diagSeq α (q₀ + 1) ≤ q₀ := by
    have hle : diagSeq α (q₀ + 1) ≤ q₀ + 1 := diagSeq_le_self α (q₀ + 1)
    by_contra hgt
    have heq : diagSeq α (q₀ + 1) = q₀ + 1 := by omega
    have hle_n : q₀ + 1 ≤ n := le_of_diagSeq_pos α (by omega)
    have hmemP : q₀ + 1 ∈ P := by
      simp [P, Finset.mem_Icc, heq, hle_n]
    have hmax : q₀ + 1 ≤ q₀ := Finset.le_max' P (q₀ + 1) hmemP
    omega
  have hadj : ∀ m, q₀ ≤ m → diagSeq α (m + 1) ≤ diagSeq α m := by
    intro m hqm
    induction m, hqm using Nat.le_induction with
    | base => omega
    | succ m _ ih => exact diagSeq_succ_le_of_le α (by omega) ih
  have hanti : ∀ k₁ k₂, q₀ ≤ k₁ → k₁ ≤ k₂ → diagSeq α k₂ ≤ diagSeq α k₁ := by
    intro k₁ k₂ hqk₁ hk₁k₂
    induction k₂, hk₁k₂ using Nat.le_induction with
    | base => exact le_rfl
    | succ k₂ hk₁k₂ ih => exact (hadj k₂ (hqk₁.trans hk₁k₂)).trans ih
  have hpeak_eq : diagPeak α = q₀ := by
    apply le_antisymm
    · apply foldr_max_zero_le
      intro x hx
      rw [diagList_def, List.mem_map] at hx
      rcases hx with ⟨j, _, rfl⟩
      rcases le_or_gt (j + 1) q₀ with hj | hj
      · rw [hprefix (j + 1) (by omega) hj]
        exact hj
      · exact (hanti q₀ (j + 1) le_rfl (by omega)).trans_eq hq₀eq
    · have hq₀L : q₀ ≤ diagLength α :=
        (diagSeq_pos_iff_le_diagLength α hq₀1).mp (by omega)
      have hmem : q₀ ∈ diagList α := by
        rw [diagList_def, List.mem_map]
        refine ⟨q₀ - 1, List.mem_range.mpr (by omega), ?_⟩
        simpa [Nat.sub_add_cancel hq₀1] using hq₀eq
      exact le_foldr_max_zero hmem
  rw [hpeak_eq]
  exact ⟨hprefix, hanti⟩

private theorem map_succ_range_eq_range'_one (q : ℕ) :
    (List.range q).map (· + 1) = List.range' 1 q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ih, List.range'_concat]
    simp [add_comm]

/-- Every partition `α` has trimmed diagonal list
`diagList α = diagFromBlocks (diagPeak α) (diagTailMult α)`. -/
theorem diagList_eq_diagFromBlocks {n : ℕ} (α : n.Partition) :
    diagList α = diagFromBlocks (diagPeak α) (diagTailMult α) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : diagList α = [] := diagList_eq_nil_iff.mpr rfl
    simp [diagPeak, hnil]
  · obtain ⟨hprefix, hanti⟩ := diagPeak_spec hn α
    let q := diagPeak α
    let L := diagLength α
    have hqpos : 0 < q := diagPeak_pos hn α
    have hqL : q ≤ L := (diagSeq_pos_iff_le_diagLength α hqpos).mp (by
      rw [hprefix q hqpos le_rfl]
      exact hqpos)
    have hsplit : diagList α = (diagList α).take q ++ (diagList α).drop q :=
      (List.take_append_drop q (diagList α)).symm
    have hrange : List.range L = List.range q ++ (List.range (L - q)).map (q + ·) := by
      have hadd := @List.range_add q (L - q)
      rwa [Nat.add_sub_of_le hqL] at hadd
    have htake : (diagList α).take q = List.range' 1 q := by
      rw [diagList_def, hrange, List.map_append,
        List.take_left' (by simp : ((List.range q).map _).length = q)]
      calc
        (List.range q).map (fun j ↦ diagSeq α (j + 1)) = (List.range q).map (· + 1) := by
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range] at hj
          exact hprefix (j + 1) (by omega) (by omega)
        _ = List.range' 1 q := map_succ_range_eq_range'_one q
    have hdrop_eq : (diagList α).drop q =
        (List.range (L - q)).map fun t ↦ diagSeq α (q + t + 1) := by
      rw [diagList_def, hrange, List.map_append,
        List.drop_left' (by simp : ((List.range q).map _).length = q), List.map_map]
      rfl
    have hdrop_pw : ((diagList α).drop q).Pairwise (· ≥ ·) := by
      rw [hdrop_eq, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := L - q))
      intro t₁ t₂ _ _ hlt
      exact hanti (q + t₁ + 1) (q + t₂ + 1) (by omega) (by omega)
    have hcoe : ((diagList α).drop q : Multiset ℕ) =
        (diagTailBlocks q (diagTailMult α) : Multiset ℕ) := by
      apply Multiset.ext.mpr
      intro r
      simp only [Multiset.coe_count]
      rw [count_diagTailBlocks]
      split_ifs with hr
      · have hcnt_tot : (diagList α).count r = 1 + ((diagList α).drop q).count r := by
          have hr_mem : r ∈ List.range' 1 q := List.mem_range'_1.mpr ⟨hr.1, by omega⟩
          have hr_cnt : (List.range' 1 q).count r = 1 :=
            List.count_eq_one_of_mem List.nodup_range' hr_mem
          calc
            (diagList α).count r
                = ((diagList α).take q ++ (diagList α).drop q).count r :=
                  congrArg (List.count r) hsplit
            _ = ((diagList α).take q).count r + ((diagList α).drop q).count r :=
                  List.count_append
            _ = 1 + ((diagList α).drop q).count r := by rw [htake, hr_cnt]
        rw [diagTailMult_def]
        split_ifs with hr'
        · omega
        · exact absurd hr hr'
      · apply List.count_eq_zero_of_not_mem
        intro hmem
        have hmem_all : r ∈ diagList α := List.mem_of_mem_drop hmem
        have hr1 : 1 ≤ r := pos_of_mem_diagList hmem_all
        have hrq : r ≤ q := le_foldr_max_zero hmem_all
        exact hr ⟨hr1, hrq⟩
    have hdrop : (diagList α).drop q = diagTailBlocks q (diagTailMult α) := by
      have hs1 : ((diagList α).drop q : Multiset ℕ).sort (· ≥ ·) = (diagList α).drop q := by
        rw [Multiset.coe_sort]
        exact List.mergeSort_eq_self _ hdrop_pw
      have hs2 :
          (diagTailBlocks q (diagTailMult α) : Multiset ℕ).sort (· ≥ ·) =
            diagTailBlocks q (diagTailMult α) := by
        rw [Multiset.coe_sort]
        exact List.mergeSort_eq_self _ (pairwise_diagTailBlocks q (diagTailMult α))
      rw [← hs1, hcoe, hs2]
    rw [hsplit, htake, hdrop]
    rfl

/-- Triangular-number plus weighted tail-multiplicity identity for `diagPeak α` and
`diagTailMult α`. -/
theorem diagPeak_triangular_add_sum_eq {n : ℕ} (α : n.Partition) :
    diagPeak α * (diagPeak α + 1) / 2 +
      ∑ k ∈ Finset.Icc 1 (diagPeak α), k * diagTailMult α k = n := by
  rw [← sum_diagFromBlocks, ← diagList_eq_diagFromBlocks, sum_diagList]

/-- Uniqueness of the block parameters `(q, s)`: whenever `diagList α = diagFromBlocks q s`,
`q = diagPeak α` and `s` agrees with `diagTailMult α` on `1, ..., q`. -/
theorem eq_diagPeak_and_diagTailMult_of_diagList_eq {n q : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    (h : diagList α = diagFromBlocks q s) :
    q = diagPeak α ∧ ∀ k ∈ Finset.Icc 1 q, s k = diagTailMult α k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : diagList α = [] := diagList_eq_nil_iff.mpr rfl
    rw [hnil] at h
    have hlen := congrArg List.length h.symm
    rw [length_diagFromBlocks, List.length_nil] at hlen
    have hq0 : q = 0 := by omega
    subst hq0
    simp [diagPeak, hnil]
  · have hqpos : 0 < q := by
      by_contra hq0
      have hq0' : q = 0 := by omega
      subst hq0'
      simp only [diagFromBlocks_zero] at h
      have hn0 : n = 0 := diagList_eq_nil_iff.mp h
      omega
    have hpeak_pos : 0 < diagPeak α := diagPeak_pos hn α
    have heq : diagFromBlocks q s = diagFromBlocks (diagPeak α) (diagTailMult α) :=
      h.symm.trans (diagList_eq_diagFromBlocks α)
    exact (diagFromBlocks_eq_iff hqpos hpeak_pos).mp heq

/-- Every partition `α` of a positive integer `n` admits a unique positive integer `q` and tuple
of non-negative integers `s : Fin q → ℕ` decomposing `diagList α` as `diagFromBlocks q s` and
satisfying $q(q + 1)/2 + \sum_{k=1}^q k s_k = n$. -/
theorem existsUnique_diagFromBlocks {n : ℕ} (hn : 0 < n) (α : n.Partition) :
    ∃! qs : Σ q : ℕ, (Fin q → ℕ),
      0 < qs.1 ∧
      diagList α =
        diagFromBlocks qs.1
          (fun k ↦ if h : 1 ≤ k ∧ k ≤ qs.1 then qs.2 ⟨k - 1, by omega⟩ else 0) ∧
      qs.1 * (qs.1 + 1) / 2 + ∑ i : Fin qs.1, (i.1 + 1) * qs.2 i = n := by
  refine ⟨⟨diagPeak α, fun i ↦ diagTailMult α (i.1 + 1)⟩, ?_, ?_⟩
  · refine ⟨diagPeak_pos hn α, ?_, ?_⟩
    · rw [diagList_eq_diagFromBlocks α]
      apply diagFromBlocks_congr
      intro k hk
      rw [Finset.mem_Icc] at hk
      simp [hk.1, hk.2, Nat.sub_add_cancel hk.1]
    · have hsum_fin :
          ∑ i : Fin (diagPeak α), (i.1 + 1) * diagTailMult α (i.1 + 1) =
            ∑ k ∈ Finset.Icc 1 (diagPeak α), k * diagTailMult α k := by
        refine Finset.sum_bij (fun (i : Fin (diagPeak α)) _ ↦ i.1 + 1) ?_ ?_ ?_ ?_
        · intro i _
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_Icc] at hk
          exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hk.1⟩
        · intro i _
          rfl
      rw [hsum_fin, diagPeak_triangular_add_sum_eq]
  · rintro ⟨q, f⟩ ⟨-, hlist, -⟩
    obtain ⟨hq, hs⟩ := eq_diagPeak_and_diagTailMult_of_diagList_eq hlist
    subst hq
    congr 1
    funext i
    have hi : i.1 + 1 ∈ Finset.Icc 1 (diagPeak α) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsi := hs (i.1 + 1) hi
    have hcond : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ diagPeak α := ⟨by omega, by omega⟩
    simpa [hcond] using hsi

end Papers.arxiv_2412_06856
