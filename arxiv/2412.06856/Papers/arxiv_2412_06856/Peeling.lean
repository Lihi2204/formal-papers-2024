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

public import Papers.arxiv_2412_06856.Properties
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Admissible first parts, row and column peeling, and square-sum invariants

This module formalizes the second part of Section 2 (Proposition 2.8 and Proposition 2.9, together
with the first-column peeling bijections and stratum cardinality recurrences needed in Sections 3
and 4) of Michael Neubauer and Harmony Vargas, *A note on Diagonal sequences of integer partitions*
(`arXiv:2412.06856v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_06856.allowedFirstParts`,
  `Papers.arxiv_2412_06856.allowedFirstPartsOfDiag`: the finite set
  $A_1 = \{q, q + s_q, q + s_q + s_{q-1}, \dots, q + \sum_{i=1}^q s_i\}$ of admissible largest
  parts and admissible part counts for a diagonal sequence.
* `Papers.arxiv_2412_06856.eraseFirstRow`, `Papers.arxiv_2412_06856.diagSeq_eraseFirstRow`,
  `Papers.arxiv_2412_06856.partAt_one_mem_allowedFirstParts`,
  `Papers.arxiv_2412_06856.nonempty_diagClassOfLength_iff`,
  `Papers.arxiv_2412_06856.nonempty_diagClassWithMaxPart_iff`: first-row deletion, its shifted
  diagonal recurrence, restriction $\alpha_1 \in A_1$, and exact non-emptiness characterization of
  the length and largest-part strata $[d]_k$ and $[d]_k^*$.
* `Papers.arxiv_2412_06856.peelFirstCol`, `Papers.arxiv_2412_06856.unpeelFirstCol`,
  `Papers.arxiv_2412_06856.peelFirstColDiag`, `Papers.arxiv_2412_06856.peelFirstColEquiv`,
  `Papers.arxiv_2412_06856.card_diagClassOfLength_eq_sum_Icc`: first-column peeling bijection
  on $[d]_k$ and the sharp stratum cardinality recurrence
  $|[d]_k| = \sum_{l = q - 1}^k |[d']_l|$.
* `Papers.arxiv_2412_06856.sumSqParts`, `Papers.arxiv_2412_06856.sumSqParts_add_conjugate`,
  `Papers.arxiv_2412_06856.sumSqParts_add_conjugate_eq_of_diagSeq_eq`,
  `Papers.arxiv_2412_06856.sumSqParts_converse_counterexample_nine`: the square-sum identity
  $s(\alpha) + s(\alpha^*) = 2 \sum_{k=1}^r k d_k$, its invariance on diagonal classes, and the
  explicit $n = 9$ witness showing the converse fails.

## Source correspondence

* `main.tex`, Section 2, `\label{prop:alpha1}` (lines 355–363),
  plus Section 3 (line 403) and Section 4 (lines 505–508): `allowedFirstParts`, `eraseFirstRow`,
  `diagSeq_eraseFirstRow`, `partAt_one_mem_allowedFirstParts`, `nonempty_diagClassOfLength_iff`,
  `peelFirstCol`, `unpeelFirstCol`, `peelFirstColEquiv`, `card_diagClassOfLength_eq_sum_Icc`.
* `main.tex`, Section 2, `\label{lemma:diagonal}` and remark
  (lines 369–380): `sumSqParts`, `sumSqParts_add_conjugate`,
  `sumSqParts_add_conjugate_eq_of_diagSeq_eq`, `sumSqParts_converse_counterexample_nine`.

## Formalization Notes

* In the proof of `\label{prop:alpha1}` (`main.tex`, line 362,
  `arXiv:2412.06856v1`), removing the first part $\alpha_1$ from $\alpha = (\alpha_1, \dots,
  \alpha_t)$ deletes the unique cell on the first antidiagonal ($d_1 - 1 = 0$) and shifts the
  remaining rows up by one index, so the positive diagonal sequence $\delta(\alpha') =
  (d'_k)_{k \ge 1}$ of $\alpha' = (\alpha_2, \dots, \alpha_t)$ satisfies $d'_k = d_{k+1} - 1$ for
  $1 \le k \le \alpha_1 - 1$ and $d'_k = d_{k+1}$ for $k \ge \alpha_1$ (matching the dual
  column-removal formula written by the authors on lines 403 and 505), rather than the unshifted
  expression $d'_i = d_i - 1$ for $1 \le i \le \alpha_1$; see `diagSeq_eraseFirstRow` and
  `diagSeq_eraseFirstRow_unshifted_counterexample` ($\alpha = (2, 1) \in \mathcal{P}(3)$). The
  statement of `\label{prop:alpha1}` itself holds as written.
-/

public section

namespace Papers.arxiv_2412_06856

open scoped Finset

private theorem sum_Icc_succ_right' {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]

private theorem sum_Icc_succ_left' {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]

/-! ### Admissible set $A_1$, first-row removal, and non-empty strata $[d]_k$ and $[d]_k^*$ -/

/-- The finite set $A_1 = \{q, q + s_q, q + s_q + s_{q-1}, \dots, q + \sum_{i=1}^q s_i\}$ of
admissible largest parts (and admissible part counts) for block parameters `(q, s)`. -/
def allowedFirstParts (q : ℕ) (s : ℕ → ℕ) : Finset ℕ :=
  insert q ((Finset.Icc 1 q).image fun r ↦ q + ∑ i ∈ Finset.Icc r q, s i)

/-- Unfolding lemma for `allowedFirstParts`. -/
theorem allowedFirstParts_def (q : ℕ) (s : ℕ → ℕ) :
    allowedFirstParts q s =
      insert q ((Finset.Icc 1 q).image fun r ↦ q + ∑ i ∈ Finset.Icc r q, s i) := by
  rfl

/-- `allowedFirstParts q s` depends on `s` only on `Finset.Icc 1 q`. -/
theorem allowedFirstParts_congr {q : ℕ} {s₁ s₂ : ℕ → ℕ}
    (h : ∀ k ∈ Finset.Icc 1 q, s₁ k = s₂ k) :
    allowedFirstParts q s₁ = allowedFirstParts q s₂ := by
  rw [allowedFirstParts_def, allowedFirstParts_def]; congr 1
  refine Finset.image_congr fun r hr ↦ ?_; rw [Finset.mem_coe, Finset.mem_Icc] at hr; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  exact h i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)

/-- The set $A_1$ of admissible largest parts (and admissible part counts) associated with a
diagonal sequence list `d`. -/
def allowedFirstPartsOfDiag (d : List ℕ) : Finset ℕ :=
  allowedFirstParts (seqPeak d) (seqTailMult d)

/-- Unfolding lemma for `allowedFirstPartsOfDiag`. -/
theorem allowedFirstPartsOfDiag_def (d : List ℕ) :
    allowedFirstPartsOfDiag d = allowedFirstParts (seqPeak d) (seqTailMult d) := by
  rfl

@[simp, grind =]
theorem allowedFirstPartsOfDiag_diagList {n : ℕ} (α : n.Partition) :
    allowedFirstPartsOfDiag (diagList α) = allowedFirstParts (diagPeak α) (diagTailMult α) := by
  rw [allowedFirstPartsOfDiag_def, seqPeak_diagList, seqTailMult_diagList]

@[simp, grind =]
theorem allowedFirstPartsOfDiag_diagFromBlocks (q : ℕ) (s : ℕ → ℕ) :
    allowedFirstPartsOfDiag (diagFromBlocks q s) = allowedFirstParts q s := by
  rw [allowedFirstPartsOfDiag_def, seqPeak_diagFromBlocks]
  exact allowedFirstParts_congr fun k hk ↦
    seqTailMult_diagFromBlocks s (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- Every element of `allowedFirstParts q s` is at least `q`. -/
theorem le_of_mem_allowedFirstParts {q k : ℕ} {s : ℕ → ℕ} (hk : k ∈ allowedFirstParts q s) :
    q ≤ k := by
  rw [allowedFirstParts_def, Finset.mem_insert, Finset.mem_image] at hk
  rcases hk with rfl | ⟨_, _, rfl⟩ <;> omega

/-- Step-difference characterization of `allowedFirstParts q s`: `k ∈ allowedFirstParts q s` if and
only if either `k = q`, or `q < k` and the downward step `d_k - d_{k+1}` of
`d = diagFromBlocks q s` is strictly positive. -/
theorem mem_allowedFirstParts_iff_step {q k : ℕ} (s : ℕ → ℕ) :
    k ∈ allowedFirstParts q s ↔
      k = q ∨
        (q < k ∧ 0 < (diagFromBlocks q s).getD (k - 1) 0 - (diagFromBlocks q s).getD k 0) := by
  let u := upperPartitionFromBlocks q s
    (rfl : q * (q + 1) / 2 + ∑ m ∈ Finset.Icc 1 q, m * s m = _)
  have hd : diagFromBlocks q s = diagList u := (diagList_upperPartitionFromBlocks q s rfl).symm
  rcases eq_or_ne k q with rfl | hne
  · simp [allowedFirstParts]
  · rcases lt_or_gt_of_ne hne with hlt | hqk
    · exact ⟨fun hk ↦ absurd (le_of_mem_allowedFirstParts hk) (by omega),
        fun h ↦ by rcases h with rfl | ⟨_, _⟩ <;> omega⟩
    · rw [hd, getD_diagList u (by omega),
        show (diagList u).getD k 0 = diagSeq u (k + 1) by
          simpa using getD_diagList u (k := k + 1) (by omega),
        diagSeq_upperPartitionFromBlocks_gt q s rfl hqk,
        diagSeq_upperPartitionFromBlocks_gt q s rfl (by omega)]
      let V : ℕ → ℕ := fun r ↦ q + ∑ i ∈ Finset.Icc r q, s i
      let F₁ := (Finset.Icc 1 q).filter fun r ↦ k ≤ V r
      let F₂ := (Finset.Icc 1 q).filter fun r ↦ k + 1 ≤ V r
      change k ∈ allowedFirstParts q s ↔ k = q ∨ (q < k ∧ 0 < F₁.card - F₂.card)
      have hsub : F₂ ⊆ F₁ := fun r hr ↦ by
        simp only [F₁, F₂, Finset.mem_filter] at hr ⊢; exact ⟨hr.1, by omega⟩
      rw [allowedFirstParts_def, Finset.mem_insert, Finset.mem_image]
      simp only [hne, false_or, hqk, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hr1 : r ∈ F₁ := Finset.mem_filter.mpr ⟨hr, by dsimp only [V]; exact le_rfl⟩
        have hr2 : r ∉ F₂ := by simp [F₂, V]
        have hlt_card : F₂.card < F₁.card := Finset.card_lt_card ⟨hsub, fun h ↦ hr2 (h hr1)⟩
        omega
      · intro hpos; have hlt_card : F₂.card < F₁.card := by omega
        have hnsub : ¬ F₁ ⊆ F₂ := fun h ↦ (Finset.card_le_card h).not_gt hlt_card
        rw [Finset.not_subset] at hnsub; rcases hnsub with ⟨r, hr1, hr2⟩
        simp only [F₁, F₂, Finset.mem_filter] at hr1 hr2
        have h1 : k ≤ V r := hr1.2; have h2 : ¬ (k + 1 ≤ V r) := fun h ↦ hr2 ⟨hr1.1, h⟩
        have hkV : V r = k := by omega
        exact ⟨r, hr1.1, hkV⟩

/-- For `q < k`, `k ∈ allowedFirstParts q s` holds if and only if the step difference
`d_k - d_{k+1}` of `d = diagFromBlocks q s` is positive. -/
theorem mem_allowedFirstParts_iff_of_lt {q k : ℕ} (s : ℕ → ℕ) (hqk : q < k) :
    k ∈ allowedFirstParts q s ↔
      0 < (diagFromBlocks q s).getD (k - 1) 0 - (diagFromBlocks q s).getD k 0 := by
  rw [mem_allowedFirstParts_iff_step]; have hne : k ≠ q := ne_of_gt hqk; simp [hne, hqk]

/-- Removing the first (largest) part `partAt α 1` from `α : n.Partition`, yielding a partition of
`n - partAt α 1` (and preserving the empty partition at `n = 0`). -/
def eraseFirstRow {n : ℕ} (α : n.Partition) : (n - partAt α 1).Partition where
  parts := α.parts.erase (partAt α 1)
  parts_pos hx := α.parts_pos (Multiset.mem_of_mem_erase hx)
  parts_sum := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hcard : 1 ≤ α.parts.card := by
        by_contra h
        have h0 : α.parts = 0 := Multiset.card_eq_zero.mp (by omega)
        have hsum := α.parts_sum; rw [h0, Multiset.sum_zero] at hsum; omega
      have hlt : 0 < (α.parts.sort (· ≥ ·)).length := by rw [Multiset.length_sort]; exact hcard
      have hmem : partAt α 1 ∈ α.parts := by
        rw [partAt_eq_getD_sort α le_rfl, List.getD_eq_getElem _ _ hlt, ← Multiset.mem_sort (· ≥ ·)]
        exact List.getElem_mem hlt
      have hsum : partAt α 1 + (α.parts.erase (partAt α 1)).sum = n := by
        simpa [α.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hmem)
      omega

/-- Unfolding lemma for `eraseFirstRow`. -/
theorem eraseFirstRow_def {n : ℕ} (α : n.Partition) :
    (eraseFirstRow α).parts = α.parts.erase (partAt α 1) := by
  rfl

/-- The `i`-th part (`1 ≤ i`) of `eraseFirstRow α` is `partAt α (i + 1)`. -/
theorem partAt_eraseFirstRow {n : ℕ} (α : n.Partition) {i : ℕ} (hi : 1 ≤ i) :
    partAt (eraseFirstRow α) i = partAt α (i + 1) := by
  let l := α.parts.sort (· ≥ ·)
  have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort α.parts (· ≥ ·)
  cases hl : l with
  | nil =>
    have hcard : α.parts.card = 0 := by
      have : (α.parts.sort (· ≥ ·)).length = 0 := by change l.length = 0; rw [hl]; rfl
      simpa [Multiset.length_sort] using this
    have h0 : α.parts = 0 := Multiset.card_eq_zero.mp hcard
    have he0 : (eraseFirstRow α).parts.card = 0 := by simp [eraseFirstRow_def, h0]
    rw [partAt_eq_zero_iff.mpr (Or.inr (by omega)), partAt_eq_zero_iff.mpr (Or.inr (by omega))]
  | cons a t =>
    have ha : partAt α 1 = a := by
      rw [partAt_eq_getD_sort α le_rfl]; change l.getD 0 0 = a; rw [hl, List.getD_cons_zero]
    have hparts : (eraseFirstRow α).parts = (t : Multiset ℕ) := by
      rw [eraseFirstRow_def, ha, ← Multiset.sort_eq α.parts (· ≥ ·)]
      change ((l : Multiset ℕ)).erase a = (t : Multiset ℕ)
      rw [hl]; exact Multiset.erase_cons_head a (t : Multiset ℕ)
    have hpw_t : t.Pairwise (· ≥ ·) := by rw [hl, List.pairwise_cons] at hpw; exact hpw.2
    have hsort_e : (eraseFirstRow α).parts.sort (· ≥ ·) = t := by
      rw [hparts, Multiset.coe_sort]; exact List.mergeSort_eq_self _ hpw_t
    rw [partAt_eq_getD_sort _ hi, hsort_e, partAt_eq_getD_sort α (by omega)]
    change t.getD (i - 1) 0 = l.getD (i + 1 - 1) 0
    rw [hl, show i + 1 - 1 = (i - 1) + 1 by omega, List.getD_cons_succ]

/-- Diagonal-sequence recurrence under removing the first row `partAt α 1`: for `1 ≤ k`,
`diagSeq (eraseFirstRow α) k` equals `diagSeq α (k + 1) - 1` when `k + 1 ≤ partAt α 1`, and
`diagSeq α (k + 1)` otherwise. -/
theorem diagSeq_eraseFirstRow {n : ℕ} (α : n.Partition) {k : ℕ} (hk : 1 ≤ k) :
    diagSeq (eraseFirstRow α) k =
      if k + 1 ≤ partAt α 1 then diagSeq α (k + 1) - 1 else diagSeq α (k + 1) := by
  have hbij :
      diagSeq (eraseFirstRow α) k =
        ((Finset.Icc 2 (k + 1)).filter fun i ↦ k + 1 ≤ partAt α i + i - 1).card := by
    rw [diagSeq_def]; refine Finset.card_bij (fun j _ ↦ j + 1) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      rw [partAt_eraseFirstRow α hj.1.1] at hj; omega
    · intro _ _ _ _ heq; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi
      refine ⟨i - 1, ?_, by omega⟩; simp only [Finset.mem_filter, Finset.mem_Icc]
      rw [partAt_eraseFirstRow α (by omega), show i - 1 + 1 = i by omega]; omega
  have hIcc : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 (k + 1) := by simp [Finset.mem_Icc]
  rw [hbij, diagSeq_def, hIcc, Finset.filter_insert]
  split_ifs with h1 h2
  · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]; omega
  · omega
  · omega
  · rfl

/-- Explicit witness $\alpha = (2, 1) \in \mathcal{P}(3)$ confirming that removing the first row
shifts diagonal indices by one (`diagSeq (eraseFirstRow α) 1 = 1 = diagSeq α 2 - 1`), whereas the
unshifted expression `diagSeq α 1 - 1` vanishes. -/
theorem diagSeq_eraseFirstRow_unshifted_counterexample :
    ∃ α : (3 : ℕ).Partition,
      α.parts.sort (· ≥ ·) = [2, 1] ∧
      diagList α = [1, 2] ∧
      diagList (eraseFirstRow α) = [1] ∧
      diagSeq (eraseFirstRow α) 1 = 1 ∧
      diagSeq α 1 - 1 = 0 ∧
      diagSeq (eraseFirstRow α) 1 ≠ diagSeq α 1 - 1 := by
  have hn : 2 * (2 + 1) / 2 + ∑ k ∈ Finset.Icc 1 2, k * (0 : ℕ) = 3 := by simp
  let α : (3 : ℕ).Partition := upperPartitionFromBlocks 2 (fun _ ↦ 0) hn
  have hsort : α.parts.sort (· ≥ ·) = [2, 1] := by
    rw [sort_parts_upperPartitionFromBlocks]; rfl
  have hd : diagList α = [1, 2] := by
    rw [diagList_upperPartitionFromBlocks, diagFromBlocks_def]
    decide
  have hp1 : partAt α 1 = 2 := by
    rw [partAt_upperPartitionFromBlocks 2 (fun _ ↦ 0) hn le_rfl (by omega)]; simp
  have hdα2 : diagSeq α 2 = 2 := by rw [← getD_diagList α (by omega), hd]; rfl
  refine ⟨α, hsort, hd, ?_, ?_, ?_, ?_⟩
  · have he1 : (eraseFirstRow α).parts = {1} := by
      have huniq : ∀ p : (3 - partAt α 1).Partition, p.parts = {1} := by
        rw [hp1]; exact Nat.Partition.partition_one_parts
      exact huniq (eraseFirstRow α)
    have hd1 : diagSeq (eraseFirstRow α) 1 = 1 := by
      rw [diagSeq_eraseFirstRow α le_rfl, hp1, hdα2]; rfl
    have hlen : diagLength (eraseFirstRow α) = 1 := by
      apply le_antisymm
      · by_contra hgt
        have hpos : 0 < diagSeq (eraseFirstRow α) 2 :=
          (diagSeq_pos_iff_le_diagLength (eraseFirstRow α) (by omega)).mpr (by omega)
        have h0 : diagSeq (eraseFirstRow α) 2 = 0 := by
          apply diagSeq_eq_zero_of_ge
          have hcard : (eraseFirstRow α).parts.card = 1 := by rw [he1]; rfl
          have hp_e1 : partAt (eraseFirstRow α) 1 = 1 := by
            rw [partAt_eraseFirstRow α le_rfl,
              partAt_upperPartitionFromBlocks 2 (fun _ ↦ 0) hn (by omega) le_rfl]; simp
          omega
        omega
      · exact (diagSeq_pos_iff_le_diagLength (eraseFirstRow α) le_rfl).mp (by omega)
    rw [diagList_def, hlen]; simpa using hd1
  · rw [diagSeq_eraseFirstRow α le_rfl, hp1, hdα2]; rfl
  · rw [diagSeq_one α (by omega)]
  · rw [diagSeq_one α (by omega), diagSeq_eraseFirstRow α le_rfl, hp1, hdα2]; decide

/-- If `diagList α = diagFromBlocks q s`, then the largest part `partAt α 1` belongs to
`allowedFirstParts q s`. -/
theorem partAt_one_mem_allowedFirstParts {n q : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    (h : diagList α = diagFromBlocks q s) : partAt α 1 ∈ allowedFirstParts q s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : diagList α = [] := diagList_eq_nil_iff.mpr rfl
    rw [hnil] at h; have hlen := congrArg List.length h.symm
    rw [length_diagFromBlocks, List.length_nil] at hlen; have hq0 : q = 0 := by omega
    subst hq0; have hp0 : partAt α 1 = 0 := partAt_eq_zero_iff.mpr (Or.inr (by simp))
    rw [hp0]; simp [allowedFirstParts]
  · obtain ⟨hq_eq, _⟩ := eq_diagPeak_and_diagTailMult_of_diagList_eq h
    have hq_pos : 0 < q := by rw [hq_eq]; exact diagPeak_pos hn α
    let k := partAt α 1; change k ∈ allowedFirstParts q s
    have hqk_le : q ≤ k := by
      have hdq : diagSeq α q = q := by
        rw [← getD_diagList α hq_pos, h]
        have hu := diagList_upperPartitionFromBlocks q s
          (rfl : q * (q + 1) / 2 + ∑ m ∈ Finset.Icc 1 q, m * s m = _)
        rw [← hu, getD_diagList _ hq_pos, diagSeq_upperPartitionFromBlocks_le q s rfl hq_pos le_rfl]
      have hcard_eq :
          ((Finset.Icc 1 q).filter fun i ↦ q ≤ partAt α i + i - 1).card =
            (Finset.Icc 1 q).card := by rw [← diagSeq_def, hdq, Nat.card_Icc]; omega
      have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
      have h1 : 1 ∈ (Finset.Icc 1 q).filter fun i ↦ q ≤ partAt α i + i - 1 := by
        rw [hfilt, Finset.mem_Icc]; exact ⟨le_rfl, hq_pos⟩
      rw [Finset.mem_filter] at h1; dsimp only [k]; omega
    rcases eq_or_lt_of_le hqk_le with rfl | hqk
    · simp [allowedFirstParts]
    · rw [mem_allowedFirstParts_iff_of_lt s hqk, ← h, getD_diagList α (by omega),
        show (diagList α).getD k 0 = diagSeq α (k + 1) by
          simpa using getD_diagList α (k := k + 1) (by omega)]
      have hdk_pos : 0 < diagSeq α k := by
        rw [diagSeq_def, Finset.card_pos]
        refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
        dsimp only [k]; omega
      have hdk_le_q : diagSeq α k ≤ q := by
        rw [← getD_diagList α (by omega)]
        by_cases hlt : k - 1 < (diagList α).length
        · rw [List.getD_eq_getElem _ _ hlt, hq_eq, diagPeak_def]
          have hmem : (diagList α)[k - 1] ∈ diagList α := List.getElem_mem hlt
          have hxle : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := fun l x hx ↦ by
            induction l with
            | nil => cases hx
            | cons a t ih =>
              rw [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact Nat.le_max_left x _
              · exact (ih hx).trans (Nat.le_max_right a _)
          exact hxle (diagList α) _ hmem
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le q
      have hk1_pos : 1 ≤ k - 1 := by omega
      have he_km1 : diagSeq (eraseFirstRow α) (k - 1) = diagSeq α k - 1 := by
        have hstep := diagSeq_eraseFirstRow α hk1_pos
        rw [show k - 1 + 1 = k by omega] at hstep; rw [hstep]; dsimp only [k]; simp
      have he_k : diagSeq (eraseFirstRow α) k = diagSeq α (k + 1) := by
        have hstep := diagSeq_eraseFirstRow α (k := k) (by omega)
        have hnot : ¬ k + 1 ≤ partAt α 1 := by dsimp only [k]; omega
        rw [hstep]
        simp [hnot]
      have hlt_self : diagSeq (eraseFirstRow α) (k - 1) < k - 1 := by omega
      have hle_next := diagSeq_succ_le_of_lt (eraseFirstRow α) hk1_pos hlt_self
      rw [show k - 1 + 1 = k by omega, he_k, he_km1] at hle_next; omega

/-- Equivalent stratum statement: if `diagList α = diagFromBlocks q s`, then
`α ∈ partitionsWithMaxPart n k` for some `k ∈ allowedFirstParts q s`. -/
theorem exists_mem_partitionsWithMaxPart_of_diagList_eq {n q : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    (h : diagList α = diagFromBlocks q s) :
    ∃ k ∈ allowedFirstParts q s, α ∈ partitionsWithMaxPart n k :=
  ⟨partAt α 1, partAt_one_mem_allowedFirstParts h, mem_partitionsWithMaxPart.mpr rfl⟩

/-- Dual part-count restriction: if `diagList α = diagFromBlocks q s`, then `α.parts.card` belongs
to `allowedFirstParts q s`. -/
theorem card_parts_mem_allowedFirstParts {n q : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    (h : diagList α = diagFromBlocks q s) : α.parts.card ∈ allowedFirstParts q s := by
  rw [← partAt_conjugate_one]
  exact partAt_one_mem_allowedFirstParts (by rw [diagList_conjugate, h])

/-- Equivalent length-stratum statement: if `diagList α = diagFromBlocks q s`, then
`α ∈ partitionsOfLength n k` for some `k ∈ allowedFirstParts q s`. -/
theorem exists_mem_partitionsOfLength_of_diagList_eq {n q : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    (h : diagList α = diagFromBlocks q s) :
    ∃ k ∈ allowedFirstParts q s, α ∈ partitionsOfLength n k :=
  ⟨α.parts.card, card_parts_mem_allowedFirstParts h, mem_partitionsOfLength.mpr rfl⟩

/-- The length stratum `diagClassOfLength n d k` is empty whenever `k ∉ allowedFirstPartsOfDiag d`.
-/
theorem diagClassOfLength_eq_empty_of_notMem {n k : ℕ} {d : List ℕ}
    (hk : k ∉ allowedFirstPartsOfDiag d) : diagClassOfLength n d k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα; rcases mem_diagClassOfLength.mp hα with ⟨rfl, rfl⟩
  rw [allowedFirstPartsOfDiag_diagList] at hk
  exact hk (card_parts_mem_allowedFirstParts (diagList_eq_diagFromBlocks α))

/-- The largest-part stratum `diagClassWithMaxPart n d k` is empty whenever
`k ∉ allowedFirstPartsOfDiag d`. -/
theorem diagClassWithMaxPart_eq_empty_of_notMem {n k : ℕ} {d : List ℕ}
    (hk : k ∉ allowedFirstPartsOfDiag d) : diagClassWithMaxPart n d k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα; rcases mem_diagClassWithMaxPart.mp hα with ⟨rfl, rfl⟩
  rw [allowedFirstPartsOfDiag_diagList] at hk
  exact hk (partAt_one_mem_allowedFirstParts (diagList_eq_diagFromBlocks α))

private theorem nonempty_diagClassOfLength_of_mem_aux {n k q r : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) (hq : seqPeak d = q) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hrk : q + ∑ j ∈ Finset.Icc r q, seqTailMult d j = k) (hsr_pos : 0 < seqTailMult d r) :
    (diagClassOfLength n d k).Nonempty := by
  let s := seqTailMult d
  have hsr_pos' : 0 < s r := hsr_pos
  have hrk' : q + ∑ j ∈ Finset.Icc r q, s j = k := hrk
  have hn_eq : q * (q + 1) / 2 + ∑ m ∈ Finset.Icc 1 q, m * s m = n := by
    have h0 := seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet hd
    rwa [hq] at h0
  let u := upperPartitionOfDiag d hd
  have hu_eq : u = upperPartitionFromBlocks q s hn_eq := by
    apply Nat.Partition.sort_parts_injective
    dsimp only [u]
    rw [upperPartitionOfDiag_def, sort_parts_upperPartitionFromBlocks,
      sort_parts_upperPartitionFromBlocks, hq]
  have hu_diag : diagList u = d := diagList_upperPartitionOfDiag hd
  have hu_card : u.parts.card = q := by rw [hu_eq, card_parts_upperPartitionFromBlocks]
  have hqk : q < k := by
    have hle_sum : s r ≤ ∑ j ∈ Finset.Icc r q, s j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hrq⟩)
    omega
  let a : ℕ → ℕ := fun i ↦
    if i < r then partAt u i else if i < q then partAt u (i + 1) + 1 else 1
  let wl : List ℕ := (List.range k).map fun j ↦ a (j + 1)
  have hwl_pos : ∀ x ∈ wl, 0 < x := by
    intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj; dsimp only [a]; split_ifs with h1 _
    · exact partAt_pos_iff.mpr ⟨by omega, by rw [hu_card]; omega⟩
    · omega
    · omega
  have hu_part : ∀ i, 1 ≤ i → i ≤ q → partAt u i = q - i + 1 + ∑ j ∈ Finset.Icc i q, s j :=
    fun i hi1 hiq ↦ by rw [hu_eq]; exact partAt_upperPartitionFromBlocks q s hn_eq hi1 hiq
  have ha_anti : ∀ i, 1 ≤ i → i < k → a (i + 1) ≤ a i := by
    intro i hi1 hik; dsimp only [a]
    rcases lt_trichotomy (i + 1) r with h1 | h1 | h1
    · have h2 : i < r := by omega
      simp only [h1, h2, ↓reduceIte]; exact partAt_anti u hi1 (by omega)
    · have h2 : i < r := by omega
      have hnr : ¬ i + 1 < r := by omega
      simp only [hnr, h2, ↓reduceIte]
      by_cases hq_lt : i + 1 < q
      · simp only [hq_lt, ↓reduceIte]
        have hur1 := hu_part (r + 1) (by omega) (by omega)
        have hui := hu_part i hi1 (by omega)
        have hsum : ∑ j ∈ Finset.Icc (r + 1) q, s j ≤ ∑ j ∈ Finset.Icc i q, s j :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (by omega))
        rw [show i + 1 + 1 = r + 1 by omega]; omega
      · simp only [hq_lt, ↓reduceIte]
        have hui := hu_part i hi1 (by omega)
        omega
    · have hn2 : ¬ i + 1 < r := by omega
      have hn1 : ¬ i < r := by omega
      simp only [hn2, hn1, ↓reduceIte]
      by_cases hq2 : i + 1 < q
      · have hq1 : i < q := by omega
        simp only [hq2, hq1, ↓reduceIte]
        have hle := partAt_anti u (by omega) (show i + 1 ≤ i + 1 + 1 by omega); omega
      · simp only [hq2, ↓reduceIte]
        split_ifs with hq1
        · have hpu : 1 ≤ partAt u (i + 1) :=
            partAt_pos_iff.mpr ⟨by omega, by rw [hu_card]; omega⟩
          omega
        · exact le_rfl
  have hwl_pw : wl.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := k))
    intro j₁ j₂ hj₁ hj₂ hlt; rw [List.mem_range] at hj₁ hj₂
    have hstep : ∀ d_step, j₁ + 1 + d_step ≤ k → a (j₁ + 1 + d_step) ≤ a (j₁ + 1) := by
      intro d_step hd_le; induction d_step with
      | zero => exact le_rfl
      | succ d_step ih =>
        exact (ha_anti (j₁ + 1 + d_step) (by omega) (by omega)).trans (ih (by omega))
    simpa [show j₁ + 1 + (j₂ - j₁) = j₂ + 1 by omega] using hstep (j₂ - j₁) (by omega)
  have hwl_sum : wl.sum = n := by
    have hsum_wl : wl.sum = ∑ i ∈ Finset.Icc 1 k, a i := by
      have haux : ∀ L : ℕ, ((List.range L).map fun j ↦ a (j + 1)).sum =
          ∑ i ∈ Finset.Icc 1 L, a i := fun L ↦ by
        induction L with
        | zero => simp
        | succ L ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ih, sum_Icc_succ_right' (by omega)]
      exact haux k
    rw [hsum_wl]
    have hsplit1 : Finset.Icc 1 k = Finset.Icc 1 (q - 1) ∪ Finset.Icc q k := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 (q - 1)) (Finset.Icc q k) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
    have hsplit2 : Finset.Icc 1 (q - 1) = Finset.Icc 1 (r - 1) ∪ Finset.Icc r (q - 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Finset.Icc 1 (r - 1)) (Finset.Icc r (q - 1)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
    have hs1 : ∑ i ∈ Finset.Icc 1 (r - 1), a i = ∑ i ∈ Finset.Icc 1 (r - 1), partAt u i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; dsimp only [a]; simp [show i < r by omega]
    have hs2 : ∑ i ∈ Finset.Icc r (q - 1), a i =
        (∑ j ∈ Finset.Icc (r + 1) q, partAt u j) + (q - r) := by
      have hcongr : ∑ i ∈ Finset.Icc r (q - 1), a i =
          ∑ i ∈ Finset.Icc r (q - 1), (partAt u (i + 1) + 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi; dsimp only [a]
        have hnr : ¬ i < r := by omega
        have hlq : i < q := by omega
        simp [hnr, hlq]
      rw [hcongr, Finset.sum_add_distrib]; congr 1
      · refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
        · intro _ _ _ _ heq; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      · simp [Nat.card_Icc]; omega
    have hs3 : ∑ i ∈ Finset.Icc q k, a i = k - q + 1 := by
      have hcongr : ∑ i ∈ Finset.Icc q k, a i = ∑ _i ∈ Finset.Icc q k, 1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi; dsimp only [a]
        have hnr : ¬ i < r := by omega
        have hnq : ¬ i < q := by omega
        simp [hnr, hnq]
      rw [hcongr]; simp [Nat.card_Icc]; omega
    have hur : partAt u r = k - r + 1 := by rw [hu_part r hr1 hrq]; omega
    have htot_u : ∑ j ∈ Finset.Icc 1 q, partAt u j = n := sum_Icc_partAt u q (by rw [hu_card])
    have hu_split1 : Finset.Icc 1 q = Finset.Icc 1 (r - 1) ∪ Finset.Icc r q := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hu_disj1 : Disjoint (Finset.Icc 1 (r - 1)) (Finset.Icc r q) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
    rw [hu_split1, Finset.sum_union hu_disj1, sum_Icc_succ_left' hrq, hur] at htot_u
    rw [hs1, hs2, hs3]; omega
  let γ : n.Partition := ⟨(wl : Multiset ℕ), fun hx ↦ hwl_pos _ (Multiset.mem_coe.mp hx),
    by rw [Multiset.sum_coe, hwl_sum]⟩
  have hγ_sort : γ.parts.sort (· ≥ ·) = wl := by
    change (wl : Multiset ℕ).sort (· ≥ ·) = wl; rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hwl_pw
  have hγ_card : γ.parts.card = k := by change (wl : Multiset ℕ).card = k; simp [wl]
  have hγ_part : ∀ i, 1 ≤ i → i ≤ k → partAt γ i = a i := by
    intro i hi1 hik; rw [partAt_eq_getD_sort γ hi1, hγ_sort]
    have hlt : i - 1 < wl.length := by simp [wl]; omega
    rw [List.getD_eq_getElem _ _ hlt]; simp [wl, Nat.sub_add_cancel hi1]
  have hγ_diag : diagSeq γ = diagSeq u := by
    let V : ℕ → ℕ := fun j ↦ q + ∑ m ∈ Finset.Icc j q, s m
    funext m; rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp
    · rcases le_or_gt m q with hmq | hqm
      · rw [hu_eq, diagSeq_upperPartitionFromBlocks_le q s _ hm1 hmq, diagSeq_def]
        have hfilt : ((Finset.Icc 1 m).filter fun i ↦ m ≤ partAt γ i + i - 1) =
            Finset.Icc 1 m := by
          apply Finset.filter_eq_self.mpr
          intro i hi; rw [Finset.mem_Icc] at hi; rw [hγ_part i hi.1 (by omega)]
          dsimp only [a]
          by_cases h1 : i < r
          · simp only [h1, ↓reduceIte]; rw [hu_part i hi.1 (by omega)]; omega
          · simp only [h1, ↓reduceIte]
            by_cases h2 : i < q
            · simp only [h2, ↓reduceIte]; rw [hu_part (i + 1) (by omega) h2]; omega
            · simp only [h2, ↓reduceIte]; omega
        rw [hfilt, Nat.card_Icc]; omega
      · rw [hu_eq, diagSeq_upperPartitionFromBlocks_gt q s _ hqm, diagSeq_def]
        let Sγ := (Finset.Icc 1 m).filter fun i ↦ m ≤ partAt γ i + i - 1
        let Su := (Finset.Icc 1 q).filter fun j ↦ m ≤ V j
        change Sγ.card = Su.card
        refine Finset.card_bij
          (fun i _ ↦ if i < r then i else if i < q then i + 1 else r) ?_ ?_ ?_
        · intro i hi; simp only [Sγ, Finset.mem_filter, Finset.mem_Icc] at hi
          rcases hi with ⟨⟨hi1, him⟩, hicond⟩
          have hik : i ≤ k := by
            by_contra hgt
            have hp0 : partAt γ i = 0 := partAt_eq_zero_iff.mpr (Or.inr (by rw [hγ_card]; omega))
            omega
          rw [hγ_part i hi1 hik] at hicond; dsimp only [a] at hicond
          simp only [Su, Finset.mem_filter, Finset.mem_Icc]
          by_cases h1 : i < r
          · simp only [h1, ↓reduceIte] at hicond ⊢
            rw [hu_part i hi1 (by omega)] at hicond
            exact ⟨⟨hi1, by omega⟩, by dsimp only [V]; omega⟩
          · simp only [h1, ↓reduceIte] at hicond ⊢
            by_cases h2 : i < q
            · simp only [h2, ↓reduceIte] at hicond ⊢
              rw [hu_part (i + 1) (by omega) h2] at hicond
              exact ⟨⟨by omega, h2⟩, by dsimp only [V]; omega⟩
            · simp only [h2, ↓reduceIte] at hicond ⊢
              exact ⟨⟨hr1, hrq⟩, by dsimp only [V]; omega⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Sγ, Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
          have hik₁ : i₁ ≤ k := by
            by_contra hgt
            have hp0 : partAt γ i₁ = 0 := partAt_eq_zero_iff.mpr (Or.inr (by rw [hγ_card]; omega))
            omega
          have hik₂ : i₂ ≤ k := by
            by_contra hgt
            have hp0 : partAt γ i₂ = 0 := partAt_eq_zero_iff.mpr (Or.inr (by rw [hγ_card]; omega))
            omega
          have hc₁ := hi₁.2; have hc₂ := hi₂.2
          rw [hγ_part i₁ hi₁.1.1 hik₁] at hc₁; rw [hγ_part i₂ hi₂.1.1 hik₂] at hc₂
          dsimp only [a] at hc₁ hc₂; split_ifs at heq hc₁ hc₂ <;> omega
        · intro j hj; simp only [Su, Finset.mem_filter, Finset.mem_Icc] at hj
          rcases hj with ⟨⟨hj1, hjq⟩, hjV⟩
          rcases lt_trichotomy j r with hj_lt | hj_eq | hj_gt
          · refine ⟨j, ?_, by simp [hj_lt]⟩
            simp only [Sγ, Finset.mem_filter, Finset.mem_Icc]; refine ⟨⟨hj1, by omega⟩, ?_⟩
            rw [hγ_part j hj1 (by omega)]; dsimp only [a]; simp only [hj_lt, ↓reduceIte]
            rw [hu_part j hj1 hjq]; dsimp only [V] at hjV; omega
          · refine ⟨m, ?_, ?_⟩
            · simp only [Sγ, Finset.mem_filter, Finset.mem_Icc]
              have hmk : m ≤ k := by dsimp only [V] at hjV; rw [hj_eq] at hjV; omega
              refine ⟨⟨hm1, le_rfl⟩, ?_⟩
              rw [hγ_part m hm1 hmk]; dsimp only [a]
              have hnr : ¬ m < r := by omega
              have hnq : ¬ m < q := by omega
              simp only [hnr, hnq, ↓reduceIte]; omega
            · have hnr : ¬ m < r := by omega
              have hnq : ¬ m < q := by omega
              simp [hnr, hnq, hj_eq]
          · refine ⟨j - 1, ?_, ?_⟩
            · simp only [Sγ, Finset.mem_filter, Finset.mem_Icc]; refine ⟨⟨by omega, by omega⟩, ?_⟩
              rw [hγ_part (j - 1) (by omega) (by omega)]; dsimp only [a]
              have hnr : ¬ j - 1 < r := by omega
              have hltq : j - 1 < q := by omega
              simp only [hnr, hltq, ↓reduceIte, show j - 1 + 1 = j by omega]
              rw [hu_part j hj1 hjq]; dsimp only [V] at hjV; omega
            · have hnr : ¬ j - 1 < r := by omega
              have hltq : j - 1 < q := by omega
              simp [hnr, hltq]; omega
  exact ⟨γ, mem_diagClassOfLength.mpr ⟨(diagList_eq_iff.mpr hγ_diag).trans hu_diag, hγ_card⟩⟩

/-- Converse non-emptiness: for every `d ∈ diagSeqSet n` and every `k ∈ allowedFirstPartsOfDiag d`,
the length stratum `diagClassOfLength n d k` is non-empty. -/
theorem nonempty_diagClassOfLength_of_mem {n k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hk : k ∈ allowedFirstPartsOfDiag d) : (diagClassOfLength n d k).Nonempty := by
  let q := seqPeak d; let s := seqTailMult d
  have hn_eq : q * (q + 1) / 2 + ∑ m ∈ Finset.Icc 1 q, m * s m = n :=
    seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet hd
  let u := upperPartitionOfDiag d hd
  have hu_eq : u = upperPartitionFromBlocks q s hn_eq := upperPartitionOfDiag_def d hd
  have hu_diag : diagList u = d := diagList_upperPartitionOfDiag hd
  have hu_card : u.parts.card = q := by rw [hu_eq, card_parts_upperPartitionFromBlocks]
  rw [allowedFirstPartsOfDiag_def] at hk; change k ∈ allowedFirstParts q s at hk
  rcases eq_or_ne k q with rfl | hkne
  · exact ⟨u, mem_diagClassOfLength.mpr ⟨hu_diag, hu_card⟩⟩
  · let R := (Finset.Icc 1 q).filter fun r ↦ q + ∑ j ∈ Finset.Icc r q, s j = k
    have hR : R.Nonempty := by
      rw [allowedFirstParts_def, Finset.mem_insert, Finset.mem_image] at hk
      rcases hk with rfl | ⟨r, hr, hrk⟩
      · exact absurd rfl hkne
      · exact ⟨r, Finset.mem_filter.mpr ⟨hr, hrk⟩⟩
    have hrR := Finset.max'_mem R hR
    simp only [R, Finset.mem_filter, Finset.mem_Icc] at hrR
    rcases hrR with ⟨⟨hr1, hrq⟩, hrk⟩
    have hmax_le : ∀ r' ∈ R, r' ≤ R.max' hR := fun r' hr' ↦ Finset.le_max' R r' hr'
    have hsr_pos : 0 < s (R.max' hR) := by
      by_contra hsr0; have hsr_eq : s (R.max' hR) = 0 := by omega
      rcases eq_or_lt_of_le hrq with hreq | hr_lt
      · rw [hreq] at hrk hsr_eq; simp only [Finset.Icc_self, Finset.sum_singleton] at hrk
        exact hkne (by omega)
      · have hr1_mem : R.max' hR + 1 ∈ R := by
          simp only [R, Finset.mem_filter, Finset.mem_Icc]; refine ⟨⟨by omega, hr_lt⟩, ?_⟩
          rw [sum_Icc_succ_left' (le_of_lt hr_lt), hsr_eq, zero_add] at hrk; exact hrk
        have hle := hmax_le (R.max' hR + 1) hr1_mem; omega
    exact nonempty_diagClassOfLength_of_mem_aux hd rfl hr1 hrq hrk hsr_pos

/-- Converse non-emptiness for largest-part strata: for every `d ∈ diagSeqSet n` and every
`k ∈ allowedFirstPartsOfDiag d`, `diagClassWithMaxPart n d k` is non-empty. -/
theorem nonempty_diagClassWithMaxPart_of_mem {n k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hk : k ∈ allowedFirstPartsOfDiag d) : (diagClassWithMaxPart n d k).Nonempty := by
  rcases nonempty_diagClassOfLength_of_mem hd hk with ⟨α, hα⟩
  exact ⟨(diagClassOfLengthEquivWithMaxPart n d k ⟨α, hα⟩).1,
    (diagClassOfLengthEquivWithMaxPart n d k ⟨α, hα⟩).2⟩

/-- Exact characterization of non-empty length strata: for `d ∈ diagSeqSet n`,
`(diagClassOfLength n d k).Nonempty ↔ k ∈ allowedFirstPartsOfDiag d`. -/
theorem nonempty_diagClassOfLength_iff {n k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    (diagClassOfLength n d k).Nonempty ↔ k ∈ allowedFirstPartsOfDiag d := by
  constructor
  · intro hne; by_contra hnot
    rw [diagClassOfLength_eq_empty_of_notMem hnot] at hne; exact Finset.not_nonempty_empty hne
  · exact nonempty_diagClassOfLength_of_mem hd

/-- Exact characterization of non-empty largest-part strata: for `d ∈ diagSeqSet n`,
`(diagClassWithMaxPart n d k).Nonempty ↔ k ∈ allowedFirstPartsOfDiag d`. -/
theorem nonempty_diagClassWithMaxPart_iff {n k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    (diagClassWithMaxPart n d k).Nonempty ↔ k ∈ allowedFirstPartsOfDiag d := by
  constructor
  · intro hne; by_contra hnot
    rw [diagClassWithMaxPart_eq_empty_of_notMem hnot] at hne; exact Finset.not_nonempty_empty hne
  · exact nonempty_diagClassWithMaxPart_of_mem hd

/-! ### First-column peeling bijection and stratum cardinality recurrence -/

private theorem sum_map_sub_one_add_card {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, ← ih ht]
    omega

private theorem sum_map_sub_one_parts {n : ℕ} (α : n.Partition) :
    (α.parts.map (· - 1)).sum = n - α.parts.card := by
  have hadd := sum_map_sub_one_add_card (s := α.parts) fun _ hx ↦ α.parts_pos hx
  rw [α.parts_sum] at hadd; omega

private theorem card_parts_le_self {n : ℕ} (α : n.Partition) : α.parts.card ≤ n := by
  have hadd := sum_map_sub_one_add_card (s := α.parts) fun _ hx ↦ α.parts_pos hx
  rw [α.parts_sum] at hadd; omega

/-- Removing the first column of the Young diagram of a partition `α` with `α.parts.card = k`
(subtracting `1` from each part and dropping zeros), yielding a partition of `n - k`. -/
def peelFirstColOfLength {n k : ℕ} (α : n.Partition) (hk : α.parts.card = k) :
    (n - k).Partition :=
  Nat.Partition.ofSums (n - k) (α.parts.map (· - 1)) (by rw [sum_map_sub_one_parts, hk])

/-- Removing the first column of the Young diagram of `α : n.Partition`, yielding a partition of
`n - α.parts.card`. -/
def peelFirstCol {n : ℕ} (α : n.Partition) : (n - α.parts.card).Partition :=
  peelFirstColOfLength α rfl

/-- Unfolding lemma for `peelFirstCol`. -/
theorem peelFirstCol_def {n : ℕ} (α : n.Partition) :
    peelFirstCol α = peelFirstColOfLength α rfl := by
  rfl

/-- `peelFirstColOfLength α hk` has at most `k` parts. -/
theorem card_parts_peelFirstColOfLength_le {n k : ℕ} (α : n.Partition) (hk : α.parts.card = k) :
    (peelFirstColOfLength α hk).parts.card ≤ k := by
  calc
    (peelFirstColOfLength α hk).parts.card
        = ((α.parts.map (· - 1)).filter (· ≠ 0)).card := rfl
    _ ≤ (α.parts.map (· - 1)).card := Multiset.card_le_card (Multiset.filter_le _ _)
    _ = k := by rw [Multiset.card_map, hk]

private theorem getD_filter_ne_zero_of_pairwise_ge {u : List ℕ} (hpw : u.Pairwise (· ≥ ·)) :
    ∀ j : ℕ, (u.filter (· ≠ 0)).getD j 0 = u.getD j 0 := by
  induction u with
  | nil => intro _; rfl
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw; intro j
    rcases eq_or_ne a 0 with rfl | hne
    · have ht0 : ∀ x ∈ t, x = 0 := fun x hx ↦ Nat.le_zero.mp (hpw.1 x hx)
      have hfilt : (0 :: t).filter (· ≠ 0) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_cons] at hx
        rcases hx with rfl | hx <;> [simp; simp [ht0 x hx]]
      rw [hfilt, List.getD_nil]
      cases j with
      | zero => rfl
      | succ j =>
        rw [List.getD_cons_succ]
        by_cases hlt : j < t.length
        · rw [List.getD_eq_getElem _ _ hlt, ht0 t[j] (List.getElem_mem hlt)]
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    · have hfilt : (a :: t).filter (· ≠ 0) = a :: t.filter (· ≠ 0) := by simp [hne]
      rw [hfilt]
      cases j with
      | zero => rfl
      | succ j => rw [List.getD_cons_succ, List.getD_cons_succ, ih hpw.2 j]

/-- Each 1-indexed part of `peelFirstColOfLength α hk` equals `partAt α i - 1`. -/
@[simp, grind =]
theorem partAt_peelFirstColOfLength {n k : ℕ} (α : n.Partition) (hk : α.parts.card = k) (i : ℕ) :
    partAt (peelFirstColOfLength α hk) i = partAt α i - 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simp
  · let l := α.parts.sort (· ≥ ·)
    have hpw_l : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort α.parts (· ≥ ·)
    let u := l.map (· - 1)
    have hpw_u : u.Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]; exact hpw_l.imp fun hle ↦ Nat.sub_le_sub_right hle 1
    have hparts : (peelFirstColOfLength α hk).parts = ((u.filter (· ≠ 0)) : Multiset ℕ) := by
      change ((α.parts.map (· - 1)).filter (· ≠ 0)) = ((u.filter (· ≠ 0)) : Multiset ℕ)
      rw [← Multiset.sort_eq α.parts (· ≥ ·)]
      change (((l : Multiset ℕ).map (· - 1)).filter (· ≠ 0)) = _
      rw [Multiset.map_coe, Multiset.filter_coe]
    have hsort : (peelFirstColOfLength α hk).parts.sort (· ≥ ·) = u.filter (· ≠ 0) := by
      rw [hparts, Multiset.coe_sort]; exact List.mergeSort_eq_self _ (hpw_u.filter _)
    rw [partAt_eq_getD_sort _ hi1, hsort, getD_filter_ne_zero_of_pairwise_ge hpw_u,
      partAt_eq_getD_sort α hi1]
    change (l.map (· - 1)).getD (i - 1) 0 = l.getD (i - 1) 0 - 1
    by_cases hlt : i - 1 < l.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getD_eq_getElem _ _ hlt,
        List.getElem_map]
    · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hlt),
        List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]

@[simp, grind =]
theorem partAt_peelFirstCol {n : ℕ} (α : n.Partition) (i : ℕ) :
    partAt (peelFirstCol α) i = partAt α i - 1 :=
  partAt_peelFirstColOfLength α rfl i

/-- Diagonal-sequence recurrence under removing the first column of `α` (`α.parts.card = k`):
for `1 ≤ m`, `diagSeq (peelFirstColOfLength α hk) m` equals `diagSeq α (m + 1) - 1` when
`m + 1 ≤ k`, and `diagSeq α (m + 1)` otherwise. -/
theorem diagSeq_peelFirstColOfLength {n k : ℕ} (α : n.Partition) (hk : α.parts.card = k) {m : ℕ}
    (hm : 1 ≤ m) :
    diagSeq (peelFirstColOfLength α hk) m =
      if m + 1 ≤ k then diagSeq α (m + 1) - 1 else diagSeq α (m + 1) := by
  have hfilt_eq :
      ((Finset.Icc 1 m).filter fun i ↦ m ≤ partAt (peelFirstColOfLength α hk) i + i - 1) =
        (Finset.Icc 1 m).filter fun i ↦ m + 1 ≤ partAt α i + i - 1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, partAt_peelFirstColOfLength]
    constructor
    · rintro ⟨⟨hi1, him⟩, hcond⟩; have hpos : 0 < partAt α i := by omega
      exact ⟨⟨hi1, him⟩, by omega⟩
    · rintro ⟨⟨hi1, him⟩, hcond⟩; have hpos : 0 < partAt α i := by omega
      exact ⟨⟨hi1, him⟩, by omega⟩
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
  rw [diagSeq_def, hfilt_eq, diagSeq_def, hIcc, Finset.filter_insert]
  have hcond_m1 : (m + 1 ≤ partAt α (m + 1) + (m + 1) - 1) ↔ m + 1 ≤ k := by
    rw [← hk]; have hp := partAt_pos_iff (α := α) (i := m + 1); omega
  by_cases hmk : m + 1 ≤ k
  · have hm_cond : m + 1 ≤ partAt α (m + 1) + (m + 1) - 1 := hcond_m1.mpr hmk
    simp only [hm_cond, hmk, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_filter.mp h).1)]
    omega
  · have hm_cond : ¬ (m + 1 ≤ partAt α (m + 1) + (m + 1) - 1) := fun h ↦ hmk (hcond_m1.mp h)
    simp only [hm_cond, hmk, ↓reduceIte]

/-- Diagonal-sequence recurrence for `peelFirstCol α`. -/
theorem diagSeq_peelFirstCol {n : ℕ} (α : n.Partition) {m : ℕ} (hm : 1 ≤ m) :
    diagSeq (peelFirstCol α) m =
      if m + 1 ≤ α.parts.card then diagSeq α (m + 1) - 1 else diagSeq α (m + 1) :=
  diagSeq_peelFirstColOfLength α rfl hm

private def unpeelPartsList (k : ℕ) {m : ℕ} (β : m.Partition) : List ℕ :=
  (List.range k).map fun j ↦ partAt β (j + 1) + 1

private theorem pairwise_ge_unpeelPartsList (k : ℕ) {m : ℕ} (β : m.Partition) :
    (unpeelPartsList k β).Pairwise (· ≥ ·) := by
  rw [unpeelPartsList, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := k))
  intro _ _ _ _ hlt; exact Nat.add_le_add_right (partAt_anti β (by omega) (by omega)) 1

private theorem sum_unpeelPartsList {n k : ℕ} (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : β.parts.card ≤ k) : (unpeelPartsList k β).sum = n := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · have h0 : β.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := β.parts_sum; rw [h0, Multiset.sum_zero, Nat.sub_zero] at hsum
    simpa [unpeelPartsList] using hsum
  · have haux : ∀ L : ℕ, ((List.range L).map fun j ↦ partAt β (j + 1) + 1).sum =
        (∑ i ∈ Finset.Icc 1 L, partAt β i) + L := fun L ↦ by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ih, sum_Icc_succ_right' (by omega)]; omega
    rw [unpeelPartsList, haux k, sum_Icc_partAt β k hβ]; omega

/-- Adding a column of height `k` to a partition `β : (n - k).Partition` with `β.parts.card ≤ k`
(incrementing each of the first `k` padded parts by `1`), yielding a partition of `n` with `k`
parts. -/
def unpeelFirstCol {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : β.parts.card ≤ k) : n.Partition where
  parts := (unpeelPartsList k β : Multiset ℕ)
  parts_pos hx := by rcases List.mem_map.mp (Multiset.mem_coe.mp hx) with ⟨_, _, rfl⟩; omega
  parts_sum := by rw [Multiset.sum_coe, sum_unpeelPartsList hkn β hβ]

private theorem sort_parts_unpeelFirstCol {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : β.parts.card ≤ k) :
    (unpeelFirstCol k hkn β hβ).parts.sort (· ≥ ·) = unpeelPartsList k β := by
  change (unpeelPartsList k β : Multiset ℕ).sort (· ≥ ·) = unpeelPartsList k β
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ (pairwise_ge_unpeelPartsList k β)

@[simp, grind =]
theorem card_parts_unpeelFirstCol {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : β.parts.card ≤ k) : (unpeelFirstCol k hkn β hβ).parts.card = k := by
  change (unpeelPartsList k β : Multiset ℕ).card = k; simp [unpeelPartsList]

/-- Formula for `partAt (unpeelFirstCol k hkn β hβ) i` on `1 ≤ i ≤ k`. -/
theorem partAt_unpeelFirstCol {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : β.parts.card ≤ k) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    partAt (unpeelFirstCol k hkn β hβ) i = partAt β i + 1 := by
  rw [partAt_eq_getD_sort _ hi1, sort_parts_unpeelFirstCol]
  have hlt : i - 1 < (unpeelPartsList k β).length := by simp [unpeelPartsList]; omega
  rw [List.getD_eq_getElem _ _ hlt]; simp [unpeelPartsList, Nat.sub_add_cancel hi1]

/-- Beyond `k`, `partAt (unpeelFirstCol k hkn β hβ) i` vanishes. -/
theorem partAt_unpeelFirstCol_of_gt {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : β.parts.card ≤ k) {i : ℕ} (hik : k < i) :
    partAt (unpeelFirstCol k hkn β hβ) i = 0 :=
  partAt_eq_zero_iff.mpr (Or.inr (by rw [card_parts_unpeelFirstCol]; exact hik))

/-- `unpeelFirstCol` is a left inverse to `peelFirstColOfLength`. -/
@[simp]
theorem unpeelFirstCol_peelFirstColOfLength {n k : ℕ} (α : n.Partition) (hk : α.parts.card = k)
    (hkn : k ≤ n) :
    unpeelFirstCol k hkn (peelFirstColOfLength α hk) (card_parts_peelFirstColOfLength_le α hk) =
      α := by
  apply partAt_ext; intro i hi1
  rcases le_or_gt i k with hik | hgt
  · rw [partAt_unpeelFirstCol _ _ _ _ hi1 hik, partAt_peelFirstColOfLength]
    have hpos : 0 < partAt α i := partAt_pos_iff.mpr ⟨hi1, by omega⟩; omega
  · rw [partAt_unpeelFirstCol_of_gt _ _ _ _ hgt, partAt_eq_zero_iff.mpr (Or.inr (by omega))]

/-- `peelFirstColOfLength` is a right inverse to `unpeelFirstCol`. -/
@[simp]
theorem peelFirstColOfLength_unpeelFirstCol {n : ℕ} (k : ℕ) (hkn : k ≤ n) (β : (n - k).Partition)
    (hβ : β.parts.card ≤ k) :
    peelFirstColOfLength (unpeelFirstCol k hkn β hβ)
      (card_parts_unpeelFirstCol k hkn β hβ) = β := by
  apply partAt_ext; intro i hi1; rw [partAt_peelFirstColOfLength]
  rcases le_or_gt i k with hik | hgt
  · rw [partAt_unpeelFirstCol _ _ _ _ hi1 hik]; omega
  · rw [partAt_unpeelFirstCol_of_gt _ _ _ _ hgt, partAt_eq_zero_iff.mpr (Or.inr (by omega))]

/-- First-column peeling bijection between `partitionsOfLength n k` (`k ≤ n`) and partitions of
`n - k` with at most `k` parts. -/
def partitionsOfLengthPeelEquiv (n k : ℕ) (hkn : k ≤ n) :
    partitionsOfLength n k ≃ {β : (n - k).Partition // β.parts.card ≤ k} where
  toFun α := ⟨peelFirstColOfLength α.1 (mem_partitionsOfLength.mp α.2),
    card_parts_peelFirstColOfLength_le α.1 (mem_partitionsOfLength.mp α.2)⟩
  invFun β := ⟨unpeelFirstCol k hkn β.1 β.2,
    mem_partitionsOfLength.mpr (card_parts_unpeelFirstCol k hkn β.1 β.2)⟩
  left_inv α := Subtype.ext (unpeelFirstCol_peelFirstColOfLength α.1
    (mem_partitionsOfLength.mp α.2) hkn)
  right_inv β := Subtype.ext (peelFirstColOfLength_unpeelFirstCol k hkn β.1 β.2)

/-- The trimmed diagonal list $d' = (d_2 - 1, \dots, d_k - 1, d_{k+1}, \dots, d_L)$ (with trailing
zeros removed) obtained after peeling a first column of height `k` from diagonal sequence `d`. -/
def peelFirstColDiag (k : ℕ) (d : List ℕ) : List ℕ :=
  ((List.range (d.length - 1)).map fun j ↦
    if j + 2 ≤ k then d.getD (j + 1) 0 - 1 else d.getD (j + 1) 0).takeWhile
    (fun x ↦ decide (0 < x))

/-- Unfolding lemma for `peelFirstColDiag`. -/
theorem peelFirstColDiag_def (k : ℕ) (d : List ℕ) :
    peelFirstColDiag k d =
      ((List.range (d.length - 1)).map fun j ↦
        if j + 2 ≤ k then d.getD (j + 1) 0 - 1 else d.getD (j + 1) 0).takeWhile
        (fun x ↦ decide (0 < x)) := by
  rfl

private theorem takeWhile_pos_map_range {L M : ℕ} {f : ℕ → ℕ} (hLM : L ≤ M)
    (hiff : ∀ j < M, 0 < f j ↔ j < L) :
    ((List.range M).map f).takeWhile (fun x ↦ decide (0 < x)) = (List.range L).map f := by
  have hsplit : List.range M = List.range L ++ (List.range (M - L)).map (L + ·) := by
    have hadd := @List.range_add L (M - L); rwa [Nat.add_sub_of_le hLM] at hadd
  rw [hsplit, List.map_append, List.takeWhile_append_of_pos]
  · simp only [List.append_right_eq_self]
    rcases Nat.eq_zero_or_pos (M - L) with h0 | hpos
    · simp [h0]
    · rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨t, ht⟩
      rw [ht, List.range_succ_eq_map]; simp only [List.map_cons, Nat.add_zero]
      have hneg : ¬ 0 < f L := by rw [hiff L (by omega)]; omega
      exact List.takeWhile_cons_of_neg (by simpa using hneg)
  · intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj; simpa using (hiff j (hj.trans_le hLM)).mpr hj

/-- Trimmed diagonal list of `peelFirstColOfLength α hk`. -/
theorem diagList_peelFirstColOfLength {n k : ℕ} (α : n.Partition) (hk : α.parts.card = k) :
    diagList (peelFirstColOfLength α hk) = peelFirstColDiag k (diagList α) := by
  let β := peelFirstColOfLength α hk
  change diagList β = peelFirstColDiag k (diagList α)
  have hLM : diagLength β ≤ (diagList α).length - 1 := by
    rw [length_diagList]
    rcases Nat.eq_zero_or_pos (diagLength β) with h0 | hpos_L
    · rw [h0]; exact Nat.zero_le _
    · have hβ_ne : n - k ≠ 0 := by
        intro h0
        have hnil : diagList β = [] := diagList_eq_nil_iff.mpr h0
        have hlen := congrArg List.length hnil
        rw [length_diagList, List.length_nil] at hlen
        omega
      have hk_le : k ≤ n := by rw [← hk]; exact card_parts_le_self α
      have hn_pos : 0 < n := by omega
      have hα_pos : 1 ≤ diagLength α :=
        (diagSeq_pos_iff_le_diagLength α le_rfl).mp
          (by rw [diagSeq_one α hn_pos]; exact Nat.zero_lt_one)
      by_contra hgt
      have hpos : 0 < diagSeq β (diagLength α) :=
        (diagSeq_pos_iff_le_diagLength β hα_pos).mpr (by omega)
      rw [diagSeq_peelFirstColOfLength α hk hα_pos] at hpos
      have h0 : diagSeq α (diagLength α + 1) = 0 := by
        have hnp : ¬ 0 < diagSeq α (diagLength α + 1) := by
          rw [diagSeq_pos_iff_le_diagLength α (by omega)]; omega
        omega
      rw [h0] at hpos; split_ifs at hpos <;> omega
  have hmap :
      ((List.range ((diagList α).length - 1)).map fun j ↦
        if j + 2 ≤ k then (diagList α).getD (j + 1) 0 - 1 else (diagList α).getD (j + 1) 0) =
        (List.range ((diagList α).length - 1)).map fun j ↦ diagSeq β (j + 1) := by
    apply List.map_congr_left; intro j _
    have hget : (diagList α).getD (j + 1) 0 = diagSeq α (j + 2) := by
      simpa using getD_diagList α (k := j + 2) (by omega)
    rw [hget, diagSeq_peelFirstColOfLength α hk (by omega)]
  rw [peelFirstColDiag_def, hmap, takeWhile_pos_map_range hLM, diagList_def]
  intro j _; rw [diagSeq_pos_iff_le_diagLength β (by omega)]; omega

@[simp, grind =]
theorem diagList_peelFirstCol {n : ℕ} (α : n.Partition) :
    diagList (peelFirstCol α) = peelFirstColDiag α.parts.card (diagList α) :=
  diagList_peelFirstColOfLength α rfl

/-- When `diagClassOfLength n d k` is non-empty, `diagList β = peelFirstColDiag k d` is equivalent
to the pointwise diagonal recurrence for `β : (n - k).Partition`. -/
theorem diagList_eq_peelFirstColDiag_iff {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) {β : (n - k).Partition} :
    diagList β = peelFirstColDiag k d ↔
      ∀ m ≥ 1, diagSeq β m = if m + 1 ≤ k then d.getD m 0 - 1 else d.getD m 0 := by
  rcases hne with ⟨α₀, hα₀⟩; rcases mem_diagClassOfLength.mp hα₀ with ⟨rfl, hk₀⟩
  rw [← diagList_peelFirstColOfLength α₀ hk₀, diagList_eq_iff]
  constructor
  · intro h m hm; rw [h, diagSeq_peelFirstColOfLength α₀ hk₀ hm]
    have hget : (diagList α₀).getD m 0 = diagSeq α₀ (m + 1) := by
      simpa using getD_diagList α₀ (k := m + 1) (by omega)
    rw [hget]
  · intro hall; funext m; rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [hall m hm, diagSeq_peelFirstColOfLength α₀ hk₀ hm]
      have hget : (diagList α₀).getD m 0 = diagSeq α₀ (m + 1) := by
        simpa using getD_diagList α₀ (k := m + 1) (by omega)
      rw [hget]

/-- First-column peeling equivalence on a non-empty length stratum `diagClassOfLength n d k`,
identifying $[d]_k$ with partitions `β` of `n - k` having `≤ k` parts and peeled diagonal
sequence. -/
def peelFirstColEquiv {n k : ℕ} {d : List ℕ} (hne : (diagClassOfLength n d k).Nonempty) :
    diagClassOfLength n d k ≃
      {β : (n - k).Partition //
        β.parts.card ≤ k ∧
          ∀ m ≥ 1, diagSeq β m = if m + 1 ≤ k then d.getD m 0 - 1 else d.getD m 0} where
  toFun α := by
    rcases mem_diagClassOfLength.mp α.2 with ⟨hd, hk⟩
    refine ⟨peelFirstColOfLength α.1 hk, card_parts_peelFirstColOfLength_le α.1 hk, ?_⟩
    exact (diagList_eq_peelFirstColDiag_iff hne).mp (by rw [diagList_peelFirstColOfLength, hd])
  invFun β := by
    have hkn : k ≤ n := by
      rcases hne with ⟨α₀, hα₀⟩; rw [← (mem_diagClassOfLength.mp hα₀).2]
      exact card_parts_le_self α₀
    let α := unpeelFirstCol k hkn β.1 β.2.1
    refine ⟨α, mem_diagClassOfLength.mpr ⟨?_, card_parts_unpeelFirstCol k hkn β.1 β.2.1⟩⟩
    rcases hne with ⟨α₀, hα₀⟩; rcases mem_diagClassOfLength.mp hα₀ with ⟨hd₀, hk₀⟩
    rw [← hd₀]; apply diagList_eq_iff.mpr; funext r
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr1) with h1 | _
      · rw [← h1]; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · rw [diagSeq_one α hn_pos, diagSeq_one α₀ hn_pos]
      · let m := r - 1; have hm1 : 1 ≤ m := by omega
        have hrm : r = m + 1 := by omega
        rw [hrm]
        have hpeel_α := diagSeq_peelFirstColOfLength α
          (card_parts_unpeelFirstCol k hkn β.1 β.2.1) hm1
        rw [peelFirstColOfLength_unpeelFirstCol] at hpeel_α
        have hβm := β.2.2 m hm1
        have hget : d.getD m 0 = diagSeq α₀ (m + 1) := by
          rw [← hd₀]; simpa using getD_diagList α₀ (k := m + 1) (by omega)
        rw [hget] at hβm; rw [hβm] at hpeel_α
        split_ifs at hpeel_α with hmk
        · have hp_α : 0 < diagSeq α (m + 1) := by
            rw [diagSeq_def, Finset.card_pos]
            refine ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
            have hpos : 0 < partAt α (m + 1) := partAt_pos_iff.mpr ⟨by omega,
              by rw [card_parts_unpeelFirstCol]; exact hmk⟩
            omega
          have hp_α₀ : 0 < diagSeq α₀ (m + 1) := by
            rw [diagSeq_def, Finset.card_pos]
            refine ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
            have hpos : 0 < partAt α₀ (m + 1) := partAt_pos_iff.mpr ⟨by omega, by omega⟩; omega
          omega
        · exact hpeel_α.symm
  left_inv α := by
    have hkn : k ≤ n := by
      rw [← (mem_diagClassOfLength.mp α.2).2]; exact card_parts_le_self α.1
    exact Subtype.ext (unpeelFirstCol_peelFirstColOfLength α.1 (mem_diagClassOfLength.mp α.2).2 hkn)
  right_inv β := by
    have hkn : k ≤ n := by
      rcases hne with ⟨α₀, hα₀⟩; rw [← (mem_diagClassOfLength.mp hα₀).2]
      exact card_parts_le_self α₀
    exact Subtype.ext (peelFirstColOfLength_unpeelFirstCol k hkn β.1 β.2.1)

/-- Stratum cardinality sum over `0 ≤ l ≤ k` obtained by peeling the first column from a non-empty
stratum `diagClassOfLength n d k`. -/
theorem card_diagClassOfLength_eq_sum_range {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) :
    #(diagClassOfLength n d k) =
      ∑ l ∈ Finset.range (k + 1), #(diagClassOfLength (n - k) (peelFirstColDiag k d) l) := by
  let S : Finset (n - k).Partition :=
    Finset.univ.filter fun β ↦ β.parts.card ≤ k ∧ diagList β = peelFirstColDiag k d
  have hcard_S : #(diagClassOfLength n d k) = #S := by
    rw [← Fintype.card_coe (diagClassOfLength n d k), ← Fintype.card_coe S]
    refine Fintype.card_congr ((peelFirstColEquiv hne).trans ?_)
    refine Equiv.subtypeEquivRight fun β ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      diagList_eq_peelFirstColDiag_iff hne]
  have hbiUnion :
      S = (Finset.range (k + 1)).biUnion
        fun l ↦ diagClassOfLength (n - k) (peelFirstColDiag k d) l := by
    ext β; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, mem_diagClassOfLength]
    constructor
    · rintro ⟨hle, hd⟩; exact ⟨β.parts.card, by omega, hd, rfl⟩
    · rintro ⟨l, hl, hd, rfl⟩; exact ⟨by omega, hd⟩
  have hdisj :
      ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun l ↦ diagClassOfLength (n - k) (peelFirstColDiag k d) l) := by
    intro l₁ _ l₂ _ hne_l; rw [Function.onFun, Finset.disjoint_left]
    intro β h₁ h₂; rw [mem_diagClassOfLength] at h₁ h₂
    exact hne_l (h₁.2.symm.trans h₂.2)
  rw [hcard_S, hbiUnion, Finset.card_biUnion hdisj]

/-- Sharp stratum cardinality recurrence: for any non-empty `diagClassOfLength n d k`,
`#(diagClassOfLength n d k) = ∑ l ∈ Finset.Icc (seqPeak d - 1) k, #(diagClassOfLength (n - k) d' l)`
where `d' = peelFirstColDiag k d`. -/
theorem card_diagClassOfLength_eq_sum_Icc {n k : ℕ} {d : List ℕ}
    (hne : (diagClassOfLength n d k).Nonempty) :
    #(diagClassOfLength n d k) =
      ∑ l ∈ Finset.Icc (seqPeak d - 1) k,
        #(diagClassOfLength (n - k) (peelFirstColDiag k d) l) := by
  rw [card_diagClassOfLength_eq_sum_range hne]; symm; refine Finset.sum_subset ?_ ?_
  · intro l hl; rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)
  · intro l hl hnot; rw [Finset.mem_range] at hl; rw [Finset.mem_Icc] at hnot
    have hlt : l < seqPeak d - 1 := by omega
    rcases hne with ⟨α₀, hα₀⟩; rcases mem_diagClassOfLength.mp hα₀ with ⟨rfl, hk₀⟩
    rw [seqPeak_diagList] at hlt; have hq_ge : 2 ≤ diagPeak α₀ := by omega
    let β₀ := peelFirstColOfLength α₀ hk₀
    have hd'_eq : peelFirstColDiag k (diagList α₀) = diagList β₀ :=
      (diagList_peelFirstColOfLength α₀ hk₀).symm
    have hqk : diagPeak α₀ ≤ k := by
      rw [← hk₀]; exact le_of_mem_allowedFirstParts
        (card_parts_mem_allowedFirstParts (diagList_eq_diagFromBlocks α₀))
    have hdq : diagSeq α₀ (diagPeak α₀) = diagPeak α₀ := by
      have hu := diagList_upperPartition α₀
      rw [← getD_diagList α₀ (by omega), ← hu, getD_diagList _ (by omega), upperPartition_def,
        diagSeq_upperPartitionFromBlocks_le _ _ _ (by omega) le_rfl]
    have hd'_qm1 : diagSeq β₀ (diagPeak α₀ - 1) = diagPeak α₀ - 1 := by
      rw [diagSeq_peelFirstColOfLength α₀ hk₀ (by omega),
        show diagPeak α₀ - 1 + 1 = diagPeak α₀ by omega]
      simp [hqk, hdq]
    have hpeak_β : diagPeak α₀ - 1 ≤ diagPeak β₀ := by
      have hL : diagPeak α₀ - 1 ≤ diagLength β₀ :=
        (diagSeq_pos_iff_le_diagLength β₀ (by omega)).mp (by omega)
      have hmem : diagPeak α₀ - 1 ∈ diagList β₀ := by
        rw [diagList_def, List.mem_map]
        exact ⟨diagPeak α₀ - 2, List.mem_range.mpr (by omega),
          by simpa [show diagPeak α₀ - 2 + 1 = diagPeak α₀ - 1 by omega] using hd'_qm1⟩
      have hxle : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := fun l x hx ↦ by
        induction l with
        | nil => cases hx
        | cons a t ih =>
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Nat.le_max_left x _
          · exact (ih hx).trans (Nat.le_max_right a _)
      have h1 := hxle (diagList β₀) _ hmem
      rwa [← seqPeak_def, seqPeak_diagList] at h1
    have hl_not : l ∉ allowedFirstPartsOfDiag (peelFirstColDiag k (diagList α₀)) := by
      rw [hd'_eq, allowedFirstPartsOfDiag_diagList]; intro hmem
      have hle := le_of_mem_allowedFirstParts hmem; omega
    rw [diagClassOfLength_eq_empty_of_notMem hl_not, Finset.card_empty]

/-! ### Sum of squares of parts and diagonal inner-product formula -/

/-- The sum of the squares of the parts $s(\alpha) = \sum_{i=1}^t \alpha_i^2$ of a partition `α`. -/
def sumSqParts {n : ℕ} (α : n.Partition) : ℕ :=
  (α.parts.map (· ^ 2)).sum

/-- Unfolding lemma for `sumSqParts`. -/
theorem sumSqParts_def {n : ℕ} (α : n.Partition) :
    sumSqParts α = (α.parts.map (· ^ 2)).sum := by
  rfl

@[simp, grind =]
theorem sumSqParts_zero (α : (0 : ℕ).Partition) : sumSqParts α = 0 := by
  simp [sumSqParts]

/-- Expression of `sumSqParts α` over 1-indexed parts `1 ≤ i ≤ α.parts.card`. -/
theorem sumSqParts_eq_sum_partAt {n : ℕ} (α : n.Partition) :
    sumSqParts α = ∑ i ∈ Finset.Icc 1 α.parts.card, (partAt α i) ^ 2 := by
  let l := α.parts.sort (· ≥ ·)
  have hl_sum : sumSqParts α = (l.map (· ^ 2)).sum := by
    rw [sumSqParts_def, ← Multiset.sort_eq α.parts (· ≥ ·)]
    change (((l : Multiset ℕ).map (· ^ 2)).sum) = _
    rw [Multiset.map_coe, Multiset.sum_coe]
  have haux : ∀ u : List ℕ, (u.map (· ^ 2)).sum =
      ∑ i ∈ Finset.Icc 1 u.length, (u.getD (i - 1) 0) ^ 2 := by
    intro u; induction u using List.reverseRecOn with
    | nil => simp
    | append_singleton u a ih =>
      rw [List.map_append, List.sum_append, List.length_append, List.length_singleton,
        sum_Icc_succ_right' (by omega), ih]
      simp only [List.map_singleton, List.sum_singleton]; congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
      · rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel,
          Nat.sub_self, List.getD_cons_zero]
  rw [hl_sum, haux l, Multiset.length_sort]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  rw [partAt_eq_getD_sort α hi.1]

private theorem sum_range_two_mul_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 * j + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_cells_two_mul_snd_add_one {n : ℕ} (α : n.Partition) :
    ∑ c ∈ (YoungDiagram.ofPartition α).cells, (2 * c.2 + 1) = sumSqParts α := by
  let D := YoungDiagram.ofPartition α
  have hmaps : ∀ c ∈ D.cells, c.1 ∈ Finset.range (D.colLen 0) := fun c hc ↦
    Finset.mem_range.mpr (D.lt_colLen_zero_of_mem hc)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ i ∈ Finset.range (D.colLen 0),
      ∑ c ∈ D.cells.filter (fun c ↦ c.1 = i), (2 * c.2 + 1) = (D.rowLen i) ^ 2 := by
    intro i _
    have hrow : D.cells.filter (fun c ↦ c.1 = i) = {i} ×ˢ Finset.range (D.rowLen i) := by
      rw [← YoungDiagram.row, YoungDiagram.row_eq_prod]
    rw [hrow, Finset.sum_product, Finset.sum_singleton, sum_range_two_mul_add_one]
  rw [Finset.sum_congr rfl hfib, YoungDiagram.colLen_zero_ofPartition, sumSqParts_eq_sum_partAt]
  refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ heq; omega
  · intro i hi; rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hi.1⟩
  · intro r _; rw [partAt_succ]

private theorem sum_cells_two_mul_fst_add_one {n : ℕ} (α : n.Partition) :
    ∑ c ∈ (YoungDiagram.ofPartition α).cells, (2 * c.1 + 1) = sumSqParts α.conjugate := by
  rw [← sum_cells_two_mul_snd_add_one α.conjugate, YoungDiagram.ofPartition_conjugate]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
  · intro c; simp
  · intro _ _; rfl

/-- For any partition `α` of `n` and `r = α.parts.card + partAt α 1 - 1`,
$s(\alpha) + s(\alpha^*) = 2 \sum_{k=1}^r k d_k(\alpha)$. -/
theorem sumSqParts_add_conjugate {n : ℕ} (α : n.Partition) :
    sumSqParts α + sumSqParts α.conjugate =
      2 * ∑ k ∈ Finset.Icc 1 (α.parts.card + partAt α 1 - 1), k * diagSeq α k := by
  rw [← sum_cells_two_mul_snd_add_one α, ← sum_cells_two_mul_fst_add_one α,
    ← Finset.sum_add_distrib]
  let D := YoungDiagram.ofPartition α
  let r := α.parts.card + partAt α 1 - 1
  have hmaps : ∀ c ∈ D.cells, c.1 + c.2 + 1 ∈ Finset.Icc 1 r := by
    rintro ⟨i, j⟩ hc; rw [YoungDiagram.mem_cells] at hc
    have hi : i < α.parts.card := by
      rw [← YoungDiagram.colLen_zero_ofPartition]; exact D.lt_colLen_zero_of_mem hc
    have hj : j < partAt α 1 := by
      have htop : D.rowLen i ≤ D.rowLen 0 := D.rowLen_anti 0 i (Nat.zero_le i)
      have h0 : D.rowLen 0 = partAt α 1 := by
        change (YoungDiagram.ofPartition α).rowLen 0 = partAt α (0 + 1)
        exact (partAt_succ α 0).symm
      exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hc) (htop.trans_eq h0)
    rw [Finset.mem_Icc]; dsimp only [r]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  have hconst :
      ∑ c ∈ D.cells.filter (fun c ↦ c.1 + c.2 + 1 = k), ((2 * c.2 + 1) + (2 * c.1 + 1)) =
        ∑ _c ∈ D.cells.filter (fun c ↦ c.1 + c.2 + 1 = k), (2 * k) := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_; rw [Finset.mem_filter] at hc; omega
  rw [hconst, Finset.sum_const, smul_eq_mul, ← diagSeq_eq_card_cells_antidiag α hk.1]; ring

/-- Equivalent formula over the trimmed diagonal length `diagLength α`:
$s(\alpha) + s(\alpha^*) = 2 \sum_{k=1}^{L} k d_k(\alpha)$. -/
theorem sumSqParts_add_conjugate_eq_sum_diagLength {n : ℕ} (α : n.Partition) :
    sumSqParts α + sumSqParts α.conjugate =
      2 * ∑ k ∈ Finset.Icc 1 (diagLength α), k * diagSeq α k := by
  rw [sumSqParts_add_conjugate α]; congr 1
  let N := max (α.parts.card + partAt α 1 - 1) (diagLength α)
  have h1 : ∑ k ∈ Finset.Icc 1 (α.parts.card + partAt α 1 - 1), k * diagSeq α k =
      ∑ k ∈ Finset.Icc 1 N, k * diagSeq α k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk hnot; rw [diagSeq_eq_zero_of_ge α (by omega), mul_zero]
  have h2 : ∑ k ∈ Finset.Icc 1 (diagLength α), k * diagSeq α k =
      ∑ k ∈ Finset.Icc 1 N, k * diagSeq α k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk hnot
    have hnp : ¬ 0 < diagSeq α k := by rw [diagSeq_pos_iff_le_diagLength α hk.1]; omega
    have hz : diagSeq α k = 0 := by omega
    rw [hz, mul_zero]
  rw [h1, h2]

/-- Two partitions with the same diagonal sequence have the same `sumSqParts` plus conjugate
`sumSqParts`. -/
theorem sumSqParts_add_conjugate_eq_of_diagSeq_eq {n : ℕ} {α β : n.Partition}
    (h : diagSeq α = diagSeq β) :
    sumSqParts α + sumSqParts α.conjugate = sumSqParts β + sumSqParts β.conjugate := by
  have hlen : diagLength α = diagLength β := by rw [diagLength_def, diagLength_def, h]
  rw [sumSqParts_add_conjugate_eq_sum_diagLength α,
    sumSqParts_add_conjugate_eq_sum_diagLength β, hlen, h]

/-- Two partitions with the same trimmed diagonal list have the same `sumSqParts` plus conjugate
`sumSqParts`. -/
theorem sumSqParts_add_conjugate_eq_of_diagList_eq {n : ℕ} {α β : n.Partition}
    (h : diagList α = diagList β) :
    sumSqParts α + sumSqParts α.conjugate = sumSqParts β + sumSqParts β.conjugate :=
  sumSqParts_add_conjugate_eq_of_diagSeq_eq (diagList_eq_iff.mp h)

/-- Explicit counterexample at $n = 9$ showing the converse fails: $\alpha = (6, 2, 1)$ and
$\beta = (5, 4)$ satisfy $\delta(\alpha) = (1, 2, 3, 1, 1, 1) \neq (1, 2, 2, 2, 2) = \delta(\beta)$
while $s(\alpha) + s(\alpha^*) = s(\beta) + s(\beta^*) = 58$. -/
theorem sumSqParts_converse_counterexample_nine :
    ∃ α β : (9 : ℕ).Partition,
      α.parts.sort (· ≥ ·) = [6, 2, 1] ∧
      β.parts.sort (· ≥ ·) = [5, 4] ∧
      diagList α = [1, 2, 3, 1, 1, 1] ∧
      diagList β = [1, 2, 2, 2, 2] ∧
      diagList α ≠ diagList β ∧
      sumSqParts α + sumSqParts α.conjugate = 58 ∧
      sumSqParts β + sumSqParts β.conjugate = 58 := by
  let sα : ℕ → ℕ := fun k ↦ if k = 1 then 3 else 0
  let sβ : ℕ → ℕ := fun k ↦ if k = 2 then 3 else 0
  have hnα : 3 * (3 + 1) / 2 + ∑ k ∈ Finset.Icc 1 3, k * sα k = 9 := by decide
  have hnβ : 2 * (2 + 1) / 2 + ∑ k ∈ Finset.Icc 1 2, k * sβ k = 9 := by decide
  let α : (9 : ℕ).Partition := upperPartitionFromBlocks 3 sα hnα
  let β : (9 : ℕ).Partition := upperPartitionFromBlocks 2 sβ hnβ
  have hdα : diagList α = [1, 2, 3, 1, 1, 1] := by
    rw [diagList_upperPartitionFromBlocks, diagFromBlocks_def]
    decide
  have hdβ : diagList β = [1, 2, 2, 2, 2] := by
    rw [diagList_upperPartitionFromBlocks, diagFromBlocks_def]
    decide
  refine ⟨α, β, ?_, ?_, hdα, hdβ, ?_, ?_, ?_⟩
  · rw [sort_parts_upperPartitionFromBlocks]; decide
  · rw [sort_parts_upperPartitionFromBlocks]; decide
  · rw [hdα, hdβ]; decide
  · have hL : diagLength α = 6 := by rw [← length_diagList, hdα]; rfl
    rw [sumSqParts_add_conjugate_eq_sum_diagLength α, hL]
    have hsum : ∑ k ∈ Finset.Icc 1 6, k * diagSeq α k =
        ∑ k ∈ Finset.Icc 1 6, k * [1, 2, 3, 1, 1, 1].getD (k - 1) 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk; rw [← hdα, getD_diagList α hk.1]
    rw [hsum]; decide
  · have hL : diagLength β = 5 := by rw [← length_diagList, hdβ]; rfl
    rw [sumSqParts_add_conjugate_eq_sum_diagLength β, hL]
    have hsum : ∑ k ∈ Finset.Icc 1 5, k * diagSeq β k =
        ∑ k ∈ Finset.Icc 1 5, k * [1, 2, 2, 2, 2].getD (k - 1) 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk; rw [← hdβ, getD_diagList β hk.1]
    rw [hsum]; decide

end Papers.arxiv_2412_06856
