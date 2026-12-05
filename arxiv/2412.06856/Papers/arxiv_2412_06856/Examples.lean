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

public import Papers.arxiv_2412_06856.GreedyMinimality
public import Papers.arxiv_2412_06856.ClassificationFour
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Worked Examples and Full 36-Partition Equivalence Class Enumeration

This module formalizes the worked example $d = (1, 2, 3, 4, 4, 4, 2, 1) \in \Delta(21)$ from
Sections 3 and 5 of Michael Neubauer and Harmony Vargas, *A note on Diagonal sequences of integer
partitions* (`arXiv:2412.06856v1`), including:

* The step-by-step greedy peeling construction of $\overline{\gamma} = (6, 6, 6, 3) \in [d]_6^*$ and
  $\underline{\alpha}(6) = (4, 4, 4, 3, 3, 3) \in [d]_6$ (`main.tex`, lines 410–420);
* The stratum cardinalities $|[d]_4| = 6$, $|[d]_6| = 12$, $|[d]_7| = 6$, $|[d]_8| = 12$, and
  $|[d]| = 36$ (`main.tex`, lines 605–616);
* Complete explicit enumeration of all 36 partitions in $[d] = [d]_4 \cup [d]_6 \cup [d]_7 \cup
  [d]_8$ (`4A`–`4F`, `6A`–`6L`, `7A`–`7F`, `8A`–`8L`) and their conjugate strata $[d]_4^* \cup
  [d]_6^* \cup [d]_7^* \cup [d]_8^*$ (`4A*`–`8L*`) (`main.tex`, lines 618–664);
* All eight stratified majorization extrema $\overline{\alpha}(k)$ and $\underline{\alpha}(k)$ for
  $k \in \{4, 6, 7, 8\}$ (`main.tex`, lines 666–671);
* Compiling verification of the Section 5 line-610 typo where $|[d]_6|$ is printed as `6` next
  to its product $\binom{2}{1}\binom{1}{1}\binom{3}{1}\binom{2}{1} = 2 \cdot 1 \cdot 3 \cdot 2 =
  12$.

## Main declarations

* `Papers.arxiv_2412_06856.exampleDiagSeq`: the paper's running diagonal sequence
  `[1, 2, 3, 4, 4, 4, 2, 1]`.
* `Papers.arxiv_2412_06856.greedy_example_peel_steps`: step-by-step peeling sets $A_1', A_1^{(3)},
  A_1^{(4)}$ for `d = [1, 2, 3, 4, 4, 4, 2, 1]` and `k = 6` (`main.tex`, lines 410–419).
* `Papers.arxiv_2412_06856.card_diagClassOfLength_example`,
  `Papers.arxiv_2412_06856.card_diagClass_example`: exact stratum cardinalities `6, 12, 6, 12`
  and total cardinality `36`.
* `Papers.arxiv_2412_06856.diagClassOfLength_example_image_sort`,
  `Papers.arxiv_2412_06856.diagClassWithMaxPart_example_image_sort`: full 36-partition listings
  by length and by largest part.
* `Papers.arxiv_2412_06856.stratified_extrema_example`: sorted parts of all eight extrema
  $\overline{\alpha}(k)$ and $\underline{\alpha}(k)$ for $k \in \{4, 6, 7, 8\}$.
* `Papers.arxiv_2412_06856.section_five_length_six_card_erratum`: witness that the line-610
  binomial product for $|[d]_6|$ evaluates to `12` rather than `6`.

## Formalization Notes (`main.tex`, `arXiv:2412.06856v1`)

* Line 605 (Section 5): `$b_7=8=1$` is a typographical collision for $b_7 = b_8 = 1$.
* Line 610 (Section 5): `$|[d]_6| = \binom{2}{1}\binom{1}{1}\binom{3}{1}\binom{2}{1} =
  2 \cdot 1 \cdot 3 \cdot 2 = 6$` prints `6` instead of `12` (whereas the 12 partitions `6A`–`6L`
  are listed on lines 627–639 and $6 + 12 + 6 + 12 = 36$ on line 616).
-/

public section

namespace Papers.arxiv_2412_06856

open scoped Finset

/-- The worked-example diagonal sequence $d = (1, 2, 3, 4, 4, 4, 2, 1) \in \Delta(21)$. -/
def exampleDiagSeq : List ℕ :=
  [1, 2, 3, 4, 4, 4, 2, 1]

/-- Unfolding lemma for `exampleDiagSeq`. -/
theorem exampleDiagSeq_def : exampleDiagSeq = [1, 2, 3, 4, 4, 4, 2, 1] := by
  rfl

/-- `exampleDiagSeq` belongs to `diagSeqSet 21`. -/
theorem exampleDiagSeq_mem_diagSeqSet : exampleDiagSeq ∈ diagSeqSet 21 := by
  let s : ℕ → ℕ := fun i ↦ if i = 4 then 2 else if i = 2 then 1 else if i = 1 then 1 else 0
  have hd_eq : exampleDiagSeq = diagFromBlocks 4 s := by
    rw [exampleDiagSeq_def, diagFromBlocks_def]
    decide
  have hn_eq : 4 * (4 + 1) / 2 + ∑ i ∈ Finset.Icc 1 4, i * s i = 21 := by
    decide
  exact hn_eq ▸ hd_eq ▸ diagFromBlocks_mem_diagSeqSet 4 s

/-- The peak of `exampleDiagSeq` is `q = 4`, and its admissible set of part counts / largest parts
is $A_1 = \{4, 6, 7, 8\}$. -/
theorem seqPeak_and_allowed_exampleDiagSeq :
    seqPeak exampleDiagSeq = 4 ∧ allowedFirstPartsOfDiag exampleDiagSeq = {4, 6, 7, 8} := by
  rw [exampleDiagSeq_def, allowedFirstPartsOfDiag_def, allowedFirstParts_def]
  simp only [seqPeak_def, seqTailMult_def]
  decide

/-! ### Section 3 worked greedy example (`main.tex`, lines 410–420) -/

/-- Step-by-step peeling and admissible first-part sets $A_1', A_1^{(3)}, A_1^{(4)}$ for
$d = (1, 2, 3, 4, 4, 4, 2, 1)$ and $k = 6$ (with $A_1^{(3)} = \{2, 4, 6\}$ and
$A_1^{(4)} = \{1, 3\}$). -/
theorem greedy_example_peel_steps :
    peelFirstColDiag 6 exampleDiagSeq = [1, 2, 3, 3, 3, 2, 1] ∧
    allowedFirstPartsOfDiag [1, 2, 3, 3, 3, 2, 1] = {3, 5, 6, 7} ∧
    peelFirstColDiag 6 [1, 2, 3, 3, 3, 2, 1] = [1, 2, 2, 2, 1, 1] ∧
    allowedFirstPartsOfDiag [1, 2, 2, 2, 1, 1] = {2, 4, 6} ∧
    peelFirstColDiag 6 [1, 2, 2, 2, 1, 1] = [1, 1, 1] ∧
    allowedFirstPartsOfDiag [1, 1, 1] = {1, 3} ∧
    peelFirstColDiag 3 [1, 1, 1] = [] := by
  rw [exampleDiagSeq_def]
  simp only [peelFirstColDiag_def, allowedFirstPartsOfDiag_def, allowedFirstParts_def,
    seqPeak_def, seqTailMult_def]
  decide

/-! ### Section 5 stratum cardinalities and 36-partition enumeration (`main.tex`, lines 604–671) -/

/-- Exact cardinalities $|[d]_4| = 6$, $|[d]_6| = 12$, $|[d]_7| = 6$, $|[d]_8| = 12$, and
$|[d]| = 36$ for $d = (1, 2, 3, 4, 4, 4, 2, 1) \in \Delta(21)$. -/
theorem card_diagClass_example :
    #(diagClassOfLength 21 exampleDiagSeq 4) = 6 ∧
    #(diagClassOfLength 21 exampleDiagSeq 6) = 12 ∧
    #(diagClassOfLength 21 exampleDiagSeq 7) = 6 ∧
    #(diagClassOfLength 21 exampleDiagSeq 8) = 12 ∧
    #(diagClass 21 exampleDiagSeq) = 36 := by
  have hd := exampleDiagSeq_mem_diagSeqSet
  have hq : seqPeak exampleDiagSeq = 4 := seqPeak_and_allowed_exampleDiagSeq.1
  have hL : exampleDiagSeq.length = 8 := by rw [exampleDiagSeq_def]; rfl
  have h4 : #(diagClassOfLength 21 exampleDiagSeq 4) = 6 := by
    rw [← hq, card_diagClassOfLength_peak hd, hq, hL, exampleDiagSeq_def]
    simp only [diagJump_def]
    decide
  have h6 : #(diagClassOfLength 21 exampleDiagSeq 6) = 12 := by
    rw [card_diagClassOfLength_of_gt hd (by omega : seqPeak exampleDiagSeq < 6), hq, hL,
      exampleDiagSeq_def]
    simp only [diagJump_def]
    decide
  have h7 : #(diagClassOfLength 21 exampleDiagSeq 7) = 6 := by
    rw [card_diagClassOfLength_of_gt hd (by omega : seqPeak exampleDiagSeq < 7), hq, hL,
      exampleDiagSeq_def]
    simp only [diagJump_def]
    decide
  have h8 : #(diagClassOfLength 21 exampleDiagSeq 8) = 12 := by
    rw [card_diagClassOfLength_of_gt hd (by omega : seqPeak exampleDiagSeq < 8), hq, hL,
      exampleDiagSeq_def]
    simp only [diagJump_def]
    decide
  have htot : #(diagClass 21 exampleDiagSeq) = 36 := by
    rw [card_diagClass hd, hq, hL, exampleDiagSeq_def]
    simp only [diagJump_def]
    decide
  exact ⟨h4, h6, h7, h8, htot⟩

/-- The six sorted part lists `4A`–`4F` of $[d]_4$. -/
def exampleStratumFourLists : Finset (List ℕ) :=
  {[8, 6, 4, 3], [8, 5, 5, 3], [8, 5, 4, 4], [7, 7, 4, 3], [6, 6, 6, 3], [6, 5, 5, 5]}

/-- The twelve sorted part lists `6A`–`6L` of $[d]_6$. -/
def exampleStratumSixLists : Finset (List ℕ) :=
  {[8, 6, 4, 1, 1, 1], [8, 6, 2, 2, 2, 1], [8, 5, 5, 1, 1, 1], [8, 5, 2, 2, 2, 2],
   [8, 3, 3, 3, 3, 1], [8, 3, 3, 3, 2, 2], [7, 7, 4, 1, 1, 1], [7, 7, 2, 2, 2, 1],
   [6, 6, 6, 1, 1, 1], [6, 3, 3, 3, 3, 3], [4, 4, 4, 4, 4, 1], [4, 4, 4, 3, 3, 3]}

/-- The six sorted part lists `7A`–`7F` of $[d]_7$. -/
def exampleStratumSevenLists : Finset (List ℕ) :=
  {[8, 5, 4, 1, 1, 1, 1], [8, 5, 2, 2, 2, 1, 1], [8, 3, 3, 3, 2, 1, 1],
   [6, 5, 2, 2, 2, 2, 2], [6, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2]}

/-- The twelve sorted part lists `8A`–`8L` of $[d]_8$. -/
def exampleStratumEightLists : Finset (List ℕ) :=
  {[7, 5, 4, 1, 1, 1, 1, 1], [7, 5, 2, 2, 2, 1, 1, 1], [7, 3, 3, 3, 2, 1, 1, 1],
   [6, 6, 4, 1, 1, 1, 1, 1], [6, 6, 2, 2, 2, 1, 1, 1], [6, 5, 5, 1, 1, 1, 1, 1],
   [6, 5, 2, 2, 2, 2, 1, 1], [6, 3, 3, 3, 3, 1, 1, 1], [6, 3, 3, 3, 2, 2, 1, 1],
   [4, 4, 4, 4, 2, 1, 1, 1], [4, 4, 4, 3, 3, 1, 1, 1], [4, 4, 4, 3, 2, 2, 1, 1]}

private def allExampleLists : Finset (List ℕ) :=
  exampleStratumFourLists ∪ exampleStratumSixLists ∪
    exampleStratumSevenLists ∪ exampleStratumEightLists

private theorem example_list_props (l : List ℕ) (hl : l ∈ allExampleLists) :
    l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = 21 := by
  revert l hl; decide

private theorem example_list_length_le_eight : ∀ l ∈ allExampleLists, l.length ≤ 8 := by
  decide

private theorem example_list_diag_coord_le_eight :
    ∀ l ∈ allExampleLists, ∀ i ∈ Finset.Icc 1 8, l.getD (i - 1) 0 + i - 1 ≤ 8 := by
  decide

private theorem example_list_diag_eq (l : List ℕ) (hl : l ∈ allExampleLists) :
    ∀ m, ((Finset.Icc 1 (m + 1)).filter fun i ↦ m + 1 ≤ l.getD (i - 1) 0 + i - 1).card =
      exampleDiagSeq.getD m 0 := by
  intro m
  rw [exampleDiagSeq_def]
  rcases le_or_gt m 8 with hm8 | hm9
  · rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
    all_goals first | omega | (revert l hl; decide)
  · have hempty : ((Finset.Icc 1 (m + 1)).filter fun i ↦ m + 1 ≤ l.getD (i - 1) 0 + i - 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i hi; rw [Finset.mem_Icc] at hi
      rcases le_or_gt i 8 with hi8 | hi9
      · have hle8 := example_list_diag_coord_le_eight l hl i (Finset.mem_Icc.mpr ⟨hi.1, hi8⟩)
        omega
      · have hlen := example_list_length_le_eight l hl
        have h0 : l.getD (i - 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
        omega
    rw [hempty, Finset.card_empty, List.getD_eq_default _ _ (by simp; omega)]

private theorem exampleDiagSeq_pos_of_mem : ∀ x ∈ exampleDiagSeq, 0 < x := by
  rw [exampleDiagSeq_def]; decide

private theorem mem_diagClassOfLength_example_of_mem {k : ℕ} {S : Finset (List ℕ)}
    (hS_sub : S ⊆ allExampleLists) (hS_len : ∀ l ∈ S, l.length = k)
    {l : List ℕ} (hl : l ∈ S) :
    let hp := example_list_props l (hS_sub hl)
    partitionOfSortedList l hp.1 hp.2.1 hp.2.2 ∈ diagClassOfLength 21 exampleDiagSeq k := by
  intro hp
  refine mem_diagClassOfLength.mpr ⟨?_, ?_⟩
  · have hlen : (diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2)).length =
        exampleDiagSeq.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := getD_diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2)
          (k := (diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2)).length + 1) (by omega)
        rw [Nat.add_sub_cancel, List.getD_eq_default _ _ le_rfl] at h1
        have h2 := example_list_diag_eq l (hS_sub hl)
          (diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2)).length
        have heq : ((Finset.Icc 1
            ((diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2)).length + 1)).filter
              fun i ↦ (diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2)).length + 1 ≤
                partAt (partitionOfSortedList l hp.1 hp.2.1 hp.2.2) i + i - 1) =
            ((Finset.Icc 1
              ((diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2)).length + 1)).filter
                fun i ↦ (diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2)).length + 1 ≤
                  l.getD (i - 1) 0 + i - 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨hi, hle⟩ ↦ ⟨hi, by rwa [partAt_partitionOfSortedList _ _ _ _ hi.1] at hle⟩,
            fun ⟨hi, hle⟩ ↦ ⟨hi, by rwa [partAt_partitionOfSortedList _ _ _ _ hi.1]⟩⟩
        rw [diagSeq_def, heq, h2, List.getD_eq_getElem _ _ hlt] at h1
        have hpos := exampleDiagSeq_pos_of_mem _ (List.getElem_mem hlt)
        omega
      · have h1 := getD_diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2)
          (k := exampleDiagSeq.length + 1) (by omega)
        rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hgt] at h1
        have h2 := example_list_diag_eq l (hS_sub hl) exampleDiagSeq.length
        have heq : ((Finset.Icc 1 (exampleDiagSeq.length + 1)).filter
              fun i ↦ exampleDiagSeq.length + 1 ≤
                partAt (partitionOfSortedList l hp.1 hp.2.1 hp.2.2) i + i - 1) =
            ((Finset.Icc 1 (exampleDiagSeq.length + 1)).filter
              fun i ↦ exampleDiagSeq.length + 1 ≤ l.getD (i - 1) 0 + i - 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨hi, hle⟩ ↦ ⟨hi, by rwa [partAt_partitionOfSortedList _ _ _ _ hi.1] at hle⟩,
            fun ⟨hi, hle⟩ ↦ ⟨hi, by rwa [partAt_partitionOfSortedList _ _ _ _ hi.1]⟩⟩
        rw [diagSeq_def, heq, h2, List.getD_eq_default _ _ le_rfl] at h1
        have hpos := pos_of_mem_diagList (List.getElem_mem hgt)
        omega
    apply List.ext_getElem hlen; intro i hi1 hi2
    have h1 := getD_diagList (partitionOfSortedList l hp.1 hp.2.1 hp.2.2) (k := i + 1) (by omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi1, diagSeq_def] at h1
    have heq : ((Finset.Icc 1 (i + 1)).filter
          fun j ↦ i + 1 ≤ partAt (partitionOfSortedList l hp.1 hp.2.1 hp.2.2) j + j - 1) =
        ((Finset.Icc 1 (i + 1)).filter fun j ↦ i + 1 ≤ l.getD (j - 1) 0 + j - 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hj, hle⟩ ↦ ⟨hj, by rwa [partAt_partitionOfSortedList _ _ _ _ hj.1] at hle⟩,
        fun ⟨hj, hle⟩ ↦ ⟨hj, by rwa [partAt_partitionOfSortedList _ _ _ _ hj.1]⟩⟩
    rw [heq, example_list_diag_eq l (hS_sub hl) i, List.getD_eq_getElem _ _ hi2] at h1
    exact h1
  · rw [card_parts_partitionOfSortedList, hS_len l hl]

private theorem image_sort_eq_of_subset_card {k : ℕ} {S : Finset (List ℕ)}
    (hS_sub : S ⊆ allExampleLists) (hS_len : ∀ l ∈ S, l.length = k)
    (hcard : #(diagClassOfLength 21 exampleDiagSeq k) = S.card) :
    (diagClassOfLength 21 exampleDiagSeq k).image (fun α ↦ α.parts.sort (· ≥ ·)) = S := by
  refine (Finset.eq_of_subset_of_card_le (fun l hl ↦ ?_) (by
    exact (Finset.card_image_le).trans (by omega))).symm
  let hp := example_list_props l (hS_sub hl)
  refine Finset.mem_image.mpr ⟨partitionOfSortedList l hp.1 hp.2.1 hp.2.2,
    mem_diagClassOfLength_example_of_mem hS_sub hS_len hl,
    sort_parts_partitionOfSortedList l hp.1 hp.2.1 hp.2.2⟩

/-- Complete classification of the 36 sorted part lists across the four length strata
$[d]_4$, $[d]_6$, $[d]_7$, and $[d]_8$. -/
theorem diagClassOfLength_example_image_sort :
    (diagClassOfLength 21 exampleDiagSeq 4).image (fun α ↦ α.parts.sort (· ≥ ·)) =
      exampleStratumFourLists ∧
    (diagClassOfLength 21 exampleDiagSeq 6).image (fun α ↦ α.parts.sort (· ≥ ·)) =
      exampleStratumSixLists ∧
    (diagClassOfLength 21 exampleDiagSeq 7).image (fun α ↦ α.parts.sort (· ≥ ·)) =
      exampleStratumSevenLists ∧
    (diagClassOfLength 21 exampleDiagSeq 8).image (fun α ↦ α.parts.sort (· ≥ ·)) =
      exampleStratumEightLists :=
  ⟨image_sort_eq_of_subset_card (by decide) (by decide) card_diagClass_example.1,
   image_sort_eq_of_subset_card (by decide) (by decide) card_diagClass_example.2.1,
   image_sort_eq_of_subset_card (by decide) (by decide) card_diagClass_example.2.2.1,
   image_sort_eq_of_subset_card (by decide) (by decide) card_diagClass_example.2.2.2.1⟩

/-- The six sorted part lists `4A*`–`4F*` of $[d]_4^*$. -/
def exampleMaxPartFourLists : Finset (List ℕ) :=
  {[4, 4, 4, 3, 2, 2, 1, 1], [4, 4, 4, 3, 3, 1, 1, 1], [4, 4, 4, 4, 2, 1, 1, 1],
   [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 4, 1]}

/-- The twelve sorted part lists `6A*`–`6L*` of $[d]_6^*$. -/
def exampleMaxPartSixLists : Finset (List ℕ) :=
  {[6, 3, 3, 3, 2, 2, 1, 1], [6, 5, 2, 2, 2, 2, 1, 1], [6, 3, 3, 3, 3, 1, 1, 1],
   [6, 6, 2, 2, 2, 1, 1, 1], [6, 5, 5, 1, 1, 1, 1, 1], [6, 6, 4, 1, 1, 1, 1, 1],
   [6, 3, 3, 3, 2, 2, 2], [6, 5, 2, 2, 2, 2, 2], [6, 3, 3, 3, 3, 3],
   [6, 6, 6, 1, 1, 1], [6, 5, 5, 5], [6, 6, 6, 3]}

/-- The six sorted part lists `7A*`–`7F*` of $[d]_7^*$. -/
def exampleMaxPartSevenLists : Finset (List ℕ) :=
  {[7, 3, 3, 3, 2, 1, 1, 1], [7, 5, 2, 2, 2, 1, 1, 1], [7, 5, 4, 1, 1, 1, 1, 1],
   [7, 7, 2, 2, 2, 1], [7, 7, 4, 1, 1, 1], [7, 7, 4, 3]}

/-- The twelve sorted part lists `8A*`–`8L*` of $[d]_8^*$. -/
def exampleMaxPartEightLists : Finset (List ℕ) :=
  {[8, 3, 3, 3, 2, 1, 1], [8, 5, 2, 2, 2, 1, 1], [8, 5, 4, 1, 1, 1, 1],
   [8, 3, 3, 3, 2, 2], [8, 5, 2, 2, 2, 2], [8, 3, 3, 3, 3, 1],
   [8, 6, 2, 2, 2, 1], [8, 5, 5, 1, 1, 1], [8, 6, 4, 1, 1, 1],
   [8, 5, 4, 4], [8, 5, 5, 3], [8, 6, 4, 3]}

private theorem image_sort_withMaxPart_eq_of_subset_card {k : ℕ} {S : Finset (List ℕ)}
    (hS_sub : S ⊆ allExampleLists) (hS_head : ∀ l ∈ S, l.getD 0 0 = k)
    (hcard : #(diagClassOfLength 21 exampleDiagSeq k) = S.card) :
    (diagClassWithMaxPart 21 exampleDiagSeq k).image (fun α ↦ α.parts.sort (· ≥ ·)) = S := by
  have hcard_max : #(diagClassWithMaxPart 21 exampleDiagSeq k) = S.card := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (diagClassOfLengthEquivWithMaxPart 21 _ k),
      Fintype.card_coe, hcard]
  refine (Finset.eq_of_subset_of_card_le (fun l hl ↦ ?_)
    ((Finset.card_image_le).trans (by omega))).symm
  let hp := example_list_props l (hS_sub hl)
  have hmem : partitionOfSortedList l hp.1 hp.2.1 hp.2.2 ∈
      diagClassWithMaxPart 21 exampleDiagSeq k := by
    have hmem_len := mem_diagClassOfLength_example_of_mem (k := l.length) (S := {l})
      (Finset.singleton_subset_iff.mpr (hS_sub hl)) (by simp) (Finset.mem_singleton_self l)
    refine mem_diagClassWithMaxPart.mpr ⟨(mem_diagClassOfLength.mp hmem_len).1, ?_⟩
    rw [partAt_partitionOfSortedList _ _ _ _ le_rfl, hS_head l hl]
  exact Finset.mem_image.mpr ⟨partitionOfSortedList l hp.1 hp.2.1 hp.2.2, hmem,
    sort_parts_partitionOfSortedList l hp.1 hp.2.1 hp.2.2⟩

/-- Complete classification of the 36 sorted part lists across the four largest-part strata
$[d]_4^*$, $[d]_6^*$, $[d]_7^*$, and $[d]_8^*$. -/
theorem diagClassWithMaxPart_example_image_sort :
    (diagClassWithMaxPart 21 exampleDiagSeq 4).image (fun α ↦ α.parts.sort (· ≥ ·)) =
      exampleMaxPartFourLists ∧
    (diagClassWithMaxPart 21 exampleDiagSeq 6).image (fun α ↦ α.parts.sort (· ≥ ·)) =
      exampleMaxPartSixLists ∧
    (diagClassWithMaxPart 21 exampleDiagSeq 7).image (fun α ↦ α.parts.sort (· ≥ ·)) =
      exampleMaxPartSevenLists ∧
    (diagClassWithMaxPart 21 exampleDiagSeq 8).image (fun α ↦ α.parts.sort (· ≥ ·)) =
      exampleMaxPartEightLists :=
  ⟨image_sort_withMaxPart_eq_of_subset_card (by decide) (by decide) card_diagClass_example.1,
   image_sort_withMaxPart_eq_of_subset_card (by decide) (by decide) card_diagClass_example.2.1,
   image_sort_withMaxPart_eq_of_subset_card (by decide) (by decide) card_diagClass_example.2.2.1,
   image_sort_withMaxPart_eq_of_subset_card (by decide) (by decide)
     card_diagClass_example.2.2.2.1⟩

private theorem eq_of_sort_parts_eq {n : ℕ} {α β : n.Partition}
    (h : α.parts.sort (· ≥ ·) = β.parts.sort (· ≥ ·)) : α = β :=
  partAt_ext fun i hi ↦ by rw [partAt_eq_getD_sort α hi, partAt_eq_getD_sort β hi, h]

/-- Exact sorted part lists of all eight stratified extrema $\overline{\alpha}(k)$ and
$\underline{\alpha}(k)$ for $k \in \{4, 6, 7, 8\}$. -/
theorem stratified_extrema_example :
    ∃ (hne4 : (diagClassOfLength 21 exampleDiagSeq 4).Nonempty)
      (hne6 : (diagClassOfLength 21 exampleDiagSeq 6).Nonempty)
      (hne7 : (diagClassOfLength 21 exampleDiagSeq 7).Nonempty)
      (hne8 : (diagClassOfLength 21 exampleDiagSeq 8).Nonempty),
      (stratumMaxOfLength hne4).parts.sort (· ≥ ·) = [8, 6, 4, 3] ∧
      (stratumMinOfLength hne4).parts.sort (· ≥ ·) = [6, 5, 5, 5] ∧
      (stratumMaxOfLength hne6).parts.sort (· ≥ ·) = [8, 6, 4, 1, 1, 1] ∧
      (stratumMinOfLength hne6).parts.sort (· ≥ ·) = [4, 4, 4, 3, 3, 3] ∧
      (stratumMaxOfLength hne7).parts.sort (· ≥ ·) = [8, 5, 4, 1, 1, 1, 1] ∧
      (stratumMinOfLength hne7).parts.sort (· ≥ ·) = [4, 4, 4, 3, 2, 2, 2] ∧
      (stratumMaxOfLength hne8).parts.sort (· ≥ ·) = [7, 5, 4, 1, 1, 1, 1, 1] ∧
      (stratumMinOfLength hne8).parts.sort (· ≥ ·) = [4, 4, 4, 3, 2, 2, 1, 1] := by
  have hne4 : (diagClassOfLength 21 exampleDiagSeq 4).Nonempty :=
    Finset.card_pos.mp (by rw [card_diagClass_example.1]; omega)
  have hne6 : (diagClassOfLength 21 exampleDiagSeq 6).Nonempty :=
    Finset.card_pos.mp (by rw [card_diagClass_example.2.1]; omega)
  have hne7 : (diagClassOfLength 21 exampleDiagSeq 7).Nonempty :=
    Finset.card_pos.mp (by rw [card_diagClass_example.2.2.1]; omega)
  have hne8 : (diagClassOfLength 21 exampleDiagSeq 8).Nonempty :=
    Finset.card_pos.mp (by rw [card_diagClass_example.2.2.2.1]; omega)
  have hdom_list : ∀ (l₁ l₂ : List ℕ) (h1 : l₁ ∈ allExampleLists) (h2 : l₂ ∈ allExampleLists),
      (∀ r ∈ Finset.Icc 1 21,
        ∑ i ∈ Finset.Icc 1 r, l₂.getD (i - 1) 0 ≤ ∑ i ∈ Finset.Icc 1 r, l₁.getD (i - 1) 0) →
      let hp1 := example_list_props l₁ h1
      let hp2 := example_list_props l₂ h2
      (partitionOfSortedList l₁ hp1.1 hp1.2.1 hp1.2.2).Dominates
        (partitionOfSortedList l₂ hp2.1 hp2.2.1 hp2.2.2) := by
    intro l₁ l₂ h1 h2 hle hp1 hp2
    rw [dominates_iff_forall_sum_Icc_partAt]
    intro r
    rcases le_or_gt r 21 with hr21 | hr22
    · by_cases hr0 : r = 0
      · subst hr0; simp
      · have h := hle r (Finset.mem_Icc.mpr ⟨by omega, hr21⟩)
        have heq1 : ∑ i ∈ Finset.Icc 1 r,
              partAt (partitionOfSortedList l₁ hp1.1 hp1.2.1 hp1.2.2) i =
            ∑ i ∈ Finset.Icc 1 r, l₁.getD (i - 1) 0 :=
          Finset.sum_congr rfl fun i hi ↦
            partAt_partitionOfSortedList _ _ _ _ (Finset.mem_Icc.mp hi).1
        have heq2 : ∑ i ∈ Finset.Icc 1 r,
              partAt (partitionOfSortedList l₂ hp2.1 hp2.2.1 hp2.2.2) i =
            ∑ i ∈ Finset.Icc 1 r, l₂.getD (i - 1) 0 :=
          Finset.sum_congr rfl fun i hi ↦
            partAt_partitionOfSortedList _ _ _ _ (Finset.mem_Icc.mp hi).1
        rw [heq1, heq2]; exact h
    · have hsum1 : ∑ i ∈ Finset.Icc 1 r,
            partAt (partitionOfSortedList l₁ hp1.1 hp1.2.1 hp1.2.2) i = 21 := by
        have hlen1 := example_list_length_le_eight l₁ h1
        rw [sum_Icc_partAt _ r ((card_parts_partitionOfSortedList _ _ _ _).trans_le (by omega))]
      have hsum2 : ∑ i ∈ Finset.Icc 1 r,
            partAt (partitionOfSortedList l₂ hp2.1 hp2.2.1 hp2.2.2) i = 21 := by
        have hlen2 := example_list_length_le_eight l₂ h2
        rw [sum_Icc_partAt _ r ((card_parts_partitionOfSortedList _ _ _ _).trans_le (by omega))]
      omega
  have hmax_fn : ∀ {k : ℕ} (hne : (diagClassOfLength 21 exampleDiagSeq k).Nonempty)
      (S : Finset (List ℕ)) (hS_sub : S ⊆ allExampleLists)
      (himg : (diagClassOfLength 21 exampleDiagSeq k).image (fun α ↦ α.parts.sort (· ≥ ·)) = S)
      (l_max : List ℕ) (hl_max : l_max ∈ S)
      (hle : ∀ l ∈ S, ∀ r ∈ Finset.Icc 1 21,
        ∑ i ∈ Finset.Icc 1 r, l.getD (i - 1) 0 ≤ ∑ i ∈ Finset.Icc 1 r, l_max.getD (i - 1) 0),
      (stratumMaxOfLength hne).parts.sort (· ≥ ·) = l_max := by
    intro k hne S hS_sub himg l_max hl_max hle
    let hp := example_list_props l_max (hS_sub hl_max)
    let μ := partitionOfSortedList l_max hp.1 hp.2.1 hp.2.2
    have hμ_mem : μ ∈ diagClassOfLength 21 exampleDiagSeq k := by
      have hmem_img : l_max ∈
          (diagClassOfLength 21 exampleDiagSeq k).image (fun α ↦ α.parts.sort (· ≥ ·)) :=
        himg.symm ▸ hl_max
      rcases Finset.mem_image.mp hmem_img with ⟨α, hα, hsort⟩
      have heq : μ = α :=
        eq_of_sort_parts_eq (by rw [sort_parts_partitionOfSortedList, hsort])
      exact heq ▸ hα
    have hμ_eq : μ = stratumMaxOfLength hne := by
      refine eq_stratumMaxOfLength_of_forall_dominates hne hμ_mem fun α hα ↦ ?_
      have hlα : α.parts.sort (· ≥ ·) ∈ S :=
        himg ▸ Finset.mem_image.mpr ⟨α, hα, rfl⟩
      let hpα := example_list_props (α.parts.sort (· ≥ ·)) (hS_sub hlα)
      have hα_eq : α = partitionOfSortedList (α.parts.sort (· ≥ ·)) hpα.1 hpα.2.1 hpα.2.2 :=
        eq_of_sort_parts_eq (by rw [sort_parts_partitionOfSortedList])
      rw [hα_eq]
      exact hdom_list l_max (α.parts.sort (· ≥ ·)) (hS_sub hl_max) (hS_sub hlα) (hle _ hlα)
    rw [← hμ_eq]; exact sort_parts_partitionOfSortedList l_max hp.1 hp.2.1 hp.2.2
  have hmin_fn : ∀ {k : ℕ} (hne : (diagClassOfLength 21 exampleDiagSeq k).Nonempty)
      (S : Finset (List ℕ)) (hS_sub : S ⊆ allExampleLists)
      (himg : (diagClassOfLength 21 exampleDiagSeq k).image (fun α ↦ α.parts.sort (· ≥ ·)) = S)
      (l_min : List ℕ) (hl_min : l_min ∈ S)
      (hle : ∀ l ∈ S, ∀ r ∈ Finset.Icc 1 21,
        ∑ i ∈ Finset.Icc 1 r, l_min.getD (i - 1) 0 ≤ ∑ i ∈ Finset.Icc 1 r, l.getD (i - 1) 0),
      (stratumMinOfLength hne).parts.sort (· ≥ ·) = l_min := by
    intro k hne S hS_sub himg l_min hl_min hle
    let hp := example_list_props l_min (hS_sub hl_min)
    let ν := partitionOfSortedList l_min hp.1 hp.2.1 hp.2.2
    have hν_mem : ν ∈ diagClassOfLength 21 exampleDiagSeq k := by
      have hmem_img : l_min ∈
          (diagClassOfLength 21 exampleDiagSeq k).image (fun α ↦ α.parts.sort (· ≥ ·)) :=
        himg.symm ▸ hl_min
      rcases Finset.mem_image.mp hmem_img with ⟨α, hα, hsort⟩
      have heq : ν = α :=
        eq_of_sort_parts_eq (by rw [sort_parts_partitionOfSortedList, hsort])
      exact heq ▸ hα
    have hν_eq : ν = stratumMinOfLength hne := by
      have hdom : (stratumMinOfLength hne).Dominates ν := by
        have hmem_s : (stratumMinOfLength hne).parts.sort (· ≥ ·) ∈ S :=
          himg ▸ Finset.mem_image.mpr ⟨stratumMinOfLength hne, stratumMinOfLength_mem hne, rfl⟩
        let hps := example_list_props ((stratumMinOfLength hne).parts.sort (· ≥ ·))
          (hS_sub hmem_s)
        have hs_eq : stratumMinOfLength hne =
            partitionOfSortedList ((stratumMinOfLength hne).parts.sort (· ≥ ·))
              hps.1 hps.2.1 hps.2.2 :=
          eq_of_sort_parts_eq (by rw [sort_parts_partitionOfSortedList])
        rw [hs_eq]
        exact hdom_list ((stratumMinOfLength hne).parts.sort (· ≥ ·)) l_min
          (hS_sub hmem_s) (hS_sub hl_min) (hle _ hmem_s)
      exact eq_stratumMinOfLength_of_dominated hne hν_mem hdom
    rw [← hν_eq]; exact sort_parts_partitionOfSortedList l_min hp.1 hp.2.1 hp.2.2
  refine ⟨hne4, hne6, hne7, hne8,
    hmax_fn hne4 exampleStratumFourLists (by decide) diagClassOfLength_example_image_sort.1
      [8, 6, 4, 3] (by decide) (by decide),
    hmin_fn hne4 exampleStratumFourLists (by decide) diagClassOfLength_example_image_sort.1
      [6, 5, 5, 5] (by decide) (by decide),
    hmax_fn hne6 exampleStratumSixLists (by decide) diagClassOfLength_example_image_sort.2.1
      [8, 6, 4, 1, 1, 1] (by decide) (by decide),
    hmin_fn hne6 exampleStratumSixLists (by decide) diagClassOfLength_example_image_sort.2.1
      [4, 4, 4, 3, 3, 3] (by decide) (by decide),
    hmax_fn hne7 exampleStratumSevenLists (by decide) diagClassOfLength_example_image_sort.2.2.1
      [8, 5, 4, 1, 1, 1, 1] (by decide) (by decide),
    hmin_fn hne7 exampleStratumSevenLists (by decide) diagClassOfLength_example_image_sort.2.2.1
      [4, 4, 4, 3, 2, 2, 2] (by decide) (by decide),
    hmax_fn hne8 exampleStratumEightLists (by decide) diagClassOfLength_example_image_sort.2.2.2
      [7, 5, 4, 1, 1, 1, 1, 1] (by decide) (by decide),
    hmin_fn hne8 exampleStratumEightLists (by decide) diagClassOfLength_example_image_sort.2.2.2
      [4, 4, 4, 3, 2, 2, 1, 1] (by decide) (by decide)⟩

/-- The recursive greedy construction yields $\overline{\gamma} = (6, 6, 6, 3) \in [d]_6^*$ at
$k = 6$, obtained by conjugating $\underline{\alpha}(6) = (4, 4, 4, 3, 3, 3) \in [d]_6$. -/
theorem greedyUpperWithMaxPart_example_six :
    ∃ hne6 : (diagClassWithMaxPart 21 exampleDiagSeq 6).Nonempty,
      (greedyUpperWithMaxPart hne6).parts.sort (· ≥ ·) = [6, 6, 6, 3] := by
  obtain ⟨_, hne6, _, _, _, _, _, hmin6, _, _, _, _⟩ := stratified_extrema_example
  refine ⟨nonempty_diagClassOfLength_iff_withMaxPart.mp hne6, ?_⟩
  rw [greedyUpperWithMaxPart_eq_conjugate_stratumMinOfLength hne6]
  have hconj_sort : ∀ (α : (21 : ℕ).Partition),
      α.parts.sort (· ≥ ·) = [4, 4, 4, 3, 3, 3] →
      α.conjugate.parts.sort (· ≥ ·) = [6, 6, 6, 3] := by
    intro α hsort
    have h444333 : [4, 4, 4, 3, 3, 3].Pairwise (· ≥ ·) ∧
        (∀ x ∈ [4, 4, 4, 3, 3, 3], 0 < x) ∧ [4, 4, 4, 3, 3, 3].sum = 21 := by decide
    have h6663 : [6, 6, 6, 3].Pairwise (· ≥ ·) ∧
        (∀ x ∈ [6, 6, 6, 3], 0 < x) ∧ [6, 6, 6, 3].sum = 21 := by decide
    have hα_eq : α = partitionOfSortedList [4, 4, 4, 3, 3, 3]
        h444333.1 h444333.2.1 h444333.2.2 :=
      eq_of_sort_parts_eq (by rw [sort_parts_partitionOfSortedList, hsort])
    have hconj_eq :
        (partitionOfSortedList [4, 4, 4, 3, 3, 3] h444333.1 h444333.2.1 h444333.2.2).conjugate =
          partitionOfSortedList [6, 6, 6, 3] h6663.1 h6663.2.1 h6663.2.2 := by
      apply partAt_ext; intro i hi
      rcases le_or_gt i 4 with hi4 | hi5
      · have hlt_iff : ∀ k : ℕ,
            k < partAt (partitionOfSortedList [4, 4, 4, 3, 3, 3]
              h444333.1 h444333.2.1 h444333.2.2).conjugate i ↔
            k < partAt (partitionOfSortedList [6, 6, 6, 3] h6663.1 h6663.2.1 h6663.2.2) i := by
          intro k
          rw [partAt_of_pos _ hi, YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
            ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, ← partAt_succ,
            partAt_partitionOfSortedList _ _ _ _ (by omega),
            partAt_partitionOfSortedList _ _ _ _ hi]
          rcases lt_or_ge k 6 with hk6 | hk7
          · revert i k hi hi4 hk6; decide
          · rw [List.getD_eq_default [4, 4, 4, 3, 3, 3] 0 (by simp; omega)]
            have hle6 : [6, 6, 6, 3].getD (i - 1) 0 ≤ 6 := by revert i hi hi4; decide
            simp at hle6 ⊢; omega
        refine le_antisymm ?_ ?_
        · by_contra hgt
          have h1 := (hlt_iff (partAt (partitionOfSortedList [6, 6, 6, 3]
            h6663.1 h6663.2.1 h6663.2.2) i)).mp (by omega)
          omega
        · by_contra hgt
          have h1 := (hlt_iff (partAt (partitionOfSortedList [4, 4, 4, 3, 3, 3]
            h444333.1 h444333.2.1 h444333.2.2).conjugate i)).mpr (by omega)
          omega
      · have h0_left :
            partAt (partitionOfSortedList [4, 4, 4, 3, 3, 3]
              h444333.1 h444333.2.1 h444333.2.2).conjugate i = 0 := by
          apply partAt_eq_zero_iff.mpr; right
          rw [card_parts_conjugate, partAt_partitionOfSortedList _ _ _ _ le_rfl]
          have hget : [4, 4, 4, 3, 3, 3].getD (1 - 1) 0 = 4 := rfl
          omega
        have h0_right :
            partAt (partitionOfSortedList [6, 6, 6, 3] h6663.1 h6663.2.1 h6663.2.2) i = 0 := by
          apply partAt_eq_zero_iff.mpr; right
          rw [card_parts_partitionOfSortedList]; simp; omega
        rw [h0_left, h0_right]
    rw [hα_eq, hconj_eq, sort_parts_partitionOfSortedList]
  exact hconj_sort _ hmin6

/-! ### Source discrepancies verification (`main.tex`, line 610) -/

/-- The binomial product $\binom{2}{1}\binom{1}{1}\binom{3}{1}\binom{2}{1} =
2 \cdot 1 \cdot 3 \cdot 2$ for $|[d]_6|$ evaluates to
`12 = #(diagClassOfLength 21 exampleDiagSeq 6)` (whereas `6 + 6 + 6 + 12 = 30 ≠ 36`). -/
theorem section_five_length_six_card_erratum :
    Nat.choose 2 1 * Nat.choose 1 1 * Nat.choose 3 1 * Nat.choose 2 1 = 12 ∧
    #(diagClassOfLength 21 exampleDiagSeq 6) = 12 ∧
    #(diagClassOfLength 21 exampleDiagSeq 4) + #(diagClassOfLength 21 exampleDiagSeq 6) +
      #(diagClassOfLength 21 exampleDiagSeq 7) + #(diagClassOfLength 21 exampleDiagSeq 8) =
      #(diagClass 21 exampleDiagSeq) := by
  refine ⟨by decide, card_diagClass_example.2.1, ?_⟩
  rcases card_diagClass_example with ⟨h4, h6, h7, h8, htot⟩
  omega

end Papers.arxiv_2412_06856
