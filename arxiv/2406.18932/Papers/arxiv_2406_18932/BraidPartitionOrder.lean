module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial
public import PaperLib.Order.Partition.Coarsening
public import PaperLib.Order.Partition.Mobius
public import Mathlib.Order.Grade
public import Papers.arxiv_2406_18932.BraidArrangement
public import Papers.arxiv_2406_18932.TopChains

import Mathlib.Order.SuccPred.Nat

/-!
# Partition Lattice Cover Relations, Grading, Block Minima, and Braid Chow Polynomials

This module establishes the cover characterization of the set-partition lattice `Finpartition s`
via `Finpartition.mergeParts`, the `ℕ`-grading `finpartitionGradeOrder` (scoped as
`instGradeOrderFinpartition`), the relative and total rank of `BraidPartitionLattice n`, the
unique merged-pair and disappeared-minimum characterization of covering relations `P ⋖ Q`, and
the order-isomorphism transfer identifying `chowPoly` and `augChowPoly` of
`BraidPartitionLattice n` with those of `(braidMatroid n).Flat`.

## Main declarations

- `Papers.«arxiv-2406.18932».Finpartition.exists_mergeParts_of_lt`,
  `Papers.«arxiv-2406.18932».Finpartition.covBy_iff_exists_mergeParts`,
  `Papers.«arxiv-2406.18932».Finpartition.covBy_iff_lt_and_card_parts`: cover relations in
  `Finpartition s` characterized by merging two distinct parts and by part-count drop by `1`.
- `Papers.«arxiv-2406.18932».finpartitionGradeOrder`,
  `Papers.«arxiv-2406.18932».instGradeOrderFinpartition`,
  `Papers.«arxiv-2406.18932».grade_finpartition_eq`,
  `Papers.«arxiv-2406.18932».relRank_braidPartitionLattice`,
  `Papers.«arxiv-2406.18932».totalRank_braidPartitionLattice`: `GradeOrder ℕ` on `Finpartition s`
  and rank formulas for `BraidPartitionLattice n`.
- `Papers.«arxiv-2406.18932».Finpartition.parts_sdiff_mergeParts`,
  `Papers.«arxiv-2406.18932».Finpartition.mergeParts_sdiff_parts`,
  `Papers.«arxiv-2406.18932».Finpartition.card_sdiff_of_covBy`,
  `Papers.«arxiv-2406.18932».Finpartition.mergeParts_pair_eq_of_eq`,
  `Papers.«arxiv-2406.18932».Finpartition.blockMin_mergeParts_union`,
  `Papers.«arxiv-2406.18932».Finpartition.blockMinSet_mergeParts`,
  `Papers.«arxiv-2406.18932».Finpartition.blockMinSet_sdiff_mergeParts`,
  `Papers.«arxiv-2406.18932».Finpartition.exists_unique_blockMinSet_sdiff_of_covBy`,
  `Papers.«arxiv-2406.18932».Finpartition.mem_blockMinSet_sdiff_eq_max`: unique merged pair and
  max-of-min block-minimum disappearance for covers `P ⋖ Q`.
- `Papers.«arxiv-2406.18932».chowPoly_braidMatroid_eq`,
  `Papers.«arxiv-2406.18932».augChowPoly_braidMatroid_eq`: transfer of `chowPoly` and
  `augChowPoly` from `(braidMatroid n).Flat` to `BraidPartitionLattice n`.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:typeA}`):

- Lines 612--616 ($\Pi_n$ of rank $n$, cover relations given by merging two blocks, and max-of-min
  labeling): `Finpartition.covBy_iff_exists_mergeParts`, `finpartitionGradeOrder`,
  `totalRank_braidPartitionLattice`, `Finpartition.mergeParts_pair_eq_of_eq`,
  `Finpartition.blockMinSet_mergeParts`, `Finpartition.mem_blockMinSet_sdiff_eq_max`,
  `chowPoly_braidMatroid_eq`, `augChowPoly_braidMatroid_eq`.

-/

public section

open Finset

namespace Papers.arxiv_2406_18932

/-! ### 1. Cover Relations on `Finpartition s` via `mergeParts` -/

namespace Finpartition

section Covers

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- If `P < Q` in `Finpartition s`, then there exist two distinct parts `I, J ∈ P.parts` whose
merge `P.mergeParts hI hJ` refines `Q`. -/
theorem exists_mergeParts_of_lt {P Q : Finpartition s} (hPQ : P < Q) :
    ∃ (I J : Finset α) (hI : I ∈ P.parts) (hJ : J ∈ P.parts),
      I ≠ J ∧ P.mergeParts hI hJ ≤ Q := by
  have hlt := _root_.Finpartition.card_parts_lt_of_lt hPQ
  have hsum : ∑ B ∈ Q.parts, (P.subpartCount B - 1) ≠ 0 := by
    rw [P.sum_subpartCount_sub_one_eq hPQ.le]
    omega
  obtain ⟨B, hBQ, hBne⟩ := exists_ne_zero_of_sum_ne_zero hsum
  have hgt : 1 < #(P.subparts B) := by
    rw [← P.subpartCount_def]
    omega
  obtain ⟨I, hIsub, J, hJsub, hIJ⟩ := one_lt_card.mp hgt
  obtain ⟨hIP, hIB⟩ := P.mem_subparts_iff.mp hIsub
  obtain ⟨hJP, hJB⟩ := P.mem_subparts_iff.mp hJsub
  refine ⟨I, J, hIP, hJP, hIJ, fun K hKM ↦ ?_⟩
  rw [_root_.Finpartition.parts_mergeParts, mem_insert] at hKM
  rcases hKM with rfl | hKerase
  · exact ⟨B, hBQ, union_subset hIB hJB⟩
  · exact hPQ.le (mem_of_mem_erase (mem_of_mem_erase hKerase))

/-- A partition `Q` covers `P` in `Finpartition s` iff `Q` is obtained from `P` by merging two
distinct blocks `I ≠ J` of `P`. -/
theorem covBy_iff_exists_mergeParts {P Q : Finpartition s} :
    P ⋖ Q ↔
      ∃ (I J : Finset α) (hI : I ∈ P.parts) (hJ : J ∈ P.parts),
        I ≠ J ∧ Q = P.mergeParts hI hJ := by
  constructor
  · intro hcov
    obtain ⟨I, J, hI, hJ, hIJ, hMQ⟩ := exists_mergeParts_of_lt hcov.lt
    have hltM := P.lt_mergeParts hI hJ hIJ
    exact (hcov.eq_or_eq hltM.le hMQ).elim (fun h ↦ absurd h.symm hltM.ne) fun h ↦
      ⟨I, J, hI, hJ, hIJ, h.symm⟩
  · rintro ⟨I, J, hI, hJ, hIJ, rfl⟩
    refine ⟨P.lt_mergeParts hI hJ hIJ, fun R hPR hRM ↦ ?_⟩
    have h1 := _root_.Finpartition.card_parts_lt_of_lt hPR
    have h2 := _root_.Finpartition.card_parts_lt_of_lt hRM
    have hcard := P.card_parts_mergeParts_add_one hI hJ hIJ
    omega

/-- A partition `Q` covers `P` in `Finpartition s` iff `P < Q` and `#Q.parts + 1 = #P.parts`. -/
theorem covBy_iff_lt_and_card_parts {P Q : Finpartition s} :
    P ⋖ Q ↔ P < Q ∧ #Q.parts + 1 = #P.parts := by
  constructor
  · intro hcov
    obtain ⟨I, J, hI, hJ, hIJ, rfl⟩ := covBy_iff_exists_mergeParts.mp hcov
    exact ⟨hcov.lt, P.card_parts_mergeParts_add_one hI hJ hIJ⟩
  · rintro ⟨hPQ, hcard⟩
    refine ⟨hPQ, fun R hPR hRQ ↦ ?_⟩
    have h1 := _root_.Finpartition.card_parts_lt_of_lt hPR
    have h2 := _root_.Finpartition.card_parts_lt_of_lt hRQ
    omega

end Covers

end Finpartition

/-! ### 2. `GradeOrder ℕ` on `Finpartition s` and Rank of `BraidPartitionLattice n` -/

/-- Canonical `ℕ`-grading on `Finpartition s` given by `grade P = #s - #P.parts`. -/
@[instance_reducible] def finpartitionGradeOrder {α : Type*} [DecidableEq α] (s : Finset α) :
    GradeOrder ℕ (Finpartition s) where
  grade P := #s - #P.parts
  grade_strictMono P Q hPQ := by
    have hlt := _root_.Finpartition.card_parts_lt_of_lt hPQ
    have hle := P.card_parts_le_card
    exact Nat.sub_lt_sub_left (lt_of_lt_of_le hlt hle) hlt
  covBy_grade P Q hcov := by
    obtain ⟨hlt, hcard⟩ := Finpartition.covBy_iff_lt_and_card_parts.mp hcov
    have hle := P.card_parts_le_card
    rw [Nat.covBy_iff_add_one_eq]
    omega

/-- Scoped `GradeOrder ℕ` instance on `Finpartition s` for `Papers.«arxiv-2406.18932»`. -/
scoped instance instGradeOrderFinpartition {α : Type*} [DecidableEq α] (s : Finset α) :
    GradeOrder ℕ (Finpartition s) :=
  finpartitionGradeOrder s

/-- Explicit grade formula `grade ℕ P = #s - #P.parts` for `P : Finpartition s`. -/
@[simp]
theorem grade_finpartition_eq {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) : grade ℕ P = #s - #P.parts := by
  rw [grade]
  rfl

private lemma grade_finpartition_bot {α : Type*} [DecidableEq α] (s : Finset α) :
    grade ℕ (⊥ : Finpartition s) = 0 := by
  simp

/-- Relative rank of `P : Finpartition s` equals `#s - #P.parts`. -/
@[simp]
theorem relRank_finpartition {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) : relRank P = #s - #P.parts := by
  rw [relRank_eq_grade (grade_finpartition_bot s), grade_finpartition_eq]

/-- Total rank of `Finpartition s` equals `#s - 1` when `s` is nonempty. -/
@[simp]
theorem totalRank_finpartition {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty) :
    totalRank (Finpartition s) = #s - 1 := by
  rw [← relRank_top, relRank_finpartition, _root_.Finpartition.parts_top hs.ne_empty,
    card_singleton]

/-- Relative rank of `P : BraidPartitionLattice n` equals `(n + 1) - #P.parts`. -/
theorem relRank_braidPartitionLattice {n : ℕ} (P : BraidPartitionLattice n) :
    relRank P = (n + 1) - #P.parts := by
  rw [relRank_finpartition, Nat.card_Icc]
  rfl

/-- The partition lattice `BraidPartitionLattice n` has total rank `n`. -/
theorem totalRank_braidPartitionLattice (n : ℕ) : totalRank (BraidPartitionLattice n) = n := by
  have hne : (Icc 1 (n + 1)).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rw [totalRank_finpartition hne, Nat.card_Icc]
  omega

/-! ### 3. Unique-Pair and Block-Minimum Characterization of Covers `P ⋖ Q` -/

namespace Finpartition

section UniquePair

variable {α : Type*} [DecidableEq α] {s : Finset α}

private lemma mem_parts_mergeParts_iff {P : Finpartition s} {I J K : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) :
    K ∈ (P.mergeParts hI hJ).parts ↔
      K = I ∪ J ∨ (K ∈ P.parts ∧ K ≠ I ∧ K ≠ J) := by
  rw [_root_.Finpartition.parts_mergeParts, mem_insert, mem_erase, mem_erase]
  change K = I ∪ J ∨ (K ≠ J ∧ K ≠ I ∧ K ∈ P.parts) ↔ _
  tauto

private lemma union_notMem_parts {P : Finpartition s} {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) : I ∪ J ∉ P.parts := by
  intro hmem
  obtain ⟨y, hyJ⟩ := P.nonempty_of_mem_parts hJ
  have heq : P.part y = I ∪ J := P.part_eq_of_mem hmem (mem_union_right I hyJ)
  have heqJ : P.part y = J := P.part_eq_of_mem hJ hyJ
  have hIJ_sub : I ⊆ J := by
    rw [← heqJ, heq]
    exact subset_union_left
  obtain ⟨x, hxI⟩ := P.nonempty_of_mem_parts hI
  exact hIJ (P.eq_of_mem_parts hI hJ hxI (hIJ_sub hxI))

/-- For distinct blocks `I, J ∈ P.parts`, `P.parts \ (P.mergeParts hI hJ).parts = {I, J}`. -/
theorem parts_sdiff_mergeParts {P : Finpartition s} {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    P.parts \ (P.mergeParts hI hJ).parts = {I, J} := by
  ext K
  simp only [mem_sdiff, mem_parts_mergeParts_iff hI hJ, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hKP, hnot⟩
    by_contra hK
    have hKI : K ≠ I := fun h ↦ hK (Or.inl h)
    have hKJ : K ≠ J := fun h ↦ hK (Or.inr h)
    exact hnot (Or.inr ⟨hKP, hKI, hKJ⟩)
  · rintro (rfl | rfl)
    · refine ⟨hI, ?_⟩
      rintro (heq | ⟨_, hne, _⟩)
      · exact union_notMem_parts hI hJ hIJ (heq ▸ hI)
      · exact hne rfl
    · refine ⟨hJ, ?_⟩
      rintro (heq | ⟨_, _, hne⟩)
      · exact union_notMem_parts hI hJ hIJ (heq ▸ hJ)
      · exact hne rfl

/-- For distinct blocks `I, J ∈ P.parts`, `(P.mergeParts hI hJ).parts \ P.parts = {I ∪ J}`. -/
theorem mergeParts_sdiff_parts {P : Finpartition s} {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    (P.mergeParts hI hJ).parts \ P.parts = {I ∪ J} := by
  ext K
  simp only [mem_sdiff, mem_parts_mergeParts_iff hI hJ, mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨hKP, _⟩, hnot⟩
    · rfl
    · exact absurd hKP hnot
  · rintro rfl
    exact ⟨Or.inl rfl, union_notMem_parts hI hJ hIJ⟩

/-- When `P ⋖ Q` in `Finpartition s`, exactly two blocks of `P` disappear and one new block
appears: `#(P.parts \ Q.parts) = 2` and `#(Q.parts \ P.parts) = 1`. -/
theorem card_sdiff_of_covBy {P Q : Finpartition s} (hcov : P ⋖ Q) :
    #(P.parts \ Q.parts) = 2 ∧ #(Q.parts \ P.parts) = 1 := by
  obtain ⟨I, J, hI, hJ, hIJ, rfl⟩ := covBy_iff_exists_mergeParts.mp hcov
  rw [parts_sdiff_mergeParts hI hJ hIJ, mergeParts_sdiff_parts hI hJ hIJ, card_pair hIJ,
    card_singleton]
  exact ⟨rfl, rfl⟩

/-- The unordered pair `{I, J}` of blocks merged to form `Q = P.mergeParts hI hJ` (`I ≠ J`) is
uniquely determined by `P` and `Q`. -/
theorem mergeParts_pair_eq_of_eq {P Q : Finpartition s}
    {I J I' J' : Finset α} (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J)
    (hI' : I' ∈ P.parts) (hJ' : J' ∈ P.parts) (hIJ' : I' ≠ J')
    (hQ : Q = P.mergeParts hI hJ) (hQ' : Q = P.mergeParts hI' hJ') :
    ({I, J} : Finset (Finset α)) = {I', J'} := by
  rw [← parts_sdiff_mergeParts hI hJ hIJ, ← hQ, hQ', parts_sdiff_mergeParts hI' hJ' hIJ']

/-- The merged union block `I ∪ J` in `Q = P.mergeParts hI hJ` (`I ≠ J`) is uniquely determined by
`P` and `Q`. -/
theorem mergeParts_union_eq_of_eq {P Q : Finpartition s}
    {I J I' J' : Finset α} (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J)
    (hI' : I' ∈ P.parts) (hJ' : J' ∈ P.parts) (hIJ' : I' ≠ J')
    (hQ : Q = P.mergeParts hI hJ) (hQ' : Q = P.mergeParts hI' hJ') :
    I ∪ J = I' ∪ J' := by
  have hs : ({I ∪ J} : Finset (Finset α)) = {I' ∪ J'} := by
    rw [← mergeParts_sdiff_parts hI hJ hIJ, ← hQ, hQ', mergeParts_sdiff_parts hI' hJ' hIJ']
  exact singleton_inj.mp hs

end UniquePair

section BlockMin

variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- Distinct blocks `I ≠ J` of `P` have distinct block minima. -/
theorem blockMin_ne_of_ne (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    P.blockMin ⟨I, hI⟩ ≠ P.blockMin ⟨J, hJ⟩ := by
  intro heq
  have hinj := P.blockMin_injective heq
  exact hIJ (congrArg Subtype.val hinj)

/-- The union `I ∪ J` belongs to `(P.mergeParts hI hJ).parts`. -/
theorem mem_mergeParts_union {P : Finpartition s} {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) :
    I ∪ J ∈ (P.mergeParts hI hJ).parts := by
  rw [_root_.Finpartition.parts_mergeParts]
  exact mem_insert_self _ _

/-- The block minimum of the merged block `I ∪ J` in `P.mergeParts hI hJ` equals
`min (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)`. -/
theorem blockMin_mergeParts_union (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) :
    (P.mergeParts hI hJ).blockMin ⟨I ∪ J, mem_mergeParts_union hI hJ⟩ =
      min (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) := by
  set M := P.mergeParts hI hJ
  have hmem : I ∪ J ∈ M.parts := mem_mergeParts_union hI hJ
  set m := M.blockMin ⟨I ∪ J, hmem⟩
  set mI := P.blockMin ⟨I, hI⟩
  set mJ := P.blockMin ⟨J, hJ⟩
  have hm_le_I : m ≤ mI := M.blockMin_le ⟨I ∪ J, hmem⟩ (mem_union_left J (P.blockMin_mem ⟨I, hI⟩))
  have hm_le_J : m ≤ mJ :=
    M.blockMin_le ⟨I ∪ J, hmem⟩ (mem_union_right I (P.blockMin_mem ⟨J, hJ⟩))
  refine le_antisymm (le_min hm_le_I hm_le_J) ?_
  have hm_in : m ∈ I ∪ J := M.blockMin_mem ⟨I ∪ J, hmem⟩
  rcases mem_union.mp hm_in with hmI | hmJ
  · exact (min_le_left mI mJ).trans (P.blockMin_le ⟨I, hI⟩ hmI)
  · exact (min_le_right mI mJ).trans (P.blockMin_le ⟨J, hJ⟩ hmJ)

/-- Merging two distinct blocks `I ≠ J` of `P` removes `max (P.blockMin ⟨I, hI⟩)
(P.blockMin ⟨J, hJ⟩)` from `P.blockMinSet`. -/
theorem blockMinSet_mergeParts (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    (P.mergeParts hI hJ).blockMinSet =
      P.blockMinSet \ {max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)} := by
  set M := P.mergeParts hI hJ
  set mI := P.blockMin ⟨I, hI⟩
  set mJ := P.blockMin ⟨J, hJ⟩
  have hm_ne : mI ≠ mJ := blockMin_ne_of_ne P hI hJ hIJ
  ext x
  simp only [_root_.Finpartition.mem_blockMinSet_iff, mem_sdiff, mem_singleton]
  constructor
  · rintro ⟨⟨B, hBM⟩, rfl⟩
    rcases (mem_parts_mergeParts_iff hI hJ).mp hBM with hBIJ | ⟨hBP, hBI, hBJ⟩
    · have hmin_eq : M.blockMin ⟨B, hBM⟩ = min mI mJ := by
        subst hBIJ
        exact blockMin_mergeParts_union P hI hJ
      rw [hmin_eq]
      refine ⟨?_, ?_⟩
      · rcases min_choice mI mJ with h | h
        · exact ⟨⟨I, hI⟩, h.symm⟩
        · exact ⟨⟨J, hJ⟩, h.symm⟩
      · rcases lt_trichotomy mI mJ with hlt | heq | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact hlt.ne
        · exact absurd heq hm_ne
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          exact hgt.ne
    · have hbx : M.blockMin ⟨B, hBM⟩ = P.blockMin ⟨B, hBP⟩ := by
        simp only [_root_.Finpartition.blockMin_def]
      rw [hbx]
      refine ⟨⟨⟨B, hBP⟩, rfl⟩, fun hcontr ↦ ?_⟩
      rcases max_choice mI mJ with hM | hM
      · rw [hM] at hcontr
        exact hBI (congrArg Subtype.val (P.blockMin_injective hcontr))
      · rw [hM] at hcontr
        exact hBJ (congrArg Subtype.val (P.blockMin_injective hcontr))
  · rintro ⟨⟨⟨B, hBP⟩, hxB⟩, hxne⟩
    by_cases hBI : B = I
    · have hxI : x = mI := by
        rw [← hxB]
        congr 1
        exact Subtype.ext hBI
      have hm_lt : mI < mJ := by
        rcases lt_trichotomy mI mJ with h | h | h
        · exact h
        · exact absurd h hm_ne
        · exact absurd (hxI.trans (max_eq_left h.le).symm) hxne
      refine ⟨⟨I ∪ J, mem_mergeParts_union hI hJ⟩, ?_⟩
      rw [blockMin_mergeParts_union, min_eq_left hm_lt.le, hxI]
    · by_cases hBJ : B = J
      · have hxJ : x = mJ := by
          rw [← hxB]
          congr 1
          exact Subtype.ext hBJ
        have hm_lt : mJ < mI := by
          rcases lt_trichotomy mI mJ with h | h | h
          · exact absurd (hxJ.trans (max_eq_right h.le).symm) hxne
          · exact absurd h hm_ne
          · exact h
        refine ⟨⟨I ∪ J, mem_mergeParts_union hI hJ⟩, ?_⟩
        rw [blockMin_mergeParts_union, min_eq_right hm_lt.le, hxJ]
      · have hBM : B ∈ M.parts :=
          (mem_parts_mergeParts_iff hI hJ).mpr (Or.inr ⟨hBP, hBI, hBJ⟩)
        refine ⟨⟨B, hBM⟩, ?_⟩
        simp only [_root_.Finpartition.blockMin_def]
        exact hxB

/-- The unique block minimum that disappears when merging `I ≠ J` in `P` is
`max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)`. -/
theorem blockMinSet_sdiff_mergeParts (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    P.blockMinSet \ (P.mergeParts hI hJ).blockMinSet =
      {max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)} := by
  have hm_mem : max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) ∈ P.blockMinSet := by
    rcases max_choice (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) with h | h <;> rw [h]
    · exact P.mem_blockMinSet_iff.mpr ⟨⟨I, hI⟩, rfl⟩
    · exact P.mem_blockMinSet_iff.mpr ⟨⟨J, hJ⟩, rfl⟩
  rw [blockMinSet_mergeParts P hI hJ hIJ]
  ext x
  simp only [mem_sdiff, mem_singleton]
  constructor
  · rintro ⟨hx, hnot⟩
    by_contra hne
    exact hnot ⟨hx, hne⟩
  · rintro rfl
    exact ⟨hm_mem, fun ⟨_, hne⟩ ↦ hne rfl⟩

/-- When `P ⋖ Q` in `Finpartition s`, `Q.blockMinSet ⊆ P.blockMinSet` and there is a unique
element in `P.blockMinSet \ Q.blockMinSet`. -/
theorem exists_unique_blockMinSet_sdiff_of_covBy {P Q : Finpartition s} (hcov : P ⋖ Q) :
    Q.blockMinSet ⊆ P.blockMinSet ∧ #(P.blockMinSet \ Q.blockMinSet) = 1 ∧
      ∃! m : α, m ∈ P.blockMinSet \ Q.blockMinSet := by
  obtain ⟨I, J, hI, hJ, hIJ, rfl⟩ := covBy_iff_exists_mergeParts.mp hcov
  refine ⟨?_, ?_, ?_⟩
  · rw [blockMinSet_mergeParts P hI hJ hIJ]
    exact sdiff_subset
  · rw [blockMinSet_sdiff_mergeParts P hI hJ hIJ, card_singleton]
  · refine ⟨max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩), ?_, ?_⟩
    · rw [blockMinSet_sdiff_mergeParts P hI hJ hIJ]
      exact mem_singleton_self _
    · intro x hx
      rw [blockMinSet_sdiff_mergeParts P hI hJ hIJ, mem_singleton] at hx
      exact hx

/-- For any cover `P ⋖ Q` realized as `Q = P.mergeParts hI hJ` (`I ≠ J`), any `m` in
`P.blockMinSet \ Q.blockMinSet` equals `max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)`
(and in particular is independent of the choice of `(I, J)`). -/
theorem mem_blockMinSet_sdiff_eq_max {P Q : Finpartition s}
    {I J : Finset α} (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J)
    (hQ : Q = P.mergeParts hI hJ) {m : α} (hm : m ∈ P.blockMinSet \ Q.blockMinSet) :
    m = max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) := by
  subst hQ
  rw [blockMinSet_sdiff_mergeParts P hI hJ hIJ, mem_singleton] at hm
  exact hm

/-- Independence of `max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)` under different pairs
`(I, J)` and `(I', J')` realizing the same cover
`Q = P.mergeParts hI hJ = P.mergeParts hI' hJ'`. -/
theorem max_blockMin_eq_of_mergeParts_eq {P Q : Finpartition s}
    {I J I' J' : Finset α} (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J)
    (hI' : I' ∈ P.parts) (hJ' : J' ∈ P.parts) (hIJ' : I' ≠ J')
    (hQ : Q = P.mergeParts hI hJ) (hQ' : Q = P.mergeParts hI' hJ') :
    max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) =
      max (P.blockMin ⟨I', hI'⟩) (P.blockMin ⟨J', hJ'⟩) := by
  have hs : ({max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)} : Finset α) =
      {max (P.blockMin ⟨I', hI'⟩) (P.blockMin ⟨J', hJ'⟩)} := by
    rw [← blockMinSet_sdiff_mergeParts P hI hJ hIJ, ← hQ, hQ',
      blockMinSet_sdiff_mergeParts P hI' hJ' hIJ']
  exact singleton_inj.mp hs

/-- The block-minimum set of `⊥ : Finpartition s` equals `s`. -/
@[simp]
theorem blockMinSet_bot (s : Finset α) : (⊥ : Finpartition s).blockMinSet = s := by
  classical
  ext x
  rw [_root_.Finpartition.mem_blockMinSet_iff]
  constructor
  · rintro ⟨⟨B, hB⟩, rfl⟩
    obtain ⟨a, has, rfl⟩ := _root_.Finpartition.mem_bot_iff.mp hB
    have hm := _root_.Finpartition.blockMin_mem (⊥ : Finpartition s) ⟨{a}, hB⟩
    rwa [mem_singleton.mp hm]
  · intro hxs
    have hB : ({x} : Finset α) ∈ (⊥ : Finpartition s).parts :=
      _root_.Finpartition.mem_bot_iff.mpr ⟨x, hxs, rfl⟩
    refine ⟨⟨{x}, hB⟩, ?_⟩
    have hm := _root_.Finpartition.blockMin_mem (⊥ : Finpartition s) ⟨{x}, hB⟩
    exact mem_singleton.mp hm

/-- The block-minimum set of `⊤ : Finpartition s` for nonempty `s` equals `{s.min' hs}`. -/
@[simp]
theorem blockMinSet_top {s : Finset α} (hs : s.Nonempty) :
    (⊤ : Finpartition s).blockMinSet = {s.min' hs} := by
  classical
  ext x
  rw [_root_.Finpartition.mem_blockMinSet_iff, mem_singleton]
  constructor
  · rintro ⟨⟨B, hB⟩, rfl⟩
    have hBs : B = s := by
      rw [_root_.Finpartition.parts_top hs.ne_empty, mem_singleton] at hB
      exact hB
    subst hBs
    simp only [_root_.Finpartition.blockMin_def]
  · rintro rfl
    have hs_mem : s ∈ (⊤ : Finpartition s).parts := by
      rw [_root_.Finpartition.parts_top hs.ne_empty]
      exact mem_singleton_self s
    exact ⟨⟨s, hs_mem⟩, by simp only [_root_.Finpartition.blockMin_def]⟩

end BlockMin

end Finpartition

/-! ### 4. Order-Isomorphism Transfer for `(braidMatroid n).Flat` and `BraidPartitionLattice n` -/

/-- The Chow polynomial of `BraidPartitionLattice n` agrees with the Chow polynomial of
`(braidMatroid n).Flat`. -/
theorem chowPoly_braidMatroid_eq (n : ℕ) :
    chowPoly (BraidPartitionLattice n) = chowPoly (braidMatroid n).Flat :=
  orderIso_chowPoly_map (braidFlatOrderIso n)

/-- The augmented Chow polynomial of `BraidPartitionLattice n` agrees with the augmented Chow
polynomial of `(braidMatroid n).Flat`. -/
theorem augChowPoly_braidMatroid_eq (n : ℕ) :
    augChowPoly (BraidPartitionLattice n) = augChowPoly (braidMatroid n).Flat :=
  orderIso_augChowPoly_map (braidFlatOrderIso n)

end Papers.arxiv_2406_18932
