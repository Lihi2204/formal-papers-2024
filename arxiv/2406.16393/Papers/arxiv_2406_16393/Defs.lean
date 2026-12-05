module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Type-B analogue
   of Bell numbers using Rota's Umbral calculus approach", arXiv:2406.16393 (arXiv:2406.16393v1),
   https://arxiv.org/abs/2406.16393, DOI: https://doi.org/10.4204/EPTCS.403.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.TypeBPartition.Ordered
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2406_16393.RotaTypeA

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type-$B$ Set Partitions, Bell Numbers, Ordered Bell Polynomials, and Falling-Factorial Basis

This module formalizes Section 2 and the shared type-$B$ falling-factorial polynomial basis of
Eli Bagno and David Garber, *"Type-B analogue of Bell numbers using Rota's Umbral calculus
approach"* (`arXiv:2406.16393v1`), under standard Lean axioms.

## Main declarations

* `zeroBlock_eq_signedSubset`, `isRepBlock_iff_min_pos_union`, `exampleBlockPair_rep`:
  zero-block signed-subset decomposition and minimal-positive-element characterization of
  representative non-zero blocks.
* `exampleTypeBPartitionSix`, `parts_exampleTypeBPartitionSix`,
  `exampleTypeBPartitionSix_standardPresentation`: explicit signed set partition of $[6]$ and its
  standard presentation.
* `stirlingB_boundary`, `recursion_second_kind_type_b`, `balls_to_urns`,
  `fallingFactorial_typeA_typeB_connection`: boundary values, triangular recurrence, monomial
  expansion in type-$B$ falling factorials, and scaling connection with classical falling
  factorials.
* `bellB`, `bellBPoly`, `card_typeBPartition_eq_bellB`,
  `sum_pow_numNonZeroBlocks_eq_bellBPoly`: type-$B$ Bell numbers $B_n^B$ and Bell polynomials
  $B_n^B(u)$, together with combinatorial partition-counting and generating-function identities.
* `no_literal_ordered_partition_all_blocks`, `no_literal_ordered_partition_optional_zero_one_one`,
  `card_orderedSetPartitions_typeB`: counterexamples to the literal $(2k + 2)$-tuple indexing and
  exact Sagan–Swanson enumeration $2^k k!\, S^B(n, k)$ on `Combinatorics.TypeBOrderedPartition`.
* `orderedBellB`, `orderedBellBPoly`, `card_sigma_typeBOrderedPartition_eq_orderedBellB`,
  `bellB_one`, `bellB_two`, `bellB_three`, `orderedBellB_one`, `orderedBellB_two`,
  `orderedBellB_three`: ordered type-$B$ Bell numbers $B_n^{B,o}$, ordered Bell polynomials
  $B_n^{B,o}(x)$, total ordered-partition enumeration, and small-index evaluations.
* `descPochhammerBBasis`, `descPochhammerBBasis_apply`,
  `span_descPochhammerB_range_eq_degreeLE`: shared type-$B$ falling-factorial basis
  $\{(X)^B_k\}_{k \in \mathbb{N}}$ of $R[X]$ and degree-filtration span identity.

## Source correspondence

Source file: `rota-gascom24.tex`, Section 2, lines 139–233 (plus
shared basis setup on lines 239 and 301):

* Definition 2.1 (`\label{def of type B par}`, lines 145–151) and representative-block /
  standard-presentation conventions and examples (lines 153–165): `zeroBlock_eq_signedSubset`,
  `isRepBlock_iff_min_pos_union`, `exampleBlockPair_rep`, `exampleTypeBPartitionSix`,
  `exampleTypeBPartitionSix_standardPresentation`.
* Definition 2.2 (`\label{definition of Stirling number of type B second kind}`, lines 169–173)
  and Proposition 2.3 (`\label{recursion theorem}`, `\label{recursion_second_kind_type_b}`,
  lines 175–181): `stirlingB_boundary`, `recursion_second_kind_type_b`.
* Theorem 2.4 (`\label{balls to urns}`, `\label{B}`, lines 186–192) and Remark 2.5
  (`\label{connection}`, lines 194–199): `balls_to_urns`,
  `fallingFactorial_typeA_typeB_connection`.
* Unnumbered definitions of $B_n^B$ and $B_n^B(u)$ (lines 204–211): `bellB`, `bellBPoly`,
  `card_typeBPartition_eq_bellB`, `sum_pow_numNonZeroBlocks_eq_bellBPoly`.
* Definition 2.6 (lines 217–224): `no_literal_ordered_partition_all_blocks`,
  `no_literal_ordered_partition_optional_zero_one_one`, `card_orderedSetPartitions_typeB`.
* Definition 2.7 (lines 229–232): `orderedBellB`, `orderedBellBPoly`,
  `card_sigma_typeBOrderedPartition_eq_orderedBellB`.
* Sections 3 and 4 polynomial basis setup (lines 239 and 301): `descPochhammerBBasis`,
  `descPochhammerBBasis_apply`, `span_descPochhammerB_range_eq_degreeLE`.

## Formalization notes

In Definition 2.6 (`rota-gascom24.tex`, lines 217–224), an ordered
set partition of $[n]$ of type $B$ having $k$ non-zero block pairs is written as a sequence of
sets $(S_0, S_1, \dots, S_{2k + 1})$ satisfying $S_0 = -S_0$ and $S_{2j} = -S_{2j - 1}$ for
$1 \le j \le k$. Because $1 \le j \le k$ pairs $(S_1, S_2), \dots, (S_{2k - 1}, S_{2k})$, the
terminal index $S_{2k + 1}$ is an off-by-one typographical slip for $(S_0, S_1, \dots, S_{2k})$
(compare Sagan–Swanson, where the tuple has $2k + 1$ blocks $S_0, S_1, \dots, S_{2k}$ with a
possibly empty zero block $S_0$):

1. Requiring $(S_0, S_1, \dots, S_{2k + 1})$ to list distinct blocks of a `TypeBPartition n` with
   $S_0 = -S_0$ and $S_{2j} = -S_{2j - 1}$ ($1 \le j \le k$) is impossible for every $n, k$
   (`no_literal_ordered_partition_all_blocks`), since $-S_{2k + 1}$ cannot equal $S_0$, any
   $S_{2j - 1}$ or $S_{2j}$, or $S_{2k + 1}$ itself.
2. Even allowing $S_0$ to be empty while requiring the remaining $2k + 1$ entries
   $S_1, \dots, S_{2k + 1}$ to be distinct nonempty blocks fails at $(n, k) = (1, 1)$, where
   $[\pm 1]$ has only $2$ elements so no partition has $3$ nonempty blocks, whereas the intended
   count $2^1 \cdot 1! \cdot S^B(1, 1) = 2$ used in Definition 2.7 requires $(S_0, S_1, S_2)$
   (`no_literal_ordered_partition_optional_zero_one_one`).

Accordingly, ordered set partitions of type $B$ are represented by the $(2k + 1)$-block carrier
`Combinatorics.TypeBOrderedPartition n k` with blocks $(S_0, S_1, \dots, S_{2k})$, for which
`card_orderedSetPartitions_typeB` establishes the exact count $2^k k!\, S^B(n, k)$.
-/

public section

namespace Papers.arxiv_2406_16393

open scoped Finset
open Combinatorics Combinatorics.TypeBPartition Polynomial

/-! ### Zero-block and representative-block characterizations -/

/-- For every type-$B$ set partition `P` of $[n]$, the subset
`C = {i ∈ [1, n] | (i : ℤ) ∈ P.zeroBlock}` lies in `Finset.Icc 1 n`, decomposes the zero block as
`⋃_{i ∈ C} {i, -i}`, and is nonempty whenever `P` possesses a zero block. -/
theorem zeroBlock_eq_signedSubset {n : ℕ} (P : TypeBPartition n) :
    let C := (Finset.Icc 1 n).filter (fun i : ℕ ↦ (i : ℤ) ∈ P.zeroBlock)
    C ⊆ Finset.Icc 1 n ∧
      P.zeroBlock = C.biUnion (fun i : ℕ ↦ ({(i : ℤ), -(i : ℤ)} : Finset ℤ)) ∧
      (P.zeroBlockSet.Nonempty → C.Nonempty) := by
  intro C
  have hsub : C ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have heq : P.zeroBlock = C.biUnion (fun i : ℕ ↦ ({(i : ℤ), -(i : ℤ)} : Finset ℤ)) := by
    ext x
    simp only [C, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hsr := mem_signedRange_iff.mp (P.zeroBlock_subset_signedRange hx)
      refine ⟨x.natAbs, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rcases le_or_gt 0 x with hnonneg | hneg
      · have hcast : ((x.natAbs : ℕ) : ℤ) = x := Int.natAbs_of_nonneg hnonneg
        rwa [hcast]
      · have hcast : ((x.natAbs : ℕ) : ℤ) = -x := by omega
        rw [hcast, ← P.negBlock_zeroBlock, mem_negBlock_iff, neg_neg]
        exact hx
    · rintro ⟨i, ⟨-, hi0⟩, rfl | rfl⟩
      · exact hi0
      · rw [← P.negBlock_zeroBlock, mem_negBlock_iff, neg_neg]
        exact hi0
  refine ⟨hsub, heq, fun h0 ↦ ?_⟩
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts (P.zeroBlock_mem_parts_of_nonempty h0)
  rw [heq, Finset.mem_biUnion] at hx
  obtain ⟨i, hiC, -⟩ := hx
  exact ⟨i, hiC⟩

/-- For every non-zero block `B` of a type-$B$ set partition `P`, the positive elements of
`B ∪ -B` form a nonempty finite set, and `B` is the canonical representative block if and only if
the minimal positive element of `B ∪ -B` lies in `B`. -/
theorem isRepBlock_iff_min_pos_union {n : ℕ} (P : TypeBPartition n) {B : Finset ℤ}
    (hB : B ∈ P.nonZeroBlocks) :
    ∃ hpos : ((B ∪ negBlock B).filter (fun x : ℤ ↦ 0 < x)).Nonempty,
      (IsRepBlock B ↔ ((B ∪ negBlock B).filter (fun x : ℤ ↦ 0 < x)).min' hpos ∈ B) := by
  have hBmem : B ∈ P.partition.parts := ((mem_nonZeroBlocks_iff P B).mp hB).1
  have habs_mem : ∀ x ∈ B, |x| ∈ (B ∪ negBlock B).filter (fun y : ℤ ↦ 0 < y) := by
    intro x hx
    have hxne : x ≠ 0 := (mem_signedRange_iff.mp (P.mem_signedRange_of_mem_parts hBmem hx)).1
    rw [Finset.mem_filter, Finset.mem_union]
    refine ⟨?_, abs_pos.mpr hxne⟩
    rcases lt_or_gt_of_ne hxne with hneg | hpos_x
    · right
      rw [abs_of_neg hneg, mem_negBlock_iff, neg_neg]
      exact hx
    · left
      rwa [abs_of_pos hpos_x]
  obtain ⟨x₀, hx₀⟩ := P.nonempty_of_mem_parts hBmem
  have hpos : ((B ∪ negBlock B).filter (fun x : ℤ ↦ 0 < x)).Nonempty :=
    ⟨|x₀|, habs_mem x₀ hx₀⟩
  refine ⟨hpos, ?_⟩
  set S := (B ∪ negBlock B).filter (fun x : ℤ ↦ 0 < x)
  set m₀ := S.min' hpos
  have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hpos
  have hm₀_union : m₀ ∈ B ∪ negBlock B := (Finset.mem_filter.mp hm₀_mem).1
  have hm₀_pos : 0 < m₀ := (Finset.mem_filter.mp hm₀_mem).2
  constructor
  · rw [isRepBlock_iff]
    rintro ⟨m, hmB, hmpos, hmmin⟩
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hmB, hmpos⟩
    have hm₀_le_m : m₀ ≤ m := Finset.min'_le S m hmS
    rcases Finset.mem_union.mp hm₀_union with hm₀B | hm₀neg
    · exact hm₀B
    · rw [mem_negBlock_iff] at hm₀neg
      have hm_le : m ≤ |-m₀| := hmmin (-m₀) hm₀neg
      rw [abs_neg, abs_of_pos hm₀_pos] at hm_le
      have heq : m₀ = m := le_antisymm hm₀_le_m hm_le
      exact heq ▸ hmB
  · intro hm₀B
    rw [isRepBlock_iff]
    refine ⟨m₀, hm₀B, hm₀_pos, fun x hx ↦ ?_⟩
    exact Finset.min'_le S |x| (habs_mem x hx)

/-- For the block pair `B = {-2, -3, 5}` and `-B = {2, 3, -5}`, negation sends `B` to
`{2, 3, -5}`, and `{2, 3, -5}` is the unique canonical representative block of the pair. -/
theorem exampleBlockPair_rep :
    negBlock ({-2, -3, 5} : Finset ℤ) = {2, 3, -5} ∧
      IsRepBlock ({2, 3, -5} : Finset ℤ) ∧
      ¬ IsRepBlock ({-2, -3, 5} : Finset ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_negBlock_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [isRepBlock_iff]
    refine ⟨2, by simp, by omega, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · rw [isRepBlock_iff]
    rintro ⟨m, hm, hmpos, hmin⟩
    have h2 : m ≤ |-2| := hmin (-2) (by simp)
    norm_num at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega

/-! ### Explicit type-$B$ set partition of $[6]$ and standard presentation -/

private lemma negBlock_exZero :
    negBlock ({1, -1, 4, -4} : Finset ℤ) = {1, -1, 4, -4} := by
  ext x
  simp only [mem_negBlock_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma negBlock_exRepOne :
    negBlock ({2, 3, -5} : Finset ℤ) = {-2, -3, 5} := by
  ext x
  simp only [mem_negBlock_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma negBlock_exNegOne :
    negBlock ({-2, -3, 5} : Finset ℤ) = {2, 3, -5} :=
  exampleBlockPair_rep.1

private lemma ne_negBlock_exRepOne :
    negBlock ({2, 3, -5} : Finset ℤ) ≠ {2, 3, -5} := by
  intro h
  have hmem : (-2 : ℤ) ∈ ({2, 3, -5} : Finset ℤ) := by
    rw [← h, mem_negBlock_iff]
    simp
  simp at hmem

private lemma ne_negBlock_exNegOne :
    negBlock ({-2, -3, 5} : Finset ℤ) ≠ {-2, -3, 5} := by
  intro h
  have hmem : (2 : ℤ) ∈ ({-2, -3, 5} : Finset ℤ) := by
    rw [← h, mem_negBlock_iff]
    simp
  simp at hmem

private lemma ne_negBlock_singleton_six :
    negBlock ({6} : Finset ℤ) ≠ {6} := by
  intro h
  have hmem : (-6 : ℤ) ∈ ({6} : Finset ℤ) := by
    rw [← h]
    simp
  simp at hmem

private lemma ne_negBlock_singleton_neg_six :
    negBlock ({-6} : Finset ℤ) ≠ {-6} := by
  intro h
  have hmem : (6 : ℤ) ∈ ({-6} : Finset ℤ) := by
    rw [← h]
    simp
  simp at hmem

/-- Explicit signed set partition `{{1, -1, 4, -4}, {2, 3, -5}, {-2, -3, 5}, {6}, {-6}}` of
`[±6]`. -/
def exampleTypeBPartitionSix : TypeBPartition 6 where
  partition :=
    { parts := {{1, -1, 4, -4}, {2, 3, -5}, {-2, -3, 5}, {6}, {-6}}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
        change Disjoint A B
        rw [Finset.disjoint_left]
        intro x hxA hxB
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
          rcases hB with rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact hAB rfl
          | (simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hxB; omega)
      sup_parts := by
        rw [Finset.sup_eq_biUnion]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq,
          exists_eq_or_imp, exists_eq_left, mem_signedRange_iff]
        omega
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.insert_ne_empty _ _).symm, (Finset.insert_ne_empty _ _).symm,
          (Finset.insert_ne_empty _ _).symm, (Finset.singleton_ne_empty _).symm,
          (Finset.singleton_ne_empty _).symm⟩ }
  neg_mem := by
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB ⊢
    rcases hB with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl negBlock_exZero
    · exact Or.inr (Or.inr (Or.inl negBlock_exRepOne))
    · exact Or.inr (Or.inl negBlock_exNegOne)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
  zero_unique := by
    intro B₁ B₂ hB₁ hB₂ hneg₁ hneg₂
    have honly : ∀ B ∈ ({{1, -1, 4, -4}, {2, 3, -5}, {-2, -3, 5}, {6}, {-6}} :
        Finset (Finset ℤ)), negBlock B = B → B = {1, -1, 4, -4} := by
      intro B hB hneg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hneg ne_negBlock_exRepOne
      · exact absurd hneg ne_negBlock_exNegOne
      · exact absurd hneg ne_negBlock_singleton_six
      · exact absurd hneg ne_negBlock_singleton_neg_six
    rw [honly B₁ hB₁ hneg₁, honly B₂ hB₂ hneg₂]

/-- The underlying block finset of `exampleTypeBPartitionSix`. -/
@[simp]
theorem parts_exampleTypeBPartitionSix :
    exampleTypeBPartitionSix.partition.parts =
      {{1, -1, 4, -4}, {2, 3, -5}, {-2, -3, 5}, {6}, {-6}} := by
  rfl

/-- Standard presentation of `exampleTypeBPartitionSix`: zero block `B_0 = {1, -1, 4, -4}`,
representative non-zero blocks `B_1 = {2, 3, -5}` and `B_2 = {6}` (`numNonZeroBlocks = 2`), and
strictly increasing minimal-absolute-value positive elements `2 < 6`. -/
theorem exampleTypeBPartitionSix_standardPresentation :
    exampleTypeBPartitionSix.zeroBlock = {1, -1, 4, -4} ∧
      exampleTypeBPartitionSix.repBlocks = {{2, 3, -5}, {6}} ∧
      exampleTypeBPartitionSix.numNonZeroBlocks = 2 ∧
      (∃ m₁ ∈ ({2, 3, -5} : Finset ℤ), ∃ m₂ ∈ ({6} : Finset ℤ),
        m₁ = 2 ∧ m₂ = 6 ∧
        (∀ x ∈ ({2, 3, -5} : Finset ℤ), m₁ ≤ |x|) ∧
        (∀ x ∈ ({6} : Finset ℤ), m₂ ≤ |x|) ∧
        m₁ < m₂) := by
  have hzero : exampleTypeBPartitionSix.zeroBlock = {1, -1, 4, -4} := by
    apply exampleTypeBPartitionSix.zeroBlock_eq_of_mem_zeroBlockSet
    rw [mem_zeroBlockSet_iff, parts_exampleTypeBPartitionSix]
    exact ⟨by simp, negBlock_exZero⟩
  have hrep6 : IsRepBlock ({6} : Finset ℤ) := by
    rw [isRepBlock_iff]
    refine ⟨6, by simp, by omega, ?_⟩
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    norm_num
  have hnot_rep_neg6 : ¬ IsRepBlock ({-6} : Finset ℤ) := by
    rw [isRepBlock_iff]
    rintro ⟨m, hm, hmpos, -⟩
    rw [Finset.mem_singleton] at hm
    omega
  have hrep : exampleTypeBPartitionSix.repBlocks = {{2, 3, -5}, {6}} := by
    ext B
    rw [mem_repBlocks_iff, mem_nonZeroBlocks_iff, parts_exampleTypeBPartitionSix]
    simp only [Finset.mem_insert, Finset.mem_singleton, and_assoc]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hne, hBrep⟩
      · exact absurd negBlock_exZero hne
      · exact Or.inl rfl
      · exact absurd hBrep exampleBlockPair_rep.2.2
      · exact Or.inr rfl
      · exact absurd hBrep hnot_rep_neg6
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), ne_negBlock_exRepOne, exampleBlockPair_rep.2.1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ne_negBlock_singleton_six, hrep6⟩
  have hnum : exampleTypeBPartitionSix.numNonZeroBlocks = 2 := by
    rw [numNonZeroBlocks_def, hrep, Finset.card_pair]
    intro h
    have hmem : (2 : ℤ) ∈ ({6} : Finset ℤ) := by
      rw [← h]
      simp
    simp at hmem
  refine ⟨hzero, hrep, hnum, 2, by simp, 6, by simp, rfl, rfl, ?_, ?_, by omega⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    norm_num

/-! ### Stirling numbers of type $B$, monomial expansion, and falling-factorial connection -/

/-- Boundary evaluations `S^B(n, n) = 1` and `S^B(n, 0) = 1` for every `n : ℕ`. -/
theorem stirlingB_boundary (n : ℕ) : stirlingB n n = 1 ∧ stirlingB n 0 = 1 :=
  ⟨stirlingB_self n, stirlingB_zero_right n⟩

/-- Triangular recurrence for the Stirling numbers of type $B$ of the second kind: for
`1 ≤ k < n`, `S^B(n, k) = S^B(n - 1, k - 1) + (2k + 1) * S^B(n - 1, k)`. -/
theorem recursion_second_kind_type_b {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    stirlingB n k = stirlingB (n - 1) (k - 1) + (2 * k + 1) * stirlingB (n - 1) k :=
  stirlingB_rec (hk.trans hkn.le) hk

/-- Expansion of `x ^ n` in the type-$B$ falling factorials `(x)^B_k` with coefficients
`S^B(n, k)` for `x : ℝ` and `n : ℕ`. -/
theorem balls_to_urns (x : ℝ) (n : ℕ) :
    x ^ n = ∑ k ∈ Finset.range (n + 1), (stirlingB n k : ℝ) * descFactorialB x k :=
  pow_eq_sum_stirlingB_descFactorialB x n

/-- Scaling identity relating the classical falling factorial `((x - 1) / 2)_n` of type $A$ to the
falling factorial `(x)^B_n` of type $B$: `((x - 1) / 2)_n = (1 / 2^n) * (x)^B_n`. -/
theorem fallingFactorial_typeA_typeB_connection (x : ℝ) (n : ℕ) :
    (descPochhammer ℝ n).eval ((x - 1) / 2) = 1 / (2 : ℝ) ^ n * descFactorialB x n := by
  rw [descPochhammer_eval_half_sub_one]
  ring

/-! ### Bell numbers and Bell polynomials of type $B$ -/

/-- The `n`-th Bell number of type $B$, defined as the row sum
`B_n^B = ∑_{k=0}^n S^B(n, k)`. -/
noncomputable def bellB (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), stirlingB n k

/-- Unfolded definition of the type-$B$ Bell number `bellB`. -/
theorem bellB_def (n : ℕ) :
    bellB n = ∑ k ∈ Finset.range (n + 1), stirlingB n k := by
  rfl

/-- Base evaluation `B_0^B = 1`. -/
@[simp]
theorem bellB_zero : bellB 0 = 1 := by
  simp [bellB_def]

/-- The `n`-th Bell number of type $B$ counts all set partitions of `[n]` of type $B$. -/
theorem card_typeBPartition_eq_bellB (n : ℕ) :
    Fintype.card (TypeBPartition n) = bellB n := by
  have hmaps : ∀ P ∈ (Finset.univ : Finset (TypeBPartition n)),
      P.numNonZeroBlocks ∈ Finset.range (n + 1) :=
    fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le P.numNonZeroBlocks_le)
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps, bellB_def]
  refine Finset.sum_congr rfl fun k _ ↦ (stirlingB_def n k).symm

/-- The `n`-th Bell polynomial of type $B$ evaluated at `u : R`, defined by
`B_n^B(u) = ∑_{k=0}^n S^B(n, k) * u ^ k`. -/
noncomputable def bellBPoly {R : Type*} [Semiring R] (n : ℕ) (u : R) : R :=
  ∑ k ∈ Finset.range (n + 1), (stirlingB n k : R) * u ^ k

/-- Unfolded definition of the type-$B$ Bell polynomial `bellBPoly`. -/
theorem bellBPoly_def {R : Type*} [Semiring R] (n : ℕ) (u : R) :
    bellBPoly n u = ∑ k ∈ Finset.range (n + 1), (stirlingB n k : R) * u ^ k := by
  rfl

/-- Base evaluation `B_0^B(u) = 1`. -/
@[simp]
theorem bellBPoly_zero {R : Type*} [Semiring R] (u : R) : bellBPoly 0 u = 1 := by
  simp [bellBPoly_def]

/-- Evaluating the `n`-th type-$B$ Bell polynomial at `u = 1` recovers `(bellB n : R)`. -/
@[simp]
theorem bellBPoly_one {R : Type*} [Semiring R] (n : ℕ) :
    bellBPoly n (1 : R) = (bellB n : R) := by
  simp [bellBPoly_def, bellB_def]

/-- Partition generating-function identity: summing `u ^ P.numNonZeroBlocks` over all
`P : TypeBPartition n` yields `bellBPoly n u`. -/
theorem sum_pow_numNonZeroBlocks_eq_bellBPoly {R : Type*} [CommSemiring R] (n : ℕ) (u : R) :
    ∑ P : TypeBPartition n, u ^ P.numNonZeroBlocks = bellBPoly n u := by
  have hmaps : ∀ P ∈ (Finset.univ : Finset (TypeBPartition n)),
      P.numNonZeroBlocks ∈ Finset.range (n + 1) :=
    fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le P.numNonZeroBlocks_le)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, bellBPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ P ∈ Finset.univ.filter (fun P : TypeBPartition n ↦ P.numNonZeroBlocks = k),
        u ^ P.numNonZeroBlocks =
      ∑ _P ∈ Finset.univ.filter (fun P : TypeBPartition n ↦ P.numNonZeroBlocks = k), u ^ k := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [(Finset.mem_filter.mp hP).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, ← stirlingB_def, mul_comm, mul_comm (u ^ k)]

/-! ### Ordered set partitions of type $B$: errata counterexamples and enumeration -/

/-- No sequence `S : Fin (2 * k + 2) → Finset ℤ` of distinct blocks of any `P : TypeBPartition n`
can satisfy `negBlock (S 0) = S 0` and `S_{2j+2} = -S_{2j+1}` for all `j : Fin k`, because the
extra `(2k + 2)`-nd block `S_{2k+1}` has nowhere for its negation `-S_{2k+1}` to land. -/
theorem no_literal_ordered_partition_all_blocks (n k : ℕ) (P : TypeBPartition n) :
    ¬ ∃ S : Fin (2 * k + 2) → Finset ℤ,
      Function.Injective S ∧
      Finset.univ.image S = P.partition.parts ∧
      negBlock (S 0) = S 0 ∧
      ∀ j : Fin k, S ⟨2 * j.val + 2, by omega⟩ = negBlock (S ⟨2 * j.val + 1, by omega⟩) := by
  rintro ⟨S, hinj, himg, hS0, hpair⟩
  let last : Fin (2 * k + 2) := ⟨2 * k + 1, by omega⟩
  have hS0_mem : S 0 ∈ P.partition.parts := by
    rw [← himg]
    exact Finset.mem_image_of_mem S (Finset.mem_univ 0)
  have hlast_mem : S last ∈ P.partition.parts := by
    rw [← himg]
    exact Finset.mem_image_of_mem S (Finset.mem_univ last)
  have hneg_mem : negBlock (S last) ∈ Finset.univ.image S := by
    rw [himg]
    exact P.neg_mem hlast_mem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hneg_mem
  by_cases hi0 : i.val = 0
  · have hieq : i = 0 := Fin.ext hi0
    rw [hieq] at hi
    have hlast_eq : S last = S 0 := by
      have h' := congrArg negBlock hi
      rw [negBlock_negBlock, hS0] at h'
      exact h'.symm
    have hidx := congrArg Fin.val (hinj hlast_eq)
    dsimp [last] at hidx
    omega
  · by_cases hilast : i.val = 2 * k + 1
    · have hieq : i = last := Fin.ext hilast
      rw [hieq] at hi
      have hlast_eq : S last = S 0 := P.zero_unique hlast_mem hS0_mem hi.symm hS0
      have hidx := congrArg Fin.val (hinj hlast_eq)
      dsimp [last] at hidx
      omega
    · by_cases hodd : i.val % 2 = 1
      · let j : Fin k := ⟨(i.val - 1) / 2, by omega⟩
        have hieq : i = ⟨2 * j.val + 1, by omega⟩ := by
          ext
          dsimp [j]
          omega
        have hj := hpair j
        rw [← hieq, hi, negBlock_negBlock] at hj
        have hidx := congrArg Fin.val (hinj hj)
        dsimp [last] at hidx
        omega
      · let j : Fin k := ⟨(i.val - 2) / 2, by omega⟩
        have hieq : i = ⟨2 * j.val + 2, by omega⟩ := by
          ext
          dsimp [j]
          omega
        have hj := hpair j
        rw [← hieq, hi] at hj
        have hidx := congrArg Fin.val (hinj (negBlock_injective hj))
        dsimp [last, j] at hidx
        omega

/-- Even if `S 0` is allowed to be empty and omitted from `P.partition.parts` while the remaining
`2k + 1` blocks `S 1, ..., S (2k + 1)` are distinct nonempty blocks of `P`, no such tuple exists
at `(n, k) = (1, 1)` (`#[±1] = 2 < 3`), whereas the Sagan–Swanson formula evaluates to
`2^1 * 1! * S^B(1, 1) = 2`. -/
theorem no_literal_ordered_partition_optional_zero_one_one :
    (¬ ∃ (P : TypeBPartition 1) (S : Fin 4 → Finset ℤ),
      Set.InjOn S (Finset.univ.erase (0 : Fin 4)) ∧
      (∀ i : Fin 4, i ≠ 0 → (S i).Nonempty) ∧
      (if (S 0).Nonempty then {S 0} else ∅) ∪ (Finset.univ.erase 0).image S =
        P.partition.parts ∧
      negBlock (S 0) = S 0 ∧
      S 2 = negBlock (S 1)) ∧
    2 ^ 1 * (1 : ℕ).factorial * stirlingB 1 1 = 2 := by
  refine ⟨?_, by simp [stirlingB_self]⟩
  rintro ⟨P, S, hinj, -, hunion, -, -⟩
  have hcard_erase : #((Finset.univ : Finset (Fin 4)).erase 0) = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
  have hcard_img : #(((Finset.univ : Finset (Fin 4)).erase 0).image S) = 3 := by
    rw [Finset.card_image_of_injOn hinj, hcard_erase]
  have hle_parts : 3 ≤ #P.partition.parts := by
    rw [← hcard_img, ← hunion]
    exact Finset.card_le_card Finset.subset_union_right
  have hparts_le : #P.partition.parts ≤ 2 := by
    calc
      #P.partition.parts = ∑ _B ∈ P.partition.parts, 1 := by simp
      _ ≤ ∑ B ∈ P.partition.parts, #B :=
        Finset.sum_le_sum fun B hB ↦ Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
      _ = #(signedRange 1) := P.partition.sum_card_parts
      _ = 2 := by simp [card_signedRange]
  omega

/-- Exact cardinality of ordered set partitions of `[n]` of type $B$ having `k` non-zero block
pairs: `|TypeBOrderedPartition n k| = 2^k * k! * S^B(n, k)`. -/
theorem card_orderedSetPartitions_typeB (n k : ℕ) :
    Fintype.card (Combinatorics.TypeBOrderedPartition n k) =
      2 ^ k * k.factorial * stirlingB n k :=
  TypeBOrderedPartition.card_eq_two_pow_mul_factorial_mul_stirlingB n k

/-! ### Ordered Bell numbers and ordered Bell polynomials of type $B$ -/

/-- The `n`-th ordered Bell number of type $B$, defined by
`B_n^{B,o} = ∑_{k=0}^n 2^k * k! * S^B(n, k)`. -/
noncomputable def orderedBellB (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), 2 ^ k * k.factorial * stirlingB n k

/-- Unfolded definition of the ordered type-$B$ Bell number `orderedBellB`. -/
theorem orderedBellB_def (n : ℕ) :
    orderedBellB n = ∑ k ∈ Finset.range (n + 1), 2 ^ k * k.factorial * stirlingB n k := by
  rfl

/-- Base evaluation `B_0^{B,o} = 1`. -/
@[simp]
theorem orderedBellB_zero : orderedBellB 0 = 1 := by
  simp [orderedBellB_def]

/-- Total count of ordered set partitions of `[n]` of type $B$ across all `0 ≤ k ≤ n` equals
`orderedBellB n`. -/
theorem card_sigma_typeBOrderedPartition_eq_orderedBellB (n : ℕ) :
    Fintype.card (Σ k : Fin (n + 1), Combinatorics.TypeBOrderedPartition n k.val) =
      orderedBellB n := by
  rw [Fintype.card_sigma, orderedBellB_def,
    Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (Combinatorics.TypeBOrderedPartition n k))]
  refine Finset.sum_congr rfl fun k _ ↦ card_orderedSetPartitions_typeB n k

/-- The `n`-th ordered Bell polynomial of type $B$ evaluated at `x : R`, defined by
`B_n^{B,o}(x) = ∑_{k=0}^n 2^k * k! * S^B(n, k) * x ^ k`. -/
noncomputable def orderedBellBPoly {R : Type*} [Semiring R] (n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), (2 ^ k * k.factorial * stirlingB n k : R) * x ^ k

/-- Unfolded definition of the ordered type-$B$ Bell polynomial `orderedBellBPoly`. -/
theorem orderedBellBPoly_def {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    orderedBellBPoly n x =
      ∑ k ∈ Finset.range (n + 1), (2 ^ k * k.factorial * stirlingB n k : R) * x ^ k := by
  rfl

/-- Base evaluation `B_0^{B,o}(x) = 1`. -/
@[simp]
theorem orderedBellBPoly_zero {R : Type*} [Semiring R] (x : R) :
    orderedBellBPoly 0 x = 1 := by
  simp [orderedBellBPoly_def]

/-- Evaluating the `n`-th ordered type-$B$ Bell polynomial at `x = 1` recovers
`(orderedBellB n : R)`. -/
@[simp]
theorem orderedBellBPoly_one {R : Type*} [Semiring R] (n : ℕ) :
    orderedBellBPoly n (1 : R) = (orderedBellB n : R) := by
  simp [orderedBellBPoly_def, orderedBellB_def]

/-- Small-index evaluation `B_1^B = 2`. -/
theorem bellB_one : bellB 1 = 2 := by
  simp [bellB_def, Finset.sum_range_succ]

/-- Small-index evaluation `B_2^B = 6`. -/
theorem bellB_two : bellB 2 = 6 := by
  simp [bellB_def, Finset.sum_range_succ, stirlingB_two_one]

/-- Small-index evaluation `B_3^B = 24`. -/
theorem bellB_three : bellB 3 = 24 := by
  simp [bellB_def, Finset.sum_range_succ, stirlingB_three_one, stirlingB_three_two]

/-- Small-index evaluation `B_1^{B,o} = 3`. -/
theorem orderedBellB_one : orderedBellB 1 = 3 := by
  simp [orderedBellB_def, Finset.sum_range_succ, Nat.factorial]

/-- Small-index evaluation `B_2^{B,o} = 17`. -/
theorem orderedBellB_two : orderedBellB 2 = 17 := by
  simp [orderedBellB_def, Finset.sum_range_succ, stirlingB_two_one, Nat.factorial]

/-- Small-index evaluation `B_3^{B,o} = 147`. -/
theorem orderedBellB_three : orderedBellB 3 = 147 := by
  simp [orderedBellB_def, Finset.sum_range_succ, stirlingB_three_one, stirlingB_three_two,
    Nat.factorial]

/-! ### Shared type-$B$ falling-factorial polynomial basis -/

/-- The type-$B$ falling factorials `(X)^B_k = descPochhammerB R k` form an `R`-basis of `R[X]`
over any nontrivial commutative ring `R`. -/
noncomputable def descPochhammerBBasis (R : Type*) [CommRing R] [Nontrivial R] :
    Module.Basis ℕ R R[X] :=
  basisOfMonicNatDegree (descPochhammerB R)
    (monic_descPochhammerB R) (natDegree_descPochhammerB R)

/-- Unfolded definition of `descPochhammerBBasis R` in terms of `basisOfMonicNatDegree`. -/
theorem descPochhammerBBasis_def (R : Type*) [CommRing R] [Nontrivial R] :
    descPochhammerBBasis R =
      basisOfMonicNatDegree (descPochhammerB R)
        (monic_descPochhammerB R) (natDegree_descPochhammerB R) := by
  rfl

/-- Evaluation of `descPochhammerBBasis R` at index `k`. -/
@[simp]
theorem descPochhammerBBasis_apply (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    descPochhammerBBasis R k = descPochhammerB R k := by
  simp [descPochhammerBBasis]

/-- The first `n + 1` type-$B$ falling-factorial polynomials `(X)^B_0, ..., (X)^B_n` span the
submodule `Polynomial.degreeLE R n` of polynomials of degree at most `n`. -/
theorem span_descPochhammerB_range_eq_degreeLE (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    Submodule.span R (descPochhammerB R '' (Finset.range (n + 1) : Set ℕ)) = degreeLE R n :=
  span_image_range_eq_degreeLE (descPochhammerB R)
    (monic_descPochhammerB R) (natDegree_descPochhammerB R) n

end Papers.arxiv_2406_16393
