module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brindle, "Combinatorial
   interpretation of the Schlesinger–Zudilin stuffle product", arXiv:2409.16966,
   https://arxiv.org/abs/2409.16966, DOI: https://doi.org/10.1016/j.jcta.2025.106103. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_16966/README.md.
-/

public import PaperLib.NumberTheory.SchlesingerZudilin.Algebra
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Young.Partitions

/-!
# Marked Partitions, Horizontal Block Pairing, and Minimal-Block Decomposition

This module formalizes marked partitions, their horizontal-block decomposition, their admissible
Schlesinger–Zudilin word types, the noncommutative associative pairing $\Phi$, the partition
stuffle multiplicity $m_{W_1, W_2; \widehat{p}}$, and the minimal-block peeling operations used in
the combinatorial proof of the Schlesinger–Zudilin stuffle formula, in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2409_16966.isCornerRow`, `Papers.arxiv_2409_16966.IsDistinctRowMarking`,
  `Papers.arxiv_2409_16966.IsDistinctColMarking`, `Papers.arxiv_2409_16966.MarkedPartition`:
  corner rows, distinct row and column markings on `YoungDiagram`, and the canonical
  `MarkedPartition` carrier with `size`, `toPartition`, and `conjugateMarkedPartition`.
- `Papers.arxiv_2409_16966.HorizontalBlock`,
  `Papers.arxiv_2409_16966.MarkedPartitionBlockData`,
  `Papers.arxiv_2409_16966.markedPartitionBlocksEquiv`:
  horizontal slices of a marked Young diagram and the exact bijection between `MarkedPartition` and
  strictly width-decreasing lists of `HorizontalBlock`s equipped with global column markings.
- `Papers.arxiv_2409_16966.rowMarkType`, `Papers.arxiv_2409_16966.colMarkType`,
  `Papers.arxiv_2409_16966.mpType`, `Papers.arxiv_2409_16966.markedPartitionsOfType`,
  `Papers.arxiv_2409_16966.card_markedPartitionsOfType_size`:
  row/column marking types, admissible word type $W(\widehat{p}) \in \mathcal{U}^{\ast,\circ}$,
  compatibility with conjugation and Schlesinger–Zudilin duality $\tau$, and the exact finite
  partition-block binomial count of marked partitions of a given word type and size.
- `Papers.arxiv_2409_16966.phi`, `Papers.arxiv_2409_16966.phi_assoc`,
  `Papers.arxiv_2409_16966.partitionStuffleMult`:
  horizontal-block pairing $\Phi(\widehat{p}_1, \widehat{p}_2)$, associativity, non-commutativity,
  shape/column-marking symmetry, and the finite preimage count $m_{W_1, W_2; \widehat{p}}$.
- `Papers.arxiv_2409_16966.smPart`, `Papers.arxiv_2409_16966.minColMarks`,
  `Papers.arxiv_2409_16966.dropMinBlock`, `Papers.arxiv_2409_16966.minBlock`,
  `Papers.arxiv_2409_16966.eraseColMarks`:
  minimal-block peeling operations $(\widehat{p})_{-1}$ and $(\widehat{p})_1$, reconstruction
  $\Phi((\widehat{p})_{-1}, (\widehat{p})_1) = \widehat{p}$, right-block word compatibility, and
  concrete verifications of the paper's diagrams.

## Source correspondence

Corresponds to `Brindle_Rev2_Paper.tex`:
- Section 1 (marked partitions, Example 1.2, Definition 1.3, Proposition 1.4, Definition 1.5,
  Remark 1.6, Example 1.7, Definition 1.8)
- Section 3 (Definition 3.1, Example 3.2, Remark 3.3)

## Formalization Notes

None in the definitions, remarks, proposition, or examples formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2409_16966

open SchlesingerZudilin

/-! ### Section 1: Corners, Distinct Markings, and `MarkedPartition` -/

/-- A 0-indexed row `i` of a Young diagram `μ` is a corner row if it lies in the diagram and is
strictly longer than the next row `i + 1` (i.e., `i` is the lowest row of its positive length). -/
def isCornerRow (μ : YoungDiagram) (i : ℕ) : Prop :=
  i < μ.colLen 0 ∧ μ.rowLen (i + 1) < μ.rowLen i

@[simp, grind =]
lemma isCornerRow_iff (μ : YoungDiagram) (i : ℕ) :
    isCornerRow μ i ↔ i < μ.colLen 0 ∧ μ.rowLen (i + 1) < μ.rowLen i := Iff.rfl

instance instDecidablePredIsCornerRow (μ : YoungDiagram) : DecidablePred (isCornerRow μ) :=
  fun i ↦ by rw [isCornerRow_iff]; infer_instance

private lemma rowLen_pos_of_lt_colLen_zero {μ : YoungDiagram} {i : ℕ} (hi : i < μ.colLen 0) :
    0 < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)

private lemma colLen_pos_of_lt_rowLen_zero {μ : YoungDiagram} {j : ℕ} (hj : j < μ.rowLen 0) :
    0 < μ.colLen j :=
  YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)

lemma isCornerRow_colLen_sub_one {μ : YoungDiagram} (hμ : 0 < μ.colLen 0) :
    isCornerRow μ (μ.colLen 0 - 1) := by
  refine ⟨Nat.sub_lt hμ Nat.one_pos, ?_⟩
  rw [Nat.sub_add_cancel hμ, YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl]
  exact rowLen_pos_of_lt_colLen_zero (Nat.sub_lt hμ Nat.one_pos)

/-- A finite set `R` of 0-indexed row indices is a distinct row marking of `μ` if every marked row
lies in `μ` and every corner row of `μ` is marked. -/
def IsDistinctRowMarking (μ : YoungDiagram) (R : Finset ℕ) : Prop :=
  (∀ i ∈ R, i < μ.colLen 0) ∧ ∀ i < μ.colLen 0, μ.rowLen (i + 1) < μ.rowLen i → i ∈ R

@[simp, grind =]
lemma isDistinctRowMarking_iff (μ : YoungDiagram) (R : Finset ℕ) :
    IsDistinctRowMarking μ R ↔
      (∀ i ∈ R, i < μ.colLen 0) ∧ ∀ i < μ.colLen 0, μ.rowLen (i + 1) < μ.rowLen i → i ∈ R :=
  Iff.rfl

instance instDecidableIsDistinctRowMarking (μ : YoungDiagram) (R : Finset ℕ) :
    Decidable (IsDistinctRowMarking μ R) :=
  decidable_of_iff
    ((∀ i ∈ R, i < μ.colLen 0) ∧
      ∀ i ∈ Finset.range (μ.colLen 0), μ.rowLen (i + 1) < μ.rowLen i → i ∈ R)
    (by simp [isDistinctRowMarking_iff])

lemma isDistinctRowMarking_bot_iff {R : Finset ℕ} :
    IsDistinctRowMarking ⊥ R ↔ R = ∅ := by
  rw [isDistinctRowMarking_iff, YoungDiagram.colLen_bot]
  exact ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ Nat.not_lt_zero i (h.1 i hi),
    by rintro rfl; simp⟩

/-- A finite set `C` of 0-indexed column indices is a distinct column marking of `μ` if it is a
distinct row marking of the conjugate (transposed) Young diagram `μ.transpose`. -/
def IsDistinctColMarking (μ : YoungDiagram) (C : Finset ℕ) : Prop :=
  IsDistinctRowMarking μ.transpose C

lemma isDistinctColMarking_def (μ : YoungDiagram) (C : Finset ℕ) :
    IsDistinctColMarking μ C = IsDistinctRowMarking μ.transpose C := rfl

instance instDecidableIsDistinctColMarking (μ : YoungDiagram) (C : Finset ℕ) :
    Decidable (IsDistinctColMarking μ C) :=
  inferInstanceAs (Decidable (IsDistinctRowMarking μ.transpose C))

lemma isDistinctColMarking_iff_colLen {μ : YoungDiagram} {C : Finset ℕ} :
    IsDistinctColMarking μ C ↔
      (∀ j ∈ C, j < μ.rowLen 0) ∧ ∀ j < μ.rowLen 0, μ.colLen (j + 1) < μ.colLen j → j ∈ C := by
  simp [IsDistinctColMarking, IsDistinctRowMarking]

/-- Characterization of distinct column markings directly in terms of row lengths: every marked
column is bounded by `μ.rowLen 0`, and for every corner row `i` of `μ`, the rightmost column
`μ.rowLen i - 1` of that row is marked. -/
theorem isDistinctColMarking_iff {μ : YoungDiagram} {C : Finset ℕ} :
    IsDistinctColMarking μ C ↔
      (∀ j ∈ C, j < μ.rowLen 0) ∧
        ∀ i < μ.colLen 0, μ.rowLen (i + 1) < μ.rowLen i → μ.rowLen i - 1 ∈ C := by
  rw [isDistinctColMarking_iff_colLen]
  refine and_congr_right fun _ ↦ ⟨fun hcol i hi hlt ↦ ?_, fun hrow j hj hlt ↦ ?_⟩
  · have hpos : 0 < μ.rowLen i := rowLen_pos_of_lt_colLen_zero hi
    let j := μ.rowLen i - 1
    have hj0 : j < μ.rowLen 0 :=
      lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) (μ.rowLen_anti 0 i (Nat.zero_le i))
    have hij_in : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_lt hpos Nat.one_pos)
    have hi_lt_col : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij_in
    have hij1_out : (i, j + 1) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen, Nat.sub_add_cancel hpos]; exact lt_irrefl _
    have hcol1_le : μ.colLen (j + 1) ≤ i :=
      Nat.le_of_not_lt (mt YoungDiagram.mem_iff_lt_colLen.mpr hij1_out)
    exact hcol j hj0 (lt_of_le_of_lt hcol1_le hi_lt_col)
  · have hpos : 0 < μ.colLen j := colLen_pos_of_lt_rowLen_zero hj
    let i := μ.colLen j - 1
    have hi0 : i < μ.colLen 0 :=
      lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) (μ.colLen_anti 0 j (Nat.zero_le j))
    have hij_in : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.one_pos)
    have hj_lt_row : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij_in
    have hij1_out : (i, j + 1) ∉ μ := by rw [YoungDiagram.mem_iff_lt_colLen]; omega
    have hrow_eq : μ.rowLen i = j + 1 :=
      le_antisymm (Nat.le_of_not_lt (mt YoungDiagram.mem_iff_lt_rowLen.mpr hij1_out)) hj_lt_row
    have hi1j_out : (i + 1, j) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_colLen, Nat.sub_add_cancel hpos]; exact lt_irrefl _
    have hrow1_le : μ.rowLen (i + 1) ≤ j :=
      Nat.le_of_not_lt (mt YoungDiagram.mem_iff_lt_rowLen.mpr hi1j_out)
    have hmem := hrow i hi0 (by omega)
    rwa [hrow_eq, Nat.add_sub_cancel] at hmem

lemma isDistinctColMarking_bot_iff {C : Finset ℕ} :
    IsDistinctColMarking ⊥ C ↔ C = ∅ := by
  have htr : (⊥ : YoungDiagram).transpose = ⊥ := by ext x; simp
  rw [IsDistinctColMarking, htr, isDistinctRowMarking_bot_iff]

/-- A marked partition consists of a Young diagram together with a distinct row marking and a
distinct column marking (both 0-indexed). -/
@[ext]
structure MarkedPartition where
  /-- Underlying Young diagram of the marked partition. -/
  diagram : YoungDiagram
  /-- 0-indexed marked rows of `diagram`. -/
  rowMarks : Finset ℕ
  /-- 0-indexed marked columns of `diagram`. -/
  colMarks : Finset ℕ
  /-- Every marked row lies in `diagram` and every corner row is marked. -/
  isDistinctRow : IsDistinctRowMarking diagram rowMarks
  /-- Every marked column lies in `diagram` and every corner column is marked. -/
  isDistinctCol : IsDistinctColMarking diagram colMarks

instance instDecidableEqMarkedPartition : DecidableEq MarkedPartition := fun p q ↦
  decidable_of_iff (p.diagram.cells = q.diagram.cells ∧ p.rowMarks = q.rowMarks ∧
      p.colMarks = q.colMarks)
    ⟨fun ⟨hd, hr, hc⟩ ↦ MarkedPartition.ext (YoungDiagram.ext hd) hr hc,
      fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- The unique empty marked partition of `0`. -/
def emptyMarkedPartition : MarkedPartition where
  diagram := ⊥
  rowMarks := ∅
  colMarks := ∅
  isDistinctRow := by exact isDistinctRowMarking_bot_iff.mpr rfl
  isDistinctCol := by exact isDistinctColMarking_bot_iff.mpr rfl

instance instEmptyCollectionMarkedPartition : EmptyCollection MarkedPartition :=
  ⟨emptyMarkedPartition⟩

instance instInhabitedMarkedPartition : Inhabited MarkedPartition := ⟨∅⟩

@[simp] lemma empty_diagram : (∅ : MarkedPartition).diagram = ⊥ := rfl
@[simp] lemma empty_rowMarks : (∅ : MarkedPartition).rowMarks = ∅ := rfl
@[simp] lemma empty_colMarks : (∅ : MarkedPartition).colMarks = ∅ := rfl
@[simp] lemma emptyMarkedPartition_eq_empty : emptyMarkedPartition = ∅ := rfl

lemma diagram_eq_bot_iff {p : MarkedPartition} : p.diagram = ⊥ ↔ p = ∅ :=
  ⟨fun h ↦ MarkedPartition.ext h (isDistinctRowMarking_bot_iff.mp (h ▸ p.isDistinctRow))
    (isDistinctColMarking_bot_iff.mp (h ▸ p.isDistinctCol)), fun h ↦ by simp [h]⟩

lemma colLen_zero_eq_zero_iff {μ : YoungDiagram} : μ.colLen 0 = 0 ↔ μ = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
  exact fun hij ↦ by have := YoungDiagram.lt_colLen_zero_of_mem hij; omega

lemma rowLen_zero_eq_zero_iff {μ : YoungDiagram} : μ.rowLen 0 = 0 ↔ μ = ⊥ := by
  rw [← YoungDiagram.colLen_transpose, colLen_zero_eq_zero_iff,
    YoungDiagram.transpose_eq_iff_eq_transpose]
  have htr : (⊥ : YoungDiagram).transpose = ⊥ := by ext x; simp
  rw [htr]

/-- Total number of cells partitioned by a marked partition. -/
def MarkedPartition.size (p : MarkedPartition) : ℕ := p.diagram.card

lemma MarkedPartition.size_def (p : MarkedPartition) : p.size = p.diagram.card := rfl

@[simp] lemma size_empty : (∅ : MarkedPartition).size = 0 := rfl

lemma size_eq_zero_iff {p : MarkedPartition} : p.size = 0 ↔ p = ∅ := by
  rw [MarkedPartition.size_def, Finset.card_eq_zero, ← YoungDiagram.cells_bot,
    ← YoungDiagram.ext_iff, diagram_eq_bot_iff]

lemma size_pos_iff {p : MarkedPartition} : 0 < p.size ↔ p ≠ ∅ :=
  Nat.pos_iff_ne_zero.trans (not_congr size_eq_zero_iff)

/-- Underlying integer partition of `p.size` associated to a marked partition `p`. -/
def MarkedPartition.toPartition (p : MarkedPartition) : p.size.Partition :=
  TauCeti.shapePartition p.diagram

/-- Underlying integer partition of `N` when `p.size = N`. -/
def MarkedPartition.toPartitionOfSize (p : MarkedPartition) {N : ℕ} (h : p.size = N) :
    N.Partition :=
  p.diagram.toPartition h

@[simp]
lemma toPartitionOfSize_rfl (p : MarkedPartition) :
    p.toPartitionOfSize rfl = p.toPartition :=
  TauCeti.toPartition_eq_shapePartition p.diagram

/-- Conjugate (transposed) marked partition obtained by transposing the Young diagram and swapping
row and column markings. -/
def conjugateMarkedPartition (p : MarkedPartition) : MarkedPartition where
  diagram := p.diagram.transpose
  rowMarks := p.colMarks
  colMarks := p.rowMarks
  isDistinctRow := by exact p.isDistinctCol
  isDistinctCol := by
    rw [IsDistinctColMarking, YoungDiagram.transpose_transpose]
    exact p.isDistinctRow

@[simp]
lemma conjugateMarkedPartition_diagram (p : MarkedPartition) :
    (conjugateMarkedPartition p).diagram = p.diagram.transpose := rfl

@[simp]
lemma conjugateMarkedPartition_rowMarks (p : MarkedPartition) :
    (conjugateMarkedPartition p).rowMarks = p.colMarks := rfl

@[simp]
lemma conjugateMarkedPartition_colMarks (p : MarkedPartition) :
    (conjugateMarkedPartition p).colMarks = p.rowMarks := rfl

theorem conjugateMarkedPartition_involutive : Function.Involutive conjugateMarkedPartition :=
  fun p ↦ by ext1 <;> simp

@[simp]
lemma conjugateMarkedPartition_conjugateMarkedPartition (p : MarkedPartition) :
    conjugateMarkedPartition (conjugateMarkedPartition p) = p :=
  conjugateMarkedPartition_involutive p

@[simp]
lemma conjugateMarkedPartition_empty : conjugateMarkedPartition ∅ = ∅ := by
  ext1
  · ext x; simp
  · rfl
  · rfl

@[simp]
lemma size_conjugateMarkedPartition (p : MarkedPartition) :
    (conjugateMarkedPartition p).size = p.size :=
  YoungDiagram.card_transpose p.diagram

/-- Finite set of all marked partitions having a fixed underlying Young diagram `μ`. -/
def markedPartitionsOfDiagram (μ : YoungDiagram) : Finset MarkedPartition :=
  let rows := ((Finset.range (μ.colLen 0)).powerset).subtype (IsDistinctRowMarking μ)
  let cols := ((Finset.range (μ.rowLen 0)).powerset).subtype (IsDistinctColMarking μ)
  (rows ×ˢ cols).map
    ⟨fun rc ↦ ⟨μ, rc.1.1, rc.2.1, rc.1.2, rc.2.2⟩,
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h ↦ by
        injection h with _ hr hc
        exact Prod.ext (Subtype.ext hr) (Subtype.ext hc)⟩

@[simp]
lemma mem_markedPartitionsOfDiagram {μ : YoungDiagram} {p : MarkedPartition} :
    p ∈ markedPartitionsOfDiagram μ ↔ p.diagram = μ := by
  simp only [markedPartitionsOfDiagram, Finset.mem_map, Finset.mem_product, Finset.mem_subtype,
    Finset.mem_powerset, Finset.subset_iff, Finset.mem_range]
  refine ⟨fun ⟨_, _, h⟩ ↦ by subst h; rfl, fun h ↦ ?_⟩
  subst h
  exact ⟨(⟨p.rowMarks, p.isDistinctRow⟩, ⟨p.colMarks, p.isDistinctCol⟩),
    ⟨p.isDistinctRow.1, (isDistinctColMarking_iff.mp p.isDistinctCol).1⟩, rfl⟩

/-- Finite set of all marked partitions of exact size `N`. -/
def markedPartitionsOfSizeFinset (N : ℕ) : Finset MarkedPartition :=
  (Finset.univ : Finset N.Partition).biUnion fun ν ↦
    markedPartitionsOfDiagram (YoungDiagram.ofPartition ν)

@[simp]
lemma mem_markedPartitionsOfSizeFinset {N : ℕ} {p : MarkedPartition} :
    p ∈ markedPartitionsOfSizeFinset N ↔ p.size = N := by
  simp only [markedPartitionsOfSizeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_markedPartitionsOfDiagram]
  exact ⟨fun ⟨ν, hν⟩ ↦ by rw [MarkedPartition.size_def, hν, YoungDiagram.card_ofPartition],
    fun h ↦ ⟨p.diagram.toPartition h, (YoungDiagram.ofPartition_toPartition h).symm⟩⟩

/-- Finite set of all marked partitions of size at most `N`. -/
def markedPartitionsLeSizeFinset (N : ℕ) : Finset MarkedPartition :=
  (Finset.range (N + 1)).biUnion markedPartitionsOfSizeFinset

@[simp]
lemma mem_markedPartitionsLeSizeFinset {N : ℕ} {p : MarkedPartition} :
    p ∈ markedPartitionsLeSizeFinset N ↔ p.size ≤ N := by
  simp only [markedPartitionsLeSizeFinset, Finset.mem_biUnion, Finset.mem_range,
    mem_markedPartitionsOfSizeFinset]
  exact ⟨fun ⟨k, hk, hpk⟩ ↦ by omega, fun h ↦ ⟨p.size, by omega, rfl⟩⟩

lemma finite_markedPartitions_size_eq (N : ℕ) : {p : MarkedPartition | p.size = N}.Finite :=
  (markedPartitionsOfSizeFinset N).finite_toSet.subset fun _ hp ↦
    mem_markedPartitionsOfSizeFinset.mpr hp

lemma finite_markedPartitions_size_le (N : ℕ) : {p : MarkedPartition | p.size ≤ N}.Finite :=
  (markedPartitionsLeSizeFinset N).finite_toSet.subset fun _ hp ↦
    mem_markedPartitionsLeSizeFinset.mpr hp

/-! ### Section 2: Horizontal Blocks, Block Decomposition Bijection, and Word Type -/

/-- Shift every index in a finite set `S` downward by `d` (`x ↦ d + x`). -/
def shiftFinset (d : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (d + ·)

@[simp]
lemma mem_shiftFinset {d x : ℕ} {S : Finset ℕ} :
    x ∈ shiftFinset d S ↔ ∃ y ∈ S, d + y = x :=
  Finset.mem_image

@[simp]
lemma card_shiftFinset (d : ℕ) (S : Finset ℕ) : (shiftFinset d S).card = S.card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_left_cancel h

@[simp] lemma shiftFinset_empty (d : ℕ) : shiftFinset d ∅ = ∅ := rfl

@[simp]
lemma shiftFinset_zero (S : Finset ℕ) : shiftFinset 0 S = S := by ext x; simp

lemma shiftFinset_shiftFinset (d₁ d₂ : ℕ) (S : Finset ℕ) :
    shiftFinset d₁ (shiftFinset d₂ S) = shiftFinset (d₁ + d₂) S := by
  ext x; simp only [mem_shiftFinset]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, Nat.add_assoc d₁ d₂ z⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨d₂ + z, ⟨z, hz, rfl⟩, (Nat.add_assoc d₁ d₂ z).symm⟩

lemma shiftFinset_union (d : ℕ) (S₁ S₂ : Finset ℕ) :
    shiftFinset d (S₁ ∪ S₂) = shiftFinset d S₁ ∪ shiftFinset d S₂ :=
  Finset.image_union _ _

/-- Unshift indices `≥ d` in `S` upward by `d` (`x ↦ x - d` for `d ≤ x`). -/
def unshiftFinset (d : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S.filter (d ≤ ·)).image (· - d)

@[simp]
lemma mem_unshiftFinset {d x : ℕ} {S : Finset ℕ} :
    x ∈ unshiftFinset d S ↔ d + x ∈ S := by
  simp only [unshiftFinset, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨y, ⟨hy, hle⟩, heq⟩ ↦ by rwa [← heq, Nat.add_sub_of_le hle],
    fun hx ↦ ⟨d + x, ⟨hx, Nat.le_add_right d x⟩, Nat.add_sub_cancel_left d x⟩⟩

lemma filter_lt_union_shift_unshift (d : ℕ) (S : Finset ℕ) :
    S.filter (· < d) ∪ shiftFinset d (unshiftFinset d S) = S := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter, mem_shiftFinset, mem_unshiftFinset]
  by_cases h : x < d
  · refine ⟨fun hx ↦ ?_, fun hx ↦ Or.inl ⟨hx, h⟩⟩
    rcases hx with ⟨hx, _⟩ | ⟨y, _, rfl⟩
    · exact hx
    · omega
  · refine ⟨fun hx ↦ ?_, fun hx ↦ Or.inr ⟨x - d, by rwa [Nat.add_sub_of_le (le_of_not_gt h)],
        Nat.add_sub_of_le (le_of_not_gt h)⟩⟩
    rcases hx with ⟨_, hlt⟩ | ⟨y, hy, rfl⟩
    · exact absurd hlt h
    · exact hy

private lemma filter_lt_union_shift_eq {d : ℕ} {S₁ S₂ : Finset ℕ} (h₁ : ∀ x ∈ S₁, x < d) :
    (S₁ ∪ shiftFinset d S₂).filter (· < d) = S₁ := by
  ext x; simp only [Finset.mem_filter, Finset.mem_union, mem_shiftFinset]
  refine ⟨?_, fun hx ↦ ⟨Or.inl hx, h₁ x hx⟩⟩
  rintro ⟨hx | ⟨y, _, rfl⟩, hlt⟩
  · exact hx
  · omega

private lemma unshift_union_shift_eq {d : ℕ} {S₁ S₂ : Finset ℕ} (h₁ : ∀ x ∈ S₁, x < d) :
    unshiftFinset d (S₁ ∪ shiftFinset d S₂) = S₂ := by
  ext x; simp only [mem_unshiftFinset, Finset.mem_union, mem_shiftFinset]
  refine ⟨?_, fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
  rintro (hx | ⟨y, hy, heq⟩)
  · exact absurd (h₁ _ hx) (by omega)
  · exact Nat.add_left_cancel heq ▸ hy

/-- A horizontal block of a marked partition: a maximal contiguous slice of rows of common positive
width `len` and positive multiplicity `height`, together with 0-indexed local row markings in
`{0, ..., height - 1}` including the bottom row `height - 1`. -/
@[ext]
structure HorizontalBlock where
  /-- Common row length `m_j > 0` of every row in the block. -/
  len : ℕ
  /-- Number of rows `n_j > 0` in the block. -/
  height : ℕ
  /-- Marked 0-indexed row offsets in `{0, ..., height - 1}`. -/
  rowMarks : Finset ℕ
  /-- Row width is positive. -/
  len_pos : 0 < len
  /-- Row multiplicity is positive. -/
  height_pos : 0 < height
  /-- Every local row mark is bounded by `height`. -/
  rowMarks_lt : ∀ r ∈ rowMarks, r < height
  /-- The lowest row of the block is marked. -/
  bottom_mem : height - 1 ∈ rowMarks

instance instDecidableEqHorizontalBlock : DecidableEq HorizontalBlock := fun a b ↦
  decidable_of_iff (a.len = b.len ∧ a.height = b.height ∧ a.rowMarks = b.rowMarks)
    ⟨fun ⟨hl, hh, hr⟩ ↦ HorizontalBlock.ext hl hh hr, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

lemma HorizontalBlock.rowMarks_nonempty (b : HorizontalBlock) : b.rowMarks.Nonempty :=
  ⟨b.height - 1, b.bottom_mem⟩

lemma HorizontalBlock.card_rowMarks_pos (b : HorizontalBlock) : 0 < b.rowMarks.card :=
  b.rowMarks_nonempty.card_pos

lemma HorizontalBlock.card_rowMarks_le_height (b : HorizontalBlock) :
    b.rowMarks.card ≤ b.height :=
  (Finset.card_le_card fun r hr ↦ Finset.mem_range.mpr (b.rowMarks_lt r hr)).trans_eq
    (Finset.card_range b.height)

/-- Row-length list obtained by concatenating `b.height` copies of `b.len` for each block. -/
def blocksRowLens (bs : List HorizontalBlock) : List ℕ :=
  bs.flatMap fun b ↦ List.replicate b.height b.len

@[simp] lemma blocksRowLens_nil : blocksRowLens [] = [] := rfl

@[simp]
lemma blocksRowLens_cons (b : HorizontalBlock) (bs : List HorizontalBlock) :
    blocksRowLens (b :: bs) = List.replicate b.height b.len ++ blocksRowLens bs := rfl

lemma blocksRowLens_append (bs₁ bs₂ : List HorizontalBlock) :
    blocksRowLens (bs₁ ++ bs₂) = blocksRowLens bs₁ ++ blocksRowLens bs₂ :=
  List.flatMap_append

/-- Total number of rows across a list of horizontal blocks. -/
def blocksHeight (bs : List HorizontalBlock) : ℕ :=
  (bs.map HorizontalBlock.height).sum

lemma blocksHeight_def (bs : List HorizontalBlock) :
    blocksHeight bs = (bs.map HorizontalBlock.height).sum := rfl

lemma blocksHeight_map_of_height {bs : List HorizontalBlock} {f : HorizontalBlock → HorizontalBlock}
    (hf : ∀ b, (f b).height = b.height) :
    blocksHeight (bs.map f) = blocksHeight bs := by
  simp only [blocksHeight_def, List.map_map]
  congr 1
  exact List.map_congr_left fun b _ ↦ hf b

@[simp] lemma blocksHeight_nil : blocksHeight [] = 0 := rfl

@[simp]
lemma blocksHeight_cons (b : HorizontalBlock) (bs : List HorizontalBlock) :
    blocksHeight (b :: bs) = b.height + blocksHeight bs := rfl

@[simp]
lemma length_blocksRowLens (bs : List HorizontalBlock) :
    (blocksRowLens bs).length = blocksHeight bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

@[simp]
lemma sum_blocksRowLens (bs : List HorizontalBlock) :
    (blocksRowLens bs).sum = (bs.map fun b ↦ b.len * b.height).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih, mul_comm]

/-- Top row width of a list of horizontal blocks (`0` on `[]`, head width on `b :: bs`). -/
def blocksTopWidth : List HorizontalBlock → ℕ
  | [] => 0
  | b :: _ => b.len

@[simp] lemma blocksTopWidth_nil : blocksTopWidth [] = 0 := rfl
@[simp] lemma blocksTopWidth_cons (b : HorizontalBlock) (bs : List HorizontalBlock) :
    blocksTopWidth (b :: bs) = b.len := rfl

/-- Global 0-indexed row markings assembled from a list of horizontal blocks. -/
def blocksGlobalRowMarks : List HorizontalBlock → Finset ℕ
  | [] => ∅
  | b :: bs => b.rowMarks ∪ shiftFinset b.height (blocksGlobalRowMarks bs)

@[simp] lemma blocksGlobalRowMarks_nil : blocksGlobalRowMarks [] = ∅ := rfl

@[simp]
lemma blocksGlobalRowMarks_cons (b : HorizontalBlock) (bs : List HorizontalBlock) :
    blocksGlobalRowMarks (b :: bs) =
      b.rowMarks ∪ shiftFinset b.height (blocksGlobalRowMarks bs) := rfl

lemma blocksGlobalRowMarks_lt (bs : List HorizontalBlock) :
    ∀ i ∈ blocksGlobalRowMarks bs, i < blocksHeight bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro i hi
    simp only [blocksGlobalRowMarks_cons, Finset.mem_union, mem_shiftFinset] at hi
    rcases hi with hr | ⟨y, hy, rfl⟩
    · exact lt_of_lt_of_le (b.rowMarks_lt i hr) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (ih y hy) b.height

lemma isChain_len_iff_pairwise (bs : List HorizontalBlock) :
    bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) ↔
      bs.Pairwise (fun b₁ b₂ ↦ b₂.len < b₁.len) := by
  have : IsTrans HorizontalBlock (fun b₁ b₂ ↦ b₂.len < b₁.len) :=
    ⟨fun _ _ _ h₁₂ h₂₃ ↦ lt_trans h₂₃ h₁₂⟩
  exact List.isChain_iff_pairwise

lemma blocksRowLens_pos (bs : List HorizontalBlock) :
    ∀ x ∈ blocksRowLens bs, 0 < x := by
  intro x hx
  rw [blocksRowLens, List.mem_flatMap] at hx
  rcases hx with ⟨b, _, hx⟩
  rw [List.mem_replicate] at hx
  exact hx.2 ▸ b.len_pos

lemma blocksRowLens_lt_of_pairwise {b : HorizontalBlock} {bs : List HorizontalBlock}
    (h : (b :: bs).Pairwise (fun b₁ b₂ ↦ b₂.len < b₁.len)) :
    ∀ x ∈ blocksRowLens bs, x < b.len := by
  rw [List.pairwise_cons] at h
  intro x hx
  rw [blocksRowLens, List.mem_flatMap] at hx
  rcases hx with ⟨b', hb', hx⟩
  rw [List.mem_replicate] at hx
  exact hx.2 ▸ h.1 b' hb'

lemma blocksRowLens_sortedGE {bs : List HorizontalBlock}
    (hbs : bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len)) :
    (blocksRowLens bs).SortedGE := by
  rw [isChain_len_iff_pairwise] at hbs
  apply List.Pairwise.sortedGE
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hlt := blocksRowLens_lt_of_pairwise hbs
    rw [List.pairwise_cons] at hbs
    rw [blocksRowLens_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hbs.2, fun x hx y hy ↦ ?_⟩
    rw [List.mem_replicate] at hx
    exact le_of_lt (hx.2 ▸ hlt y hy)

lemma getD_blocksRowLens_zero (bs : List HorizontalBlock) :
    (blocksRowLens bs).getD 0 0 = blocksTopWidth bs := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero b.height_pos.ne'
    simp [hk]

private lemma getD_replicate_append_lt {m h i : ℕ} (L : List ℕ) (hi : i < h) :
    (List.replicate h m ++ L).getD i 0 = m := by
  have hlen : i < (List.replicate h m ++ L).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_append_left (by simp [hi]),
    List.getElem_replicate]

private lemma getD_replicate_append_ge {m h i : ℕ} (L : List ℕ) (hi : h ≤ i) :
    (List.replicate h m ++ L).getD i 0 = L.getD (i - h) 0 := by
  by_cases hlt : i - h < L.length
  · have hlen : i < (List.replicate h m ++ L).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_append_right (by simp [hi]),
      List.getD_eq_getElem _ _ hlt]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private lemma blocksGlobalRowMarks_corner {bs : List HorizontalBlock}
    (hbs : bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len)) :
    ∀ i < (blocksRowLens bs).length,
      (blocksRowLens bs).getD (i + 1) 0 < (blocksRowLens bs).getD i 0 →
        i ∈ blocksGlobalRowMarks bs := by
  rw [isChain_len_iff_pairwise] at hbs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.pairwise_cons] at hbs
    intro i hi hdrop
    rw [blocksRowLens_cons] at hi hdrop
    simp only [blocksGlobalRowMarks_cons, Finset.mem_union]
    by_cases hib : i + 1 < b.height
    · rw [getD_replicate_append_lt _ hib, getD_replicate_append_lt _ (by omega)] at hdrop
      exact absurd hdrop (lt_irrefl _)
    · by_cases hi_eq : i < b.height
      · exact Or.inl ((show i = b.height - 1 by omega) ▸ b.bottom_mem)
      · refine Or.inr (mem_shiftFinset.mpr ⟨i - b.height, ?_, by omega⟩)
        apply ih hbs.2 (i - b.height)
          (by simp only [List.length_append, List.length_replicate] at hi; omega)
        rw [getD_replicate_append_ge _ (by omega), getD_replicate_append_ge _ (by omega)] at hdrop
        rwa [show i + 1 - b.height = i - b.height + 1 by omega] at hdrop

private lemma blocksCornerLen_mem {bs : List HorizontalBlock}
    (hbs : bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len)) :
    ∀ i < (blocksRowLens bs).length,
      (blocksRowLens bs).getD (i + 1) 0 < (blocksRowLens bs).getD i 0 →
        ∃ b ∈ bs, b.len = (blocksRowLens bs).getD i 0 := by
  rw [isChain_len_iff_pairwise] at hbs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.pairwise_cons] at hbs
    intro i hi hdrop
    rw [blocksRowLens_cons] at hi hdrop ⊢
    by_cases hi_lt : i < b.height
    · exact ⟨b, List.mem_cons_self, (getD_replicate_append_lt _ hi_lt).symm⟩
    · rw [getD_replicate_append_ge _ (by omega)] at hdrop ⊢
      rw [getD_replicate_append_ge _ (by omega),
        show i + 1 - b.height = i - b.height + 1 by omega] at hdrop
      obtain ⟨b', hb', hlen⟩ := ih hbs.2 (i - b.height)
        (by simp only [List.length_append, List.length_replicate] at hi; omega) hdrop
      exact ⟨b', List.mem_cons_of_mem b hb', hlen⟩

/-- Block-level data equivalent to a `MarkedPartition`: a strictly width-decreasing list of
`HorizontalBlock`s together with global 0-indexed column markings bounded by top width and
marking `b.len - 1` for every block `b`. -/
@[ext]
structure MarkedPartitionBlockData where
  /-- Horizontal blocks ordered from top (widest) to bottom (narrowest). -/
  blocks : List HorizontalBlock
  /-- Global 0-indexed column markings. -/
  colMarks : Finset ℕ
  /-- Block widths are strictly decreasing from top to bottom. -/
  chain_len : blocks.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len)
  /-- Every marked column is bounded by the top block width. -/
  colMarks_lt : ∀ j ∈ colMarks, j < blocksTopWidth blocks
  /-- For every horizontal block, its rightmost column `b.len - 1` is marked. -/
  colMarks_corner : ∀ b ∈ blocks, b.len - 1 ∈ colMarks

/-- Construct a `MarkedPartition` from its `MarkedPartitionBlockData`. -/
def markedPartitionOfBlocks (d : MarkedPartitionBlockData) : MarkedPartition where
  diagram := YoungDiagram.ofRowLens (blocksRowLens d.blocks) (blocksRowLens_sortedGE d.chain_len)
  rowMarks := blocksGlobalRowMarks d.blocks
  colMarks := d.colMarks
  isDistinctRow := by
    have hrl : (YoungDiagram.ofRowLens (blocksRowLens d.blocks)
        (blocksRowLens_sortedGE d.chain_len)).rowLens = blocksRowLens d.blocks :=
      YoungDiagram.rowLens_ofRowLens_eq_self (blocksRowLens_pos d.blocks)
    have hcl : (YoungDiagram.ofRowLens (blocksRowLens d.blocks)
        (blocksRowLens_sortedGE d.chain_len)).colLen 0 = (blocksRowLens d.blocks).length := by
      rw [← YoungDiagram.length_rowLens, hrl]
    refine ⟨fun i hi ↦ ?_, fun i hi hlt ↦ ?_⟩
    · rw [hcl, length_blocksRowLens]
      exact blocksGlobalRowMarks_lt d.blocks i hi
    · rw [hcl] at hi
      rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, hrl] at hlt
      exact blocksGlobalRowMarks_corner d.chain_len i hi hlt
  isDistinctCol := by
    have hrl : (YoungDiagram.ofRowLens (blocksRowLens d.blocks)
        (blocksRowLens_sortedGE d.chain_len)).rowLens = blocksRowLens d.blocks :=
      YoungDiagram.rowLens_ofRowLens_eq_self (blocksRowLens_pos d.blocks)
    have hcl : (YoungDiagram.ofRowLens (blocksRowLens d.blocks)
        (blocksRowLens_sortedGE d.chain_len)).colLen 0 = (blocksRowLens d.blocks).length := by
      rw [← YoungDiagram.length_rowLens, hrl]
    rw [isDistinctColMarking_iff]
    refine ⟨fun j hj ↦ ?_, fun i hi hlt ↦ ?_⟩
    · rw [← YoungDiagram.getD_rowLens, hrl, getD_blocksRowLens_zero]
      exact d.colMarks_lt j hj
    · rw [hcl] at hi
      rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, hrl] at hlt
      rw [← YoungDiagram.getD_rowLens, hrl]
      obtain ⟨b, hb, hlen⟩ := blocksCornerLen_mem d.chain_len i hi hlt
      rw [← hlen]
      exact d.colMarks_corner b hb

@[simp]
lemma markedPartitionOfBlocks_diagram (d : MarkedPartitionBlockData) :
    (markedPartitionOfBlocks d).diagram =
      YoungDiagram.ofRowLens (blocksRowLens d.blocks) (blocksRowLens_sortedGE d.chain_len) := rfl

@[simp]
lemma markedPartitionOfBlocks_rowMarks (d : MarkedPartitionBlockData) :
    (markedPartitionOfBlocks d).rowMarks = blocksGlobalRowMarks d.blocks := rfl

@[simp]
lemma markedPartitionOfBlocks_colMarks (d : MarkedPartitionBlockData) :
    (markedPartitionOfBlocks d).colMarks = d.colMarks := rfl

lemma sortedGE_cons_replicate_drop (m : ℕ) (rest : List ℕ)
    (hsort : (m :: rest).SortedGE) :
    (m :: rest) = List.replicate ((m :: rest).count m) m ++
        (m :: rest).drop ((m :: rest).count m) ∧
      ∀ x ∈ (m :: rest).drop ((m :: rest).count m), x < m := by
  induction rest with
  | nil => simp
  | cons m₂ rest ih =>
    have hpw_cons := List.pairwise_cons.mp hsort.pairwise
    have hm₂_le : m₂ ≤ m := hpw_cons.1 m₂ List.mem_cons_self
    by_cases heq : m₂ = m
    · subst heq
      obtain ⟨hrep, hlt⟩ := ih hpw_cons.2.sortedGE
      have hcnt : (m₂ :: m₂ :: rest).count m₂ = (m₂ :: rest).count m₂ + 1 := List.count_cons_self
      rw [hcnt, List.replicate_succ, List.drop_succ_cons, List.cons_append]
      exact ⟨congrArg (m₂ :: ·) hrep, hlt⟩
    · have hm₂_lt : m₂ < m := lt_of_le_of_ne hm₂_le heq
      have hnotmem : m ∉ m₂ :: rest := fun hm ↦ by
        rcases List.mem_cons.mp hm with rfl | hr
        · exact heq rfl
        · have := (List.pairwise_cons.mp hpw_cons.2).1 m hr; omega
      have hcnt1 : (m :: m₂ :: rest).count m = 1 := by
        rw [List.count_cons_self, List.count_eq_zero.mpr hnotmem]
      rw [hcnt1]
      refine ⟨rfl, fun x hx ↦ ?_⟩
      simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons] at hx
      rcases hx with rfl | hr
      · exact hm₂_lt
      · exact lt_of_le_of_lt ((List.pairwise_cons.mp hpw_cons.2).1 x hr) hm₂_lt

/-- Auxiliary recursion extracting horizontal blocks from a sorted list of positive row lengths. -/
def rowsToBlocksAux (L : List ℕ) (R : Finset ℕ)
    (hsort : L.SortedGE) (hpos : ∀ x ∈ L, 0 < x)
    (hR_lt : ∀ i ∈ R, i < L.length)
    (hR_corner : ∀ i < L.length, L.getD (i + 1) 0 < L.getD i 0 → i ∈ R) :
    List HorizontalBlock :=
  match L with
  | [] => []
  | m :: rest =>
    let h := (m :: rest).count m
    have hh_pos : 0 < h := List.count_pos_iff.mpr List.mem_cons_self
    have hh_le : h ≤ (m :: rest).length := List.count_le_length
    have hsplit := sortedGE_cons_replicate_drop m rest hsort
    let L' := (m :: rest).drop h
    have hbot : h - 1 ∈ R := by
      apply hR_corner (h - 1) (by omega)
      have h1 : (m :: rest).getD (h - 1) 0 = m := by
        conv_lhs => rw [hsplit.1]
        exact getD_replicate_append_lt L' (by omega)
      have h2 : (m :: rest).getD (h - 1 + 1) 0 < m := by
        rw [Nat.sub_add_cancel hh_pos]
        conv_lhs => rw [hsplit.1]
        rw [getD_replicate_append_ge L' le_rfl, Nat.sub_self]
        cases hL' : L' with
        | nil => simp [hpos m List.mem_cons_self]
        | cons a as => simpa using hsplit.2 a (by simp [L', hL'] : a ∈ L')
      rwa [h1]
    let b : HorizontalBlock :=
      { len := m
        height := h
        rowMarks := R.filter (· < h)
        len_pos := hpos m List.mem_cons_self
        height_pos := hh_pos
        rowMarks_lt := fun _ hr ↦ (Finset.mem_filter.mp hr).2
        bottom_mem := Finset.mem_filter.mpr ⟨hbot, Nat.sub_lt hh_pos Nat.one_pos⟩ }
    have hsort' : L'.SortedGE := hsort.pairwise.drop.sortedGE
    have hpos' : ∀ x ∈ L', 0 < x := fun x hx ↦ hpos x (List.mem_of_mem_drop hx)
    have hR'_lt : ∀ i ∈ unshiftFinset h R, i < L'.length := by
      intro i hi
      have := hR_lt (h + i) (mem_unshiftFinset.mp hi)
      simp only [L', List.length_drop]; omega
    have hR'_corner : ∀ i < L'.length, L'.getD (i + 1) 0 < L'.getD i 0 →
        i ∈ unshiftFinset h R := by
      intro i hi hlt
      rw [mem_unshiftFinset]
      apply hR_corner (h + i) (by simp only [L', List.length_drop] at hi; omega)
      have hg1 : (m :: rest).getD (h + i) 0 = L'.getD i 0 := by
        conv_lhs => rw [hsplit.1]
        rw [getD_replicate_append_ge L' (by omega), Nat.add_sub_cancel_left]
      have hg2 : (m :: rest).getD (h + i + 1) 0 = L'.getD (i + 1) 0 := by
        conv_lhs => rw [hsplit.1]
        rw [getD_replicate_append_ge L' (by omega), show h + i + 1 - h = i + 1 by omega]
      rwa [hg1, hg2]
    b :: rowsToBlocksAux L' (unshiftFinset h R) hsort' hpos' hR'_lt hR'_corner
termination_by L.length
decreasing_by
  simp only [List.length_drop]
  omega

private lemma rowsToBlocksAux_spec (L : List ℕ) (R : Finset ℕ)
    (hsort : L.SortedGE) (hpos : ∀ x ∈ L, 0 < x)
    (hR_lt : ∀ i ∈ R, i < L.length)
    (hR_corner : ∀ i < L.length, L.getD (i + 1) 0 < L.getD i 0 → i ∈ R) :
    let bs := rowsToBlocksAux L R hsort hpos hR_lt hR_corner
    blocksRowLens bs = L ∧
      blocksGlobalRowMarks bs = R ∧
      bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L R with
  | _ n ih =>
    subst hlen
    cases L with
    | nil =>
      rw [rowsToBlocksAux.eq_def]
      refine ⟨rfl, ?_, List.isChain_nil⟩
      exact (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ Nat.not_lt_zero x (hR_lt x hx)).symm
    | cons m rest =>
      rw [rowsToBlocksAux.eq_def]
      dsimp only
      let h := (m :: rest).count m
      have hh_pos : 0 < h := List.count_pos_iff.mpr List.mem_cons_self
      have hh_le : h ≤ (m :: rest).length := List.count_le_length
      have hsplit := sortedGE_cons_replicate_drop m rest hsort
      let L' := (m :: rest).drop h
      have hlen' : L'.length < (m :: rest).length := by
        simp only [L', List.length_drop]; omega
      have hsort' : L'.SortedGE := hsort.pairwise.drop.sortedGE
      have hpos' : ∀ x ∈ L', 0 < x := fun x hx ↦ hpos x (List.mem_of_mem_drop hx)
      have hR'_lt : ∀ i ∈ unshiftFinset h R, i < L'.length := by
        intro i hi
        have := hR_lt (h + i) (mem_unshiftFinset.mp hi)
        simp only [L', List.length_drop]; omega
      have hR'_corner : ∀ i < L'.length, L'.getD (i + 1) 0 < L'.getD i 0 →
          i ∈ unshiftFinset h R := by
        intro i hi hlt
        rw [mem_unshiftFinset]
        apply hR_corner (h + i) (by simp only [L', List.length_drop] at hi; omega)
        have hg1 : (m :: rest).getD (h + i) 0 = L'.getD i 0 := by
          conv_lhs => rw [hsplit.1]
          rw [getD_replicate_append_ge L' (by omega), Nat.add_sub_cancel_left]
        have hg2 : (m :: rest).getD (h + i + 1) 0 = L'.getD (i + 1) 0 := by
          conv_lhs => rw [hsplit.1]
          rw [getD_replicate_append_ge L' (by omega), show h + i + 1 - h = i + 1 by omega]
        rwa [hg1, hg2]
      obtain ⟨hL', hR', hch'⟩ := ih L'.length hlen' L' (unshiftFinset h R)
        hsort' hpos' hR'_lt hR'_corner rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [blocksRowLens_cons, hL']
        exact hsplit.1.symm
      · rw [blocksGlobalRowMarks_cons, hR']
        exact filter_lt_union_shift_unshift h R
      · rw [List.isChain_cons]
        refine ⟨fun b₂ hb₂ ↦ ?_, hch'⟩
        have hb₂_in : b₂ ∈
            rowsToBlocksAux L' (unshiftFinset h R) hsort' hpos' hR'_lt hR'_corner :=
          List.mem_of_mem_head? hb₂
        have hb₂_mem : b₂.len ∈ blocksRowLens
            (rowsToBlocksAux L' (unshiftFinset h R) hsort' hpos' hR'_lt hR'_corner) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero b₂.height_pos.ne'
          rw [blocksRowLens, List.mem_flatMap]
          exact ⟨b₂, hb₂_in, by simp [hk]⟩
        rw [hL'] at hb₂_mem
        exact hsplit.2 b₂.len hb₂_mem

lemma blocks_eq_of_rowLens_rowMarks {bs₁ bs₂ : List HorizontalBlock}
    (hch₁ : bs₁.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len))
    (hch₂ : bs₂.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len))
    (hrl : blocksRowLens bs₁ = blocksRowLens bs₂)
    (hrm : blocksGlobalRowMarks bs₁ = blocksGlobalRowMarks bs₂) :
    bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons b₂ bs₂ =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero b₂.height_pos.ne'
      simp [blocksRowLens_cons, hk] at hrl
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero b₁.height_pos.ne'
      simp [blocksRowLens_cons, hk] at hrl
    | cons b₂ bs₂ =>
      have hpw₁ := (isChain_len_iff_pairwise (b₁ :: bs₁)).mp hch₁
      have hpw₂ := (isChain_len_iff_pairwise (b₂ :: bs₂)).mp hch₂
      have hlen_eq : b₁.len = b₂.len := by
        have := congrArg (fun l : List ℕ ↦ l.getD 0 0) hrl
        obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_succ_of_ne_zero b₁.height_pos.ne'
        obtain ⟨k₂, hk₂⟩ := Nat.exists_eq_succ_of_ne_zero b₂.height_pos.ne'
        simpa [blocksRowLens_cons, hk₁, hk₂] using this
      have hht_eq : b₁.height = b₂.height := by
        have hc := congrArg (List.count b₁.len) hrl
        have hn₁ : b₁.len ∉ blocksRowLens bs₁ := fun hm ↦
          lt_irrefl _ (blocksRowLens_lt_of_pairwise hpw₁ _ hm)
        have hn₂ : b₁.len ∉ blocksRowLens bs₂ := fun hm ↦
          lt_irrefl _ (hlen_eq ▸ blocksRowLens_lt_of_pairwise hpw₂ _ hm)
        rw [blocksRowLens_cons, List.count_append, List.count_replicate_self,
          List.count_eq_zero.mpr hn₁, add_zero, hlen_eq, blocksRowLens_cons, List.count_append,
          List.count_replicate_self, List.count_eq_zero.mpr (hlen_eq ▸ hn₂), add_zero] at hc
        exact hc
      have hrm_b : b₁.rowMarks = b₂.rowMarks := by
        have hf := congrArg (fun S : Finset ℕ ↦ S.filter (· < b₁.height)) hrm
        rw [blocksGlobalRowMarks_cons, filter_lt_union_shift_eq b₁.rowMarks_lt, hht_eq,
          blocksGlobalRowMarks_cons, filter_lt_union_shift_eq b₂.rowMarks_lt] at hf
        exact hf
      have hb_eq : b₁ = b₂ := HorizontalBlock.ext hlen_eq hht_eq hrm_b
      subst hb_eq
      have hrl' : blocksRowLens bs₁ = blocksRowLens bs₂ := by
        have hd := congrArg (List.drop b₁.height) hrl
        rwa [blocksRowLens_cons, List.drop_left' List.length_replicate,
          blocksRowLens_cons, List.drop_left' List.length_replicate] at hd
      have hrm' : blocksGlobalRowMarks bs₁ = blocksGlobalRowMarks bs₂ := by
        have hu := congrArg (unshiftFinset b₁.height) hrm
        rwa [blocksGlobalRowMarks_cons, unshift_union_shift_eq b₁.rowMarks_lt,
          blocksGlobalRowMarks_cons, unshift_union_shift_eq b₁.rowMarks_lt] at hu
      exact congrArg (b₁ :: ·) (ih hch₁.tail hch₂.tail hrl' hrm')

/-- Horizontal blocks of a marked partition `p`, ordered from widest to narrowest. -/
def toHorizontalBlocks (p : MarkedPartition) : List HorizontalBlock :=
  rowsToBlocksAux p.diagram.rowLens p.rowMarks
    p.diagram.rowLens_sorted p.diagram.pos_of_mem_rowLens
    (fun i hi ↦ by rw [YoungDiagram.length_rowLens]; exact p.isDistinctRow.1 i hi)
    (fun i hi hlt ↦ by
      rw [YoungDiagram.length_rowLens] at hi
      rw [YoungDiagram.getD_rowLens, YoungDiagram.getD_rowLens] at hlt
      exact p.isDistinctRow.2 i hi hlt)

lemma blocksRowLens_toHorizontalBlocks (p : MarkedPartition) :
    blocksRowLens (toHorizontalBlocks p) = p.diagram.rowLens := by
  dsimp only [toHorizontalBlocks]
  exact (rowsToBlocksAux_spec p.diagram.rowLens p.rowMarks _ _ _ _).1

lemma blocksGlobalRowMarks_toHorizontalBlocks (p : MarkedPartition) :
    blocksGlobalRowMarks (toHorizontalBlocks p) = p.rowMarks := by
  dsimp only [toHorizontalBlocks]
  exact (rowsToBlocksAux_spec p.diagram.rowLens p.rowMarks _ _ _ _).2.1

lemma chain_len_toHorizontalBlocks (p : MarkedPartition) :
    (toHorizontalBlocks p).IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) := by
  dsimp only [toHorizontalBlocks]
  exact (rowsToBlocksAux_spec p.diagram.rowLens p.rowMarks _ _ _ _).2.2

lemma blocksTopWidth_toHorizontalBlocks (p : MarkedPartition) :
    blocksTopWidth (toHorizontalBlocks p) = p.diagram.rowLen 0 := by
  rw [← getD_blocksRowLens_zero, blocksRowLens_toHorizontalBlocks, YoungDiagram.getD_rowLens]

lemma blocksHeight_toHorizontalBlocks (p : MarkedPartition) :
    blocksHeight (toHorizontalBlocks p) = p.diagram.colLen 0 := by
  rw [← length_blocksRowLens, blocksRowLens_toHorizontalBlocks, YoungDiagram.length_rowLens]

private lemma corner_mem_of_mem_blocks {bs : List HorizontalBlock}
    (hbs : bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len)) {b : HorizontalBlock} (hb : b ∈ bs) :
    ∃ i < (blocksRowLens bs).length,
      (blocksRowLens bs).getD (i + 1) 0 < (blocksRowLens bs).getD i 0 ∧
        (blocksRowLens bs).getD i 0 = b.len := by
  rw [isChain_len_iff_pairwise] at hbs
  induction bs with
  | nil => cases hb
  | cons b₀ bs ih =>
    have hlt_all := blocksRowLens_lt_of_pairwise hbs
    rw [List.pairwise_cons] at hbs
    rcases List.mem_cons.mp hb with rfl | hb'
    · refine ⟨b.height - 1, ?_, ?_, ?_⟩
      · rw [blocksRowLens_cons, List.length_append, List.length_replicate]
        exact lt_of_lt_of_le (Nat.sub_lt b.height_pos Nat.one_pos) (Nat.le_add_right _ _)
      · rw [blocksRowLens_cons, getD_replicate_append_lt _ (Nat.sub_lt b.height_pos Nat.one_pos),
          Nat.sub_add_cancel b.height_pos, getD_replicate_append_ge _ le_rfl, Nat.sub_self]
        cases hL : blocksRowLens bs with
        | nil => simp [b.len_pos]
        | cons a as => simpa using hlt_all a (by simp [hL])
      · rw [blocksRowLens_cons, getD_replicate_append_lt _ (Nat.sub_lt b.height_pos Nat.one_pos)]
    · obtain ⟨i, hi, hlt, heq⟩ := ih hbs.2 hb'
      refine ⟨b₀.height + i, ?_, ?_, ?_⟩
      · rw [blocksRowLens_cons, List.length_append, List.length_replicate]; omega
      · rw [blocksRowLens_cons, getD_replicate_append_ge _ (by omega),
          getD_replicate_append_ge _ (by omega)]
        simpa [show b₀.height + i + 1 - b₀.height = i + 1 by omega] using hlt
      · rw [blocksRowLens_cons, getD_replicate_append_ge _ (by omega)]
        simpa using heq

/-- Canonical equivalence between `MarkedPartition` and `MarkedPartitionBlockData`. -/
def markedPartitionBlocksEquiv : MarkedPartition ≃ MarkedPartitionBlockData where
  toFun p :=
    { blocks := toHorizontalBlocks p
      colMarks := p.colMarks
      chain_len := by exact chain_len_toHorizontalBlocks p
      colMarks_lt := by
        rw [blocksTopWidth_toHorizontalBlocks]
        exact (isDistinctColMarking_iff.mp p.isDistinctCol).1
      colMarks_corner := by
        intro b hb
        obtain ⟨i, hi, hlt, heq⟩ := corner_mem_of_mem_blocks (chain_len_toHorizontalBlocks p) hb
        rw [blocksRowLens_toHorizontalBlocks, YoungDiagram.length_rowLens] at hi
        rw [blocksRowLens_toHorizontalBlocks, YoungDiagram.getD_rowLens,
          YoungDiagram.getD_rowLens] at hlt
        rw [blocksRowLens_toHorizontalBlocks, YoungDiagram.getD_rowLens] at heq
        rw [← heq]
        exact (isDistinctColMarking_iff.mp p.isDistinctCol).2 i hi hlt }
  invFun := markedPartitionOfBlocks
  left_inv p := by
    refine MarkedPartition.ext ?_ (blocksGlobalRowMarks_toHorizontalBlocks p) rfl
    apply YoungDiagram.equivListRowLens.injective
    apply Subtype.ext
    change (YoungDiagram.ofRowLens (blocksRowLens (toHorizontalBlocks p))
      (blocksRowLens_sortedGE (chain_len_toHorizontalBlocks p))).rowLens = p.diagram.rowLens
    rw [YoungDiagram.rowLens_ofRowLens_eq_self
      (hw := blocksRowLens_sortedGE (chain_len_toHorizontalBlocks p)) (blocksRowLens_pos _),
      blocksRowLens_toHorizontalBlocks]
  right_inv d := by
    refine MarkedPartitionBlockData.ext ?_ rfl
    apply blocks_eq_of_rowLens_rowMarks
      (chain_len_toHorizontalBlocks (markedPartitionOfBlocks d)) d.chain_len
    · rw [blocksRowLens_toHorizontalBlocks]
      exact YoungDiagram.rowLens_ofRowLens_eq_self (hw := blocksRowLens_sortedGE d.chain_len)
        (blocksRowLens_pos d.blocks)
    · exact blocksGlobalRowMarks_toHorizontalBlocks (markedPartitionOfBlocks d)

@[simp]
lemma toHorizontalBlocks_empty : toHorizontalBlocks ∅ = [] := by
  apply blocks_eq_of_rowLens_rowMarks (chain_len_toHorizontalBlocks ∅) List.isChain_nil
  · rw [blocksRowLens_toHorizontalBlocks, empty_diagram, YoungDiagram.rowLens,
      YoungDiagram.colLen_bot]; rfl
  · rw [blocksGlobalRowMarks_toHorizontalBlocks, empty_rowMarks, blocksGlobalRowMarks_nil]

lemma toHorizontalBlocks_eq_nil_iff {p : MarkedPartition} :
    toHorizontalBlocks p = [] ↔ p = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← diagram_eq_bot_iff, ← colLen_zero_eq_zero_iff, ← blocksHeight_toHorizontalBlocks, h]
  rfl

@[simp]
lemma toHorizontalBlocks_markedPartitionOfBlocks (d : MarkedPartitionBlockData) :
    toHorizontalBlocks (markedPartitionOfBlocks d) = d.blocks := by
  change (markedPartitionBlocksEquiv (markedPartitionBlocksEquiv.symm d)).blocks = d.blocks
  rw [Equiv.apply_symm_apply]

lemma size_eq_sum_blocks (p : MarkedPartition) :
    p.size = ((toHorizontalBlocks p).map fun b ↦ b.len * b.height).sum := by
  rw [MarkedPartition.size_def, ← YoungDiagram.sum_rowLens_eq_card,
    ← blocksRowLens_toHorizontalBlocks, sum_blocksRowLens]

/-- Row-marking type `(k_1, ..., k_d)` of a marked partition, recording the number of marked rows
in each horizontal block from top to bottom. -/
def rowMarkType (p : MarkedPartition) : List ℕ :=
  (toHorizontalBlocks p).map fun b ↦ b.rowMarks.card

lemma rowMarkType_def (p : MarkedPartition) :
    rowMarkType p = (toHorizontalBlocks p).map (fun b ↦ b.rowMarks.card) := rfl

/-- Helper counting marked columns in each block interval `[m_{r+1}, m_r)`. -/
def colMarkCounts (C : Finset ℕ) : List HorizontalBlock → List ℕ
  | [] => []
  | b :: bs =>
      (C.filter fun j ↦ blocksTopWidth bs ≤ j ∧ j < b.len).card :: colMarkCounts C bs

@[simp] lemma colMarkCounts_nil (C : Finset ℕ) : colMarkCounts C [] = [] := rfl

@[simp]
lemma colMarkCounts_cons (C : Finset ℕ) (b : HorizontalBlock) (bs : List HorizontalBlock) :
    colMarkCounts C (b :: bs) =
      (C.filter fun j ↦ blocksTopWidth bs ≤ j ∧ j < b.len).card :: colMarkCounts C bs := rfl

@[simp]
lemma length_colMarkCounts (C : Finset ℕ) (bs : List HorizontalBlock) :
    (colMarkCounts C bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Column-marking type `(z_1, ..., z_d)` of a marked partition, where `z_r ≥ 1` counts the marked
columns in `[m_{r+1}, m_r)`. -/
def colMarkType (p : MarkedPartition) : List ℕ :=
  colMarkCounts p.colMarks (toHorizontalBlocks p)

lemma colMarkType_def (p : MarkedPartition) :
    colMarkType p = colMarkCounts p.colMarks (toHorizontalBlocks p) := rfl

@[simp] lemma rowMarkType_empty : rowMarkType ∅ = [] := by simp [rowMarkType]
@[simp] lemma colMarkType_empty : colMarkType ∅ = [] := by simp [colMarkType]

lemma blocksTopWidth_lt_of_chain {b : HorizontalBlock} {bs : List HorizontalBlock}
    (h : (b :: bs).IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len)) :
    blocksTopWidth bs < b.len := by
  cases bs with
  | nil => exact b.len_pos
  | cons b₂ bs => exact h.rel

private lemma colMarkCounts_pos_aux (C : Finset ℕ) :
    ∀ bs : List HorizontalBlock,
      bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) →
      (∀ b ∈ bs, b.len - 1 ∈ C) →
      ∀ z ∈ colMarkCounts C bs, 0 < z
  | [], _, _, _, hz => by simp at hz
  | b :: bs, hch, hcor, z, hz => by
    simp only [colMarkCounts_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · refine Finset.card_pos.mpr ⟨b.len - 1, Finset.mem_filter.mpr ⟨hcor b List.mem_cons_self,
        ?_, Nat.sub_lt b.len_pos Nat.one_pos⟩⟩
      have hlt := blocksTopWidth_lt_of_chain hch
      omega
    · exact colMarkCounts_pos_aux C bs hch.tail (fun b' hb' ↦ hcor b' (List.mem_cons_of_mem b hb'))
        z hz'

lemma colMarkCounts_pos_of_data (d : MarkedPartitionBlockData) :
    ∀ z ∈ colMarkCounts d.colMarks d.blocks, 0 < z :=
  colMarkCounts_pos_aux d.colMarks d.blocks d.chain_len d.colMarks_corner

/-- Auxiliary constructor extracting `(ℕ+ × ℕ)` word blocks `[(k_1, z_1 - 1), ..., (k_d, z_d - 1)]`
from `(colMarks, blocks)`. -/
def mpWordBlocksAux (C : Finset ℕ) : List HorizontalBlock → List (ℕ+ × ℕ)
  | [] => []
  | b :: bs =>
      let z := (C.filter fun j ↦ blocksTopWidth bs ≤ j ∧ j < b.len).card
      (⟨b.rowMarks.card, b.card_rowMarks_pos⟩, z - 1) :: mpWordBlocksAux C bs

@[simp] lemma mpWordBlocksAux_nil (C : Finset ℕ) : mpWordBlocksAux C [] = [] := rfl

@[simp]
lemma mpWordBlocksAux_cons (C : Finset ℕ) (b : HorizontalBlock) (bs : List HorizontalBlock) :
    mpWordBlocksAux C (b :: bs) =
      (⟨b.rowMarks.card, b.card_rowMarks_pos⟩,
        (C.filter fun j ↦ blocksTopWidth bs ≤ j ∧ j < b.len).card - 1) ::
        mpWordBlocksAux C bs := rfl

@[simp]
lemma length_mpWordBlocksAux (C : Finset ℕ) (bs : List HorizontalBlock) :
    (mpWordBlocksAux C bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Word-block list `[(k_1, z_1 - 1), ..., (k_d, z_d - 1)]` of a marked partition. -/
def mpWordBlocks (p : MarkedPartition) : List (ℕ+ × ℕ) :=
  mpWordBlocksAux p.colMarks (toHorizontalBlocks p)

lemma mpWordBlocks_def (p : MarkedPartition) :
    mpWordBlocks p = mpWordBlocksAux p.colMarks (toHorizontalBlocks p) := rfl

/-- Admissible Schlesinger–Zudilin word type $u_{k_1} u_0^{z_1 - 1} \cdots u_{k_d} u_0^{z_d - 1}
\in \mathcal{U}^{\ast,\circ}$ of a marked partition. -/
def mpType (p : MarkedPartition) : SZWord :=
  szWordOfBlocks (mpWordBlocks p)

lemma mpType_def (p : MarkedPartition) : mpType p = szWordOfBlocks (mpWordBlocks p) := rfl

lemma isAdmissibleSZWord_mpType (p : MarkedPartition) : IsAdmissibleSZWord (mpType p) :=
  isAdmissibleSZWord_szWordOfBlocks (mpWordBlocks p)

lemma szBlockEquiv_mpWordBlocks (p : MarkedPartition) :
    (szBlockEquiv (mpWordBlocks p)).1 = mpType p := rfl

@[simp] lemma mpWordBlocks_empty : mpWordBlocks ∅ = [] := by simp [mpWordBlocks]
@[simp] lemma mpType_empty : mpType ∅ = 1 := by simp [mpType_def]

@[simp]
lemma wordDepth_mpType (p : MarkedPartition) :
    wordDepth (mpType p) = (toHorizontalBlocks p).length := by
  rw [mpType_def, wordDepth_szWordOfBlocks, mpWordBlocks, length_mpWordBlocksAux]

theorem mpType_eq_one_iff {p : MarkedPartition} : mpType p = 1 ↔ p = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hd : wordDepth (mpType p) = 0 := by rw [h, wordDepth_one]
  rwa [wordDepth_mpType, List.length_eq_zero_iff, toHorizontalBlocks_eq_nil_iff] at hd

lemma map_fst_mpWordBlocks (p : MarkedPartition) :
    (mpWordBlocks p).map (fun kz ↦ kz.1.val) = rowMarkType p := by
  dsimp only [mpWordBlocks, rowMarkType]
  induction toHorizontalBlocks p with
  | nil => rfl
  | cons b bs ih => simp [ih]

private lemma map_snd_succ_mpWordBlocksAux (C : Finset ℕ) :
    ∀ bs : List HorizontalBlock, (∀ z ∈ colMarkCounts C bs, 0 < z) →
      (mpWordBlocksAux C bs).map (fun kz ↦ kz.2 + 1) = colMarkCounts C bs
  | [], _ => rfl
  | b :: bs, hpos => by
    have hz : 0 < (C.filter fun j ↦ blocksTopWidth bs ≤ j ∧ j < b.len).card :=
      hpos _ (by rw [colMarkCounts_cons]; exact List.mem_cons_self)
    simp only [mpWordBlocksAux_cons, List.map_cons, colMarkCounts_cons, Nat.sub_add_cancel hz]
    exact congrArg _ (map_snd_succ_mpWordBlocksAux C bs
      fun z hz' ↦ hpos z (by rw [colMarkCounts_cons]; exact List.mem_cons_of_mem _ hz'))

lemma map_snd_succ_mpWordBlocks (p : MarkedPartition) :
    (mpWordBlocks p).map (fun kz ↦ kz.2 + 1) = colMarkType p :=
  map_snd_succ_mpWordBlocksAux p.colMarks (toHorizontalBlocks p)
    (colMarkCounts_pos_of_data (markedPartitionBlocksEquiv p))

end Papers.arxiv_2409_16966
