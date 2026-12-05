module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonglun Cao, "On Hamiltonian Structures of
   Partial Difference Equations", arXiv:2404.02055 (v1), https://arxiv.org/abs/2404.02055.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ClusterAlgebra.Seed
public import PaperLib.Algebra.ClusterAlgebra.Subalgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Rat.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cluster Quivers, Locally-Finite Seeds, and Somos-4

This module formalizes Subsection 3.1 of Zhonglun Cao, *On Hamiltonian Structures of Partial
Difference Equations* (`arXiv:2404.02055v1`), under standard Lean axioms:

1. Locally-finite skew-symmetric integer matrices and matrix mutation (`Definition 3.1`), wrapping
   `TauCeti.matrixMutation` and proving equivalence with the paper's explicit formula.
2. Loopless, 2-cycle-free locally-finite multi-quivers on `Quiver`, the bijection with
   locally-finite skew-symmetric matrices, and the 3-step combinatorial quiver mutation
   (`Definition 3.2`–`3.3`), proving exact equivalence with matrix mutation.
3. Locally-finite seeds and cluster algebras on `TauCeti.ClusterSeed` (`Definition 3.4`–`3.6`),
   involutivity, positivity-at-1 specialization in `FractionRing (MvPolynomial I ℚ)`, and
   agreement with `TauCeti.ClusterSeed.mutate` and `TauCeti.ClusterSeed.clusterAlgebra` when
   `[Fintype I]`.
4. The Somos-4 cluster realization (`Example 3.1`, `\label{qui:somos4}`), proving cyclic quiver
   periodicity and containment of the entire Somos-4 sequence in the cluster algebra.

## Main declarations

* `Papers.«arxiv-2404.02055».IsSkewSymmetricMatrix`,
  `Papers.«arxiv-2404.02055».IsLocallyFiniteSkewMatrix`,
  `Papers.«arxiv-2404.02055».skewMatrixMutation`,
  `Papers.«arxiv-2404.02055».skewMatrixMutation_apply_paper`.
* `Papers.«arxiv-2404.02055».IsClusterQuiver`,
  `Papers.«arxiv-2404.02055».skewMatrixToQuiver`,
  `Papers.«arxiv-2404.02055».quiverToMatrix`,
  `Papers.«arxiv-2404.02055».quiverMutation`,
  `Papers.«arxiv-2404.02055».quiverToMatrix_quiverMutation`.
* `Papers.«arxiv-2404.02055».lfPosMonomial`, `Papers.«arxiv-2404.02055».lfNegMonomial`,
  `Papers.«arxiv-2404.02055».lfExchangeBinomial`, `Papers.«arxiv-2404.02055».lfSeedMutate`,
  `Papers.«arxiv-2404.02055».lfSeedMutateWord`, `Papers.«arxiv-2404.02055».lfClusterVariables`,
  `Papers.«arxiv-2404.02055».lfClusterAlgebra`, `Papers.«arxiv-2404.02055».IsPosAtOne`.
* `Papers.«arxiv-2404.02055».somos4Matrix`, `Papers.«arxiv-2404.02055».somos4Seed`,
  `Papers.«arxiv-2404.02055».somos4Seq`, `Papers.«arxiv-2404.02055».somos4Seq_recurrence`,
  `Papers.«arxiv-2404.02055».somos4Seq_mem_clusterVariables`,
  `Papers.«arxiv-2404.02055».somos4Seq_mem_clusterAlgebra`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2404_02055

section LocallyFiniteSkewMatrices

/-- A square integer matrix `B` is skew-symmetric if `B i j = -B j i` for all `i, j`. -/
def IsSkewSymmetricMatrix {I : Type*} (B : Matrix I I ℤ) : Prop :=
  ∀ i j : I, B i j = -B j i

theorem isSkewSymmetricMatrix_def {I : Type*} (B : Matrix I I ℤ) :
    IsSkewSymmetricMatrix B = ∀ i j : I, B i j = -B j i := by rfl

theorem isSkewSymmetricMatrix_iff {I : Type*} (B : Matrix I I ℤ) :
    IsSkewSymmetricMatrix B ↔ ∀ i j : I, B i j = -B j i := Iff.rfl

theorem IsSkewSymmetricMatrix.apply_self {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) (i : I) : B i i = 0 := by
  have h := hB i i; omega

theorem IsSkewSymmetricMatrix.isSkewSymmetrizer_one {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) : B.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := zero_lt_one
  mul_apply i j := by simp [hB i j]

theorem IsSkewSymmetricMatrix.neg {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) : IsSkewSymmetricMatrix (-B) := fun i j ↦ by simp [hB i j]

theorem IsSkewSymmetricMatrix.submatrix {I I' : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) (e : I' → I) :
    IsSkewSymmetricMatrix (B.submatrix e e) := fun i j ↦ hB (e i) (e j)

theorem IsSkewSymmetricMatrix.posPart_eq_negPart {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) (i j : I) : (B i j)⁺ = (B j i)⁻ := by
  rw [hB i j, posPart_neg]

theorem IsSkewSymmetricMatrix.negPart_eq_posPart {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) (i j : I) : (B i j)⁻ = (B j i)⁺ := by
  rw [hB i j, negPart_neg]

/-- An integer matrix `B` is locally finite if every column and every row has finite support. -/
def IsLocallyFiniteMatrix {I : Type*} (B : Matrix I I ℤ) : Prop :=
  (∀ j : I, { i : I | B i j ≠ 0 }.Finite) ∧ (∀ i : I, { j : I | B i j ≠ 0 }.Finite)

theorem isLocallyFiniteMatrix_def {I : Type*} (B : Matrix I I ℤ) :
    IsLocallyFiniteMatrix B =
      ((∀ j : I, { i : I | B i j ≠ 0 }.Finite) ∧
        (∀ i : I, { j : I | B i j ≠ 0 }.Finite)) := by rfl

theorem isLocallyFiniteMatrix_iff {I : Type*} (B : Matrix I I ℤ) :
    IsLocallyFiniteMatrix B ↔
      (∀ j : I, { i : I | B i j ≠ 0 }.Finite) ∧ (∀ i : I, { j : I | B i j ≠ 0 }.Finite) :=
  Iff.rfl

/-- A square integer matrix is locally-finite skew-symmetric if it is skew-symmetric and every
column (hence also every row) has finite support. -/
def IsLocallyFiniteSkewMatrix {I : Type*} (B : Matrix I I ℤ) : Prop :=
  IsSkewSymmetricMatrix B ∧ ∀ j : I, { i : I | B i j ≠ 0 }.Finite

theorem isLocallyFiniteSkewMatrix_def {I : Type*} (B : Matrix I I ℤ) :
    IsLocallyFiniteSkewMatrix B =
      (IsSkewSymmetricMatrix B ∧ ∀ j : I, { i : I | B i j ≠ 0 }.Finite) := by rfl

theorem isLocallyFiniteSkewMatrix_iff {I : Type*} (B : Matrix I I ℤ) :
    IsLocallyFiniteSkewMatrix B ↔
      IsSkewSymmetricMatrix B ∧ ∀ j : I, { i : I | B i j ≠ 0 }.Finite := Iff.rfl

theorem IsLocallyFiniteSkewMatrix.skew {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) : IsSkewSymmetricMatrix B := hB.1

theorem IsLocallyFiniteSkewMatrix.apply_self {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i : I) : B i i = 0 := hB.1.apply_self i

theorem IsLocallyFiniteSkewMatrix.colFinite {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (j : I) : { i : I | B i j ≠ 0 }.Finite := hB.2 j

theorem IsLocallyFiniteSkewMatrix.rowFinite {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i : I) : { j : I | B i j ≠ 0 }.Finite := by
  have heq : { j : I | B i j ≠ 0 } = { j : I | B j i ≠ 0 } := by ext j; simp [hB.skew i j]
  rw [heq]; exact hB.colFinite i

theorem IsLocallyFiniteSkewMatrix.isLocallyFiniteMatrix {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) : IsLocallyFiniteMatrix B :=
  ⟨hB.colFinite, hB.rowFinite⟩

theorem IsLocallyFiniteSkewMatrix.isSkewSymmetrizer_one {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) : B.IsSkewSymmetrizer (fun _ ↦ 1) :=
  hB.skew.isSkewSymmetrizer_one

theorem IsLocallyFiniteSkewMatrix.of_finite {I : Type*} [Finite I] {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) : IsLocallyFiniteSkewMatrix B :=
  ⟨hB, fun _ ↦ Set.toFinite _⟩

theorem IsLocallyFiniteSkewMatrix.of_isLocallyFiniteMatrix {I : Type*} {B : Matrix I I ℤ}
    (hskew : IsSkewSymmetricMatrix B) (hfin : IsLocallyFiniteMatrix B) :
    IsLocallyFiniteSkewMatrix B := ⟨hskew, hfin.1⟩

theorem IsLocallyFiniteSkewMatrix.neg {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) : IsLocallyFiniteSkewMatrix (-B) := by
  refine ⟨hB.skew.neg, fun j ↦ ?_⟩
  have heq : { i : I | (-B) i j ≠ 0 } = { i : I | B i j ≠ 0 } := by ext i; simp
  rw [heq]; exact hB.colFinite j

theorem IsLocallyFiniteSkewMatrix.reindex {I I' : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (e : I' ≃ I) :
    IsLocallyFiniteSkewMatrix (B.submatrix e e) := by
  refine ⟨hB.skew.submatrix e, fun j ↦ ?_⟩
  have hsub : { i : I' | (B.submatrix e e) i j ≠ 0 } = e ⁻¹' { i : I | B i (e j) ≠ 0 } := rfl
  rw [hsub]; exact (hB.colFinite (e j)).preimage e.injective.injOn

/-- Finite support of column `j` of a locally-finite skew-symmetric matrix `B`. -/
noncomputable def IsLocallyFiniteSkewMatrix.colSupport {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (j : I) : Finset I :=
  (hB.colFinite j).toFinset

theorem IsLocallyFiniteSkewMatrix.colSupport_def {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (j : I) :
    hB.colSupport j = (hB.colFinite j).toFinset := by rfl

@[simp]
theorem IsLocallyFiniteSkewMatrix.mem_colSupport {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i j : I) : i ∈ hB.colSupport j ↔ B i j ≠ 0 := by
  simp [colSupport_def]

/-- Finite support of positive entries in column `j` of `B`. -/
noncomputable def IsLocallyFiniteSkewMatrix.posColSupport {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (j : I) : Finset I :=
  ((hB.colFinite j).subset (t := { i : I | 0 < B i j }) fun _ h ↦ ne_of_gt h).toFinset

@[simp]
theorem IsLocallyFiniteSkewMatrix.mem_posColSupport {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i j : I) : i ∈ hB.posColSupport j ↔ 0 < B i j := by
  rw [posColSupport, Set.Finite.mem_toFinset]
  rfl

/-- Finite support of negative entries in column `j` of `B`. -/
noncomputable def IsLocallyFiniteSkewMatrix.negColSupport {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (j : I) : Finset I :=
  ((hB.colFinite j).subset (t := { i : I | B i j < 0 }) fun _ h ↦ ne_of_lt h).toFinset

@[simp]
theorem IsLocallyFiniteSkewMatrix.mem_negColSupport {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i j : I) : i ∈ hB.negColSupport j ↔ B i j < 0 := by
  rw [negColSupport, Set.Finite.mem_toFinset]
  rfl

/-- Finite support of row `i` of `B`. -/
noncomputable def IsLocallyFiniteSkewMatrix.rowSupport {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i : I) : Finset I :=
  (hB.rowFinite i).toFinset

@[simp]
theorem IsLocallyFiniteSkewMatrix.mem_rowSupport {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (i j : I) : j ∈ hB.rowSupport i ↔ B i j ≠ 0 := by
  rw [rowSupport, Set.Finite.mem_toFinset]
  rfl

theorem IsLocallyFiniteSkewMatrix.disjoint_posColSupport_negColSupport {I : Type*}
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (j : I) :
    Disjoint (hB.posColSupport j) (hB.negColSupport j) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [hB.mem_posColSupport] at hi1; rw [hB.mem_negColSupport] at hi2; omega

theorem IsLocallyFiniteSkewMatrix.posColSupport_union_negColSupport {I : Type*}
    {B : Matrix I I ℤ} [DecidableEq I] (hB : IsLocallyFiniteSkewMatrix B) (j : I) :
    hB.posColSupport j ∪ hB.negColSupport j = hB.colSupport j := by
  ext i; simp only [Finset.mem_union, mem_posColSupport, mem_negColSupport, mem_colSupport]; omega

theorem IsLocallyFiniteSkewMatrix.notMem_colSupport_self {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (k : I) : k ∉ hB.colSupport k := by
  simp [hB.apply_self k]

theorem IsLocallyFiniteSkewMatrix.notMem_posColSupport_self {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (k : I) : k ∉ hB.posColSupport k := by
  simp [hB.apply_self k]

theorem IsLocallyFiniteSkewMatrix.notMem_negColSupport_self {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) (k : I) : k ∉ hB.negColSupport k := by
  simp [hB.apply_self k]

theorem IsLocallyFiniteSkewMatrix.prod_posColSupport_eq_of_subset {I M : Type*} [CommMonoid M]
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I} {s : Finset I}
    (hs : hB.posColSupport k ⊆ s) (f : I → ℕ → M) (hf0 : ∀ i, f i 0 = 1) :
    ∏ i ∈ s, f i (B i k)⁺.toNat = ∏ i ∈ hB.posColSupport k, f i (B i k)⁺.toNat := by
  refine (Finset.prod_subset hs fun i _ hi ↦ ?_).symm
  rw [hB.mem_posColSupport, not_lt] at hi
  simp [posPart_eq_zero.mpr hi, hf0 i]

theorem IsLocallyFiniteSkewMatrix.prod_negColSupport_eq_of_subset {I M : Type*} [CommMonoid M]
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I} {s : Finset I}
    (hs : hB.negColSupport k ⊆ s) (f : I → ℕ → M) (hf0 : ∀ i, f i 0 = 1) :
    ∏ i ∈ s, f i (B i k)⁻.toNat = ∏ i ∈ hB.negColSupport k, f i (B i k)⁻.toNat := by
  refine (Finset.prod_subset hs fun i _ hi ↦ ?_).symm
  rw [hB.mem_negColSupport, not_lt] at hi
  simp [negPart_eq_zero.mpr hi, hf0 i]

theorem IsLocallyFiniteSkewMatrix.sum_colSupport_eq_of_subset {I M : Type*} [AddCommMonoid M]
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I} {s : Finset I}
    (hs : hB.colSupport k ⊆ s) (f : I → M) (hf0 : ∀ i, B i k = 0 → f i = 0) :
    ∑ i ∈ s, f i = ∑ i ∈ hB.colSupport k, f i := by
  refine (Finset.sum_subset hs fun i _ hi ↦ ?_).symm
  rw [hB.mem_colSupport, not_not] at hi
  exact hf0 i hi

/-- Square exchange matrix mutation at index `k`, wrapping `TauCeti.matrixMutation`
(`Definition 3.1`). -/
def skewMatrixMutation {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k : I) :
    Matrix I I ℤ :=
  TauCeti.matrixMutation (Function.Embedding.refl I) B k

theorem skewMatrixMutation_def {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k : I) :
    skewMatrixMutation B k = TauCeti.matrixMutation (Function.Embedding.refl I) B k := by rfl

@[simp]
theorem skewMatrixMutation_apply {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k i j : I) :
    skewMatrixMutation B k i j =
      if i = k ∨ j = k then -B i j
      else B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ := by
  rw [skewMatrixMutation_def, TauCeti.matrixMutation_apply]; rfl

theorem skewMatrixMutation_apply_row {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k j : I) :
    skewMatrixMutation B k k j = -B k j := by simp

theorem skewMatrixMutation_apply_col {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k i : I) :
    skewMatrixMutation B k i k = -B i k := by simp

theorem skewMatrixMutation_apply_of_ne {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) {k i j : I}
    (hi : i ≠ k) (hj : j ≠ k) :
    skewMatrixMutation B k i j = B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ := by
  simp [hi, hj]

/-- Equivalence between `skewMatrixMutation` and the literal `Definition 3.1` formula
`b'_{ij} = b_{ij} + b_{ik}[b_{kj}]_+ + [-b_{ik}]_+ b_{kj}` for `i, j ≠ k`. -/
theorem skewMatrixMutation_apply_paper {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (k i j : I) :
    skewMatrixMutation B k i j =
      if i = k ∨ j = k then -B i j
      else B i j + B i k * (B k j)⁺ + (B i k)⁻ * B k j := by
  rw [skewMatrixMutation_apply]
  split_ifs with h
  · rfl
  · have ha : B i k = (B i k)⁺ - (B i k)⁻ := (posPart_sub_negPart (B i k)).symm
    have hb : B k j = (B k j)⁺ - (B k j)⁻ := (posPart_sub_negPart (B k j)).symm
    have hcalc : B i k * (B k j)⁺ + (B i k)⁻ * B k j =
        (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ := by
      calc B i k * (B k j)⁺ + (B i k)⁻ * B k j
          = ((B i k)⁺ - (B i k)⁻) * (B k j)⁺ + (B i k)⁻ * ((B k j)⁺ - (B k j)⁻) := by
              conv_lhs => arg 1; arg 1; rw [ha]
              conv_lhs => arg 2; arg 2; rw [hb]
        _ = (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ := by ring
    linarith

@[simp]
theorem skewMatrixMutation_skewMatrixMutation {I : Type*} [DecidableEq I]
    (B : Matrix I I ℤ) (k : I) :
    skewMatrixMutation (skewMatrixMutation B k) k = B :=
  TauCeti.matrixMutation_matrixMutation (Function.Embedding.refl I) B k

theorem IsSkewSymmetricMatrix.skewMatrixMutation {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) (k : I) :
    IsSkewSymmetricMatrix (_root_.Papers.arxiv_2404_02055.skewMatrixMutation B k) := by
  have hs := hB.isSkewSymmetrizer_one.matrixMutation k
  intro i j
  simpa only [one_mul, _root_.Papers.arxiv_2404_02055.skewMatrixMutation_def] using
    hs.mul_apply i j

theorem IsLocallyFiniteSkewMatrix.skewMatrixMutation {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    IsLocallyFiniteSkewMatrix (_root_.Papers.arxiv_2404_02055.skewMatrixMutation B k) := by
  refine ⟨hB.skew.skewMatrixMutation k, fun j ↦ ?_⟩
  refine ((hB.colFinite j).union (hB.colFinite k)).subset fun i hi ↦ ?_
  change _root_.Papers.arxiv_2404_02055.skewMatrixMutation B k i j ≠ 0 at hi
  rw [_root_.Papers.arxiv_2404_02055.skewMatrixMutation_apply] at hi
  split_ifs at hi with hjk
  · exact Or.inl (by simpa using hi)
  · by_cases hij : B i j = 0
    · right; change B i k ≠ 0; intro hik; simp [hij, hik] at hi
    · exact Or.inl hij

theorem IsLocallyFiniteSkewMatrix.colSupport_skewMatrixMutation_subset {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k j : I) :
    (hB.skewMatrixMutation k).colSupport j ⊆ hB.colSupport j ∪ hB.colSupport k := by
  intro i hi
  rw [mem_colSupport] at hi
  rw [Finset.mem_union, mem_colSupport, mem_colSupport]
  rw [_root_.Papers.arxiv_2404_02055.skewMatrixMutation_apply] at hi
  split_ifs at hi with hjk
  · exact Or.inl (by simpa using hi)
  · by_cases hij : B i j = 0
    · right; intro hik; simp [hij, hik] at hi
    · exact Or.inl hij

theorem skewMatrixMutation_submatrix {I I' : Type*} [DecidableEq I] [DecidableEq I']
    (e : I' ≃ I) (B : Matrix I I ℤ) (k : I') :
    skewMatrixMutation (B.submatrix e e) k = (skewMatrixMutation B (e k)).submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, skewMatrixMutation_apply, Equiv.apply_eq_iff_eq]

end LocallyFiniteSkewMatrices

section ClusterQuivers

/-- A quiver `Q : Quiver I` is a cluster quiver (locally finite, loopless, 2-cycle-free
multi-quiver) (`Definition 3.2`). -/
@[mk_iff]
structure IsClusterQuiver {I : Type*} (Q : Quiver I) : Prop where
  /-- Only finitely many arrows connect any ordered pair of vertices. -/
  finite_hom : ∀ i j : I, Finite (Q.Hom i j)
  /-- There are no loops at any vertex. -/
  loopless : ∀ i : I, IsEmpty (Q.Hom i i)
  /-- There are no 2-cycles between distinct vertices. -/
  noTwoCycle : ∀ i j : I, Nonempty (Q.Hom i j) → IsEmpty (Q.Hom j i)
  /-- Every vertex has finitely many incident neighbors. -/
  locallyFinite : ∀ i : I, { j : I | Nonempty (Q.Hom i j) ∨ Nonempty (Q.Hom j i) }.Finite

theorem isClusterQuiver_def {I : Type*} (Q : Quiver I) :
    IsClusterQuiver Q ↔
      (∀ i j : I, Finite (Q.Hom i j)) ∧ (∀ i : I, IsEmpty (Q.Hom i i)) ∧
      (∀ i j : I, Nonempty (Q.Hom i j) → IsEmpty (Q.Hom j i)) ∧
      (∀ i : I, { j : I | Nonempty (Q.Hom i j) ∨ Nonempty (Q.Hom j i) }.Finite) :=
  isClusterQuiver_iff Q

/-- The quiver `Q(B)` associated to an integer matrix `B`, with `(B i j)⁺.toNat` arrows from `i`
to `j` (`Definition 3.2`). -/
@[instance_reducible]
def skewMatrixToQuiver {I : Type*} (B : Matrix I I ℤ) : Quiver I where
  Hom i j := Fin (B i j)⁺.toNat

theorem skewMatrixToQuiver_hom {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    (skewMatrixToQuiver B).Hom i j = Fin (B i j)⁺.toNat := by rfl

@[simp]
theorem natCard_skewMatrixToQuiver_hom {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    Nat.card ((skewMatrixToQuiver B).Hom i j) = (B i j)⁺.toNat := by
  rw [skewMatrixToQuiver_hom, Nat.card_fin]

private theorem pos_of_nonempty_fin_posPart {a : ℤ} (h : Nonempty (Fin a⁺.toNat)) : 0 < a := by
  obtain ⟨⟨m, hm⟩⟩ := h
  by_contra hle
  rw [not_lt] at hle
  rw [posPart_eq_zero.mpr hle] at hm
  omega

theorem isClusterQuiver_skewMatrixToQuiver {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) : IsClusterQuiver (skewMatrixToQuiver B) where
  finite_hom i j := by rw [skewMatrixToQuiver_hom]; infer_instance
  loopless i := by
    rw [skewMatrixToQuiver_hom, hB.apply_self i, posPart_zero]
    exact Fin.isEmpty'
  noTwoCycle i j hij := by
    rw [skewMatrixToQuiver_hom] at hij ⊢
    have hBij : 0 < B i j := pos_of_nonempty_fin_posPart hij
    have hBji : B j i ≤ 0 := by have := hB.skew i j; omega
    rw [posPart_eq_zero.mpr hBji]
    exact Fin.isEmpty'
  locallyFinite i := by
    refine (hB.colFinite i).subset fun j hj ↦ ?_
    change B j i ≠ 0
    rcases hj with h | h <;> obtain ⟨a⟩ := h <;> rw [skewMatrixToQuiver_hom] at a
    · have hBij : 0 < B i j := pos_of_nonempty_fin_posPart ⟨a⟩
      rw [hB.skew j i]; omega
    · have hBji : 0 < B j i := pos_of_nonempty_fin_posPart ⟨a⟩
      omega

/-- The skew-symmetric integer matrix associated to a quiver `Q` (`Definition 3.2`). -/
noncomputable def quiverToMatrix {I : Type*} (Q : Quiver I) : Matrix I I ℤ :=
  Matrix.of fun i j ↦ (Nat.card (Q.Hom i j) : ℤ) - (Nat.card (Q.Hom j i) : ℤ)

theorem quiverToMatrix_def {I : Type*} (Q : Quiver I) :
    quiverToMatrix Q =
      Matrix.of fun i j ↦ (Nat.card (Q.Hom i j) : ℤ) - (Nat.card (Q.Hom j i) : ℤ) := by rfl

@[simp]
theorem quiverToMatrix_apply {I : Type*} (Q : Quiver I) (i j : I) :
    quiverToMatrix Q i j = (Nat.card (Q.Hom i j) : ℤ) - (Nat.card (Q.Hom j i) : ℤ) := by rfl

theorem isSkewSymmetricMatrix_quiverToMatrix {I : Type*} (Q : Quiver I) :
    IsSkewSymmetricMatrix (quiverToMatrix Q) := fun i j ↦ by simp [quiverToMatrix_apply]

theorem isLocallyFiniteSkewMatrix_quiverToMatrix {I : Type*} {Q : Quiver I}
    (hQ : IsClusterQuiver Q) : IsLocallyFiniteSkewMatrix (quiverToMatrix Q) := by
  refine ⟨isSkewSymmetricMatrix_quiverToMatrix Q, fun j ↦ ?_⟩
  refine (hQ.locallyFinite j).subset fun i hi ↦ ?_
  change quiverToMatrix Q i j ≠ 0 at hi
  rw [quiverToMatrix_apply] at hi
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_or, not_nonempty_iff] at hnot
  have h1 : IsEmpty (Q.Hom i j) := hnot.2
  have h2 : IsEmpty (Q.Hom j i) := hnot.1
  simp [Nat.card_of_isEmpty] at hi

theorem posPart_toNat_quiverToMatrix {I : Type*} {Q : Quiver I} (hQ : IsClusterQuiver Q)
    (i j : I) : (quiverToMatrix Q i j)⁺.toNat = Nat.card (Q.Hom i j) := by
  rw [quiverToMatrix_apply]
  by_cases hij : Nonempty (Q.Hom i j)
  · have hji : IsEmpty (Q.Hom j i) := hQ.noTwoCycle i j hij
    simp only [Nat.card_of_isEmpty, CharP.cast_eq_zero, sub_zero]
    rw [posPart_eq_self.mpr (Int.natCast_nonneg _)]
    exact Int.toNat_natCast _
  · have hempty : IsEmpty (Q.Hom i j) := not_nonempty_iff.mp hij
    simp only [Nat.card_of_isEmpty, CharP.cast_eq_zero, zero_sub]
    have hle : -(Nat.card (Q.Hom j i) : ℤ) ≤ 0 := by omega
    rw [posPart_eq_zero.mpr hle]
    rfl

theorem negPart_toNat_quiverToMatrix {I : Type*} {Q : Quiver I} (hQ : IsClusterQuiver Q)
    (i j : I) : (quiverToMatrix Q i j)⁻.toNat = Nat.card (Q.Hom j i) := by
  rw [(isSkewSymmetricMatrix_quiverToMatrix Q).negPart_eq_posPart]
  exact posPart_toNat_quiverToMatrix hQ j i

/-- Round-trip bijection from skew-symmetric matrices to quivers and back (`Definition 3.2`). -/
@[simp]
theorem quiverToMatrix_skewMatrixToQuiver {I : Type*} {B : Matrix I I ℤ}
    (hB : IsSkewSymmetricMatrix B) :
    quiverToMatrix (skewMatrixToQuiver B) = B := by
  ext i j
  rw [quiverToMatrix_apply, natCard_skewMatrixToQuiver_hom, natCard_skewMatrixToQuiver_hom,
    ← hB.negPart_eq_posPart i j]
  have h3 : ((B i j)⁺.toNat : ℤ) = (B i j)⁺ := Int.toNat_of_nonneg (posPart_nonneg _)
  have h4 : ((B i j)⁻.toNat : ℤ) = (B i j)⁻ := Int.toNat_of_nonneg (negPart_nonneg _)
  rw [h3, h4, posPart_sub_negPart]

/-- Round-trip arrow multiplicity preservation for cluster quivers (`Definition 3.2`). -/
theorem natCard_skewMatrixToQuiver_quiverToMatrix {I : Type*} {Q : Quiver I}
    (hQ : IsClusterQuiver Q) (i j : I) :
    Nat.card ((skewMatrixToQuiver (quiverToMatrix Q)).Hom i j) = Nat.card (Q.Hom i j) := by
  rw [natCard_skewMatrixToQuiver_hom, posPart_toNat_quiverToMatrix hQ]

/-- Arrow-set equivalence witnessing the bijection `Q(B(Q)) ≃ Q` (`Definition 3.2`). -/
theorem exists_equiv_skewMatrixToQuiver_quiverToMatrix {I : Type*} {Q : Quiver I}
    (hQ : IsClusterQuiver Q) (i j : I) :
    Nonempty ((skewMatrixToQuiver (quiverToMatrix Q)).Hom i j ≃ Q.Hom i j) := by
  have : Finite (Q.Hom i j) := hQ.finite_hom i j
  rw [skewMatrixToQuiver_hom, posPart_toNat_quiverToMatrix hQ]
  by_cases h0 : Nat.card (Q.Hom i j) = 0
  · have hempty : IsEmpty (Q.Hom i j) := by
      rcases Nat.card_eq_zero.mp h0 with he | hinf
      · exact he
      · exact False.elim (@not_finite _ hinf ‹Finite (Q.Hom i j)›)
    have hfin : IsEmpty (Fin (Nat.card (Q.Hom i j))) := by rw [h0]; exact Fin.isEmpty'
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  · exact ⟨(Nat.equivFinOfCardPos h0).symm⟩

theorem eq_of_skewMatrixToQuiver_hom_equiv {I : Type*} {B₁ B₂ : Matrix I I ℤ}
    (hB₁ : IsSkewSymmetricMatrix B₁) (hB₂ : IsSkewSymmetricMatrix B₂)
    (heq : ∀ i j : I,
      Nonempty ((skewMatrixToQuiver B₁).Hom i j ≃ (skewMatrixToQuiver B₂).Hom i j)) :
    B₁ = B₂ := by
  rw [← quiverToMatrix_skewMatrixToQuiver hB₁, ← quiverToMatrix_skewMatrixToQuiver hB₂]
  ext i j
  simp only [quiverToMatrix_apply]
  obtain ⟨e₁⟩ := heq i j
  obtain ⟨e₂⟩ := heq j i
  rw [Nat.card_congr e₁, Nat.card_congr e₂]

/-- Step 1 of combinatorial quiver mutation (`Definition 3.3`): add `mult(i → k) * mult(k → j)` new
arrows `i → j` for all `i, j ≠ k`. -/
noncomputable def quiverStep1Mult {I : Type*} [DecidableEq I] (Q : Quiver I) (k i j : I) : ℕ :=
  if i ≠ k ∧ j ≠ k then
    Nat.card (Q.Hom i j) + Nat.card (Q.Hom i k) * Nat.card (Q.Hom k j)
  else
    Nat.card (Q.Hom i j)

theorem quiverStep1Mult_def {I : Type*} [DecidableEq I] (Q : Quiver I) (k i j : I) :
    quiverStep1Mult Q k i j =
      if i ≠ k ∧ j ≠ k then
        Nat.card (Q.Hom i j) + Nat.card (Q.Hom i k) * Nat.card (Q.Hom k j)
      else
        Nat.card (Q.Hom i j) := by rfl

/-- Step 2 of combinatorial quiver mutation (`Definition 3.3`): cancel opposing 2-cycles. -/
noncomputable def quiverStep2Mult {I : Type*} [DecidableEq I] (Q : Quiver I) (k i j : I) : ℕ :=
  quiverStep1Mult Q k i j - min (quiverStep1Mult Q k i j) (quiverStep1Mult Q k j i)

theorem quiverStep2Mult_def {I : Type*} [DecidableEq I] (Q : Quiver I) (k i j : I) :
    quiverStep2Mult Q k i j =
      quiverStep1Mult Q k i j - min (quiverStep1Mult Q k i j) (quiverStep1Mult Q k j i) := by
  rfl

private theorem sub_min_eq_sub (a b : ℕ) : a - min a b = a - b := by omega

/-- Step 3 of combinatorial quiver mutation (`Definition 3.3`): invert arrows incident to `k`. -/
noncomputable def quiverMutateMult {I : Type*} [DecidableEq I] (Q : Quiver I) (k i j : I) : ℕ :=
  if i = k ∨ j = k then quiverStep2Mult Q k j i else quiverStep2Mult Q k i j

theorem quiverMutateMult_def {I : Type*} [DecidableEq I] (Q : Quiver I) (k i j : I) :
    quiverMutateMult Q k i j =
      if i = k ∨ j = k then quiverStep2Mult Q k j i else quiverStep2Mult Q k i j := by rfl

/-- Combinatorial quiver mutation `\mu_k(Q)` (`Definition 3.3`). -/
@[instance_reducible]
noncomputable def quiverMutation {I : Type*} [DecidableEq I] (Q : Quiver I) (k : I) : Quiver I where
  Hom i j := Fin (quiverMutateMult Q k i j)

theorem quiverMutation_hom {I : Type*} [DecidableEq I] (Q : Quiver I) (k i j : I) :
    (quiverMutation Q k).Hom i j = Fin (quiverMutateMult Q k i j) := by rfl

@[simp]
theorem natCard_quiverMutation_hom {I : Type*} [DecidableEq I] (Q : Quiver I) (k i j : I) :
    Nat.card ((quiverMutation Q k).Hom i j) = quiverMutateMult Q k i j := by
  rw [quiverMutation_hom, Nat.card_fin]

private theorem quiverMutateMult_eq_zero_of_not_adj {I : Type*} [DecidableEq I] (Q : Quiver I)
    (k i j : I) (h1 : IsEmpty (Q.Hom i j)) (h2 : IsEmpty (Q.Hom j i))
    (h3 : IsEmpty (Q.Hom k j)) (h4 : IsEmpty (Q.Hom j k)) :
    quiverMutateMult Q k i j = 0 ∧ quiverMutateMult Q k j i = 0 := by
  have c1 : Nat.card (Q.Hom i j) = 0 := Nat.card_of_isEmpty
  have c2 : Nat.card (Q.Hom j i) = 0 := Nat.card_of_isEmpty
  have c3 : Nat.card (Q.Hom k j) = 0 := Nat.card_of_isEmpty
  have c4 : Nat.card (Q.Hom j k) = 0 := Nat.card_of_isEmpty
  have hs1 : quiverStep1Mult Q k i j = 0 := by
    rw [quiverStep1Mult_def, c1, c3, mul_zero, add_zero, ite_self]
  have hs2 : quiverStep1Mult Q k j i = 0 := by
    rw [quiverStep1Mult_def, c2, c4, zero_mul, add_zero, ite_self]
  rw [quiverMutateMult_def, quiverMutateMult_def, quiverStep2Mult_def, quiverStep2Mult_def,
    hs1, hs2]
  split_ifs <;> simp

theorem isClusterQuiver_quiverMutation {I : Type*} [DecidableEq I] {Q : Quiver I}
    (hQ : IsClusterQuiver Q) (k : I) : IsClusterQuiver (quiverMutation Q k) where
  finite_hom i j := by rw [quiverMutation_hom]; infer_instance
  loopless i := by
    rw [quiverMutation_hom]
    have hzero : quiverMutateMult Q k i i = 0 := by
      rw [quiverMutateMult_def, quiverStep2Mult_def, sub_min_eq_sub]
      split_ifs <;> omega
    rw [hzero]; exact Fin.isEmpty'
  noTwoCycle i j hij := by
    rw [quiverMutation_hom] at hij ⊢
    obtain ⟨⟨m, hm⟩⟩ := hij
    have hpos : 0 < quiverMutateMult Q k i j := by omega
    have hzero : quiverMutateMult Q k j i = 0 := by
      have hor : (j = k ∨ i = k) ↔ (i = k ∨ j = k) := or_comm
      simp only [quiverMutateMult_def, quiverStep2Mult_def, sub_min_eq_sub, hor] at hpos ⊢
      split_ifs at hpos ⊢ <;> omega
    rw [hzero]; exact Fin.isEmpty'
  locallyFinite i := by
    refine ((hQ.locallyFinite i).union (hQ.locallyFinite k)).subset fun j hj ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_nonempty_iff] at hnot
    obtain ⟨hz1, hz2⟩ := quiverMutateMult_eq_zero_of_not_adj Q k i j
      hnot.1.1 hnot.1.2 hnot.2.1 hnot.2.2
    rcases hj with h | h <;> obtain ⟨a⟩ := h <;> rw [quiverMutation_hom] at a
    · rw [hz1] at a; exact Fin.elim0 a
    · rw [hz2] at a; exact Fin.elim0 a

/-- Exact equivalence between combinatorial quiver mutation and skew-symmetric matrix mutation
(`Definition 3.1`–`3.3`). -/
theorem quiverToMatrix_quiverMutation {I : Type*} [DecidableEq I] {Q : Quiver I}
    (hQ : IsClusterQuiver Q) (k : I) :
    quiverToMatrix (quiverMutation Q k) = skewMatrixMutation (quiverToMatrix Q) k := by
  ext i j
  rw [quiverToMatrix_apply, natCard_quiverMutation_hom, natCard_quiverMutation_hom,
    skewMatrixMutation_apply]
  have hp : ∀ u v : I, (Nat.card (Q.Hom u v) : ℤ) = (quiverToMatrix Q u v)⁺ := fun u v ↦ by
    rw [← posPart_toNat_quiverToMatrix hQ u v, Int.toNat_of_nonneg (posPart_nonneg _)]
  by_cases hjk : i = k ∨ j = k
  · have hji : j = k ∨ i = k := hjk.symm
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hjk)), quiverMutateMult_def,
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hjk)), quiverMutateMult_def,
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hji)),
      quiverStep2Mult_def, quiverStep2Mult_def, sub_min_eq_sub, sub_min_eq_sub]
    have hdiff : ((quiverStep1Mult Q k j i - quiverStep1Mult Q k i j : ℕ) : ℤ) -
        ((quiverStep1Mult Q k i j - quiverStep1Mult Q k j i : ℕ) : ℤ) =
        (quiverStep1Mult Q k j i : ℤ) - (quiverStep1Mult Q k i j : ℤ) := by omega
    have hnot1 : ¬(j ≠ k ∧ i ≠ k) := fun h ↦ hjk.elim h.2 h.1
    have hnot2 : ¬(i ≠ k ∧ j ≠ k) := fun h ↦ hjk.elim h.1 h.2
    rw [hdiff, quiverStep1Mult_def, quiverStep1Mult_def,
      ite_eq_right_iff.mpr (fun hy ↦ False.elim (hnot1 hy)),
      ite_eq_right_iff.mpr (fun hy ↦ False.elim (hnot2 hy)), quiverToMatrix_apply]
    ring
  · have hji : ¬(j = k ∨ i = k) := fun h ↦ hjk h.symm
    have hne1 : i ≠ k ∧ j ≠ k := not_or.mp hjk
    have hne2 : j ≠ k ∧ i ≠ k := ⟨hne1.2, hne1.1⟩
    rw [ite_eq_right_iff.mpr (fun hy ↦ False.elim (hjk hy)), quiverMutateMult_def,
      ite_eq_right_iff.mpr (fun hy ↦ False.elim (hjk hy)), quiverMutateMult_def,
      ite_eq_right_iff.mpr (fun hy ↦ False.elim (hji hy)),
      quiverStep2Mult_def, quiverStep2Mult_def, sub_min_eq_sub, sub_min_eq_sub]
    have hdiff : ((quiverStep1Mult Q k i j - quiverStep1Mult Q k j i : ℕ) : ℤ) -
        ((quiverStep1Mult Q k j i - quiverStep1Mult Q k i j : ℕ) : ℤ) =
        (quiverStep1Mult Q k i j : ℤ) - (quiverStep1Mult Q k j i : ℤ) := by omega
    rw [hdiff, quiverStep1Mult_def, quiverStep1Mult_def,
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hne1)),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hne2))]
    push_cast
    have hsub : (quiverToMatrix Q i j)⁺ - (quiverToMatrix Q i j)⁻ = quiverToMatrix Q i j :=
      posPart_sub_negPart _
    rw [hp i j, hp i k, hp k j, hp j i, hp j k, hp k i,
      ← (isSkewSymmetricMatrix_quiverToMatrix Q).negPart_eq_posPart i j,
      ← (isSkewSymmetricMatrix_quiverToMatrix Q).negPart_eq_posPart i k,
      ← (isSkewSymmetricMatrix_quiverToMatrix Q).negPart_eq_posPart k j]
    conv_rhs => rw [← hsub]
    ring

theorem natCard_quiverMutation_skewMatrixToQuiver {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k i j : I) :
    Nat.card ((quiverMutation (skewMatrixToQuiver B) k).Hom i j) =
      Nat.card ((skewMatrixToQuiver (skewMatrixMutation B k)).Hom i j) := by
  have hQ : IsClusterQuiver (skewMatrixToQuiver B) := isClusterQuiver_skewMatrixToQuiver hB
  have hQm : IsClusterQuiver (quiverMutation (skewMatrixToQuiver B) k) :=
    isClusterQuiver_quiverMutation hQ k
  rw [← posPart_toNat_quiverToMatrix hQm, quiverToMatrix_quiverMutation hQ,
    quiverToMatrix_skewMatrixToQuiver hB.skew, natCard_skewMatrixToQuiver_hom]

theorem exists_equiv_quiverMutation_skewMatrixToQuiver {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k i j : I) :
    Nonempty ((quiverMutation (skewMatrixToQuiver B) k).Hom i j ≃
      (skewMatrixToQuiver (skewMatrixMutation B k)).Hom i j) := by
  have hcard := natCard_quiverMutation_skewMatrixToQuiver hB k i j
  rw [quiverMutation_hom, skewMatrixToQuiver_hom] at hcard ⊢
  rw [Nat.card_fin, Nat.card_fin] at hcard
  rw [hcard]; exact ⟨Equiv.refl _⟩

end ClusterQuivers

section LocallyFiniteSeeds

/-- Positive exchange monomial `∏_{j → k} x_j^{b_{jk}}` for a locally-finite skew-symmetric
matrix `B` (`Definition 3.5`). -/
noncomputable def lfPosMonomial {I F : Type*} [CommSemiring F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) : F :=
  ∏ i ∈ hB.posColSupport k, x i ^ (B i k)⁺.toNat

theorem lfPosMonomial_def {I F : Type*} [CommSemiring F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfPosMonomial x hB k = ∏ i ∈ hB.posColSupport k, x i ^ (B i k)⁺.toNat := by rfl

/-- Negative exchange monomial `∏_{j ← k} x_j^{-b_{jk}}` for a locally-finite skew-symmetric
matrix `B` (`Definition 3.5`). -/
noncomputable def lfNegMonomial {I F : Type*} [CommSemiring F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) : F :=
  ∏ i ∈ hB.negColSupport k, x i ^ (B i k)⁻.toNat

theorem lfNegMonomial_def {I F : Type*} [CommSemiring F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfNegMonomial x hB k = ∏ i ∈ hB.negColSupport k, x i ^ (B i k)⁻.toNat := by rfl

/-- Coefficient-free exchange binomial `lfPosMonomial + lfNegMonomial` (`Definition 3.5`). -/
noncomputable def lfExchangeBinomial {I F : Type*} [CommSemiring F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) : F :=
  lfPosMonomial x hB k + lfNegMonomial x hB k

theorem lfExchangeBinomial_def {I F : Type*} [CommSemiring F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfExchangeBinomial x hB k = lfPosMonomial x hB k + lfNegMonomial x hB k := by rfl

theorem lfPosMonomial_eq_prod_of_subset {I F : Type*} [CommSemiring F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I} {s : Finset I}
    (hs : hB.posColSupport k ⊆ s) :
    lfPosMonomial x hB k = ∏ i ∈ s, x i ^ (B i k)⁺.toNat := by
  rw [lfPosMonomial_def, ← hB.prod_posColSupport_eq_of_subset hs (fun i n ↦ x i ^ n)
    (fun _ ↦ pow_zero _)]

theorem lfNegMonomial_eq_prod_of_subset {I F : Type*} [CommSemiring F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I} {s : Finset I}
    (hs : hB.negColSupport k ⊆ s) :
    lfNegMonomial x hB k = ∏ i ∈ s, x i ^ (B i k)⁻.toNat := by
  rw [lfNegMonomial_def, ← hB.prod_negColSupport_eq_of_subset hs (fun i n ↦ x i ^ n)
    (fun _ ↦ pow_zero _)]

@[simp]
theorem lfPosMonomial_eq_clusterPosMonomial {I F : Type*} [Fintype I] [CommSemiring F]
    (x : I → F) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfPosMonomial x hB k = TauCeti.clusterPosMonomial x B k := by
  rw [TauCeti.clusterPosMonomial_def]
  exact lfPosMonomial_eq_prod_of_subset x hB (Finset.subset_univ _)

@[simp]
theorem lfNegMonomial_eq_clusterNegMonomial {I F : Type*} [Fintype I] [CommSemiring F]
    (x : I → F) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfNegMonomial x hB k = TauCeti.clusterNegMonomial x B k := by
  rw [TauCeti.clusterNegMonomial_def]
  exact lfNegMonomial_eq_prod_of_subset x hB (Finset.subset_univ _)

@[simp]
theorem lfExchangeBinomial_eq_clusterExchangeBinomial {I F : Type*} [Fintype I] [CommSemiring F]
    (x : I → F) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfExchangeBinomial x hB k = TauCeti.clusterExchangeBinomial x B k := by
  rw [lfExchangeBinomial_def, TauCeti.clusterExchangeBinomial_def,
    lfPosMonomial_eq_clusterPosMonomial, lfNegMonomial_eq_clusterNegMonomial]

theorem lfPosMonomial_congr {I F : Type*} [CommSemiring F] {x y : I → F}
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I}
    (hxy : ∀ i, i ≠ k → x i = y i) :
    lfPosMonomial x hB k = lfPosMonomial y hB k := by
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hxy i (fun h ↦ hB.notMem_posColSupport_self k (h ▸ hi))]

theorem lfNegMonomial_congr {I F : Type*} [CommSemiring F] {x y : I → F}
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I}
    (hxy : ∀ i, i ≠ k → x i = y i) :
    lfNegMonomial x hB k = lfNegMonomial y hB k := by
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hxy i (fun h ↦ hB.notMem_negColSupport_self k (h ▸ hi))]

theorem lfExchangeBinomial_congr {I F : Type*} [CommSemiring F] {x y : I → F}
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I}
    (hxy : ∀ i, i ≠ k → x i = y i) :
    lfExchangeBinomial x hB k = lfExchangeBinomial y hB k := by
  rw [lfExchangeBinomial_def, lfPosMonomial_congr hB hxy, lfNegMonomial_congr hB hxy,
    ← lfExchangeBinomial_def]

@[simp]
theorem lfPosMonomial_skewMatrixMutation_same {I F : Type*} [DecidableEq I] [CommSemiring F]
    (x : I → F) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfPosMonomial x (hB.skewMatrixMutation k) k = lfNegMonomial x hB k := by
  have hsup : (hB.skewMatrixMutation k).posColSupport k = hB.negColSupport k := by
    ext i; simp
  rw [lfPosMonomial_def, lfNegMonomial_def, hsup]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; simp

@[simp]
theorem lfNegMonomial_skewMatrixMutation_same {I F : Type*} [DecidableEq I] [CommSemiring F]
    (x : I → F) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfNegMonomial x (hB.skewMatrixMutation k) k = lfPosMonomial x hB k := by
  have hsup : (hB.skewMatrixMutation k).negColSupport k = hB.posColSupport k := by
    ext i; simp
  rw [lfNegMonomial_def, lfPosMonomial_def, hsup]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; simp

@[simp]
theorem lfExchangeBinomial_skewMatrixMutation_same {I F : Type*} [DecidableEq I] [CommSemiring F]
    (x : I → F) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfExchangeBinomial x (hB.skewMatrixMutation k) k = lfExchangeBinomial x hB k := by
  rw [lfExchangeBinomial_def, lfPosMonomial_skewMatrixMutation_same x hB k,
    lfNegMonomial_skewMatrixMutation_same x hB k, add_comm, ← lfExchangeBinomial_def x hB k]

/-- Mutation of a cluster variable tuple `x : I → F` in direction `k` (`Definition 3.5`). -/
noncomputable def lfClusterTupleMutation {I F : Type*} [DecidableEq I] [Field F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) : I → F :=
  fun i ↦ if i = k then (x k)⁻¹ * lfExchangeBinomial x hB k else x i

theorem lfClusterTupleMutation_def {I F : Type*} [DecidableEq I] [Field F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfClusterTupleMutation x hB k =
      fun i ↦ if i = k then (x k)⁻¹ * lfExchangeBinomial x hB k else x i := by rfl

@[simp]
theorem lfClusterTupleMutation_apply {I F : Type*} [DecidableEq I] [Field F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k i : I) :
    lfClusterTupleMutation x hB k i =
      if i = k then (x k)⁻¹ * lfExchangeBinomial x hB k else x i := by rfl

theorem lfClusterTupleMutation_apply_same {I F : Type*} [DecidableEq I] [Field F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfClusterTupleMutation x hB k k = (x k)⁻¹ * lfExchangeBinomial x hB k := by simp

theorem lfClusterTupleMutation_apply_of_ne {I F : Type*} [DecidableEq I] [Field F] (x : I → F)
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k i : I} (hik : i ≠ k) :
    lfClusterTupleMutation x hB k i = x i := by simp [hik]

@[simp]
theorem lfClusterTupleMutation_eq_clusterTupleMutation {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] (x : I → F) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k : I) :
    lfClusterTupleMutation x hB k = TauCeti.clusterTupleMutation x B k := by
  ext i; simp [TauCeti.clusterTupleMutation_apply, lfExchangeBinomial_eq_clusterExchangeBinomial]

theorem mul_lfClusterTupleMutation_same {I F : Type*} [DecidableEq I] [Field F] {x : I → F}
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I} (hx : x k ≠ 0) :
    x k * lfClusterTupleMutation x hB k k = lfExchangeBinomial x hB k := by
  rw [lfClusterTupleMutation_apply_same, mul_inv_cancel_left₀ hx]

theorem lfClusterTupleMutation_lfClusterTupleMutation {I F : Type*} [DecidableEq I] [Field F]
    {x : I → F} {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) {k : I} (hx : x k ≠ 0)
    (hE : lfExchangeBinomial x hB k ≠ 0) :
    lfClusterTupleMutation (lfClusterTupleMutation x hB k) (hB.skewMatrixMutation k) k = x := by
  ext i
  by_cases hik : i = k
  · subst hik
    have hx' : (x i)⁻¹ * lfExchangeBinomial x hB i ≠ 0 := mul_ne_zero (inv_ne_zero hx) hE
    have hbin : lfExchangeBinomial (lfClusterTupleMutation x hB i)
        (hB.skewMatrixMutation i) i = lfExchangeBinomial x hB i := by
      rw [lfExchangeBinomial_skewMatrixMutation_same]
      exact lfExchangeBinomial_congr hB fun _ hj ↦ lfClusterTupleMutation_apply_of_ne x hB hj
    simp only [lfClusterTupleMutation_apply_same, hbin]
    rw [inv_mul_eq_iff_eq_mul₀ hx', mul_right_comm, inv_mul_cancel₀ hx, one_mul]
  · rw [lfClusterTupleMutation_apply_of_ne _ _ hik, lfClusterTupleMutation_apply_of_ne _ _ hik]

/-- Single-step mutation of a `TauCeti.ClusterSeed` with a locally-finite skew-symmetric matrix
(`Definition 3.5`). -/
noncomputable def lfSeedMutate {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (k : I) :
    TauCeti.ClusterSeed I F where
  x := lfClusterTupleMutation s.x hs k
  B := skewMatrixMutation s.B k

theorem lfSeedMutate_def {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (k : I) :
    lfSeedMutate s hs k = ⟨lfClusterTupleMutation s.x hs k, skewMatrixMutation s.B k⟩ := by rfl

@[simp]
theorem lfSeedMutate_x {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (k : I) :
    (lfSeedMutate s hs k).x = lfClusterTupleMutation s.x hs k := by rfl

@[simp]
theorem lfSeedMutate_B {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (k : I) :
    (lfSeedMutate s hs k).B = skewMatrixMutation s.B k := by rfl

theorem isLocallyFiniteSkewMatrix_lfSeedMutate {I F : Type*} [DecidableEq I] [Field F]
    {s : TauCeti.ClusterSeed I F} (hs : IsLocallyFiniteSkewMatrix s.B) (k : I) :
    IsLocallyFiniteSkewMatrix (lfSeedMutate s hs k).B := by
  rw [lfSeedMutate_B]; exact hs.skewMatrixMutation k

theorem lfSeedMutate_eq_mutate {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (k : I) :
    lfSeedMutate s hs k = s.mutate k := by
  refine TauCeti.ClusterSeed.ext ?_ ?_
  · simp [lfSeedMutate_x]
  · rw [lfSeedMutate_B, skewMatrixMutation_def, TauCeti.ClusterSeed.mutate_B]

theorem mul_lfSeedMutate_x_same {I F : Type*} [DecidableEq I] [Field F]
    {s : TauCeti.ClusterSeed I F} (hs : IsLocallyFiniteSkewMatrix s.B) {k : I} (hx : s.x k ≠ 0) :
    s.x k * (lfSeedMutate s hs k).x k = lfExchangeBinomial s.x hs k :=
  mul_lfClusterTupleMutation_same hs hx

theorem lfSeedMutate_lfSeedMutate {I F : Type*} [DecidableEq I] [Field F]
    {s : TauCeti.ClusterSeed I F} (hs : IsLocallyFiniteSkewMatrix s.B) {k : I} (hx : s.x k ≠ 0)
    (hE : lfExchangeBinomial s.x hs k ≠ 0) :
    lfSeedMutate (lfSeedMutate s hs k) (isLocallyFiniteSkewMatrix_lfSeedMutate hs k) k = s := by
  refine TauCeti.ClusterSeed.ext ?_ ?_
  · rw [lfSeedMutate_x, lfSeedMutate_x]
    exact lfClusterTupleMutation_lfClusterTupleMutation hs hx hE
  · rw [lfSeedMutate_B, lfSeedMutate_B, skewMatrixMutation_skewMatrixMutation]

/-- Iterated locally-finite seed mutation along a finite word `w : List I` (`Definition 3.6`). -/
noncomputable def lfSeedMutateWord {I F : Type*} [DecidableEq I] [Field F] :
    (s : TauCeti.ClusterSeed I F) → IsLocallyFiniteSkewMatrix s.B → List I →
      TauCeti.ClusterSeed I F
  | s, _, [] => s
  | s, hs, k :: w =>
      lfSeedMutateWord (lfSeedMutate s hs k) (isLocallyFiniteSkewMatrix_lfSeedMutate hs k) w

@[simp]
theorem lfSeedMutateWord_nil {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) :
    lfSeedMutateWord s hs [] = s := by rfl

@[simp]
theorem lfSeedMutateWord_cons {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (k : I) (w : List I) :
    lfSeedMutateWord s hs (k :: w) =
      lfSeedMutateWord (lfSeedMutate s hs k)
        (isLocallyFiniteSkewMatrix_lfSeedMutate hs k) w := by rfl

theorem lfSeedMutateWord_singleton {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (k : I) :
    lfSeedMutateWord s hs [k] = lfSeedMutate s hs k := by rfl

theorem isLocallyFiniteSkewMatrix_lfSeedMutateWord {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (w : List I) :
    IsLocallyFiniteSkewMatrix (lfSeedMutateWord s hs w).B := by
  induction w generalizing s with
  | nil => exact hs
  | cons k w ih =>
    rw [lfSeedMutateWord_cons]
    exact ih (lfSeedMutate s hs k) (isLocallyFiniteSkewMatrix_lfSeedMutate hs k)

theorem lfSeedMutateWord_append {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (w₁ w₂ : List I) :
    lfSeedMutateWord s hs (w₁ ++ w₂) =
      lfSeedMutateWord (lfSeedMutateWord s hs w₁)
        (isLocallyFiniteSkewMatrix_lfSeedMutateWord s hs w₁) w₂ := by
  induction w₁ generalizing s with
  | nil => rfl
  | cons k w₁ ih =>
    simp only [List.cons_append, lfSeedMutateWord_cons]
    exact ih (lfSeedMutate s hs k) (isLocallyFiniteSkewMatrix_lfSeedMutate hs k)

theorem lfSeedMutateWord_concat {I F : Type*} [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (w : List I) (k : I) :
    lfSeedMutateWord s hs (w ++ [k]) =
      lfSeedMutate (lfSeedMutateWord s hs w)
        (isLocallyFiniteSkewMatrix_lfSeedMutateWord s hs w) k := by
  rw [lfSeedMutateWord_append, lfSeedMutateWord_singleton]

theorem lfSeedMutateWord_eq_mutateWord {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (s : TauCeti.ClusterSeed I F) (hs : IsLocallyFiniteSkewMatrix s.B) (w : List I) :
    lfSeedMutateWord s hs w = s.mutateWord w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    rw [lfSeedMutateWord_cons, TauCeti.ClusterSeed.mutateWord_cons, ih]
    congr 1
    exact lfSeedMutate_eq_mutate s hs k

/-- The set of all cluster variables reachable from a locally-finite seed `s₀` (`Definition 3.6`).
-/
def lfClusterVariables {I F : Type*} [DecidableEq I] [Field F]
    (s₀ : TauCeti.ClusterSeed I F) (hs₀ : IsLocallyFiniteSkewMatrix s₀.B) : Set F :=
  { z : F | ∃ (w : List I) (i : I), (lfSeedMutateWord s₀ hs₀ w).x i = z }

theorem lfClusterVariables_def {I F : Type*} [DecidableEq I] [Field F]
    (s₀ : TauCeti.ClusterSeed I F) (hs₀ : IsLocallyFiniteSkewMatrix s₀.B) :
    lfClusterVariables s₀ hs₀ =
      { z : F | ∃ (w : List I) (i : I), (lfSeedMutateWord s₀ hs₀ w).x i = z } := by rfl

@[simp]
theorem mem_lfClusterVariables {I F : Type*} [DecidableEq I] [Field F]
    {s₀ : TauCeti.ClusterSeed I F} {hs₀ : IsLocallyFiniteSkewMatrix s₀.B} {z : F} :
    z ∈ lfClusterVariables s₀ hs₀ ↔
      ∃ (w : List I) (i : I), (lfSeedMutateWord s₀ hs₀ w).x i = z := Iff.rfl

/-- The coefficient-free cluster `ℤ`-subalgebra generated by `lfClusterVariables s₀ hs₀`
(`Definition 3.6`). -/
noncomputable def lfClusterAlgebra {I F : Type*} [DecidableEq I] [Field F]
    (s₀ : TauCeti.ClusterSeed I F) (hs₀ : IsLocallyFiniteSkewMatrix s₀.B) : Subalgebra ℤ F :=
  Algebra.adjoin ℤ (lfClusterVariables s₀ hs₀)

theorem lfClusterAlgebra_def {I F : Type*} [DecidableEq I] [Field F]
    (s₀ : TauCeti.ClusterSeed I F) (hs₀ : IsLocallyFiniteSkewMatrix s₀.B) :
    lfClusterAlgebra s₀ hs₀ = Algebra.adjoin ℤ (lfClusterVariables s₀ hs₀) := by rfl

theorem lfClusterVariables_eq_clusterVariables {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] (s₀ : TauCeti.ClusterSeed I F) (hs₀ : IsLocallyFiniteSkewMatrix s₀.B) :
    lfClusterVariables s₀ hs₀ = s₀.clusterVariables := by
  ext z; simp [lfSeedMutateWord_eq_mutateWord]

theorem lfClusterAlgebra_eq_clusterAlgebra {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (s₀ : TauCeti.ClusterSeed I F) (hs₀ : IsLocallyFiniteSkewMatrix s₀.B) :
    lfClusterAlgebra s₀ hs₀ = s₀.clusterAlgebra ℤ := by
  rw [lfClusterAlgebra_def, TauCeti.ClusterSeed.clusterAlgebra_def,
    lfClusterVariables_eq_clusterVariables]

/-- Initial transcendental cluster variables `X_i` inside `FractionRing (MvPolynomial I ℚ)`. -/
noncomputable def initialClusterVars (I : Type*) : I → FractionRing (MvPolynomial I ℚ) :=
  fun i ↦ algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) (MvPolynomial.X i)

theorem initialClusterVars_def (I : Type*) :
    initialClusterVars I =
      fun i ↦ algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))
        (MvPolynomial.X i) := by rfl

@[simp]
theorem initialClusterVars_apply (I : Type*) (i : I) :
    initialClusterVars I i =
      algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) (MvPolynomial.X i) := by
  rfl

/-- Initial cluster seed `(initialClusterVars I, B)` in `FractionRing (MvPolynomial I ℚ)`. -/
noncomputable def initialClusterSeed {I : Type*} (B : Matrix I I ℤ) :
    TauCeti.ClusterSeed I (FractionRing (MvPolynomial I ℚ)) where
  x := initialClusterVars I
  B := B

theorem initialClusterSeed_def {I : Type*} (B : Matrix I I ℤ) :
    initialClusterSeed B = ⟨initialClusterVars I, B⟩ := by rfl

@[simp]
theorem initialClusterSeed_x {I : Type*} (B : Matrix I I ℤ) :
    (initialClusterSeed B).x = initialClusterVars I := by rfl

@[simp]
theorem initialClusterSeed_B {I : Type*} (B : Matrix I I ℤ) :
    (initialClusterSeed B).B = B := by rfl

theorem isLocallyFiniteSkewMatrix_initialClusterSeed {I : Type*} {B : Matrix I I ℤ}
    (hB : IsLocallyFiniteSkewMatrix B) :
    IsLocallyFiniteSkewMatrix (initialClusterSeed B).B := by
  simpa using hB

/-- An element of `FractionRing (MvPolynomial I ℚ)` is positive at `(1, ..., 1)` if it can be
written as `a / b` for polynomials `a, b` with strictly positive evaluation at `fun _ ↦ 1`. -/
def IsPosAtOne (I : Type*) (u : FractionRing (MvPolynomial I ℚ)) : Prop :=
  ∃ a b : MvPolynomial I ℚ,
    0 < MvPolynomial.eval (fun _ ↦ 1) a ∧ 0 < MvPolynomial.eval (fun _ ↦ 1) b ∧
    u = algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) a /
      algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) b

theorem isPosAtOne_def (I : Type*) (u : FractionRing (MvPolynomial I ℚ)) :
    IsPosAtOne I u =
      (∃ a b : MvPolynomial I ℚ,
        0 < MvPolynomial.eval (fun _ ↦ 1) a ∧ 0 < MvPolynomial.eval (fun _ ↦ 1) b ∧
        u = algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) a /
          algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) b) := by rfl

private theorem algebraMap_ne_zero_of_eval_pos {I : Type*} {p : MvPolynomial I ℚ}
    (hp : 0 < MvPolynomial.eval (fun _ ↦ 1) p) :
    algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) p ≠ 0 := by
  intro h
  have hp0 : p = 0 := IsFractionRing.injective (MvPolynomial I ℚ)
    (FractionRing (MvPolynomial I ℚ)) (by simpa using h)
  rw [hp0, map_zero] at hp
  exact lt_irrefl 0 hp

theorem IsPosAtOne.ne_zero {I : Type*} {u : FractionRing (MvPolynomial I ℚ)}
    (hu : IsPosAtOne I u) : u ≠ 0 := by
  rcases hu with ⟨a, b, ha, hb, rfl⟩
  exact div_ne_zero (algebraMap_ne_zero_of_eval_pos ha) (algebraMap_ne_zero_of_eval_pos hb)

theorem isPosAtOne_one (I : Type*) : IsPosAtOne I 1 := ⟨1, 1, by simp, by simp, by simp⟩

theorem isPosAtOne_initialClusterVars (I : Type*) (i : I) :
    IsPosAtOne I (initialClusterVars I i) := ⟨MvPolynomial.X i, 1, by simp, by simp, by simp⟩

theorem IsPosAtOne.mul {I : Type*} {u v : FractionRing (MvPolynomial I ℚ)}
    (hu : IsPosAtOne I u) (hv : IsPosAtOne I v) : IsPosAtOne I (u * v) := by
  rcases hu with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
  rcases hv with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, by simpa using mul_pos ha₁ ha₂, by simpa using mul_pos hb₁ hb₂, ?_⟩
  simp only [map_mul]; ring

theorem IsPosAtOne.add {I : Type*} {u v : FractionRing (MvPolynomial I ℚ)}
    (hu : IsPosAtOne I u) (hv : IsPosAtOne I v) : IsPosAtOne I (u + v) := by
  rcases hu with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
  rcases hv with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, ?_, by simpa using mul_pos hb₁ hb₂, ?_⟩
  · simp only [map_add, map_mul]; exact add_pos (mul_pos ha₁ hb₂) (mul_pos ha₂ hb₁)
  · have hb1 := algebraMap_ne_zero_of_eval_pos hb₁
    have hb2 := algebraMap_ne_zero_of_eval_pos hb₂
    simp only [map_add, map_mul]
    rw [div_add_div _ _ hb1 hb2, mul_comm (algebraMap (MvPolynomial I ℚ) _ b₁)]

theorem IsPosAtOne.div {I : Type*} {u v : FractionRing (MvPolynomial I ℚ)}
    (hu : IsPosAtOne I u) (hv : IsPosAtOne I v) : IsPosAtOne I (u / v) := by
  rcases hu with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
  rcases hv with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
  refine ⟨a₁ * b₂, b₁ * a₂, by simpa using mul_pos ha₁ hb₂, by simpa using mul_pos hb₁ ha₂, ?_⟩
  simp only [map_mul]
  rw [div_div_div_eq]

theorem IsPosAtOne.pow {I : Type*} {u : FractionRing (MvPolynomial I ℚ)}
    (hu : IsPosAtOne I u) (n : ℕ) : IsPosAtOne I (u ^ n) := by
  induction n with
  | zero => simpa using isPosAtOne_one I
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem IsPosAtOne.inv_mul {I : Type*} {u v : FractionRing (MvPolynomial I ℚ)}
    (hu : IsPosAtOne I u) (hv : IsPosAtOne I v) : IsPosAtOne I (u⁻¹ * v) := by
  rw [inv_eq_one_div, one_div_mul_eq_div]; exact hv.div hu

theorem isPosAtOne_lfPosMonomial {I : Type*} {x : I → FractionRing (MvPolynomial I ℚ)}
    (hx : ∀ i, IsPosAtOne I (x i)) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B)
    (k : I) : IsPosAtOne I (lfPosMonomial x hB k) := by
  rw [lfPosMonomial_def]
  exact Finset.prod_induction _ (IsPosAtOne I) (fun _ _ ha hb ↦ ha.mul hb)
    (isPosAtOne_one I) fun i _ ↦ (hx i).pow _

theorem isPosAtOne_lfNegMonomial {I : Type*} {x : I → FractionRing (MvPolynomial I ℚ)}
    (hx : ∀ i, IsPosAtOne I (x i)) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B)
    (k : I) : IsPosAtOne I (lfNegMonomial x hB k) := by
  rw [lfNegMonomial_def]
  exact Finset.prod_induction _ (IsPosAtOne I) (fun _ _ ha hb ↦ ha.mul hb)
    (isPosAtOne_one I) fun i _ ↦ (hx i).pow _

theorem isPosAtOne_lfExchangeBinomial {I : Type*} {x : I → FractionRing (MvPolynomial I ℚ)}
    (hx : ∀ i, IsPosAtOne I (x i)) {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B)
    (k : I) : IsPosAtOne I (lfExchangeBinomial x hB k) :=
  (isPosAtOne_lfPosMonomial hx hB k).add (isPosAtOne_lfNegMonomial hx hB k)

theorem isPosAtOne_lfClusterTupleMutation {I : Type*} [DecidableEq I]
    {x : I → FractionRing (MvPolynomial I ℚ)} (hx : ∀ i, IsPosAtOne I (x i))
    {B : Matrix I I ℤ} (hB : IsLocallyFiniteSkewMatrix B) (k i : I) :
    IsPosAtOne I (lfClusterTupleMutation x hB k i) := by
  by_cases hik : i = k
  · subst hik; rw [lfClusterTupleMutation_apply_same]
    exact (hx i).inv_mul (isPosAtOne_lfExchangeBinomial hx hB i)
  · rw [lfClusterTupleMutation_apply_of_ne x hB hik]; exact hx i

theorem isPosAtOne_initialClusterSeed_mutateWord {I : Type*} [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsLocallyFiniteSkewMatrix B₀) (w : List I) (i : I) :
    IsPosAtOne I ((lfSeedMutateWord (initialClusterSeed B₀)
      (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) w).x i) := by
  suffices h : ∀ (s : TauCeti.ClusterSeed I (FractionRing (MvPolynomial I ℚ)))
      (hs : IsLocallyFiniteSkewMatrix s.B), (∀ j, IsPosAtOne I (s.x j)) →
      ∀ u j, IsPosAtOne I ((lfSeedMutateWord s hs u).x j) from
    h (initialClusterSeed B₀) (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀)
      (isPosAtOne_initialClusterVars I) w i
  intro s hs hxs u
  induction u generalizing s with
  | nil => exact hxs
  | cons k u ih =>
    rw [lfSeedMutateWord_cons]
    exact ih (lfSeedMutate s hs k) (isLocallyFiniteSkewMatrix_lfSeedMutate hs k)
      (by simpa [lfSeedMutate_x] using isPosAtOne_lfClusterTupleMutation hxs hs k)

theorem initialClusterSeed_mutateWord_x_ne_zero {I : Type*} [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsLocallyFiniteSkewMatrix B₀) (w : List I) (i : I) :
    (lfSeedMutateWord (initialClusterSeed B₀)
      (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) w).x i ≠ 0 :=
  (isPosAtOne_initialClusterSeed_mutateWord hB₀ w i).ne_zero

theorem lfSeedMutateWord_congr_seed {I F : Type*} [DecidableEq I] [Field F]
    {s₁ s₂ : TauCeti.ClusterSeed I F} (hs₁ : IsLocallyFiniteSkewMatrix s₁.B)
    (hs₂ : IsLocallyFiniteSkewMatrix s₂.B) (h : s₁ = s₂) (w : List I) :
    lfSeedMutateWord s₁ hs₁ w = lfSeedMutateWord s₂ hs₂ w := by
  subst h; rfl

theorem lfSeedMutateWord_append_cons_cons_initial {I : Type*} [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hB₀ : IsLocallyFiniteSkewMatrix B₀) (u : List I) (k : I) (v : List I) :
    lfSeedMutateWord (initialClusterSeed B₀)
        (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) (u ++ k :: k :: v) =
      lfSeedMutateWord (initialClusterSeed B₀)
        (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) (u ++ v) := by
  rw [lfSeedMutateWord_append, lfSeedMutateWord_append, lfSeedMutateWord_cons,
    lfSeedMutateWord_cons]
  have hx : ∀ j, IsPosAtOne I ((lfSeedMutateWord (initialClusterSeed B₀)
      (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) u).x j) :=
    isPosAtOne_initialClusterSeed_mutateWord hB₀ u
  have hmut := lfSeedMutate_lfSeedMutate (isLocallyFiniteSkewMatrix_lfSeedMutateWord
    (initialClusterSeed B₀) (isLocallyFiniteSkewMatrix_initialClusterSeed hB₀) u) (hx k).ne_zero
    (isPosAtOne_lfExchangeBinomial hx _ k).ne_zero
  exact lfSeedMutateWord_congr_seed _ _ hmut v

end LocallyFiniteSeeds

section Somos4Example

/-- Exchange matrix for the Somos-4 quiver (`Example 3.1`, `\label{qui:somos4}`):
`1 → 0` (1), `3 → 2` (1), `2 → 1` (3), `0 → 2` (2), `1 → 3` (2), `3 → 0` (1). -/
def somos4Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 0, -1,  2, -1;
      1,  0, -3,  2;
     -2,  3,  0, -1;
      1, -2,  1,  0]

theorem somos4Matrix_def :
    somos4Matrix =
      !![ 0, -1,  2, -1;
          1,  0, -3,  2;
         -2,  3,  0, -1;
          1, -2,  1,  0] := by rfl

theorem isSkewSymmetricMatrix_somos4Matrix : IsSkewSymmetricMatrix somos4Matrix := by
  intro i j; rw [somos4Matrix_def]; fin_cases i <;> fin_cases j <;> decide

theorem isLocallyFiniteSkewMatrix_somos4Matrix : IsLocallyFiniteSkewMatrix somos4Matrix :=
  IsLocallyFiniteSkewMatrix.of_finite isSkewSymmetricMatrix_somos4Matrix

/-- Initial cluster seed for Somos-4 over `FractionRing (MvPolynomial (Fin 4) ℚ)`. -/
noncomputable def somos4Seed :
    TauCeti.ClusterSeed (Fin 4) (FractionRing (MvPolynomial (Fin 4) ℚ)) :=
  initialClusterSeed somos4Matrix

theorem somos4Seed_def : somos4Seed = initialClusterSeed somos4Matrix := by rfl

@[simp]
theorem somos4Seed_x : somos4Seed.x = initialClusterVars (Fin 4) := by rfl

@[simp]
theorem somos4Seed_B : somos4Seed.B = somos4Matrix := by rfl

theorem somos4_clusterExchangeBinomial_zero
    (x : Fin 4 → FractionRing (MvPolynomial (Fin 4) ℚ)) :
    TauCeti.clusterExchangeBinomial x somos4Matrix 0 = x 1 * x 3 + x 2 ^ 2 := by
  have hpos : TauCeti.clusterPosMonomial x somos4Matrix 0 = x 1 * x 3 := by
    rw [TauCeti.clusterPosMonomial_def, Fin.prod_univ_four, somos4Matrix_def]
    have h0 : ((!![0, -1, 2, -1; 1, 0, -3, 2; -2, 3, 0, -1; 1, -2, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℤ) 0 0)⁺.toNat = 0 := by decide
    have h1 : ((!![0, -1, 2, -1; 1, 0, -3, 2; -2, 3, 0, -1; 1, -2, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℤ) 1 0)⁺.toNat = 1 := by decide
    have h2 : ((!![0, -1, 2, -1; 1, 0, -3, 2; -2, 3, 0, -1; 1, -2, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℤ) 2 0)⁺.toNat = 0 := by decide
    have h3 : ((!![0, -1, 2, -1; 1, 0, -3, 2; -2, 3, 0, -1; 1, -2, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℤ) 3 0)⁺.toNat = 1 := by decide
    rw [h0, h1, h2, h3]; ring
  have hneg : TauCeti.clusterNegMonomial x somos4Matrix 0 = x 2 ^ 2 := by
    rw [TauCeti.clusterNegMonomial_def, Fin.prod_univ_four, somos4Matrix_def]
    have h0 : ((!![0, -1, 2, -1; 1, 0, -3, 2; -2, 3, 0, -1; 1, -2, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℤ) 0 0)⁻.toNat = 0 := by decide
    have h1 : ((!![0, -1, 2, -1; 1, 0, -3, 2; -2, 3, 0, -1; 1, -2, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℤ) 1 0)⁻.toNat = 0 := by decide
    have h2 : ((!![0, -1, 2, -1; 1, 0, -3, 2; -2, 3, 0, -1; 1, -2, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℤ) 2 0)⁻.toNat = 2 := by decide
    have h3 : ((!![0, -1, 2, -1; 1, 0, -3, 2; -2, 3, 0, -1; 1, -2, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℤ) 3 0)⁻.toNat = 0 := by decide
    rw [h0, h1, h2, h3]; ring
  rw [TauCeti.clusterExchangeBinomial_def, hpos, hneg]

/-- One-step mutation at vertex `x₁` (index `0`) produces `(x₂ x₄ + x₃²) / x₁` (`Example 3.1`). -/
theorem somos4_mutate_zero_x :
    (somos4Seed.mutate 0).x 0 =
      (somos4Seed.x 1 * somos4Seed.x 3 + somos4Seed.x 2 ^ 2) / somos4Seed.x 0 := by
  rw [TauCeti.ClusterSeed.mutate_x_same, somos4Seed_B, somos4_clusterExchangeBinomial_zero,
    div_eq_inv_mul]

/-- Cyclic shift `(i ↦ i - 1)` after mutating `somos4Matrix` at `0` recovers `somos4Matrix`
(`Example 3.1`). -/
theorem somos4_mutate_zero_reindex_B :
    ((somos4Seed.mutate 0).reindex (Equiv.addRight (-1 : Fin 4))).B = somos4Matrix := by
  ext i j
  rw [TauCeti.ClusterSeed.reindex_B, Matrix.submatrix_apply, TauCeti.ClusterSeed.mutate_B,
    ← skewMatrixMutation_def, somos4Seed_B, skewMatrixMutation_apply, somos4Matrix_def]
  fin_cases i <;> fin_cases j <;> decide

/-- The Somos-4 rational function sequence starting at `(x₁, x₂, x₃, x₄)`. -/
noncomputable def somos4Seq : ℕ → FractionRing (MvPolynomial (Fin 4) ℚ)
  | 0 => initialClusterVars (Fin 4) 0
  | 1 => initialClusterVars (Fin 4) 1
  | 2 => initialClusterVars (Fin 4) 2
  | 3 => initialClusterVars (Fin 4) 3
  | n + 4 =>
      (somos4Seq (n + 1) * somos4Seq (n + 3) + somos4Seq (n + 2) ^ 2) / somos4Seq n

@[simp]
theorem somos4Seq_zero : somos4Seq 0 = initialClusterVars (Fin 4) 0 := by simp [somos4Seq]

@[simp]
theorem somos4Seq_one : somos4Seq 1 = initialClusterVars (Fin 4) 1 := by simp [somos4Seq]

@[simp]
theorem somos4Seq_two : somos4Seq 2 = initialClusterVars (Fin 4) 2 := by simp [somos4Seq]

@[simp]
theorem somos4Seq_three : somos4Seq 3 = initialClusterVars (Fin 4) 3 := by simp [somos4Seq]

theorem somos4Seq_succ4 (n : ℕ) :
    somos4Seq (n + 4) =
      (somos4Seq (n + 1) * somos4Seq (n + 3) + somos4Seq (n + 2) ^ 2) / somos4Seq n := by
  simp [somos4Seq]

theorem somos4Seq_isPosAtOne (n : ℕ) : IsPosAtOne (Fin 4) (somos4Seq n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | _ | n
    · simpa using isPosAtOne_initialClusterVars (Fin 4) 0
    · simpa using isPosAtOne_initialClusterVars (Fin 4) 1
    · simpa using isPosAtOne_initialClusterVars (Fin 4) 2
    · simpa using isPosAtOne_initialClusterVars (Fin 4) 3
    · rw [somos4Seq_succ4]
      exact (((ih (n + 1) (by omega)).mul (ih (n + 3) (by omega))).add
        ((ih (n + 2) (by omega)).pow 2)).div (ih n (by omega))

theorem somos4Seq_ne_zero (n : ℕ) : somos4Seq n ≠ 0 := (somos4Seq_isPosAtOne n).ne_zero

/-- The Somos-4 recurrence `x_n x_{n+4} = x_{n+1} x_{n+3} + x_{n+2}^2` (`Example 3.1`). -/
theorem somos4Seq_recurrence (n : ℕ) :
    somos4Seq n * somos4Seq (n + 4) =
      somos4Seq (n + 1) * somos4Seq (n + 3) + somos4Seq (n + 2) ^ 2 := by
  rw [somos4Seq_succ4, mul_div_cancel₀ _ (somos4Seq_ne_zero n)]

private noncomputable def somos4StepSeed :
    ℕ → TauCeti.ClusterSeed (Fin 4) (FractionRing (MvPolynomial (Fin 4) ℚ))
  | 0 => somos4Seed
  | n + 1 => ((somos4StepSeed n).mutate 0).reindex (Equiv.addRight (-1 : Fin 4))

private theorem somos4StepSeed_B (n : ℕ) : (somos4StepSeed n).B = somos4Matrix := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((somos4StepSeed n).mutate 0).reindex (Equiv.addRight (-1 : Fin 4))).B = somos4Matrix
    ext i j
    rw [TauCeti.ClusterSeed.reindex_B, Matrix.submatrix_apply, TauCeti.ClusterSeed.mutate_B, ih]
    simpa [TauCeti.ClusterSeed.reindex_B, TauCeti.ClusterSeed.mutate_B] using
      congr_fun (congr_fun somos4_mutate_zero_reindex_B i) j

private theorem somos4StepSeed_x (n : ℕ) (i : Fin 4) :
    (somos4StepSeed n).x i = somos4Seq (n + i.val) := by
  induction n generalizing i with
  | zero => fin_cases i <;> simp [somos4StepSeed]
  | succ n ih =>
    change (((somos4StepSeed n).mutate 0).reindex (Equiv.addRight (-1 : Fin 4))).x i =
      somos4Seq (n + 1 + i.val)
    rw [TauCeti.ClusterSeed.reindex_x, Function.comp_apply]
    fin_cases i <;> dsimp
    · have h1 : (0 + -(-1 : Fin 4)) = 1 := by decide
      rw [h1, ih 1]; rfl
    · have h2 : (1 + -(-1 : Fin 4)) = 2 := by decide
      rw [h2, ih 2]; rfl
    · have h3 : (2 + -(-1 : Fin 4)) = 3 := by decide
      rw [h3, ih 3]; rfl
    · rw [somos4StepSeed_B, somos4_clusterExchangeBinomial_zero, ih 0, ih 1, ih 2, ih 3,
        ← div_eq_inv_mul]
      change (somos4Seq (n + 1) * somos4Seq (n + 3) + somos4Seq (n + 2) ^ 2) / somos4Seq n =
        somos4Seq (n + 4)
      rw [somos4Seq_succ4]

private theorem somos4StepSeed_reachable (n : ℕ) :
    ∃ (w : List (Fin 4)) (e : Fin 4 ≃ Fin 4),
      somos4StepSeed n = (somos4Seed.mutateWord w).reindex e := by
  induction n with
  | zero => exact ⟨[], Equiv.refl _, (TauCeti.ClusterSeed.reindex_refl somos4Seed).symm⟩
  | succ n ih =>
    rcases ih with ⟨w, e, hstep⟩
    refine ⟨w ++ [e.symm 0], e.trans (Equiv.addRight (-1 : Fin 4)), ?_⟩
    change ((somos4StepSeed n).mutate 0).reindex (Equiv.addRight (-1 : Fin 4)) = _
    rw [hstep]
    have h0 : (0 : Fin 4) = e (e.symm 0) := (e.apply_symm_apply 0).symm
    conv_lhs => rw [h0, TauCeti.ClusterSeed.mutate_reindex]
    rw [TauCeti.ClusterSeed.reindex_trans, TauCeti.ClusterSeed.mutateWord_concat]

/-- Every term of the Somos-4 sequence is a cluster variable of `somos4Seed` (`Example 3.1`). -/
theorem somos4Seq_mem_clusterVariables (n : ℕ) :
    somos4Seq n ∈ somos4Seed.clusterVariables := by
  rcases somos4StepSeed_reachable n with ⟨w, e, hstep⟩
  rw [TauCeti.ClusterSeed.mem_clusterVariables]
  refine ⟨w, e.symm 0, ?_⟩
  have hx := congr_fun (congr_arg TauCeti.ClusterSeed.x hstep) 0
  simp only [somos4StepSeed_x, Fin.val_zero, Nat.add_zero, TauCeti.ClusterSeed.reindex_x,
    Function.comp_apply] at hx
  exact hx.symm

/-- Every term of the Somos-4 sequence belongs to the Somos-4 cluster algebra (`Example 3.1`). -/
theorem somos4Seq_mem_clusterAlgebra (n : ℕ) :
    somos4Seq n ∈ somos4Seed.clusterAlgebra ℤ := by
  rw [TauCeti.ClusterSeed.clusterAlgebra_def]
  exact Algebra.subset_adjoin (somos4Seq_mem_clusterVariables n)

end Somos4Example

end Papers.arxiv_2404_02055
