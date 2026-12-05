module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxin Zhang, "Characteristic Polynomials
   of Deformations of Coxeter Arrangements Via Levels of Regions", arXiv:2411.03756,
   https://arxiv.org/abs/2411.03756, DOI: https://doi.org/10.1007/s00454-026-00826-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03756.Background

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Type $B_n$ Coxeter Arrangements and Non-Degenerate Deformations

Formalization of the Type $B_n$ Coxeter arrangement $\mathrm{Cox}_{\mathcal{B}}(n)$,
non-degenerate Type $B_n$ deformations, restriction stability (Lemma 3.2), and the characteristic
polynomial expansion in terms of region level counts (Theorem 1.4) from `arXiv:2411.03756`
(Ningxin Zhang, *Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels
of Regions*). Zaslavsky consistency (Remark 1.5) and the two-dimensional Type $B_2$ deformation
benchmark (Example 1.6) are formalized in `Papers.arxiv_2411_03756.TypeBExamples`.

## Main declarations

- **Type $B_n$ hyperplanes and deformations**: `typeBCoordHyperplane`, `typeBDiffHyperplane`,
  `typeBSumHyperplane`, `coxeterTypeB`, `IsTypeBDeformation`, `IsNondegTypeBDeformation`,
  `isNondegTypeBDeformation_coxeterTypeB`, `isRationalArrangement_coxeterTypeB`.
- **Restriction stability (Lemma 3.2)**:
  `isNondegTypeBDeformation_restrictAlong_typeB`.
- **Coxeter Type $B_n$ base case**: `charPolySet_coxeterTypeB`, `charPolyRat_coxeterTypeB`,
  `regionCount_coxeterTypeB`, `regionLevelCount_coxeterTypeB`.
- **Main expansion theorem (Theorem 1.4)**:
  `charPolyRat_eq_of_isNondegTypeBDeformation`.
-/

public section

namespace Papers.arxiv_2411_03756

open scoped Finset Polynomial
open HyperplaneArrangement
open Module (finrank)

/-! ### 1. Type $B_n$ Coxeter hyperplanes and non-degenerate deformations -/

section TypeBDefs

private noncomputable def coordForm (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma coordForm_apply (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordForm n i x = x i := rfl

private noncomputable def diffForm (n : ℕ) (i j : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  coordForm n i - coordForm n j

@[simp]
private lemma diffForm_apply (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    diffForm n i j x = x i - x j := rfl

private noncomputable def sumForm (n : ℕ) (i j : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  coordForm n i + coordForm n j

@[simp]
private lemma sumForm_apply (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    sumForm n i j x = x i + x j := rfl

/-- Coordinate hyperplane `{x : ℝⁿ | x i = a}` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def typeBCoordHyperplane (n : ℕ) (i : Fin n) (a : ℝ) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  AffineHyperplane.mkOfDual (f := coordForm n i)
    (fun h ↦ by have hi := LinearMap.congr_fun h (WithLp.toLp 2 (Pi.single i (1 : ℝ))); simp at hi)
    a

@[simp, grind =]
theorem mem_typeBCoordHyperplane_iff {n : ℕ} {i : Fin n} {a : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ typeBCoordHyperplane n i a ↔ x i = a := by
  dsimp [typeBCoordHyperplane]
  rw [AffineHyperplane.mem_mkOfDual_iff, coordForm_apply]

theorem parallel_typeBCoordHyperplane (n : ℕ) (i : Fin n) (a₁ a₂ : ℝ) :
    (typeBCoordHyperplane n i a₁).Parallel (typeBCoordHyperplane n i a₂) := by
  simp [typeBCoordHyperplane, AffineHyperplane.parallel_def]

/-- Root-difference hyperplane `{x : ℝⁿ | x i - x j = b}` (`i ≠ j`) in `EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def typeBDiffHyperplane (n : ℕ) (i j : Fin n) (hij : i ≠ j) (b : ℝ) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  AffineHyperplane.mkOfDual (f := diffForm n i j)
    (fun h ↦ by
      have hi := LinearMap.congr_fun h (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
      simp [hij.symm] at hi)
    b

@[simp, grind =]
theorem mem_typeBDiffHyperplane_iff {n : ℕ} {i j : Fin n} {hij : i ≠ j} {b : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ typeBDiffHyperplane n i j hij b ↔ x i - x j = b := by
  dsimp [typeBDiffHyperplane]
  rw [AffineHyperplane.mem_mkOfDual_iff, diffForm_apply]

theorem typeBDiffHyperplane_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) (b : ℝ) :
    typeBDiffHyperplane n j i hij.symm (-b) = typeBDiffHyperplane n i j hij b := by
  ext x
  simp only [mem_typeBDiffHyperplane_iff]
  constructor <;> intro h <;> linarith

theorem parallel_typeBDiffHyperplane (n : ℕ) (i j : Fin n) (hij : i ≠ j) (b₁ b₂ : ℝ) :
    (typeBDiffHyperplane n i j hij b₁).Parallel (typeBDiffHyperplane n i j hij b₂) := by
  simp [typeBDiffHyperplane, AffineHyperplane.parallel_def]

/-- Root-sum hyperplane `{x : ℝⁿ | x i + x j = c}` (`i ≠ j`) in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def typeBSumHyperplane (n : ℕ) (i j : Fin n) (hij : i ≠ j) (c : ℝ) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  AffineHyperplane.mkOfDual (f := sumForm n i j)
    (fun h ↦ by
      have hi := LinearMap.congr_fun h (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
      simp [hij.symm] at hi)
    c

@[simp, grind =]
theorem mem_typeBSumHyperplane_iff {n : ℕ} {i j : Fin n} {hij : i ≠ j} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ typeBSumHyperplane n i j hij c ↔ x i + x j = c := by
  dsimp [typeBSumHyperplane]
  rw [AffineHyperplane.mem_mkOfDual_iff, sumForm_apply]

theorem typeBSumHyperplane_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℝ) :
    typeBSumHyperplane n j i hij.symm c = typeBSumHyperplane n i j hij c := by
  ext x
  simp only [mem_typeBSumHyperplane_iff, add_comm]

theorem parallel_typeBSumHyperplane (n : ℕ) (i j : Fin n) (hij : i ≠ j) (c₁ c₂ : ℝ) :
    (typeBSumHyperplane n i j hij c₁).Parallel (typeBSumHyperplane n i j hij c₂) := by
  simp [typeBSumHyperplane, AffineHyperplane.parallel_def]

/-- The Coxeter arrangement `\mathrm{Cox}_{\mathcal{B}}(n)` of type `B_n` in `ℝⁿ`,
consisting of `{x_i = 0}`, `{x_i - x_j = 0}`, and `{x_i + x_j = 0}` (`i ≠ j`). -/
noncomputable def coxeterTypeB (n : ℕ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact (Finset.univ.image fun i : Fin n ↦ typeBCoordHyperplane n i 0) ∪
    ((Finset.univ.offDiag.attach.image fun p ↦
      typeBDiffHyperplane n p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 0) ∪
    (Finset.univ.offDiag.attach.image fun p ↦
      typeBSumHyperplane n p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 0))

@[simp, grind =]
theorem mem_coxeterTypeB_iff {n : ℕ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ coxeterTypeB n ↔
      (∃ i : Fin n, typeBCoordHyperplane n i 0 = H) ∨
      (∃ (i j : Fin n) (hij : i ≠ j), typeBDiffHyperplane n i j hij 0 = H) ∨
      (∃ (i j : Fin n) (hij : i ≠ j), typeBSumHyperplane n i j hij 0 = H) := by
  classical
  simp only [coxeterTypeB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_attach, Subtype.exists, Finset.mem_offDiag, Prod.exists]

/-- Predicate that a finite arrangement `B` in `EuclideanSpace ℝ (Fin n)` is a Type `B_n`
deformation: every hyperplane in `B` is parallel to `{x_i = 0}`, `{x_i - x_j = 0}`, or
`{x_i + x_j = 0}`. -/
def IsTypeBDeformation {n : ℕ}
    (B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∀ H ∈ B,
    (∃ (i : Fin n) (a : ℝ), typeBCoordHyperplane n i a = H) ∨
    (∃ (i j : Fin n) (hij : i ≠ j) (b : ℝ), typeBDiffHyperplane n i j hij b = H) ∨
    (∃ (i j : Fin n) (hij : i ≠ j) (c : ℝ), typeBSumHyperplane n i j hij c = H)

/-- Equivalence characterizing `IsTypeBDeformation B`. -/
theorem isTypeBDeformation_iff {n : ℕ}
    {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    IsTypeBDeformation B ↔
      ∀ H ∈ B,
        (∃ (i : Fin n) (a : ℝ), typeBCoordHyperplane n i a = H) ∨
        (∃ (i j : Fin n) (hij : i ≠ j) (b : ℝ), typeBDiffHyperplane n i j hij b = H) ∨
        (∃ (i j : Fin n) (hij : i ≠ j) (c : ℝ), typeBSumHyperplane n i j hij c = H) :=
  Iff.rfl

/-- Predicate that `B` is a non-degenerate deformation of `\mathrm{Cox}_{\mathcal{B}}(n)`
(Eq. `\label{typeB}`): `IsTypeBDeformation B` together with at least one hyperplane in every
Type `B_n` root direction. -/
def IsNondegTypeBDeformation {n : ℕ}
    (B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Prop :=
  IsTypeBDeformation B ∧
    (∀ i : Fin n, ∃ a : ℝ, typeBCoordHyperplane n i a ∈ B) ∧
    (∀ (i j : Fin n) (hij : i ≠ j), ∃ b : ℝ, typeBDiffHyperplane n i j hij b ∈ B) ∧
    (∀ (i j : Fin n) (hij : i ≠ j), ∃ c : ℝ, typeBSumHyperplane n i j hij c ∈ B)

/-- Equivalence characterizing `IsNondegTypeBDeformation B`. -/
theorem isNondegTypeBDeformation_iff {n : ℕ}
    {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    IsNondegTypeBDeformation B ↔
      IsTypeBDeformation B ∧
        (∀ i : Fin n, ∃ a : ℝ, typeBCoordHyperplane n i a ∈ B) ∧
        (∀ (i j : Fin n) (hij : i ≠ j), ∃ b : ℝ, typeBDiffHyperplane n i j hij b ∈ B) ∧
        (∀ (i j : Fin n) (hij : i ≠ j), ∃ c : ℝ, typeBSumHyperplane n i j hij c ∈ B) :=
  Iff.rfl

theorem isTypeBDeformation_coxeterTypeB (n : ℕ) :
    IsTypeBDeformation (coxeterTypeB n) := by
  intro H hH
  rcases mem_coxeterTypeB_iff.mp hH with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact Or.inl ⟨i, 0, rfl⟩
  · exact Or.inr (Or.inl ⟨i, j, hij, 0, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, j, hij, 0, rfl⟩)

theorem isNondegTypeBDeformation_coxeterTypeB (n : ℕ) :
    IsNondegTypeBDeformation (coxeterTypeB n) :=
  ⟨isTypeBDeformation_coxeterTypeB n,
    fun i ↦ ⟨0, mem_coxeterTypeB_iff.mpr (Or.inl ⟨i, rfl⟩)⟩,
    fun i j hij ↦ ⟨0, mem_coxeterTypeB_iff.mpr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))⟩,
    fun i j hij ↦ ⟨0, mem_coxeterTypeB_iff.mpr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩))⟩⟩

private lemma zero_mem_coxeterTypeB {n : ℕ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} (hH : H ∈ coxeterTypeB n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ H := by
  rcases mem_coxeterTypeB_iff.mp hH with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ <;> simp

/-- Express the coordinate hyperplane `x_i = 0` via its integer defining equation. -/
theorem typeBCoordHyperplane_eq_mkOfIntEq {n : ℕ} (i : Fin n) :
    typeBCoordHyperplane n i 0 =
      mkOfIntEq (a := Pi.single i (1 : ℤ))
        (fun h ↦ by have := congrFun h i; simp at this) 0 := by
  ext x
  rw [mem_typeBCoordHyperplane_iff, mem_mkOfIntEq_iff, Int.cast_zero, Finset.sum_eq_single i]
  · simp
  · intro m _ hmi; simp [Pi.single_eq_of_ne hmi]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Express the difference hyperplane `x_i - x_j = 0` via its integer defining equation. -/
theorem typeBDiffHyperplane_eq_mkOfIntEq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    typeBDiffHyperplane n i j hij 0 =
      mkOfIntEq (a := Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ))
        (fun h ↦ by have := congrFun h i; simp [hij.symm] at this) 0 := by
  ext x
  rw [mem_typeBDiffHyperplane_iff, mem_mkOfIntEq_iff, Int.cast_zero]
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ j)).elim)]
  · simp
  · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
  · intro m _ hmi; simp [Pi.single_eq_of_ne hmi]

private lemma typeBSumHyperplane_eq_mkOfIntEq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    typeBSumHyperplane n i j hij 0 =
      mkOfIntEq (a := Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ))
        (fun h ↦ by have := congrFun h i; simp [hij.symm] at this) 0 := by
  ext x
  rw [mem_typeBSumHyperplane_iff, mem_mkOfIntEq_iff, Int.cast_zero]
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ j)).elim)]
  · simp
  · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
  · intro m _ hmi; simp [Pi.single_eq_of_ne hmi]

/-- The Coxeter arrangement of type `B_n` is rational. -/
theorem isRationalArrangement_coxeterTypeB (n : ℕ) :
    IsRationalArrangement (coxeterTypeB n) := by
  rw [isRationalArrangement_iff]
  intro H hH
  rcases mem_coxeterTypeB_iff.mp hH with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rw [typeBCoordHyperplane_eq_mkOfIntEq]; exact isRationalHyperplane_mkOfIntEq _ 0
  · rw [typeBDiffHyperplane_eq_mkOfIntEq]; exact isRationalHyperplane_mkOfIntEq _ 0
  · rw [typeBSumHyperplane_eq_mkOfIntEq]; exact isRationalHyperplane_mkOfIntEq _ 0

private lemma exists_parallel_coxeterTypeB_of_isTypeBDeformation {n : ℕ}
    {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hB : IsTypeBDeformation B) {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} (hH : H ∈ B) :
    ∃ H₁ ∈ coxeterTypeB n, H.Parallel H₁ := by
  rcases hB H hH with ⟨i, a, rfl⟩ | ⟨i, j, hij, b, rfl⟩ | ⟨i, j, hij, c, rfl⟩
  · exact ⟨typeBCoordHyperplane n i 0, mem_coxeterTypeB_iff.mpr (Or.inl ⟨i, rfl⟩),
      parallel_typeBCoordHyperplane n i a 0⟩
  · exact ⟨typeBDiffHyperplane n i j hij 0,
      mem_coxeterTypeB_iff.mpr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)),
      parallel_typeBDiffHyperplane n i j hij b 0⟩
  · exact ⟨typeBSumHyperplane n i j hij 0,
      mem_coxeterTypeB_iff.mpr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)),
      parallel_typeBSumHyperplane n i j hij c 0⟩

private lemma exists_parallel_of_isNondegTypeBDeformation {n : ℕ}
    {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hB : IsNondegTypeBDeformation B) {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    (hH₀ : H₀ ∈ coxeterTypeB n) :
    ∃ H₁ ∈ B, H₀.Parallel H₁ := by
  rcases mem_coxeterTypeB_iff.mp hH₀ with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · obtain ⟨a, ha⟩ := hB.2.1 i
    exact ⟨typeBCoordHyperplane n i a, ha, parallel_typeBCoordHyperplane n i 0 a⟩
  · obtain ⟨b, hb⟩ := hB.2.2.1 i j hij
    exact ⟨typeBDiffHyperplane n i j hij b, hb, parallel_typeBDiffHyperplane n i j hij 0 b⟩
  · obtain ⟨c, hc⟩ := hB.2.2.2 i j hij
    exact ⟨typeBSumHyperplane n i j hij c, hc, parallel_typeBSumHyperplane n i j hij 0 c⟩

private lemma isTypeBDeformation_of_parallel {n : ℕ}
    {H₀ H₁ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    (hpar : H₀.Parallel H₁)
    (hH₁ : (∃ (i : Fin n) (a : ℝ), typeBCoordHyperplane n i a = H₁) ∨
      (∃ (i j : Fin n) (hij : i ≠ j) (b : ℝ), typeBDiffHyperplane n i j hij b = H₁) ∨
      (∃ (i j : Fin n) (hij : i ≠ j) (c : ℝ), typeBSumHyperplane n i j hij c = H₁)) :
    (∃ (i : Fin n) (a : ℝ), typeBCoordHyperplane n i a = H₀) ∨
      (∃ (i j : Fin n) (hij : i ≠ j) (b : ℝ), typeBDiffHyperplane n i j hij b = H₀) ∨
      (∃ (i j : Fin n) (hij : i ≠ j) (c : ℝ), typeBSumHyperplane n i j hij c = H₀) := by
  obtain ⟨p₀, hp₀⟩ := H₀.nonempty_set
  rcases hH₁ with ⟨i, a, rfl⟩ | ⟨i, j, hij, b, rfl⟩ | ⟨i, j, hij, c, rfl⟩
  · refine Or.inl ⟨i, p₀ i, Subtype.ext (AffineSubspace.ext_of_direction_eq
      ((AffineHyperplane.parallel_def _ _).mp
        ((parallel_typeBCoordHyperplane n i (p₀ i) a).trans hpar.symm)) ⟨p₀, ?_, hp₀⟩)⟩
    change p₀ ∈ typeBCoordHyperplane n i (p₀ i); simp
  · refine Or.inr (Or.inl ⟨i, j, hij, p₀ i - p₀ j, Subtype.ext (AffineSubspace.ext_of_direction_eq
      ((AffineHyperplane.parallel_def _ _).mp
        ((parallel_typeBDiffHyperplane n i j hij (p₀ i - p₀ j) b).trans hpar.symm))
      ⟨p₀, ?_, hp₀⟩)⟩)
    change p₀ ∈ typeBDiffHyperplane n i j hij (p₀ i - p₀ j); simp
  · refine Or.inr (Or.inr ⟨i, j, hij, p₀ i + p₀ j, Subtype.ext (AffineSubspace.ext_of_direction_eq
      ((AffineHyperplane.parallel_def _ _).mp
        ((parallel_typeBSumHyperplane n i j hij (p₀ i + p₀ j) c).trans hpar.symm))
      ⟨p₀, ?_, hp₀⟩)⟩)
    change p₀ ∈ typeBSumHyperplane n i j hij (p₀ i + p₀ j); simp

private lemma isNondegTypeBDeformation_insert_of_parallel {n : ℕ}
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))]
    {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hB : IsNondegTypeBDeformation B)
    {H₀ H₁ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    (hH₁ : H₁ ∈ B) (hpar : H₀.Parallel H₁) :
    IsNondegTypeBDeformation (insert H₀ B) := by
  refine ⟨fun H hH ↦ ?_,
    fun i ↦ let ⟨a, ha⟩ := hB.2.1 i; ⟨a, Finset.mem_insert_of_mem ha⟩,
    fun i j hij ↦ let ⟨b, hb⟩ := hB.2.2.1 i j hij; ⟨b, Finset.mem_insert_of_mem hb⟩,
    fun i j hij ↦ let ⟨c, hc⟩ := hB.2.2.2 i j hij; ⟨c, Finset.mem_insert_of_mem hc⟩⟩
  rcases Finset.mem_insert.mp hH with rfl | hHB
  · exact isTypeBDeformation_of_parallel hpar (hB.1 H₁ hH₁)
  · exact hB.1 H hHB

end TypeBDefs

/-! ### 2. Restriction stability for non-degenerate Type $B_{n+1}$ deformations (Lemma 3.2) -/

section Lemma32

private def projDrop {n : ℕ} (l : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun u : Fin n ↦ x (l.succAbove u))

@[simp]
private lemma projDrop_apply {n : ℕ} (l : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (u : Fin n) : projDrop l x u = x (l.succAbove u) := rfl

private lemma projDrop_add {n : ℕ} (l : Fin (n + 1)) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    projDrop l (x + y) = projDrop l x + projDrop l y := rfl

private lemma eq_or_exists_succAbove {n : ℕ} (l i : Fin (n + 1)) :
    i = l ∨ ∃ u : Fin n, l.succAbove u = i :=
  l.succAboveCases (Or.inl rfl) (fun u ↦ Or.inr ⟨u, rfl⟩) i

private noncomputable def elimCoordEquiv {n : ℕ}
    (H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (l : Fin (n + 1)) (φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (d : ℝ)
    (hH₀ : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ∈ H₀ ↔ x l = d + φ (projDrop l x)) :
    ↥H₀ ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := projDrop l x.1
  invFun y :=
    ⟨WithLp.toLp 2 (@Fin.insertNth n (fun _ ↦ ℝ) l (d + φ y) (fun u ↦ y u)),
      (hH₀ _).mpr (by
        have hproj : projDrop l
            (WithLp.toLp 2 (@Fin.insertNth n (fun _ ↦ ℝ) l (d + φ y) (fun u ↦ y u))) = y := by
          ext u; simp [Fin.insertNth_apply_succAbove]
        rw [hproj]
        change @Fin.insertNth n (fun _ ↦ ℝ) l (d + φ y) (fun u ↦ y u) l = d + φ y
        simp [Fin.insertNth_apply_same])⟩
  left_inv x := Subtype.ext <| by
    ext i
    rcases eq_or_exists_succAbove l i with hi | ⟨u, hi⟩
    · rw [hi]
      change @Fin.insertNth n (fun _ ↦ ℝ) l (d + φ (projDrop l x.1))
        (fun u ↦ x.1 (l.succAbove u)) l = x.1 l
      simp [Fin.insertNth_apply_same, ← (hH₀ x.1).mp x.2]
    · rw [← hi]
      change @Fin.insertNth n (fun _ ↦ ℝ) l (d + φ (projDrop l x.1))
        (fun u ↦ x.1 (l.succAbove u)) (l.succAbove u) = x.1 (l.succAbove u)
      simp [Fin.insertNth_apply_succAbove]
  right_inv y := by
    ext u
    change @Fin.insertNth n (fun _ ↦ ℝ) l (d + φ y) (fun v ↦ y v) (l.succAbove u) = y u
    simp [Fin.insertNth_apply_succAbove]
  linear :=
    { toFun := fun v ↦ projDrop l v.1
      invFun := fun w ↦
        ⟨WithLp.toLp 2 (@Fin.insertNth n (fun _ ↦ ℝ) l (φ w) (fun u ↦ w u)), by
          obtain ⟨p₀, hp₀⟩ := H₀.nonempty_set
          rw [← H₀.1.vadd_mem_iff_mem_direction _ hp₀]
          change WithLp.toLp 2 (@Fin.insertNth n (fun _ ↦ ℝ) l (φ w) (fun u ↦ w u)) + p₀ ∈ H₀
          rw [hH₀]
          have hp₀l : p₀ l = d + φ (projDrop l p₀) := (hH₀ p₀).mp hp₀
          have hproj :
              projDrop l
                (WithLp.toLp 2 (@Fin.insertNth n (fun _ ↦ ℝ) l (φ w) (fun u ↦ w u)) + p₀) =
                w + projDrop l p₀ := by
            ext u; simp [Fin.insertNth_apply_succAbove]
          rw [hproj, map_add]
          change @Fin.insertNth n (fun _ ↦ ℝ) l (φ w) (fun u ↦ w u) l + p₀ l =
            d + (φ w + φ (projDrop l p₀))
          simp [Fin.insertNth_apply_same, hp₀l]; ring⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext <| by
        obtain ⟨p₀, hp₀⟩ := H₀.nonempty_set
        have hvp : v.1 +ᵥ p₀ ∈ H₀ := H₀.1.vadd_mem_of_mem_direction v.2 hp₀
        have hv_eq : v.1 l = φ (projDrop l v.1) := by
          have h1 : (v.1 + p₀) l = d + φ (projDrop l (v.1 + p₀)) := (hH₀ (v.1 + p₀)).mp hvp
          have h2 : p₀ l = d + φ (projDrop l p₀) := (hH₀ p₀).mp hp₀
          rw [projDrop_add, map_add] at h1
          change v.1 l + p₀ l = d + (φ (projDrop l v.1) + φ (projDrop l p₀)) at h1
          linarith
        ext i
        rcases eq_or_exists_succAbove l i with hi | ⟨u, hi⟩
        · rw [hi]
          change @Fin.insertNth n (fun _ ↦ ℝ) l (φ (projDrop l v.1))
            (fun u ↦ v.1 (l.succAbove u)) l = v.1 l
          simp [Fin.insertNth_apply_same, hv_eq]
        · rw [← hi]
          change @Fin.insertNth n (fun _ ↦ ℝ) l (φ (projDrop l v.1))
            (fun u ↦ v.1 (l.succAbove u)) (l.succAbove u) = v.1 (l.succAbove u)
          simp [Fin.insertNth_apply_succAbove]
      right_inv := fun w ↦ by
        ext u
        change @Fin.insertNth n (fun _ ↦ ℝ) l (φ w) (fun v ↦ w v) (l.succAbove u) = w u
        simp [Fin.insertNth_apply_succAbove] }
  map_vadd' _ _ := rfl

private lemma elimCoordEquiv_symm_apply_same {n : ℕ}
    {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {l : Fin (n + 1)} {φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ} {d : ℝ}
    (hH₀ : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ∈ H₀ ↔ x l = d + φ (projDrop l x))
    (y : EuclideanSpace ℝ (Fin n)) :
    (((elimCoordEquiv H₀ l φ d hH₀).symm y : ↥H₀) : EuclideanSpace ℝ (Fin (n + 1))) l =
      d + φ y := by
  change @Fin.insertNth n (fun _ ↦ ℝ) l (d + φ y) (fun u ↦ y u) l = d + φ y
  simp [Fin.insertNth_apply_same]

private lemma elimCoordEquiv_symm_apply_succAbove {n : ℕ}
    {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {l : Fin (n + 1)} {φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ} {d : ℝ}
    (hH₀ : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ∈ H₀ ↔ x l = d + φ (projDrop l x))
    (y : EuclideanSpace ℝ (Fin n)) (u : Fin n) :
    (((elimCoordEquiv H₀ l φ d hH₀).symm y : ↥H₀) : EuclideanSpace ℝ (Fin (n + 1)))
      (l.succAbove u) = y u := by
  change @Fin.insertNth n (fun _ ↦ ℝ) l (d + φ y) (fun v ↦ y v) (l.succAbove u) = y u
  simp [Fin.insertNth_apply_succAbove]

private lemma false_of_restrict_const {n : ℕ}
    {H₀ H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hne : H ≠ H₀)
    (hinter : ((H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (H : Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty)
    (e : ↥H₀ ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hconst : ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ (restrictHyperplane hne hinter).map e ↔ (0 : ℝ) = r) : False := by
  obtain ⟨y₀, hy₀⟩ := ((restrictHyperplane hne hinter).map e).nonempty_set
  have hr : (0 : ℝ) = r := (hconst y₀).mp hy₀
  have hsub : (H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (H : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro x hx
    have hy : e ⟨x, hx⟩ ∈ (restrictHyperplane hne hinter).map e := (hconst _).mpr hr
    rw [AffineHyperplane.mem_map_iff, e.symm_apply_apply, mem_restrictHyperplane_iff] at hy
    exact hy
  have hdir_le : H₀.direction ≤ H.direction := AffineSubspace.direction_le hsub
  have hdir_eq : H₀.direction = H.direction := by
    by_contra hne_dir
    exact H.direction_ne_top (H₀.isCoatom_direction.2 _ (lt_of_le_of_ne hdir_le hne_dir))
  obtain ⟨p, hp₀, hpH⟩ := hinter
  exact hne (Subtype.ext (AffineSubspace.ext_of_direction_eq hdir_eq.symm ⟨p, hpH, hp₀⟩))

private lemma restricts_typeB_of_elimCoordEquiv {n : ℕ}
    {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {l : Fin (n + 1)} {φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ} {d : ℝ}
    (hH₀ : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ∈ H₀ ↔ x l = d + φ (projDrop l x))
    (hφ_case : φ = 0 ∨ ∃ k₀ : Fin n, φ = coordForm n k₀ ∨ φ = -coordForm n k₀)
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hH_typeB : (∃ (i : Fin (n + 1)) (a : ℝ), typeBCoordHyperplane (n + 1) i a = H) ∨
      (∃ (i j : Fin (n + 1)) (hij : i ≠ j) (b : ℝ), typeBDiffHyperplane (n + 1) i j hij b = H) ∨
      (∃ (i j : Fin (n + 1)) (hij : i ≠ j) (c : ℝ), typeBSumHyperplane (n + 1) i j hij c = H))
    (hne : H ≠ H₀)
    (hinter : ((H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (H : Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty) :
    (∃ (u : Fin n) (a : ℝ),
        typeBCoordHyperplane n u a =
          (restrictHyperplane hne hinter).map (elimCoordEquiv H₀ l φ d hH₀)) ∨
    (∃ (u v : Fin n) (huv : u ≠ v) (b : ℝ),
        typeBDiffHyperplane n u v huv b =
          (restrictHyperplane hne hinter).map (elimCoordEquiv H₀ l φ d hH₀)) ∨
    (∃ (u v : Fin n) (huv : u ≠ v) (c : ℝ),
        typeBSumHyperplane n u v huv c =
          (restrictHyperplane hne hinter).map (elimCoordEquiv H₀ l φ d hH₀)) := by
  let e := elimCoordEquiv H₀ l φ d hH₀
  have hmem_K : ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ (restrictHyperplane hne hinter).map e ↔
        ((e.symm y : ↥H₀) : EuclideanSpace ℝ (Fin (n + 1))) ∈ H := fun y ↦ by
    rw [AffineHyperplane.mem_map_iff, mem_restrictHyperplane_iff]
  have h_l_eq : ∀ (r : ℝ),
      (∀ y : EuclideanSpace ℝ (Fin n), y ∈ (restrictHyperplane hne hinter).map e ↔ d + φ y = r) →
      (∃ (u : Fin n) (a : ℝ),
          typeBCoordHyperplane n u a = (restrictHyperplane hne hinter).map e) ∨
      (∃ (u v : Fin n) (huv : u ≠ v) (b : ℝ),
          typeBDiffHyperplane n u v huv b = (restrictHyperplane hne hinter).map e) ∨
      (∃ (u v : Fin n) (huv : u ≠ v) (c : ℝ),
          typeBSumHyperplane n u v huv c = (restrictHyperplane hne hinter).map e) := by
    intro r hK
    rcases hφ_case with rfl | ⟨k₀, rfl | rfl⟩
    · exact False.elim (false_of_restrict_const hne hinter e (r := r - d) fun y ↦ by
        rw [hK]; change d + 0 = r ↔ 0 = r - d; constructor <;> intro h <;> linarith)
    · refine Or.inl ⟨k₀, r - d, AffineHyperplane.ext fun y ↦ ?_⟩
      rw [mem_typeBCoordHyperplane_iff, hK]
      change y k₀ = r - d ↔ d + y k₀ = r; constructor <;> intro h <;> linarith
    · refine Or.inl ⟨k₀, d - r, AffineHyperplane.ext fun y ↦ ?_⟩
      rw [mem_typeBCoordHyperplane_iff, hK]
      change y k₀ = d - r ↔ d + -y k₀ = r; constructor <;> intro h <;> linarith
  have h_l_sub : ∀ (v : Fin n) (r : ℝ),
      (∀ y : EuclideanSpace ℝ (Fin n),
        y ∈ (restrictHyperplane hne hinter).map e ↔ (d + φ y) - y v = r) →
      (∃ (u : Fin n) (a : ℝ),
          typeBCoordHyperplane n u a = (restrictHyperplane hne hinter).map e) ∨
      (∃ (u v' : Fin n) (huv : u ≠ v') (b : ℝ),
          typeBDiffHyperplane n u v' huv b = (restrictHyperplane hne hinter).map e) ∨
      (∃ (u v' : Fin n) (huv : u ≠ v') (c : ℝ),
          typeBSumHyperplane n u v' huv c = (restrictHyperplane hne hinter).map e) := by
    intro v r hK
    rcases hφ_case with rfl | ⟨k₀, rfl | rfl⟩
    · refine Or.inl ⟨v, d - r, AffineHyperplane.ext fun y ↦ ?_⟩
      rw [mem_typeBCoordHyperplane_iff, hK]
      change y v = d - r ↔ (d + 0) - y v = r; constructor <;> intro h <;> linarith
    · by_cases hkv : k₀ = v
      · subst hkv
        exact False.elim (false_of_restrict_const hne hinter e (r := r - d) fun y ↦ by
          rw [hK]; change (d + y k₀) - y k₀ = r ↔ 0 = r - d
          constructor <;> intro h <;> linarith)
      · refine Or.inr (Or.inl ⟨k₀, v, hkv, r - d, AffineHyperplane.ext fun y ↦ ?_⟩)
        rw [mem_typeBDiffHyperplane_iff, hK]
        change y k₀ - y v = r - d ↔ (d + y k₀) - y v = r; constructor <;> intro h <;> linarith
    · by_cases hkv : k₀ = v
      · subst hkv
        refine Or.inl ⟨k₀, (d - r) / 2, AffineHyperplane.ext fun y ↦ ?_⟩
        rw [mem_typeBCoordHyperplane_iff, hK]
        change y k₀ = (d - r) / 2 ↔ (d + -y k₀) - y k₀ = r; constructor <;> intro h <;> linarith
      · refine Or.inr (Or.inr ⟨k₀, v, hkv, d - r, AffineHyperplane.ext fun y ↦ ?_⟩)
        rw [mem_typeBSumHyperplane_iff, hK]
        change y k₀ + y v = d - r ↔ (d + -y k₀) - y v = r; constructor <;> intro h <;> linarith
  have h_l_add : ∀ (v : Fin n) (r : ℝ),
      (∀ y : EuclideanSpace ℝ (Fin n),
        y ∈ (restrictHyperplane hne hinter).map e ↔ (d + φ y) + y v = r) →
      (∃ (u : Fin n) (a : ℝ),
          typeBCoordHyperplane n u a = (restrictHyperplane hne hinter).map e) ∨
      (∃ (u v' : Fin n) (huv : u ≠ v') (b : ℝ),
          typeBDiffHyperplane n u v' huv b = (restrictHyperplane hne hinter).map e) ∨
      (∃ (u v' : Fin n) (huv : u ≠ v') (c : ℝ),
          typeBSumHyperplane n u v' huv c = (restrictHyperplane hne hinter).map e) := by
    intro v r hK
    rcases hφ_case with rfl | ⟨k₀, rfl | rfl⟩
    · refine Or.inl ⟨v, r - d, AffineHyperplane.ext fun y ↦ ?_⟩
      rw [mem_typeBCoordHyperplane_iff, hK]
      change y v = r - d ↔ (d + 0) + y v = r; constructor <;> intro h <;> linarith
    · by_cases hkv : k₀ = v
      · subst hkv
        refine Or.inl ⟨k₀, (r - d) / 2, AffineHyperplane.ext fun y ↦ ?_⟩
        rw [mem_typeBCoordHyperplane_iff, hK]
        change y k₀ = (r - d) / 2 ↔ (d + y k₀) + y k₀ = r; constructor <;> intro h <;> linarith
      · refine Or.inr (Or.inr ⟨k₀, v, hkv, r - d, AffineHyperplane.ext fun y ↦ ?_⟩)
        rw [mem_typeBSumHyperplane_iff, hK]
        change y k₀ + y v = r - d ↔ (d + y k₀) + y v = r; constructor <;> intro h <;> linarith
    · by_cases hkv : k₀ = v
      · subst hkv
        exact False.elim (false_of_restrict_const hne hinter e (r := r - d) fun y ↦ by
          rw [hK]; change (d + -y k₀) + y k₀ = r ↔ 0 = r - d
          constructor <;> intro h <;> linarith)
      · refine Or.inr (Or.inl ⟨k₀, v, hkv, d - r, AffineHyperplane.ext fun y ↦ ?_⟩)
        rw [mem_typeBDiffHyperplane_iff, hK]
        change y k₀ - y v = d - r ↔ (d + -y k₀) + y v = r
        exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  rcases hH_typeB with ⟨i, a, rfl⟩ | ⟨i, j, hij, b, rfl⟩ | ⟨i, j, hij, c, rfl⟩
  · rcases eq_or_exists_succAbove l i with hi | ⟨u, hi⟩
    · refine h_l_eq a fun y ↦ ?_
      rw [hmem_K, mem_typeBCoordHyperplane_iff, hi, elimCoordEquiv_symm_apply_same]
    · refine Or.inl ⟨u, a, AffineHyperplane.ext fun y ↦ ?_⟩
      rw [mem_typeBCoordHyperplane_iff, hmem_K, mem_typeBCoordHyperplane_iff, ← hi,
        elimCoordEquiv_symm_apply_succAbove]
  · rcases eq_or_exists_succAbove l i with hi | ⟨u, hi⟩
    · rcases eq_or_exists_succAbove l j with hj | ⟨v, hj⟩
      · exact (hij (hi.trans hj.symm)).elim
      · refine h_l_sub v b fun y ↦ ?_
        rw [hmem_K, mem_typeBDiffHyperplane_iff, hi, ← hj, elimCoordEquiv_symm_apply_same,
          elimCoordEquiv_symm_apply_succAbove]
    · rcases eq_or_exists_succAbove l j with hj | ⟨v, hj⟩
      · refine h_l_sub u (-b) fun y ↦ ?_
        rw [hmem_K, mem_typeBDiffHyperplane_iff, hj, ← hi, elimCoordEquiv_symm_apply_same,
          elimCoordEquiv_symm_apply_succAbove]
        constructor <;> intro h <;> linarith
      · have huv : u ≠ v := fun h ↦ hij (hi.symm.trans ((congrArg l.succAbove h).trans hj))
        refine Or.inr (Or.inl ⟨u, v, huv, b, AffineHyperplane.ext fun y ↦ ?_⟩)
        rw [mem_typeBDiffHyperplane_iff, hmem_K, mem_typeBDiffHyperplane_iff, ← hi, ← hj,
          elimCoordEquiv_symm_apply_succAbove, elimCoordEquiv_symm_apply_succAbove]
  · rcases eq_or_exists_succAbove l i with hi | ⟨u, hi⟩
    · rcases eq_or_exists_succAbove l j with hj | ⟨v, hj⟩
      · exact (hij (hi.trans hj.symm)).elim
      · refine h_l_add v c fun y ↦ ?_
        rw [hmem_K, mem_typeBSumHyperplane_iff, hi, ← hj, elimCoordEquiv_symm_apply_same,
          elimCoordEquiv_symm_apply_succAbove]
    · rcases eq_or_exists_succAbove l j with hj | ⟨v, hj⟩
      · refine h_l_add u c fun y ↦ ?_
        rw [hmem_K, mem_typeBSumHyperplane_iff, hj, ← hi, elimCoordEquiv_symm_apply_same,
          elimCoordEquiv_symm_apply_succAbove, add_comm (y u)]
      · have huv : u ≠ v := fun h ↦ hij (hi.symm.trans ((congrArg l.succAbove h).trans hj))
        refine Or.inr (Or.inr ⟨u, v, huv, c, AffineHyperplane.ext fun y ↦ ?_⟩)
        rw [mem_typeBSumHyperplane_iff, hmem_K, mem_typeBSumHyperplane_iff, ← hi, ← hj,
          elimCoordEquiv_symm_apply_succAbove, elimCoordEquiv_symm_apply_succAbove]

private lemma mem_restrictAlong_of_witness {n : ℕ}
    {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    {H₀ H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {K : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    {l : Fin (n + 1)} {φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ} {d : ℝ}
    (hH₀ : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ∈ H₀ ↔ x l = d + φ (projDrop l x))
    (hHB : H ∈ B) (u : Fin n) (r : ℝ)
    (hK_iff : ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ K ↔ ((elimCoordEquiv H₀ l φ d hH₀).symm y : EuclideanSpace ℝ (Fin (n + 1))) ∈ H)
    (h_ne_val : (WithLp.toLp 2 (Pi.single u (r + 1) : Fin n → ℝ)) ∉ K)
    (h_mem_val : (WithLp.toLp 2 (Pi.single u r : Fin n → ℝ)) ∈ K) :
    K ∈ restrictAlong B H₀ (elimCoordEquiv H₀ l φ d hH₀) := by
  let e := elimCoordEquiv H₀ l φ d hH₀
  let y₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single u (r + 1) : Fin n → ℝ)
  let y₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single u r : Fin n → ℝ)
  have hne : H ≠ H₀ := fun hEq ↦ h_ne_val ((hK_iff y₁).mpr (hEq.symm ▸ (e.symm y₁).2))
  have hinter : ((H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (H : Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty :=
    ⟨((e.symm y₀ : ↥H₀) : EuclideanSpace ℝ (Fin (n + 1))), (e.symm y₀).2, (hK_iff y₀).mp h_mem_val⟩
  have hK_eq : (restrictHyperplane hne hinter).map e = K := by
    ext y
    rw [AffineHyperplane.mem_map_iff, mem_restrictHyperplane_iff, hK_iff]
  rw [← hK_eq, mem_restrictAlong_iff, ← AffineHyperplane.map_symm, Equiv.symm_apply_apply]
  exact mem_restrictAffine_iff.mpr ⟨H, hHB, hne, hinter, rfl⟩

private lemma nondeg_restrictAlong_of_elimCoordEquiv {n : ℕ}
    {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    (hB : IsNondegTypeBDeformation B)
    {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {l : Fin (n + 1)} {φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ} {d : ℝ}
    (hH₀ : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ∈ H₀ ↔ x l = d + φ (projDrop l x))
    (hφ_case : φ = 0 ∨ ∃ k₀ : Fin n, φ = coordForm n k₀ ∨ φ = -coordForm n k₀) :
    IsNondegTypeBDeformation (restrictAlong B H₀ (elimCoordEquiv H₀ l φ d hH₀)) := by
  let e := elimCoordEquiv H₀ l φ d hH₀
  refine ⟨fun K' hK' ↦ ?_, fun u ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [mem_restrictAlong_iff, mem_restrictAffine_iff] at hK'
    obtain ⟨H, hHB, hne, hinter, hEq⟩ := hK'
    have hK'_eq : (restrictHyperplane hne hinter).map e = K' := by
      rw [hEq, ← AffineHyperplane.map_symm, Equiv.apply_symm_apply]
    rw [← hK'_eq]
    exact restricts_typeB_of_elimCoordEquiv hH₀ hφ_case (hB.1 H hHB) hne hinter
  · obtain ⟨b, hb⟩ := hB.2.1 (l.succAbove u)
    refine ⟨b, mem_restrictAlong_of_witness hH₀ hb u b (fun y ↦ ?_) ?_ ?_⟩
    · rw [mem_typeBCoordHyperplane_iff, mem_typeBCoordHyperplane_iff,
        elimCoordEquiv_symm_apply_succAbove]
    · rw [mem_typeBCoordHyperplane_iff]
      change (Pi.single u (b + 1) : Fin n → ℝ) u ≠ b
      simp
    · rw [mem_typeBCoordHyperplane_iff]
      change (Pi.single u b : Fin n → ℝ) u = b
      simp
  · let i := l.succAbove u
    let j := l.succAbove v
    have hij : i ≠ j := l.succAbove_right_injective.ne huv
    obtain ⟨b, hb⟩ := hB.2.2.1 i j hij
    refine ⟨b, mem_restrictAlong_of_witness hH₀ hb u b (fun y ↦ ?_) ?_ ?_⟩
    · rw [mem_typeBDiffHyperplane_iff, mem_typeBDiffHyperplane_iff,
        elimCoordEquiv_symm_apply_succAbove, elimCoordEquiv_symm_apply_succAbove]
    · rw [mem_typeBDiffHyperplane_iff]
      change (Pi.single u (b + 1) : Fin n → ℝ) u - (Pi.single u (b + 1) : Fin n → ℝ) v ≠ b
      simp [huv.symm]
    · rw [mem_typeBDiffHyperplane_iff]
      change (Pi.single u b : Fin n → ℝ) u - (Pi.single u b : Fin n → ℝ) v = b
      simp [huv.symm]
  · let i := l.succAbove u
    let j := l.succAbove v
    have hij : i ≠ j := l.succAbove_right_injective.ne huv
    obtain ⟨c, hc⟩ := hB.2.2.2 i j hij
    refine ⟨c, mem_restrictAlong_of_witness hH₀ hc u c (fun y ↦ ?_) ?_ ?_⟩
    · rw [mem_typeBSumHyperplane_iff, mem_typeBSumHyperplane_iff,
        elimCoordEquiv_symm_apply_succAbove, elimCoordEquiv_symm_apply_succAbove]
    · rw [mem_typeBSumHyperplane_iff]
      change (Pi.single u (c + 1) : Fin n → ℝ) u + (Pi.single u (c + 1) : Fin n → ℝ) v ≠ c
      simp [huv.symm]
    · rw [mem_typeBSumHyperplane_iff]
      change (Pi.single u c : Fin n → ℝ) u + (Pi.single u c : Fin n → ℝ) v = c
      simp [huv.symm]

private lemma exists_succAbove_eq_of_ne {n : ℕ} {k l : Fin (n + 1)} (hkl : k ≠ l) :
    ∃ k₀ : Fin n, l.succAbove k₀ = k :=
  (eq_or_exists_succAbove l k).resolve_left hkl

/-- **Lemma 3.2**: The restriction of a non-degenerate Type `B_{n+1}`
deformation `B` to any hyperplane `H₀ ∈ B` is isomorphic (via coordinate projection omitting `k` in
Case 1 or `l` in Cases 2 and 3) to a non-degenerate Type `B_n` deformation in `ℝⁿ`. -/
theorem isNondegTypeBDeformation_restrictAlong_typeB
    {n : ℕ} {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    (hB : IsNondegTypeBDeformation B)
    {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hH₀ : H₀ ∈ B) :
    ∃ e : ↥H₀ ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      IsNondegTypeBDeformation (restrictAlong B H₀ e) := by
  rcases hB.1 H₀ hH₀ with ⟨k, a, rfl⟩ | ⟨k, l, hkl, a, rfl⟩ | ⟨k, l, hkl, a, rfl⟩
  · have hH₀_iff : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        x ∈ typeBCoordHyperplane (n + 1) k a ↔ x k = a + (0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
          (projDrop k x) := fun x ↦ by
      rw [mem_typeBCoordHyperplane_iff, LinearMap.zero_apply, add_zero]
    exact ⟨elimCoordEquiv _ k 0 a hH₀_iff,
      nondeg_restrictAlong_of_elimCoordEquiv hB hH₀_iff (Or.inl rfl)⟩
  · obtain ⟨k₀, hk₀⟩ := exists_succAbove_eq_of_ne hkl
    have hH₀_iff : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        x ∈ typeBDiffHyperplane (n + 1) k l hkl a ↔
          x l = (-a) + coordForm n k₀ (projDrop l x) := fun x ↦ by
      rw [mem_typeBDiffHyperplane_iff, coordForm_apply, projDrop_apply, hk₀]
      constructor <;> intro h <;> linarith
    exact ⟨elimCoordEquiv _ l (coordForm n k₀) (-a) hH₀_iff,
      nondeg_restrictAlong_of_elimCoordEquiv hB hH₀_iff (Or.inr ⟨k₀, Or.inl rfl⟩)⟩
  · obtain ⟨k₀, hk₀⟩ := exists_succAbove_eq_of_ne hkl
    have hH₀_iff : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        x ∈ typeBSumHyperplane (n + 1) k l hkl a ↔
          x l = a + (-coordForm n k₀) (projDrop l x) := fun x ↦ by
      rw [mem_typeBSumHyperplane_iff, LinearMap.neg_apply, coordForm_apply, projDrop_apply, hk₀]
      constructor <;> intro h <;> linarith
    exact ⟨elimCoordEquiv _ l (-coordForm n k₀) a hH₀_iff,
      nondeg_restrictAlong_of_elimCoordEquiv hB hH₀_iff (Or.inr ⟨k₀, Or.inr rfl⟩)⟩

end Lemma32

/-! ### 3. Coxeter Type $B_n$ characteristic polynomial, region count, and level counts -/

section CoxeterTypeBBase

/-- An integer defining equation with a unit coefficient `|a i| = 1` has primitive content `1`. -/
theorem intEqGcd_eq_one_of_natAbs_eq_one {n : ℕ} {a : Fin n → ℤ} {i : Fin n}
    (hi : (a i).natAbs = 1) (b : ℤ) : intEqGcd a b = 1 := by
  rw [intEqGcd_def]
  have hdvd : (Finset.univ.gcd fun j : Fin n ↦ (a j).natAbs) ∣ 1 :=
    hi ▸ Finset.gcd_dvd (Finset.mem_univ i)
  exact Nat.eq_one_of_dvd_one (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hdvd)

/-- Membership in the mod-`p` reduction of the coordinate hyperplane `x_i = 0`. -/
theorem mem_modHyperplane_typeBCoord {n p : ℕ} [Fact p.Prime] (i : Fin n)
    (x : Fin n → ZMod p) :
    x ∈ modHyperplane (ZMod p) (typeBCoordHyperplane n i 0) ↔ x i = 0 := by
  have h1 : IsUnit ((1 : ℕ) : ZMod p) := by simp
  have h1i : ((Pi.single i (1 : ℤ) : Fin n → ℤ) i).natAbs = 1 := by
    rw [Pi.single_eq_same]; rfl
  rw [typeBCoordHyperplane_eq_mkOfIntEq,
    mem_modHyperplane_of_isIntDefiningEq_of_isUnit (ZMod p) (isIntDefiningEq_mkOfIntEq _ 0)
      ((intEqGcd_eq_one_of_natAbs_eq_one h1i 0) ▸ h1),
    Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
  · simp
  · intro m _ hmi; simp [Pi.single_eq_of_ne hmi]

/-- Membership in the mod-`p` reduction of the difference hyperplane `x_i - x_j = 0`. -/
theorem mem_modHyperplane_typeBDiff {n p : ℕ} [Fact p.Prime] {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → ZMod p) :
    x ∈ modHyperplane (ZMod p) (typeBDiffHyperplane n i j hij 0) ↔ x i = x j := by
  have h1 : IsUnit ((1 : ℕ) : ZMod p) := by simp
  have h1i : ((Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) : Fin n → ℤ) i).natAbs = 1 := by
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hij]
  rw [typeBDiffHyperplane_eq_mkOfIntEq,
    mem_modHyperplane_of_isIntDefiningEq_of_isUnit (ZMod p) (isIntDefiningEq_mkOfIntEq _ 0)
      ((intEqGcd_eq_one_of_natAbs_eq_one h1i 0) ▸ h1)]
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Int.cast_zero]
  rw [Finset.sum_eq_single i _ (fun m ↦ (m (Finset.mem_univ i)).elim),
    Finset.sum_eq_single j _ (fun m ↦ (m (Finset.mem_univ j)).elim)]
  · simp [sub_eq_zero]
  · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
  · intro m _ hmi; simp [Pi.single_eq_of_ne hmi]

private lemma mem_modHyperplane_typeBSum {n p : ℕ} [Fact p.Prime] {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → ZMod p) :
    x ∈ modHyperplane (ZMod p) (typeBSumHyperplane n i j hij 0) ↔ x i = -x j := by
  have h1 : IsUnit ((1 : ℕ) : ZMod p) := by simp
  have h1i : ((Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) : Fin n → ℤ) i).natAbs = 1 := by
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hij]
  rw [typeBSumHyperplane_eq_mkOfIntEq,
    mem_modHyperplane_of_isIntDefiningEq_of_isUnit (ZMod p) (isIntDefiningEq_mkOfIntEq _ 0)
      ((intEqGcd_eq_one_of_natAbs_eq_one h1i 0) ▸ h1)]
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, Int.cast_zero]
  rw [Finset.sum_eq_single i _ (fun m ↦ (m (Finset.mem_univ i)).elim),
    Finset.sum_eq_single j _ (fun m ↦ (m (Finset.mem_univ j)).elim)]
  · simp [add_eq_zero_iff_eq_neg]
  · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
  · intro m _ hmi; simp [Pi.single_eq_of_ne hmi]

private lemma modComplement_coxeterTypeB_iff {n p : ℕ} [Fact p.Prime]
    (x : Fin n → ZMod p) :
    x ∈ modComplement (ZMod p) (coxeterTypeB n) ↔
      (∀ i : Fin n, x i ≠ 0) ∧ (∀ (i j : Fin n), i ≠ j → x i ≠ x j ∧ x i ≠ -x j) := by
  rw [mem_modComplement_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · simpa [mem_modHyperplane_typeBCoord] using
      h (typeBCoordHyperplane n i 0) (mem_coxeterTypeB_iff.mpr (Or.inl ⟨i, rfl⟩))
  · simpa [mem_modHyperplane_typeBDiff hij] using
      h (typeBDiffHyperplane n i j hij 0)
        (mem_coxeterTypeB_iff.mpr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
  · simpa [mem_modHyperplane_typeBSum hij] using
      h (typeBSumHyperplane n i j hij 0)
        (mem_coxeterTypeB_iff.mpr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)))
  · rintro ⟨h0, hpair⟩ H hH
    rcases mem_coxeterTypeB_iff.mp hH with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · rw [mem_modHyperplane_typeBCoord]; exact h0 i
    · rw [mem_modHyperplane_typeBDiff hij]; exact (hpair i j hij).1
    · rw [mem_modHyperplane_typeBSum hij]; exact (hpair i j hij).2

private def signedDistinctFinset (p n : ℕ) [NeZero p] : Finset (Fin n → ZMod p) := by
  classical
  exact Finset.univ.filter fun x : Fin n → ZMod p ↦
    (∀ i : Fin n, x i ≠ 0) ∧ (∀ (i j : Fin n), i ≠ j → x i ≠ x j ∧ x i ≠ -x j)

private lemma card_signedDistinctFinset (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, 2 * n + 1 ≤ p →
      (signedDistinctFinset p n).card = ∏ k ∈ Finset.range n, (p - (2 * k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro _
    classical
    have huniv : signedDistinctFinset p 0 = Finset.univ := by
      ext x
      dsimp [signedDistinctFinset]
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    rw [huniv, Finset.card_univ, Fintype.card_unique, Finset.prod_range_zero]
  | succ n ih =>
    intro hle
    classical
    have hle' : 2 * n + 1 ≤ p := by omega
    have h2ne : (2 : ZMod p) ≠ 0 := by
      change ((2 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    let forbid : (Fin n → ZMod p) → Finset (ZMod p) := fun y ↦
      insert 0 ((Finset.univ.image y) ∪ (Finset.univ.image fun i ↦ -y i))
    have hcard_forbid : ∀ y ∈ signedDistinctFinset p n, (forbid y).card = 2 * n + 1 := by
      intro y hy
      dsimp [signedDistinctFinset] at hy
      rw [Finset.mem_filter] at hy
      have hy_prop := hy.2
      have hy_inj : Function.Injective y := fun i j hij ↦ by
        by_contra hne; exact (hy_prop.2 i j hne).1 hij
      have hneg_inj : Function.Injective (fun i ↦ -y i) := fun i j hij ↦ by
        dsimp at hij
        exact hy_inj (neg_inj.mp hij)
      have h0_notMem :
          (0 : ZMod p) ∉ (Finset.univ.image y) ∪ (Finset.univ.image fun i ↦ -y i) := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, not_or, not_exists]
        exact ⟨fun i hi ↦ hy_prop.1 i hi, fun i hi ↦ hy_prop.1 i (neg_eq_zero.mp hi)⟩
      have hdisj : Disjoint (Finset.univ.image y) (Finset.univ.image fun i ↦ -y i) := by
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨j, _, hji⟩ := Finset.mem_image.mp hz₂
        by_cases hij : i = j
        · subst hij
          have h2y : (2 : ZMod p) * y i = 0 := by linear_combination -hji
          have hyi : y i = 0 := (mul_eq_zero.mp h2y).resolve_left h2ne
          exact hy_prop.1 i hyi
        · exact (hy_prop.2 i j hij).2 hji.symm
      rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hy_inj, Finset.card_image_of_injective _ hneg_inj,
        Finset.card_univ, Fintype.card_fin]
      omega
    have hbi : signedDistinctFinset p (n + 1) =
        (signedDistinctFinset p n).biUnion fun (y : Fin n → ZMod p) ↦
          (Finset.univ \ forbid y).image fun c : ZMod p ↦ @Fin.snoc n (fun _ ↦ ZMod p) y c := by
      ext x
      dsimp [signedDistinctFinset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, forbid, Finset.mem_insert,
        Finset.mem_union, not_or, not_exists]
      refine ⟨fun ⟨hx0, hxpair⟩ ↦ ⟨Fin.init x, ⟨fun i ↦ hx0 i.castSucc,
        fun i j hij ↦ hxpair i.castSucc j.castSucc (Fin.castSucc_inj.ne.mpr hij)⟩,
        x (Fin.last n), ⟨hx0 (Fin.last n), fun i hi ↦ (hxpair i.castSucc (Fin.last n)
          (Fin.castSucc_lt_last i).ne).1 hi, fun i hi ↦ (hxpair i.castSucc (Fin.last n)
          (Fin.castSucc_lt_last i).ne).2 (by
            simp only [Fin.init_def] at hi
            linear_combination -hi)⟩, Fin.snoc_init_self x⟩, ?_⟩
      rintro ⟨y, ⟨hy0, hypair⟩, c, ⟨hc0, hcy, hcny⟩, rfl⟩
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · cases i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact hc0
        | cast j => simp only [Fin.snoc_castSucc]; exact hy0 j
      · cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => exact (hij rfl).elim
          | cast j' =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact ⟨fun h ↦ hcy j' h.symm, fun h ↦ hcny j' (by linear_combination -h)⟩
        | cast i' =>
          cases j using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact ⟨fun h ↦ hcy i' h, fun h ↦ hcny i' (by linear_combination -h)⟩
          | cast j' =>
            simp only [Fin.snoc_castSucc]
            exact hypair i' j' (fun h ↦ hij (congrArg Fin.castSucc h))
    rw [hbi, Finset.card_biUnion]
    · have hterm : ∀ y ∈ signedDistinctFinset p n,
          ((Finset.univ \ forbid y).image fun c : ZMod p ↦
            @Fin.snoc n (fun _ ↦ ZMod p) y c).card = p - (2 * n + 1) := by
        intro y hy
        rw [Finset.card_image_of_injective _ (fun c₁ c₂ h ↦ by
          have hl := congrFun h (Fin.last n)
          simpa using hl), Finset.card_sdiff,
          Finset.inter_univ, Finset.card_univ, ZMod.card, hcard_forbid y hy]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ih hle',
        Finset.prod_range_succ, mul_comm]
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hz₁
      obtain ⟨c₂, _, hEq⟩ := Finset.mem_image.mp hz₂
      apply hne
      ext i
      have hi := congrFun hEq i.castSucc
      simp only [Fin.snoc_castSucc] at hi
      exact hi.symm

/-- Characteristic polynomial `\chi_{\mathrm{Cox}_{\mathcal{B}}(n)}(t) =
\prod_{k=0}^{n-1} (t - (2k + 1))` of the Type `B_n` Coxeter arrangement. -/
theorem charPolySet_coxeterTypeB (n : ℕ) :
    charPolySet (coxeterTypeB n) =
      ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (2 * (k : ℤ) + 1)) := by
  classical
  refine charPolySet_eq_of_forall_prime_ge (isRationalArrangement_coxeterTypeB n)
    (N₀ := 2 * n + 1) fun p hp hle ↦ ?_
  rw [natCard_modComplement_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun x : Fin n → ZMod p ↦ x ∈ modComplement (ZMod p) (coxeterTypeB n)) =
        signedDistinctFinset p n := by
    ext x
    dsimp [signedDistinctFinset]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, modComplement_coxeterTypeB_iff]
  rw [hfilter, card_signedDistinctFinset p n hle, Nat.cast_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hsub_le : 2 * k + 1 ≤ p := by omega
  rw [Nat.cast_sub hsub_le, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  push_cast
  ring

/-- Rational-coefficient characteristic polynomial of `\mathrm{Cox}_{\mathcal{B}}(n)`:
`\chi_{\mathrm{Cox}_{\mathcal{B}}(n)}(t) = 2^n n! \binom{(t-1)/2}{n}`. -/
theorem charPolyRat_coxeterTypeB (n : ℕ) :
    charPolyRat (coxeterTypeB n) =
      ((2 ^ n * n.factorial : ℕ) : ℚ) • halfSubOneChoosePoly n := by
  refine poly_eq_of_forall_prime_ge _ _ 2 fun p _ _ ↦ ?_
  rw [charPolyRat_def, charPolySet_coxeterTypeB, Polynomial.map_prod, Polynomial.eval_prod,
    Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    halfSubOneChoosePoly_eval, choosePoly_eval]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (2 : ℚ) ^ n = ∏ _k ∈ Finset.range n, (2 : ℚ) := by simp
  have hprod :
      (2 : ℚ) ^ n * ∏ k ∈ Finset.range n, (2⁻¹ * ((p : ℚ) - 1) - (k : ℚ)) =
        ∏ k ∈ Finset.range n, ((p : ℚ) - (2 * (k : ℚ) + 1)) := by
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring
  push_cast
  calc
    ∏ k ∈ Finset.range n,
        (Polynomial.map (algebraMap ℤ ℚ) (Polynomial.X - Polynomial.C (2 * (k : ℤ) + 1))).eval
          (p : ℚ)
      = ∏ k ∈ Finset.range n, ((p : ℚ) - (2 * (k : ℚ) + 1)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_; simp
    _ = (2 : ℚ) ^ n * ∏ k ∈ Finset.range n, (2⁻¹ * ((p : ℚ) - 1) - (k : ℚ)) := hprod.symm
    _ = (2 : ℚ) ^ n * (n.factorial : ℚ) *
          ((n.factorial : ℚ)⁻¹ * ∏ k ∈ Finset.range n, (2⁻¹ * ((p : ℚ) - 1) - (k : ℚ))) := by
          field_simp [hfac]

/-- Total number of regions `r(\mathrm{Cox}_{\mathcal{B}}(n)) = 2^n n!`. -/
theorem regionCount_coxeterTypeB (n : ℕ) :
    regionCount (coxeterTypeB n) = 2 ^ n * n.factorial := by
  have hprod :
      ∏ k ∈ Finset.range n,
          (Polynomial.X - Polynomial.C (2 * (k : ℤ) + 1)).eval (-1) =
        (-1 : ℤ) ^ n * ((2 ^ n * n.factorial : ℕ) : ℤ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      push_cast
      ring
  have hz := zaslavsky_region_count (coxeterTypeB n)
  rw [charPolySet_coxeterTypeB, Polynomial.eval_prod, hprod, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hz
  exact Int.ofNat.inj hz

/-- Region level counts of `\mathrm{Cox}_{\mathcal{B}}(n)`: every region has full level `n`,
so `r_k(\mathrm{Cox}_{\mathcal{B}}(n)) = 2^n n!` if `k = n` and `0` otherwise. -/
theorem regionLevelCount_coxeterTypeB (n k : ℕ) :
    regionLevelCount (coxeterTypeB n) k = if k = n then 2 ^ n * n.factorial else 0 := by
  rw [regionLevelCount_of_zero_mem (fun _ hH ↦ zero_mem_coxeterTypeB hH) k,
    finrank_euclideanSpace_fin, regionCount_coxeterTypeB]

end CoxeterTypeBBase

/-! ### 4. Characteristic polynomial of non-degenerate Type $B_n$ deformations (Theorem 1.4) -/

section Theorem14

private def HasTypeBExpansion {n : ℕ}
    (B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Prop :=
  charPolyRat B =
    ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ (n - k) * (regionLevelCount B k : ℚ)) • halfSubOneChoosePoly k

private lemma hasTypeBExpansion_coxeterTypeB (n : ℕ) :
    HasTypeBExpansion (coxeterTypeB n) := by
  rw [HasTypeBExpansion, charPolyRat_coxeterTypeB, Finset.sum_range_succ]
  have hprev :
      ∑ k ∈ Finset.range n,
          ((-1 : ℚ) ^ (n - k) * (regionLevelCount (coxeterTypeB n) k : ℚ)) •
            halfSubOneChoosePoly k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkne : k ≠ n := (Finset.mem_range.mp hk).ne
    simp [regionLevelCount_coxeterTypeB, hkne]
  rw [hprev, zero_add, regionLevelCount_coxeterTypeB]
  simp

private lemma hasTypeBExpansion_insert_iff_of_parallel {n : ℕ}
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))]
    (ih : ∀ C : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))),
      IsNondegTypeBDeformation C → HasTypeBExpansion C)
    {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    (hB : IsNondegTypeBDeformation B)
    {H₀ H₁ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hH₀ : H₀ ∉ B) (hH₁ : H₁ ∈ B) (hpar : H₀.Parallel H₁) :
    HasTypeBExpansion (insert H₀ B) ↔ HasTypeBExpansion B := by
  have hB' : IsNondegTypeBDeformation (insert H₀ B) :=
    isNondegTypeBDeformation_insert_of_parallel hB hH₁ hpar
  obtain ⟨e, hres⟩ := isNondegTypeBDeformation_restrictAlong_typeB hB' (Finset.mem_insert_self H₀ B)
  have hexp_res : HasTypeBExpansion (restrictAlong (insert H₀ B) H₀ e) := ih _ hres
  have htop_res : regionLevelCount (restrictAlong (insert H₀ B) H₀ e) (n + 1) = 0 := by
    refine regionLevelCount_eq_zero_of_gt _ ?_
    rw [finrank_euclideanSpace_fin]; omega
  have hchar : charPolyRat (insert H₀ B) =
      charPolyRat B - charPolyRat (restrictAlong (insert H₀ B) H₀ e) := by
    have hdr := charPolyRat_eq_sub_restrictAlong (Finset.mem_insert_self H₀ B) e
    rwa [Finset.erase_insert hH₀] at hdr
  have hlow :
      ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℚ) ^ (n + 1 - k) * (regionLevelCount (insert H₀ B) k : ℚ)) •
            halfSubOneChoosePoly k =
        (∑ k ∈ Finset.range (n + 1),
            ((-1 : ℚ) ^ (n + 1 - k) * (regionLevelCount B k : ℚ)) • halfSubOneChoosePoly k) -
          ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℚ) ^ (n - k) * (regionLevelCount (restrictAlong (insert H₀ B) H₀ e) k : ℚ)) •
              halfSubOneChoosePoly k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (-1 : ℚ) ^ (n + 1 - k) = -((-1 : ℚ) ^ (n - k)) := by
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [parallel_insert_regionLevelCount hH₀ hH₁ hpar e k, Nat.cast_add, hpow, ← sub_smul]
    congr 1; ring
  have htop_term :
      ((-1 : ℚ) ^ (n + 1 - (n + 1)) * (regionLevelCount (insert H₀ B) (n + 1) : ℚ)) •
          halfSubOneChoosePoly (n + 1) =
        ((-1 : ℚ) ^ (n + 1 - (n + 1)) * (regionLevelCount B (n + 1) : ℚ)) •
          halfSubOneChoosePoly (n + 1) := by
    rw [parallel_insert_regionLevelCount hH₀ hH₁ hpar e (n + 1), htop_res, add_zero]
  have hsum_ins :
      (∑ k ∈ Finset.range (n + 2),
        ((-1 : ℚ) ^ (n + 1 - k) * (regionLevelCount (insert H₀ B) k : ℚ)) •
          halfSubOneChoosePoly k) =
      (∑ k ∈ Finset.range (n + 2),
        ((-1 : ℚ) ^ (n + 1 - k) * (regionLevelCount B k : ℚ)) • halfSubOneChoosePoly k) -
      charPolyRat (restrictAlong (insert H₀ B) H₀ e) := by
    have hs₁ := Finset.sum_range_succ
      (fun k ↦ ((-1 : ℚ) ^ (n + 1 - k) * (regionLevelCount (insert H₀ B) k : ℚ)) •
        halfSubOneChoosePoly k) (n + 1)
    have hs₂ := Finset.sum_range_succ
      (fun k ↦ ((-1 : ℚ) ^ (n + 1 - k) * (regionLevelCount B k : ℚ)) •
        halfSubOneChoosePoly k) (n + 1)
    rw [hs₁, hs₂, hlow, htop_term, hexp_res]
    abel
  rw [HasTypeBExpansion, HasTypeBExpansion, hchar, hsum_ins]
  exact sub_left_inj

/-- **Theorem 1.4**: Let `\mathcal{B}` be any non-degenerate deformation
of `\mathrm{Cox}_{\mathcal{B}}(n)` in `ℝⁿ`. Then
`\chi_{\mathcal{B}}(t) = \sum_{k=0}^{n} (-1)^{n-k} r_k(\mathcal{B}) \binom{(t-1)/2}{k}`. -/
theorem charPolyRat_eq_of_isNondegTypeBDeformation :
    ∀ {n : ℕ} (B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))),
      IsNondegTypeBDeformation B →
      charPolyRat B =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℚ) ^ (n - k) * (regionLevelCount B k : ℚ)) • halfSubOneChoosePoly k
  | 0, B, _ => by
    have hB0 : B = ∅ := by
      ext H
      simp only [Finset.notMem_empty, iff_false]
      intro hH
      exact H.direction_ne_top (eq_top_iff.mpr fun x _ ↦ by
        rw [Subsingleton.elim x 0]; exact H.direction.zero_mem)
    subst hB0
    simp [charPolyRat_empty, regionLevelCount_empty]
  | n + 1, B, hB => by
    classical
    have ih : ∀ C : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))),
        IsNondegTypeBDeformation C → HasTypeBExpansion C :=
      fun C hC ↦ charPolyRat_eq_of_isNondegTypeBDeformation C hC
    have h_up : ∀ S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))),
        S ⊆ B → HasTypeBExpansion (S ∪ coxeterTypeB (n + 1)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.empty_union]
        exact hasTypeBExpansion_coxeterTypeB (n + 1)
      | @insert H₀ S hH₀S ihS =>
        intro hsub
        have hH₀B : H₀ ∈ B := hsub (Finset.mem_insert_self H₀ S)
        have hSsub : S ⊆ B := Finset.Subset.trans (Finset.subset_insert H₀ S) hsub
        rw [Finset.insert_union]
        by_cases hmem : H₀ ∈ S ∪ coxeterTypeB (n + 1)
        · rw [Finset.insert_eq_of_mem hmem]
          exact ihS hSsub
        · obtain ⟨H₁, hH₁cox, hpar⟩ := exists_parallel_coxeterTypeB_of_isTypeBDeformation hB.1 hH₀B
          have hS_nondeg : IsNondegTypeBDeformation (S ∪ coxeterTypeB (n + 1)) := by
            refine ⟨fun H hH ↦ ?_,
              fun i ↦ ⟨0, Finset.mem_union_right _ (mem_coxeterTypeB_iff.mpr (Or.inl ⟨i, rfl⟩))⟩,
              fun i j hij ↦ ⟨0, Finset.mem_union_right _
                (mem_coxeterTypeB_iff.mpr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))⟩,
              fun i j hij ↦ ⟨0, Finset.mem_union_right _
                (mem_coxeterTypeB_iff.mpr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)))⟩⟩
            rcases Finset.mem_union.mp hH with hHS | hHcox
            · exact hB.1 H (hSsub hHS)
            · exact isTypeBDeformation_coxeterTypeB (n + 1) H hHcox
          exact (hasTypeBExpansion_insert_iff_of_parallel ih hS_nondeg hmem
            (Finset.mem_union_right _ hH₁cox) hpar).mpr (ihS hSsub)
    let diff := coxeterTypeB (n + 1) \ B
    have h_down : ∀ T : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))),
        T ⊆ diff → HasTypeBExpansion (B ∪ (diff \ T)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sdiff_empty, Finset.union_sdiff_self_eq_union]
        exact h_up B (Finset.Subset.refl B)
      | @insert H₀ T hH₀T ihT =>
        intro hTsub
        have hH₀diff : H₀ ∈ diff := hTsub (Finset.mem_insert_self H₀ T)
        have hTsub' : T ⊆ diff := Finset.Subset.trans (Finset.subset_insert H₀ T) hTsub
        have hH₀cox : H₀ ∈ coxeterTypeB (n + 1) := (Finset.mem_sdiff.mp hH₀diff).1
        have hH₀notB : H₀ ∉ B := (Finset.mem_sdiff.mp hH₀diff).2
        let C' := B ∪ (diff \ insert H₀ T)
        have hH₀notC' : H₀ ∉ C' := by
          intro h
          rcases Finset.mem_union.mp h with hB' | hdiff'
          · exact hH₀notB hB'
          · exact (Finset.mem_sdiff.mp hdiff').2 (Finset.mem_insert_self H₀ T)
        have hC_ins : insert H₀ C' = B ∪ (diff \ T) := by
          ext H
          simp only [C', Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (rfl | hHB | ⟨hHdiff, hHnot⟩)
            · exact Or.inr ⟨hH₀diff, hH₀T⟩
            · exact Or.inl hHB
            · exact Or.inr ⟨hHdiff, fun hHT ↦ hHnot (Or.inr hHT)⟩
          · rintro (hHB | ⟨hHdiff, hHT⟩)
            · exact Or.inr (Or.inl hHB)
            · by_cases hEq : H = H₀
              · exact Or.inl hEq
              · exact Or.inr (Or.inr ⟨hHdiff, fun h ↦ h.elim hEq hHT⟩)
        obtain ⟨H₁, hH₁B, hpar⟩ := exists_parallel_of_isNondegTypeBDeformation hB hH₀cox
        have hH₁C' : H₁ ∈ C' := Finset.mem_union_left _ hH₁B
        have hC'_nondeg : IsNondegTypeBDeformation C' := by
          refine ⟨fun H hH ↦ ?_,
            fun i ↦ let ⟨a, ha⟩ := hB.2.1 i; ⟨a, Finset.mem_union_left _ ha⟩,
            fun i j hij ↦ let ⟨b, hb⟩ := hB.2.2.1 i j hij; ⟨b, Finset.mem_union_left _ hb⟩,
            fun i j hij ↦ let ⟨c, hc⟩ := hB.2.2.2 i j hij; ⟨c, Finset.mem_union_left _ hc⟩⟩
          rcases Finset.mem_union.mp hH with hHB | hHdiff
          · exact hB.1 H hHB
          · exact isTypeBDeformation_coxeterTypeB (n + 1) H
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hHdiff).1).1
        have hStep := ihT hTsub'
        rw [← hC_ins] at hStep
        exact (hasTypeBExpansion_insert_iff_of_parallel ih hC'_nondeg hH₀notC' hH₁C' hpar).mp hStep
    have hfinal := h_down diff (Finset.Subset.refl diff)
    rw [Finset.sdiff_self, Finset.union_empty] at hfinal
    exact hfinal

end Theorem14

end Papers.arxiv_2411_03756
