module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Bodur, Timothy C. Y. Chan, Ian Yihang
   Zhu, "Network Flow Models for Robust Binary Optimization with Selective Adaptability",
   arXiv:2403.19471 (v1), https://arxiv.org/abs/2403.19471. Original paper copyright (c) 2024
   Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Problem Setup, Selective Adaptability, and Convex-Hull Separation

This module formalizes the core problem setup, selective adaptability definitions, auxiliary
variable reformulation, and convex-hull separation lemma from Sections 3.1–3.3
(`\label{sec:model_intro}`) and Appendix A (`\label{appendix:proofs}`) of Merve Bodur,
Timothy C. Y. Chan, and Ian Yihang Zhu, *Network Flow Models for Robust Binary Optimization with
Selective Adaptability*, `arXiv:2403.19471v1`, under standard Lean axioms:

1. **Binary constraint sets and continuous relaxations**: `binaryConstraintSet`,
   `continuousRelaxation`, compactness, finiteness, convexity, and the inclusion
   `convexHull ℝ (binaryConstraintSet G h) ⊆ continuousRelaxation G h`.
2. **Selective adaptability (`\label{cons:linking}`)**: `AreDisjointLinking` and
   `selectiveLinkingSet`, convexity and closedness, and the structural coordinate fixing and
   coordinate freedom/redundancy properties under binary decisions.
3. **Problem (1) objectives, budgeted adaptability, and WLOG auxiliary-variable reduction**:
   `arboRecourseVal`, `arboWorstCaseVal`, `arboOptVal`, budgeted-adaptability monotonicity in the
   first-stage budget `β`, and auxiliary recourse extension `(n ⊕ I_hat) → ℝ` converting arbitrary
   linear linking `F_hat *ᵥ x + G_hat *ᵥ y ≤ h_hat` into equality selective linking (`U₂`), with
   exact second-stage projection equivalence and exact recourse, worst-case, and overall ARBO
   objective preservation.
4. **Convex hull separation (`\label{propn:conv_seperation}`)**: mixed-integer convex hull
   separation `convexHull_inter_selectiveLinkingSet_of_linked_binary`, pure-binary specialization
   `convexHull_inter_selectiveLinkingSet`, and fractional failure at `1 / 2`.

## Main declarations

- **Binary constraint sets & relaxations**:
  `Papers.«arxiv-2403.19471».binaryConstraintSet`,
  `Papers.«arxiv-2403.19471».continuousRelaxation`,
  `Papers.«arxiv-2403.19471».convex_setOf_isUnitIntervalVec`,
  `Papers.«arxiv-2403.19471».finite_setOf_isBinaryVec`,
  `Papers.«arxiv-2403.19471».binaryConstraintSet_subset_continuousRelaxation`,
  `Papers.«arxiv-2403.19471».convex_continuousRelaxation`,
  `Papers.«arxiv-2403.19471».isCompact_continuousRelaxation`,
  `Papers.«arxiv-2403.19471».finite_binaryConstraintSet`,
  `Papers.«arxiv-2403.19471».isCompact_convexHull_of_subset_isBinaryVec`,
  `Papers.«arxiv-2403.19471».convexHull_binaryConstraintSet_subset_continuousRelaxation`.
- **Selective adaptability**:
  `Papers.«arxiv-2403.19471».AreDisjointLinking`,
  `Papers.«arxiv-2403.19471».selectiveLinkingSet`,
  `Papers.«arxiv-2403.19471».convex_selectiveLinkingSet`,
  `Papers.«arxiv-2403.19471».isClosed_selectiveLinkingSet`,
  `Papers.«arxiv-2403.19471».eq_of_mem_selectiveLinkingSet_of_fixed`,
  `Papers.«arxiv-2403.19471».mem_selectiveLinkingSet_of_coord_change_of_free`,
  `Papers.«arxiv-2403.19471».mem_selectiveLinkingSet_of_redundant`.
- **ARBO objectives, budgeted adaptability & WLOG auxiliary-variable reduction**:
  `Papers.«arxiv-2403.19471».arboRecourseVal`,
  `Papers.«arxiv-2403.19471».arboWorstCaseVal`,
  `Papers.«arxiv-2403.19471».arboOptVal`,
  `Papers.«arxiv-2403.19471».budgetedFirstStageSet`,
  `Papers.«arxiv-2403.19471».arboOptVal_budgeted_anti`,
  `Papers.«arxiv-2403.19471».generalLinearLinkingSet`,
  `Papers.«arxiv-2403.19471».augRecourseMatrix`,
  `Papers.«arxiv-2403.19471».augRecourseRhs`,
  `Papers.«arxiv-2403.19471».augAuxLinkingPairs`,
  `Papers.«arxiv-2403.19471».augAuxLinkingSet`,
  `Papers.«arxiv-2403.19471».embedAugRecourse`,
  `Papers.«arxiv-2403.19471».projOrigRecourse`,
  `Papers.«arxiv-2403.19471».augObjectiveVec`,
  `Papers.«arxiv-2403.19471».mem_augRecourse_inter_iff`,
  `Papers.«arxiv-2403.19471».projOrigRecourse_aug_eq_inter_generalLinearLinking`,
  `Papers.«arxiv-2403.19471».arboRecourseVal_aug_eq`,
  `Papers.«arxiv-2403.19471».arboWorstCaseVal_aug_eq`,
  `Papers.«arxiv-2403.19471».arboOptVal_aug_eq`.
- **Convex hull separation**:
  `Papers.«arxiv-2403.19471».convexHull_inter_selectiveLinkingSet_of_linked_binary`,
  `Papers.«arxiv-2403.19471».convexHull_inter_selectiveLinkingSet`,
  `Papers.«arxiv-2403.19471».exists_convexHull_inter_selectiveLinkingSet_ne_of_fractional`.

## Source correspondence

Corresponds to `main.tex` (Section 3.1–3.3, lines 158–260, 281,
308) and `Appendicies/App_Proofs.tex` (lines 5–15) of
`arXiv:2403.19471v1`:
- Notation & relaxations (`main.tex` lines 158, 181, 281): `binaryConstraintSet`,
  `continuousRelaxation`, `convexHull_binaryConstraintSet_subset_continuousRelaxation`.
- Problem (1) & Definition 1 (`\label{model:1}`, `\label{cons:linking}`, `main.tex` lines 175–202):
  `arboRecourseVal`, `arboWorstCaseVal`, `arboOptVal`, `AreDisjointLinking`, `selectiveLinkingSet`,
  `eq_of_mem_selectiveLinkingSet_of_fixed`, `mem_selectiveLinkingSet_of_coord_change_of_free`,
  `mem_selectiveLinkingSet_of_redundant`.
- Budgeted adaptability & auxiliary-variable reformulation (`\label{subsec:selective_adapt}`,
  `main.tex` lines 217–229): `budgetedFirstStageSet`, `arboOptVal_budgeted_anti`,
  `generalLinearLinkingSet`, `projOrigRecourse_aug_eq_inter_generalLinearLinking`,
  `arboRecourseVal_aug_eq`, `arboWorstCaseVal_aug_eq`, `arboOptVal_aug_eq`.
- Lemma 1 & Remark 1 (`\label{propn:conv_seperation}`, `main.tex` lines 255–259 & 308,
  `App_Proofs.tex` lines 5–15): `convexHull_inter_selectiveLinkingSet_of_linked_binary`,
  `convexHull_inter_selectiveLinkingSet`,
  `exists_convexHull_inter_selectiveLinkingSet_ne_of_fractional`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2403_19471

open Optimization

/-! ### 1. Binary constraint sets and continuous relaxations -/

section BinaryConstraintSet

/-- Binary linear constraint set `{y : n → ℝ | IsBinaryVec y ∧ h ≤ G *ᵥ y}`. -/
def binaryConstraintSet {J n : Type*} [Fintype n] (G : Matrix J n ℝ) (h : J → ℝ) :
    Set (n → ℝ) :=
  {y | IsBinaryVec y ∧ h ≤ G *ᵥ y}

lemma binaryConstraintSet_def {J n : Type*} [Fintype n] (G : Matrix J n ℝ) (h : J → ℝ) :
    binaryConstraintSet G h = {y | IsBinaryVec y ∧ h ≤ G *ᵥ y} := (rfl)

@[simp, grind =] lemma mem_binaryConstraintSet_iff {J n : Type*} [Fintype n] {G : Matrix J n ℝ}
    {h : J → ℝ} {y : n → ℝ} :
    y ∈ binaryConstraintSet G h ↔ IsBinaryVec y ∧ h ≤ G *ᵥ y := Iff.rfl

/-- Continuous unit-box relaxation `{y : n → ℝ | IsUnitIntervalVec y ∧ h ≤ G *ᵥ y}` obtained by
relaxing `y ∈ {0, 1}^n` to `y ∈ [0, 1]^n`. -/
def continuousRelaxation {J n : Type*} [Fintype n] (G : Matrix J n ℝ) (h : J → ℝ) :
    Set (n → ℝ) :=
  {y | IsUnitIntervalVec y ∧ h ≤ G *ᵥ y}

lemma continuousRelaxation_def {J n : Type*} [Fintype n] (G : Matrix J n ℝ) (h : J → ℝ) :
    continuousRelaxation G h = {y | IsUnitIntervalVec y ∧ h ≤ G *ᵥ y} := (rfl)

@[simp, grind =] lemma mem_continuousRelaxation_iff {J n : Type*} [Fintype n] {G : Matrix J n ℝ}
    {h : J → ℝ} {y : n → ℝ} :
    y ∈ continuousRelaxation G h ↔ IsUnitIntervalVec y ∧ h ≤ G *ᵥ y := Iff.rfl

/-- Every point of `binaryConstraintSet G h` belongs to `continuousRelaxation G h`. -/
theorem binaryConstraintSet_subset_continuousRelaxation {J n : Type*} [Fintype n]
    (G : Matrix J n ℝ) (h : J → ℝ) :
    binaryConstraintSet G h ⊆ continuousRelaxation G h :=
  fun _ hy ↦ ⟨hy.1.isUnitIntervalVec, hy.2⟩

private lemma setOf_isUnitIntervalVec_eq_pi (n : Type*) :
    {y : n → ℝ | IsUnitIntervalVec y} = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
  ext y; simp only [Set.mem_ofPred_eq, isUnitIntervalVec_iff, Set.mem_univ_pi, Set.mem_Icc]

/-- The unit hypercube `{y : n → ℝ | IsUnitIntervalVec y}` is convex over `ℝ`. -/
theorem convex_setOf_isUnitIntervalVec (n : Type*) :
    Convex ℝ {y : n → ℝ | IsUnitIntervalVec y} := by
  rw [setOf_isUnitIntervalVec_eq_pi]; exact convex_pi fun _ _ ↦ convex_Icc 0 1

private lemma continuousRelaxation_eq_inter_matrixPolyhedron {J n : Type*} [Fintype n]
    (G : Matrix J n ℝ) (h : J → ℝ) :
    continuousRelaxation G h =
      {y : n → ℝ | IsUnitIntervalVec y} ∩ Matrix.matrixPolyhedron (-G) (-h) := by
  ext y
  simp only [mem_continuousRelaxation_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Matrix.mem_matrixPolyhedron_iff, Matrix.neg_mulVec, Pi.le_def, neg_le_neg_iff]

/-- The continuous relaxation `continuousRelaxation G h` is convex over `ℝ`. -/
theorem convex_continuousRelaxation {J n : Type*} [Fintype n] (G : Matrix J n ℝ) (h : J → ℝ) :
    Convex ℝ (continuousRelaxation G h) := by
  rw [continuousRelaxation_eq_inter_matrixPolyhedron]
  exact (convex_setOf_isUnitIntervalVec n).inter (Matrix.convex_matrixPolyhedron (-G) (-h))

/-- The continuous relaxation `continuousRelaxation G h` is compact in `n → ℝ`. -/
theorem isCompact_continuousRelaxation {J n : Type*} [Fintype n] (G : Matrix J n ℝ) (h : J → ℝ) :
    IsCompact (continuousRelaxation G h) := by
  have hcomp_box : IsCompact {y : n → ℝ | IsUnitIntervalVec y} := by
    rw [setOf_isUnitIntervalVec_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  rw [continuousRelaxation_eq_inter_matrixPolyhedron]
  exact hcomp_box.inter_right (Matrix.isClosed_matrixPolyhedron (-G) (-h))

/-- On any finite index type `n`, the binary hypercube `{y : n → ℝ | IsBinaryVec y}` is finite. -/
theorem finite_setOf_isBinaryVec (n : Type*) [Finite n] :
    {y : n → ℝ | IsBinaryVec y}.Finite := by
  have heq : {y : n → ℝ | IsBinaryVec y} =
      Set.pi Set.univ fun _ : n ↦ ({(0 : ℝ), 1} : Set ℝ) := by
    ext y
    simp only [Set.mem_ofPred_eq, isBinaryVec_iff, isBinary_iff, Set.mem_univ_pi,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [heq]; exact Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0

/-- Every binary linear constraint set on a finite index type `n` is finite. -/
theorem finite_binaryConstraintSet {J n : Type*} [Fintype n] (G : Matrix J n ℝ) (h : J → ℝ) :
    (binaryConstraintSet G h).Finite :=
  (finite_setOf_isBinaryVec n).subset fun _ hy ↦ hy.1

/-- The convex hull of any subset of `{0, 1}^n` on a finite index type `n` is compact. -/
theorem isCompact_convexHull_of_subset_isBinaryVec {n : Type*} [Finite n] {Y : Set (n → ℝ)}
    (hY : Y ⊆ {y | IsBinaryVec y}) :
    IsCompact (convexHull ℝ Y) :=
  ((finite_setOf_isBinaryVec n).subset hY).isCompact_convexHull ℝ

/-- The convex hull of `binaryConstraintSet G h` is contained in `continuousRelaxation G h`. -/
theorem convexHull_binaryConstraintSet_subset_continuousRelaxation {J n : Type*} [Fintype n]
    (G : Matrix J n ℝ) (h : J → ℝ) :
    convexHull ℝ (binaryConstraintSet G h) ⊆ continuousRelaxation G h :=
  convexHull_min (binaryConstraintSet_subset_continuousRelaxation G h)
    (convex_continuousRelaxation G h)

end BinaryConstraintSet

/-! ### 2. Selective adaptability (`\label{cons:linking}`) -/

section SelectiveAdaptability

/-- Pairwise disjointness of the three selective linking index sets `U₁`, `U₂`, `U₃ ⊆ n × m`. -/
def AreDisjointLinking {n m : Type*} (U₁ U₂ U₃ : Set (n × m)) : Prop :=
  Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃

lemma areDisjointLinking_def {n m : Type*} (U₁ U₂ U₃ : Set (n × m)) :
    AreDisjointLinking U₁ U₂ U₃ = (Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃) := (rfl)

@[simp, grind =] lemma areDisjointLinking_iff {n m : Type*} {U₁ U₂ U₃ : Set (n × m)} :
    AreDisjointLinking U₁ U₂ U₃ ↔ Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃ := Iff.rfl

/-- Selective adaptability linking set `S(x)` consisting of all `y : n → ℝ` satisfying
`y i ≤ x j` on `U₁`, `y i = x j` on `U₂`, and `x j ≤ y i` on `U₃`. -/
def selectiveLinkingSet {n m : Type*} (U₁ U₂ U₃ : Set (n × m)) (x : m → ℝ) : Set (n → ℝ) :=
  {y | (∀ p ∈ U₁, y p.1 ≤ x p.2) ∧ (∀ p ∈ U₂, y p.1 = x p.2) ∧ (∀ p ∈ U₃, x p.2 ≤ y p.1)}

lemma selectiveLinkingSet_def {n m : Type*} (U₁ U₂ U₃ : Set (n × m)) (x : m → ℝ) :
    selectiveLinkingSet U₁ U₂ U₃ x =
      {y | (∀ p ∈ U₁, y p.1 ≤ x p.2) ∧ (∀ p ∈ U₂, y p.1 = x p.2) ∧
        (∀ p ∈ U₃, x p.2 ≤ y p.1)} := (rfl)

@[simp, grind =] lemma mem_selectiveLinkingSet_iff {n m : Type*} {U₁ U₂ U₃ : Set (n × m)}
    {x : m → ℝ} {y : n → ℝ} :
    y ∈ selectiveLinkingSet U₁ U₂ U₃ x ↔
      (∀ p ∈ U₁, y p.1 ≤ x p.2) ∧ (∀ p ∈ U₂, y p.1 = x p.2) ∧ (∀ p ∈ U₃, x p.2 ≤ y p.1) :=
  Iff.rfl

/-- For every first-stage vector `x : m → ℝ`, `selectiveLinkingSet U₁ U₂ U₃ x` is convex. -/
theorem convex_selectiveLinkingSet {n m : Type*} (U₁ U₂ U₃ : Set (n × m)) (x : m → ℝ) :
    Convex ℝ (selectiveLinkingSet U₁ U₂ U₃ x) := by
  rintro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_selectiveLinkingSet_iff] at hy₁ hy₂ ⊢
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · calc
      a * y₁ p.1 + b * y₂ p.1 ≤ a * x p.2 + b * x p.2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁.1 p hp) ha)
          (mul_le_mul_of_nonneg_left (hy₂.1 p hp) hb)
      _ = (a + b) * x p.2 := by ring
      _ = x p.2 := by rw [hab, one_mul]
  · calc
      a * y₁ p.1 + b * y₂ p.1 = a * x p.2 + b * x p.2 := by rw [hy₁.2.1 p hp, hy₂.2.1 p hp]
      _ = (a + b) * x p.2 := by ring
      _ = x p.2 := by rw [hab, one_mul]
  · calc
      x p.2 = (a + b) * x p.2 := by rw [hab, one_mul]
      _ = a * x p.2 + b * x p.2 := by ring
      _ ≤ a * y₁ p.1 + b * y₂ p.1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁.2.2 p hp) ha)
          (mul_le_mul_of_nonneg_left (hy₂.2.2 p hp) hb)

/-- For every first-stage vector `x : m → ℝ`, `selectiveLinkingSet U₁ U₂ U₃ x` is closed in the
product topology on `n → ℝ`. -/
theorem isClosed_selectiveLinkingSet {n m : Type*} (U₁ U₂ U₃ : Set (n × m)) (x : m → ℝ) :
    IsClosed (selectiveLinkingSet U₁ U₂ U₃ x) := by
  have heq : selectiveLinkingSet U₁ U₂ U₃ x =
      (⋂ p ∈ U₁, {y : n → ℝ | y p.1 ≤ x p.2}) ∩
      ((⋂ p ∈ U₂, {y : n → ℝ | y p.1 = x p.2}) ∩ (⋂ p ∈ U₃, {y : n → ℝ | x p.2 ≤ y p.1})) := by
    ext y; simp only [mem_selectiveLinkingSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  exact IsClosed.inter (isClosed_biInter fun p _ ↦ isClosed_le (continuous_apply p.1)
    continuous_const) (IsClosed.inter
      (isClosed_biInter fun p _ ↦ isClosed_eq (continuous_apply p.1) continuous_const)
      (isClosed_biInter fun p _ ↦ isClosed_le continuous_const (continuous_apply p.1)))

/-- Coordinate fixing under selective adaptability: for any `y ∈ [0, 1]^n` with
`y ∈ selectiveLinkingSet U₁ U₂ U₃ x`, coordinate `y i` is forced to equal `x j` whenever
`(i, j) ∈ U₂`, or `(i, j) ∈ U₁` with `x j = 0`, or `(i, j) ∈ U₃` with `x j = 1`. -/
theorem eq_of_mem_selectiveLinkingSet_of_fixed {n m : Type*} {U₁ U₂ U₃ : Set (n × m)}
    {x : m → ℝ} {y : n → ℝ} (hy_box : IsUnitIntervalVec y)
    (hy_link : y ∈ selectiveLinkingSet U₁ U₂ U₃ x) {i : n} {j : m}
    (hfix : (i, j) ∈ U₂ ∨ ((i, j) ∈ U₁ ∧ x j = 0) ∨ ((i, j) ∈ U₃ ∧ x j = 1)) :
    y i = x j := by
  rcases hfix with h2 | ⟨h1, hx0⟩ | ⟨h3, hx1⟩
  · exact hy_link.2.1 (i, j) h2
  · have hle : y i ≤ 0 := hx0 ▸ hy_link.1 (i, j) h1
    linarith [(hy_box i).1]
  · have hge : 1 ≤ y i := hx1 ▸ hy_link.2.2 (i, j) h3
    linarith [(hy_box i).2]

/-- Coordinate freedom under selective adaptability: if coordinate `i` has no equality link in
`U₂`, `x j = 1` for all `(i, j) ∈ U₁`, and `x j = 0` for all `(i, j) ∈ U₃`, then altering `y` at
coordinate `i` to any `y' i ∈ [0, 1]` while keeping all other coordinates unchanged preserves
membership in `selectiveLinkingSet U₁ U₂ U₃ x`. -/
theorem mem_selectiveLinkingSet_of_coord_change_of_free {n m : Type*} {U₁ U₂ U₃ : Set (n × m)}
    {x : m → ℝ} {y y' : n → ℝ} {i : n} (hy : y ∈ selectiveLinkingSet U₁ U₂ U₃ x)
    (hy'_i : 0 ≤ y' i ∧ y' i ≤ 1) (heq_other : ∀ k, k ≠ i → y' k = y k)
    (hU₂ : ∀ j, (i, j) ∉ U₂) (hU₁ : ∀ j, (i, j) ∈ U₁ → x j = 1)
    (hU₃ : ∀ j, (i, j) ∈ U₃ → x j = 0) :
    y' ∈ selectiveLinkingSet U₁ U₂ U₃ x := by
  rw [mem_selectiveLinkingSet_iff] at hy ⊢
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · by_cases hip : p.1 = i
    · subst hip; rw [hU₁ p.2 hp]; exact hy'_i.2
    · rw [heq_other p.1 hip]; exact hy.1 p hp
  · by_cases hip : p.1 = i
    · subst hip; exact False.elim (hU₂ p.2 hp)
    · rw [heq_other p.1 hip]; exact hy.2.1 p hp
  · by_cases hip : p.1 = i
    · subst hip; rw [hU₃ p.2 hp]; exact hy'_i.1
    · rw [heq_other p.1 hip]; exact hy.2.2 p hp

/-- Global redundancy of selective linking on `[0, 1]^n`: when `U₂ = ∅`, `x j = 1` for all
`(i, j) ∈ U₁`, and `x j = 0` for all `(i, j) ∈ U₃`, every vector `y ∈ [0, 1]^n` belongs to
`selectiveLinkingSet U₁ U₂ U₃ x`. -/
theorem mem_selectiveLinkingSet_of_redundant {n m : Type*} {U₁ U₂ U₃ : Set (n × m)}
    {x : m → ℝ} {y : n → ℝ} (hy_box : IsUnitIntervalVec y) (hU₂ : U₂ = ∅)
    (hU₁ : ∀ p ∈ U₁, x p.2 = 1) (hU₃ : ∀ p ∈ U₃, x p.2 = 0) :
    y ∈ selectiveLinkingSet U₁ U₂ U₃ x := by
  subst hU₂
  exact ⟨fun p hp ↦ (hU₁ p hp).symm ▸ (hy_box p.1).2, fun _ hp ↦ False.elim hp,
    fun p hp ↦ (hU₃ p hp).symm ▸ (hy_box p.1).1⟩

end SelectiveAdaptability

/-! ### 3. Problem (1) objectives, budgeted adaptability, and WLOG auxiliary-variable reduction -/

section ModelsAndWLOG

/-- Inner recourse optimal value `min_{y ∈ F} ξᵀ y` for realization `ξ : n → ℝ`. -/
noncomputable def arboRecourseVal {n : Type*} [Fintype n] (ξ : n → ℝ) (F : Set (n → ℝ)) : ℝ :=
  sInf ((fun y ↦ ξ ⬝ᵥ y) '' F)

lemma arboRecourseVal_def {n : Type*} [Fintype n] (ξ : n → ℝ) (F : Set (n → ℝ)) :
    arboRecourseVal ξ F = sInf ((fun y ↦ ξ ⬝ᵥ y) '' F) := (rfl)

@[simp, grind =] lemma arboRecourseVal_apply {n : Type*} [Fintype n] (ξ : n → ℝ)
    (F : Set (n → ℝ)) :
    arboRecourseVal ξ F = sInf ((fun y ↦ ξ ⬝ᵥ y) '' F) := (rfl)

/-- Worst-case objective `max_{ξ ∈ Ξ} (cᵀ x + min_{y ∈ F} ξᵀ y)` for first-stage vector `x`. -/
noncomputable def arboWorstCaseVal {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (x : m → ℝ)
    (Ξ : Set (n → ℝ)) (F : Set (n → ℝ)) : ℝ :=
  sSup ((fun ξ ↦ c ⬝ᵥ x + arboRecourseVal ξ F) '' Ξ)

lemma arboWorstCaseVal_def {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (x : m → ℝ)
    (Ξ : Set (n → ℝ)) (F : Set (n → ℝ)) :
    arboWorstCaseVal c x Ξ F = sSup ((fun ξ ↦ c ⬝ᵥ x + arboRecourseVal ξ F) '' Ξ) := (rfl)

@[simp, grind =] lemma arboWorstCaseVal_apply {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    (x : m → ℝ) (Ξ : Set (n → ℝ)) (F : Set (n → ℝ)) :
    arboWorstCaseVal c x Ξ F = sSup ((fun ξ ↦ c ⬝ᵥ x + arboRecourseVal ξ F) '' Ξ) := (rfl)

/-- Optimal value of the three-stage min-max-min ARBO problem over feasible first-stage vectors
`x ∈ X` admitting at least one feasible recourse vector `y ∈ Y ∩ S x`. -/
noncomputable def arboOptVal {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) : ℝ :=
  sInf ((fun x ↦ arboWorstCaseVal c x Ξ (Y ∩ S x)) '' {x ∈ X | (Y ∩ S x).Nonempty})

lemma arboOptVal_def {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) :
    arboOptVal c X Ξ Y S =
      sInf ((fun x ↦ arboWorstCaseVal c x Ξ (Y ∩ S x)) '' {x ∈ X | (Y ∩ S x).Nonempty}) := (rfl)

@[simp, grind =] lemma arboOptVal_apply {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    (X : Set (m → ℝ)) (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) :
    arboOptVal c X Ξ Y S =
      sInf ((fun x ↦ arboWorstCaseVal c x Ξ (Y ∩ S x)) '' {x ∈ X | (Y ∩ S x).Nonempty}) := (rfl)

/-- Budgeted-adaptability first-stage set `{x ∈ {0, 1}^m | w ⬝ᵥ x ≤ β}` (`main.tex` line 223). -/
def budgetedFirstStageSet {m : Type*} [Fintype m] (w : m → ℝ) (β : ℝ) : Set (m → ℝ) :=
  {x | IsBinaryVec x ∧ w ⬝ᵥ x ≤ β}

lemma budgetedFirstStageSet_def {m : Type*} [Fintype m] (w : m → ℝ) (β : ℝ) :
    budgetedFirstStageSet w β = {x | IsBinaryVec x ∧ w ⬝ᵥ x ≤ β} := (rfl)

@[simp, grind =] lemma mem_budgetedFirstStageSet_iff {m : Type*} [Fintype m] {w : m → ℝ} {β : ℝ}
    {x : m → ℝ} :
    x ∈ budgetedFirstStageSet w β ↔ IsBinaryVec x ∧ w ⬝ᵥ x ≤ β := Iff.rfl

/-- Increasing the adaptability budget `β₁ ≤ β₂` enlarges `budgetedFirstStageSet w` and decreases
or preserves `arboOptVal`. -/
theorem arboOptVal_budgeted_anti {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (w : m → ℝ)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ))
    (S : (m → ℝ) → Set (n → ℝ))
    (hfeas : ∃ x ∈ budgetedFirstStageSet w β₁, (Y ∩ S x).Nonempty) :
    arboOptVal c (budgetedFirstStageSet w β₂) Ξ Y S ≤
      arboOptVal c (budgetedFirstStageSet w β₁) Ξ Y S := by
  rw [arboOptVal_def, arboOptVal_def]
  have hsub : {x ∈ budgetedFirstStageSet w β₁ | (Y ∩ S x).Nonempty} ⊆
      {x ∈ budgetedFirstStageSet w β₂ | (Y ∩ S x).Nonempty} :=
    fun x ⟨⟨hxBin, hxW⟩, hne⟩ ↦ ⟨⟨hxBin, hxW.trans hβ⟩, hne⟩
  have hfin : {x ∈ budgetedFirstStageSet w β₂ | (Y ∩ S x).Nonempty}.Finite :=
    (finite_setOf_isBinaryVec m).subset fun _ hx ↦ hx.1.1
  rcases hfeas with ⟨x₀, hx₀, hne₀⟩
  exact csInf_le_csInf (hfin.image _).bddBelow
    (Set.Nonempty.image _ ⟨x₀, hx₀, hne₀⟩) (Set.image_mono hsub)

/-- General linear linking constraint set `{y : n → ℝ | F_hat *ᵥ x + G_hat *ᵥ y ≤ h_hat}`. -/
def generalLinearLinkingSet {L m n : Type*} [Fintype m] [Fintype n]
    (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (h_hat : L → ℝ) (x : m → ℝ) : Set (n → ℝ) :=
  {y | F_hat *ᵥ x + G_hat *ᵥ y ≤ h_hat}

lemma generalLinearLinkingSet_def {L m n : Type*} [Fintype m] [Fintype n]
    (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (h_hat : L → ℝ) (x : m → ℝ) :
    generalLinearLinkingSet F_hat G_hat h_hat x = {y | F_hat *ᵥ x + G_hat *ᵥ y ≤ h_hat} := (rfl)

@[simp, grind =] lemma mem_generalLinearLinkingSet_iff {L m n : Type*} [Fintype m] [Fintype n]
    {F_hat : Matrix L m ℝ} {G_hat : Matrix L n ℝ} {h_hat : L → ℝ} {x : m → ℝ} {y : n → ℝ} :
    y ∈ generalLinearLinkingSet F_hat G_hat h_hat x ↔ F_hat *ᵥ x + G_hat *ᵥ y ≤ h_hat := Iff.rfl

/-- Augmented recourse constraint matrix on `(J ⊕ L) × (n ⊕ I_hat)` combining `G *ᵥ y ≥ h` and
`-F_hat|_{I_hat} *ᵥ y_aux - G_hat *ᵥ y ≥ -h_hat`. -/
def augRecourseMatrix {J L m n : Type*} (I_hat : Set m) (G : Matrix J n ℝ)
    (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) : Matrix (J ⊕ L) (n ⊕ I_hat) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl j, Sum.inl i => G j i
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr l, Sum.inl i => -G_hat l i
    | Sum.inr l, Sum.inr k => -F_hat l k.1

lemma augRecourseMatrix_def {J L m n : Type*} (I_hat : Set m) (G : Matrix J n ℝ)
    (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) :
    augRecourseMatrix I_hat G F_hat G_hat = Matrix.of fun r c ↦ match r, c with
      | Sum.inl j, Sum.inl i => G j i
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr l, Sum.inl i => -G_hat l i
      | Sum.inr l, Sum.inr k => -F_hat l k.1 := (rfl)

@[simp, grind =] lemma augRecourseMatrix_apply_inl_inl {J L m n : Type*} (I_hat : Set m)
    (G : Matrix J n ℝ) (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (j : J) (i : n) :
    augRecourseMatrix I_hat G F_hat G_hat (Sum.inl j) (Sum.inl i) = G j i := (rfl)

@[simp, grind =] lemma augRecourseMatrix_apply_inl_inr {J L m n : Type*} (I_hat : Set m)
    (G : Matrix J n ℝ) (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (j : J) (k : I_hat) :
    augRecourseMatrix I_hat G F_hat G_hat (Sum.inl j) (Sum.inr k) = 0 := (rfl)

@[simp, grind =] lemma augRecourseMatrix_apply_inr_inl {J L m n : Type*} (I_hat : Set m)
    (G : Matrix J n ℝ) (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (l : L) (i : n) :
    augRecourseMatrix I_hat G F_hat G_hat (Sum.inr l) (Sum.inl i) = -G_hat l i := (rfl)

@[simp, grind =] lemma augRecourseMatrix_apply_inr_inr {J L m n : Type*} (I_hat : Set m)
    (G : Matrix J n ℝ) (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (l : L) (k : I_hat) :
    augRecourseMatrix I_hat G F_hat G_hat (Sum.inr l) (Sum.inr k) = -F_hat l k.1 := (rfl)

/-- Augmented recourse right-hand side `Sum.elim h (-h_hat) : J ⊕ L → ℝ`. -/
def augRecourseRhs {J L : Type*} (h : J → ℝ) (h_hat : L → ℝ) : J ⊕ L → ℝ :=
  Sum.elim h (-h_hat)

lemma augRecourseRhs_def {J L : Type*} (h : J → ℝ) (h_hat : L → ℝ) :
    augRecourseRhs h h_hat = Sum.elim h (-h_hat) := (rfl)

@[simp, grind =] lemma augRecourseRhs_apply_inl {J L : Type*} (h : J → ℝ) (h_hat : L → ℝ) (j : J) :
    augRecourseRhs h h_hat (Sum.inl j) = h j := (rfl)

@[simp, grind =] lemma augRecourseRhs_apply_inr {J L : Type*} (h : J → ℝ) (h_hat : L → ℝ) (l : L) :
    augRecourseRhs h h_hat (Sum.inr l) = -h_hat l := (rfl)

/-- Equality selective linking index pairs `{(Sum.inr k, k.1) | k : I_hat}` enforcing
`y_aux k = x k.1`. -/
def augAuxLinkingPairs (n : Type*) {m : Type*} (I_hat : Set m) : Set ((n ⊕ I_hat) × m) :=
  {p | ∃ k : I_hat, p = (Sum.inr k, k.1)}

lemma augAuxLinkingPairs_def (n : Type*) {m : Type*} (I_hat : Set m) :
    augAuxLinkingPairs n I_hat = {p | ∃ k : I_hat, p = (Sum.inr k, k.1)} := (rfl)

@[simp, grind =] lemma mem_augAuxLinkingPairs_iff {n m : Type*} {I_hat : Set m}
    {p : (n ⊕ I_hat) × m} :
    p ∈ augAuxLinkingPairs n I_hat ↔ ∃ k : I_hat, p = (Sum.inr k, k.1) := Iff.rfl

/-- Selective adaptability linking set `S_aug(x)` enforcing `y_aux k = x k.1` for all `k : I_hat`
via `U₂ = augAuxLinkingPairs n I_hat` and `U₁ = U₃ = ∅`. -/
def augAuxLinkingSet (n : Type*) {m : Type*} (I_hat : Set m) (x : m → ℝ) :
    Set ((n ⊕ I_hat) → ℝ) :=
  selectiveLinkingSet ∅ (augAuxLinkingPairs n I_hat) ∅ x

lemma augAuxLinkingSet_def (n : Type*) {m : Type*} (I_hat : Set m) (x : m → ℝ) :
    augAuxLinkingSet n I_hat x = selectiveLinkingSet ∅ (augAuxLinkingPairs n I_hat) ∅ x := (rfl)

/-- The equality-only linking sets `(∅, augAuxLinkingPairs n I_hat, ∅)` are pairwise disjoint. -/
theorem areDisjointLinking_augAuxLinkingPairs (n : Type*) {m : Type*} (I_hat : Set m) :
    AreDisjointLinking (∅ : Set ((n ⊕ I_hat) × m)) (augAuxLinkingPairs n I_hat) ∅ :=
  ⟨Set.empty_disjoint _, Set.empty_disjoint _, Set.disjoint_empty _⟩

@[simp, grind =] lemma mem_augAuxLinkingSet_iff {n m : Type*} {I_hat : Set m} {x : m → ℝ}
    {z : (n ⊕ I_hat) → ℝ} :
    z ∈ augAuxLinkingSet n I_hat x ↔ ∀ k : I_hat, z (Sum.inr k) = x k.1 := by
  simp only [augAuxLinkingSet_def, mem_selectiveLinkingSet_iff, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, true_and, and_true, mem_augAuxLinkingPairs_iff]
  exact ⟨fun h k ↦ h (Sum.inr k, k.1) ⟨k, rfl⟩, by rintro h _ ⟨k, rfl⟩; exact h k⟩

/-- Embed `(x, y)` into the augmented recourse space `(n ⊕ I_hat) → ℝ` as
`Sum.elim y (fun k : I_hat ↦ x k.1)`. -/
def embedAugRecourse {m n : Type*} (I_hat : Set m) (x : m → ℝ) (y : n → ℝ) : (n ⊕ I_hat) → ℝ :=
  Sum.elim y (fun k : I_hat ↦ x k.1)

lemma embedAugRecourse_def {m n : Type*} (I_hat : Set m) (x : m → ℝ) (y : n → ℝ) :
    embedAugRecourse I_hat x y = Sum.elim y (fun k : I_hat ↦ x k.1) := (rfl)

@[simp, grind =] lemma embedAugRecourse_apply_inl {m n : Type*} (I_hat : Set m) (x : m → ℝ)
    (y : n → ℝ) (i : n) :
    embedAugRecourse I_hat x y (Sum.inl i) = y i := (rfl)

@[simp, grind =] lemma embedAugRecourse_apply_inr {m n : Type*} (I_hat : Set m) (x : m → ℝ)
    (y : n → ℝ) (k : I_hat) :
    embedAugRecourse I_hat x y (Sum.inr k) = x k.1 := (rfl)

/-- Project an augmented recourse vector `z : (n ⊕ I_hat) → ℝ` onto its original `n` coordinates. -/
def projOrigRecourse {m n : Type*} {I_hat : Set m} (z : (n ⊕ I_hat) → ℝ) : n → ℝ :=
  z ∘ Sum.inl

lemma projOrigRecourse_def {m n : Type*} {I_hat : Set m} (z : (n ⊕ I_hat) → ℝ) :
    projOrigRecourse z = z ∘ Sum.inl := (rfl)

@[simp, grind =] lemma projOrigRecourse_apply {m n : Type*} {I_hat : Set m} (z : (n ⊕ I_hat) → ℝ)
    (i : n) :
    projOrigRecourse z i = z (Sum.inl i) := (rfl)

@[simp, grind =] lemma projOrigRecourse_embedAugRecourse {m n : Type*} (I_hat : Set m) (x : m → ℝ)
    (y : n → ℝ) :
    projOrigRecourse (embedAugRecourse I_hat x y) = y := (rfl)

/-- Extend an uncertainty vector `ξ : n → ℝ` by zeros on the auxiliary recourse coordinates
`I_hat`. -/
def augObjectiveVec {m n : Type*} (I_hat : Set m) (ξ : n → ℝ) : (n ⊕ I_hat) → ℝ :=
  Sum.elim ξ 0

lemma augObjectiveVec_def {m n : Type*} (I_hat : Set m) (ξ : n → ℝ) :
    augObjectiveVec I_hat ξ = Sum.elim ξ 0 := (rfl)

@[simp, grind =] lemma augObjectiveVec_apply_inl {m n : Type*} (I_hat : Set m) (ξ : n → ℝ)
    (i : n) :
    augObjectiveVec I_hat ξ (Sum.inl i) = ξ i := (rfl)

@[simp, grind =] lemma augObjectiveVec_apply_inr {m n : Type*} (I_hat : Set m) (ξ : n → ℝ)
    (k : I_hat) :
    augObjectiveVec I_hat ξ (Sum.inr k) = 0 := (rfl)

@[simp] lemma augObjectiveVec_dotProduct {m n : Type*} [Fintype n] (I_hat : Set m) [Fintype I_hat]
    (ξ : n → ℝ) (z : (n ⊕ I_hat) → ℝ) :
    augObjectiveVec I_hat ξ ⬝ᵥ z = ξ ⬝ᵥ projOrigRecourse z := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma sum_subtype_active_eq_mulVec {L m : Type*} [Fintype m] {I_hat : Set m}
    [Fintype I_hat] {F_hat : Matrix L m ℝ} (hF_supp : ∀ l j, j ∉ I_hat → F_hat l j = 0)
    (x : m → ℝ) (l : L) :
    ∑ k : I_hat, F_hat l k.1 * x k.1 = (F_hat *ᵥ x) l := by
  classical
  have himg : (Finset.univ : Finset I_hat).image Subtype.val =
      (Finset.univ : Finset m).filter (fun j ↦ j ∈ I_hat) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
      exists_eq_right, Finset.mem_filter]
  have hsum : ∑ k : I_hat, F_hat l k.1 * x k.1 =
      ∑ j ∈ (Finset.univ : Finset I_hat).image Subtype.val, F_hat l j * x j :=
    (Finset.sum_image (f := fun j : m ↦ F_hat l j * x j) fun _ _ _ _ h ↦ Subtype.ext h).symm
  rw [hsum, himg, Matrix.mulVec, dotProduct]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [hF_supp l j hj, zero_mul]

/-- Exact characterization of augmented recourse feasibility: when `x` is binary on `I_hat` and
`I_hat` contains all active `x`-columns of `F_hat`, a vector `z : (n ⊕ I_hat) → ℝ` is feasible in
the selectively adaptive augmented recourse problem if and only if `z = embedAugRecourse I_hat x y`
with `y ∈ binaryConstraintSet G h ∩ generalLinearLinkingSet F_hat G_hat h_hat x`. -/
theorem mem_augRecourse_inter_iff {J L m n : Type*} [Fintype m] [Fintype n]
    {I_hat : Set m} [Fintype I_hat] {G : Matrix J n ℝ} {h : J → ℝ}
    {F_hat : Matrix L m ℝ} {G_hat : Matrix L n ℝ} {h_hat : L → ℝ}
    (hF_supp : ∀ l j, j ∉ I_hat → F_hat l j = 0)
    {x : m → ℝ} (hx_bin : ∀ k : I_hat, IsBinary (x k.1)) {z : (n ⊕ I_hat) → ℝ} :
    z ∈ binaryConstraintSet (augRecourseMatrix I_hat G F_hat G_hat) (augRecourseRhs h h_hat) ∩
        augAuxLinkingSet n I_hat x ↔
      projOrigRecourse z ∈ binaryConstraintSet G h ∩ generalLinearLinkingSet F_hat G_hat h_hat x ∧
        z = embedAugRecourse I_hat x (projOrigRecourse z) := by
  constructor
  · rintro ⟨⟨hz_bin, hz_lin⟩, hz_link⟩
    rw [mem_augAuxLinkingSet_iff] at hz_link
    have hz_eq : z = embedAugRecourse I_hat x (projOrigRecourse z) := by
      ext (i | k)
      · rfl
      · exact hz_link k
    refine ⟨⟨⟨fun i ↦ hz_bin (Sum.inl i), fun j ↦ ?_⟩, fun l ↦ ?_⟩, hz_eq⟩
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, projOrigRecourse_def] using
        hz_lin (Sum.inl j)
    · have hl := hz_lin (Sum.inr l)
      simp only [augRecourseRhs_apply_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        augRecourseMatrix_apply_inr_inl, augRecourseMatrix_apply_inr_inr, neg_mul,
        Finset.sum_neg_distrib, hz_link] at hl
      rw [sum_subtype_active_eq_mulVec hF_supp x l] at hl
      change (F_hat *ᵥ x) l + ∑ i : n, G_hat l i * z (Sum.inl i) ≤ h_hat l
      linarith
  · rintro ⟨⟨⟨hy_bin, hy_G⟩, hy_FG⟩, hz_eq⟩
    rw [hz_eq]
    refine ⟨⟨by rintro (i | k); exacts [hy_bin i, hx_bin k], ?_⟩, mem_augAuxLinkingSet_iff.mpr
      fun _ ↦ rfl⟩
    rintro (j | l)
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, projOrigRecourse_def] using hy_G j
    · simp only [augRecourseRhs_apply_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        augRecourseMatrix_apply_inr_inl, augRecourseMatrix_apply_inr_inr,
        embedAugRecourse_apply_inl, embedAugRecourse_apply_inr, neg_mul, Finset.sum_neg_distrib]
      rw [sum_subtype_active_eq_mulVec hF_supp x l]
      have hl : (F_hat *ᵥ x) l + ∑ i : n, G_hat l i * projOrigRecourse z i ≤ h_hat l := hy_FG l
      linarith

/-- Without-loss-of-generality projection equivalence (`main.tex` line 229): projecting the
augmented selectively adaptive recourse set onto the original `n` variables recovers the exact
general-linearly-linked recourse set `binaryConstraintSet G h ∩ generalLinearLinkingSet ... x`. -/
theorem projOrigRecourse_aug_eq_inter_generalLinearLinking {J L m n : Type*} [Fintype m]
    [Fintype n] {I_hat : Set m} [Fintype I_hat] (G : Matrix J n ℝ) (h : J → ℝ)
    (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (h_hat : L → ℝ)
    (hF_supp : ∀ l j, j ∉ I_hat → F_hat l j = 0)
    {x : m → ℝ} (hx_bin : ∀ k : I_hat, IsBinary (x k.1)) :
    projOrigRecourse ''
        (binaryConstraintSet (augRecourseMatrix I_hat G F_hat G_hat) (augRecourseRhs h h_hat) ∩
          augAuxLinkingSet n I_hat x) =
      binaryConstraintSet G h ∩ generalLinearLinkingSet F_hat G_hat h_hat x := by
  ext y
  exact ⟨by rintro ⟨z, hz, rfl⟩; exact ((mem_augRecourse_inter_iff hF_supp hx_bin).mp hz).1,
    fun hy ↦ ⟨embedAugRecourse I_hat x y, (mem_augRecourse_inter_iff hF_supp hx_bin).mpr ⟨hy, rfl⟩,
      rfl⟩⟩

/-- Auxiliary-variable reformulation preserves the inner recourse objective value for every
uncertainty vector `ξ : n → ℝ` and every first-stage vector `x` binary on `I_hat`. -/
theorem arboRecourseVal_aug_eq {J L m n : Type*} [Fintype m] [Fintype n]
    {I_hat : Set m} [Fintype I_hat] (G : Matrix J n ℝ) (h : J → ℝ)
    (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (h_hat : L → ℝ)
    (hF_supp : ∀ l j, j ∉ I_hat → F_hat l j = 0)
    {x : m → ℝ} (hx_bin : ∀ k : I_hat, IsBinary (x k.1)) (ξ : n → ℝ) :
    arboRecourseVal (augObjectiveVec I_hat ξ)
        (binaryConstraintSet (augRecourseMatrix I_hat G F_hat G_hat) (augRecourseRhs h h_hat) ∩
          augAuxLinkingSet n I_hat x) =
      arboRecourseVal ξ
        (binaryConstraintSet G h ∩ generalLinearLinkingSet F_hat G_hat h_hat x) := by
  rw [arboRecourseVal_def, arboRecourseVal_def]
  congr 1
  have hcomp : (fun z : (n ⊕ I_hat) → ℝ ↦ augObjectiveVec I_hat ξ ⬝ᵥ z) =
      (fun y : n → ℝ ↦ ξ ⬝ᵥ y) ∘ projOrigRecourse := by
    ext z; exact augObjectiveVec_dotProduct I_hat ξ z
  rw [hcomp, Set.image_comp,
    projOrigRecourse_aug_eq_inter_generalLinearLinking G h F_hat G_hat h_hat hF_supp hx_bin]

/-- Auxiliary-variable reformulation preserves the worst-case recourse objective for every
first-stage vector `x` binary on `I_hat` and every uncertainty set `Ξ ⊆ ℝ^n`. -/
theorem arboWorstCaseVal_aug_eq {J L m n : Type*} [Fintype m] [Fintype n]
    {I_hat : Set m} [Fintype I_hat] (c : m → ℝ) (Ξ : Set (n → ℝ))
    (G : Matrix J n ℝ) (h : J → ℝ) (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (h_hat : L → ℝ)
    (hF_supp : ∀ l j, j ∉ I_hat → F_hat l j = 0)
    {x : m → ℝ} (hx_bin : ∀ k : I_hat, IsBinary (x k.1)) :
    arboWorstCaseVal c x (augObjectiveVec I_hat '' Ξ)
        (binaryConstraintSet (augRecourseMatrix I_hat G F_hat G_hat) (augRecourseRhs h h_hat) ∩
          augAuxLinkingSet n I_hat x) =
      arboWorstCaseVal c x Ξ
        (binaryConstraintSet G h ∩ generalLinearLinkingSet F_hat G_hat h_hat x) := by
  rw [arboWorstCaseVal_def, arboWorstCaseVal_def, Set.image_image]
  congr 1; ext ξ; simp only [Set.mem_image]
  refine exists_congr fun ξ' ↦ and_congr_right fun _ ↦ ?_
  rw [arboRecourseVal_aug_eq G h F_hat G_hat h_hat hF_supp hx_bin ξ']

/-- Auxiliary-variable reformulation preserves the three-stage ARBO optimal value across any
first-stage set `X` whose active coordinates in `I_hat` are binary. -/
theorem arboOptVal_aug_eq {J L m n : Type*} [Fintype m] [Fintype n]
    {I_hat : Set m} [Fintype I_hat] (c : m → ℝ) (X : Set (m → ℝ)) (Ξ : Set (n → ℝ))
    (G : Matrix J n ℝ) (h : J → ℝ) (F_hat : Matrix L m ℝ) (G_hat : Matrix L n ℝ) (h_hat : L → ℝ)
    (hF_supp : ∀ l j, j ∉ I_hat → F_hat l j = 0)
    (hX_bin : ∀ x ∈ X, ∀ k : I_hat, IsBinary (x k.1)) :
    arboOptVal c X (augObjectiveVec I_hat '' Ξ)
        (binaryConstraintSet (augRecourseMatrix I_hat G F_hat G_hat) (augRecourseRhs h h_hat))
        (augAuxLinkingSet n I_hat) =
      arboOptVal c X Ξ (binaryConstraintSet G h) (generalLinearLinkingSet F_hat G_hat h_hat) := by
  rw [arboOptVal_def, arboOptVal_def]
  congr 1; ext val; simp only [Set.mem_image, Set.mem_sep_iff]
  refine exists_congr fun x ↦ ?_
  by_cases hx : x ∈ X
  · have hx_bin : ∀ k : I_hat, IsBinary (x k.1) := hX_bin x hx
    have hne_iff :
        (binaryConstraintSet (augRecourseMatrix I_hat G F_hat G_hat) (augRecourseRhs h h_hat) ∩
            augAuxLinkingSet n I_hat x).Nonempty ↔
          (binaryConstraintSet G h ∩ generalLinearLinkingSet F_hat G_hat h_hat x).Nonempty := by
      rw [← projOrigRecourse_aug_eq_inter_generalLinearLinking G h F_hat G_hat h_hat hF_supp hx_bin,
        Set.image_nonempty]
    have hw_eq := arboWorstCaseVal_aug_eq c Ξ G h F_hat G_hat h_hat hF_supp hx_bin
    exact ⟨fun ⟨⟨_, hne⟩, hv⟩ ↦ ⟨⟨hx, hne_iff.mp hne⟩, hw_eq ▸ hv⟩,
      fun ⟨⟨_, hne⟩, hv⟩ ↦ ⟨⟨hx, hne_iff.mpr hne⟩, hw_eq.symm ▸ hv⟩⟩
  · simp [hx]

end ModelsAndWLOG

/-! ### 4. Convex hull separation under selective adaptability (`\label{propn:conv_seperation}`) -/

section ConvexHullSeparation

private lemma sum_smul_eq_zero_of_nonneg_of_binary {ι : Type*} {t : Finset ι} {w : ι → ℝ}
    {f : ι → ℝ} (hw₀ : ∀ r ∈ t, 0 ≤ w r) (hf : ∀ r ∈ t, IsBinary (f r))
    (hsum0 : ∑ r ∈ t, w r * f r = 0) {r : ι} (hr : r ∈ t) (hwr : 0 < w r) :
    f r = 0 := by
  have hnonneg : ∀ s ∈ t, 0 ≤ w s * f s := fun s hs ↦ mul_nonneg (hw₀ s hs) (hf s hs).nonneg
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 r hr)).resolve_left
    hwr.ne'

private lemma sum_smul_eq_one_of_nonneg_of_binary {ι : Type*} {t : Finset ι} {w : ι → ℝ}
    {f : ι → ℝ} (hw₀ : ∀ r ∈ t, 0 ≤ w r) (hw₁ : ∑ r ∈ t, w r = 1)
    (hf : ∀ r ∈ t, IsBinary (f r)) (hsum1 : ∑ r ∈ t, w r * f r = 1)
    {r : ι} (hr : r ∈ t) (hwr : 0 < w r) :
    f r = 1 := by
  have hcomp_bin : ∀ s ∈ t, IsBinary (1 - f s) := fun s hs ↦ (hf s hs).one_sub
  have hcomp_sum : ∑ s ∈ t, w s * (1 - f s) = 0 := by
    have hcalc : ∑ s ∈ t, w s * (1 - f s) = ∑ s ∈ t, w s - ∑ s ∈ t, w s * f s := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcalc, hw₁, hsum1, sub_self]
  linarith [sum_smul_eq_zero_of_nonneg_of_binary hw₀ hcomp_bin hcomp_sum hr hwr]

/-- Mixed-integer convex hull separation (`\label{propn:conv_seperation}`): for any binary
second-stage set `Y ⊆ {0, 1}^n` and any first-stage vector `x : m → ℝ` whose coordinates appearing
in `U₁ ∪ U₂ ∪ U₃` are binary, convexification commutes with intersection against
`selectiveLinkingSet U₁ U₂ U₃ x`. -/
theorem convexHull_inter_selectiveLinkingSet_of_linked_binary {n m : Type*}
    (U₁ U₂ U₃ : Set (n × m)) {Y : Set (n → ℝ)} (hY : Y ⊆ {y | IsBinaryVec y})
    {x : m → ℝ} (hx : ∀ p ∈ U₁ ∪ U₂ ∪ U₃, IsBinary (x p.2)) :
    convexHull ℝ (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x) =
      convexHull ℝ Y ∩ selectiveLinkingSet U₁ U₂ U₃ x := by
  apply Set.Subset.antisymm
  · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_min Set.inter_subset_right (convex_selectiveLinkingSet U₁ U₂ U₃ x))
  · rintro y ⟨hy_conv, hy_link⟩
    rw [convexHull_eq] at hy_conv
    rcases hy_conv with ⟨ι, t, w, z, hw₀, hw₁, hzY, hy_cm⟩
    classical
    let tPos : Finset ι := t.filter fun r ↦ 0 < w r
    have hsum_pos : ∑ r ∈ tPos, w r = 1 := by
      refine (Finset.sum_subset (f := w) (Finset.filter_subset (fun r ↦ 0 < w r) t) ?_).trans hw₁
      intro r hr hnot
      simp only [Finset.mem_filter, not_and, not_lt] at hnot
      exact le_antisymm (hnot hr) (hw₀ r hr)
    have hcm_eq : tPos.centerMass w z = y := by
      rw [← hy_cm]
      refine Finset.centerMass_subset z (Finset.filter_subset (fun r ↦ 0 < w r) t)
        fun r hr hnot ↦ ?_
      simp only [tPos, Finset.mem_filter, not_and, not_lt] at hnot
      exact le_antisymm (hnot hr) (hw₀ r hr)
    have hy_coord (i : n) : ∑ r ∈ tPos, w r * z r i = y i := by
      rw [← hcm_eq, Finset.centerMass_eq_of_sum_1 _ _ hsum_pos, Finset.sum_apply]; rfl
    have hw_pos_nn : ∀ s ∈ tPos, 0 ≤ w s := fun _ hs ↦ (Finset.mem_filter.mp hs).2.le
    have hz_pos_bin (i : n) : ∀ s ∈ tPos, IsBinary (z s i) :=
      fun s hs ↦ hY (hzY s (Finset.mem_filter.mp hs).1) i
    have hy_box : IsUnitIntervalVec y := by
      have hconv_box : convexHull ℝ Y ⊆ {v : n → ℝ | IsUnitIntervalVec v} :=
        convexHull_min (fun v hv ↦ (hY hv).isUnitIntervalVec) (convex_setOf_isUnitIntervalVec n)
      exact hconv_box (hcm_eq ▸ tPos.centerMass_mem_convexHull hw_pos_nn (by linarith [hsum_pos])
        (fun r hr ↦ hzY r (Finset.mem_filter.mp hr).1))
    have hz_mem : ∀ r ∈ tPos, z r ∈ Y ∩ selectiveLinkingSet U₁ U₂ U₃ x := by
      intro r hr
      have hrt : r ∈ t := (Finset.mem_filter.mp hr).1
      have hwr : 0 < w r := (Finset.mem_filter.mp hr).2
      have hzr_bin : IsBinaryVec (z r) := hY (hzY r hrt)
      refine ⟨hzY r hrt, mem_selectiveLinkingSet_iff.mpr ⟨fun p hp ↦ ?_, fun p hp ↦ ?_,
        fun p hp ↦ ?_⟩⟩
      · rcases hx p (Or.inl (Or.inl hp)) with hx0 | hx1
        · have hy0 : y p.1 = 0 := le_antisymm (hx0 ▸ hy_link.1 p hp) (hy_box p.1).1
          linarith [sum_smul_eq_zero_of_nonneg_of_binary hw_pos_nn (hz_pos_bin p.1)
            ((hy_coord p.1).trans hy0) hr hwr]
        · exact hx1 ▸ (hzr_bin p.1).le_one
      · have hyp : y p.1 = x p.2 := hy_link.2.1 p hp
        rcases hx p (Or.inl (Or.inr hp)) with hx0 | hx1
        · exact (sum_smul_eq_zero_of_nonneg_of_binary hw_pos_nn (hz_pos_bin p.1)
            ((hy_coord p.1).trans (hyp.trans hx0)) hr hwr).trans hx0.symm
        · exact (sum_smul_eq_one_of_nonneg_of_binary hw_pos_nn hsum_pos (hz_pos_bin p.1)
            ((hy_coord p.1).trans (hyp.trans hx1)) hr hwr).trans hx1.symm
      · rcases hx p (Or.inr hp) with hx0 | hx1
        · exact hx0 ▸ (hzr_bin p.1).nonneg
        · have hy1 : y p.1 = 1 := le_antisymm (hy_box p.1).2 (hx1 ▸ hy_link.2.2 p hp)
          linarith [sum_smul_eq_one_of_nonneg_of_binary hw_pos_nn hsum_pos (hz_pos_bin p.1)
            ((hy_coord p.1).trans hy1) hr hwr]
    rw [← hcm_eq]
    exact tPos.centerMass_mem_convexHull hw_pos_nn (by linarith [hsum_pos]) hz_mem

/-- Convex hull separation under selective adaptability (`\label{propn:conv_seperation}`): for any
binary second-stage set `Y ⊆ {0, 1}^n` and any binary first-stage vector `x ∈ {0, 1}^m`,
`convexHull ℝ (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x) =
convexHull ℝ Y ∩ selectiveLinkingSet U₁ U₂ U₃ x`. -/
theorem convexHull_inter_selectiveLinkingSet {n m : Type*} (U₁ U₂ U₃ : Set (n × m))
    {Y : Set (n → ℝ)} (hY : Y ⊆ {y | IsBinaryVec y}) {x : m → ℝ} (hx : IsBinaryVec x) :
    convexHull ℝ (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x) =
      convexHull ℝ Y ∩ selectiveLinkingSet U₁ U₂ U₃ x :=
  convexHull_inter_selectiveLinkingSet_of_linked_binary U₁ U₂ U₃ hY fun p _ ↦ hx p.2

/-- Hypothesis sharpness for convex hull separation: at fractional first-stage input
`x = fun _ ↦ 1 / 2` on `Fin 1`, `convexHull ℝ (Y ∩ S(x)) = ∅` while `x ∈ convexHull ℝ Y ∩ S(x)`. -/
theorem exists_convexHull_inter_selectiveLinkingSet_ne_of_fractional :
    let Y : Set (Fin 1 → ℝ) := {y | IsBinaryVec y}
    let U₂ : Set (Fin 1 × Fin 1) := {(0, 0)}
    let x : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    IsUnitIntervalVec x ∧
      convexHull ℝ (Y ∩ selectiveLinkingSet ∅ U₂ ∅ x) ≠
        convexHull ℝ Y ∩ selectiveLinkingSet ∅ U₂ ∅ x := by
  intro Y U₂ x
  refine ⟨fun _ ↦ by norm_num [x], ?_⟩
  have hempty : Y ∩ selectiveLinkingSet ∅ U₂ ∅ x = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hy_link
    have hy_half := (mem_selectiveLinkingSet_iff.mp hy_link).2.1 (0, 0) (Set.mem_singleton _)
    dsimp [x] at hy_half
    rcases hy 0 with h0 | h1 <;> linarith
  have hmem_rhs : x ∈ convexHull ℝ Y ∩ selectiveLinkingSet ∅ U₂ ∅ x := by
    refine ⟨segment_subset_convexHull (isBinaryVec_zero (ι := Fin 1))
      (isBinaryVec_one (ι := Fin 1)) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        by ext; simp [x]⟩, mem_selectiveLinkingSet_iff.mpr
      ⟨fun _ hp ↦ False.elim hp, fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp],
        fun _ hp ↦ False.elim hp⟩⟩
  intro heq
  rw [hempty, convexHull_empty] at heq
  exact Set.notMem_empty x (heq ▸ hmem_rhs)

end ConvexHullSeparation

end Papers.arxiv_2403_19471
