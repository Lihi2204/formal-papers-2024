module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fouilhoux, Lucas Létocart, Yue Zhang,
   "A generic Branch-and-Cut algorithm for bi-objective binary linear programs",
   arXiv:2410.08722 (v1), https://arxiv.org/abs/2410.08722v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4, no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.RealPolyhedra
public import PaperLib.Optimization.Multiobjective.BiobjectiveSearch

import Mathlib.Analysis.Convex.Topology

/-!
# Problem Formulation, Relaxation, and Bound Sets (`arXiv:2410.08722`, Sections 1–2.1.1)

Foundational structures and theorems for Bi-Objective Binary Linear Programs (`BOBLP`), their
continuous integrality relaxations (`BOLP`), scalarization problems, valid lower and upper bound
sets, and criteria-space upper-image / dominant boundaries:

- `BOBLP m n`: concrete bi-objective binary linear program
  $\min z(x) = (z_1(x), z_2(x))$ subject to $x \in \{0, 1\}^n$ and $A x \le b$, bridged to
  `Optimization.IsBinaryVec`, `Optimization.IsUnitIntervalVec`, `Multiobjective.IsEfficient`,
  `Multiobjective.paretoSet`, `Multiobjective.paretoFrontSet`, and `Matrix.halfspacePolyhedron`.
- Finiteness and domination properties of the binary feasible set $\mathcal{X}$, objective image
  $\mathcal{Y} = z(\mathcal{X})$, efficient set $\mathcal{X}_E$, and non-dominated set
  $\mathcal{Y}_N = z(\mathcal{X}_E)$.
- Polyhedral, convex, and compact structure of the continuous relaxation
  $\widetilde{\mathcal{X}} = \{x \in [0, 1]^n : A x \le b\}$ and its criteria-space projection
  $\widetilde{\mathcal{Y}} = z(\widetilde{\mathcal{X}})$, proving that $\widetilde{\mathcal{Y}}_N$
  is a valid lower bound set for $\widetilde{\mathcal{Y}}$ and $\mathcal{Y}$.
- Upper image $S + \mathbb{R}^2_{\ge 0}$ (`upperImage`), dominant boundary
  $\mathrm{Dom}(S) = (S + \mathbb{R}^2_{\ge 0})_N$ (`dominantBoundary`), valid lower bound sets
  (`IsValidLowerBoundSet`), and valid upper bound sets (`IsValidUpperBoundSet`).
-/

@[expose] public section

namespace Papers.arxiv_2410_08722

open scoped Matrix Pointwise

/-! ### 1. Bi-Objective Binary Linear Program (`BOBLP`) -/

/-- A Bi-Objective Binary Linear Program (`BOBLP`) with `m` linear inequality constraints and `n`
binary decision variables (`sections/intro.tex:L7`):
$\min z(x) = C x$ subject to $x \in \{0, 1\}^n$ and $A x \le b$. -/
@[ext]
structure BOBLP (m n : ℕ) where
  /-- Constraint matrix $A \in \mathbb{R}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Constraint right-hand side vector $b \in \mathbb{R}^m$. -/
  b : Fin m → ℝ
  /-- Bi-objective cost matrix $C \in \mathbb{R}^{2 \times n}$ whose rows are $c_1, c_2$. -/
  C : Matrix (Fin 2) (Fin n) ℝ

/-- The linear criteria map $z : \mathbb{R}^n \to \mathbb{R}^2$ given by $z(x) = C x$. -/
def BOBLP.obj {m n : ℕ} (P : BOBLP m n) (x : Fin n → ℝ) : Fin 2 → ℝ :=
  P.C *ᵥ x

/-- Definitional unfolding of `BOBLP.obj`. -/
@[simp]
theorem BOBLP.obj_apply {m n : ℕ} (P : BOBLP m n) (x : Fin n → ℝ) :
    P.obj x = P.C *ᵥ x :=
  rfl

/-- `BOBLP.obj` packaged as an $\mathbb{R}$-linear map $(\mathrm{Fin}\, n \to \mathbb{R})
\to_{\mathbb{R}} (\mathrm{Fin}\, 2 \to \mathbb{R})$. -/
def BOBLP.objLinearMap {m n : ℕ} (P : BOBLP m n) : (Fin n → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.mulVecLin P.C

/-- Coercion agreement between `BOBLP.objLinearMap` and `BOBLP.obj`. -/
@[simp]
theorem BOBLP.objLinearMap_apply {m n : ℕ} (P : BOBLP m n) (x : Fin n → ℝ) :
    P.objLinearMap x = P.obj x :=
  rfl

/-- Continuity of the linear objective map `P.obj`. -/
theorem BOBLP.continuous_obj {m n : ℕ} (P : BOBLP m n) : Continuous P.obj := by
  change Continuous P.objLinearMap
  exact P.objLinearMap.continuous_of_finiteDimensional

/-- The binary feasible set $\mathcal{X} = \{x \in \{0, 1\}^n : A x \le b\}$
(`sections/intro.tex:L7`). -/
def BOBLP.feasibleSet {m n : ℕ} (P : BOBLP m n) : Set (Fin n → ℝ) :=
  {x | Optimization.IsBinaryVec x ∧ P.A *ᵥ x ≤ P.b}

/-- Membership characterization for `BOBLP.feasibleSet`. -/
@[simp]
theorem BOBLP.mem_feasibleSet_iff {m n : ℕ} {P : BOBLP m n} {x : Fin n → ℝ} :
    x ∈ P.feasibleSet ↔ Optimization.IsBinaryVec x ∧ P.A *ᵥ x ≤ P.b :=
  Iff.rfl

/-- The set of all binary vectors $\{0, 1\}^n$ in `Fin n → ℝ` is the image of `Fin n → Bool`,
hence finite. -/
theorem finite_isBinaryVec (n : ℕ) :
    ({x : Fin n → ℝ | Optimization.IsBinaryVec x} : Set (Fin n → ℝ)).Finite := by
  let f : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else 0
  have hsub :
      ({x : Fin n → ℝ | Optimization.IsBinaryVec x} : Set (Fin n → ℝ)) ⊆ Set.range f := by
    intro x hx
    classical
    refine ⟨fun i ↦ decide (x i = 1), ?_⟩
    ext i
    dsimp only [f]
    rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1]
  exact (Set.finite_range f).subset hsub

/-- Every `BOBLP` binary feasible set $\mathcal{X}$ is finite. -/
theorem BOBLP.finite_feasibleSet {m n : ℕ} (P : BOBLP m n) : P.feasibleSet.Finite :=
  (finite_isBinaryVec n).subset (fun _ hx ↦ hx.1)

/-- Explicit `Finset` of all binary feasible solutions of `P` via Boolean enumeration. -/
noncomputable def BOBLP.feasibleFinset {m n : ℕ} (P : BOBLP m n) : Finset (Fin n → ℝ) :=
  P.finite_feasibleSet.toFinset

/-- Membership in `P.feasibleFinset` agrees with `P.feasibleSet`. -/
@[simp]
theorem BOBLP.mem_feasibleFinset_iff {m n : ℕ} {P : BOBLP m n} {x : Fin n → ℝ} :
    x ∈ P.feasibleFinset ↔ x ∈ P.feasibleSet :=
  P.finite_feasibleSet.mem_toFinset

/-- Cardinality bound $|\mathcal{X}| \le 2^n$ on the binary feasible set. -/
theorem BOBLP.card_feasibleFinset_le {m n : ℕ} (P : BOBLP m n) :
    P.feasibleFinset.card ≤ 2 ^ n := by
  classical
  let f : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else 0
  let binFinset : Finset (Fin n → ℝ) := Finset.univ.image f
  have hsub : P.feasibleFinset ⊆ binFinset := by
    intro x hx
    have hbin : Optimization.IsBinaryVec x := (P.mem_feasibleFinset_iff.mp hx).1
    refine Finset.mem_image.mpr ⟨fun i ↦ decide (x i = 1), Finset.mem_univ _, ?_⟩
    ext i
    dsimp only [f]
    rcases hbin i with h0 | h1
    · simp [h0]
    · simp [h1]
  calc
    P.feasibleFinset.card ≤ binFinset.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
    _ = 2 ^ n := by simp

/-- The feasible criteria-space image $\mathcal{Y} = z(\mathcal{X})$ (`sections/intro.tex:L7`). -/
def BOBLP.imageSet {m n : ℕ} (P : BOBLP m n) : Set (Fin 2 → ℝ) :=
  P.obj '' P.feasibleSet

/-- Definitional equality for `BOBLP.imageSet`. -/
theorem BOBLP.imageSet_def {m n : ℕ} (P : BOBLP m n) :
    P.imageSet = P.obj '' P.feasibleSet :=
  rfl

/-- Membership characterization for `BOBLP.imageSet`. -/
@[simp]
theorem BOBLP.mem_imageSet_iff {m n : ℕ} {P : BOBLP m n} {y : Fin 2 → ℝ} :
    y ∈ P.imageSet ↔ ∃ x ∈ P.feasibleSet, P.obj x = y :=
  Iff.rfl

/-- Finiteness of the feasible criteria-space image $\mathcal{Y} = z(\mathcal{X})$. -/
theorem BOBLP.finite_imageSet {m n : ℕ} (P : BOBLP m n) : P.imageSet.Finite :=
  P.finite_feasibleSet.image P.obj

/-- Explicit `Finset` of all feasible objective vectors in $\mathcal{Y}$. -/
noncomputable def BOBLP.imageFinset {m n : ℕ} (P : BOBLP m n) : Finset (Fin 2 → ℝ) :=
  P.finite_imageSet.toFinset

/-- Membership in `P.imageFinset` agrees with `P.imageSet`. -/
@[simp]
theorem BOBLP.mem_imageFinset_iff {m n : ℕ} {P : BOBLP m n} {y : Fin 2 → ℝ} :
    y ∈ P.imageFinset ↔ y ∈ P.imageSet :=
  P.finite_imageSet.mem_toFinset

/-- Cardinality bound $|\mathcal{Y}| \le 2^n$. -/
theorem BOBLP.card_imageFinset_le {m n : ℕ} (P : BOBLP m n) :
    P.imageFinset.card ≤ 2 ^ n := by
  classical
  have hsub : P.imageFinset ⊆ P.feasibleFinset.image P.obj := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := P.mem_imageFinset_iff.mp hy
    exact Finset.mem_image_of_mem P.obj (P.mem_feasibleFinset_iff.mpr hx)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans P.card_feasibleFinset_le)

/-! ### 2. Dominance, Efficient Set $\mathcal{X}_E$, and Non-Dominated Set $\mathcal{Y}_N$ -/

/-- Criteria-space Pareto dominance $y \varleq y'$ (`sections/intro.tex:L12` and
`main.tex:L44`): $y$ and $y'$ are distinct and $y_1 \le y'_1, y_2 \le y'_2$, which coincides
with strict inequality `y < y'` in `Pi.preorder` on `Fin 2 → ℝ`. -/
def Dominates (y y' : Fin 2 → ℝ) : Prop :=
  y < y'

/-- Equivalence between `Dominates y y'` and componentwise inequality on distinct points
(`sections/intro.tex:L12`). -/
theorem dominates_iff_le_and_ne {y y' : Fin 2 → ℝ} :
    Dominates y y' ↔ (y 0 ≤ y' 0 ∧ y 1 ≤ y' 1) ∧ y ≠ y' := by
  rw [Dominates, lt_iff_le_and_ne, Pi.le_def]
  refine and_congr_left' ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2

/-- The efficient solution set
$\mathcal{X}_E = \{x \in \mathcal{X} \mid \nexists x' \in \mathcal{X}, z(x') \varleq z(x)\}$
(`sections/intro.tex:L12`), defined via `Multiobjective.paretoSet`. -/
def BOBLP.efficientSet {m n : ℕ} (P : BOBLP m n) : Set (Fin n → ℝ) :=
  Multiobjective.paretoSet P.feasibleSet P.obj

/-- Definitional equality for `BOBLP.efficientSet`. -/
theorem BOBLP.efficientSet_def {m n : ℕ} (P : BOBLP m n) :
    P.efficientSet = Multiobjective.paretoSet P.feasibleSet P.obj :=
  rfl

/-- Membership characterization for `BOBLP.efficientSet`. -/
@[simp]
theorem BOBLP.mem_efficientSet_iff {m n : ℕ} {P : BOBLP m n} {x : Fin n → ℝ} :
    x ∈ P.efficientSet ↔ x ∈ P.feasibleSet ∧ ∀ x' ∈ P.feasibleSet, ¬ P.obj x' < P.obj x :=
  Multiobjective.mem_paretoSet_iff

/-- Every efficient solution is binary feasible ($\mathcal{X}_E \subseteq \mathcal{X}$). -/
theorem BOBLP.efficientSet_subset_feasibleSet {m n : ℕ} (P : BOBLP m n) :
    P.efficientSet ⊆ P.feasibleSet :=
  Multiobjective.paretoSet_subset P.feasibleSet P.obj

/-- Finiteness of the efficient set $\mathcal{X}_E$. -/
theorem BOBLP.finite_efficientSet {m n : ℕ} (P : BOBLP m n) : P.efficientSet.Finite :=
  P.finite_feasibleSet.subset P.efficientSet_subset_feasibleSet

/-- The non-dominated criteria set $\mathcal{Y}_N = \mathrm{paretoFrontSet}(\mathcal{Y})$
(`sections/intro.tex:L12`). -/
def BOBLP.nondominatedSet {m n : ℕ} (P : BOBLP m n) : Set (Fin 2 → ℝ) :=
  Multiobjective.paretoFrontSet P.imageSet

/-- Definitional equality for `BOBLP.nondominatedSet`. -/
theorem BOBLP.nondominatedSet_def {m n : ℕ} (P : BOBLP m n) :
    P.nondominatedSet = Multiobjective.paretoFrontSet P.imageSet :=
  rfl

/-- Membership characterization for `BOBLP.nondominatedSet`. -/
@[simp]
theorem BOBLP.mem_nondominatedSet_iff {m n : ℕ} {P : BOBLP m n} {y : Fin 2 → ℝ} :
    y ∈ P.nondominatedSet ↔ y ∈ P.imageSet ∧ ∀ y' ∈ P.imageSet, ¬ y' < y :=
  Multiobjective.mem_paretoFrontSet_iff

/-- Bridge identifying $\mathcal{Y}_N$ with $z(\mathcal{X}_E)$ (`sections/intro.tex:L12`:
$\mathcal{Y}_N = z(\mathcal{X}_E)$). -/
theorem BOBLP.image_efficientSet_eq_nondominatedSet {m n : ℕ} (P : BOBLP m n) :
    P.obj '' P.efficientSet = P.nondominatedSet := by
  change P.obj '' Multiobjective.paretoSet P.feasibleSet P.obj =
    Multiobjective.paretoFrontSet (P.obj '' P.feasibleSet)
  rw [← Multiobjective.paretoFront_eq_paretoFrontSet]
  rfl

/-- Exact fiber characterization: a feasible solution $x \in \mathcal{X}$ belongs to
$\mathcal{X}_E$ if and only if its image $z(x)$ belongs to $\mathcal{Y}_N$. -/
theorem BOBLP.mem_efficientSet_iff_mem_nondominatedSet {m n : ℕ} {P : BOBLP m n}
    {x : Fin n → ℝ} (hx : x ∈ P.feasibleSet) :
    x ∈ P.efficientSet ↔ P.obj x ∈ P.nondominatedSet := by
  simp only [BOBLP.mem_efficientSet_iff, BOBLP.mem_nondominatedSet_iff, BOBLP.mem_imageSet_iff]
  constructor
  · intro h
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    exact h.2 x' hx'
  · intro h
    refine ⟨hx, fun x' hx' ↦ h.2 (P.obj x') ⟨x', hx', rfl⟩⟩

/-- Finiteness of the non-dominated set $\mathcal{Y}_N$. -/
theorem BOBLP.finite_nondominatedSet {m n : ℕ} (P : BOBLP m n) : P.nondominatedSet.Finite :=
  P.finite_imageSet.subset (Multiobjective.paretoFrontSet_subset P.imageSet)

/-- Domination property for `BOBLP`: every feasible solution $x \in \mathcal{X}$ is weakly
dominated in criteria space by at least one efficient solution $x^* \in \mathcal{X}_E$. -/
theorem BOBLP.exists_efficient_le {m n : ℕ} (P : BOBLP m n) {x : Fin n → ℝ}
    (hx : x ∈ P.feasibleSet) :
    ∃ xStar ∈ P.efficientSet, P.obj xStar ≤ P.obj x := by
  have hdom : Multiobjective.HasDominationProperty P.feasibleSet P.obj :=
    Multiobjective.hasDominationProperty_of_finite P.finite_feasibleSet
  obtain ⟨y', hy', hle⟩ := hdom.exists_le ⟨x, hx, rfl⟩
  obtain ⟨xStar, hxStar, rfl⟩ := hy'
  exact ⟨xStar, hxStar, hle⟩

/-! ### 3. Integrality Relaxation (`BOLP`) and Polyhedral Structure -/

/-- The continuous integrality relaxation feasible set (`BOLP`, `sections/BOBB.tex:L22`):
$\widetilde{\mathcal{X}} = \{x \in [0, 1]^n : A x \le b\}$. -/
def BOBLP.relaxedSet {m n : ℕ} (P : BOBLP m n) : Set (Fin n → ℝ) :=
  {x | Optimization.IsUnitIntervalVec x ∧ P.A *ᵥ x ≤ P.b}

/-- Membership characterization for `BOBLP.relaxedSet`. -/
@[simp]
theorem BOBLP.mem_relaxedSet_iff {m n : ℕ} {P : BOBLP m n} {x : Fin n → ℝ} :
    x ∈ P.relaxedSet ↔ Optimization.IsUnitIntervalVec x ∧ P.A *ᵥ x ≤ P.b :=
  Iff.rfl

/-- Equivalent coordinate-interval characterization of `BOBLP.relaxedSet`:
$x \in \mathrm{Set.Icc}\, 0\, 1$ and $A x \le b$. -/
theorem BOBLP.relaxedSet_eq_Icc_inter_halfspace {m n : ℕ} (P : BOBLP m n) :
    P.relaxedSet = Set.Icc (0 : Fin n → ℝ) 1 ∩ P.A.halfspacePolyhedron P.b := by
  ext x
  simp only [BOBLP.mem_relaxedSet_iff, Optimization.isUnitIntervalVec_iff, Set.mem_inter_iff,
    Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, Matrix.mem_halfspacePolyhedron_iff]
  exact and_congr_left' ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩

/-- Combined constraint matrix stacking $A$, $-I_n$ ($x \ge 0$), and $I_n$ ($x \le 1$) so that
$\widetilde{\mathcal{X}}$ is explicitly a `Matrix.halfspacePolyhedron`. -/
def BOBLP.relaxedMatrix {m n : ℕ} (P : BOBLP m n) :
    Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    match r with
    | Sum.inl i => P.A i j
    | Sum.inr (Sum.inl k) => if k = j then -1 else 0
    | Sum.inr (Sum.inr k) => if k = j then 1 else 0

/-- Combined right-hand side vector for `BOBLP.relaxedMatrix`. -/
def BOBLP.relaxedRhs {m n : ℕ} (P : BOBLP m n) : Fin m ⊕ (Fin n ⊕ Fin n) → ℝ :=
  fun r ↦
    match r with
    | Sum.inl i => P.b i
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => 1

/-- Explicit H-polyhedron identity $\widetilde{\mathcal{X}} =
\mathrm{relaxedMatrix}(P).\mathrm{halfspacePolyhedron}(\mathrm{relaxedRhs}(P))$. -/
theorem BOBLP.relaxedSet_eq_halfspacePolyhedron {m n : ℕ} (P : BOBLP m n) :
    P.relaxedSet = P.relaxedMatrix.halfspacePolyhedron P.relaxedRhs := by
  ext x
  rw [BOBLP.mem_relaxedSet_iff, Optimization.isUnitIntervalVec_iff,
    Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def]
  constructor
  · rintro ⟨hunit, hAx⟩ r
    rcases r with i | (k | k)
    · exact hAx i
    · have hk0 : 0 ≤ x k := (hunit k).1
      simp only [BOBLP.relaxedMatrix, BOBLP.relaxedRhs, Matrix.mulVec, dotProduct,
        Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
         ↓reduceIte]
      linarith
    · have hk1 : x k ≤ 1 := (hunit k).2
      simp only [BOBLP.relaxedMatrix, BOBLP.relaxedRhs, Matrix.mulVec, dotProduct,
        Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      exact hk1
  · intro hr
    refine ⟨fun k ↦ ⟨?_, ?_⟩, fun i ↦ hr (Sum.inl i)⟩
    · have hneg := hr (Sum.inr (Sum.inl k))
      simp only [BOBLP.relaxedMatrix, BOBLP.relaxedRhs, Matrix.mulVec, dotProduct,
        Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hneg
      linarith
    · have hpos := hr (Sum.inr (Sum.inr k))
      simp only [BOBLP.relaxedMatrix, BOBLP.relaxedRhs, Matrix.mulVec, dotProduct,
        Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hpos
      exact hpos

/-- Convexity of the `BOLP` relaxation feasible set $\widetilde{\mathcal{X}}$. -/
theorem BOBLP.convex_relaxedSet {m n : ℕ} (P : BOBLP m n) : Convex ℝ P.relaxedSet := by
  rw [P.relaxedSet_eq_halfspacePolyhedron]
  exact P.relaxedMatrix.convex_halfspacePolyhedron P.relaxedRhs

/-- Compactness of the `BOLP` relaxation feasible set
$\widetilde{\mathcal{X}} \subseteq [0, 1]^n$. -/
theorem BOBLP.isCompact_relaxedSet {m n : ℕ} (P : BOBLP m n) : IsCompact P.relaxedSet := by
  rw [P.relaxedSet_eq_Icc_inter_halfspace]
  exact isCompact_Icc.inter_right (P.A.isClosed_halfspacePolyhedron P.b)

/-- Inclusion $\mathcal{X} \subseteq \widetilde{\mathcal{X}}$ of binary feasible points in the
continuous relaxation. -/
theorem BOBLP.feasibleSet_subset_relaxedSet {m n : ℕ} (P : BOBLP m n) :
    P.feasibleSet ⊆ P.relaxedSet :=
  fun _ hx ↦ ⟨hx.1.isUnitIntervalVec, hx.2⟩

/-- Convex-hull inclusion $\mathrm{conv}(\mathcal{X}) \subseteq \widetilde{\mathcal{X}}$. -/
theorem BOBLP.convexHull_feasibleSet_subset_relaxedSet {m n : ℕ} (P : BOBLP m n) :
    convexHull ℝ P.feasibleSet ⊆ P.relaxedSet :=
  convexHull_min P.feasibleSet_subset_relaxedSet P.convex_relaxedSet

/-- Closedness of the integer hull $\mathrm{conv}(\mathcal{X})$ in $\mathbb{R}^n$. -/
theorem BOBLP.isClosed_convexHull_feasibleSet {m n : ℕ} (P : BOBLP m n) :
    IsClosed (convexHull ℝ P.feasibleSet) := by
  obtain ⟨r, M, d, hMd⟩ :=
    Optimization.exists_halfspacePolyhedron_of_conv_add_cone P.feasibleFinset ∅
  have hzero : (PointedCone.hull ℝ ((∅ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :
      Set (Fin n → ℝ)) = {0} := by
    simp
  have heq : convexHull ℝ P.feasibleSet = M.halfspacePolyhedron d := by
    have hcoe : (P.feasibleFinset : Set (Fin n → ℝ)) = P.feasibleSet := by
      ext x
      exact P.mem_feasibleFinset_iff
    simpa [hcoe, hzero] using hMd
  rw [heq]
  exact M.isClosed_halfspacePolyhedron d

/-- Compactness of the integer hull $\mathrm{conv}(\mathcal{X})$ in $\mathbb{R}^n$. -/
theorem BOBLP.isCompact_convexHull_feasibleSet {m n : ℕ} (P : BOBLP m n) :
    IsCompact (convexHull ℝ P.feasibleSet) :=
  P.isCompact_relaxedSet.of_isClosed_subset
    P.isClosed_convexHull_feasibleSet P.convexHull_feasibleSet_subset_relaxedSet

/-- The relaxed criteria-space polyhedron $\widetilde{\mathcal{Y}} = z(\widetilde{\mathcal{X}})$
(`sections/BOBB.tex:L22`). -/
def BOBLP.relaxedImageSet {m n : ℕ} (P : BOBLP m n) : Set (Fin 2 → ℝ) :=
  P.obj '' P.relaxedSet

/-- Convexity of $\widetilde{\mathcal{Y}} = z(\widetilde{\mathcal{X}})$. -/
theorem BOBLP.convex_relaxedImageSet {m n : ℕ} (P : BOBLP m n) : Convex ℝ P.relaxedImageSet :=
  P.convex_relaxedSet.linear_image P.objLinearMap

/-- Compactness of $\widetilde{\mathcal{Y}} = z(\widetilde{\mathcal{X}})$. -/
theorem BOBLP.isCompact_relaxedImageSet {m n : ℕ} (P : BOBLP m n) :
    IsCompact P.relaxedImageSet :=
  P.isCompact_relaxedSet.image P.continuous_obj

/-- Polyhedrality of $\widetilde{\mathcal{Y}} = z(\widetilde{\mathcal{X}})$
(`sections/BOBB.tex:L22`). -/
theorem BOBLP.exists_halfspacePolyhedron_relaxedImageSet {m n : ℕ} (P : BOBLP m n) :
    ∃ (r : ℕ) (M : Matrix (Fin r) (Fin 2) ℝ) (d : Fin r → ℝ),
      P.relaxedImageSet = M.halfspacePolyhedron d := by
  change ∃ (r : ℕ) (M : Matrix (Fin r) (Fin 2) ℝ) (d : Fin r → ℝ),
    P.objLinearMap '' P.relaxedSet = M.halfspacePolyhedron d
  rw [P.relaxedSet_eq_halfspacePolyhedron]
  exact Optimization.exists_halfspacePolyhedron_image_linearMap
    P.relaxedMatrix P.relaxedRhs P.objLinearMap

/-- Linear projection commutes with `convexHull`:
$z(\mathrm{conv}(\mathcal{X})) = \mathrm{conv}(\mathcal{Y})$. -/
theorem BOBLP.image_convexHull_feasibleSet {m n : ℕ} (P : BOBLP m n) :
    P.obj '' convexHull ℝ P.feasibleSet = convexHull ℝ P.imageSet :=
  LinearMap.image_convexHull P.objLinearMap P.feasibleSet

/-- Inclusion $\mathrm{conv}(\mathcal{Y}) \subseteq \widetilde{\mathcal{Y}}$. -/
theorem BOBLP.convexHull_imageSet_subset_relaxedImageSet {m n : ℕ} (P : BOBLP m n) :
    convexHull ℝ P.imageSet ⊆ P.relaxedImageSet := by
  rw [← P.image_convexHull_feasibleSet]
  exact Set.image_mono P.convexHull_feasibleSet_subset_relaxedSet

/-- Compactness of $\mathrm{conv}(\mathcal{Y})$ in $\mathbb{R}^2$. -/
theorem BOBLP.isCompact_convexHull_imageSet {m n : ℕ} (P : BOBLP m n) :
    IsCompact (convexHull ℝ P.imageSet) := by
  rw [← P.image_convexHull_feasibleSet]
  exact P.isCompact_convexHull_feasibleSet.image P.continuous_obj

/-- Closedness of $\mathrm{conv}(\mathcal{Y})$ in $\mathbb{R}^2$. -/
theorem BOBLP.isClosed_convexHull_imageSet {m n : ℕ} (P : BOBLP m n) :
    IsClosed (convexHull ℝ P.imageSet) :=
  P.isCompact_convexHull_imageSet.isClosed

/-- The relaxed non-dominated boundary $\widetilde{\mathcal{Y}}_N =
\mathrm{paretoFrontSet}(\widetilde{\mathcal{Y}})$ (`sections/BOBB.tex:L22`). -/
def BOBLP.relaxedNondominatedSet {m n : ℕ} (P : BOBLP m n) : Set (Fin 2 → ℝ) :=
  Multiobjective.paretoFrontSet P.relaxedImageSet

/-- Scalarized objective $\lambda^T z(x) = \sum_{k=1}^2 \lambda_k z_k(x)$ for
$\widetilde{P}(\lambda)$ and $P(\lambda)$ (`sections/BOBB.tex:L22`, `sections/BOBC.tex:L415`). -/
def BOBLP.scalarObj {m n : ℕ} (P : BOBLP m n) (lam : Fin 2 → ℝ) (x : Fin n → ℝ) : ℝ :=
  Multiobjective.weightedObj lam P.obj x

/-- Explicit inner-product expansion $\lambda^T z(x) = \lambda_0 z_0(x) + \lambda_1 z_1(x)$. -/
theorem BOBLP.scalarObj_eq_dotProduct {m n : ℕ} (P : BOBLP m n) (lam : Fin 2 → ℝ)
    (x : Fin n → ℝ) :
    P.scalarObj lam x = lam ⬝ᵥ P.obj x := by
  simp [BOBLP.scalarObj, Multiobjective.weightedObj_apply, dotProduct]

/-! ### 4. Upper Images, Dominant Boundaries, and Valid Bound Sets -/

/-- Nonnegative orthant $\mathbb{R}^2_{\ge 0} = \{d \in \mathbb{R}^2 \mid 0 \le d\}$. -/
def nonnegOrthant2 : Set (Fin 2 → ℝ) :=
  {d : Fin 2 → ℝ | 0 ≤ d}

/-- Membership in `nonnegOrthant2` means $0 \le d$. -/
@[simp]
theorem mem_nonnegOrthant2_iff {d : Fin 2 → ℝ} :
    d ∈ nonnegOrthant2 ↔ 0 ≤ d :=
  Iff.rfl

/-- The upper image (Edgeworth–Pareto hull) $S + \mathbb{R}^2_{\ge 0}$ of a criteria-space set
$S \subseteq \mathbb{R}^2$ (`main.tex:L64`, `sections/BOBB.tex:L62`, `sections/BOBC.tex:L9`). -/
def upperImage (S : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  S + nonnegOrthant2

/-- Pointwise characterization: $y \in \mathrm{upperImage}(S)$ iff $\exists s \in S,\; s \le y$. -/
theorem mem_upperImage_iff {S : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ} :
    y ∈ upperImage S ↔ ∃ s ∈ S, s ≤ y := by
  constructor
  · rintro ⟨s, hs, d, hd, rfl⟩
    exact ⟨s, hs, le_add_of_nonneg_right hd⟩
  · rintro ⟨s, hs, hle⟩
    exact ⟨s, hs, y - s, sub_nonneg.mpr hle, add_sub_cancel s y⟩

/-- Inclusion $S \subseteq \mathrm{upperImage}(S)$. -/
theorem subset_upperImage (S : Set (Fin 2 → ℝ)) : S ⊆ upperImage S :=
  fun y hy ↦ mem_upperImage_iff.mpr ⟨y, hy, le_rfl⟩

/-- Monotonicity of `upperImage` under set inclusion. -/
theorem upperImage_mono {S₁ S₂ : Set (Fin 2 → ℝ)} (h : S₁ ⊆ S₂) :
    upperImage S₁ ⊆ upperImage S₂ := by
  intro y hy
  obtain ⟨s, hs, hle⟩ := mem_upperImage_iff.mp hy
  exact mem_upperImage_iff.mpr ⟨s, h hs, hle⟩

/-- Upward closure of `upperImage S` with respect to componentwise `≤`. -/
theorem mem_upperImage_of_le {S : Set (Fin 2 → ℝ)} {y y' : Fin 2 → ℝ}
    (hy : y ∈ upperImage S) (hle : y ≤ y') :
    y' ∈ upperImage S := by
  obtain ⟨s, hs, hs_le⟩ := mem_upperImage_iff.mp hy
  exact mem_upperImage_iff.mpr ⟨s, hs, hs_le.trans hle⟩

/-- Idempotence $\mathrm{upperImage}(\mathrm{upperImage}(S)) = \mathrm{upperImage}(S)$. -/
@[simp]
theorem upperImage_upperImage (S : Set (Fin 2 → ℝ)) :
    upperImage (upperImage S) = upperImage S := by
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨u, hu, hle⟩ := mem_upperImage_iff.mp hy
    exact mem_upperImage_of_le hu hle
  · exact subset_upperImage (upperImage S)

/-- Convexity of `upperImage S` whenever `S` is convex. -/
theorem convex_upperImage {S : Set (Fin 2 → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ (upperImage S) := by
  have horth : Convex ℝ nonnegOrthant2 := by
    intro d₁ hd₁ d₂ hd₂ a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hd₁ i)) (mul_nonneg hb (hd₂ i))
  exact hS.add horth

/-- The dominant boundary $\mathrm{Dom}(S) = (S + \mathbb{R}^2_{\ge 0})_N$
(`sections/BOBC.tex:L9`). -/
def dominantBoundary (S : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  Multiobjective.paretoFrontSet (upperImage S)

/-- For any compact set $S \subseteq \mathbb{R}^2$, its Pareto front equals the dominant boundary
$\mathrm{Dom}(S) = (S + \mathbb{R}^2_{\ge 0})_N$. -/
theorem dominantBoundary_eq_paretoFrontSet (S : Set (Fin 2 → ℝ)) :
    dominantBoundary S = Multiobjective.paretoFrontSet S := by
  ext y
  simp only [dominantBoundary, Multiobjective.mem_paretoFrontSet_iff, mem_upperImage_iff]
  constructor
  · rintro ⟨⟨s, hs, hsy⟩, hnot⟩
    have heq : s = y := by
      by_contra hne
      exact hnot s ⟨s, hs, le_rfl⟩ (lt_of_le_of_ne hsy hne)
    subst heq
    exact ⟨hs, fun y' hy' hlt ↦ hnot y' ⟨y', hy', le_rfl⟩ hlt⟩
  · rintro ⟨hy, hnot⟩
    refine ⟨⟨y, hy, le_rfl⟩, ?_⟩
    rintro y' ⟨s, hs, hsy'⟩ hlt
    exact hnot s hs (lt_of_le_of_lt hsy' hlt)

/-- `L` is a valid lower bound set (`LBS`) for target objective set `Y` (`\cite{ehrgott2007bound}`,
`sections/BOBB.tex:L22`, `L62`) if $Y \subseteq L + \mathbb{R}^2_{\ge 0}$, equivalently
`Multiobjective.UpperSetlessLe L Y`. -/
def IsValidLowerBoundSet (Y L : Set (Fin 2 → ℝ)) : Prop :=
  Y ⊆ upperImage L

/-- Definitional characterization of `IsValidLowerBoundSet`. -/
theorem isValidLowerBoundSet_iff {Y L : Set (Fin 2 → ℝ)} :
    IsValidLowerBoundSet Y L ↔ Y ⊆ upperImage L :=
  Iff.rfl

/-- Equivalence between `IsValidLowerBoundSet Y L` and `Multiobjective.UpperSetlessLe L Y`. -/
theorem isValidLowerBoundSet_iff_upperSetlessLe {Y L : Set (Fin 2 → ℝ)} :
    IsValidLowerBoundSet Y L ↔ Multiobjective.UpperSetlessLe L Y := by
  simp only [IsValidLowerBoundSet, Multiobjective.upperSetlessLe_iff, Set.subset_def,
    mem_upperImage_iff]

/-- Every compact set $Y \subseteq \mathbb{R}^2$ has $\mathrm{paretoFrontSet}(Y)$ (and hence
$\mathrm{Dom}(Y)$) as a valid lower bound set, and $\mathrm{upperImage}(\mathrm{Dom}(Y)) =
\mathrm{upperImage}(Y)$. -/
theorem upperImage_dominantBoundary_eq_of_isCompact {Y : Set (Fin 2 → ℝ)} (hY : IsCompact Y) :
    upperImage (dominantBoundary Y) = upperImage Y := by
  rw [dominantBoundary_eq_paretoFrontSet]
  apply Set.Subset.antisymm
  · exact upperImage_mono (Multiobjective.paretoFrontSet_subset Y)
  · intro y hy
    obtain ⟨s, hs, hsy⟩ := mem_upperImage_iff.mp hy
    have hdom := Multiobjective.upperSetlessLe_paretoFrontSet_of_isCompact hY
    obtain ⟨p, hp, hps⟩ := hdom s hs
    exact mem_upperImage_iff.mpr ⟨p, hp, hps.trans hsy⟩

/-- Ehrgott–Gandibleux (2007) relaxation lower-bound theorem (`sections/BOBB.tex:L22`):
the non-dominated boundary $\widetilde{\mathcal{Y}}_N$ of the `BOLP` relaxation is a valid lower
bound set for $\widetilde{\mathcal{Y}}$ and hence for $\mathcal{Y}$ and $\mathcal{Y}_N$. -/
theorem BOBLP.isValidLowerBoundSet_relaxedNondominatedSet {m n : ℕ} (P : BOBLP m n) :
    IsValidLowerBoundSet P.relaxedImageSet P.relaxedNondominatedSet ∧
      IsValidLowerBoundSet P.imageSet P.relaxedNondominatedSet ∧
      IsValidLowerBoundSet P.nondominatedSet P.relaxedNondominatedSet := by
  have hrel : IsValidLowerBoundSet P.relaxedImageSet P.relaxedNondominatedSet := by
    rw [isValidLowerBoundSet_iff_upperSetlessLe]
    exact Multiobjective.upperSetlessLe_paretoFrontSet_of_isCompact P.isCompact_relaxedImageSet
  have himg : IsValidLowerBoundSet P.imageSet P.relaxedNondominatedSet :=
    (Set.image_mono P.feasibleSet_subset_relaxedSet).trans hrel
  have hnd : IsValidLowerBoundSet P.nondominatedSet P.relaxedNondominatedSet :=
    (Multiobjective.paretoFrontSet_subset P.imageSet).trans himg
  exact ⟨hrel, himg, hnd⟩

/-- `U` is a valid global upper bound set (`UBS`) for `P` (`sections/BOBB.tex:L18, L25`): every
point of `U` is a feasible objective vector in $\mathcal{Y}$ and no point of `U` strictly dominates
another. -/
def IsValidUpperBoundSet {m n : ℕ} (P : BOBLP m n) (U : Set (Fin 2 → ℝ)) : Prop :=
  U ⊆ P.imageSet ∧ ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂

/-- Any valid upper bound set `U` of `P` is automatically finite. -/
theorem IsValidUpperBoundSet.finite {m n : ℕ} {P : BOBLP m n} {U : Set (Fin 2 → ℝ)}
    (hU : IsValidUpperBoundSet P U) : U.Finite :=
  P.finite_imageSet.subset hU.1

/-- The empty set is a valid initial upper bound set (`sections/BOBB.tex:L25, L151`). -/
theorem isValidUpperBoundSet_empty {m n : ℕ} (P : BOBLP m n) :
    IsValidUpperBoundSet P (∅ : Set (Fin 2 → ℝ)) :=
  ⟨Set.empty_subset _, fun _ h ↦ False.elim h⟩

/-- The true non-dominated set $\mathcal{Y}_N$ is itself a valid upper bound set. -/
theorem BOBLP.isValidUpperBoundSet_nondominatedSet {m n : ℕ} (P : BOBLP m n) :
    IsValidUpperBoundSet P P.nondominatedSet :=
  ⟨Multiobjective.paretoFrontSet_subset P.imageSet, fun _ hu₁ _ hu₂ hlt ↦ hu₂.2 _ hu₁.1 hlt⟩

end Papers.arxiv_2410_08722
