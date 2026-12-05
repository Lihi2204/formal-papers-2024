module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Koronakos, Jose H. Dula, and
   Dimitris K. Despotis, "Competing DEA procedures: analysis, testing, and comparisons",
   arXiv:2407.15585 (2024-07-22), https://arxiv.org/abs/2407.15585. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Convex.PolyhedralFrame.Basic
public import PaperLib.Geometry.Convex.PolyhedralFrame.Separation
public import Mathlib.Order.Sum.Order

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# DEA Production Possibility Set, Frontier Classification, and Dimension Sorting

This module formalizes the mathematical model of Variable Returns to Scale (VRS) Data Envelopment
Analysis (DEA) from Sections 1–2 and the dimension-sorting preprocessor of Section 3.1/4 in
Gregory Koronakos, José H. Dulá, and Dimitris K. Despotis,
"Competing DEA procedures: analysis, testing, and comparisons" (`arXiv:2407.15585`, 2024):

1. **Translated DEA points and column-data matrices**: `DEA.translatedPoint` maps `(Xᵢ, Yᵢ)` to
   `aⁱ = (-Xᵢ, Yᵢ)` in `(m₁ ⊕ m₂) → K`, `DEA.dataMatrix` collects columns into an `m × ι` matrix,
   and `DEA.mem_freeDisposabilityHull_translated_iff` recovers VRS envelopment constraints.
2. **Frontier, Pareto efficiency, and partial-hull inheritance**: `DEA.IsParetoEfficientIn`,
   `DEA.extremePoints_freeDisposabilityHull_subset_paretoEfficient`,
   `DEA.paretoEfficient_freeDisposabilityHull_subset_frontier`,
   `DEA.freeDisposabilityHull_eq_interior_union_frontier`, and
   `DEA.interior_freeDisposabilityHull_mono`.
3. **Ali's dimension sorting preprocessor**: `DEA.dimSortPoint`, `DEA.dimSortFrame`,
   `DEA.dimSortPoint_mem`, `DEA.dimSortFrame_subset`, `DEA.dimSortFrame_subset_extremePoints`,
   `DEA.one_le_card_dimSortFrame`, `DEA.card_dimSortFrame_le`, and
   `DEA.extremePoints_freeDisposabilityHull_subset_partial`.
4. **Non-degenerate positive 5-DMU classification benchmark**: `DEA.benchmarkInputs`,
   `DEA.benchmarkOutputs`, and `DEA.benchmarkPoint` separate extreme-efficient, non-extreme
   Pareto-efficient, weakly efficient boundary, and interior inefficient DMUs, and verify
   `DEA.dimSortFrame` selects `{a⁰, a¹}`.

## Main declarations

- `DEA.translatedPoint`, `DEA.translatedPoint_def`, `DEA.translatedPoint_inl`,
  `DEA.translatedPoint_inr`, `DEA.dataMatrix`, `DEA.dataMatrix_def`, `DEA.dataMatrix_apply`,
  `DEA.dataMatrix_mulVec_apply`, `DEA.mem_freeDisposabilityHull_translated_iff`.
- `DEA.IsParetoEfficientIn`, `DEA.isParetoEfficientIn_def`, `DEA.isParetoEfficientIn_iff`,
  `DEA.IsParetoEfficientIn.mem`, `DEA.IsParetoEfficientIn.eq_of_le`,
  `DEA.extremePoints_freeDisposabilityHull_subset_paretoEfficient`,
  `DEA.freeDisposabilityHull_eq_interior_union_frontier`,
  `DEA.paretoEfficient_freeDisposabilityHull_subset_frontier`,
  `DEA.interior_freeDisposabilityHull_mono`, `DEA.frameFinset`, `DEA.frameFinset_def`,
  `DEA.mem_frameFinset_iff`, `DEA.frameFinset_subset`, `DEA.coe_frameFinset`.
- `DEA.dimSortPoint`, `DEA.dimSortFrame`, `DEA.dimSortPoint_mem`,
  `DEA.dimSortPoint_eq_of_max_of_lex`, `DEA.dimSortPoint_mem_extremePoints`,
  `DEA.dimSortFrame_empty`, `DEA.mem_dimSortFrame_iff`, `DEA.dimSortFrame_subset`,
  `DEA.dimSortFrame_subset_extremePoints`, `DEA.one_le_card_dimSortFrame`,
  `DEA.card_dimSortFrame_le`, `DEA.extremePoints_freeDisposabilityHull_subset_partial`.
- `DEA.benchmarkInputs`, `DEA.benchmarkOutputs`, `DEA.benchmarkPoint`, `DEA.benchmarkPointLex`,
  `DEA.benchmarkFinsetLex`, `DEA.benchmarkInputs_pos`, `DEA.benchmarkOutputs_pos`,
  `DEA.benchmarkPoint_zero_mem_extremePoints`, `DEA.benchmarkPoint_one_mem_extremePoints`,
  `DEA.benchmarkPoint_three_classification`, `DEA.benchmarkPoint_two_frontier_not_paretoEfficient`,
  `DEA.benchmarkPoint_four_mem_interior`, `DEA.dimSortFrame_benchmark`.

## Source correspondence

- `main.tex`: `\label{section:Introduction}` (lines 78–82, 108), and
  Section 3.1 (line 368) / Section 4 (Ali's dimension sorting preprocessor).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_15585

open Set PaperLib
open scoped Matrix

namespace DEA

/-! ### 1. Translated DEA Points, Data Matrix, and VRS Hull Membership -/

section TranslatedPoints

/-- Translates an input–output measurement `(x, y)` into the unified DEA vector `(-x, y)` indexed
by `m₁ ⊕ m₂`, so that reducing inputs or increasing outputs corresponds to increasing coordinates.
-/
def translatedPoint {m₁ m₂ K : Type*} [Neg K] (x : m₁ → K) (y : m₂ → K) : (m₁ ⊕ m₂) → K :=
  Sum.elim (-x) y

lemma translatedPoint_def {m₁ m₂ K : Type*} [Neg K] (x : m₁ → K) (y : m₂ → K) :
    translatedPoint x y = Sum.elim (-x) y :=
  rfl

@[simp, grind =]
lemma translatedPoint_inl {m₁ m₂ K : Type*} [Neg K] (x : m₁ → K) (y : m₂ → K) (k : m₁) :
    translatedPoint x y (.inl k) = -x k :=
  rfl

@[simp, grind =]
lemma translatedPoint_inr {m₁ m₂ K : Type*} [Neg K] (x : m₁ → K) (y : m₂ → K) (r : m₂) :
    translatedPoint x y (.inr r) = y r :=
  rfl

/-- Column-oriented `m × ι` data matrix `A` whose `i`-th column is the point `a i : m → K`. -/
def dataMatrix {K m ι : Type*} (a : ι → (m → K)) : Matrix m ι K :=
  Matrix.of fun k i ↦ a i k

lemma dataMatrix_def {K m ι : Type*} (a : ι → (m → K)) :
    dataMatrix a = Matrix.of fun k i ↦ a i k :=
  rfl

@[simp, grind =]
lemma dataMatrix_apply {K m ι : Type*} (a : ι → (m → K)) (k : m) (i : ι) :
    dataMatrix a k i = a i k :=
  rfl

/-- Matrix–vector product `(dataMatrix a *ᵥ lam) k` evaluates to `∑ i, lam i * a i k`. -/
lemma dataMatrix_mulVec_apply {K m ι : Type*} [Fintype ι] [CommSemiring K]
    (a : ι → (m → K)) (lam : ι → K) (k : m) :
    (dataMatrix a *ᵥ lam) k = ∑ i, lam i * a i k := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- A translated input–output point `(-x₀, y₀)` belongs to the VRS free-disposability hull of
a finite family of translated DMUs `(-X i, Y i)` if and only if there exist convex combination
weights `lam ≥ 0`, `∑ i, lam i = 1`, with `∑ i, lam i * X i ≤ x₀` and `y₀ ≤ ∑ i, lam i * Y i`. -/
theorem mem_freeDisposabilityHull_translated_iff
    {m₁ m₂ ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {x₀ : m₁ → K} {y₀ : m₂ → K} :
    translatedPoint x₀ y₀ ∈
        Convex.freeDisposabilityHull K (Set.range fun i ↦ translatedPoint (X i) (Y i)) ↔
      ∃ lam : ι → K,
        (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
          (∀ k, ∑ i, lam i * X i k ≤ x₀ k) ∧ (∀ r, y₀ r ≤ ∑ i, lam i * Y i r) := by
  rw [Convex.mem_freeDisposabilityHull_range_iff_exists_zero]
  refine exists_congr fun lam ↦ ?_
  rw [Convex.isSlackSepPrimalFeasible_iff]
  simp only [le_refl, add_zero, true_and, Sum.forall, translatedPoint_inl, translatedPoint_inr,
    mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]

end TranslatedPoints

/-! ### 2. Frontier, Pareto Efficiency, and Partial-Hull Inheritance -/

section ParetoAndFrontier

/-- A point `x` is Pareto efficient (nondominated) in `S` if `x ∈ S` and no element `y ∈ S`
satisfies `x ≤ y` with `y ≠ x`. -/
def IsParetoEfficientIn {K m : Type*} [PartialOrder K] (S : Set (m → K)) (x : m → K) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, x ≤ y → y = x

lemma isParetoEfficientIn_def {K m : Type*} [PartialOrder K] (S : Set (m → K)) (x : m → K) :
    IsParetoEfficientIn S x = (x ∈ S ∧ ∀ y ∈ S, x ≤ y → y = x) :=
  rfl

@[simp, grind =]
lemma isParetoEfficientIn_iff {K m : Type*} [PartialOrder K] {S : Set (m → K)} {x : m → K} :
    IsParetoEfficientIn S x ↔ x ∈ S ∧ ∀ y ∈ S, x ≤ y → y = x :=
  Iff.rfl

lemma IsParetoEfficientIn.mem {K m : Type*} [PartialOrder K] {S : Set (m → K)} {x : m → K}
    (h : IsParetoEfficientIn S x) : x ∈ S :=
  h.1

lemma IsParetoEfficientIn.eq_of_le {K m : Type*} [PartialOrder K] {S : Set (m → K)} {x : m → K}
    (h : IsParetoEfficientIn S x) {y : m → K} (hy : y ∈ S) (hxy : x ≤ y) : y = x :=
  h.2 y hy hxy

/-- Every extreme point of `Convex.freeDisposabilityHull K A` is Pareto efficient in that hull. -/
theorem extremePoints_freeDisposabilityHull_subset_paretoEfficient
    {K m : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Set (m → K)} {x : m → K}
    (hx : x ∈ extremePoints K (Convex.freeDisposabilityHull K A)) :
    IsParetoEfficientIn (Convex.freeDisposabilityHull K A) x := by
  refine ⟨hx.1, fun y hy hxy ↦ ?_⟩
  have hz : (2 : K) • x - y ∈ Convex.freeDisposabilityHull K A := by
    refine Convex.mem_freeDisposabilityHull_of_le hx.1 fun k ↦ ?_
    have hxk : x k ≤ y k := hxy k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hseg : x ∈ openSegment K y ((2 : K) • x - y) := by
    refine ⟨(2 : K)⁻¹, (2 : K)⁻¹, by positivity, by positivity, by norm_num, ?_⟩
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  exact hx.2 hy hz hseg

/-- A finitely generated real free-disposability hull equals the union of its topological interior
and its topological frontier. -/
theorem freeDisposabilityHull_eq_interior_union_frontier
    {m : Type*} {A : Set (m → ℝ)} (hA : A.Finite) :
    Convex.freeDisposabilityHull ℝ A =
      interior (Convex.freeDisposabilityHull ℝ A) ∪
        frontier (Convex.freeDisposabilityHull ℝ A) := by
  rw [frontier, Set.union_sdiff_cancel (interior_subset.trans subset_closure)]
  exact (Convex.isClosed_freeDisposabilityHull hA).closure_eq.symm

private lemma exists_pos_smul_ones_mem_of_mem_interior {m : Type*}
    {S : Set (m → ℝ)} {x : m → ℝ} (hx : x ∈ interior S) :
    ∃ t : ℝ, 0 < t ∧ x + t • (fun _ : m ↦ (1 : ℝ)) ∈ S := by
  rw [mem_interior_iff_mem_nhds] at hx
  let e : m → ℝ := fun _ ↦ 1
  have hlim : Filter.Tendsto (fun t : ℝ ↦ x + t • e) (nhds 0) (nhds x) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • e) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hcont.continuousAt.tendsto (x := (0 : ℝ))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually hx)
  refine ⟨δ / 2, half_pos hδ_pos, hδ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
  exact half_lt_self hδ_pos

/-- Every Pareto-efficient point of a finitely generated real free-disposability hull over a
nonempty coordinate type lies on the topological frontier of that hull. -/
theorem paretoEfficient_freeDisposabilityHull_subset_frontier
    {m : Type*} [Nonempty m] {A : Set (m → ℝ)} (hA : A.Finite) {x : m → ℝ}
    (hx : IsParetoEfficientIn (Convex.freeDisposabilityHull ℝ A) x) :
    x ∈ frontier (Convex.freeDisposabilityHull ℝ A) := by
  have hmem : x ∈ interior (Convex.freeDisposabilityHull ℝ A) ∪
      frontier (Convex.freeDisposabilityHull ℝ A) :=
    (freeDisposabilityHull_eq_interior_union_frontier hA).subset hx.mem
  refine hmem.resolve_left fun hx_int ↦ ?_
  obtain ⟨t, ht_pos, hplus⟩ := exists_pos_smul_ones_mem_of_mem_interior hx_int
  have hle : x ≤ x + t • (fun _ : m ↦ (1 : ℝ)) := fun k ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    linarith
  have heq := hx.eq_of_le hplus hle
  obtain ⟨k₀⟩ := ‹Nonempty m›
  have hk₀ := congrFun heq k₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_eq_left] at hk₀
  exact ht_pos.ne' hk₀

/-- Any point in the interior of a partial VRS hull `freeDisposabilityHull ℝ T` remains in the
interior of the full hull `freeDisposabilityHull ℝ S` whenever `T ⊆ S`. -/
theorem interior_freeDisposabilityHull_mono
    {m : Type*} {T S : Set (m → ℝ)} (hTS : T ⊆ S) :
    interior (Convex.freeDisposabilityHull ℝ T) ⊆
      interior (Convex.freeDisposabilityHull ℝ S) :=
  interior_mono (Convex.freeDisposabilityHull_mono hTS)

/-- The finite frame `F = A ∩ extremePoints ℝ (vrs A)` of a finite dataset `A`. -/
noncomputable def frameFinset {m : Type*} (A : Finset (m → ℝ)) : Finset (m → ℝ) :=
  let _ := Classical.decPred
    (fun x ↦ x ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
  A.filter (· ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))

lemma frameFinset_def {m : Type*} (A : Finset (m → ℝ)) :
    frameFinset A =
      let _ := Classical.decPred
        (fun x ↦ x ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
      A.filter (· ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :=
  rfl

@[simp, grind =]
lemma mem_frameFinset_iff {m : Type*} {A : Finset (m → ℝ)} {x : m → ℝ} :
    x ∈ frameFinset A ↔
      x ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) := by
  classical
  simp only [frameFinset, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun hx ↦ Finset.mem_coe.mp (Convex.extremePoints_freeDisposabilityHull_subset _ hx)

/-- Every element of `frameFinset A` belongs to `A`. -/
lemma frameFinset_subset {m : Type*} (A : Finset (m → ℝ)) : frameFinset A ⊆ A :=
  fun _ hx ↦ Finset.mem_coe.mp
    (Convex.extremePoints_freeDisposabilityHull_subset _ (mem_frameFinset_iff.mp hx))

/-- Coercion of `frameFinset A` equals `extremePoints ℝ (Convex.freeDisposabilityHull ℝ A)`. -/
lemma coe_frameFinset {m : Type*} (A : Finset (m → ℝ)) :
    (frameFinset A : Set (m → ℝ)) =
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) := by
  ext x
  exact mem_frameFinset_iff

end ParetoAndFrontier

/-! ### 3. Ali's Dimension Sorting Preprocessor -/

section DimensionSorting

/-- Ali's dimension-sorting selector for coordinate `k₀`: picks the lexicographically largest point
among all points in `A` maximizing coordinate `k₀`. -/
noncomputable def dimSortPoint {m : Type*} [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) (hA : A.Nonempty) (k₀ : m) : m → ℝ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  let T : Finset (m → ℝ) := A.filter (fun x ↦ x k₀ = A.sup' hA (· k₀))
  have hT : T.Nonempty := by
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hA (· k₀)
    exact ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀_eq.symm⟩⟩
  ofLex (T.sup' hT toLex)

private lemma dimSortPoint_mem_and_coord {m : Type*} [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) (hA : A.Nonempty) (k₀ : m) :
    dimSortPoint A hA k₀ ∈ A ∧ dimSortPoint A hA k₀ k₀ = A.sup' hA (· k₀) := by
  classical
  dsimp only [dimSortPoint]
  let T : Finset (m → ℝ) := A.filter (fun x ↦ x k₀ = A.sup' hA (· k₀))
  have hT : T.Nonempty := by
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hA (· k₀)
    exact ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀_eq.symm⟩⟩
  obtain ⟨y, hyT, hy_eq⟩ := Finset.exists_mem_eq_sup' hT toLex
  have hy_val : ofLex (T.sup' hT toLex) = y := by
    simpa only [ofLex_toLex] using congrArg ofLex hy_eq
  change ofLex (T.sup' hT toLex) ∈ A ∧ ofLex (T.sup' hT toLex) k₀ = A.sup' hA (· k₀)
  rw [hy_val]
  exact Finset.mem_filter.mp hyT

/-- Every point selected by `dimSortPoint` belongs to the dataset `A`. -/
theorem dimSortPoint_mem {m : Type*} [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) (hA : A.Nonempty) (k₀ : m) :
    dimSortPoint A hA k₀ ∈ A :=
  (dimSortPoint_mem_and_coord A hA k₀).1

private lemma dimSortPoint_coord_eq_sup' {m : Type*} [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) (hA : A.Nonempty) (k₀ : m) :
    dimSortPoint A hA k₀ k₀ = A.sup' hA (· k₀) :=
  (dimSortPoint_mem_and_coord A hA k₀).2

private lemma toLex_le_dimSortPoint {m : Type*} [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) (hA : A.Nonempty) (k₀ : m) {y : m → ℝ}
    (hyA : y ∈ A) (hy_eq : y k₀ = dimSortPoint A hA k₀ k₀) :
    toLex y ≤ toLex (dimSortPoint A hA k₀) := by
  classical
  have hy_sup : y k₀ = A.sup' hA (· k₀) := hy_eq.trans (dimSortPoint_coord_eq_sup' A hA k₀)
  dsimp only [dimSortPoint]
  let T : Finset (m → ℝ) := A.filter (fun x ↦ x k₀ = A.sup' hA (· k₀))
  have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hyA, hy_sup⟩
  change toLex y ≤ toLex (ofLex (T.sup' _ toLex))
  rw [toLex_ofLex]
  exact Finset.le_sup' (f := toLex) hyT

/-- Uniquely identifies `dimSortPoint A hA k₀` as the lexicographically largest maximizer of
coordinate `k₀` in `A`. -/
theorem dimSortPoint_eq_of_max_of_lex {m : Type*} [LinearOrder m] [WellFoundedLT m]
    {A : Finset (m → ℝ)} (hA : A.Nonempty) {k₀ : m} {x : m → ℝ}
    (hxA : x ∈ A) (hmax : ∀ y ∈ A, y k₀ ≤ x k₀)
    (hlex : ∀ y ∈ A, y k₀ = x k₀ → toLex y ≤ toLex x) :
    dimSortPoint A hA k₀ = x := by
  have hdA : dimSortPoint A hA k₀ ∈ A := dimSortPoint_mem A hA k₀
  have h1 : dimSortPoint A hA k₀ k₀ ≤ x k₀ := hmax _ hdA
  have h2 : x k₀ ≤ dimSortPoint A hA k₀ k₀ :=
    (Finset.le_sup' (fun z : m → ℝ ↦ z k₀) hxA).trans_eq (dimSortPoint_coord_eq_sup' A hA k₀).symm
  have h_eq : dimSortPoint A hA k₀ k₀ = x k₀ := le_antisymm h1 h2
  have hlex₁ : toLex (dimSortPoint A hA k₀) ≤ toLex x := hlex _ hdA h_eq
  have hlex₂ : toLex x ≤ toLex (dimSortPoint A hA k₀) :=
    toLex_le_dimSortPoint A hA k₀ hxA h_eq.symm
  exact toLex.injective (le_antisymm hlex₁ hlex₂)

/-- Every point selected by `dimSortPoint` is an extreme point of `freeDisposabilityHull ℝ A`. -/
theorem dimSortPoint_mem_extremePoints {m : Type*} [Finite m] [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) (hA : A.Nonempty) (k₀ : m) :
    dimSortPoint A hA k₀ ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) := by
  refine Convex.coordLexMax_mem_extremePoints_freeDisposabilityHull A.finite_toSet k₀
    (dimSortPoint_mem A hA k₀) ?_ ?_
  · intro y hyA
    exact (Finset.le_sup' (fun z : m → ℝ ↦ z k₀) hyA).trans_eq
      (dimSortPoint_coord_eq_sup' A hA k₀).symm
  · intro y hyA hy_eq
    exact toLex_le_dimSortPoint A hA k₀ hyA hy_eq

/-- Ali's dimension-sorting preprocessor frame: empty if `A` is empty, otherwise the set of
coordinatewise lexicographic maximizers `dimSortPoint A hA k₀` over all `k₀ : m`. -/
noncomputable def dimSortFrame {m : Type*} [Fintype m] [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) : Finset (m → ℝ) :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  if hA : A.Nonempty then Finset.univ.image (dimSortPoint A hA) else ∅

@[simp]
lemma dimSortFrame_empty {m : Type*} [Fintype m] [LinearOrder m] [WellFoundedLT m] :
    dimSortFrame (∅ : Finset (m → ℝ)) = ∅ := by
  simp [dimSortFrame]

lemma mem_dimSortFrame_iff {m : Type*} [Fintype m] [LinearOrder m] [WellFoundedLT m]
    {A : Finset (m → ℝ)} {x : m → ℝ} :
    x ∈ dimSortFrame A ↔ ∃ (hA : A.Nonempty) (k₀ : m), dimSortPoint A hA k₀ = x := by
  classical
  by_cases hA : A.Nonempty
  · simp [dimSortFrame, hA]
  · simp [dimSortFrame, hA]

/-- The dimension-sorting frame is a subset of the original dataset `A`. -/
theorem dimSortFrame_subset {m : Type*} [Fintype m] [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) :
    dimSortFrame A ⊆ A := by
  intro x hx
  obtain ⟨hA, k₀, rfl⟩ := mem_dimSortFrame_iff.mp hx
  exact dimSortPoint_mem A hA k₀

/-- Every point identified by Ali's dimension-sorting preprocessor is an extreme point of the
full VRS hull `freeDisposabilityHull ℝ A`. -/
theorem dimSortFrame_subset_extremePoints {m : Type*} [Fintype m] [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) :
    (dimSortFrame A : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) := by
  intro x hx
  obtain ⟨hA, k₀, rfl⟩ := mem_dimSortFrame_iff.mp (Finset.mem_coe.mp hx)
  exact dimSortPoint_mem_extremePoints A hA k₀

/-- For a nonempty dataset `A` in nonempty coordinate dimension `m`, dimension sorting identifies
at least one extreme point (`1 ≤ m̂`). -/
theorem one_le_card_dimSortFrame {m : Type*} [Fintype m] [LinearOrder m] [WellFoundedLT m]
    {A : Finset (m → ℝ)} (hA : A.Nonempty) (hm : Nonempty m) :
    1 ≤ (dimSortFrame A).card := by
  obtain ⟨k₀⟩ := hm
  exact Finset.card_pos.mpr ⟨dimSortPoint A hA k₀, mem_dimSortFrame_iff.mpr ⟨hA, k₀, rfl⟩⟩

/-- Dimension sorting identifies at most `|m|` points (`m̂ ≤ m`). -/
theorem card_dimSortFrame_le {m : Type*} [Fintype m] [LinearOrder m] [WellFoundedLT m]
    (A : Finset (m → ℝ)) :
    (dimSortFrame A).card ≤ Fintype.card m := by
  classical
  by_cases hA : A.Nonempty
  · simp only [dimSortFrame, hA, ↓reduceDIte]
    exact Finset.card_image_le.trans_eq Finset.card_univ
  · simp only [dimSortFrame, hA, ↓reduceDIte, Finset.card_empty]
    exact Nat.zero_le _

/-- Extreme points `F₀` of the full VRS hull that are contained in a partial subset `A_S ⊆ A`
remain extreme points of the partial hull `freeDisposabilityHull ℝ A_S` and lie on its
topological frontier. -/
theorem extremePoints_freeDisposabilityHull_subset_partial
    {m : Type*} [Nonempty m] {F₀ A_S A : Finset (m → ℝ)}
    (hF₀ : F₀ ⊆ A_S) (hA_S : A_S ⊆ A)
    (hExt : (F₀ : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    (F₀ : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ))) ∧
    (F₀ : Set (m → ℝ)) ⊆ frontier (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ))) := by
  have hpart : (F₀ : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ))) := fun x hx ↦
    Convex.extremePoints_freeDisposabilityHull_subset_of_subset (Finset.coe_subset.mpr hA_S)
      (Finset.mem_coe.mpr (hF₀ (Finset.mem_coe.mp hx))) (hExt hx)
  exact ⟨hpart,
    hpart.trans (Convex.extremePoints_freeDisposabilityHull_subset_frontier A_S.finite_toSet)⟩

end DimensionSorting

/-! ### 4. Non-Degenerate Positive 5-DMU Classification Benchmark -/

section BenchmarkWitness

/-- Positive single-input data `X : Fin 5 → (Fin 1 → ℝ)` for the 5-DMU benchmark:
`X₀ = 1`, `X₁ = 2`, `X₂ = 3`, `X₃ = 1.5`, `X₄ = 2`. -/
noncomputable def benchmarkInputs : Fin 5 → (Fin 1 → ℝ)
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 2
  | 2 => fun _ ↦ 3
  | 3 => fun _ ↦ (3 / 2 : ℝ)
  | 4 => fun _ ↦ 2

/-- Positive single-output data `Y : Fin 5 → (Fin 1 → ℝ)` for the 5-DMU benchmark:
`Y₀ = 1`, `Y₁ = 3`, `Y₂ = 3`, `Y₃ = 2`, `Y₄ = 2`. -/
def benchmarkOutputs : Fin 5 → (Fin 1 → ℝ)
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 3
  | 2 => fun _ ↦ 3
  | 3 => fun _ ↦ 2
  | 4 => fun _ ↦ 2

/-- Translated 2-dimensional DEA data points `aⁱ = (-Xᵢ, Yᵢ)` in `Fin 1 ⊕ Fin 1 → ℝ`. -/
noncomputable def benchmarkPoint (i : Fin 5) : Fin 1 ⊕ Fin 1 → ℝ :=
  translatedPoint (benchmarkInputs i) (benchmarkOutputs i)

/-- The 5-DMU benchmark points indexed over the ordered coordinate sum `Fin 1 ⊕ₗ Fin 1` for
dimension sorting. -/
noncomputable def benchmarkPointLex (i : Fin 5) : Fin 1 ⊕ₗ Fin 1 → ℝ :=
  fun k ↦ benchmarkPoint i (ofLex k)

/-- The finite set of the 5 translated benchmark points over `Fin 1 ⊕ₗ Fin 1`. -/
noncomputable def benchmarkFinsetLex : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  Finset.univ.image benchmarkPointLex

/-- All inputs of the 5-DMU benchmark are strictly positive. -/
theorem benchmarkInputs_pos (i : Fin 5) (k : Fin 1) : 0 < benchmarkInputs i k := by
  fin_cases i <;> norm_num [benchmarkInputs]

/-- All outputs of the 5-DMU benchmark are strictly positive. -/
theorem benchmarkOutputs_pos (i : Fin 5) (r : Fin 1) : 0 < benchmarkOutputs i r := by
  fin_cases i <;> norm_num [benchmarkOutputs]

private lemma benchmark_halfspace_two_add (z : Fin 1 ⊕ Fin 1 → ℝ)
    (hz : z ∈ Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) :
    2 * z (.inl 0) + z (.inr 0) ≤ -1 := by
  obtain ⟨y, hy, hzy⟩ := Convex.mem_freeDisposabilityHull_iff.mp hz
  let f : (Fin 1 ⊕ Fin 1 → ℝ) →ₗ[ℝ] ℝ :=
    (2 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ) (.inl 0) +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ) (.inr 0)
  have hconv : convexHull ℝ (Set.range benchmarkPoint) ⊆ {u | f u ≤ -1} := by
    refine convexHull_min ?_ ((convex_Iic (-1 : ℝ)).linear_preimage f)
    rintro w ⟨i, rfl⟩
    change f (benchmarkPoint i) ≤ -1
    fin_cases i <;>
      norm_num [f, benchmarkPoint, benchmarkInputs, benchmarkOutputs]
  have hy_le : 2 * y (.inl 0) + y (.inr 0) ≤ -1 := by
    simpa [f] using hconv hy
  have hz0 : z (.inl 0) ≤ y (.inl 0) := hzy (.inl 0)
  have hz1 : z (.inr 0) ≤ y (.inr 0) := hzy (.inr 0)
  linarith

private lemma benchmark_halfspace_inr (z : Fin 1 ⊕ Fin 1 → ℝ)
    (hz : z ∈ Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) :
    z (.inr 0) ≤ 3 := by
  obtain ⟨y, hy, hzy⟩ := Convex.mem_freeDisposabilityHull_iff.mp hz
  have hconv : convexHull ℝ (Set.range benchmarkPoint) ⊆
      {u : Fin 1 ⊕ Fin 1 → ℝ | u (.inr 0) ≤ 3} := by
    refine convexHull_min ?_
      ((convex_Iic (3 : ℝ)).linear_preimage
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ) (.inr 0)))
    rintro w ⟨i, rfl⟩
    fin_cases i <;> norm_num [benchmarkPoint, benchmarkOutputs]
  exact (hzy (.inr 0)).trans (hconv hy)

/-- DMU 0 (`(-1, 1)`) is an extreme point of the 5-DMU VRS hull. -/
theorem benchmarkPoint_zero_mem_extremePoints :
    benchmarkPoint 0 ∈
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) := by
  rw [Convex.mem_extremePoints_freeDisposabilityHull_iff]
  refine ⟨Set.mem_range_self 0, fun hdom ↦ ?_⟩
  obtain ⟨y, hy, hle⟩ := Convex.mem_freeDisposabilityHull_iff.mp hdom
  have hconv : convexHull ℝ (Set.range benchmarkPoint \ {benchmarkPoint 0}) ⊆
      {u : Fin 1 ⊕ Fin 1 → ℝ | u (.inl 0) ≤ -(3 / 2 : ℝ)} := by
    refine convexHull_min ?_
      ((convex_Iic (-(3 / 2 : ℝ))).linear_preimage
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ) (.inl 0)))
    rintro w ⟨⟨i, rfl⟩, hne⟩
    fin_cases i
    · exact (hne rfl).elim
    all_goals norm_num [benchmarkPoint, benchmarkInputs]
  have hy0 : y (.inl 0) ≤ -(3 / 2 : ℝ) := hconv hy
  have h0 : (-1 : ℝ) ≤ y (.inl 0) := by
    simpa [benchmarkPoint, benchmarkInputs] using hle (.inl 0)
  linarith

/-- DMU 1 (`(-2, 3)`) is an extreme point of the 5-DMU VRS hull. -/
theorem benchmarkPoint_one_mem_extremePoints :
    benchmarkPoint 1 ∈
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) := by
  rw [Convex.mem_extremePoints_freeDisposabilityHull_iff]
  refine ⟨Set.mem_range_self 1, fun hdom ↦ ?_⟩
  obtain ⟨y, hy, hle⟩ := Convex.mem_freeDisposabilityHull_iff.mp hdom
  let f : (Fin 1 ⊕ Fin 1 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ) (.inl 0) +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ) (.inr 0)
  have hconv : convexHull ℝ (Set.range benchmarkPoint \ {benchmarkPoint 1}) ⊆
      {u | f u ≤ (1 / 2 : ℝ)} := by
    refine convexHull_min ?_ ((convex_Iic (1 / 2 : ℝ)).linear_preimage f)
    rintro w ⟨⟨i, rfl⟩, hne⟩
    by_cases hi : i = 1
    · subst hi; exact (hne rfl).elim
    · change f (benchmarkPoint i) ≤ 1 / 2
      fin_cases i <;> first
        | exact absurd rfl hi
        | norm_num [f, benchmarkPoint, benchmarkInputs, benchmarkOutputs]
  have hy_sum : y (.inl 0) + y (.inr 0) ≤ 1 / 2 := by simpa [f] using hconv hy
  have h0 : (-2 : ℝ) ≤ y (.inl 0) := by
    simpa [benchmarkPoint, benchmarkInputs] using hle (.inl 0)
  have h1 : (3 : ℝ) ≤ y (.inr 0) := by
    simpa [benchmarkPoint, benchmarkOutputs] using hle (.inr 0)
  linarith

/-- DMU 3 (`(-1.5, 2)`) is Pareto efficient and lies on the topological frontier of the 5-DMU
VRS hull, yet is not an extreme point because it is the midpoint of DMU 0 and DMU 1. -/
theorem benchmarkPoint_three_classification :
    IsParetoEfficientIn (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint))
        (benchmarkPoint 3) ∧
      benchmarkPoint 3 ∈ frontier (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) ∧
      benchmarkPoint 3 ∉
        extremePoints ℝ (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) := by
  have hpareto : IsParetoEfficientIn (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint))
      (benchmarkPoint 3) := by
    refine ⟨Convex.mem_freeDisposabilityHull_of_mem (Set.mem_range_self 3), fun z hz hle ↦ ?_⟩
    have h2z : 2 * z (.inl 0) + z (.inr 0) ≤ -1 := benchmark_halfspace_two_add z hz
    have hzinl : -(3 / 2 : ℝ) ≤ z (.inl 0) := by
      simpa [benchmarkPoint, benchmarkInputs] using hle (.inl 0)
    have hzinr : (2 : ℝ) ≤ z (.inr 0) := by
      simpa [benchmarkPoint, benchmarkOutputs] using hle (.inr 0)
    ext c
    rcases c with k | r
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      simp only [benchmarkPoint, translatedPoint_inl, benchmarkInputs]
      linarith
    · obtain rfl : r = 0 := Subsingleton.elim r 0
      simp only [benchmarkPoint, translatedPoint_inr, benchmarkOutputs]
      linarith
  have hfront :
      benchmarkPoint 3 ∈ frontier (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) :=
    paretoEfficient_freeDisposabilityHull_subset_frontier (Set.finite_range benchmarkPoint) hpareto
  have hnot_ext :
      benchmarkPoint 3 ∉
        extremePoints ℝ (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) := by
    intro hext
    have hseg : benchmarkPoint 3 ∈ openSegment ℝ (benchmarkPoint 0) (benchmarkPoint 1) := by
      refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by positivity, by positivity, by norm_num, ?_⟩
      ext c
      rcases c with k | r
      · obtain rfl : k = 0 := Subsingleton.elim k 0
        norm_num [benchmarkPoint, benchmarkInputs]
      · obtain rfl : r = 0 := Subsingleton.elim r 0
        norm_num [benchmarkPoint, benchmarkOutputs]
    have ha (i : Fin 5) :
        benchmarkPoint i ∈ Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint) :=
      Convex.mem_freeDisposabilityHull_of_mem (Set.mem_range_self i)
    have heq := hext.2 (ha 0) (ha 1) hseg
    have h0 := congrFun heq (.inl 0)
    norm_num [benchmarkPoint, benchmarkInputs] at h0
  exact ⟨hpareto, hfront, hnot_ext⟩

/-- DMU 2 (`(-3, 3)`) lies on the topological frontier of the 5-DMU VRS hull, yet is not Pareto
efficient (it is weakly efficient, dominated by DMU 1). -/
theorem benchmarkPoint_two_frontier_not_paretoEfficient :
    benchmarkPoint 2 ∈ frontier (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) ∧
      ¬ IsParetoEfficientIn (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint))
        (benchmarkPoint 2) := by
  refine ⟨⟨subset_closure (Convex.mem_freeDisposabilityHull_of_mem (Set.mem_range_self 2)),
      fun hint ↦ ?_⟩, fun hpareto ↦ ?_⟩
  · obtain ⟨t, ht_pos, hplus⟩ := exists_pos_smul_ones_mem_of_mem_interior hint
    have h3 := benchmark_halfspace_inr _ hplus
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, benchmarkPoint,
      translatedPoint_inr, benchmarkOutputs] at h3
    linarith
  · have hle : benchmarkPoint 2 ≤ benchmarkPoint 1 := by
      rintro (k | r)
      · obtain rfl : k = 0 := Subsingleton.elim k 0
        norm_num [benchmarkPoint, benchmarkInputs]
      · obtain rfl : r = 0 := Subsingleton.elim r 0
        norm_num [benchmarkPoint, benchmarkOutputs]
    have h1 : benchmarkPoint 1 ∈
        Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint) :=
      Convex.mem_freeDisposabilityHull_of_mem (Set.mem_range_self 1)
    have h0 := congrFun (hpareto.eq_of_le h1 hle) (.inl 0)
    norm_num [benchmarkPoint, benchmarkInputs] at h0

/-- DMU 4 (`(-2, 2)`) lies in the topological interior of the 5-DMU VRS hull and is therefore
inefficient. -/
theorem benchmarkPoint_four_mem_interior :
    benchmarkPoint 4 ∈ interior (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) := by
  let U : Set (Fin 1 ⊕ Fin 1 → ℝ) := {z | z (.inl 0) < -(7 / 4 : ℝ) ∧ z (.inr 0) < (5 / 2 : ℝ)}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_apply (Sum.inl (0 : Fin 1))) continuous_const).inter
      (isOpen_lt (continuous_apply (Sum.inr (0 : Fin 1))) continuous_const)
  have h4U : benchmarkPoint 4 ∈ U := by
    refine ⟨?_, ?_⟩ <;> norm_num [benchmarkPoint, benchmarkInputs, benchmarkOutputs]
  have hU_sub : U ⊆ Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint) := by
    rintro z ⟨hz0, hz1⟩
    let mid : Fin 1 ⊕ Fin 1 → ℝ := (1 / 4 : ℝ) • benchmarkPoint 0 + (3 / 4 : ℝ) • benchmarkPoint 1
    have hmid : mid ∈ convexHull ℝ (Set.range benchmarkPoint) :=
      (convex_convexHull ℝ (Set.range benchmarkPoint))
        (subset_convexHull ℝ _ (Set.mem_range_self 0))
        (subset_convexHull ℝ _ (Set.mem_range_self 1))
        (by norm_num) (by norm_num) (by norm_num)
    refine ⟨mid, hmid, fun c ↦ ?_⟩
    rcases c with k | r
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      norm_num [mid, benchmarkPoint, benchmarkInputs]
      linarith
    · obtain rfl : r = 0 := Subsingleton.elim r 0
      norm_num [mid, benchmarkPoint, benchmarkOutputs]
      linarith
  exact interior_maximal hU_sub hU_open h4U

/-- On the 5-DMU benchmark, Ali's dimension-sorting preprocessor selects exactly `{a⁰, a¹}`
(cardinality `2`), resolving the coordinate-`Y` tie between DMU 1 and DMU 2 in favor of the
extreme point DMU 1. -/
theorem dimSortFrame_benchmark :
    benchmarkPointLex 0 ∈ dimSortFrame benchmarkFinsetLex ∧
      benchmarkPointLex 1 ∈ dimSortFrame benchmarkFinsetLex ∧
      dimSortFrame benchmarkFinsetLex = {benchmarkPointLex 0, benchmarkPointLex 1} ∧
      (dimSortFrame benchmarkFinsetLex).card = 2 := by
  classical
  have hmem (i : Fin 5) : benchmarkPointLex i ∈ benchmarkFinsetLex :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hA : benchmarkFinsetLex.Nonempty := ⟨benchmarkPointLex 0, hmem 0⟩
  have hd0 : dimSortPoint benchmarkFinsetLex hA (toLex (.inl 0)) = benchmarkPointLex 0 := by
    refine dimSortPoint_eq_of_max_of_lex hA (hmem 0) ?_ ?_
    · rintro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      fin_cases i <;> norm_num [benchmarkPointLex, benchmarkPoint, benchmarkInputs]
    · rintro y hy hy_eq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      fin_cases i
      · exact le_rfl
      all_goals norm_num [benchmarkPointLex, benchmarkPoint, benchmarkInputs] at hy_eq
  have hd1 : dimSortPoint benchmarkFinsetLex hA (toLex (.inr 0)) = benchmarkPointLex 1 := by
    refine dimSortPoint_eq_of_max_of_lex hA (hmem 1) ?_ ?_
    · rintro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      fin_cases i <;> norm_num [benchmarkPointLex, benchmarkPoint, benchmarkOutputs]
    · rintro y hy hy_eq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      fin_cases i
      · norm_num [benchmarkPointLex, benchmarkPoint, benchmarkOutputs] at hy_eq
      · exact le_rfl
      · refine le_of_lt ⟨toLex (Sum.inl 0), fun j hj ↦ ?_,
          by norm_num [benchmarkPointLex, benchmarkPoint, benchmarkInputs]⟩
        cases j using Lex.rec with | _ s =>
          rcases s with k | r
          · obtain rfl : k = 0 := Subsingleton.elim k 0
            exact absurd (Sum.Lex.inl_lt_inl_iff.mp hj) (lt_irrefl _)
          · exact absurd hj Sum.Lex.not_inr_lt_inl
      all_goals norm_num [benchmarkPointLex, benchmarkPoint, benchmarkOutputs] at hy_eq
  have hmem0 : benchmarkPointLex 0 ∈ dimSortFrame benchmarkFinsetLex := by
    rw [← hd0]
    exact mem_dimSortFrame_iff.mpr ⟨hA, toLex (.inl 0), rfl⟩
  have hmem1 : benchmarkPointLex 1 ∈ dimSortFrame benchmarkFinsetLex := by
    rw [← hd1]
    exact mem_dimSortFrame_iff.mpr ⟨hA, toLex (.inr 0), rfl⟩
  have heq : dimSortFrame benchmarkFinsetLex = {benchmarkPointLex 0, benchmarkPointLex 1} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨hA', k₀, rfl⟩ := mem_dimSortFrame_iff.mp hx
      cases k₀ using Lex.rec with | _ s =>
        rcases s with k | r
        · obtain rfl : k = 0 := Subsingleton.elim k 0
          exact Or.inl hd0
        · obtain rfl : r = 0 := Subsingleton.elim r 0
          exact Or.inr hd1
    · rintro (rfl | rfl)
      · exact hmem0
      · exact hmem1
  have hne : benchmarkPointLex 0 ≠ benchmarkPointLex 1 := by
    intro h
    have h0 := congrFun h (toLex (Sum.inl 0))
    norm_num [benchmarkPointLex, benchmarkPoint, benchmarkInputs] at h0
  exact ⟨hmem0, hmem1, heq, by rw [heq, Finset.card_pair hne]⟩

end BenchmarkWitness

end DEA

end Papers.arxiv_2407_15585
