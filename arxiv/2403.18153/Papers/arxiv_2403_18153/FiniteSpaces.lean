/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2403_18153.SymmetryFixedPoints
public import Papers.arxiv_2403_18153.WeightedTree

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FinCases

/-!
# Finite Metric Spaces, Rank Matrices, Latin Feasibility, and Planar Conjectures

Develops the general finite-space theory for the $j$-th nearest sample stationary map $\pi_{j,k}$
under standard Lean axioms: the $[1, 2]$-bounded distance matrix metric space constructor, rank
matrices and metric feasibility under distinct pairwise distances, the explicit $\pi_{1,2}$ and
$\pi_{2,2}$ transition formulas from rank matrices, stationarity of the uniform distribution when
the rank matrix has Latin-square columns, the characterization of feasible Latin rank matrices as
symmetric matrices, the simplex almost-everywhere convergence conjectures for finite distinct
metric spaces and planar Euclidean sets, and the 9-point Euclidean plane configuration with
verified pairwise distinct distances.

## Main declarations

* `Papers.arxiv_2403_18153.metricSpaceOfBoundedMatrix`: genuine `MetricSpace` structure from any
  symmetric zero-diagonal matrix with off-diagonal entries in $[1, 2]$.
* `Papers.arxiv_2403_18153.IsRankMatrix`, `Papers.arxiv_2403_18153.rankMatrixOfSpace`,
  `Papers.arxiv_2403_18153.IsFeasibleRankMatrix`: rank matrices, distance-induced rank matrices,
  and metric feasibility with distinct pairwise distances.
* `Papers.arxiv_2403_18153.nearestKernel_one_two_real_singleton`,
  `Papers.arxiv_2403_18153.nearestKernel_one_two_real_singleton_self`,
  `Papers.arxiv_2403_18153.nearestKernel_one_two_real_singleton_of_rank_eq_card`,
  `Papers.arxiv_2403_18153.nearestKernel_two_two_real_singleton`: explicit $\pi_{1,2}$ and
  $\pi_{2,2}$ transition probabilities in terms of row ranks.
* `Papers.arxiv_2403_18153.IsLatinRankMatrix`,
  `Papers.arxiv_2403_18153.nearestStationary_uniformProb_of_latin`,
  `Papers.arxiv_2403_18153.feasible_iff_symmetric_of_latin`: Latin rank matrices, uniform
  stationarity for all $\pi_{j,k}$, and equivalence of feasibility and symmetry for Latin rank
  matrices.
* `Papers.arxiv_2403_18153.AlmostAllSimplex`,
  `Papers.arxiv_2403_18153.FiniteDistinctOmnipresentConjecture`,
  `Papers.arxiv_2403_18153.PlanarEuclideanDiracConjecture`,
  `Papers.arxiv_2403_18153.ninePointPlanarSet`: Lebesgue almost-all predicate on the probability
  simplex, finite and planar convergence conjectures, and the 9-point planar configuration.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 5: Lemma `\ref{L:rank}`, Conjectures
  `\ref{Con:12}` and `\ref{C:Euclid}`,
  and Figure `\ref{Fig:9points}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

universe u

section BoundedDistanceMatrix

/-- Off-diagonal lower bound `1 ≤ D i j` forces `D i j = 0 → i = j`. -/
theorem eq_of_boundedMatrix_eq_zero {α : Type*} {D : α → α → ℝ}
    (hbound : ∀ i j, i ≠ j → 1 ≤ D i j ∧ D i j ≤ 2) {i j : α} (h : D i j = 0) : i = j := by
  by_contra hne; linarith [(hbound i j hne).1]

/-- Any zero-diagonal matrix with off-diagonal entries in `[1, 2]` satisfies the triangle
inequality automatically. -/
theorem boundedMatrix_triangle {α : Type*} {D : α → α → ℝ}
    (hdiag : ∀ i, D i i = 0) (hbound : ∀ i j, i ≠ j → 1 ≤ D i j ∧ D i j ≤ 2)
    (i j k : α) : D i k ≤ D i j + D j k := by
  rcases eq_or_ne i k with rfl | hik
  · rcases eq_or_ne i j with rfl | hij
    · simp [hdiag]
    · rw [hdiag]; linarith [(hbound i j hij).1, (hbound j i (Ne.symm hij)).1]
  · rcases eq_or_ne i j with rfl | hij
    · rw [hdiag, zero_add]
    · rcases eq_or_ne j k with rfl | hjk
      · rw [hdiag, add_zero]
      · linarith [(hbound i k hik).2, (hbound i j hij).1, (hbound j k hjk).1]

/-- Genuine `MetricSpace` structure built from a symmetric zero-diagonal matrix `D` whose
off-diagonal entries lie in `[1, 2]`. -/
@[expose, instance_reducible]
def metricSpaceOfBoundedMatrix {α : Type*} (D : α → α → ℝ)
    (hdiag : ∀ i, D i i = 0) (hsymm : ∀ i j, D i j = D j i)
    (hbound : ∀ i j, i ≠ j → 1 ≤ D i j ∧ D i j ≤ 2) : MetricSpace α where
  dist := D
  dist_self := hdiag
  dist_comm := hsymm
  dist_triangle := boundedMatrix_triangle hdiag hbound
  eq_of_dist_eq_zero := eq_of_boundedMatrix_eq_zero hbound

/-- Distance in `metricSpaceOfBoundedMatrix` equals `D`. -/
@[simp]
theorem metricSpaceOfBoundedMatrix_dist {α : Type*} (D : α → α → ℝ)
    (hdiag : ∀ i, D i i = 0) (hsymm : ∀ i j, D i j = D j i)
    (hbound : ∀ i j, i ≠ j → 1 ≤ D i j ∧ D i j ≤ 2) (i j : α) :
    @Dist.dist α (metricSpaceOfBoundedMatrix D hdiag hsymm hbound).toDist i j = D i j := by rfl

end BoundedDistanceMatrix

section RankMatrices

/-- A `1`-indexed rank matrix on a finite space `S`: diagonal entries equal `1` and each row is a
bijection onto `{1, ..., Fintype.card S}`. -/
def IsRankMatrix {S : Type*} [Fintype S] (R : S → S → ℕ) : Prop :=
  (∀ i, R i i = 1) ∧ ∀ i, Set.BijOn (R i) Set.univ (Set.Icc 1 (Fintype.card S))

/-- Definitional unfolding of `IsRankMatrix`. -/
theorem isRankMatrix_def {S : Type*} [Fintype S] (R : S → S → ℕ) :
    IsRankMatrix R =
      ((∀ i, R i i = 1) ∧ ∀ i, Set.BijOn (R i) Set.univ (Set.Icc 1 (Fintype.card S))) := by rfl

/-- Logical characterization of `IsRankMatrix`. -/
@[simp, grind =]
theorem isRankMatrix_iff {S : Type*} [Fintype S] {R : S → S → ℕ} :
    IsRankMatrix R ↔
      (∀ i, R i i = 1) ∧ ∀ i, Set.BijOn (R i) Set.univ (Set.Icc 1 (Fintype.card S)) := by rfl

/-- Diagonal entries of a rank matrix equal `1`. -/
theorem IsRankMatrix.diag {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) (i : S) : R i i = 1 := hR.1 i

/-- Every row of a rank matrix is a bijection onto `Set.Icc 1 (Fintype.card S)`. -/
theorem IsRankMatrix.row_bijOn {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) (i : S) : Set.BijOn (R i) Set.univ (Set.Icc 1 (Fintype.card S)) := hR.2 i

/-- Every entry of a rank matrix lies in `Set.Icc 1 (Fintype.card S)`. -/
theorem IsRankMatrix.mem_Icc {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) (i j : S) : R i j ∈ Set.Icc 1 (Fintype.card S) :=
  (hR.2 i).mapsTo (Set.mem_univ j)

/-- Every entry of a rank matrix is at least `1`. -/
theorem IsRankMatrix.one_le {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) (i j : S) : 1 ≤ R i j := (hR.mem_Icc i j).1

/-- Every entry of a rank matrix is at most `Fintype.card S`. -/
theorem IsRankMatrix.le_card {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) (i j : S) : R i j ≤ Fintype.card S := (hR.mem_Icc i j).2

/-- Every row of a rank matrix is injective. -/
theorem IsRankMatrix.row_injective {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) (i : S) : Function.Injective (R i) :=
  fun u v huv ↦ (hR.2 i).injOn (Set.mem_univ u) (Set.mem_univ v) huv

/-- In a rank matrix, `R i j = 1` holds if and only if `j = i`. -/
theorem IsRankMatrix.eq_one_iff {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) {i j : S} : R i j = 1 ↔ j = i :=
  ⟨fun h ↦ hR.row_injective i (h.trans (hR.diag i).symm), fun h ↦ h ▸ hR.diag i⟩

private lemma bijOn_Icc_of_injective {S : Type*} [Fintype S] {f : S → ℕ}
    (hmem : ∀ s, f s ∈ Set.Icc 1 (Fintype.card S)) (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card S)) := by
  refine ⟨fun s _ ↦ hmem s, hinj.injOn, fun r hr ↦ ?_⟩
  have hsub : Finset.univ.image f ⊆ Finset.Icc 1 (Fintype.card S) := fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_Icc.mpr (hmem s)
  have hcard : (Finset.Icc 1 (Fintype.card S)).card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc]; omega
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp
    (Finset.eq_of_subset_of_card_le hsub hcard ▸ Finset.mem_Icc.mpr hr)
  exact ⟨s, Set.mem_univ s, rfl⟩

/-- Finite-type characterization of `IsRankMatrix` via row injectivity and range bounds. -/
theorem isRankMatrix_iff_injective {S : Type*} [Fintype S] {R : S → S → ℕ} :
    IsRankMatrix R ↔
      (∀ i, R i i = 1) ∧ (∀ i j, R i j ∈ Set.Icc 1 (Fintype.card S)) ∧
        ∀ i, Function.Injective (R i) :=
  ⟨fun hR ↦ ⟨hR.diag, hR.mem_Icc, hR.row_injective⟩,
    fun ⟨hdiag, hmem, hinj⟩ ↦
      isRankMatrix_iff.mpr ⟨hdiag, fun i ↦ bijOn_Icc_of_injective (hmem i) (hinj i)⟩⟩

/-- The `1`-indexed distance rank of `j` from `i` in a finite pseudometric space `S`. -/
def rankMatrixOfSpace (S : Type*) [Fintype S] [PseudoMetricSpace S] (i j : S) : ℕ :=
  1 + #{u : S | dist i u < dist i j}

/-- Definitional unfolding of `rankMatrixOfSpace`. -/
theorem rankMatrixOfSpace_def (S : Type*) [Fintype S] [PseudoMetricSpace S] :
    rankMatrixOfSpace S = fun i j ↦ 1 + #{u : S | dist i u < dist i j} := by rfl

/-- Pointwise evaluation of `rankMatrixOfSpace`. -/
theorem rankMatrixOfSpace_apply (S : Type*) [Fintype S] [PseudoMetricSpace S] (i j : S) :
    rankMatrixOfSpace S i j = 1 + #{u : S | dist i u < dist i j} := by rfl

/-- Diagonal entries of `rankMatrixOfSpace` equal `1`. -/
@[simp]
theorem rankMatrixOfSpace_self (S : Type*) [Fintype S] [PseudoMetricSpace S] (i : S) :
    rankMatrixOfSpace S i i = 1 := by
  have hemp : (Finset.univ.filter fun u : S ↦ dist i u < dist i i) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by rw [dist_self]; exact not_lt.mpr dist_nonneg
  rw [rankMatrixOfSpace_apply, hemp, Finset.card_empty, add_zero]

/-- Every entry of `rankMatrixOfSpace S` lies in `Set.Icc 1 (Fintype.card S)`. -/
theorem rankMatrixOfSpace_mem_Icc {S : Type*} [Fintype S] [PseudoMetricSpace S] (i j : S) :
    rankMatrixOfSpace S i j ∈ Set.Icc 1 (Fintype.card S) := by
  classical
  rw [rankMatrixOfSpace_apply]
  have hsub : (Finset.univ.filter fun u : S ↦ dist i u < dist i j) ⊆ Finset.univ.erase j :=
    fun u hu ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (h ▸ (Finset.mem_filter.mp hu).2).false, Finset.mem_univ u⟩
  have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (Finset.mem_univ j))
  have hpos : 1 ≤ Fintype.card S := Finset.card_pos.mpr ⟨j, Finset.mem_univ j⟩
  rw [Finset.card_univ] at hle
  exact ⟨by omega, by omega⟩

/-- Strict rank order in row `i` matches strict distance order from `i`. -/
theorem rankMatrixOfSpace_lt_iff_dist_lt {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {i u v : S} :
    rankMatrixOfSpace S i u < rankMatrixOfSpace S i v ↔ dist i u < dist i v := by
  rw [rankMatrixOfSpace_apply, rankMatrixOfSpace_apply, Nat.add_lt_add_iff_left]
  refine ⟨fun hcard ↦ ?_, fun hlt ↦ Finset.card_lt_card ?_⟩
  · by_contra hnot
    have hsub : (Finset.univ.filter fun w : S ↦ dist i w < dist i v) ⊆
        (Finset.univ.filter fun w : S ↦ dist i w < dist i u) := fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans_le (le_of_not_gt hnot)
    exact (not_lt_of_ge (Finset.card_le_card hsub)) hcard
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      (Finset.mem_filter.mp hw).2.trans hlt⟩, fun heq ↦ ?_⟩
    have hu : u ∈ Finset.univ.filter (fun w : S ↦ dist i w < dist i v) := by simp [hlt]
    rw [← heq] at hu; simp at hu

/-- If row `i` has distinct distances, `rankMatrixOfSpace S i` is injective. -/
theorem rankMatrixOfSpace_row_injective {S : Type*} [Fintype S] [PseudoMetricSpace S] {i : S}
    (hdist : ∀ u v : S, u ≠ v → dist i u ≠ dist i v) :
    Function.Injective (rankMatrixOfSpace S i) := fun u v huv ↦ by
  by_contra hne
  rcases lt_or_gt_of_ne (hdist u v hne) with hlt | hlt
  · exact (rankMatrixOfSpace_lt_iff_dist_lt.mpr hlt).ne huv
  · exact (rankMatrixOfSpace_lt_iff_dist_lt.mpr hlt).ne' huv

/-- Under row-wise distinct distances, weak rank order in row `i` matches weak distance order. -/
theorem rankMatrixOfSpace_le_iff_dist_le {S : Type*} [Fintype S] [PseudoMetricSpace S] {i : S}
    (hdist : ∀ u v : S, u ≠ v → dist i u ≠ dist i v) {u v : S} :
    rankMatrixOfSpace S i u ≤ rankMatrixOfSpace S i v ↔ dist i u ≤ dist i v := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  · exact ⟨fun hle ↦ (rankMatrixOfSpace_lt_iff_dist_lt.mp
      (lt_of_le_of_ne hle fun h ↦ hne (rankMatrixOfSpace_row_injective hdist h))).le,
      fun hle ↦ (rankMatrixOfSpace_lt_iff_dist_lt.mpr (lt_of_le_of_ne hle (hdist u v hne))).le⟩

/-- If every row of a finite metric space has distinct distances, `rankMatrixOfSpace S` is a rank
matrix. -/
theorem isRankMatrix_rankMatrixOfSpace {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (hdist : ∀ i u v : S, u ≠ v → dist i u ≠ dist i v) :
    IsRankMatrix (rankMatrixOfSpace S) :=
  isRankMatrix_iff_injective.mpr ⟨rankMatrixOfSpace_self S, rankMatrixOfSpace_mem_Icc,
    fun i ↦ rankMatrixOfSpace_row_injective (hdist i)⟩

/-- Pairwise distinct unordered distances on a metric space imply row-wise distinct distances. -/
theorem HasDistinctPairwiseDist.dist_ne_of_ne {S : Type*} [MetricSpace S]
    (h : HasDistinctPairwiseDist S) (i : S) {u v : S} (huv : u ≠ v) :
    dist i u ≠ dist i v := by
  rcases eq_or_ne u i with rfl | hui
  · rw [dist_self]; exact (dist_pos.mpr huv).ne
  · rcases eq_or_ne v i with rfl | hvi
    · rw [dist_self]; exact (dist_pos.mpr (Ne.symm huv)).ne'
    · refine hasDistinctPairwiseDist_iff.mp h i u i v (Ne.symm hui) (Ne.symm hvi) ?_
      rintro (⟨_, huv'⟩ | ⟨hvi', hui'⟩)
      · exact huv huv'
      · exact hvi hvi'.symm

/-- On a finite metric space with `HasDistinctPairwiseDist`, `rankMatrixOfSpace S` is a rank
matrix. -/
theorem HasDistinctPairwiseDist.isRankMatrix_rankMatrixOfSpace {S : Type*} [Fintype S]
    [MetricSpace S] (h : HasDistinctPairwiseDist S) :
    IsRankMatrix (rankMatrixOfSpace S) :=
  Papers.arxiv_2403_18153.isRankMatrix_rankMatrixOfSpace h.dist_ne_of_ne

/-- A rank matrix `R` on `S` is *feasible* if it arises as `rankMatrixOfSpace S` for some genuine
metric space structure on `S` with pairwise distinct unordered distances. -/
def IsFeasibleRankMatrix {S : Type*} [Fintype S] (R : S → S → ℕ) : Prop :=
  IsRankMatrix R ∧ ∃ ms : MetricSpace S,
    @HasDistinctPairwiseDist S ms.toPseudoMetricSpace ∧
      @rankMatrixOfSpace S _ ms.toPseudoMetricSpace = R

/-- Definitional unfolding of `IsFeasibleRankMatrix`. -/
theorem isFeasibleRankMatrix_def {S : Type*} [Fintype S] (R : S → S → ℕ) :
    IsFeasibleRankMatrix R =
      (IsRankMatrix R ∧ ∃ ms : MetricSpace S,
        @HasDistinctPairwiseDist S ms.toPseudoMetricSpace ∧
          @rankMatrixOfSpace S _ ms.toPseudoMetricSpace = R) := by rfl

/-- Logical characterization of `IsFeasibleRankMatrix`. -/
@[simp, grind =]
theorem isFeasibleRankMatrix_iff {S : Type*} [Fintype S] {R : S → S → ℕ} :
    IsFeasibleRankMatrix R ↔
      IsRankMatrix R ∧ ∃ ms : MetricSpace S,
        @HasDistinctPairwiseDist S ms.toPseudoMetricSpace ∧
          @rankMatrixOfSpace S _ ms.toPseudoMetricSpace = R := by rfl

/-- Any finite metric space with `HasDistinctPairwiseDist` witnesses feasibility of its own rank
matrix. -/
theorem IsFeasibleRankMatrix.of_hasDistinctPairwiseDist {S : Type*} [Fintype S] [ms : MetricSpace S]
    (h : HasDistinctPairwiseDist S) : IsFeasibleRankMatrix (rankMatrixOfSpace S) :=
  isFeasibleRankMatrix_iff.mpr ⟨h.isRankMatrix_rankMatrixOfSpace, ms, h, rfl⟩

end RankMatrices

section FiniteTransitionFormula

/-- Exact finite-sum expansion of `nearestKernel θ j k i {v}` on a finite Borel metric space. -/
theorem nearestKernel_singleton_eq_sum {S : Type*} [Fintype S] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (θ : ProbabilityMeasure S) (j k : ℕ) (i v : S) :
    nearestKernel θ j k i {v} =
      ∑ y : Fin k → S,
        nearestStepKernel j k (i, y) {v} * ∏ m : Fin k, (θ : Measure S) {y m} := by
  rw [nearestKernel_apply θ j k i (measurableSet_singleton v), lintegral_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Measure.pi_singleton]

private lemma tieGroup_pair_one_of_lt {S : Type*} [PseudoMetricSpace S] {i a b : S}
    (hlt : dist i a < dist i b) : tieGroup i ![a, b] 1 = {0} := by
  have hc0 : closerCount i ![a, b] 0 = 0 := by
    rw [closerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; fin_cases m <;> simp [not_lt_of_gt hlt]
  have ht0 : tieCount i ![a, b] 0 = 1 := by
    rw [tieCount_def, Finset.card_eq_one]
    exact ⟨0, by ext m; fin_cases m <;> rw [Finset.mem_filter] <;> simp [hlt.ne']⟩
  have hc1 : closerCount i ![a, b] 1 = 1 := by
    rw [closerCount_def, Finset.card_eq_one]
    exact ⟨0, by ext m; fin_cases m <;> rw [Finset.mem_filter] <;> simp [hlt]⟩
  ext m; fin_cases m <;> simp [mem_tieGroup, hc0, ht0, hc1]

private lemma tieGroup_pair_one_of_gt {S : Type*} [PseudoMetricSpace S] {i a b : S}
    (hlt : dist i b < dist i a) : tieGroup i ![a, b] 1 = {1} := by
  have hc1 : closerCount i ![a, b] 1 = 0 := by
    rw [closerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; fin_cases m <;> simp [not_lt_of_gt hlt]
  have ht1 : tieCount i ![a, b] 1 = 1 := by
    rw [tieCount_def, Finset.card_eq_one]
    exact ⟨1, by ext m; fin_cases m <;> rw [Finset.mem_filter] <;> simp [hlt.ne']⟩
  have hc0 : closerCount i ![a, b] 0 = 1 := by
    rw [closerCount_def, Finset.card_eq_one]
    exact ⟨1, by ext m; fin_cases m <;> rw [Finset.mem_filter] <;> simp [hlt]⟩
  ext m; fin_cases m <;> simp [mem_tieGroup, hc0, hc1, ht1]

private lemma step_one_two_singleton_real {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {i : S}
    (hdist : ∀ u v : S, u ≠ v → dist i u ≠ dist i v) (j a b : S) :
    (nearestStepKernel 1 2 (i, ![a, b]) {j}).toReal =
      if (a = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i b) ∨
          (b = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i a) ∨
          (a = j ∧ b = j) then 1 else 0 := by
  rw [nearestStepKernel_apply_measurable le_rfl (by decide) i ![a, b] (measurableSet_singleton j)]
  rcases eq_or_ne a b with rfl | hab
  · have htie : tieGroup i ![a, a] 1 = Finset.univ := by
      ext m
      have hc : closerCount i ![a, a] m = 0 := by
        rw [closerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m' _; fin_cases m <;> fin_cases m' <;> simp
      have ht : tieCount i ![a, a] m = 2 := by
        have hf : (Finset.univ.filter fun m' : Fin 2 ↦
            dist i (![a, a] m') = dist i (![a, a] m)) = Finset.univ := by
          ext m'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          fin_cases m <;> fin_cases m' <;> rfl
        rw [tieCount_def, hf, Finset.card_univ, Fintype.card_fin]
      simp [mem_tieGroup, hc, ht]
    rw [htie, Finset.card_univ, Fintype.card_fin]
    by_cases haj : a = j
    · rw [haj]
      have hsum : (∑ m : Fin 2, ({j} : Set S).indicator (1 : S → ℝ≥0∞) (![j, j] m)) = 2 := by
        rw [Fin.sum_univ_two]; norm_num
      have htwo : (((2 : ℕ) : ℝ≥0∞)⁻¹ * 2) = 1 :=
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
      rw [hsum, htwo]; simp
    · have hsum : (∑ m : Fin 2, ({j} : Set S).indicator (1 : S → ℝ≥0∞) (![a, a] m)) = 0 := by
        rw [Fin.sum_univ_two]; simp [haj]
      rw [hsum, mul_zero]; simp [haj]
  · rcases lt_or_gt_of_ne (hdist a b hab) with hlt | hlt
    · have hrank : rankMatrixOfSpace S i a < rankMatrixOfSpace S i b :=
        rankMatrixOfSpace_lt_iff_dist_lt.mpr hlt
      rw [tieGroup_pair_one_of_lt hlt]
      by_cases haj : a = j
      · rw [haj] at hrank ⊢; simp [hrank]
      · have hcond : ¬((a = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i b) ∨
            (b = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i a) ∨ (a = j ∧ b = j)) := by
          rintro (⟨rfl, _⟩ | ⟨rfl, hba⟩ | ⟨rfl, _⟩)
          · exact haj rfl
          · exact (lt_asymm hrank hba).elim
          · exact haj rfl
        rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]; simp [haj]
    · have hrank : rankMatrixOfSpace S i b < rankMatrixOfSpace S i a :=
        rankMatrixOfSpace_lt_iff_dist_lt.mpr hlt
      rw [tieGroup_pair_one_of_gt hlt]
      by_cases hbj : b = j
      · rw [hbj] at hrank ⊢; simp [hrank]
      · have hcond : ¬((a = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i b) ∨
            (b = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i a) ∨ (a = j ∧ b = j)) := by
          rintro (⟨rfl, hab'⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩)
          · exact (lt_asymm hrank hab').elim
          · exact hbj rfl
          · exact hbj rfl
        rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]; simp [hbj]

/-- Explicit $\pi_{1,2}$ transition probability `(nearestKernel θ 1 2 i).real {j}` in terms of
`rankMatrixOfSpace S` when row `i` has distinct distances. -/
theorem nearestKernel_one_two_real_singleton {S : Type*} [Fintype S] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (θ : ProbabilityMeasure S) {i : S}
    (hdist : ∀ u v : S, u ≠ v → dist i u ≠ dist i v) (j : S) :
    (nearestKernel θ 1 2 i).real {j} =
      2 * (θ : Measure S).real {j} *
          (∑ u ∈ Finset.univ.filter (fun u ↦ rankMatrixOfSpace S i j < rankMatrixOfSpace S i u),
            (θ : Measure S).real {u}) +
        (θ : Measure S).real {j} ^ 2 := by
  classical
  let p : S → ℝ := fun u ↦ (θ : Measure S).real {u}
  change (nearestKernel θ 1 2 i).real {j} =
    2 * p j * (∑ u ∈ Finset.univ.filter (fun u ↦ rankMatrixOfSpace S i j < rankMatrixOfSpace S i u),
      p u) + p j ^ 2
  rw [measureReal_def, nearestKernel_singleton_eq_sum]
  rw [ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)]
  let e : (S × S) ≃ (Fin 2 → S) :=
    { toFun := fun q ↦ ![q.1, q.2], invFun := fun y ↦ (y 0, y 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun y ↦ by ext m; fin_cases m <;> rfl }
  rw [← Equiv.sum_comp e]
  have hterm : ∀ q : S × S,
      (nearestStepKernel 1 2 (i, e q) {j} * ∏ m : Fin 2, (θ : Measure S) {e q m}).toReal =
        (if (q.1 = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i q.2) ∨
            (q.2 = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i q.1) ∨
            (q.1 = j ∧ q.2 = j) then (1 : ℝ) else 0) * (p q.1 * p q.2) := by
    rintro ⟨a, b⟩; dsimp [e]
    rw [ENNReal.toReal_mul, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, ENNReal.toReal_mul]
    change (nearestStepKernel 1 2 (i, ![a, b]) {j}).toReal * (p a * p b) = _
    rw [step_one_two_singleton_real hdist j a b]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ a : S,
      (∑ b : S,
          (if (a = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i b) ∨
              (b = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i a) ∨
              (a = j ∧ b = j) then (1 : ℝ) else 0) * (p a * p b)) =
        (if a = j then
          p j * (∑ b ∈ Finset.univ.filter
              (fun u ↦ rankMatrixOfSpace S i j < rankMatrixOfSpace S i u), p b) + p j ^ 2
        else 0) +
        (if rankMatrixOfSpace S i j < rankMatrixOfSpace S i a then p j * p a else 0) := by
    intro a
    by_cases haj : a = j
    · rw [haj]
      have hinner : ∀ b : S,
          (if (j = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i b) ∨
              (b = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i j) ∨
              (j = j ∧ b = j) then (1 : ℝ) else 0) * (p j * p b) =
            (if rankMatrixOfSpace S i j < rankMatrixOfSpace S i b then p j * p b else 0) +
              (if b = j then p j ^ 2 else 0) := fun b ↦ by
        by_cases hbj : b = j
        · rw [hbj]; simp [sq]
        · by_cases hlt : rankMatrixOfSpace S i j < rankMatrixOfSpace S i b <;> simp [hbj, hlt]
      rw [Finset.sum_congr rfl fun b _ ↦ hinner b, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ j (fun _ ↦ p j ^ 2)]
      simp [← Finset.sum_filter, ← Finset.mul_sum]
    · have hinner : ∀ b : S,
          (if (a = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i b) ∨
              (b = j ∧ rankMatrixOfSpace S i j < rankMatrixOfSpace S i a) ∨
              (a = j ∧ b = j) then (1 : ℝ) else 0) * (p a * p b) =
            if b = j then
              (if rankMatrixOfSpace S i j < rankMatrixOfSpace S i a then p j * p a else 0)
            else 0 := fun b ↦ by
        by_cases hbj : b = j
        · rw [hbj]
          by_cases hlt : rankMatrixOfSpace S i j < rankMatrixOfSpace S i a
          · simp [haj, hlt, mul_comm]
          · simp [haj, hlt]
        · simp [haj, hbj]
      rw [Finset.sum_congr rfl fun b _ ↦ hinner b,
        Finset.sum_ite_eq' Finset.univ j]
      simp [haj]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [Finset.sum_filter, Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, ↓reduceIte]; ring

/-- Diagonal transition probability `k(i, i) = 1 - (1 - θ(i))^2` for $\pi_{1,2}$ when row `i` has
distinct distances. -/
theorem nearestKernel_one_two_real_singleton_self {S : Type*} [Finite S] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (θ : ProbabilityMeasure S) {i : S}
    (hdist : ∀ u v : S, u ≠ v → dist i u ≠ dist i v) :
    (nearestKernel θ 1 2 i).real {i} = 1 - (1 - (θ : Measure S).real {i}) ^ 2 := by
  classical
  cases nonempty_fintype S
  let μ : Measure S := θ
  rw [nearestKernel_one_two_real_singleton θ hdist i]
  have hfilt : Finset.univ.filter (fun u : S ↦ rankMatrixOfSpace S i i < rankMatrixOfSpace S i u) =
      Finset.univ.erase i := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      rankMatrixOfSpace_lt_iff_dist_lt, dist_self, dist_pos]
    exact ⟨Ne.symm, Ne.symm⟩
  rw [hfilt]
  change 2 * μ.real {i} * (∑ u ∈ Finset.univ.erase i, μ.real {u}) + μ.real {i} ^ 2 =
    1 - (1 - μ.real {i}) ^ 2
  have htot : μ.real {i} + ∑ u ∈ Finset.univ.erase i, μ.real {u} = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun u : S ↦ μ.real {u}) (Finset.mem_univ i),
      sum_measureReal_singleton]
    simp [μ]
  have hrest : ∑ u ∈ Finset.univ.erase i, μ.real {u} = 1 - μ.real {i} := by linarith
  rw [hrest]; ring

/-- Maximum-rank transition probability `k(i, j) = θ(j)^2` for $\pi_{1,2}$ when
`rankMatrixOfSpace S i j = Fintype.card S`. -/
theorem nearestKernel_one_two_real_singleton_of_rank_eq_card {S : Type*} [Fintype S]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] (θ : ProbabilityMeasure S) {i j : S}
    (hdist : ∀ u v : S, u ≠ v → dist i u ≠ dist i v)
    (hr : rankMatrixOfSpace S i j = Fintype.card S) :
    (nearestKernel θ 1 2 i).real {j} = (θ : Measure S).real {j} ^ 2 := by
  rw [nearestKernel_one_two_real_singleton θ hdist j]
  have hemp :
      Finset.univ.filter (fun u : S ↦ rankMatrixOfSpace S i j < rankMatrixOfSpace S i u) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun u _ ↦ by
      rw [hr]; exact not_lt.mpr (rankMatrixOfSpace_mem_Icc i u).2
  rw [hemp, Finset.sum_empty, mul_zero, zero_add]

/-- Explicit $\pi_{2,2}$ transition probability `(nearestKernel θ 2 2 i).real {j}` in terms of
`rankMatrixOfSpace S` when row `i` has distinct distances. -/
theorem nearestKernel_two_two_real_singleton {S : Type*} [Fintype S] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (θ : ProbabilityMeasure S) {i : S}
    (hdist : ∀ u v : S, u ≠ v → dist i u ≠ dist i v) (j : S) :
    (nearestKernel θ 2 2 i).real {j} =
      2 * (θ : Measure S).real {j} *
          (∑ u ∈ Finset.univ.filter (fun u ↦ rankMatrixOfSpace S i u < rankMatrixOfSpace S i j),
            (θ : Measure S).real {u}) +
        (θ : Measure S).real {j} ^ 2 := by
  classical
  let μ : Measure S := θ
  have hsum_enn : nearestKernel θ 1 2 i {j} + nearestKernel θ 2 2 i {j} = (2 : ℝ≥0∞) * μ {j} := by
    simpa [μ, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide] using
      sum_nearestKernel_eq_mul θ 2 i (measurableSet_singleton j)
  have hsum_real :
      (nearestKernel θ 1 2 i).real {j} + (nearestKernel θ 2 2 i).real {j} = 2 * μ.real {j} := by
    have htr := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← measureReal_def,
      ← measureReal_def] at htr
  have hinj := rankMatrixOfSpace_row_injective hdist
  let sLt := ∑ u ∈ Finset.univ.filter (fun u ↦ rankMatrixOfSpace S i u < rankMatrixOfSpace S i j),
    μ.real {u}
  let sGt := ∑ u ∈ Finset.univ.filter (fun u ↦ rankMatrixOfSpace S i j < rankMatrixOfSpace S i u),
    μ.real {u}
  have hpart : sLt + μ.real {j} + sGt = 1 := by
    have hpt : ∀ u : S, μ.real {u} =
        (if rankMatrixOfSpace S i u < rankMatrixOfSpace S i j then μ.real {u} else 0) +
        (if u = j then μ.real {u} else 0) +
        (if rankMatrixOfSpace S i j < rankMatrixOfSpace S i u then μ.real {u} else 0) := fun u ↦ by
      rcases eq_or_ne u j with rfl | hne
      · simp
      · rcases lt_or_gt_of_ne (hinj.ne hne) with hlt | hgt
        · simp [hne, hlt, not_lt_of_gt hlt]
        · simp [hne, hgt, not_lt_of_gt hgt]
    calc
      sLt + μ.real {j} + sGt
        = ∑ u : S, ((if rankMatrixOfSpace S i u < rankMatrixOfSpace S i j then μ.real {u} else 0) +
            (if u = j then μ.real {u} else 0) +
            (if rankMatrixOfSpace S i j < rankMatrixOfSpace S i u then μ.real {u} else 0)) := by
            simp [sLt, sGt, Finset.sum_add_distrib, ← Finset.sum_filter]
      _ = ∑ u : S, μ.real {u} := Finset.sum_congr rfl fun u _ ↦ (hpt u).symm
      _ = 1 := by rw [sum_measureReal_singleton]; simp [μ]
  rw [nearestKernel_one_two_real_singleton θ hdist j] at hsum_real
  change 2 * μ.real {j} * sGt + μ.real {j} ^ 2 + (nearestKernel θ 2 2 i).real {j} =
    2 * μ.real {j} at hsum_real
  change (nearestKernel θ 2 2 i).real {j} = 2 * μ.real {j} * sLt + μ.real {j} ^ 2
  have hsGt : sGt = 1 - sLt - μ.real {j} := by linarith
  rw [hsGt] at hsum_real; linarith

end FiniteTransitionFormula

section LatinRankAndSymmetry

/-- A rank matrix `R : S → S → ℕ` is a *Latin rank matrix* if every column is also a bijection onto
`{1, ..., Fintype.card S}`. -/
def IsLatinRankMatrix {S : Type*} [Fintype S] (R : S → S → ℕ) : Prop :=
  IsRankMatrix R ∧ ∀ j, Set.BijOn (fun i ↦ R i j) Set.univ (Set.Icc 1 (Fintype.card S))

/-- Definitional unfolding of `IsLatinRankMatrix`. -/
theorem isLatinRankMatrix_def {S : Type*} [Fintype S] (R : S → S → ℕ) :
    IsLatinRankMatrix R =
      (IsRankMatrix R ∧
        ∀ j, Set.BijOn (fun i ↦ R i j) Set.univ (Set.Icc 1 (Fintype.card S))) := by rfl

/-- Logical characterization of `IsLatinRankMatrix`. -/
@[simp, grind =]
theorem isLatinRankMatrix_iff {S : Type*} [Fintype S] {R : S → S → ℕ} :
    IsLatinRankMatrix R ↔
      IsRankMatrix R ∧ ∀ j, Set.BijOn (fun i ↦ R i j) Set.univ (Set.Icc 1 (Fintype.card S)) := by
  rfl

/-- `IsLatinRankMatrix R` is equivalent to `IsRankMatrix R` together with `IsLatinRectangle R`. -/
theorem isLatinRankMatrix_iff_isLatinRectangle {S : Type*} [Fintype S] {R : S → S → ℕ} :
    IsLatinRankMatrix R ↔ IsRankMatrix R ∧ IsLatinRectangle R := by
  rw [isLatinRankMatrix_iff]
  exact ⟨fun ⟨hR, hcol⟩ ↦ ⟨hR, isLatinRectangle_iff.mpr
    ⟨hR.row_injective, fun j u v huv ↦ (hcol j).injOn (Set.mem_univ u) (Set.mem_univ v) huv⟩⟩,
    fun ⟨hR, hlat⟩ ↦ ⟨hR, fun j ↦ bijOn_Icc_of_injective (fun i ↦ hR.mem_Icc i j)
      (hlat.col_injective j)⟩⟩

/-- For any rank matrix `R` and equivalence `e : S ≃ Fin (Fintype.card S)`, `IsLatinRankMatrix R`
is equivalent to `IsLatinSquare` of the `0`-indexed reindexed symbol table on `S`. -/
theorem isLatinRankMatrix_iff_isLatinSquare {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) (e : S ≃ Fin (Fintype.card S)) :
    IsLatinRankMatrix R ↔
      IsLatinSquare (fun i j : S ↦
        e.symm ⟨R i j - 1, Nat.sub_one_lt_of_le (hR.one_le i j) (hR.le_card i j)⟩) := by
  rw [isLatinRankMatrix_iff_isLatinRectangle, LatinSquare.isLatinSquare_iff_isLatinRectangle]
  refine ⟨fun ⟨_, hlat⟩ ↦ isLatinRectangle_iff.mpr ⟨fun i u v huv ↦ ?_, fun j u v huv ↦ ?_⟩,
    fun hlat ↦ ⟨hR, isLatinRectangle_iff.mpr ⟨hR.row_injective, fun j u v huv ↦ ?_⟩⟩⟩
  · have hsub : R i u - 1 = R i v - 1 := congrArg Fin.val (e.symm.injective huv)
    have h1 := hR.one_le i u; have h2 := hR.one_le i v
    exact hlat.row_injective i (by omega)
  · have hsub : R u j - 1 = R v j - 1 := congrArg Fin.val (e.symm.injective huv)
    have h1 := hR.one_le u j; have h2 := hR.one_le v j
    apply hlat.col_injective j; change R u j = R v j; omega
  · exact hlat.col_injective j (congrArg e.symm (Fin.ext (congrArg (· - 1) huv)))

/-- If a nonempty finite metric space has row-wise distinct distances and its rank matrix is a
Latin square (`IsLatinRectangle`), then `uniformProb S` is a fixed point of $\pi_{j,k}$ for all
`j, k : ℕ`. -/
theorem nearestStationary_uniformProb_of_latin {S : Type*} [Fintype S] [Nonempty S]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (hdist : ∀ i u v : S, u ≠ v → dist i u ≠ dist i v)
    (hlat : IsLatinRectangle (rankMatrixOfSpace S)) (j k : ℕ) :
    nearestStationary (uniformProb S) j k = uniformProb S := by
  classical
  by_cases hjk : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k
  · refine (eq_nearestStationary_of_invariant (uniformProb S) hjk.1 hjk.2.1 hjk.2.2 ?_).symm
    rw [Kernel.Invariant, Measure.ext_iff_singleton]
    intro v
    rw [Measure.bind_apply (measurableSet_singleton v) (Kernel.aemeasurable _), lintegral_fintype]
    simp_rw [uniformProb_singleton, ← Finset.sum_mul]
    suffices hcol_sum : ∑ i : S, nearestKernel (uniformProb S) j k i {v} = 1 by
      rw [hcol_sum, one_mul]
    let n : ℕ := Fintype.card S
    have hR : IsRankMatrix (rankMatrixOfSpace S) := isRankMatrix_rankMatrixOfSpace hdist
    let ρ : S → (S ≃ Fin n) := fun i ↦
      Equiv.ofBijective
        (fun u : S ↦ ⟨rankMatrixOfSpace S i u - 1,
          Nat.sub_one_lt_of_le (hR.one_le i u) (hR.le_card i u)⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun u₁ u₂ heq ↦ by
            have hsub : rankMatrixOfSpace S i u₁ - 1 = rankMatrixOfSpace S i u₂ - 1 :=
              congrArg Fin.val heq
            have h1 := hR.one_le i u₁; have h2 := hR.one_le i u₂
            exact hR.row_injective i (by omega), (Fintype.card_fin n).symm⟩)
    let colEquiv : S ≃ Fin n :=
      Equiv.ofBijective (fun i : S ↦ ρ i v)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun i₁ i₂ heq ↦ by
            have hsub : rankMatrixOfSpace S i₁ v - 1 = rankMatrixOfSpace S i₂ v - 1 :=
              congrArg Fin.val heq
            have h1 := hR.one_le i₁ v; have h2 := hR.one_le i₂ v
            apply hlat.col_injective v; change rankMatrixOfSpace S i₁ v = rankMatrixOfSpace S i₂ v
            omega, (Fintype.card_fin n).symm⟩)
    let finTie : (Fin k → Fin n) → Finset (Fin k) := fun q ↦
      Finset.univ.filter fun m : Fin k ↦
        #{m' : Fin k | (q m').val < (q m).val} < j ∧
          j ≤ #{m' : Fin k | (q m').val < (q m).val} + #{m' : Fin k | q m' = q m}
    have htie_eq : ∀ (i : S) (q : Fin k → Fin n),
        tieGroup i (fun m ↦ (ρ i).symm (q m)) j = finTie q := fun i q ↦ by
      have hval : ∀ x : S, (ρ i x).val = rankMatrixOfSpace S i x - 1 := fun _ ↦ rfl
      have hlt_eq : ∀ m m' : Fin k,
          dist i ((ρ i).symm (q m')) < dist i ((ρ i).symm (q m)) ↔ (q m').val < (q m).val := by
        intro m m'; rw [← rankMatrixOfSpace_lt_iff_dist_lt]
        have h1 := hR.one_le i ((ρ i).symm (q m')); have h2 := hR.one_le i ((ρ i).symm (q m))
        have hv1 : rankMatrixOfSpace S i ((ρ i).symm (q m')) - 1 = (q m').val := by
          rw [← hval, (ρ i).apply_symm_apply]
        have hv2 : rankMatrixOfSpace S i ((ρ i).symm (q m)) - 1 = (q m).val := by
          rw [← hval, (ρ i).apply_symm_apply]
        omega
      have heq_eq : ∀ m m' : Fin k,
          dist i ((ρ i).symm (q m')) = dist i ((ρ i).symm (q m)) ↔ q m' = q m := fun m m' ↦
        ⟨fun hd ↦ by by_contra hne; exact hdist i _ _ ((ρ i).symm.injective.ne hne) hd,
          fun hq ↦ by rw [hq]⟩
      ext m
      simp only [mem_tieGroup, closerCount_def, tieCount_def, finTie, Finset.mem_filter,
        Finset.mem_univ, true_and, hlt_eq, heq_eq]
    have hker : ∀ i : S,
        nearestKernel (uniformProb S) j k i {v} =
          ((n : ℝ≥0∞)⁻¹) ^ k * ∑ q : Fin k → Fin n, ((finTie q).card : ℝ≥0∞)⁻¹ *
              ∑ m ∈ finTie q, if colEquiv i = q m then 1 else 0 := fun i ↦ by
      rw [nearestKernel_singleton_eq_sum]
      have hprod : ∀ y : Fin k → S,
          ∏ _m : Fin k, (uniformProb S : Measure S) {y _m} = ((n : ℝ≥0∞)⁻¹) ^ k := fun _ ↦ by
        simp [n]
      simp_rw [hprod, mul_comm _ (((n : ℝ≥0∞)⁻¹) ^ k), ← Finset.mul_sum]; congr 1
      let eqvY : (Fin k → Fin n) ≃ (Fin k → S) := Equiv.arrowCongr (Equiv.refl _) (ρ i).symm
      rw [← Equiv.sum_comp eqvY]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [nearestStepKernel_apply_measurable hjk.1 hjk.2.1 i (eqvY q) (measurableSet_singleton v)]
      have htie_i : tieGroup i (eqvY q) j = finTie q := htie_eq i q
      rw [htie_i]; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hiff : eqvY q m = v ↔ colEquiv i = q m :=
        ⟨fun h ↦ by simpa [eqvY, colEquiv] using (congrArg (ρ i) h).symm,
          fun h ↦ by simpa [eqvY, colEquiv] using (congrArg (ρ i).symm h).symm⟩
      split_ifs with hc
      · exact Set.indicator_of_mem (Set.mem_singleton_iff.mpr (hiff.mpr hc)) _
      · exact Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (mt hiff.mp hc)) _
    simp_rw [hker, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hq_one : ∀ q : Fin k → Fin n,
        ∑ i : S, ((finTie q).card : ℝ≥0∞)⁻¹ *
            ∑ m ∈ finTie q, (if colEquiv i = q m then (1 : ℝ≥0∞) else 0) = 1 := fun q ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hm_one : ∀ m ∈ finTie q,
          ∑ i : S, (if colEquiv i = q m then (1 : ℝ≥0∞) else 0) = 1 := fun m _ ↦ by
        rw [← Equiv.sum_comp colEquiv.symm]; simp
      rw [Finset.sum_congr rfl hm_one, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : (finTie q).Nonempty := by
        have h := tieGroup_nonempty (Classical.arbitrary S)
          (fun m ↦ (ρ (Classical.arbitrary S)).symm (q m)) hjk.1 hjk.2.1
        rwa [htie_eq] at h
      have hpos : ((finTie q).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
      exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)
    simp_rw [hq_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
    simp only [Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [← ENNReal.inv_pow]
    exact ENNReal.inv_mul_cancel (pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
  · exact nearestStationary_of_not (uniformProb S) hjk

/-- Every symmetric rank matrix is feasible: perturbation of `1 + (R i j - 1) / (n + 1)` by an
injective encoding of unordered pairs in `[1, 2]` yields a genuine metric space with distinct
pairwise distances realizing `R`. -/
theorem IsFeasibleRankMatrix.of_symmetric {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) (hsymm : ∀ i j, R i j = R j i) :
    IsFeasibleRankMatrix R := by
  classical
  let n : ℕ := Fintype.card S
  let M : ℕ := Fintype.card (Sym2 S)
  let epair : Sym2 S ≃ Fin M := Fintype.equivFin (Sym2 S)
  let code : S → S → ℕ := fun i j ↦ (R i j - 1) * (M + 1) + (epair s(i, j)).val
  let denom : ℝ := ((n : ℝ) + 1) * ((M : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  let D : S → S → ℝ := fun i j ↦ if i = j then 0 else 1 + (code i j : ℝ) / denom
  have hdiag : ∀ i, D i i = 0 := fun i ↦ by simp [D]
  have hDsymm : ∀ i j, D i j = D j i := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij; · rfl
    simp only [D, hij, Ne.symm hij, ↓reduceIte, code, hsymm i j, Sym2.eq_swap]
  have hbound : ∀ i j, i ≠ j → 1 ≤ D i j ∧ D i j ≤ 2 := fun i j hij ↦ by
    simp only [D, hij, ↓reduceIte]
    have hRle : R i j ≤ n := hR.le_card i j; have hR1 : 1 ≤ R i j := hR.one_le i j
    have he_lt : (epair s(i, j)).val < M := (epair s(i, j)).isLt
    have hcode_le : code i j ≤ n * (M + 1) := by
      dsimp [code]; have : R i j - 1 + 1 ≤ n := by omega
      nlinarith
    have hcode_real : (code i j : ℝ) ≤ denom :=
      (Nat.cast_le.mpr hcode_le).trans (by dsimp [denom]; push_cast; nlinarith)
    exact ⟨by linarith [div_nonneg (Nat.cast_nonneg (code i j)) hdenom_pos.le],
      by linarith [div_le_one_of_le₀ hcode_real hdenom_pos.le]⟩
  let ms : MetricSpace S := metricSpaceOfBoundedMatrix D hdiag hDsymm hbound
  refine isFeasibleRankMatrix_iff.mpr ⟨hR, ms, ?_, ?_⟩
  · rw [@hasDistinctPairwiseDist_iff S ms.toPseudoMetricSpace]
    intro a b c d hab hcd hne heq
    change D a b = D c d at heq; simp only [D, hab, hcd, ↓reduceIte] at heq
    have hnat_eq : code a b = code c d :=
      Nat.cast_injective ((div_left_inj₀ hdenom_pos.ne').mp (by linarith))
    have hea : (epair s(a, b)).val < M + 1 := Nat.lt_succ_of_lt (epair s(a, b)).isLt
    have hec : (epair s(c, d)).val < M + 1 := Nat.lt_succ_of_lt (epair s(c, d)).isLt
    have hm := congrArg (· % (M + 1)) hnat_eq; dsimp [code] at hm
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hea,
      Nat.mod_eq_of_lt hec] at hm
    exact hne (Sym2.eq_iff.mp (epair.injective (Fin.ext hm)))
  · ext i j
    rw [@rankMatrixOfSpace_apply S _ ms.toPseudoMetricSpace]
    change 1 + #{u : S | D i u < D i j} = R i j
    have hlt_iff : ∀ u : S, D i u < D i j ↔ R i u < R i j := fun u ↦ by
      rcases eq_or_ne j i with rfl | hij
      · rw [hdiag j, hR.diag j]
        have h1u := hR.one_le j u
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ by omega⟩
        rcases eq_or_ne u j with rfl | huj
        · rw [hdiag u] at hlt; exact (lt_irrefl 0 hlt).elim
        · linarith [(hbound j u (Ne.symm huj)).1]
      · rcases eq_or_ne u i with rfl | hui
        · rw [hdiag u, hR.diag u]
          have h1 := hR.one_le u j; have hne1 : R u j ≠ 1 := mt hR.eq_one_iff.mp hij
          exact ⟨fun _ ↦ by omega, fun _ ↦ by linarith [(hbound u j (Ne.symm hij)).1]⟩
        · simp only [D, Ne.symm hui, Ne.symm hij, ↓reduceIte]
          rw [add_lt_add_iff_left, div_lt_div_iff_of_pos_right hdenom_pos, Nat.cast_lt]
          dsimp [code]
          have h1u := hR.one_le i u; have h1j := hR.one_le i j
          have heu : (epair s(i, u)).val < M + 1 := Nat.lt_succ_of_lt (epair s(i, u)).isLt
          have hej : (epair s(i, j)).val < M + 1 := Nat.lt_succ_of_lt (epair s(i, j)).isLt
          rcases eq_or_ne u j with rfl | huj; · simp
          have hRne : R i u ≠ R i j := (hR.row_injective i).ne huj
          refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
          · by_contra hnot
            have hgt : R i j < R i u := lt_of_le_of_ne (not_lt.mp hnot) hRne.symm
            have : R i j - 1 + 1 ≤ R i u - 1 := by omega
            nlinarith
          · have : R i u - 1 + 1 ≤ R i j - 1 := by omega
            nlinarith
    simp_rw [hlt_iff]
    have himg : (Finset.univ.filter fun u : S ↦ R i u < R i j).image (R i) =
        Finset.Ico 1 (R i j) := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      refine ⟨fun ⟨u, hlt, hr⟩ ↦ ⟨hr ▸ hR.one_le i u, hr ▸ hlt⟩, fun ⟨hr1, hrlt⟩ ↦ ?_⟩
      obtain ⟨u, _, rfl⟩ := (hR.row_bijOn i).2.2 ⟨hr1, hrlt.le.trans (hR.le_card i j)⟩
      exact ⟨u, hrlt, rfl⟩
    have hcard : #{u : S | R i u < R i j} = R i j - 1 := by
      rw [← Finset.card_image_of_injective _ (hR.row_injective i), himg, Nat.card_Ico]
    have h1j := hR.one_le i j; omega

/-- If a finite metric space has `HasDistinctPairwiseDist` and its rank matrix has distinct column
entries (`IsLatinRectangle`), then `rankMatrixOfSpace S` is symmetric. -/
theorem rankMatrixOfSpace_symm_of_latin {S : Type*} [Fintype S] [MetricSpace S]
    (hdist : HasDistinctPairwiseDist S)
    (hlat : IsLatinRectangle (rankMatrixOfSpace S)) (i j : S) :
    rankMatrixOfSpace S i j = rankMatrixOfSpace S j i := by
  classical
  let R := rankMatrixOfSpace S; let n := Fintype.card S
  have hR : IsRankMatrix R := hdist.isRankMatrix_rankMatrixOfSpace
  have hstep : ∀ d r : ℕ, n - r = d → ∀ u v : S, R u v = r → R v u = r := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hrd u v huv
      let B : Finset (S × S) := Finset.univ.filter fun p : S × S ↦ R p.1 p.2 = r ∧ R p.2 p.1 ≠ r
      by_contra hne
      obtain ⟨⟨u₀, v₀⟩, hp₀, hmax⟩ := Finset.exists_max_image B (fun p : S × S ↦ dist p.1 p.2)
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hne⟩⟩
      obtain ⟨_, hu₀, hv₀⟩ := Finset.mem_filter.mp hp₀
      change R u₀ v₀ = r at hu₀; change R v₀ u₀ ≠ r at hv₀
      have hlt_r : R v₀ u₀ < r := by
        by_contra hnot
        have hgt : r < R v₀ u₀ := lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hv₀)
        have hle_n : R v₀ u₀ ≤ n := hR.le_card v₀ u₀
        have hback : R u₀ v₀ = R v₀ u₀ := ih (n - R v₀ u₀) (by omega) (R v₀ u₀) rfl v₀ u₀ rfl
        omega
      obtain ⟨w, _, hw⟩ := (hR.row_bijOn v₀).2.2 (hu₀ ▸ hR.mem_Icc u₀ v₀)
      have hdist_lt : dist v₀ u₀ < dist v₀ w :=
        rankMatrixOfSpace_lt_iff_dist_lt.mp (by omega : R v₀ u₀ < R v₀ w)
      have hwu₀ : w ≠ u₀ := fun h ↦ by subst h; exact (lt_irrefl _ hdist_lt).elim
      have hw_col : R w v₀ ≠ r := fun hcol ↦ hwu₀ (hlat.col_injective v₀ (hcol.trans hu₀.symm))
      have hle_max : dist v₀ w ≤ dist u₀ v₀ :=
        hmax (v₀, w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hw_col⟩)
      rw [dist_comm u₀ v₀] at hle_max
      exact (not_lt_of_ge hle_max) hdist_lt
  exact (hstep (n - R i j) (R i j) rfl i j rfl).symm

/-- A Latin rank matrix (`IsRankMatrix R` and `IsLatinRectangle R`) is feasible if and only if it
is symmetric. -/
theorem feasible_iff_symmetric_of_latin {S : Type*} [Fintype S] {R : S → S → ℕ}
    (hR : IsRankMatrix R) (hlat : IsLatinRectangle R) :
    IsFeasibleRankMatrix R ↔ ∀ i j, R i j = R j i :=
  ⟨fun hfeas i j ↦ by
    rcases isFeasibleRankMatrix_iff.mp hfeas with ⟨_, ms, hdist, heq⟩
    exact heq ▸ @rankMatrixOfSpace_symm_of_latin S _ ms hdist (heq.symm ▸ hlat) i j,
    IsFeasibleRankMatrix.of_symmetric hR⟩

/-- `IsLatinRankMatrix` formulation of the feasibility-symmetry equivalence. -/
theorem isFeasibleRankMatrix_iff_symmetric_of_isLatinRankMatrix {S : Type*} [Fintype S]
    {R : S → S → ℕ} (hR : IsLatinRankMatrix R) :
    IsFeasibleRankMatrix R ↔ ∀ i j, R i j = R j i :=
  have ⟨hrank, hlat⟩ := isLatinRankMatrix_iff_isLatinRectangle.mp hR
  feasible_iff_symmetric_of_latin hrank hlat

/-- Concrete `4 × 4` Klein four-group rank matrix `1 + (i ^^^ j)` on `Fin 4`. -/
def kleinFourRankMatrix (i j : Fin 4) : ℕ := 1 + (i.val ^^^ j.val)

/-- Definitional unfolding of `kleinFourRankMatrix`. -/
theorem kleinFourRankMatrix_def :
    kleinFourRankMatrix = fun i j : Fin 4 ↦ 1 + (i.val ^^^ j.val) := by rfl

/-- `kleinFourRankMatrix` is a symmetric `IsLatinRankMatrix` on `Fin 4`. -/
theorem isLatinRankMatrix_kleinFourRankMatrix : IsLatinRankMatrix kleinFourRankMatrix := by
  rw [isLatinRankMatrix_iff_isLatinRectangle, isRankMatrix_iff_injective, isLatinRectangle_iff]
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_, fun i u v huv ↦ ?_⟩,
    ⟨fun i u v huv ↦ ?_, fun j u v huv ↦ ?_⟩⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> rw [kleinFourRankMatrix_def] <;> decide
  · revert huv; fin_cases i <;> fin_cases u <;> fin_cases v <;> rw [kleinFourRankMatrix_def] <;>
      decide
  · revert huv; fin_cases i <;> fin_cases u <;> fin_cases v <;> rw [kleinFourRankMatrix_def] <;>
      decide
  · revert huv; fin_cases j <;> fin_cases u <;> fin_cases v <;> rw [kleinFourRankMatrix_def] <;>
      decide

/-- Non-vacuity witness: `kleinFourRankMatrix` is a feasible Latin rank matrix on `Fin 4`. -/
theorem isFeasibleRankMatrix_kleinFourRankMatrix : IsFeasibleRankMatrix kleinFourRankMatrix := by
  rw [isFeasibleRankMatrix_iff_symmetric_of_isLatinRankMatrix
    isLatinRankMatrix_kleinFourRankMatrix]
  intro i j; rw [kleinFourRankMatrix_def]; fin_cases i <;> fin_cases j <;> decide

end LatinRankAndSymmetry

section SimplexAndConjectures

/-- The `m`-dimensional coordinate simplex `{x : Fin m → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}`. -/
def simplexCoordSet (m : ℕ) : Set (Fin m → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Definitional unfolding of `simplexCoordSet`. -/
theorem simplexCoordSet_def (m : ℕ) :
    simplexCoordSet m = {x : Fin m → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by rfl

/-- Membership characterization for `simplexCoordSet`. -/
@[simp, grind =]
theorem mem_simplexCoordSet {m : ℕ} {x : Fin m → ℝ} :
    x ∈ simplexCoordSet m ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by rfl

/-- The coordinate simplex `simplexCoordSet m` has strictly positive Lebesgue `volume`. -/
theorem volume_simplexCoordSet_pos (m : ℕ) : 0 < volume (simplexCoordSet m) := by
  let c : ℝ := 1 / ((m : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  let B : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ico 0 c
  have hsub : B ⊆ simplexCoordSet m := fun x hx ↦ mem_simplexCoordSet.mpr
    ⟨fun i ↦ (hx i (Set.mem_univ i)).1,
      (Finset.sum_le_sum fun i _ ↦ (hx i (Set.mem_univ i)).2.le).trans
        (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [c]
          rw [mul_one_div]
          exact div_le_one_of_le₀ (by linarith) (by positivity))⟩
  have hvolB : 0 < volume B := by
    rw [Real.volume_pi_Ico]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hc_pos) _
  exact hvolB.trans_le (measure_mono hsub)

/-- Probability weight vector on `Fin (m + 1)` reconstructed from `x : Fin m → ℝ` via
`Fin.snoc x (1 - ∑ j, x j)`. -/
def simplexWeight {m : ℕ} (x : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc x (1 - ∑ j : Fin m, x j)

/-- Definitional unfolding of `simplexWeight`. -/
theorem simplexWeight_def {m : ℕ} (x : Fin m → ℝ) :
    simplexWeight x = Fin.snoc x (1 - ∑ j : Fin m, x j) := by rfl

/-- `castSucc` evaluation of `simplexWeight`. -/
@[simp]
theorem simplexWeight_castSucc {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    simplexWeight x (Fin.castSucc i) = x i := by rw [simplexWeight_def, Fin.snoc_castSucc]

/-- `last` evaluation of `simplexWeight`. -/
@[simp]
theorem simplexWeight_last {m : ℕ} (x : Fin m → ℝ) :
    simplexWeight x (Fin.last m) = 1 - ∑ j : Fin m, x j := by rw [simplexWeight_def, Fin.snoc_last]

/-- The weights `simplexWeight x` sum to `1` over `Fin (m + 1)`. -/
theorem sum_simplexWeight {m : ℕ} (x : Fin m → ℝ) :
    ∑ i : Fin (m + 1), simplexWeight x i = 1 := by
  rw [Fin.sum_univ_castSucc, simplexWeight_last]; simp_rw [simplexWeight_castSucc]; ring

private lemma sum_measure_apply_univ {S : Type*} {m : ℕ} [MeasurableSpace S]
    (e : Fin (m + 1) ≃ S) (w : Fin (m + 1) → ℝ≥0∞) :
    (∑ i : Fin (m + 1), w i • Measure.dirac (e i)) Set.univ = ∑ i : Fin (m + 1), w i := by
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

/-- For `x ∈ simplexCoordSet m` and `e : Fin (m + 1) ≃ S`, the weighted Dirac sum over `e` is a
probability measure on `S`. -/
theorem isProbabilityMeasure_simplexWeight {S : Type*} [MeasurableSpace S] {m : ℕ}
    (e : Fin (m + 1) ≃ S) {x : Fin m → ℝ} (hx : x ∈ simplexCoordSet m) :
    IsProbabilityMeasure
      (∑ i : Fin (m + 1), ENNReal.ofReal (simplexWeight x i) • Measure.dirac (e i)) := ⟨by
  rw [mem_simplexCoordSet] at hx
  have hnn : ∀ i : Fin (m + 1), 0 ≤ simplexWeight x i := Fin.lastCases
    (by rw [simplexWeight_last]; exact sub_nonneg.mpr hx.2)
    (fun i ↦ by rw [simplexWeight_castSucc]; exact hx.1 i)
  rw [sum_measure_apply_univ, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i,
    sum_simplexWeight, ENNReal.ofReal_one]⟩

/-- Canonical parametrization mapping coordinate `x ∈ simplexCoordSet m` along `e : Fin (m + 1) ≃ S`
to the corresponding probability measure on `S` (defaulting to `diracProb (e (Fin.last m))` outside
`simplexCoordSet m`). -/
def probOfSimplexCoord {S : Type*} [MeasurableSpace S] {m : ℕ}
    (e : Fin (m + 1) ≃ S) (x : Fin m → ℝ) : ProbabilityMeasure S :=
  let _ := Classical.propDecidable (x ∈ simplexCoordSet m)
  if hx : x ∈ simplexCoordSet m then
    ⟨∑ i : Fin (m + 1), ENNReal.ofReal (simplexWeight x i) • Measure.dirac (e i),
      isProbabilityMeasure_simplexWeight e hx⟩
  else diracProb (e (Fin.last m))

/-- Definitional unfolding of `probOfSimplexCoord`. -/
theorem probOfSimplexCoord_def {S : Type*} [MeasurableSpace S] {m : ℕ}
    (e : Fin (m + 1) ≃ S) (x : Fin m → ℝ) :
    probOfSimplexCoord e x =
      (let _ := Classical.propDecidable (x ∈ simplexCoordSet m)
      if hx : x ∈ simplexCoordSet m then
        ⟨∑ i : Fin (m + 1), ENNReal.ofReal (simplexWeight x i) • Measure.dirac (e i),
          isProbabilityMeasure_simplexWeight e hx⟩
      else diracProb (e (Fin.last m))) := by rfl

/-- A property `P : ProbabilityMeasure S → Prop` holds for *almost all* initial distributions on
the probability simplex of `S` if for every coordinate enumeration `e : Fin (m + 1) ≃ S`, `P`
holds Lebesgue almost everywhere on `simplexCoordSet m`. -/
def AlmostAllSimplex (S : Type*) [MeasurableSpace S]
    (P : ProbabilityMeasure S → Prop) : Prop :=
  ∀ (m : ℕ) (e : Fin (m + 1) ≃ S),
    ∀ᵐ x ∂volume.restrict (simplexCoordSet m), P (probOfSimplexCoord e x)

/-- Definitional unfolding of `AlmostAllSimplex`. -/
theorem almostAllSimplex_def (S : Type*) [MeasurableSpace S] (P : ProbabilityMeasure S → Prop) :
    AlmostAllSimplex S P =
      (∀ (m : ℕ) (e : Fin (m + 1) ≃ S),
        ∀ᵐ x ∂volume.restrict (simplexCoordSet m), P (probOfSimplexCoord e x)) := by rfl

/-- Logical characterization of `AlmostAllSimplex`. -/
@[simp, grind =]
theorem almostAllSimplex_iff {S : Type*} [MeasurableSpace S] {P : ProbabilityMeasure S → Prop} :
    AlmostAllSimplex S P ↔
      ∀ (m : ℕ) (e : Fin (m + 1) ≃ S),
        ∀ᵐ x ∂volume.restrict (simplexCoordSet m), P (probOfSimplexCoord e x) := by rfl

/-- Monotonicity of `AlmostAllSimplex`. -/
theorem AlmostAllSimplex.mono {S : Type*} [MeasurableSpace S]
    {P Q : ProbabilityMeasure S → Prop} (h : AlmostAllSimplex S P)
    (hPQ : ∀ θ, P θ → Q θ) : AlmostAllSimplex S Q :=
  almostAllSimplex_iff.mpr fun m e ↦ (almostAllSimplex_iff.mp h m e).mono fun _ hx ↦ hPQ _ hx

/-- Non-vacuity of `AlmostAllSimplex`: on any nonempty finite measurable space, a property holding
for almost all simplex distributions holds for at least one `ProbabilityMeasure S`. -/
theorem AlmostAllSimplex.exists {S : Type*} [Finite S] [Nonempty S] [MeasurableSpace S]
    {P : ProbabilityMeasure S → Prop} (h : AlmostAllSimplex S P) :
    ∃ θ : ProbabilityMeasure S, P θ := by
  cases nonempty_fintype S
  have hpos : 1 ≤ Fintype.card S := Fintype.card_pos
  let m : ℕ := Fintype.card S - 1
  let e : Fin (m + 1) ≃ S := (finCongr (by omega : m + 1 = Fintype.card S)).trans
    (Fintype.equivFin S).symm
  have hne : NeZero (volume.restrict (simplexCoordSet m)) := ⟨fun h0 ↦ by
    have hu := congrArg (fun μ : Measure (Fin m → ℝ) ↦ μ Set.univ) h0
    simp only [Measure.restrict_apply_univ] at hu
    exact (volume_simplexCoordSet_pos m).ne' hu⟩
  obtain ⟨x, hx⟩ := (almostAllSimplex_iff.mp h m e).exists
  exact ⟨probOfSimplexCoord e x, hx⟩

/-- Conjecture that on every finite metric Borel space `S` with pairwise distinct distances, for
`1 ≤ j ≤ k` and `2 ≤ k`, the iterates `((nearestStationary · j k)^[n] θ)` converge to an
omnipresent distribution (`δ_s` or `δ_{s₁, s₂}`) for Lebesgue almost all initial distributions `θ`
on the probability simplex. -/
def FiniteDistinctOmnipresentConjecture : Prop :=
  ∀ (S : Type u) [Fintype S] [MetricSpace S] [MeasurableSpace S] [BorelSpace S],
    HasDistinctPairwiseDist S →
      ∀ j k : ℕ, 1 ≤ j → j ≤ k → 2 ≤ k →
        AlmostAllSimplex S fun θ ↦
          ∃ φ : ProbabilityMeasure S,
            IsOmnipresent φ ∧
              Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ j k)^[n] θ) atTop (𝓝 φ)

/-- Definitional unfolding of `FiniteDistinctOmnipresentConjecture`. -/
theorem finiteDistinctOmnipresentConjecture_def :
    FiniteDistinctOmnipresentConjecture.{u} =
      (∀ (S : Type u) [Fintype S] [MetricSpace S] [MeasurableSpace S] [BorelSpace S],
        HasDistinctPairwiseDist S →
          ∀ j k : ℕ, 1 ≤ j → j ≤ k → 2 ≤ k →
            AlmostAllSimplex S fun θ ↦
              ∃ φ : ProbabilityMeasure S,
                IsOmnipresent φ ∧
                  Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ j k)^[n] θ) atTop (𝓝 φ)) := by
  rfl

/-- Logical characterization of `FiniteDistinctOmnipresentConjecture`. -/
@[simp, grind =]
theorem finiteDistinctOmnipresentConjecture_iff :
    FiniteDistinctOmnipresentConjecture.{u} ↔
      ∀ (S : Type u) [Fintype S] [MetricSpace S] [MeasurableSpace S] [BorelSpace S],
        HasDistinctPairwiseDist S →
          ∀ j k : ℕ, 1 ≤ j → j ≤ k → 2 ≤ k →
            AlmostAllSimplex S fun θ ↦
              ∃ φ : ProbabilityMeasure S,
                IsOmnipresent φ ∧
                  Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ j k)^[n] θ) atTop (𝓝 φ) := by
  rfl

/-- Conjecture that for every nonempty finite subset `A` of the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` with induced Euclidean metric, the $\pi_{1,2}$ iterates converge to a
Dirac point mass `diracProb s` for Lebesgue almost all initial distributions on the simplex of `A`.
-/
def PlanarEuclideanDiracConjecture : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.Nonempty →
    AlmostAllSimplex A fun θ ↦
      ∃ s : A, Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ 1 2)^[n] θ) atTop (𝓝 (diracProb s))

/-- Definitional unfolding of `PlanarEuclideanDiracConjecture`. -/
theorem planarEuclideanDiracConjecture_def :
    PlanarEuclideanDiracConjecture =
      (∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.Nonempty →
        AlmostAllSimplex A fun θ ↦
          ∃ s : A,
            Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ 1 2)^[n] θ) atTop (𝓝 (diracProb s))) := by
  rfl

/-- Logical characterization of `PlanarEuclideanDiracConjecture`. -/
@[simp, grind =]
theorem planarEuclideanDiracConjecture_iff :
    PlanarEuclideanDiracConjecture ↔
      ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.Nonempty →
        AlmostAllSimplex A fun θ ↦
          ∃ s : A,
            Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ 1 2)^[n] θ) atTop (𝓝 (diracProb s)) := by
  rfl

/-- Base case `|A| = 1`: on any singleton planar set `A`, every distribution equals `diracProb s`
and all $\pi_{1,2}$ iterates converge to `diracProb s`. -/
theorem planarEuclideanDirac_of_card_eq_one {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : A.card = 1) :
    AlmostAllSimplex A fun θ ↦
      ∃ s : A,
        Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ 1 2)^[n] θ) atTop (𝓝 (diracProb s)) := by
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hA
  let s₀ : ({p} : Finset (EuclideanSpace ℝ (Fin 2))) := ⟨p, Finset.mem_singleton_self p⟩
  rw [almostAllSimplex_iff]; intro m e
  refine Filter.Eventually.of_forall fun x ↦ ⟨s₀, ?_⟩
  have hsub : Subsingleton ({p} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hb).symm)⟩
  have hθ : probOfSimplexCoord e x = diracProb s₀ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.ext_iff_singleton]; intro s
    have huniv : ({s₀} : Set ({p} : Finset (EuclideanSpace ℝ (Fin 2)))) = Set.univ := by
      ext u; exact ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ Subsingleton.elim u s₀⟩
    rw [Subsingleton.elim s s₀, huniv, measure_univ, coe_diracProb, measure_univ]
  have hit : ∀ n : ℕ, (fun μ ↦ nearestStationary μ 1 2)^[n] (diracProb s₀) = diracProb s₀ := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, nearestStationary_diracProb]
  rw [hθ]; simp_rw [hit]; exact tendsto_const_nhds

/-- `PlanarEuclideanDiracConjecture` implies the `j = 1, k = 2` omnipresent-limit conclusion on
every nonempty finite subset of the Euclidean plane. -/
theorem PlanarEuclideanDiracConjecture.almostAllSimplex_omnipresent
    (hC : PlanarEuclideanDiracConjecture) {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) :
    AlmostAllSimplex A fun θ ↦
      ∃ φ : ProbabilityMeasure A,
        IsOmnipresent φ ∧
          Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ 1 2)^[n] θ) atTop (𝓝 φ) :=
  (planarEuclideanDiracConjecture_iff.mp hC A hA).mono fun _ ⟨s, hs⟩ ↦
    ⟨diracProb s, isOmnipresent_iff.mpr (Or.inl ⟨s, rfl⟩), hs⟩

/-- The concrete 9-point perturbed `3 × 3` configuration in `EuclideanSpace ℝ (Fin 2)`. -/
def ninePointPlanarSet : Fin 9 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1.3843, 1.2619], !₂[1.108, 2.4567], !₂[1.1358, 3.4418],
    !₂[2.2758, 3.27], !₂[3.022, 1.162], !₂[3.3549, 2.477],
    !₂[2.4671, 2.1929], !₂[2.3478, 1.3067], !₂[3.2165, 3.0299]]

private def ninePointIntCoord : Fin 9 → ℤ × ℤ :=
  ![(13843, 12619), (11080, 24567), (11358, 34418), (22758, 32700), (30220, 11620),
    (33549, 24770), (24671, 21929), (23478, 13067), (32165, 30299)]

private def ninePointSqDistInt (i j : Fin 9) : ℤ :=
  ((ninePointIntCoord i).1 - (ninePointIntCoord j).1) ^ 2 +
    ((ninePointIntCoord i).2 - (ninePointIntCoord j).2) ^ 2

private lemma ninePointPlanarSet_coord (i : Fin 9) :
    ninePointPlanarSet i 0 = ((ninePointIntCoord i).1 : ℝ) / 10000 ∧
      ninePointPlanarSet i 1 = ((ninePointIntCoord i).2 : ℝ) / 10000 := by
  fin_cases i <;> norm_num [ninePointPlanarSet, ninePointIntCoord]

private lemma ninePointPlanarSet_scaled_dist_sq (i j : Fin 9) :
    (10000 : ℝ) ^ 2 * dist (ninePointPlanarSet i) (ninePointPlanarSet j) ^ 2 =
      (ninePointSqDistInt i j : ℝ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    (ninePointPlanarSet_coord i).1, (ninePointPlanarSet_coord j).1,
    (ninePointPlanarSet_coord i).2, (ninePointPlanarSet_coord j).2]
  dsimp [ninePointSqDistInt]; push_cast; ring

private lemma ninePointSqDistInt_pos : ∀ i j : Fin 9, i ≠ j → 0 < ninePointSqDistInt i j := by
  decide

private lemma ninePointSqDistInt_distinct :
    ∀ a b c d : Fin 9, a ≠ b → c ≠ d → ¬((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      ninePointSqDistInt a b ≠ ninePointSqDistInt c d := by decide

/-- All `9` points of `ninePointPlanarSet` are distinct. -/
theorem ninePointPlanarSet_injective : Function.Injective ninePointPlanarSet := fun i j hij ↦ by
  by_contra hne
  have hsq := ninePointPlanarSet_scaled_dist_sq i j
  rw [hij, dist_self] at hsq
  linarith [Int.cast_pos (R := ℝ) |>.mpr (ninePointSqDistInt_pos i j hne)]

/-- All `36` unordered pairwise Euclidean distances of `Set.range ninePointPlanarSet` are strictly
distinct. -/
theorem hasDistinctPairwiseDist_range_ninePointPlanarSet :
    HasDistinctPairwiseDist (Set.range ninePointPlanarSet) := by
  rw [hasDistinctPairwiseDist_iff]
  rintro ⟨_, ia, rfl⟩ ⟨_, ib, rfl⟩ ⟨_, ic, rfl⟩ ⟨_, id, rfl⟩ hab hcd hne heq
  have hia_ib : ia ≠ ib := fun h ↦ hab (Subtype.ext (congrArg ninePointPlanarSet h))
  have hic_id : ic ≠ id := fun h ↦ hcd (Subtype.ext (congrArg ninePointPlanarSet h))
  have hne_idx : ¬((ia = ic ∧ ib = id) ∨ (ia = id ∧ ib = ic)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hne (Or.inl ⟨by rw [h1], by rw [h2]⟩)
    · exact hne (Or.inr ⟨by rw [h1], by rw [h2]⟩)
  change dist (ninePointPlanarSet ia) (ninePointPlanarSet ib) =
    dist (ninePointPlanarSet ic) (ninePointPlanarSet id) at heq
  have hsq_real : (ninePointSqDistInt ia ib : ℝ) = (ninePointSqDistInt ic id : ℝ) := by
    rw [← ninePointPlanarSet_scaled_dist_sq ia ib, ← ninePointPlanarSet_scaled_dist_sq ic id, heq]
  exact ninePointSqDistInt_distinct ia ib ic id hia_ib hic_id hne_idx
    (Int.cast_injective hsq_real)

/-- The 9-point planar configuration as a `Finset (EuclideanSpace ℝ (Fin 2))`. -/
def ninePointFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image ninePointPlanarSet

/-- Definitional unfolding of `ninePointFinset`. -/
theorem ninePointFinset_def :
    ninePointFinset = Finset.univ.image ninePointPlanarSet := by rfl

/-- `ninePointFinset` has cardinality `9`. -/
@[simp]
theorem card_ninePointFinset : ninePointFinset.card = 9 := by
  rw [ninePointFinset_def, Finset.card_image_of_injective _ ninePointPlanarSet_injective,
    Finset.card_univ, Fintype.card_fin]

/-- `ninePointFinset` has pairwise distinct Euclidean distances. -/
theorem hasDistinctPairwiseDist_ninePointFinset : HasDistinctPairwiseDist ninePointFinset := by
  have heq : (ninePointFinset : Set (EuclideanSpace ℝ (Fin 2))) = Set.range ninePointPlanarSet := by
    simp [ninePointFinset_def]
  rw [hasDistinctPairwiseDist_iff]
  intro a b c d hab hcd hne hdist
  let f : ninePointFinset → Set.range ninePointPlanarSet := fun x ↦ ⟨x.1, heq ▸ x.2⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (congrArg (Subtype.val : Set.range ninePointPlanarSet → _) hxy)
  exact hasDistinctPairwiseDist_iff.mp hasDistinctPairwiseDist_range_ninePointPlanarSet
    (f a) (f b) (f c) (f d) (hf_inj.ne hab) (hf_inj.ne hcd)
    (fun hp ↦ hne (hp.imp (fun ⟨h1, h2⟩ ↦ ⟨hf_inj h1, hf_inj h2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨hf_inj h1, hf_inj h2⟩))) hdist

end SimplexAndConjectures

end Papers.arxiv_2403_18153
