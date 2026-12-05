module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Agarwal, Varun Jindal, "Set
   Convergences via bornology", arXiv:2405.07705, https://arxiv.org/abs/2405.07705. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07705.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Basic Relations Between Upper Set Convergences

This module formalizes the Section 2 gap-topology remarks and convergence criterion and all
Section 3 comparison propositions and separating counterexamples of Yogesh Agarwal and Varun
Jindal's *Set Convergences via bornology* (`arXiv:2405.07705v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.07705».normedSpace_isAlmostConvex`,
  `Papers.«arxiv-2405.07705».lowerGapTopology_nonemptySets_eq_lowerVietoris`,
  `Papers.«arxiv-2405.07705».tendsto_upperGapTopology_iff_disjoint_thickening_subsets`,
  `Papers.«arxiv-2405.07705».tendsto_upperGapTopology_iff_disjoint_thickening_closeds`,
  `Papers.«arxiv-2405.07705».upperDistTopology_le_upperGapTopology_subsets`,
  `Papers.«arxiv-2405.07705».upperDistTopology_le_upperGapTopology_closeds`,
  `Papers.«arxiv-2405.07705».isUpperFilterLim_of_tendsto_upperGapTopology_closeds`,
  `Papers.«arxiv-2405.07705».isUpperFilterLim_of_tendsto_upperDistTopology_closeds`.
- `Papers.«arxiv-2405.07705».firstQuadrant`, `Papers.«arxiv-2405.07705».yAxisNatSet`,
  `Papers.«arxiv-2405.07705».firstQuadrantBornology`,
  `Papers.«arxiv-2405.07705».cthickening_yAxisNatSet_not_mem_and_ne_univ`,
  `Papers.«arxiv-2405.07705».isUpperFilterLim_counterexampleSeq`,
  `Papers.«arxiv-2405.07705».not_tendsto_upperGapTopology_counterexampleSeq`,
  `Papers.«arxiv-2405.07705».upperDistTopology_lt_upperGapTopology_firstQuadrant`.
- `Papers.«arxiv-2405.07705».isUpperFilterLim_bot_singleton_inv`,
  `Papers.«arxiv-2405.07705».not_tendsto_upperWijsman_singleton_inv`,
  `Papers.«arxiv-2405.07705».not_tendsto_upperGapTopology_finite_singleton_inv`.

## Source correspondence

- `Set_Convergences_via_bornology_YV.tex` (`arXiv:2405.07705v1`):
  - Sec. 2 remark (L96–99): `normedSpace_isAlmostConvex`.
  - Remark (`\label{lowergaptoplogy}`, L167–169):
    `lowerGapTopology_eq_lowerVietoris_of_singleton`,
    `lowerGapTopology_nonemptySets_eq_lowerVietoris`.
  - Theorem (`\label{Gapconvergence}`, L175–181):
    `tendsto_upperGapTopology_iff_disjoint_thickening_subsets`,
    `tendsto_upperGapTopology_iff_disjoint_thickening_closeds`.
  - Proposition (`\label{finerthangap}`, L196–201):
    `upperDistTopology_le_upperGapTopology_subsets`,
    `upperDistTopology_le_upperGapTopology_closeds`.
  - Proposition (`\label{gapfinerthanS}`, L203–208):
    `isUpperBornConv_of_tendsto_upperGapTopology_subsets`,
    `isUpperFilterLim_of_tendsto_upperGapTopology_subsets`,
    `isUpperBornConv_of_tendsto_upperGapTopology_closeds`,
    `isUpperFilterLim_of_tendsto_upperGapTopology_closeds`.
  - Corollary (`\label{allthreerelations}`, L210–212):
    `tendsto_upperGapTopology_of_tendsto_upperDistTopology_subsets`,
    `tendsto_upperGapTopology_of_tendsto_upperDistTopology_closeds`,
    `isUpperFilterLim_of_tendsto_upperDistTopology_subsets`,
    `isUpperFilterLim_of_tendsto_upperDistTopology_closeds`.
  - Example (`\label{counterxample1}`, L216–233): `firstQuadrant`, `yAxisNatSet`,
    `firstQuadrantBornology`, `cthickening_yAxisNatSet_not_mem_and_ne_univ`,
    `isUpperFilterLim_counterexampleSeq`, `not_tendsto_upperGapTopology_counterexampleSeq`,
    `not_mem_nhds_upperGapTopology_counterexampleSeg`,
    `upperDistTopology_lt_upperGapTopology_firstQuadrant`,
    `upperDistTopology_lt_upperGapTopology_subsets_firstQuadrant`.
  - Example (L235–237): `upperGapTopology_finiteNonemptySets_eq_upperWijsman`,
    `isUpperFilterLim_bot_singleton_inv`, `not_tendsto_upperWijsman_singleton_inv`,
    `not_tendsto_upperGapTopology_finite_singleton_inv`.
-/

public section

namespace Papers.arxiv_2405_07705

open Filter Set TopologicalSpace
open scoped Topology

/-! ### Part 1: Section 2 Almost Convexity and Gap-Topology Preliminaries -/

section SectionTwoRemarks

/-- Every real normed linear space is an almost convex metric space. -/
theorem normedSpace_isAlmostConvex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Metric.IsAlmostConvex E :=
  inferInstance

/-- Whenever a family `𝒮` contains all singletons `{x}`, the lower `𝒮`-gap topology on
`NonemptyCloseds X` coincides with the lower Vietoris topology. -/
theorem lowerGapTopology_eq_lowerVietoris_of_singleton {X : Type*} [PseudoMetricSpace X]
    {𝒮 : Set (Set X)} (h𝒮 : ∀ x : X, ({x} : Set X) ∈ 𝒮) :
    NonemptyCloseds.lowerGapTopology 𝒮 = NonemptyCloseds.lowerVietoris X :=
  NonemptyCloseds.lowerGapTopology_eq_lowerVietoris h𝒮

/-- For any bornology `b` on `X`, the lower gap topology of `nonemptySets b` coincides with the
lower Vietoris topology on `NonemptyCloseds X`. -/
theorem lowerGapTopology_nonemptySets_eq_lowerVietoris {X : Type*} [PseudoMetricSpace X]
    (b : Bornology X) :
    NonemptyCloseds.lowerGapTopology (nonemptySets b) = NonemptyCloseds.lowerVietoris X :=
  NonemptyCloseds.lowerGapTopology_eq_lowerVietoris (singleton_mem_nonemptySets b)

/-- Disjoint-thickening convergence criterion for `NonemptySubsets.upperGapTopology`. -/
theorem tendsto_upperGapTopology_iff_disjoint_thickening_subsets {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)} (h𝒮 : ∀ S ∈ 𝒮, S.Nonempty)
    {A_ : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto A_ L (@nhds _ (NonemptySubsets.upperGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ α ε : ℝ, 0 < α → α < ε → Disjoint (A : Set X) (Metric.thickening ε S) →
        ∀ᶠ i in L, Disjoint (A_ i : Set X) (Metric.thickening α S) :=
  NonemptySubsets.tendsto_upperGapTopology_iff_disjoint_thickening h𝒮

/-- Disjoint-thickening convergence criterion for `NonemptyCloseds.upperGapTopology`. -/
theorem tendsto_upperGapTopology_iff_disjoint_thickening_closeds {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)} (h𝒮 : ∀ S ∈ 𝒮, S.Nonempty)
    {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ α ε : ℝ, 0 < α → α < ε → Disjoint (A : Set X) (Metric.thickening ε S) →
        ∀ᶠ i in L, Disjoint (A_ i : Set X) (Metric.thickening α S) :=
  NonemptyCloseds.tendsto_upperGapTopology_iff_disjoint_thickening h𝒮

end SectionTwoRemarks

/-! ### Part 2: Basic Comparison Chain for Upper Set Convergences -/

section BasicComparison

variable {X : Type*} [PseudoMetricSpace X]

/-- On `NonemptySubsets X`, `upperDistTopology (nonemptySets b)` refines
`upperGapTopology (nonemptySets b)`. -/
theorem upperDistTopology_le_upperGapTopology_subsets (b : Bornology X) :
    NonemptySubsets.upperDistTopology (nonemptySets b) ≤
      NonemptySubsets.upperGapTopology (nonemptySets b) := by
  rw [TopologicalSpace.le_def]; intro U hU
  rw [@isOpen_iff_mem_nhds _ (NonemptySubsets.upperDistTopology (nonemptySets b))]; intro A hAU
  obtain ⟨n, S, ε, hS, _, hA, hsub⟩ := NonemptySubsets.mem_nhds_upperGapTopology_iff.mp
    (@IsOpen.mem_nhds _ (NonemptySubsets.upperGapTopology (nonemptySets b)) _ _ hU hAU)
  rw [NonemptySubsets.mem_nhds_upperDistTopology_iff]
  rcases n with _ | m
  · exact ⟨∅, 1, fun _ h ↦ (Finset.notMem_empty _ h).elim, zero_lt_one, fun _ _ ↦
      hsub (NonemptySubsets.mem_gapBasicOpen_iff.mpr fun i ↦ i.elim0)⟩
  · classical
    let r : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun i : Fin (m + 1) ↦ (Metric.gapDist (S i) (A : Set X) - ε i) / 2
    have hr_pos : 0 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      half_pos (sub_pos.mpr ((NonemptySubsets.mem_gapBasicOpen_iff.mp hA) i))
    let T : Set X := ⋃ i : Fin (m + 1), S i
    have hT_mem : T ∈ nonemptySets b := by
      refine mem_nonemptySets.mpr
        ⟨(nonempty_of_mem_nonemptySets (hS 0)).mono (Set.subset_iUnion S 0), ?_⟩
      let _ := b
      exact Bornology.isBounded_iUnion.mpr fun i ↦ isBounded_of_mem_nonemptySets (hS i)
    refine ⟨{T}, r, fun U' hU' ↦ (Finset.mem_singleton.mp hU') ▸ hT_mem, hr_pos, fun C hC ↦ ?_⟩
    refine hsub (NonemptySubsets.mem_gapBasicOpen_iff.mpr fun i ↦ ?_)
    have hgap_sub : Metric.gapDist (S i) (A : Set X) - r ≤ Metric.gapDist (S i) (C : Set X) := by
      rw [Metric.gapDist_eq_sInf_infDist (nonempty_of_mem_nonemptySets (hS i)) C.nonempty]
      refine le_csInf ((nonempty_of_mem_nonemptySets (hS i)).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hCx := hC T (Finset.mem_singleton_self T) x (Set.mem_iUnion.mpr ⟨i, hx⟩)
      linarith [Metric.gapDist_le_infDist (B := (A : Set X)) hx]
    linarith [Finset.inf'_le (fun j : Fin (m + 1) ↦ (Metric.gapDist (S j) (A : Set X) - ε j) / 2)
      (Finset.mem_univ i), sub_pos.mpr ((NonemptySubsets.mem_gapBasicOpen_iff.mp hA) i)]

/-- On `NonemptyCloseds X`, `upperDistTopology (nonemptySets b)` refines
`upperGapTopology (nonemptySets b)`. -/
theorem upperDistTopology_le_upperGapTopology_closeds (b : Bornology X) :
    NonemptyCloseds.upperDistTopology (nonemptySets b) ≤
      NonemptyCloseds.upperGapTopology (nonemptySets b) := by
  rw [NonemptyCloseds.upperDistTopology_def, NonemptyCloseds.upperGapTopology_def]
  exact induced_mono (upperDistTopology_le_upperGapTopology_subsets b)

/-- Convergence in `NonemptySubsets.upperGapTopology (nonemptySets b)` implies upper bornological
convergence `IsUpperBornConv (nonemptySets b)`. -/
theorem isUpperBornConv_of_tendsto_upperGapTopology_subsets {b : Bornology X} {ι : Type*}
    {L : Filter ι} {A_ : ι → NonemptySubsets X} {A : NonemptySubsets X}
    (h : Tendsto A_ L (@nhds _ (NonemptySubsets.upperGapTopology (nonemptySets b)) A)) :
    IsUpperBornConv (nonemptySets b) L (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  rw [isUpperBornConv_iff]; intro S₁ hS₁ ε hε
  let S₂ : Set X := S₁ \ Metric.thickening ε (A : Set X)
  rcases S₂.eq_empty_or_nonempty with hS₂_empty | hS₂_ne
  · exact Filter.Eventually.of_forall fun _ _ hx ↦
      by_contra fun hxA ↦ hS₂_empty.subset ⟨hx.2, hxA⟩
  · have hS₂_mem : S₂ ∈ nonemptySets b := subset_mem_nonemptySets hS₂_ne Set.sdiff_subset hS₁
    have hdisj : Disjoint (A : Set X) (Metric.thickening ε S₂) := Set.disjoint_left.mpr
      fun a haA haS₂ ↦ let ⟨s, hsS₂, has⟩ := Metric.mem_thickening_iff.mp haS₂
        hsS₂.2 (Metric.mem_thickening_iff.mpr ⟨a, haA, dist_comm a s ▸ has⟩)
    have hgap := (NonemptySubsets.tendsto_upperGapTopology_iff_disjoint_thickening
      (fun _ hS ↦ nonempty_of_mem_nonemptySets hS)).mp
      h S₂ hS₂_mem (ε / 2) ε (half_pos hε) (half_lt_self hε) hdisj
    refine hgap.mono fun i hi x hx ↦ by_contra fun hxA ↦
      Set.disjoint_left.mp hi hx.1 (Metric.self_subset_thickening (half_pos hε) S₂ ⟨hx.2, hxA⟩)

/-- Convergence in `NonemptySubsets.upperGapTopology (nonemptySets b)` implies
`Bornology.IsUpperFilterLim b`. -/
theorem isUpperFilterLim_of_tendsto_upperGapTopology_subsets {b : Bornology X} {ι : Type*}
    {L : Filter ι} {A_ : ι → NonemptySubsets X} {A : NonemptySubsets X}
    (h : Tendsto A_ L (@nhds _ (NonemptySubsets.upperGapTopology (nonemptySets b)) A)) :
    Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) :=
  isUpperBornConv_nonemptySets_iff.mp (isUpperBornConv_of_tendsto_upperGapTopology_subsets h)

/-- Convergence in `NonemptyCloseds.upperGapTopology (nonemptySets b)` implies upper bornological
convergence `IsUpperBornConv (nonemptySets b)`. -/
theorem isUpperBornConv_of_tendsto_upperGapTopology_closeds {b : Bornology X} {ι : Type*}
    {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X}
    (h : Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A)) :
    IsUpperBornConv (nonemptySets b) L (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  have hsub : Tendsto (fun i ↦ (A_ i).toNonemptySubsets) L
      (@nhds _ (NonemptySubsets.upperGapTopology (nonemptySets b)) A.toNonemptySubsets) := by
    rwa [NonemptyCloseds.upperGapTopology_def, @nhds_induced _ _
      (NonemptySubsets.upperGapTopology (nonemptySets b)), Filter.tendsto_comap_iff] at h
  simpa only [NonemptyCloseds.coe_toNonemptySubsets] using
    isUpperBornConv_of_tendsto_upperGapTopology_subsets hsub

/-- Convergence in `NonemptyCloseds.upperGapTopology (nonemptySets b)` implies
`Bornology.IsUpperFilterLim b`. -/
theorem isUpperFilterLim_of_tendsto_upperGapTopology_closeds {b : Bornology X} {ι : Type*}
    {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X}
    (h : Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A)) :
    Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) :=
  isUpperBornConv_nonemptySets_iff.mp (isUpperBornConv_of_tendsto_upperGapTopology_closeds h)

/-- On `NonemptySubsets X`, convergence in `upperDistTopology (nonemptySets b)` implies
convergence in `upperGapTopology (nonemptySets b)`. -/
theorem tendsto_upperGapTopology_of_tendsto_upperDistTopology_subsets {b : Bornology X}
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptySubsets X} {A : NonemptySubsets X}
    (h : Tendsto A_ L (@nhds _ (NonemptySubsets.upperDistTopology (nonemptySets b)) A)) :
    Tendsto A_ L (@nhds _ (NonemptySubsets.upperGapTopology (nonemptySets b)) A) :=
  h.mono_right (nhds_mono (upperDistTopology_le_upperGapTopology_subsets b))

/-- On `NonemptyCloseds X`, convergence in `upperDistTopology (nonemptySets b)` implies
convergence in `upperGapTopology (nonemptySets b)`. -/
theorem tendsto_upperGapTopology_of_tendsto_upperDistTopology_closeds {b : Bornology X}
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X}
    (h : Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A)) :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A) :=
  h.mono_right (nhds_mono (upperDistTopology_le_upperGapTopology_closeds b))

/-- On `NonemptySubsets X`, convergence in `upperDistTopology (nonemptySets b)` implies
`Bornology.IsUpperFilterLim b`. -/
theorem isUpperFilterLim_of_tendsto_upperDistTopology_subsets {b : Bornology X} {ι : Type*}
    {L : Filter ι} {A_ : ι → NonemptySubsets X} {A : NonemptySubsets X}
    (h : Tendsto A_ L (@nhds _ (NonemptySubsets.upperDistTopology (nonemptySets b)) A)) :
    Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) :=
  isUpperFilterLim_of_tendsto_upperGapTopology_subsets
    (tendsto_upperGapTopology_of_tendsto_upperDistTopology_subsets h)

/-- On `NonemptyCloseds X`, convergence in `upperDistTopology (nonemptySets b)` implies
`Bornology.IsUpperFilterLim b`. -/
theorem isUpperFilterLim_of_tendsto_upperDistTopology_closeds {b : Bornology X} {ι : Type*}
    {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X}
    (h : Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A)) :
    Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) :=
  isUpperFilterLim_of_tendsto_upperGapTopology_closeds
    (tendsto_upperGapTopology_of_tendsto_upperDistTopology_closeds h)

end BasicComparison

/-! ### Part 3: First-Quadrant Separating Example -/

section FirstQuadrantExample

/-- The closed first quadrant `Q₁ = {(x, y) ∈ ℝ² | 0 ≤ x ∧ 0 ≤ y}` in Euclidean `ℝ²`. -/
def firstQuadrant : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1}

/-- Definitional unfolding of `firstQuadrant`. -/
theorem firstQuadrant_def :
    firstQuadrant = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ 0 ≤ p 1} := by rfl

@[simp, grind =]
theorem mem_firstQuadrant_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ firstQuadrant ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 := by rfl

/-- Construct a point `(x, y)` in `firstQuadrant` from nonnegative coordinates. -/
def firstQuadrantPt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : firstQuadrant :=
  ⟨!₂[x, y], mem_firstQuadrant_iff.mpr ⟨hx, hy⟩⟩

/-- Definitional unfolding of `firstQuadrantPt`. -/
theorem firstQuadrantPt_def (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    firstQuadrantPt x y hx hy = ⟨!₂[x, y], mem_firstQuadrant_iff.mpr ⟨hx, hy⟩⟩ := by rfl

@[simp, grind =]
theorem firstQuadrantPt_fst (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (firstQuadrantPt x y hx hy).1 0 = x := by rfl

@[simp, grind =]
theorem firstQuadrantPt_snd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (firstQuadrantPt x y hx hy).1 1 = y := by rfl

private lemma dist_firstQuadrant_eq (p q : firstQuadrant) :
    dist p q = √((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma abs_sub_fst_le_dist (p q : firstQuadrant) : |p.1 0 - q.1 0| ≤ dist p q := by
  simpa [Subtype.dist_eq, Real.dist_eq] using PiLp.dist_apply_le p.1 q.1 0

/-- The generating set `S₀ = {(0, n) | n ∈ ℕ}` inside `firstQuadrant`. -/
def yAxisNatSet : Set firstQuadrant :=
  {p | ∃ n : ℕ, p.1 0 = 0 ∧ p.1 1 = (n : ℝ)}

/-- Definitional unfolding of `yAxisNatSet`. -/
theorem yAxisNatSet_def :
    yAxisNatSet = {p : firstQuadrant | ∃ n : ℕ, p.1 0 = 0 ∧ p.1 1 = (n : ℝ)} := by rfl

@[simp, grind =]
theorem mem_yAxisNatSet_iff {p : firstQuadrant} :
    p ∈ yAxisNatSet ↔ ∃ n : ℕ, p.1 0 = 0 ∧ p.1 1 = (n : ℝ) := by rfl

/-- `yAxisNatSet` is nonempty (contains `(0, 0)`). -/
theorem yAxisNatSet_nonempty : yAxisNatSet.Nonempty :=
  ⟨firstQuadrantPt 0 0 le_rfl le_rfl, 0, by simp⟩

/-- The bornology on `firstQuadrant` generated by `yAxisNatSet`. -/
@[instance_reducible]
def firstQuadrantBornology : Bornology firstQuadrant :=
  Bornology.generateFrom {yAxisNatSet}

/-- Definitional unfolding of `firstQuadrantBornology`. -/
theorem firstQuadrantBornology_def :
    firstQuadrantBornology = Bornology.generateFrom {yAxisNatSet} := by rfl

/-- Bounded subsets in `firstQuadrantBornology` are subsets of `yAxisNatSet ∪ F`, `F` finite. -/
theorem isBounded_firstQuadrantBornology_iff {B : Set firstQuadrant} :
    @Bornology.IsBounded firstQuadrant firstQuadrantBornology B ↔
      ∃ F : Set firstQuadrant, F.Finite ∧ B ⊆ yAxisNatSet ∪ F := by
  rw [firstQuadrantBornology_def, Bornology.isBounded_generateFrom_iff]
  refine ⟨fun ⟨F, hF, T, _, hTsub, hB⟩ ↦ ⟨F, hF, hB.trans (Set.union_subset Set.subset_union_right
    fun x hx ↦ let ⟨t, htT, hxt⟩ := Set.mem_sUnion.mp hx
      Set.mem_union_left F (Set.mem_singleton_iff.mp (hTsub htT) ▸ hxt))⟩,
    fun ⟨F, hF, hB⟩ ↦ ⟨F, hF, {yAxisNatSet}, Set.finite_singleton _, Subset.rfl, by
      simpa [Set.union_comm] using hB⟩⟩

/-- Nonempty bounded subsets of `firstQuadrantBornology`. -/
theorem mem_nonemptySets_firstQuadrantBornology {B : Set firstQuadrant} :
    B ∈ nonemptySets firstQuadrantBornology ↔
      B.Nonempty ∧ ∃ F : Set firstQuadrant, F.Finite ∧ B ⊆ yAxisNatSet ∪ F := by
  rw [mem_nonemptySets, isBounded_firstQuadrantBornology_iff]

/-- `yAxisNatSet` belongs to `nonemptySets firstQuadrantBornology`. -/
theorem yAxisNatSet_mem_nonemptySets : yAxisNatSet ∈ nonemptySets firstQuadrantBornology :=
  mem_nonemptySets.mpr ⟨yAxisNatSet_nonempty,
    isBounded_firstQuadrantBornology_iff.mpr ⟨∅, Set.finite_empty, Set.subset_union_left⟩⟩

private lemma dist_pt_third_zero (k : ℕ) :
    dist (firstQuadrantPt (1 / 3 : ℝ) (k : ℝ) (by positivity) (Nat.cast_nonneg k))
      (firstQuadrantPt 0 (k : ℝ) le_rfl (Nat.cast_nonneg k)) = 1 / 3 := by
  rw [dist_firstQuadrant_eq]
  simp only [firstQuadrantPt_fst, firstQuadrantPt_snd, sub_zero, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq (by norm_num)

private lemma pt_third_mem_cthickening (k : ℕ) :
    firstQuadrantPt (1 / 3 : ℝ) (k : ℝ) (by positivity) (Nat.cast_nonneg k) ∈
      Metric.cthickening (1 / 2 : ℝ) yAxisNatSet := by
  let s := firstQuadrantPt 0 (k : ℝ) le_rfl (Nat.cast_nonneg k)
  rw [Metric.mem_cthickening_iff]
  refine (Metric.infEDist_le_edist_of_mem (⟨k, by simp [s]⟩ : s ∈ yAxisNatSet)).trans ?_
  rw [edist_dist, dist_pt_third_zero k]; exact ENNReal.ofReal_le_ofReal (by norm_num)

private lemma pt_third_not_mem_yAxisNatSet (k : ℕ) :
    firstQuadrantPt (1 / 3 : ℝ) (k : ℝ) (by positivity) (Nat.cast_nonneg k) ∉ yAxisNatSet := by
  rintro ⟨n, hn, _⟩; simp at hn

private lemma pt_third_injective :
    Function.Injective
      (fun k : ℕ ↦ firstQuadrantPt (1 / 3 : ℝ) (k : ℝ) (by positivity) (Nat.cast_nonneg k)) := by
  intro m n hmn
  have h := congr_arg (fun p : firstQuadrant ↦ p.1 1) hmn
  simp only [firstQuadrantPt_snd] at h
  exact Nat.cast_injective h

/-- The closed `(1 / 2)`-thickening of `yAxisNatSet` is neither `firstQuadrantBornology`-bounded
nor all of `firstQuadrant`. -/
theorem cthickening_yAxisNatSet_not_mem_and_ne_univ :
    Metric.cthickening (1 / 2 : ℝ) yAxisNatSet ∉ nonemptySets firstQuadrantBornology ∧
      Metric.cthickening (1 / 2 : ℝ) yAxisNatSet ≠ Set.univ := by
  refine ⟨fun hmem ↦ ?_, fun huniv ↦ ?_⟩
  · obtain ⟨_, F, hF, hsub⟩ := mem_nonemptySets_firstQuadrantBornology.mp hmem
    let p : ℕ → firstQuadrant :=
      fun k ↦ firstQuadrantPt (1 / 3 : ℝ) (k : ℝ) (by positivity) (Nat.cast_nonneg k)
    have hrange : Set.range p ⊆ F := by
      rintro _ ⟨k, rfl⟩
      exact (hsub (pt_third_mem_cthickening k)).resolve_left (pt_third_not_mem_yAxisNatSet k)
    exact (Set.infinite_range_of_injective pt_third_injective) (hF.subset hrange)
  · let q := firstQuadrantPt 1 0 zero_le_one le_rfl
    have hmem : q ∈ Metric.cthickening (1 / 2 : ℝ) yAxisNatSet := huniv ▸ Set.mem_univ q
    have hlt : Metric.infEDist q yAxisNatSet < 1 := lt_of_le_of_lt
      (Metric.mem_cthickening_iff.mp hmem) (by
        rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num))
    obtain ⟨s, ⟨_, hs0, _⟩, hqs⟩ := Metric.infEDist_lt_iff.mp hlt
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at hqs
    have h1 : (1 : ℝ) ≤ dist q s := by simpa [q, hs0] using abs_sub_fst_le_dist q s
    linarith

/-- Sequence of closed singletons `{(1 / 3, k)}` in `firstQuadrant`. -/
noncomputable def counterexampleSeq (k : ℕ) : NonemptyCloseds firstQuadrant :=
  NonemptyCloseds.singleton
    (firstQuadrantPt (1 / 3 : ℝ) (k : ℝ) (by positivity) (Nat.cast_nonneg k))

/-- Definitional unfolding of `counterexampleSeq`. -/
theorem counterexampleSeq_def (k : ℕ) :
    counterexampleSeq k = NonemptyCloseds.singleton
      (firstQuadrantPt (1 / 3 : ℝ) (k : ℝ) (by positivity) (Nat.cast_nonneg k)) := by rfl

@[simp, grind =]
theorem coe_counterexampleSeq (k : ℕ) :
    (counterexampleSeq k : Set firstQuadrant) =
      {firstQuadrantPt (1 / 3 : ℝ) (k : ℝ) (by positivity) (Nat.cast_nonneg k)} := by rfl

/-- Closed singleton `{(1, 0)}` in `firstQuadrant`. -/
def counterexampleLim : NonemptyCloseds firstQuadrant :=
  NonemptyCloseds.singleton (firstQuadrantPt 1 0 zero_le_one le_rfl)

/-- Definitional unfolding of `counterexampleLim`. -/
theorem counterexampleLim_def :
    counterexampleLim =
      NonemptyCloseds.singleton (firstQuadrantPt 1 0 zero_le_one le_rfl) := by rfl

@[simp, grind =]
theorem coe_counterexampleLim :
    (counterexampleLim : Set firstQuadrant) =
      {firstQuadrantPt 1 0 zero_le_one le_rfl} := by rfl

/-- The sequence `counterexampleSeq` converges to `counterexampleLim` in
`Bornology.IsUpperFilterLim firstQuadrantBornology`. -/
theorem isUpperFilterLim_counterexampleSeq :
    Bornology.IsUpperFilterLim firstQuadrantBornology atTop
      (fun k ↦ (counterexampleSeq k : Set firstQuadrant))
      (counterexampleLim : Set firstQuadrant) := by
  intro B hB ε _
  obtain ⟨F, hF, hBsub⟩ := isBounded_firstQuadrantBornology_iff.mp hB
  obtain ⟨M, hM⟩ := (hF.preimage pt_third_injective.injOn).bddAbove
  refine eventually_atTop.mpr ⟨M + 1, fun k hk x hx ↦ ?_⟩
  dsimp only at hx; rw [coe_counterexampleSeq] at hx
  rcases hx with ⟨rfl, hxB⟩
  rcases hBsub hxB with hS | hFmem
  · exact False.elim (pt_third_not_mem_yAxisNatSet k hS)
  · exact False.elim (by have := hM hFmem; omega)

/-- The sequence `counterexampleSeq` fails to converge to `counterexampleLim` in
`NonemptyCloseds.upperGapTopology (nonemptySets firstQuadrantBornology)`. -/
theorem not_tendsto_upperGapTopology_counterexampleSeq :
    ¬ Tendsto counterexampleSeq atTop
      (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets firstQuadrantBornology))
        counterexampleLim) := by
  intro h; rw [NonemptyCloseds.tendsto_upperGapTopology_iff] at h
  have hgap_lim :
      (1 / 2 : ℝ) < Metric.gapDist yAxisNatSet (counterexampleLim : Set firstQuadrant) := by
    rw [coe_counterexampleLim, Metric.gapDist_singleton_right]
    refine lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1)
      ((Metric.le_infDist yAxisNatSet_nonempty).mpr fun s ⟨_, hs0, _⟩ ↦ ?_)
    simpa [hs0] using abs_sub_fst_le_dist (firstQuadrantPt 1 0 zero_le_one le_rfl) s
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h yAxisNatSet yAxisNatSet_mem_nonemptySets _ hgap_lim)
  have hlt := hN N le_rfl
  let s := firstQuadrantPt 0 (N : ℝ) le_rfl (Nat.cast_nonneg N)
  let p := firstQuadrantPt (1 / 3 : ℝ) (N : ℝ) (by positivity) (Nat.cast_nonneg N)
  have hle : Metric.gapDist yAxisNatSet (counterexampleSeq N : Set firstQuadrant) ≤ 1 / 3 :=
    (Metric.gapDist_le_dist_of_mem (⟨N, by simp [s]⟩ : s ∈ yAxisNatSet)
      (by simp [p] : p ∈ (counterexampleSeq N : Set firstQuadrant))).trans_eq
      (by rw [dist_comm, dist_pt_third_zero N])
  linarith

/-- Closed horizontal ray `{(x, 0) | 5 ≤ x}` in `firstQuadrant`. -/
def counterexampleSeg : NonemptyCloseds firstQuadrant :=
  ⟨⟨{p : firstQuadrant | 5 ≤ p.1 0 ∧ p.1 1 = 0},
    (isClosed_Ici.preimage ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).inter
      (isClosed_singleton.preimage
        ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))⟩,
    ⟨firstQuadrantPt 5 0 (by norm_num) le_rfl, by simp⟩⟩

/-- Definitional unfolding of `counterexampleSeg`. -/
theorem counterexampleSeg_def :
    (counterexampleSeg : Set firstQuadrant) =
      {p : firstQuadrant | 5 ≤ p.1 0 ∧ p.1 1 = 0} := by rfl

@[simp, grind =]
theorem mem_counterexampleSeg_iff {p : firstQuadrant} :
    p ∈ counterexampleSeg ↔ 5 ≤ p.1 0 ∧ p.1 1 = 0 := by rfl

/-- The `upperDistTopology` neighborhood `{C | ∀ x ∈ yAxisNatSet, infDist x A_seg - infDist x C <
1 / 2}` of `counterexampleSeg` is not a neighborhood in `upperGapTopology`. -/
theorem not_mem_nhds_upperGapTopology_counterexampleSeg :
    {C : NonemptyCloseds firstQuadrant | ∀ x ∈ yAxisNatSet,
      Metric.infDist x (counterexampleSeg : Set firstQuadrant) -
        Metric.infDist x (C : Set firstQuadrant) < 1 / 2} ∉
      @nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets firstQuadrantBornology))
        counterexampleSeg := by
  intro hnhds
  obtain ⟨n, S, ε, hS, hε, _, hsub⟩ := NonemptyCloseds.mem_nhds_upperGapTopology_iff.mp hnhds
  classical
  choose F hF_fin hS_sub using fun i : Fin n ↦
    (mem_nonemptySets_firstQuadrantBornology.mp (hS i)).2
  let Fall : Finset firstQuadrant := Finset.univ.biUnion fun i ↦ (hF_fin i).toFinset
  let Mx : ℕ := Fall.sup fun p : firstQuadrant ↦ ⌈p.1 0⌉₊
  let Mr : ℕ := Finset.univ.sup fun i : Fin n ↦ ⌈2 * ε i⌉₊
  let n₀ : ℕ := Mx + Mr + 1
  have hn₀_pos : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast Nat.le_add_left 1 (Mx + Mr)
  let C : NonemptyCloseds firstQuadrant :=
    ⟨⟨{p : firstQuadrant | p.1 0 = (n₀ : ℝ) ∧ 1 ≤ p.1 1},
      (isClosed_singleton.preimage
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).inter
        (isClosed_Ici.preimage
          ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))⟩,
      ⟨firstQuadrantPt (n₀ : ℝ) 1 (by positivity) zero_le_one, by simp⟩⟩
  have hC_gap : C ∈ NonemptyCloseds.gapBasicOpen S ε := by
    rw [NonemptyCloseds.mem_gapBasicOpen_iff]; intro i
    have h2r : 2 * ε i < Metric.gapDist (S i) (C : Set firstQuadrant) := by
      refine lt_of_lt_of_le (lt_add_one (2 * ε i)) ?_
      refine (Metric.le_gapDist_iff (nonempty_of_mem_nonemptySets (hS i)) C.nonempty).mpr
        fun p hp c hc ↦ ?_
      have hp_le : p.1 0 ≤ (Mx : ℝ) := by
        rcases hS_sub i hp with ⟨_, hp0, _⟩ | hpF
        · rw [hp0]; exact Nat.cast_nonneg Mx
        · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.le_sup
            (f := fun q : firstQuadrant ↦ ⌈q.1 0⌉₊)
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hF_fin i).mem_toFinset.mpr hpF⟩)))
      have hε_le : 2 * ε i ≤ (Mr : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (Finset.le_sup (f := fun j : Fin n ↦ ⌈2 * ε j⌉₊) (Finset.mem_univ i)))
      have hsub_le : 2 * ε i + 1 ≤ (n₀ : ℝ) - p.1 0 := by
        have : (n₀ : ℝ) = (Mx : ℝ) + (Mr : ℝ) + 1 := by simp [n₀]
        linarith
      exact (by rw [hc.1, abs_sub_comm, abs_of_nonneg (by linarith [hε i])]; exact hsub_le :
        2 * ε i + 1 ≤ |p.1 0 - c.1 0|).trans (abs_sub_fst_le_dist p c)
    linarith [hε i]
  let x₀ := firstQuadrantPt 0 (2 * (n₀ : ℝ)) le_rfl (by positivity)
  have hlt := hsub hC_gap x₀ ⟨2 * n₀, by simp [x₀]⟩
  have hinfC : Metric.infDist x₀ (C : Set firstQuadrant) ≤ (n₀ : ℝ) := by
    let c₀ := firstQuadrantPt (n₀ : ℝ) (2 * (n₀ : ℝ)) (by positivity) (by positivity)
    have hc₀ : c₀ ∈ (C : Set firstQuadrant) :=
      ⟨by simp [c₀], by simp only [firstQuadrantPt_snd, c₀]; linarith⟩
    refine (Metric.infDist_le_dist_of_mem hc₀).trans_eq ?_
    rw [dist_firstQuadrant_eq]
    simp only [firstQuadrantPt_fst, firstQuadrantPt_snd, zero_sub, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, even_two, Even.neg_pow, x₀, c₀]
    exact Real.sqrt_sq (by positivity)
  have hinfA : √(4 * (n₀ : ℝ) ^ 2 + 25) ≤
      Metric.infDist x₀ (counterexampleSeg : Set firstQuadrant) := by
    refine (Metric.le_infDist counterexampleSeg.nonempty).mpr fun a ha ↦ ?_
    rw [dist_firstQuadrant_eq]; refine Real.sqrt_le_sqrt ?_
    have ha0 : 5 ≤ a.1 0 := ha.1
    have hsq1 : (25 : ℝ) ≤ (x₀.1 0 - a.1 0) ^ 2 := by
      have : x₀.1 0 = 0 := rfl; rw [this, zero_sub, neg_sq]; nlinarith
    have hsq2 : 4 * (n₀ : ℝ) ^ 2 = (x₀.1 1 - a.1 1) ^ 2 := by
      have : x₀.1 1 = 2 * (n₀ : ℝ) := rfl; rw [this, ha.2, sub_zero]; ring
    linarith
  have hsqrt_gt : 2 * (n₀ : ℝ) < √(4 * (n₀ : ℝ) ^ 2 + 25) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  linarith

/-- On `NonemptyCloseds firstQuadrant`, `upperDistTopology (nonemptySets firstQuadrantBornology)`
is strictly finer than `upperGapTopology (nonemptySets firstQuadrantBornology)`. -/
theorem upperDistTopology_lt_upperGapTopology_firstQuadrant :
    NonemptyCloseds.upperDistTopology (nonemptySets firstQuadrantBornology) <
      NonemptyCloseds.upperGapTopology (nonemptySets firstQuadrantBornology) := by
  refine lt_of_le_not_ge (upperDistTopology_le_upperGapTopology_closeds firstQuadrantBornology) ?_
  intro hge
  have hN_dist : {C : NonemptyCloseds firstQuadrant | ∀ x ∈ yAxisNatSet,
      Metric.infDist x (counterexampleSeg : Set firstQuadrant) -
        Metric.infDist x (C : Set firstQuadrant) < 1 / 2} ∈ @nhds _
      (NonemptyCloseds.upperDistTopology (nonemptySets firstQuadrantBornology))
      counterexampleSeg := by
    rw [NonemptyCloseds.mem_nhds_upperDistTopology_iff]
    exact ⟨{yAxisNatSet}, 1 / 2, fun T hT ↦ (Finset.mem_singleton.mp hT) ▸
      yAxisNatSet_mem_nonemptySets, by norm_num, fun C hC x hx ↦
      hC yAxisNatSet (Finset.mem_singleton_self yAxisNatSet) x hx⟩
  exact not_mem_nhds_upperGapTopology_counterexampleSeg (nhds_mono hge hN_dist)

/-- On `NonemptySubsets firstQuadrant`, `upperDistTopology (nonemptySets firstQuadrantBornology)`
is strictly finer than `upperGapTopology (nonemptySets firstQuadrantBornology)`. -/
theorem upperDistTopology_lt_upperGapTopology_subsets_firstQuadrant :
    NonemptySubsets.upperDistTopology (nonemptySets firstQuadrantBornology) <
      NonemptySubsets.upperGapTopology (nonemptySets firstQuadrantBornology) := by
  refine lt_of_le_not_ge (upperDistTopology_le_upperGapTopology_subsets firstQuadrantBornology) ?_
  intro hge
  refine (not_le_of_gt upperDistTopology_lt_upperGapTopology_firstQuadrant) ?_
  rw [NonemptyCloseds.upperGapTopology_def, NonemptyCloseds.upperDistTopology_def]
  exact induced_mono hge

end FirstQuadrantExample

/-! ### Part 4: Finite-Set Bornology Example on `ℝ` -/

section RealFiniteExample

/-- For `finiteNonemptySets X`, `NonemptyCloseds.upperGapTopology` coincides with
`NonemptyCloseds.upperWijsman X`. -/
theorem upperGapTopology_finiteNonemptySets_eq_upperWijsman (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperGapTopology (finiteNonemptySets X) = NonemptyCloseds.upperWijsman X := by
  rw [finiteNonemptySets_eq]; exact NonemptyCloseds.upperGapTopology_finite_eq_upperWijsman

private lemma one_div_add_one_injective :
    Function.Injective (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  intro m n hmn
  have hinv := congr_arg Inv.inv hmn; simp only [one_div, inv_inv] at hinv
  exact Nat.cast_injective (add_right_cancel hinv)

/-- On `ℝ`, `{1 / (n + 1)}` converges to `{1}` in `Bornology.IsUpperFilterLim ⊥`. -/
theorem isUpperFilterLim_bot_singleton_inv :
    Bornology.IsUpperFilterLim (⊥ : Bornology ℝ) atTop
      (fun n : ℕ ↦ (NonemptyCloseds.singleton ((1 : ℝ) / ((n : ℝ) + 1)) : Set ℝ))
      (NonemptyCloseds.singleton (1 : ℝ) : Set ℝ) := by
  intro B hB ε _
  obtain ⟨M, hM⟩ :=
    ((Bornology.isBounded_bot_iff.mp hB).preimage one_div_add_one_injective.injOn).bddAbove
  refine eventually_atTop.mpr ⟨M + 1, fun n hn x hx ↦ ?_⟩
  dsimp only at hx; rw [NonemptyCloseds.coe_singleton] at hx
  rcases hx with ⟨rfl, hxB⟩; exact False.elim (by have := hM hxB; omega)

/-- On `ℝ`, `{1 / (n + 1)}` fails to converge to `{1}` in `NonemptyCloseds.upperWijsman ℝ`. -/
theorem not_tendsto_upperWijsman_singleton_inv :
    ¬ Tendsto (fun n : ℕ ↦ NonemptyCloseds.singleton ((1 : ℝ) / ((n : ℝ) + 1))) atTop
      (@nhds _ (NonemptyCloseds.upperWijsman ℝ) (NonemptyCloseds.singleton (1 : ℝ))) := by
  intro h; rw [NonemptyCloseds.tendsto_upperWijsman_iff] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (0 : ℝ) (1 / 2 : ℝ) (by norm_num))
  let n : ℕ := max N 2
  have hlt := hN n (le_max_left N 2)
  have h1 : Metric.infDist (0 : ℝ) (NonemptyCloseds.singleton (1 : ℝ) : Set ℝ) = 1 := by
    simp [NonemptyCloseds.coe_singleton, Real.dist_eq]
  have hinv : Metric.infDist (0 : ℝ)
      (NonemptyCloseds.singleton ((1 : ℝ) / ((n : ℝ) + 1)) : Set ℝ) =
      (1 : ℝ) / ((n : ℝ) + 1) := by
    rw [NonemptyCloseds.coe_singleton, Metric.infDist_singleton, Real.dist_eq, zero_sub,
      abs_neg, abs_of_pos (by positivity)]
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.succ_le_succ (le_max_right N 2))
  rw [h1, hinv] at hlt; linarith

/-- On `ℝ`, `{1 / (n + 1)}` fails to converge to `{1}` in
`NonemptyCloseds.upperGapTopology (finiteNonemptySets ℝ)`. -/
theorem not_tendsto_upperGapTopology_finite_singleton_inv :
    ¬ Tendsto (fun n : ℕ ↦ NonemptyCloseds.singleton ((1 : ℝ) / ((n : ℝ) + 1))) atTop
      (@nhds _ (NonemptyCloseds.upperGapTopology (finiteNonemptySets ℝ))
        (NonemptyCloseds.singleton (1 : ℝ))) := by
  rw [upperGapTopology_finiteNonemptySets_eq_upperWijsman ℝ]
  exact not_tendsto_upperWijsman_singleton_inv

end RealFiniteExample

end Papers.arxiv_2405_07705
