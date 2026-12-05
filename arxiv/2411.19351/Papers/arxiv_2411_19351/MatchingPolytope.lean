module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, Anwar Irmatov, "On the
   matching arrangement of a graph, improper weight function problem and its application",
   arXiv:2411.19351, https://arxiv.org/abs/2411.19351. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Geometry.HyperplaneArrangement.MatchingArrangement
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching Polytope Edge Characterization and Proper Weight Functions (`§3`)

Formalizes the matching polytope `matchingPolytope G`, polytope adjacency of matchings
`AdjacentOnMatchingPolytope G M₁ M₂` (both the extreme 1-face formulation and the exposed linear
functional equivalence), both directions of Schrijver's matching-polytope edge theorem
(Theorem 25.3), and the characterization of proper/improper edge weight functions via equal-weight
adjacent matchings (`bolotnikov_irmatov.tex:580-605`).

## Main declarations

- `matchingIndicator`, `matchingPolytope`, `matchingWeight`, `AdjacentOnMatchingPolytope`
- `matchingIndicator_mem_extremePoints_matchingPolytope`,
  `mem_extremePoints_matchingPolytope_iff`,
  `bijOn_matchingIndicator_extremePoints_matchingPolytope`
- `matchingIndicator_mem_fractionalMatchingPolytope`,
  `matchingPolytope_subset_fractionalMatchingPolytope`
- `SymmDiffSingleComponent`, `adjacentOnMatchingPolytope_iff_symmDiff_connected`,
  `adjacentOnMatchingPolytope_iff_exists_isMatchingSequence`,
  `adjacentOnMatchingPolytope_iff_exists_exposing_functional`
- `matchingWeight_sub_eq_altEdgeSum_or_neg`, `isProperWeightFn_iff_forall_adjacent_matchings_ne`,
  `exists_adjacent_matchings_eq_weight_of_isImproperWeightFn`

## Source correspondence

`bolotnikov_irmatov.tex` (`arXiv:2411.19351`, `§3`, lines 580--605).
-/

public section

namespace Papers.arxiv_2411_19351

open SimpleGraph
open scoped symmDiff

/-! ### 1. Matching Indicators, Matching Polytope, Weights, and Adjacency -/

/-- Characteristic edge-incidence vector `Sym2 V → ℝ` of a subgraph `M : G.Subgraph` (`1` on
`M.edgeSet`, `0` elsewhere). -/
noncomputable def matchingIndicator {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) :
    Sym2 V → ℝ :=
  fun e ↦ @ite ℝ (e ∈ M.edgeSet) (Classical.propDecidable _) 1 0

lemma matchingIndicator_def {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) :
    matchingIndicator G M =
      fun e ↦ @ite ℝ (e ∈ M.edgeSet) (Classical.propDecidable _) 1 0 := by
  rfl

theorem matchingIndicator_of_mem {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {e : Sym2 V}
    (he : e ∈ M.edgeSet) : matchingIndicator G M e = 1 := by
  classical
  simp [matchingIndicator_def, he]

theorem matchingIndicator_of_notMem {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {e : Sym2 V}
    (he : e ∉ M.edgeSet) : matchingIndicator G M e = 0 := by
  classical
  simp [matchingIndicator_def, he]

theorem matchingIndicator_apply {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (e : Sym2 V) [DecidablePred (· ∈ M.edgeSet)] :
    matchingIndicator G M e = if e ∈ M.edgeSet then 1 else 0 := by
  by_cases h : e ∈ M.edgeSet <;> simp [matchingIndicator_of_mem, matchingIndicator_of_notMem, h]

theorem matchingIndicator_eq_one_iff {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {e : Sym2 V} : matchingIndicator G M e = 1 ↔ e ∈ M.edgeSet := by
  by_cases he : e ∈ M.edgeSet <;> simp [matchingIndicator_of_mem, matchingIndicator_of_notMem, he]

theorem matchingIndicator_eq_zero_iff {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {e : Sym2 V} : matchingIndicator G M e = 0 ↔ e ∉ M.edgeSet := by
  by_cases he : e ∈ M.edgeSet <;> simp [matchingIndicator_of_mem, matchingIndicator_of_notMem, he]

theorem matchingIndicator_nonneg {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (e : Sym2 V) : 0 ≤ matchingIndicator G M e := by
  by_cases he : e ∈ M.edgeSet
  · rw [matchingIndicator_of_mem he]; norm_num
  · rw [matchingIndicator_of_notMem he]

theorem matchingIndicator_le_one {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (e : Sym2 V) : matchingIndicator G M e ≤ 1 := by
  by_cases he : e ∈ M.edgeSet
  · rw [matchingIndicator_of_mem he]
  · rw [matchingIndicator_of_notMem he]; norm_num

theorem matchingIndicator_injOn_isMatching {V : Type*} (G : SimpleGraph V) :
    Set.InjOn (matchingIndicator G) {M : G.Subgraph | M.IsMatching} := by
  intro M₁ h₁ M₂ h₂ heq
  refine Subgraph.IsMatching.injOn_edgeSet h₁ h₂ ?_
  ext e
  rw [← matchingIndicator_eq_one_iff (G := G) (M := M₁),
    ← matchingIndicator_eq_one_iff (G := G) (M := M₂), heq]

/-- The matching polytope of `G : SimpleGraph V`: convex hull in `Sym2 V → ℝ` of all indicator
vectors of matchings `M : G.Subgraph` (`M.IsMatching`). -/
noncomputable def matchingPolytope {V : Type*} (G : SimpleGraph V) : Set (Sym2 V → ℝ) :=
  convexHull ℝ {x | ∃ M : G.Subgraph, M.IsMatching ∧ matchingIndicator G M = x}

lemma matchingPolytope_def {V : Type*} (G : SimpleGraph V) :
    matchingPolytope G =
      convexHull ℝ {x | ∃ M : G.Subgraph, M.IsMatching ∧ matchingIndicator G M = x} := by
  rfl

theorem matchingIndicator_mem_matchingPolytope {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    matchingIndicator G M ∈ matchingPolytope G :=
  subset_convexHull ℝ _ ⟨M, hM, rfl⟩

/-- Every point of `matchingPolytope G` has all edge coordinates in `[0, 1]`. -/
private lemma matchingPolytope_coord_bounds {V : Type*} {G : SimpleGraph V}
    {z : Sym2 V → ℝ} (hz : z ∈ matchingPolytope G) (e : Sym2 V) :
    0 ≤ z e ∧ z e ≤ 1 := by
  let S : Set (Sym2 V → ℝ) := {w | ∀ e' : Sym2 V, 0 ≤ w e' ∧ w e' ≤ 1}
  have hconv : Convex ℝ S := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab e'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hw₁ e').1) (mul_nonneg hb (hw₂ e').1),
      by nlinarith [(hw₁ e').2, (hw₂ e').2]⟩
  have hsub : {x | ∃ M : G.Subgraph, M.IsMatching ∧ matchingIndicator G M = x} ⊆ S := by
    rintro w ⟨M, _, rfl⟩ e'
    exact ⟨matchingIndicator_nonneg e', matchingIndicator_le_one e'⟩
  exact convexHull_min hsub hconv hz e

/-- Every matching indicator `matchingIndicator G M` is an extreme point (vertex) of
`matchingPolytope G` (`bolotnikov_irmatov.tex:583-586`). -/
theorem matchingIndicator_mem_extremePoints_matchingPolytope {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    matchingIndicator G M ∈ (matchingPolytope G).extremePoints ℝ := by
  refine ⟨matchingIndicator_mem_matchingPolytope hM, fun x hx y hy hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  ext e
  have hx01 := matchingPolytope_coord_bounds hx e
  have hy01 := matchingPolytope_coord_bounds hy e
  have hce : a * x e + b * y e = matchingIndicator G M e := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb e
  by_cases he : e ∈ M.edgeSet
  · rw [matchingIndicator_of_mem he] at hce ⊢
    nlinarith [hx01.1, hx01.2, hy01.1, hy01.2]
  · rw [matchingIndicator_of_notMem he] at hce ⊢
    nlinarith [hx01.1, hx01.2, hy01.1, hy01.2]

/-- A vector `x : Sym2 V → ℝ` is an extreme point (vertex) of `matchingPolytope G` if and only if
it is `matchingIndicator G M` for a matching `M` of `G` (`bolotnikov_irmatov.tex:583-586`). -/
theorem mem_extremePoints_matchingPolytope_iff {V : Type*} {G : SimpleGraph V}
    {x : Sym2 V → ℝ} :
    x ∈ (matchingPolytope G).extremePoints ℝ ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ matchingIndicator G M = x := by
  constructor
  · intro hx
    exact extremePoints_convexHull_subset hx
  · rintro ⟨M, hM, rfl⟩
    exact matchingIndicator_mem_extremePoints_matchingPolytope hM

/-- **Edmonds 0,1-Vertex Bijection (`§3`, `bolotnikov_irmatov.tex:583-586`)**:
`matchingIndicator G` is a bijection from matchings of `G` onto the extreme points (vertices) of
`matchingPolytope G`. -/
theorem bijOn_matchingIndicator_extremePoints_matchingPolytope {V : Type*} (G : SimpleGraph V) :
    Set.BijOn (matchingIndicator G) {M : G.Subgraph | M.IsMatching}
      ((matchingPolytope G).extremePoints ℝ) := by
  refine ⟨fun M hM ↦ matchingIndicator_mem_extremePoints_matchingPolytope hM,
    matchingIndicator_injOn_isMatching G, fun x hx ↦ ?_⟩
  exact mem_extremePoints_matchingPolytope_iff.mp hx

private lemma mem_edgeSet_and_mem_iff_adj {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {v : V} {e : Sym2 V} :
    e ∈ M.edgeSet ∧ v ∈ e ↔ ∃ w, M.Adj v w ∧ e = s(v, w) := by
  refine Sym2.ind (fun a b ↦ ?_) e
  simp only [Subgraph.mem_edgeSet, Sym2.mem_iff]
  constructor
  · rintro ⟨hab, rfl | rfl⟩
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, Sym2.eq_swap⟩
  · rintro ⟨w, hw, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hw, Or.inl rfl⟩
    · exact ⟨hw.symm, Or.inr rfl⟩

private lemma sum_incidenceFinset_matchingIndicator_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    ∑ e ∈ G.incidenceFinset v, matchingIndicator G M e ≤ 1 := by
  classical
  by_cases hv : v ∈ M.support
  · obtain ⟨w, hw⟩ := M.mem_support.mp hv
    have hmem : s(v, w) ∈ G.incidenceFinset v :=
      mem_incidenceFinset.mpr ⟨M.adj_sub hw, Sym2.mem_mk_left v w⟩
    rw [Finset.sum_eq_single s(v, w)]
    · exact matchingIndicator_le_one _
    · intro e he hne
      by_contra h0
      have hpos : e ∈ M.edgeSet := by
        by_contra hnot; exact h0 (matchingIndicator_of_notMem hnot)
      obtain ⟨u, hu, he_eq⟩ := mem_edgeSet_and_mem_iff_adj.mp ⟨hpos, (mem_incidenceFinset.mp he).2⟩
      exact hne (he_eq.trans (by rw [hM.eq_of_adj_left hu hw]))
    · intro hnot; exact (hnot hmem).elim
  · refine (Finset.sum_eq_zero fun e he ↦ ?_).trans_le zero_le_one
    rw [matchingIndicator_eq_zero_iff]
    intro hmem
    obtain ⟨u, hu, _⟩ := mem_edgeSet_and_mem_iff_adj.mp ⟨hmem, (mem_incidenceFinset.mp he).2⟩
    exact hv (M.mem_support.mpr ⟨u, hu⟩)

/-- Every matching indicator `matchingIndicator G M` lies in `G.fractionalMatchingPolytope`. -/
theorem matchingIndicator_mem_fractionalMatchingPolytope {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : G.Subgraph} (hM : M.IsMatching) :
    matchingIndicator G M ∈ G.fractionalMatchingPolytope := by
  rw [SimpleGraph.mem_fractionalMatchingPolytope_iff_sum_incidenceFinset]
  exact ⟨matchingIndicator_nonneg, matchingIndicator_le_one,
    sum_incidenceFinset_matchingIndicator_le_one hM⟩

private lemma convex_fractionalMatchingPolytope {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Convex ℝ G.fractionalMatchingPolytope := by
  intro x hx y hy a b ha hb hab
  rw [SimpleGraph.mem_fractionalMatchingPolytope_iff_sum_incidenceFinset] at hx hy ⊢
  refine ⟨fun e ↦ by simp; nlinarith [hx.1 e, hy.1 e],
    fun e ↦ by simp; nlinarith [hx.2.1 e, hy.2.1 e], fun v ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [hx.2.2 v, hy.2.2 v]

/-- `matchingPolytope G` is contained in `G.fractionalMatchingPolytope`. -/
theorem matchingPolytope_subset_fractionalMatchingPolytope {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    matchingPolytope G ⊆ G.fractionalMatchingPolytope :=
  convexHull_min (fun _ ⟨_, hM, h⟩ ↦ h ▸ matchingIndicator_mem_fractionalMatchingPolytope hM)
    (convex_fractionalMatchingPolytope G)

/-- Total edge weight of a subgraph `M : G.Subgraph` under `W : G.edgeSet → A`. -/
noncomputable def matchingWeight {V A : Type*} [AddCommMonoid A] {G : SimpleGraph V}
    [Fintype G.edgeSet] (W : G.edgeSet → A) (M : G.Subgraph) : A :=
  ∑ e : G.edgeSet, @ite A (e.1 ∈ M.edgeSet) (Classical.propDecidable _) (W e) 0

lemma matchingWeight_def {V A : Type*} [AddCommMonoid A] {G : SimpleGraph V}
    [Fintype G.edgeSet] (W : G.edgeSet → A) (M : G.Subgraph) :
    matchingWeight W M =
      ∑ e : G.edgeSet, @ite A (e.1 ∈ M.edgeSet) (Classical.propDecidable _) (W e) 0 := by
  rfl

theorem matchingWeight_eq_sum_ite {V A : Type*} [AddCommMonoid A] {G : SimpleGraph V}
    [Fintype G.edgeSet] (W : G.edgeSet → A) (M : G.Subgraph) [DecidablePred (· ∈ M.edgeSet)] :
    matchingWeight W M = ∑ e : G.edgeSet, if e.1 ∈ M.edgeSet then W e else 0 := by
  rw [matchingWeight_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : e.1 ∈ M.edgeSet <;> simp [h]

/-- Two distinct matchings `M₁ ≠ M₂` are adjacent on `matchingPolytope G` if the closed segment
`[x_{M₁}, x_{M₂}]` is an extreme 1-face of `matchingPolytope G`. -/
def AdjacentOnMatchingPolytope {V : Type*} (G : SimpleGraph V) (M₁ M₂ : G.Subgraph) : Prop :=
  M₁.IsMatching ∧ M₂.IsMatching ∧ M₁ ≠ M₂ ∧
    IsExtreme ℝ (matchingPolytope G) (segment ℝ (matchingIndicator G M₁) (matchingIndicator G M₂))

lemma adjacentOnMatchingPolytope_def {V : Type*} (G : SimpleGraph V) (M₁ M₂ : G.Subgraph) :
    AdjacentOnMatchingPolytope G M₁ M₂ ↔
      M₁.IsMatching ∧ M₂.IsMatching ∧ M₁ ≠ M₂ ∧
        IsExtreme ℝ (matchingPolytope G)
          (segment ℝ (matchingIndicator G M₁) (matchingIndicator G M₂)) := Iff.rfl

theorem AdjacentOnMatchingPolytope.symm {V : Type*} {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h : AdjacentOnMatchingPolytope G M₁ M₂) : AdjacentOnMatchingPolytope G M₂ M₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by simpa [segment_symm] using h.2.2.2⟩

theorem adjacentOnMatchingPolytope_iff_segment_extreme {V : Type*} {G : SimpleGraph V}
    {M₁ M₂ : G.Subgraph} :
    AdjacentOnMatchingPolytope G M₁ M₂ ↔
      M₁.IsMatching ∧ M₂.IsMatching ∧ M₁ ≠ M₂ ∧
        (∀ z ∈ segment ℝ (matchingIndicator G M₁) (matchingIndicator G M₂),
          ∀ a ∈ matchingPolytope G, ∀ b ∈ matchingPolytope G, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          z = (1 - t) • a + t • b →
          a ∈ segment ℝ (matchingIndicator G M₁) (matchingIndicator G M₂) ∧
          b ∈ segment ℝ (matchingIndicator G M₁) (matchingIndicator G M₂)) := by
  constructor
  · rintro ⟨h1, h2, hne, hext⟩
    refine ⟨h1, h2, hne, fun z hz a ha b hb t ht hzab ↦ ?_⟩
    have hopen : z ∈ openSegment ℝ a b := ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, by ring, hzab.symm⟩
    exact ⟨hext.left_mem_of_mem_openSegment ha hb hz hopen,
      hext.right_mem_of_mem_openSegment ha hb hz hopen⟩
  · rintro ⟨h1, h2, hne, H⟩
    refine ⟨h1, h2, hne, ⟨(convex_convexHull ℝ _).segment_subset
      (matchingIndicator_mem_matchingPolytope h1) (matchingIndicator_mem_matchingPolytope h2),
      fun a ha b hb z hz hopen ↦ ?_⟩⟩
    obtain ⟨r, t, _, ht0, _, hzab⟩ := hopen
    have ht1 : t < 1 := by linarith
    have hr1 : r = 1 - t := by linarith
    exact (H z hz a ha b hb t ⟨ht0, ht1⟩ (by rw [← hzab, hr1])).1

/-! ### 2. Symmetric Difference of Matchings and Matching Sequences -/

private def subgraphOfEdgeSet {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V))
    (hS : S ⊆ G.edgeSet) : G.Subgraph where
  verts := {v | ∃ w, s(v, w) ∈ S}
  Adj v w := s(v, w) ∈ S
  adj_sub h := by simpa [SimpleGraph.mem_edgeSet] using hS h
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩

private lemma edgeSet_subgraphOfEdgeSet {V : Type*} (G : SimpleGraph V) {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) : (subgraphOfEdgeSet G S hS).edgeSet = S := by
  ext e; refine Sym2.ind (fun _ _ ↦ Iff.rfl) e

private lemma isMatching_subgraphOfEdgeSet {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) (huniq : ∀ v w₁ w₂, s(v, w₁) ∈ S → s(v, w₂) ∈ S → w₁ = w₂) :
    (subgraphOfEdgeSet G S hS).IsMatching := fun v ⟨w, hw⟩ ↦
  ⟨w, hw, fun w' hw' ↦ huniq v w' w hw' hw⟩

private lemma symmDiff_adj_iff {V : Type*} (H₁ H₂ : SimpleGraph V) (u v : V) :
    (H₁ ∆ H₂).Adj u v ↔ (H₁.Adj u v ∧ ¬ H₂.Adj u v) ∨ (H₂.Adj u v ∧ ¬ H₁.Adj u v) := by
  rw [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, SimpleGraph.sdiff_adj]

private lemma mem_symmDiff_edgeSet_iff {V : Type*} {G : SimpleGraph V} (M₁ M₂ : G.Subgraph)
    (e : Sym2 V) :
    e ∈ (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet ↔
      (e ∈ M₁.edgeSet ∧ e ∉ M₂.edgeSet) ∨ (e ∈ M₂.edgeSet ∧ e ∉ M₁.edgeSet) := by
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [SimpleGraph.mem_edgeSet, symmDiff_adj_iff, Subgraph.spanningCoe_adj,
    Subgraph.mem_edgeSet]

private lemma symmDiff_spanningCoe_le {V : Type*} {G : SimpleGraph V} (M₁ M₂ : G.Subgraph) :
    M₁.spanningCoe ∆ M₂.spanningCoe ≤ G := fun _ _ huv ↦ by
  rcases (symmDiff_adj_iff _ _ _ _).mp huv with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.adj_sub

private lemma symmDiff_isAlternating_left {V : Type*} {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching) :
    (M₁.spanningCoe ∆ M₂.spanningCoe).IsAlternating M₁.spanningCoe := by
  intro v w w' hne hvw hvw'
  rw [symmDiff_adj_iff] at hvw hvw'
  simp only [Subgraph.spanningCoe_adj] at hvw hvw' ⊢
  rcases hvw with ⟨h1w, _⟩ | ⟨h2w, h1w⟩
  · exact ⟨fun _ h1w' ↦ hne (h₁.eq_of_adj_left h1w h1w'), fun _ ↦ h1w⟩
  · refine ⟨fun h1w'' ↦ (h1w h1w'').elim, fun nh1w' ↦ ?_⟩
    rcases hvw' with ⟨h1w', _⟩ | ⟨h2w', _⟩
    · exact (nh1w' h1w').elim
    · exact (hne (h₂.eq_of_adj_left h2w h2w')).elim

private lemma matching_neighborSet_finite_and_ncard_le_one {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    (M.neighborSet v).Finite ∧ (M.neighborSet v).ncard ≤ 1 := by
  by_cases hne : (M.neighborSet v).Nonempty
  · obtain ⟨w, hw⟩ := hne
    have heq : M.neighborSet v = {w} :=
      Set.ext fun u ↦ ⟨fun hu ↦ hM.eq_of_adj_left hu hw, fun hu ↦ hu ▸ hw⟩
    rw [heq, Set.ncard_singleton]; exact ⟨Set.finite_singleton w, le_rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact ⟨Set.finite_empty, zero_le_one⟩

private lemma symmDiff_neighborSet_ncard_le_two {V : Type*} {G : SimpleGraph V}
    {M₁ M₂ : G.Subgraph} (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching) (v : V) :
    ((M₁.spanningCoe ∆ M₂.spanningCoe).neighborSet v).ncard ≤ 2 := by
  have hsub : (M₁.spanningCoe ∆ M₂.spanningCoe).neighborSet v ⊆
      M₁.neighborSet v ∪ M₂.neighborSet v := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborSet, symmDiff_adj_iff] at hw
    exact hw.imp And.left And.left
  obtain ⟨hf1, hc1⟩ := matching_neighborSet_finite_and_ncard_le_one h₁ v
  obtain ⟨hf2, hc2⟩ := matching_neighborSet_finite_and_ncard_le_one h₂ v
  exact (Set.ncard_le_ncard hsub (hf1.union hf2)).trans
    ((Set.ncard_union_le _ _).trans (by omega))

/-- Predicate that `M₁ ≠ M₂` are matchings in `G` whose symmetric difference
`M₁.spanningCoe ∆ M₂.spanningCoe` is nonempty and consists of a single connected component on its
edge endpoints. -/
def SymmDiffSingleComponent {V : Type*} (G : SimpleGraph V) (M₁ M₂ : G.Subgraph) : Prop :=
  M₁.IsMatching ∧ M₂.IsMatching ∧ M₁ ≠ M₂ ∧
    ∀ u₁ v₁ u₂ v₂,
      (M₁.spanningCoe ∆ M₂.spanningCoe).Adj u₁ v₁ →
      (M₁.spanningCoe ∆ M₂.spanningCoe).Adj u₂ v₂ →
      (M₁.spanningCoe ∆ M₂.spanningCoe).Reachable u₁ u₂

lemma symmDiffSingleComponent_def {V : Type*} (G : SimpleGraph V) (M₁ M₂ : G.Subgraph) :
    SymmDiffSingleComponent G M₁ M₂ ↔
      M₁.IsMatching ∧ M₂.IsMatching ∧ M₁ ≠ M₂ ∧
        ∀ u₁ v₁ u₂ v₂,
          (M₁.spanningCoe ∆ M₂.spanningCoe).Adj u₁ v₁ →
          (M₁.spanningCoe ∆ M₂.spanningCoe).Adj u₂ v₂ →
          (M₁.spanningCoe ∆ M₂.spanningCoe).Reachable u₁ u₂ := Iff.rfl

theorem SymmDiffSingleComponent.symm {V : Type*} {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h : SymmDiffSingleComponent G M₁ M₂) : SymmDiffSingleComponent G M₂ M₁ := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, fun u₁ v₁ u₂ v₂ h1 h2 ↦ ?_⟩
  rw [symmDiff_comm] at h1 h2 ⊢; exact h.2.2.2 u₁ v₁ u₂ v₂ h1 h2

private lemma getElem_edges_eq_mk_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.length),
      p.edges[i]'(by simpa [Walk.length_edges] using hi) = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil, _, hi => by cases hi
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ p, i + 1, hi => by
    simpa [Walk.edges_cons, Walk.getVert_cons_succ] using
      getElem_edges_eq_mk_getVert p i (Nat.lt_of_succ_lt_succ hi)

private lemma getElem_eq_mk_getVert_of_edges_eq {V : Type*} {G : SimpleGraph V}
    {es : List G.edgeSet} {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hpe : p.edges = es.map Subtype.val) (i : ℕ) (hi : i < es.length) :
    (es[i]'hi).1 = s(p.getVert i, p.getVert (i + 1)) := by
  have hlen : p.length = es.length := by
    simpa [Walk.length_edges] using congrArg List.length hpe
  have h1 : (es.map Subtype.val)[i]'(by simpa) = (es[i]'hi).1 := List.getElem_map Subtype.val
  have h2 : p.edges[i]'(by simpa [Walk.length_edges, hlen]) =
      s(p.getVert i, p.getVert (i + 1)) := getElem_edges_eq_mk_getVert p i (by omega)
  calc (es[i]'hi).1 = (es.map Subtype.val)[i]'(by simpa) := h1.symm
    _ = p.edges[i]'(by simpa [Walk.length_edges, hlen]) := by simp [hpe]
    _ = s(p.getVert i, p.getVert (i + 1)) := h2

private lemma mem_symmDiff_edgeSet_of_ne {V : Type*} {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching) (hne : M₁ ≠ M₂) :
    (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet.Nonempty := by
  by_contra hempty
  apply hne
  apply Subgraph.IsMatching.injOn_edgeSet h₁ h₂
  ext e
  have hnot : e ∉ (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet := fun h ↦ hempty ⟨e, h⟩
  rw [mem_symmDiff_edgeSet_iff] at hnot
  tauto

private lemma isMatchingSequence_length_even_of_cycle {V : Type*} {G : SimpleGraph V}
    {M₁ M₂ : G.Subgraph} (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching)
    {u : V} {p : (M₁.spanningCoe ∆ M₂.spanningCoe).Walk u u} (hpc : p.IsCycle) :
    Even p.length := by
  let H := M₁.spanningCoe ∆ M₂.spanningCoe
  have halt := symmDiff_isAlternating_left h₁ h₂
  have haltStep : ∀ i, i + 1 < p.length →
      (M₁.Adj (p.getVert i) (p.getVert (i + 1)) ↔
        ¬ M₁.Adj (p.getVert (i + 1)) (p.getVert (i + 1 + 1))) := fun i hi ↦ by
    have h1 : H.Adj (p.getVert (i + 1)) (p.getVert i) := (p.adj_getVert_succ (by omega)).symm
    have h2 : H.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := p.adj_getVert_succ hi
    have hne : p.getVert i ≠ p.getVert (i + 2) := by
      simpa using hpc.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega)
    simpa [M₁.adj_comm] using halt hne h1 h2
  have hpar : ∀ i, i < p.length →
      (M₁.Adj (p.getVert i) (p.getVert (i + 1)) ↔
        if Even i then M₁.Adj (p.getVert 0) (p.getVert 1)
        else ¬ M₁.Adj (p.getVert 0) (p.getVert 1)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hs := haltStep i hi
      by_cases he : Even i
      · have ho : ¬ Even (i + 1) := Nat.even_add_one.not.mpr (not_not.mpr he)
        simp only [he, ↓reduceIte] at ih'; simp only [ho, ↓reduceIte]; tauto
      · have he1 : Even (i + 1) := Nat.even_add_one.mpr he
        simp only [he, ↓reduceIte] at ih'; simp only [he1, ↓reduceIte]; tauto
  have hlen3 : 3 ≤ p.length := hpc.three_le_length
  have hlast : M₁.Adj (p.getVert (p.length - 1)) (p.getVert p.length) ↔
      ¬ M₁.Adj (p.getVert 0) (p.getVert 1) := by
    have h1 : H.Adj u (p.getVert 1) := by simpa using p.adj_getVert_succ (by omega : 0 < p.length)
    have h2 : H.Adj u (p.getVert (p.length - 1)) := by
      have ha := (p.adj_getVert_succ (by omega : p.length - 1 < p.length)).symm
      simpa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] using ha
    have hne : p.getVert 1 ≠ p.getVert (p.length - 1) := by
      simpa [Walk.snd, Walk.penultimate] using hpc.snd_ne_penultimate
    have ha := halt hne h1 h2
    simp only [Subgraph.spanningCoe_adj] at ha
    rw [p.getVert_zero, p.getVert_length, M₁.adj_comm _ u]
    exact iff_not_comm.mp ha
  have hp1 := hpar (p.length - 1) (by omega)
  rw [show p.length - 1 + 1 = p.length by omega, hlast] at hp1
  by_cases he : Even (p.length - 1)
  · simp only [he, ↓reduceIte] at hp1; tauto
  · by_cases hp : Even p.length
    · exact hp
    · exfalso; apply he; rw [Nat.even_sub (by omega)]; simp [hp]

private lemma symmDiff_evenEdges_oddEdges_of_seq {V : Type*} {G : SimpleGraph V}
    {es : List G.edgeSet} (hes : G.IsMatchingSequence es) :
    ∃ M₁ M₂ : G.Subgraph, M₁.IsMatching ∧ M₂.IsMatching ∧ M₁ ≠ M₂ ∧
      (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet = {e | e ∈ es.map Subtype.val} ∧
      ∀ i (hi : i < es.length),
        (Even i → (es[i]'hi).1 ∈ M₁.edgeSet ∧ (es[i]'hi).1 ∉ M₂.edgeSet) ∧
        (Odd i → (es[i]'hi).1 ∈ M₂.edgeSet ∧ (es[i]'hi).1 ∉ M₁.edgeSet) := by
  let S₁ : Set (Sym2 V) := {e | ∃ (i : ℕ) (hi : i < es.length), Even i ∧ (es[i]'hi).1 = e}
  let S₂ : Set (Sym2 V) := {e | ∃ (i : ℕ) (hi : i < es.length), Odd i ∧ (es[i]'hi).1 = e}
  have hS₁ : S₁ ⊆ G.edgeSet := by rintro e ⟨i, hi, _, rfl⟩; exact (es[i]'hi).2
  have hS₂ : S₂ ⊆ G.edgeSet := by rintro e ⟨i, hi, _, rfl⟩; exact (es[i]'hi).2
  have hidx_inj : ∀ i j (hi : i < es.length) (hj : j < es.length),
      (es[i]'hi).1 = (es[j]'hj).1 → i = j := fun i j hi hj heq ↦
    (List.Nodup.getElem_inj_iff hes.nodup).mp (Subtype.ext heq)
  have huniq : ∀ (parity : ℕ → Prop),
      (∀ i j (hi : i < es.length) (hj : j < es.length), parity i → parity j →
        (∃ v, v ∈ (es[i]'hi).1 ∧ v ∈ (es[j]'hj).1) → i = j) →
      ∀ S : Set (Sym2 V), S = {e | ∃ (i : ℕ) (hi : i < es.length), parity i ∧ (es[i]'hi).1 = e} →
      ∀ v w₁ w₂, s(v, w₁) ∈ S → s(v, w₂) ∈ S → w₁ = w₂ := by
    intro parity hpar S hS v w₁ w₂ hw₁ hw₂
    rw [hS] at hw₁ hw₂
    rcases hw₁ with ⟨i, hi, hpi, hei⟩; rcases hw₂ with ⟨j, hj, hpj, hej⟩
    have hij := hpar i j hi hj hpi hpj ⟨v, hei ▸ Sym2.mem_mk_left v w₁, hej ▸ Sym2.mem_mk_left v w₂⟩
    subst hij
    rcases Sym2.eq_iff.mp (hei.symm.trans hej) with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  have hpar_aux : ∀ (parity : ℕ → Prop), (∀ a b, parity a → parity b → a % 2 = b % 2) →
      ∀ i j (hi : i < es.length) (hj : j < es.length), parity i → parity j →
      (∃ v, v ∈ (es[i]'hi).1 ∧ v ∈ (es[j]'hj).1) → i = j := by
    intro parity hmod i j hi hj hpi hpj ⟨v, hvi, hvj⟩
    have hij_mod := hmod i j hpi hpj
    rcases (isMatchingSequence_iff G es).mp hes with
        ⟨u₀, v₀, p, hp, _, heq⟩ | ⟨u₀, p, hpc, heven, heq⟩
    · have hlen : es.length = p.length := by
        simpa [Walk.length_edges] using congrArg List.length heq
      rw [getElem_eq_mk_getVert_of_edges_eq heq.symm i hi, Sym2.mem_iff] at hvi
      rw [getElem_eq_mk_getVert_of_edges_eq heq.symm j hj, Sym2.mem_iff] at hvj
      rcases hvi with rfl | rfl <;> rcases hvj with hv | hv
      · exact hp.getVert_injOn (by simp; omega) (by simp; omega) hv
      · have := hp.getVert_injOn (by simp; omega) (by simp; omega) hv; omega
      · have := hp.getVert_injOn (by simp; omega) (by simp; omega) hv; omega
      · have := hp.getVert_injOn (by simp; omega) (by simp; omega) hv; omega
    · have hlen : es.length = p.length := by
        simpa [Walk.length_edges] using congrArg List.length heq
      have hlen3 : 3 ≤ p.length := hpc.three_le_length
      have hstep : ∀ r (hr : r < es.length), v ∈ (es[r]'hr).1 →
          v = p.getVert r ∨ (r + 1 < p.length ∧ v = p.getVert (r + 1)) ∨
          (r + 1 = p.length ∧ v = p.getVert 0) := fun r hr hvr ↦ by
        rw [getElem_eq_mk_getVert_of_edges_eq heq.symm r hr, Sym2.mem_iff] at hvr
        rcases hvr with h | h
        · exact Or.inl h
        · by_cases hlt : r + 1 < p.length
          · exact Or.inr (Or.inl ⟨hlt, h⟩)
          · have heqp : r + 1 = p.length := by omega
            rw [heqp, p.getVert_length, ← p.getVert_zero] at h
            exact Or.inr (Or.inr ⟨heqp, h⟩)
      obtain ⟨m, hm⟩ := heven
      rcases hstep i hi hvi with hvi' | ⟨hi_lt, hvi'⟩ | ⟨hi_eq, hvi'⟩ <;>
        rcases hstep j hj hvj with hvj' | ⟨hj_lt, hvj'⟩ | ⟨hj_eq, hvj'⟩ <;>
        first
        | omega
        | (have := hpc.getVert_injOn' (show _ ≤ p.length - 1 by omega)
            (show _ ≤ p.length - 1 by omega) (hvi'.symm.trans hvj'); omega)
  have hm₁ := isMatching_subgraphOfEdgeSet hS₁
    (huniq Even (hpar_aux Even fun _ _ ⟨_, _⟩ ⟨_, _⟩ ↦ by omega) S₁ rfl)
  have hm₂ := isMatching_subgraphOfEdgeSet hS₂
    (huniq Odd (hpar_aux Odd fun _ _ ⟨_, _⟩ ⟨_, _⟩ ↦ by omega) S₂ rfl)
  refine ⟨subgraphOfEdgeSet G S₁ hS₁, subgraphOfEdgeSet G S₂ hS₂, hm₁, hm₂, ?_, ?_, ?_⟩
  · intro heq
    have h0pos : 0 < es.length := List.length_pos_of_ne_nil hes.ne_nil
    have he0 : (es[0]'h0pos).1 ∈ (subgraphOfEdgeSet G S₁ hS₁).edgeSet := by
      rw [edgeSet_subgraphOfEdgeSet]; exact ⟨0, h0pos, Even.zero, rfl⟩
    rw [heq, edgeSet_subgraphOfEdgeSet] at he0
    rcases he0 with ⟨j, hj, ho, hje⟩
    obtain rfl := hidx_inj j 0 hj h0pos hje
    exact Nat.not_odd_zero ho
  · ext e
    rw [mem_symmDiff_edgeSet_iff, edgeSet_subgraphOfEdgeSet, edgeSet_subgraphOfEdgeSet]
    constructor
    · rintro (⟨⟨i, hi, _, rfl⟩, _⟩ | ⟨⟨i, hi, _, rfl⟩, _⟩) <;>
        exact List.mem_map.mpr ⟨es[i], List.getElem_mem hi, rfl⟩
    · intro he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
      rcases Nat.even_or_odd i with heven | hodd
      · refine Or.inl ⟨⟨i, hi, heven, rfl⟩, fun ⟨j, hj, hjo, heq⟩ ↦ ?_⟩
        obtain rfl := hidx_inj j i hj hi heq; exact (Nat.not_odd_iff_even.mpr heven) hjo
      · refine Or.inr ⟨⟨i, hi, hodd, rfl⟩, fun ⟨j, hj, hje, heq⟩ ↦ ?_⟩
        obtain rfl := hidx_inj j i hj hi heq; exact (Nat.not_even_iff_odd.mpr hodd) hje
  · intro i hi
    rw [edgeSet_subgraphOfEdgeSet, edgeSet_subgraphOfEdgeSet]
    refine ⟨fun heven ↦ ⟨⟨i, hi, heven, rfl⟩, fun ⟨j, hj, hjo, heq⟩ ↦ ?_⟩,
      fun hodd ↦ ⟨⟨i, hi, hodd, rfl⟩, fun ⟨j, hj, hje, heq⟩ ↦ ?_⟩⟩
    · obtain rfl := hidx_inj j i hj hi heq; exact (Nat.not_odd_iff_even.mpr heven) hjo
    · obtain rfl := hidx_inj j i hj hi heq; exact (Nat.not_even_iff_odd.mpr hodd) hje

private lemma symmDiff_singleComponent_of_eq_edgeSeq {V : Type*} {G : SimpleGraph V}
    {M₁ M₂ : G.Subgraph} (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching)
    {es : List G.edgeSet} (hes : G.IsMatchingSequence es)
    (heq : (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet = {e | e ∈ es.map Subtype.val}) :
    SymmDiffSingleComponent G M₁ M₂ := by
  let H := M₁.spanningCoe ∆ M₂.spanningCoe
  have hne : M₁ ≠ M₂ := fun hM ↦ by
    have he0 : (es.head hes.ne_nil).1 ∈ H.edgeSet := by
      rw [heq]; exact List.mem_map.mpr ⟨es.head hes.ne_nil, List.head_mem hes.ne_nil, rfl⟩
    rw [show H = M₁.spanningCoe ∆ M₂.spanningCoe from rfl, hM, symmDiff_self,
      SimpleGraph.edgeSet_bot] at he0
    exact he0
  refine ⟨h₁, h₂, hne, fun u₁ v₁ u₂ v₂ h1 h2 ↦ ?_⟩
  have hwalk_reach : ∀ {a b : V} (p : G.Walk a b), (∀ e ∈ p.edges, e ∈ H.edgeSet) →
      ∀ x ∈ p.support, ∀ y ∈ p.support, H.Reachable x y := fun p hp x hx y hy ↦ by
    let pH : H.Walk _ _ := p.transfer H hp
    exact pH.reachable_of_mem_support (by simpa [pH, Walk.support_transfer] using hx)
      (by simpa [pH, Walk.support_transfer] using hy)
  have hedges_in_H : ∀ e, e ∈ es.map Subtype.val → e ∈ H.edgeSet := fun _ he' ↦ heq ▸ he'
  have hm1 : s(u₁, v₁) ∈ H.edgeSet := h1
  have hm2 : s(u₂, v₂) ∈ H.edgeSet := h2
  rw [heq] at hm1 hm2
  rcases (isMatchingSequence_iff G es).mp hes with
      ⟨_, _, p, _, _, hpe⟩ | ⟨_, p, _, _, hpe⟩ <;>
    · rw [hpe] at hm1 hm2 hedges_in_H
      exact hwalk_reach p hedges_in_H u₁ (p.fst_mem_support_of_mem_edges hm1)
        u₂ (p.fst_mem_support_of_mem_edges hm2)

private lemma extendPath_to_degree_one {V : Type*} [Finite V] {H : SimpleGraph V}
    (hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ 2) {v₀ : V} (hv₀ : (H.neighborSet v₀).ncard = 1)
    {u : V} (p : H.Walk v₀ u) (hp : p.IsPath) (hnp : ¬ p.Nil) :
    ∃ (v₁ : V) (q : H.Walk v₀ v₁), q.IsPath ∧ ¬ q.Nil ∧ (H.neighborSet v₁).ncard = 1 ∧
      ∀ x ∈ q.support, ∀ y, H.Adj x y → q.toSubgraph.Adj x y := by
  classical
  have hinternal : ∀ x ∈ p.support, x ≠ u → ∀ y, H.Adj x y → p.toSubgraph.Adj x y := by
    intro x hx hxu y hxy
    have hsub_deg : (p.toSubgraph.neighborSet x).ncard = (H.neighborSet x).ncard := by
      rcases eq_or_ne x v₀ with rfl | hxv0
      · rw [hp.neighborSet_toSubgraph_startpoint hnp, Set.ncard_singleton, hv₀]
      · obtain ⟨i, hi_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx
        have hi0 : i ≠ 0 := fun h0 ↦ hxv0 (by simpa [h0] using hi_eq.symm)
        have hi_lt : i < p.length := by
          by_contra hge
          have heq : i = p.length := by omega
          rw [heq, p.getVert_length] at hi_eq; exact hxu hi_eq.symm
        have h2 := hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hi_lt
        rw [hi_eq] at h2
        have hle := hdeg x
        have hcard := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset x) (Set.toFinite _)
        omega
    have heq_set := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
      (le_of_eq hsub_deg.symm) (Set.toFinite _)
    have hy : y ∈ p.toSubgraph.neighborSet x := by rw [heq_set]; exact hxy
    exact hy
  have hpen : p.penultimate ∈ H.neighborSet u :=
    ((Walk.toSubgraph_adj_penultimate p hnp).symm.adj_sub : H.Adj u p.penultimate)
  have hcard_ge : 1 ≤ (H.neighborSet u).ncard := by
    simpa [Set.ncard_singleton] using Set.ncard_le_ncard
      (Set.singleton_subset_iff.mpr hpen) (Set.toFinite _)
  have hcard_le := hdeg u
  rcases Nat.lt_or_eq_of_le hcard_ge with hgt1 | heq1
  · obtain ⟨w, hw_mem, hne_pen⟩ := (H.neighborSet u).exists_ne_of_one_lt_ncard
      (by omega : 1 < (H.neighborSet u).ncard) p.penultimate
    have huw : H.Adj u w := hw_mem
    have hw_notMem : w ∉ p.support := fun hws ↦ by
      have hadj_sub : p.toSubgraph.Adj w u := hinternal w hws huw.ne.symm u huw.symm
      rw [Walk.adj_toSubgraph_iff_mem_edges, Sym2.eq_swap] at hadj_sub
      exact hne_pen (hp.eq_penultimate_of_mem_edges hadj_sub)
    exact extendPath_to_degree_one hdeg hv₀ (p.concat huw) (hp.concat hw_notMem huw)
      (by simp [Walk.not_nil_iff_lt_length])
  · refine ⟨u, p, hp, hnp, heq1.symm, fun x hx y hxy ↦ ?_⟩
    rcases eq_or_ne x u with rfl | hxu
    · have heq_set : ({p.penultimate} : Set V) = H.neighborSet x :=
        Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hpen)
          (by rw [Set.ncard_singleton, ← heq1]) (Set.toFinite _)
      have hy_mem : y ∈ ({p.penultimate} : Set V) := by rw [heq_set]; exact hxy
      obtain rfl : y = p.penultimate := hy_mem
      exact (Walk.toSubgraph_adj_penultimate p hnp).symm
    · exact hinternal x hx hxu y hxy
termination_by Nat.card V - p.length
decreasing_by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have hlt : (p.concat huw).length < Fintype.card V := (hp.concat hw_notMem huw).length_lt
  have hlen : (p.concat huw).length = p.length + 1 := by simp
  rw [hlen] at hlt ⊢
  omega

private lemma edges_mapLe {V : Type*} {H G : SimpleGraph V} {u v : V}
    (h : H ≤ G) (p : H.Walk u v) : (p.mapLe h).edges = p.edges := by
  change (p.map _).edges = p.edges; rw [Walk.edges_map]; simp

private lemma exists_isMatchingSequence_of_symmDiff_singleComponent {V : Type*} [Finite V]
    {G : SimpleGraph V} {M₁ M₂ : G.Subgraph} (h : SymmDiffSingleComponent G M₁ M₂) :
    ∃ es : List G.edgeSet, G.IsMatchingSequence es ∧
      (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet = {e | e ∈ es.map Subtype.val} := by
  classical
  rcases h with ⟨h₁, h₂, hne, hconn⟩
  let H := M₁.spanningCoe ∆ M₂.spanningCoe
  have hne_edges : H.edgeSet.Nonempty := mem_symmDiff_edgeSet_of_ne h₁ h₂ hne
  have hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ 2 := symmDiff_neighborSet_ncard_le_two h₁ h₂
  by_cases hdeg1 : ∃ v₀ : V, (H.neighborSet v₀).ncard = 1
  · obtain ⟨v₀, hv₀⟩ := hdeg1
    obtain ⟨w₀, hw₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (H.neighborSet v₀).ncard ≠ 0)
    have hv₀w₀ : H.Adj v₀ w₀ := hw₀
    let p₀ : H.Walk v₀ w₀ := hv₀w₀.toWalk
    obtain ⟨v₁, q, hqp, hqnp, _, hq_closed⟩ := extendPath_to_degree_one hdeg hv₀ p₀
      (Walk.IsPath.of_adj hv₀w₀) (by simp [p₀])
    have hreach_supp : ∀ x y, H.Reachable x y → x ∈ q.support → y ∈ q.support := by
      intro x y ⟨r⟩
      induction r with
      | nil => exact id
      | cons hxy _ ih =>
        exact fun hx ↦ ih (Walk.mem_support_of_adj_toSubgraph (hq_closed _ hx _ hxy).symm)
    have hedges_eq : q.edgeSet = H.edgeSet := by
      ext e
      refine ⟨fun he ↦ q.edges_subset_edgeSet he, fun he ↦ ?_⟩
      refine Sym2.ind (fun a b hab ↦ ?_) e he
      have ha_supp := hreach_supp v₀ a (hconn v₀ w₀ a b hv₀w₀ hab) (Walk.start_mem_support q)
      exact (Walk.adj_toSubgraph_iff_mem_edges).mp (hq_closed a ha_supp b hab)
    let qG : G.Walk v₀ v₁ := q.mapLe (symmDiff_spanningCoe_le M₁ M₂)
    refine ⟨qG.edgeSeq, IsMatchingSequence.of_isPath (hqp.mapLe _) (by simpa [qG] using hqnp), ?_⟩
    rw [qG.map_val_edgeSeq, edges_mapLe, ← hedges_eq]; rfl
  · push Not at hdeg1
    have hcyc : H.IsCycles := fun v hv ↦ by
      have hpos := Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem hv.some_mem (Set.toFinite _))
      have hle := hdeg v; have hne1 := hdeg1 v; omega
    obtain ⟨e₀, he₀⟩ := hne_edges
    have hv₀w₀_ex : ∃ v₀ w₀, H.Adj v₀ w₀ := Sym2.ind (fun a b hab ↦ ⟨a, b, hab⟩) e₀ he₀
    obtain ⟨v₀, w₀, hv₀w₀⟩ := hv₀w₀_ex
    obtain ⟨p, hpc, hp_verts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := H.connectedComponentMk v₀) (by simp) ⟨w₀, hv₀w₀⟩
    have hedges_eq : p.edgeSet = H.edgeSet := by
      ext e
      refine ⟨fun he ↦ p.edges_subset_edgeSet he, fun he ↦ ?_⟩
      refine Sym2.ind (fun a b hab ↦ ?_) e he
      have ha_supp : a ∈ p.support := by
        rw [← p.mem_verts_toSubgraph, hp_verts, ConnectedComponent.mem_supp_iff,
          ConnectedComponent.eq]
        exact (hconn v₀ w₀ a b hv₀w₀ hab).symm
      have heq_set : p.toSubgraph.neighborSet a = H.neighborSet a :=
        Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset a)
          (by rw [hpc.ncard_neighborSet_toSubgraph_eq_two ha_supp]; exact hdeg a) (Set.toFinite _)
      have hadj : p.toSubgraph.Adj a b := by rw [← p.toSubgraph.mem_neighborSet, heq_set]; exact hab
      exact (Walk.adj_toSubgraph_iff_mem_edges).mp hadj
    let pG : G.Walk v₀ v₀ := p.mapLe (symmDiff_spanningCoe_le M₁ M₂)
    refine ⟨pG.edgeSeq, IsMatchingSequence.of_isCycle (hpc.mapLe _)
      (by simpa [pG] using isMatchingSequence_length_even_of_cycle h₁ h₂ hpc), ?_⟩
    rw [pG.map_val_edgeSeq, edges_mapLe, ← hedges_eq]; rfl

/-! ### 3. Schrijver's Matching-Polytope Edge Theorem (Theorem 25.3) and Exposing Functionals -/

private lemma isExtreme_segment_of_exposing_functional {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching) (hne : M₁ ≠ M₂)
    (c : Sym2 V → ℝ) (α : ℝ)
    (hle : ∀ M : G.Subgraph, M.IsMatching →
      (∑ e ∈ G.edgeFinset, c e * matchingIndicator G M e) ≤ α)
    (heq : ∀ M : G.Subgraph, M.IsMatching →
      ((∑ e ∈ G.edgeFinset, c e * matchingIndicator G M e) = α ↔ M = M₁ ∨ M = M₂)) :
    AdjacentOnMatchingPolytope G M₁ M₂ := by
  let φ : (Sym2 V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ e ∈ G.edgeFinset, c e * x e
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hφ1 : φ (matchingIndicator G M₁) = α := (heq M₁ h₁).mpr (Or.inl rfl)
  have hφ2 : φ (matchingIndicator G M₂) = α := (heq M₂ h₂).mpr (Or.inr rfl)
  have hpoly_le : ∀ x ∈ matchingPolytope G, φ x ≤ α := fun x hx ↦ by
    rw [matchingPolytope_def, mem_convexHull_iff_exists_fintype] at hx
    rcases hx with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
    have hzx : ∀ i, φ (z i) ≤ α := fun i ↦ by
      rcases hz i with ⟨M, hM, hzi⟩; rw [← hzi]; exact hle M hM
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    calc ∑ i, w i * φ (z i) ≤ ∑ i, w i * α :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hzx i) (hw0 i)
      _ = (∑ i, w i) * α := (Finset.sum_mul _ _ _).symm
      _ = α := by rw [hw1, one_mul]
  have hpoly_eq_imp : ∀ x ∈ matchingPolytope G, φ x = α →
      x ∈ segment ℝ (matchingIndicator G M₁) (matchingIndicator G M₂) := fun x hx hfx ↦ by
    rw [matchingPolytope_def, mem_convexHull_iff_exists_fintype] at hx
    rcases hx with ⟨ι, _, w, z, hw0, hw1, hz, hcomb⟩
    have hsum : φ (∑ i, w i • z i) = ∑ i, w i * φ (z i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    have hdiff0 : ∑ i, w i * (α - φ (z i)) = 0 := by
      have hzx : φ (∑ i, w i • z i) = α := hcomb ▸ hfx
      rw [hsum] at hzx
      calc ∑ i, w i * (α - φ (z i))
          = (∑ i, w i) * α - ∑ i, w i * φ (z i) := by
            simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = α - α := by rw [hw1, one_mul, hzx]
        _ = 0 := sub_self α
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (hw0 i) (sub_nonneg.mpr <| by
        rcases hz i with ⟨M, hM, hzi⟩; rw [← hzi]; exact hle M hM)).mp hdiff0
    have hmem_seg : ∀ i, w i ≠ 0 →
        z i = matchingIndicator G M₁ ∨ z i = matchingIndicator G M₂ := fun i hwi ↦ by
      rcases mul_eq_zero.mp (hterm0 i (Finset.mem_univ i)) with h0 | h0
      · exact (hwi h0).elim
      · rcases hz i with ⟨M, hM, hzi⟩
        rw [← hzi] at h0 ⊢
        rcases (heq M hM).mp (sub_eq_zero.mp h0).symm with rfl | rfl <;> tauto
    classical
    let s₁ := (Finset.univ : Finset ι).filter fun i ↦ z i = matchingIndicator G M₁
    let a : ℝ := ∑ i ∈ s₁, w i
    let b : ℝ := ∑ i ∈ Finset.univ \ s₁, w i
    have hab1 : a + b = 1 := by
      simpa [a, b, add_comm] using
        (Finset.sum_sdiff (s₁ := s₁) (s₂ := Finset.univ) (f := w)
          (Finset.subset_univ _)).trans hw1
    have hsum_seg : a • matchingIndicator G M₁ + b • matchingIndicator G M₂ = x := by
      rw [← hcomb, ← Finset.sum_sdiff (s₁ := s₁) (s₂ := Finset.univ)
        (f := fun i ↦ w i • z i) (Finset.subset_univ _)]
      have hs₁_eq : ∑ i ∈ s₁, w i • z i = a • matchingIndicator G M₁ := by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], ← Finset.sum_smul]
      have hs₂_eq : ∑ i ∈ Finset.univ \ s₁, w i • z i = b • matchingIndicator G M₂ := by
        have hcongr : ∀ i ∈ Finset.univ \ s₁, w i • z i = w i • matchingIndicator G M₂ := by
          intro i hi
          have hnot : z i ≠ matchingIndicator G M₁ := fun h1 ↦
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          by_cases hwi : w i = 0
          · simp [hwi]
          · rw [(hmem_seg i hwi).resolve_left hnot]
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul]
      rw [hs₁_eq, hs₂_eq, add_comm]
    exact ⟨a, b, Finset.sum_nonneg fun _ _ ↦ hw0 _, Finset.sum_nonneg fun _ _ ↦ hw0 _,
      hab1, hsum_seg⟩
  rw [adjacentOnMatchingPolytope_iff_segment_extreme]
  refine ⟨h₁, h₂, hne, fun z hz a ha b hb t ht hzab ↦ ?_⟩
  have hfz : φ z = α := by
    rcases hz with ⟨r, s, _, _, hrs, rfl⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ1, hφ2, ← add_mul, hrs, one_mul]
  have hfa : φ a ≤ α := hpoly_le a ha
  have hfb : φ b ≤ α := hpoly_le b hb
  have hcomb : (1 - t) * φ a + t * φ b = α := by
    have := congrArg φ hzab.symm
    rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfz] at this
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  exact ⟨hpoly_eq_imp a ha (by nlinarith), hpoly_eq_imp b hb (by nlinarith)⟩

private lemma symmDiff_walk_step_M1 {V : Type*} {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching) {es : List G.edgeSet} (hes : G.IsMatchingSequence es)
    (hedges : (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet = {e | e ∈ es.map Subtype.val})
    {u₀ v₀ : V} {p : G.Walk u₀ v₀} (hpe : p.edges = es.map Subtype.val)
    {i : ℕ} (hi : i + 1 < es.length) :
    (es[i]'(by omega)).1 ∈ M₁.edgeSet ↔ (es[i + 1]'hi).1 ∉ M₁.edgeSet := by
  have he1 := getElem_eq_mk_getVert_of_edges_eq hpe i (by omega)
  have he2 := getElem_eq_mk_getVert_of_edges_eq hpe (i + 1) hi
  have hne_e : (es[i]'(by omega)).1 ≠ (es[i + 1]'hi).1 := fun heq' ↦ by
    have := (List.Nodup.getElem_inj_iff hes.nodup).mp (Subtype.ext heq'); omega
  have hne_v : p.getVert i ≠ p.getVert (i + 2) := fun heq' ↦
    hne_e (by rw [he1, he2, heq', Sym2.eq_swap])
  have he_in : ∀ k (hk : k < es.length),
      ((es[k]'hk).1 ∈ M₁.edgeSet ∧ (es[k]'hk).1 ∉ M₂.edgeSet) ∨
      ((es[k]'hk).1 ∈ M₂.edgeSet ∧ (es[k]'hk).1 ∉ M₁.edgeSet) := fun k hk ↦
    (mem_symmDiff_edgeSet_iff M₁ M₂ _).mp
      (hedges ▸ List.mem_map.mpr ⟨es[k], List.getElem_mem hk, rfl⟩)
  constructor
  · intro h11 h12
    rw [he1, Sym2.eq_swap, Subgraph.mem_edgeSet] at h11
    rw [he2, Subgraph.mem_edgeSet] at h12
    exact hne_v (h₁.eq_of_adj_left h11 h12)
  · intro hn12
    rcases he_in i (by omega) with ⟨h11, _⟩ | ⟨h21, _⟩
    · exact h11
    · rcases he_in (i + 1) hi with ⟨h12, _⟩ | ⟨h22, _⟩
      · exact (hn12 h12).elim
      · rw [he1, Sym2.eq_swap, Subgraph.mem_edgeSet] at h21
        rw [he2, Subgraph.mem_edgeSet] at h22
        exact (hne_v (h₂.eq_of_adj_left h21 h22)).elim

private lemma symmDiff_parity_from_zero {V : Type*} {G : SimpleGraph V}
    {es : List G.edgeSet} (h0pos : 0 < es.length) {M N : G.Subgraph}
    (hM : ∀ i (hi : i + 1 < es.length),
      (es[i]'(by omega)).1 ∈ M.edgeSet ↔ (es[i + 1]'hi).1 ∉ M.edgeSet)
    (hN : ∀ i (hi : i + 1 < es.length),
      (es[i]'(by omega)).1 ∈ N.edgeSet ↔ (es[i + 1]'hi).1 ∉ N.edgeSet) :
    (∀ i (hi : i < es.length), (es[i]'hi).1 ∈ M.edgeSet ↔ (es[i]'hi).1 ∈ N.edgeSet) ↔
      ((es[0]'h0pos).1 ∈ M.edgeSet ↔ (es[0]'h0pos).1 ∈ N.edgeSet) := by
  refine ⟨fun hall ↦ hall 0 h0pos, fun h0 i hi ↦ ?_⟩
  induction i with
  | zero => exact h0
  | succ j ih =>
    rw [← not_iff_not]
    exact ((hM j hi).symm.trans (ih (by omega))).trans (hN j hi)

private lemma exists_exposing_functional_of_symmDiff_singleComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M₁ M₂ : G.Subgraph}
    (h : SymmDiffSingleComponent G M₁ M₂) :
    ∃ (c : Sym2 V → ℝ) (α : ℝ),
      (∀ M : G.Subgraph, M.IsMatching →
        (∑ e ∈ G.edgeFinset, c e * matchingIndicator G M e) ≤ α) ∧
      (∀ M : G.Subgraph, M.IsMatching →
        ((∑ e ∈ G.edgeFinset, c e * matchingIndicator G M e) = α ↔ M = M₁ ∨ M = M₂)) := by
  classical
  obtain ⟨es, hes, hedges⟩ := exists_isMatchingSequence_of_symmDiff_singleComponent h
  rcases h with ⟨h₁, h₂, hne, hconn⟩
  let H := M₁.spanningCoe ∆ M₂.spanningCoe
  let U_int : Set V := {v | (H.neighborSet v).ncard = 2}
  let B : ℝ := (G.edgeFinset.card + 1 : ℝ)
  let degTerm : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v ↦ (if u ∈ U_int then 1 else 0) + (if v ∈ U_int then 1 else 0),
     fun u v ↦ add_comm _ _⟩
  let bonus : Sym2 V → ℝ := fun e ↦
    if e ∈ M₁.edgeSet ∧ e ∈ M₂.edgeSet then 1
    else if e ∈ M₁.edgeSet ∨ e ∈ M₂.edgeSet then 0
    else -1
  let c : Sym2 V → ℝ := fun e ↦ B * degTerm e + bonus e
  let E₁₂ : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e ∈ M₁.edgeSet ∧ e ∈ M₂.edgeSet
  let U_fin : Finset V := Finset.univ.filter fun v ↦ v ∈ U_int
  let α : ℝ := B * (U_fin.card : ℝ) + (E₁₂.card : ℝ)
  have hU_sat : ∀ v ∈ U_int, v ∈ M₁.support ∧ v ∈ M₂.support := by
    intro v hv
    obtain ⟨w₁, w₂, hne12, hset⟩ := Set.ncard_eq_two.mp (hv : (H.neighborSet v).ncard = 2)
    have hw₁ : H.Adj v w₁ := by rw [← H.mem_neighborSet, hset]; simp
    have hw₂ : H.Adj v w₂ := by rw [← H.mem_neighborSet, hset]; simp
    have halt := symmDiff_isAlternating_left h₁ h₂ hne12 hw₁ hw₂
    rw [symmDiff_adj_iff] at hw₁ hw₂; simp only [Subgraph.spanningCoe_adj] at hw₁ hw₂ halt
    rcases hw₁ with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact ⟨M₁.mem_support.mpr ⟨w₁, h1⟩, M₂.mem_support.mpr ⟨w₂, by tauto⟩⟩
    · exact ⟨M₁.mem_support.mpr ⟨w₂, by tauto⟩, M₂.mem_support.mpr ⟨w₁, h2⟩⟩
  have hdeg_eval : ∀ (M : G.Subgraph), M.IsMatching →
      (∑ e ∈ G.edgeFinset, degTerm e * matchingIndicator G M e) =
        ((U_fin.filter fun v ↦ v ∈ M.support).card : ℝ) := by
    intro M hM
    have hterm : ∀ e ∈ G.edgeFinset, degTerm e * matchingIndicator G M e =
        if e ∈ M.edgeSet then ∑ v ∈ U_fin, (if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) else 0 := by
      intro e heG
      by_cases heM : e ∈ M.edgeSet
      · rw [matchingIndicator_of_mem heM, mul_one, ite_eq_left_iff.mpr (fun h ↦ (h heM).elim)]
        refine Sym2.ind (fun a b hab ↦ ?_) e ((mem_edgeFinset).mp heG)
        have hne_ab : a ≠ b := G.ne_of_adj hab
        simp only [degTerm, Sym2.lift_mk, ← Finset.sum_filter]
        have hsub : (U_fin.filter fun v ↦ v ∈ s(a, b)) =
            (if a ∈ U_int then {a} else ∅) ∪ (if b ∈ U_int then {b} else ∅) := by
          ext v
          simp only [Finset.mem_filter, U_fin, Finset.mem_univ, true_and, Sym2.mem_iff,
            Finset.mem_union]
          constructor
          · rintro ⟨hv, rfl | rfl⟩ <;> simp [hv]
          · rintro (h | h)
            · split_ifs at h with ha
              · obtain rfl := Finset.mem_singleton.mp h; exact ⟨ha, Or.inl rfl⟩
              · exact (Finset.notMem_empty v h).elim
            · split_ifs at h with hb
              · obtain rfl := Finset.mem_singleton.mp h; exact ⟨hb, Or.inr rfl⟩
              · exact (Finset.notMem_empty v h).elim
        have hdisj : Disjoint (if a ∈ U_int then ({a} : Finset V) else ∅)
            (if b ∈ U_int then {b} else ∅) := by
          by_cases ha : a ∈ U_int <;> by_cases hb : b ∈ U_int <;> simp [ha, hb, hne_ab]
        rw [hsub, Finset.sum_union hdisj]
        by_cases ha : a ∈ U_int <;> by_cases hb : b ∈ U_int <;> simp [ha, hb]
      · rw [matchingIndicator_of_notMem heM, mul_zero, ite_eq_right_iff.mpr (fun h ↦ (heM h).elim)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_comm]
    have hinner : ∀ v ∈ U_fin, (∑ e ∈ G.edgeFinset.filter (· ∈ M.edgeSet),
        if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) = if v ∈ M.support then 1 else 0 := by
      intro v _
      by_cases hv : v ∈ M.support
      · obtain ⟨w, hw⟩ := M.mem_support.mp hv
        have he_mem : s(v, w) ∈ G.edgeFinset.filter (· ∈ M.edgeSet) :=
          Finset.mem_filter.mpr ⟨(mem_edgeFinset).mpr (M.adj_sub hw), hw⟩
        rw [Finset.sum_eq_single s(v, w)]
        · simp [hv]
        · intro e he hne_e
          rw [ite_eq_right_iff]; intro hve
          obtain ⟨u, hu, he_eq⟩ := mem_edgeSet_and_mem_iff_adj.mp
            ⟨(Finset.mem_filter.mp he).2, hve⟩
          exact (hne_e (he_eq.trans (by rw [hM.eq_of_adj_left hu hw]))).elim
        · intro hnot; exact (hnot he_mem).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        rw [ite_eq_right_iff]; intro hve
        exact (hv ((hM.support_eq_verts).symm ▸ M.mem_verts_of_mem_edge
          (Finset.mem_filter.mp he).2 hve)).elim
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hbonus_eval : ∀ M : G.Subgraph,
      (∑ e ∈ G.edgeFinset, bonus e * matchingIndicator G M e) ≤ (E₁₂.card : ℝ) ∧
      ((∑ e ∈ G.edgeFinset, bonus e * matchingIndicator G M e) = (E₁₂.card : ℝ) ↔
        (∀ e ∈ G.edgeSet, (e ∈ M₁.edgeSet ∧ e ∈ M₂.edgeSet → e ∈ M.edgeSet) ∧
          (e ∈ M.edgeSet → e ∈ M₁.edgeSet ∨ e ∈ M₂.edgeSet))) := fun M ↦ by
    have hterm_le : ∀ e ∈ G.edgeFinset, bonus e * matchingIndicator G M e ≤
        if e ∈ M₁.edgeSet ∧ e ∈ M₂.edgeSet then 1 else 0 := fun e _ ↦ by
      by_cases heM : e ∈ M.edgeSet
      · rw [matchingIndicator_of_mem heM, mul_one]; dsimp only [bonus]; split_ifs <;> norm_num
      · rw [matchingIndicator_of_notMem heM, mul_zero]; split_ifs <;> norm_num
    have hsum_E : (∑ e ∈ G.edgeFinset,
        (if e ∈ M₁.edgeSet ∧ e ∈ M₂.edgeSet then (1 : ℝ) else 0)) = (E₁₂.card : ℝ) := by
      rw [← Finset.sum_filter]; simp [E₁₂]
    refine ⟨hsum_E ▸ Finset.sum_le_sum hterm_le, ?_⟩
    rw [← hsum_E, Finset.sum_eq_sum_iff_of_le hterm_le]
    constructor
    · intro heq_all e heG
      have h1 := heq_all e ((mem_edgeFinset).mpr heG)
      refine ⟨fun h12 ↦ by_contra fun heM ↦ ?_, fun heM ↦ by_contra fun hnot ↦ ?_⟩
      · rw [matchingIndicator_of_notMem heM, mul_zero,
          ite_eq_left_iff.mpr (fun h ↦ (h h12).elim)] at h1
        norm_num at h1
      · rw [matchingIndicator_of_mem heM, mul_one] at h1
        dsimp only [bonus] at h1; simp only [not_or] at hnot; simp [hnot.1, hnot.2] at h1
    · intro hcond e heG
      have hce := hcond e ((mem_edgeFinset).mp heG)
      by_cases he12 : e ∈ M₁.edgeSet ∧ e ∈ M₂.edgeSet
      · rw [matchingIndicator_of_mem (hce.1 he12), mul_one]; simp [bonus, he12]
      · by_cases heM : e ∈ M.edgeSet
        · rw [matchingIndicator_of_mem heM, mul_one]; simp [bonus, he12, hce.2 heM]
        · rw [matchingIndicator_of_notMem heM, mul_zero]; simp [he12]
  have htotal : ∀ M : G.Subgraph, M.IsMatching →
      (∑ e ∈ G.edgeFinset, c e * matchingIndicator G M e) =
        B * ((U_fin.filter fun v ↦ v ∈ M.support).card : ℝ) +
          ∑ e ∈ G.edgeFinset, bonus e * matchingIndicator G M e := fun M hM ↦ by
    have hsplit : ∀ e ∈ G.edgeFinset, c e * matchingIndicator G M e =
        B * (degTerm e * matchingIndicator G M e) + bonus e * matchingIndicator G M e :=
      fun e _ ↦ by dsimp only [c]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hdeg_eval M hM]
  have hdeg := symmDiff_neighborSet_ncard_le_two h₁ h₂
  refine ⟨c, α, fun M hM ↦ ?_, fun M hM ↦ ?_⟩
  · rw [htotal M hM]
    have h1 : B * ((U_fin.filter fun v ↦ v ∈ M.support).card : ℝ) ≤ B * (U_fin.card : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
    linarith [(hbonus_eval M).1]
  · constructor
    · intro hEq
      rw [htotal M hM] at hEq
      have hcard_eq : (U_fin.filter fun v ↦ v ∈ M.support).card = U_fin.card := by
        by_contra hne_c
        have hltR : ((U_fin.filter fun v ↦ v ∈ M.support).card : ℝ) + 1 ≤ (U_fin.card : ℝ) := by
          exact_mod_cast Nat.lt_of_le_of_ne (Finset.card_filter_le _ _) hne_c
        have hbon_le := (hbonus_eval M).1
        have hE_le : (E₁₂.card : ℝ) ≤ (G.edgeFinset.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_filter_le _ _)
        have hBpos : (E₁₂.card : ℝ) < B := by dsimp only [B]; linarith
        have h1 : B * ((U_fin.filter fun v ↦ v ∈ M.support).card : ℝ) + B ≤ B * (U_fin.card : ℝ) :=
          (mul_le_mul_of_nonneg_left hltR (by positivity)).trans_eq' (by ring)
        linarith
      have hU_M : ∀ v ∈ U_int, v ∈ M.support := fun v hv ↦ by
        have heq_f :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard_eq.symm)
        have hv_mem : v ∈ U_fin.filter (fun v ↦ v ∈ M.support) := by
          rw [heq_f]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        exact (Finset.mem_filter.mp hv_mem).2
      have hcond := ((hbonus_eval M).2).mp (by rw [hcard_eq] at hEq; linarith)
      have hagree_out : ∀ e ∈ G.edgeSet, e ∉ H.edgeSet →
          (e ∈ M.edgeSet ↔ e ∈ M₁.edgeSet) ∧ (e ∈ M.edgeSet ↔ e ∈ M₂.edgeSet) := by
        intro e heG heH
        have h1 := hcond e heG; rw [mem_symmDiff_edgeSet_iff] at heH; tauto
      have h0pos : 0 < es.length := List.length_pos_of_ne_nil hes.ne_nil
      have he_in_es : ∀ i (hi : i < es.length),
          ((es[i]'hi).1 ∈ M₁.edgeSet ∧ (es[i]'hi).1 ∉ M₂.edgeSet) ∨
          ((es[i]'hi).1 ∈ M₂.edgeSet ∧ (es[i]'hi).1 ∉ M₁.edgeSet) := fun i hi ↦
        (mem_symmDiff_edgeSet_iff M₁ M₂ _).mp
          (hedges ▸ List.mem_map.mpr ⟨es[i], List.getElem_mem hi, rfl⟩)
      have hwalk_internal : ∃ (u₀ v₀ : V) (p : G.Walk u₀ v₀), p.edges = es.map Subtype.val ∧
          ∀ i, 0 < i → i < p.length → p.getVert i ∈ U_int ∧
            H.neighborSet (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)} := by
        have hfinish : ∀ {u₀ v₀ : V} (p : G.Walk u₀ v₀), p.edges = es.map Subtype.val →
            (∀ i, 0 < i → i < p.length → (p.toSubgraph.neighborSet (p.getVert i)).ncard = 2 ∧
              p.toSubgraph.neighborSet (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)}) →
            ∀ i, 0 < i → i < p.length → p.getVert i ∈ U_int ∧
              H.neighborSet (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)} := by
          intro u₀ v₀ p hpe hp_sub i hi0 hiL
          have hpH : p.toSubgraph.neighborSet (p.getVert i) ⊆ H.neighborSet (p.getVert i) :=
            fun y hy ↦ by
              change y ∈ (M₁.spanningCoe ∆ M₂.spanningCoe).neighborSet (p.getVert i)
              rw [SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_edgeSet, hedges, ← hpe]
              exact Walk.adj_toSubgraph_iff_mem_edges.mp hy
          obtain ⟨h2, hset⟩ := hp_sub i hi0 hiL
          have hle := hdeg (p.getVert i)
          have hle2 := Set.ncard_le_ncard hpH (Set.toFinite _)
          dsimp only [H] at hle2
          have heq_set := Set.eq_of_subset_of_ncard_le hpH (by rw [h2]; exact hle) (Set.toFinite _)
          refine ⟨?_, heq_set.symm.trans hset⟩
          change ((M₁.spanningCoe ∆ M₂.spanningCoe).neighborSet (p.getVert i)).ncard = 2; omega
        rcases (isMatchingSequence_iff G es).mp hes with
            ⟨u₀, v₀, p, hp, _, hpe⟩ | ⟨u₀, p, hpc, _, hpe⟩
        · exact ⟨u₀, v₀, p, hpe.symm, hfinish p hpe.symm fun i hi0 hiL ↦
            ⟨hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0.ne' hiL,
              hp.neighborSet_toSubgraph_internal hi0.ne' hiL⟩⟩
        · exact ⟨u₀, u₀, p, hpe.symm, hfinish p hpe.symm fun i hi0 hiL ↦
            ⟨hpc.ncard_neighborSet_toSubgraph_eq_two (Walk.getVert_mem_support p i),
              hpc.neighborSet_toSubgraph_internal hi0.ne' hiL⟩⟩
      obtain ⟨u₀, v₀, p, hp_edges, hp_int⟩ := hwalk_internal
      have hlen_p : p.length = es.length := by
        simpa [Walk.length_edges] using congrArg List.length hp_edges
      have hM_step : ∀ i (hi : i + 1 < es.length),
          (es[i]'(by omega)).1 ∈ M.edgeSet ↔ (es[i + 1]'hi).1 ∉ M.edgeSet := fun i hi ↦ by
        have he1 := getElem_eq_mk_getVert_of_edges_eq hp_edges i (by omega)
        have he2 := getElem_eq_mk_getVert_of_edges_eq hp_edges (i + 1) hi
        have hne_e : (es[i]'(by omega)).1 ≠ (es[i + 1]'hi).1 := fun heq' ↦ by
          have := (List.Nodup.getElem_inj_iff hes.nodup).mp (Subtype.ext heq'); omega
        have hne_v : p.getVert i ≠ p.getVert (i + 2) := fun heq' ↦
          hne_e (by rw [he1, he2, heq', Sym2.eq_swap])
        refine ⟨fun hm1 hm2 ↦ ?_, fun hnm2 ↦ ?_⟩
        · rw [he1, Sym2.eq_swap, Subgraph.mem_edgeSet] at hm1
          rw [he2, Subgraph.mem_edgeSet] at hm2
          exact hne_v (hM.eq_of_adj_left hm1 hm2)
        · obtain ⟨hv_int, hv_nbr⟩ := hp_int (i + 1) (by omega) (by omega)
          obtain ⟨w, hw⟩ := M.mem_support.mp (hU_M _ hv_int)
          have hew_12 :=
            (hcond _ ((SimpleGraph.mem_edgeSet G).mpr (M.adj_sub hw))).2
              (Subgraph.mem_edgeSet.mpr hw)
          have hw_H : w ∈ H.neighborSet (p.getVert (i + 1)) := by
            by_cases hew1 : s(p.getVert (i + 1), w) ∈ M₁.edgeSet
            · by_cases hew2 : s(p.getVert (i + 1), w) ∈ M₂.edgeSet
              · exfalso
                rcases he_in_es i (by omega) with ⟨h1a, hn2a⟩ | ⟨h2a, hn1a⟩
                · rw [he1, Sym2.eq_swap, Subgraph.mem_edgeSet] at h1a
                  have hweq := h₁.eq_of_adj_left (Subgraph.mem_edgeSet.mp hew1) h1a
                  rw [hweq, ← Sym2.eq_swap, ← he1] at hew2; exact hn2a hew2
                · rw [he1, Sym2.eq_swap, Subgraph.mem_edgeSet] at h2a
                  have hweq := h₂.eq_of_adj_left (Subgraph.mem_edgeSet.mp hew2) h2a
                  rw [hweq, ← Sym2.eq_swap, ← he1] at hew1; exact hn1a hew1
              · exact (symmDiff_adj_iff M₁.spanningCoe M₂.spanningCoe _ _).mpr (Or.inl ⟨hew1, hew2⟩)
            · have hew2 := hew_12.resolve_left hew1
              exact (symmDiff_adj_iff M₁.spanningCoe M₂.spanningCoe _ _).mpr (Or.inr ⟨hew2, hew1⟩)
          rw [hv_nbr, Set.mem_insert_iff, Set.mem_singleton_iff, add_tsub_cancel_right] at hw_H
          rcases hw_H with rfl | rfl
          · rw [he1, Sym2.eq_swap]; exact hw
          · exact absurd (by simpa [he2] using hw) hnm2
      have hN1 : ∀ i (hi : i + 1 < es.length),
          (es[i]'(by omega)).1 ∈ M₁.edgeSet ↔ (es[i + 1]'hi).1 ∉ M₁.edgeSet :=
        fun _ hi ↦ symmDiff_walk_step_M1 h₁ h₂ hes hedges hp_edges hi
      have hN2 : ∀ i (hi : i + 1 < es.length),
          (es[i]'(by omega)).1 ∈ M₂.edgeSet ↔ (es[i + 1]'hi).1 ∉ M₂.edgeSet := fun i hi ↦ by
        have := he_in_es i (by omega); have := he_in_es (i + 1) hi; have := hN1 i hi; tauto
      have hfin_eq : ∀ {N : G.Subgraph}, N.IsMatching →
          (∀ i (hi : i + 1 < es.length),
            (es[i]'(by omega)).1 ∈ N.edgeSet ↔ (es[i + 1]'hi).1 ∉ N.edgeSet) →
          ((es[0]'h0pos).1 ∈ M.edgeSet ↔ (es[0]'h0pos).1 ∈ N.edgeSet) →
          (∀ e ∈ G.edgeSet, e ∉ H.edgeSet → (e ∈ M.edgeSet ↔ e ∈ N.edgeSet)) → M = N := by
        intro N hN hNN h0N houtN
        refine Subgraph.IsMatching.injOn_edgeSet hM hN ?_; ext e
        by_cases heG : e ∈ G.edgeSet
        · by_cases heH : e ∈ H.edgeSet
          · rw [hedges] at heH; obtain ⟨e', he', rfl⟩ := List.mem_map.mp heH
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
            exact ((symmDiff_parity_from_zero h0pos hM_step hNN).mpr h0N) i hi
          · exact houtN e heG heH
        · exact ⟨fun h ↦ (heG (M.edgeSet_subset h)).elim, fun h ↦ (heG (N.edgeSet_subset h)).elim⟩
      by_cases h0eq : (es[0]'h0pos).1 ∈ M.edgeSet ↔ (es[0]'h0pos).1 ∈ M₁.edgeSet
      · exact Or.inl (hfin_eq h₁ hN1 h0eq fun e heG heH ↦ (hagree_out e heG heH).1)
      · have h0eq2 : (es[0]'h0pos).1 ∈ M.edgeSet ↔ (es[0]'h0pos).1 ∈ M₂.edgeSet := by
          have := he_in_es 0 h0pos; tauto
        exact Or.inr (hfin_eq h₂ hN2 h0eq2 fun e heG heH ↦ (hagree_out e heG heH).2)
    · rintro (hMeq | hMeq) <;> rw [hMeq]
      · have hU1 : U_fin.filter (fun v ↦ v ∈ M₁.support) = U_fin := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U_fin]
          exact ⟨And.left, fun hv ↦ ⟨hv, (hU_sat v hv).1⟩⟩
        have hbon1 := ((hbonus_eval M₁).2).mpr fun e _ ↦ ⟨fun h ↦ h.1, fun h ↦ Or.inl h⟩
        rw [htotal M₁ h₁, hU1, hbon1]
      · have hU2 : U_fin.filter (fun v ↦ v ∈ M₂.support) = U_fin := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U_fin]
          exact ⟨And.left, fun hv ↦ ⟨hv, (hU_sat v hv).2⟩⟩
        have hbon2 := ((hbonus_eval M₂).2).mpr fun e _ ↦ ⟨fun h ↦ h.2, fun h ↦ Or.inr h⟩
        rw [htotal M₂ h₂, hU2, hbon2]

private lemma symmDiff_singleComponent_of_adjacentOnMatchingPolytope {V : Type*}
    {G : SimpleGraph V} {M₁ M₂ : G.Subgraph} (h : AdjacentOnMatchingPolytope G M₁ M₂) :
    SymmDiffSingleComponent G M₁ M₂ := by
  rw [adjacentOnMatchingPolytope_iff_segment_extreme] at h
  rcases h with ⟨h₁, h₂, hne, Hext⟩
  refine ⟨h₁, h₂, hne, ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨u₁, v₁, u₂, v₂, h1, h2, hnreach⟩
  let H := M₁.spanningCoe ∆ M₂.spanningCoe
  let C := H.connectedComponentMk u₁
  let S₃ : Set (Sym2 V) := {e ∈ G.edgeSet |
    ((∃ v ∈ e, v ∈ C.supp) ∧ e ∈ M₁.edgeSet) ∨ ((∀ v ∈ e, v ∉ C.supp) ∧ e ∈ M₂.edgeSet)}
  let S₄ : Set (Sym2 V) := {e ∈ G.edgeSet |
    ((∃ v ∈ e, v ∈ C.supp) ∧ e ∈ M₂.edgeSet) ∨ ((∀ v ∈ e, v ∉ C.supp) ∧ e ∈ M₁.edgeSet)}
  have hS₃ : S₃ ⊆ G.edgeSet := fun _ h ↦ h.1
  have hS₄ : S₄ ⊆ G.edgeSet := fun _ h ↦ h.1
  have hS_match : ∀ (N₁ N₂ : G.Subgraph), N₁.IsMatching → N₂.IsMatching →
      (∀ u v, (N₁.spanningCoe ∆ N₂.spanningCoe).Adj u v → (u ∈ C.supp ↔ v ∈ C.supp)) →
      ∀ v w₁ w₂, s(v, w₁) ∈ {e ∈ G.edgeSet |
        ((∃ v ∈ e, v ∈ C.supp) ∧ e ∈ N₁.edgeSet) ∨
        ((∀ v ∈ e, v ∉ C.supp) ∧ e ∈ N₂.edgeSet)} →
      s(v, w₂) ∈ {e ∈ G.edgeSet |
        ((∃ v ∈ e, v ∈ C.supp) ∧ e ∈ N₁.edgeSet) ∨
        ((∀ v ∈ e, v ∉ C.supp) ∧ e ∈ N₂.edgeSet)} → w₁ = w₂ := by
    intro N₁ N₂ hN₁ hN₂ hC_adj v w₁ w₂ hw₁ hw₂
    by_cases hv : v ∈ C.supp
    · have hin₁ : s(v, w₁) ∈ N₁.edgeSet := hw₁.2.elim And.right
        fun ⟨hall, _⟩ ↦ (hall v (Sym2.mem_mk_left v w₁) hv).elim
      have hin₂ : s(v, w₂) ∈ N₁.edgeSet := hw₂.2.elim And.right
        fun ⟨hall, _⟩ ↦ (hall v (Sym2.mem_mk_left v w₂) hv).elim
      exact hN₁.eq_of_adj_left hin₁ hin₂
    · have hbridge : ∀ w, s(v, w) ∈ {e ∈ G.edgeSet |
          ((∃ v ∈ e, v ∈ C.supp) ∧ e ∈ N₁.edgeSet) ∨
          ((∀ v ∈ e, v ∉ C.supp) ∧ e ∈ N₂.edgeSet)} →
          (w ∈ C.supp → s(v, w) ∈ N₁.edgeSet ∧ s(v, w) ∈ N₂.edgeSet) ∧
          (w ∉ C.supp → s(v, w) ∈ N₂.edgeSet) := fun w hw ↦ by
        refine ⟨fun hwC ↦ ?_, fun hw_nC ↦ ?_⟩
        · have hn1 : s(v, w) ∈ N₁.edgeSet := hw.2.elim And.right
            fun ⟨hall, _⟩ ↦ (hall w (Sym2.mem_mk_right v w) hwC).elim
          have hn2 : s(v, w) ∈ N₂.edgeSet := by
            by_contra hn2
            exact hv ((hC_adj v w ((symmDiff_adj_iff _ _ v w).mpr (Or.inl ⟨hn1, hn2⟩))).mpr hwC)
          exact ⟨hn1, hn2⟩
        · rcases hw.2 with ⟨⟨u, hu, huC⟩, _⟩ | ⟨_, h2n⟩
          · rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
              [exact (hv huC).elim; exact (hw_nC huC).elim]
          · exact h2n
      by_cases hw₁C : w₁ ∈ C.supp <;> by_cases hw₂C : w₂ ∈ C.supp
      · exact hN₁.eq_of_adj_left ((hbridge w₁ hw₁).1 hw₁C).1 ((hbridge w₂ hw₂).1 hw₂C).1
      · exact hN₂.eq_of_adj_left ((hbridge w₁ hw₁).1 hw₁C).2 ((hbridge w₂ hw₂).2 hw₂C)
      · exact hN₂.eq_of_adj_left ((hbridge w₁ hw₁).2 hw₁C) ((hbridge w₂ hw₂).1 hw₂C).2
      · exact hN₂.eq_of_adj_left ((hbridge w₁ hw₁).2 hw₁C) ((hbridge w₂ hw₂).2 hw₂C)
  have hC_adj12 : ∀ u v, (M₁.spanningCoe ∆ M₂.spanningCoe).Adj u v → (u ∈ C.supp ↔ v ∈ C.supp) :=
    fun u v huv ↦ by
      simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact ⟨fun h ↦ huv.symm.reachable.trans h, fun h ↦ huv.reachable.trans h⟩
  have hC_adj21 : ∀ u v, (M₂.spanningCoe ∆ M₁.spanningCoe).Adj u v → (u ∈ C.supp ↔ v ∈ C.supp) :=
    fun u v huv ↦ by rw [symmDiff_comm] at huv; exact hC_adj12 u v huv
  let M₃ := subgraphOfEdgeSet G S₃ hS₃; let M₄ := subgraphOfEdgeSet G S₄ hS₄
  have hM₃ : M₃.IsMatching := isMatching_subgraphOfEdgeSet hS₃ (hS_match M₁ M₂ h₁ h₂ hC_adj12)
  have hM₄ : M₄.IsMatching := isMatching_subgraphOfEdgeSet hS₄ (hS_match M₂ M₁ h₂ h₁ hC_adj21)
  have hmid : (1 / 2 : ℝ) • matchingIndicator G M₁ + (1 / 2 : ℝ) • matchingIndicator G M₂ =
      (1 - (1 / 2 : ℝ)) • matchingIndicator G M₃ + (1 / 2 : ℝ) • matchingIndicator G M₄ := by
    ext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases heG : e ∈ G.edgeSet
    · have hm34 : ∀ (N₁ N₂ : G.Subgraph) (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet),
          (S = {e ∈ G.edgeSet | ((∃ v ∈ e, v ∈ C.supp) ∧ e ∈ N₁.edgeSet) ∨
            ((∀ v ∈ e, v ∉ C.supp) ∧ e ∈ N₂.edgeSet)}) →
          ((∃ v ∈ e, v ∈ C.supp) →
            (e ∈ (subgraphOfEdgeSet G S hS).edgeSet ↔ e ∈ N₁.edgeSet)) ∧
          ((¬ ∃ v ∈ e, v ∈ C.supp) →
            (e ∈ (subgraphOfEdgeSet G S hS).edgeSet ↔ e ∈ N₂.edgeSet)) := by
        intro N₁ N₂ S hS hSeq; rw [edgeSet_subgraphOfEdgeSet, hSeq]
        refine ⟨fun heC ↦ ⟨fun h ↦ h.2.elim And.right fun ⟨hn, _⟩ ↦ by
            rcases heC with ⟨v, hv, hvC⟩; exact (hn v hv hvC).elim,
          fun h ↦ ⟨heG, Or.inl ⟨heC, h⟩⟩⟩,
          fun heC ↦ ⟨fun h ↦ h.2.elim (fun ⟨hc, _⟩ ↦ (heC hc).elim) And.right,
          fun h ↦ ⟨heG, Or.inr ⟨fun v hv hvC ↦ heC ⟨v, hv, hvC⟩, h⟩⟩⟩⟩
      classical
      dsimp only [M₃, M₄]
      by_cases heC : ∃ v ∈ e, v ∈ C.supp
      · have hm3 := (hm34 M₁ M₂ S₃ hS₃ rfl).1 heC; have hm4 := (hm34 M₂ M₁ S₄ hS₄ rfl).1 heC
        simp_rw [matchingIndicator_apply, hm3, hm4]; split_ifs <;> ring
      · have hm3 := (hm34 M₁ M₂ S₃ hS₃ rfl).2 heC; have hm4 := (hm34 M₂ M₁ S₄ hS₄ rfl).2 heC
        simp_rw [matchingIndicator_apply, hm3, hm4]; split_ifs <;> ring
    · have hn : ∀ N : G.Subgraph, e ∉ N.edgeSet := fun N h ↦ heG (N.edgeSet_subset h)
      simp [matchingIndicator_of_notMem, hn M₁, hn M₂, hn M₃, hn M₄]
  have hz_mem : (1 / 2 : ℝ) • matchingIndicator G M₁ + (1 / 2 : ℝ) • matchingIndicator G M₂ ∈
      segment ℝ (matchingIndicator G M₁) (matchingIndicator G M₂) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨a, b, _, _, hab, hcomb⟩ := (Hext _ hz_mem _ (matchingIndicator_mem_matchingPolytope hM₃)
    _ (matchingIndicator_mem_matchingPolytope hM₄) (1 / 2) ⟨by norm_num, by norm_num⟩ hmid).1
  have he1 : s(u₁, v₁) ∈ M₃.edgeSet ↔ s(u₁, v₁) ∈ M₁.edgeSet := by
    rw [edgeSet_subgraphOfEdgeSet]
    exact ⟨fun h ↦ h.2.elim And.right fun ⟨hn, _⟩ ↦
        (hn u₁ (Sym2.mem_mk_left _ _) (by simp [C])).elim,
      fun h ↦ ⟨symmDiff_spanningCoe_le M₁ M₂ h1,
        Or.inl ⟨⟨u₁, Sym2.mem_mk_left _ _, by simp [C]⟩, h⟩⟩⟩
  have he2 : s(u₂, v₂) ∈ M₃.edgeSet ↔ s(u₂, v₂) ∈ M₂.edgeSet := by
    rw [edgeSet_subgraphOfEdgeSet]
    have hall_nC : ∀ v ∈ s(u₂, v₂), v ∉ C.supp := fun v hv hvC ↦ by
      simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hvC
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hnreach hvC.symm
      · exact hnreach (hvC.symm.trans h2.symm.reachable)
    exact ⟨fun h ↦ h.2.elim (fun ⟨⟨v, hv, hvC⟩, _⟩ ↦ (hall_nC v hv hvC).elim) And.right,
      fun h ↦ ⟨symmDiff_spanningCoe_le M₁ M₂ h2, Or.inr ⟨hall_nC, h⟩⟩⟩
  have hval1 := congrFun hcomb s(u₁, v₁); have hval2 := congrFun hcomb s(u₂, v₂)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval1 hval2
  have hdiff1 : s(u₁, v₁) ∈ M₁.edgeSet ↔ s(u₁, v₁) ∉ M₂.edgeSet := by
    have hm := (mem_symmDiff_edgeSet_iff M₁ M₂ s(u₁, v₁)).mp h1; tauto
  have hdiff2 : s(u₂, v₂) ∈ M₁.edgeSet ↔ s(u₂, v₂) ∉ M₂.edgeSet := by
    have hm := (mem_symmDiff_edgeSet_iff M₁ M₂ s(u₂, v₂)).mp h2; tauto
  have hb0 : b = 0 := by
    by_cases h1m : s(u₁, v₁) ∈ M₁.edgeSet
    · rw [matchingIndicator_of_mem h1m, matchingIndicator_of_notMem (hdiff1.mp h1m),
        matchingIndicator_of_mem (he1.mpr h1m)] at hval1; linarith
    · rw [matchingIndicator_of_notMem h1m, matchingIndicator_of_mem (by tauto),
        matchingIndicator_of_notMem (he1.not.mpr h1m)] at hval1; linarith
  have ha0 : a = 0 := by
    by_cases h2m : s(u₂, v₂) ∈ M₂.edgeSet
    · rw [matchingIndicator_of_notMem (by tauto), matchingIndicator_of_mem h2m,
        matchingIndicator_of_mem (he2.mpr h2m)] at hval2; linarith
    · rw [matchingIndicator_of_mem (by tauto), matchingIndicator_of_notMem h2m,
        matchingIndicator_of_notMem (he2.not.mpr h2m)] at hval2; linarith
  linarith

/-- **Schrijver's Matching Polytope Edge Theorem (Theorem 25.3, Connected Symmetric-Difference
Form)**: two matchings `M₁, M₂` of a finite graph `G` are adjacent on `matchingPolytope G` if and
only if `M₁.spanningCoe ∆ M₂.spanningCoe` is nonempty and consists of one connected component on
its edge endpoints. -/
theorem adjacentOnMatchingPolytope_iff_symmDiff_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} {M₁ M₂ : G.Subgraph} :
    AdjacentOnMatchingPolytope G M₁ M₂ ↔ SymmDiffSingleComponent G M₁ M₂ := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · exact symmDiff_singleComponent_of_adjacentOnMatchingPolytope
  · intro h
    obtain ⟨c, α, hle, heq⟩ := exists_exposing_functional_of_symmDiff_singleComponent h
    exact isExtreme_segment_of_exposing_functional h.1 h.2.1 h.2.2.1 c α hle heq

/-- **Schrijver's Matching Polytope Edge Theorem (Theorem 25.3, Matching-Sequence Form)**: two
matchings `M₁, M₂` of a finite graph `G` are adjacent on `matchingPolytope G` if and only if the
edge set of `M₁.spanningCoe ∆ M₂.spanningCoe` is the edge set of a single simple path or even
simple cycle (`G.IsMatchingSequence es`). -/
theorem adjacentOnMatchingPolytope_iff_exists_isMatchingSequence {V : Type*} [Finite V]
    {G : SimpleGraph V} {M₁ M₂ : G.Subgraph} :
    AdjacentOnMatchingPolytope G M₁ M₂ ↔
      M₁.IsMatching ∧ M₂.IsMatching ∧
        ∃ es : List G.edgeSet, G.IsMatchingSequence es ∧
          (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet = {e | e ∈ es.map Subtype.val} := by
  rw [adjacentOnMatchingPolytope_iff_symmDiff_connected]
  constructor
  · intro h
    obtain ⟨es, hes, heq⟩ := exists_isMatchingSequence_of_symmDiff_singleComponent h
    exact ⟨h.1, h.2.1, es, hes, heq⟩
  · rintro ⟨h1, h2, es, hes, heq⟩
    exact symmDiff_singleComponent_of_eq_edgeSeq h1 h2 hes heq

/-- **Exposed 1-Face Equivalence**: `M₁` and `M₂` are adjacent on `matchingPolytope G` iff they
are distinct matchings and some linear functional `x ↦ ∑ e ∈ G.edgeFinset, c e * x e` achieves its
maximum `α` over all matchings of `G` precisely on `{M₁, M₂}`. -/
theorem adjacentOnMatchingPolytope_iff_exists_exposing_functional {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M₁ M₂ : G.Subgraph} :
    AdjacentOnMatchingPolytope G M₁ M₂ ↔
      M₁.IsMatching ∧ M₂.IsMatching ∧ M₁ ≠ M₂ ∧
        ∃ (c : Sym2 V → ℝ) (α : ℝ),
          (∀ M : G.Subgraph, M.IsMatching →
            (∑ e ∈ G.edgeFinset, c e * matchingIndicator G M e) ≤ α) ∧
          (∀ M : G.Subgraph, M.IsMatching →
            ((∑ e ∈ G.edgeFinset, c e * matchingIndicator G M e) = α ↔ M = M₁ ∨ M = M₂)) := by
  constructor
  · intro h
    have hs := symmDiff_singleComponent_of_adjacentOnMatchingPolytope h
    exact ⟨hs.1, hs.2.1, hs.2.2.1, exists_exposing_functional_of_symmDiff_singleComponent hs⟩
  · rintro ⟨h1, h2, hne, c, α, hle, heq⟩
    exact isExtreme_segment_of_exposing_functional h1 h2 hne c α hle heq

/-! ### 4. Matching Weights and Equivalence to Proper/Improper Edge Weight Functions -/

private lemma matchingVec_getElem_of_nodup {V : Type*} (G : SimpleGraph V) :
    ∀ (es : List G.edgeSet), es.Nodup → ∀ (i : ℕ) (hi : i < es.length),
      matchingVec G es (es[i]'hi) = (-1 : ℤ) ^ i
  | [], _, _, hi => by cases hi
  | e' :: es, hn, 0, _ => by simp [matchingVec_head_eq_one G hn]
  | e' :: es, hn, i + 1, hi => by
    classical
    obtain ⟨hne', hn'⟩ := List.nodup_cons.mp hn
    have hneq : es[i]'(Nat.lt_of_succ_lt_succ hi) ≠ e' :=
      fun heq ↦ hne' (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
    rw [List.getElem_cons_succ, matchingVec_cons, ite_eq_right_iff.mpr (fun h ↦ (hneq h).elim),
      zero_sub, matchingVec_getElem_of_nodup G es hn' i (Nat.lt_of_succ_lt_succ hi), pow_succ']
    ring

private lemma matchingWeight_sub_of_alt {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    [Fintype G.edgeSet] (W : G.edgeSet → A) {M₁ M₂ : G.Subgraph}
    {es : List G.edgeSet} (hn : es.Nodup)
    (hedges : (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet = {e | e ∈ es.map Subtype.val})
    (halt : ∀ i (hi : i < es.length),
      (Even i → (es[i]'hi).1 ∈ M₁.edgeSet ∧ (es[i]'hi).1 ∉ M₂.edgeSet) ∧
      (Odd i → (es[i]'hi).1 ∈ M₂.edgeSet ∧ (es[i]'hi).1 ∉ M₁.edgeSet)) :
    matchingWeight W M₁ - matchingWeight W M₂ = altEdgeSum W es := by
  classical
  rw [matchingWeight_eq_sum_ite W M₁, matchingWeight_eq_sum_ite W M₂, ← Finset.sum_sub_distrib,
    ← sum_smul_matchingVec_eq_altEdgeSum G W es]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hes : e ∈ es
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hes
    rw [matchingVec_getElem_of_nodup G es hn i hi]
    rcases Nat.even_or_odd i with heven | hodd
    · obtain ⟨h1, h2⟩ := (halt i hi).1 heven; simp [h1, h2, heven.neg_one_pow]
    · obtain ⟨h2, h1⟩ := (halt i hi).2 hodd; simp [h1, h2, hodd.neg_one_pow]
  · rw [matchingVec_eq_zero_of_notMem G hes, zero_smul]
    have hnot_symm : e.1 ∉ (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet := by
      rw [hedges]
      intro h
      obtain ⟨e', he', heq⟩ := List.mem_map.mp h
      rw [Subtype.ext heq] at he'; exact hes he'
    rw [mem_symmDiff_edgeSet_iff] at hnot_symm
    by_cases h1 : e.1 ∈ M₁.edgeSet
    · have h2 : e.1 ∈ M₂.edgeSet := by tauto
      simp [h1, h2]
    · have h2 : e.1 ∉ M₂.edgeSet := by tauto
      simp [h1, h2]

/-- Whenever the symmetric difference of two matchings `M₁, M₂` is the edge set of a matching
sequence `es`, `matchingWeight W M₁ - matchingWeight W M₂` equals `altEdgeSum W es` or
`-altEdgeSum W es`. -/
theorem matchingWeight_sub_eq_altEdgeSum_or_neg {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} [Fintype G.edgeSet] (W : G.edgeSet → A)
    {M₁ M₂ : G.Subgraph} (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching)
    {es : List G.edgeSet} (hes : G.IsMatchingSequence es)
    (hedges : (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet = {e | e ∈ es.map Subtype.val}) :
    matchingWeight W M₁ - matchingWeight W M₂ = altEdgeSum W es ∨
      matchingWeight W M₁ - matchingWeight W M₂ = -altEdgeSum W es := by
  have hwalk : ∃ (u₀ v₀ : V) (p : G.Walk u₀ v₀), p.edges = es.map Subtype.val := by
    rcases (isMatchingSequence_iff G es).mp hes with ⟨u₀, v₀, p, _, _, hpe⟩ | ⟨u₀, p, _, _, hpe⟩ <;>
      exact ⟨_, _, p, hpe.symm⟩
  obtain ⟨u₀, v₀, p, hp_edges⟩ := hwalk
  have he_in_es : ∀ i (hi : i < es.length),
      ((es[i]'hi).1 ∈ M₁.edgeSet ∧ (es[i]'hi).1 ∉ M₂.edgeSet) ∨
      ((es[i]'hi).1 ∈ M₂.edgeSet ∧ (es[i]'hi).1 ∉ M₁.edgeSet) := fun i hi ↦
    (mem_symmDiff_edgeSet_iff M₁ M₂ _).mp
      (hedges ▸ List.mem_map.mpr ⟨es[i], List.getElem_mem hi, rfl⟩)
  have hstep : ∀ i (hi : i + 1 < es.length),
      ((es[i]'(by omega)).1 ∈ M₁.edgeSet ↔ (es[i + 1]'hi).1 ∉ M₁.edgeSet) :=
    fun _ hi ↦ symmDiff_walk_step_M1 h₁ h₂ hes hedges hp_edges hi
  have h0pos : 0 < es.length := List.length_pos_of_ne_nil hes.ne_nil
  have hpar_prop : ∀ i (hi : i < es.length),
      ((es[i]'hi).1 ∈ M₁.edgeSet ↔
        if Even i then (es[0]'h0pos).1 ∈ M₁.edgeSet else (es[0]'h0pos).1 ∉ M₁.edgeSet) := by
    intro i hi
    induction i with
    | zero => simp
    | succ j ih =>
      have ih' := ih (by omega)
      have hs := hstep j hi
      by_cases he : Even j
      · have ho : ¬ Even (j + 1) := Nat.even_add_one.not.mpr (not_not.mpr he)
        simp only [he, ↓reduceIte] at ih'; simp only [ho, ↓reduceIte]; tauto
      · have he1 : Even (j + 1) := Nat.even_add_one.mpr he
        simp only [he, ↓reduceIte] at ih'; simp only [he1, ↓reduceIte]; tauto
  have mk_alt : ∀ i (hi : i < es.length), (Even i →
        ((es[i]'hi).1 ∈ M₁.edgeSet ↔ (es[0]'h0pos).1 ∈ M₁.edgeSet)) ∧
      (Odd i → ((es[i]'hi).1 ∈ M₁.edgeSet ↔ (es[0]'h0pos).1 ∉ M₁.edgeSet)) := fun i hi ↦ by
    have hp := hpar_prop i hi
    refine ⟨fun he ↦ by simp only [he, ↓reduceIte] at hp; exact hp, fun ho ↦ by
      simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hp; exact hp⟩
  by_cases h0 : (es[0]'h0pos).1 ∈ M₁.edgeSet
  · exact Or.inl (matchingWeight_sub_of_alt W hes.nodup hedges fun i hi ↦ by
      have hm := he_in_es i hi; have ha := mk_alt i hi; tauto)
  · right
    have hedges21 : (M₂.spanningCoe ∆ M₁.spanningCoe).edgeSet = {e | e ∈ es.map Subtype.val} := by
      rwa [symmDiff_comm]
    have hsub := matchingWeight_sub_of_alt (M₁ := M₂) (M₂ := M₁) W hes.nodup hedges21 fun i hi ↦ by
      have hm := he_in_es i hi; have ha := mk_alt i hi; tauto
    rw [← hsub]; abel

/-- **Matching-Polytope Edge Characterization of Proper Weight Functions (`§3`, lines 596--604)**:
for any finite graph `G` and additive commutative group `A`, an edge weight function
`W : G.edgeSet → A` is proper if and only if every pair of matchings `M₁, M₂` adjacent on
`matchingPolytope G` satisfies `matchingWeight W M₁ ≠ matchingWeight W M₂`. -/
theorem isProperWeightFn_iff_forall_adjacent_matchings_ne {V A : Type*} [Finite V]
    [AddCommGroup A] {G : SimpleGraph V} [Fintype G.edgeSet] (W : G.edgeSet → A) :
    G.IsProperWeightFn W ↔
      ∀ M₁ M₂ : G.Subgraph, AdjacentOnMatchingPolytope G M₁ M₂ →
        matchingWeight W M₁ ≠ matchingWeight W M₂ := by
  constructor
  · intro hprop M₁ M₂ hadj heq
    obtain ⟨h1, h2, es, hes, hedges⟩ :=
      adjacentOnMatchingPolytope_iff_exists_isMatchingSequence.mp hadj
    have hsub : matchingWeight W M₁ - matchingWeight W M₂ = 0 := sub_eq_zero.mpr heq
    rcases matchingWeight_sub_eq_altEdgeSum_or_neg W h1 h2 hes hedges with hpos | hneg
    · exact (isProperWeightFn_iff _ _).mp hprop es hes (hpos.symm.trans hsub)
    · exact (isProperWeightFn_iff _ _).mp hprop es hes (neg_eq_zero.mp (hneg.symm.trans hsub))
  · intro hadj
    rw [isProperWeightFn_iff]
    intro es hes halt0
    obtain ⟨M₁, M₂, h1, h2, _, hedges, halt⟩ := symmDiff_evenEdges_oddEdges_of_seq hes
    exact hadj M₁ M₂ (adjacentOnMatchingPolytope_iff_exists_isMatchingSequence.mpr
      ⟨h1, h2, es, hes, hedges⟩) (sub_eq_zero.mp ((matchingWeight_sub_of_alt W hes.nodup
        hedges halt).trans halt0))

/-- **Improper-Weight Equal-Edge Witness (`§3`, lines 599--604)**: if `W : G.edgeSet → A` is
improper, there exist matchings `M₁, M₂` adjacent on `matchingPolytope G` with
`matchingWeight W M₁ = matchingWeight W M₂`, whose symmetric difference is a matching sequence
`es` satisfying `altEdgeSum W es = 0`. -/
theorem exists_adjacent_matchings_eq_weight_of_isImproperWeightFn {V A : Type*} [Finite V]
    [AddCommGroup A] {G : SimpleGraph V} [Fintype G.edgeSet]
    {W : G.edgeSet → A} (himp : G.IsImproperWeightFn W) :
    ∃ M₁ M₂ : G.Subgraph, AdjacentOnMatchingPolytope G M₁ M₂ ∧
      matchingWeight W M₁ = matchingWeight W M₂ ∧
      ∃ es : List G.edgeSet, G.IsMatchingSequence es ∧ altEdgeSum W es = 0 ∧
        (M₁.spanningCoe ∆ M₂.spanningCoe).edgeSet = {e | e ∈ es.map Subtype.val} := by
  obtain ⟨es, hes, halt0⟩ := (isImproperWeightFn_iff _ _).mp himp
  obtain ⟨M₁, M₂, h1, h2, _, hedges, halt⟩ := symmDiff_evenEdges_oddEdges_of_seq hes
  exact ⟨M₁, M₂, adjacentOnMatchingPolytope_iff_exists_isMatchingSequence.mpr
    ⟨h1, h2, es, hes, hedges⟩, sub_eq_zero.mp ((matchingWeight_sub_of_alt W hes.nodup
      hedges halt).trans halt0), es, hes, halt0, hedges⟩

end Papers.arxiv_2411_19351
