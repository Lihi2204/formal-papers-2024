module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2406_04179.DiscreteZeroFree

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Applications of the Discrete Multi-Spin Zero-Free Theorem

Formalization of the discrete applications in Alexander Barvinok, *On the zeros of partition
functions with multi-spin interactions* (`arXiv:2406.04179`,
`main.tex`): pairwise graph and multi-spin hypergraph systems,
edge-coloring / tensor network contractions, exact and exponentially tilted hypergraph perfect
matchings under uniform and Bernoulli edge selection, and numerical integration on `[0, 1]^n`.

## Main declarations

* `graph_spin_partition_ne_zero`, `graph_spin_partition_norm_bounds`,
  `multiHypergraph_spin_partition_ne_zero`, `multiHypergraph_spin_partition_norm_bounds`,
  `hypergraph_spin_partition_ne_zero`.
* `tensorNetworkContraction`, `tensorNetworkContraction_eq_card_pow_mul_integral`,
  `tensorNetworkContraction_ne_zero`, `graphTensorNetworkContraction`,
  `graphTensorNetworkContraction_ne_zero`.
* `IsPerfectMatching`, `sum_prod_indicator_eq_card_perfectMatchings`, `stepTiltedMatchingSum`,
  `complexStepTiltedPartition_ne_zero`, `complexStepTiltedPartition_ne_zero_of_delta_le`,
  `linearTiltedMatchingSum_ne_zero`, `bernoulli_edge_partition_ne_zero`,
  `IsFractionalPerfectMatching`, `integral_selectedIncidentCount_const_inv_of_isRegular`,
  `unitCube_integral_exp_sum_ne_zero`, `unitCube_norm_integral_exp_sum_bounds`,
  `regularCycleWitness_tilted_matching_nonvacuity`.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* `(1.3)` (lines 107–118): `graph_spin_partition_ne_zero`, `graph_spin_partition_norm_bounds`,
  `multiHypergraph_spin_partition_ne_zero`, `multiHypergraph_spin_partition_norm_bounds`,
  `hypergraph_spin_partition_ne_zero`.
* `(1.5)` `(1.5.1)` and `(r, c)` duality (lines 134–147): `incEdgeFinset`, `card_incEdgeFinset`,
  `card_filter_verts_mem_incEdgeFinset`, `tensorNetworkContraction`,
  `tensorNetworkContraction_eq_card_pow_mul_integral`, `tensorNetworkContraction_ne_zero`,
  `graphTensorNetworkContraction`, `graphTensorNetworkContraction_eq_card_pow_mul_integral`,
  `graphTensorNetworkContraction_ne_zero`.
* `(1.5)` tilted matchings and Bernoulli selection (lines 148–163): `selectedIncidentCount`,
  `IsPerfectMatching`, `sum_prod_indicator_eq_card_perfectMatchings`,
  `tensorNetworkContraction_eq_card_perfectMatchings`, `matchingViolationIndicator`,
  `matchingViolationCount`, `stepTiltedMatchingSum`, `prod_stepTiltedWeight_eq`,
  `complexStepTiltedPartition`, `complexStepTiltedPartition_ne_zero`,
  `complexStepTiltedPartition_ne_zero_of_delta_le`, `linearMatchingViolation`,
  `linearTiltedMatchingSum_ne_zero`, `bernoulli_edge_partition_ne_zero`,
  `integral_selectedIncidentCount_bernoulli`, `IsFractionalPerfectMatching`,
  `integral_selectedIncidentCount_of_isFractionalPerfectMatching`,
  `isFractionalPerfectMatching_const_inv_of_isRegular`,
  `integral_selectedIncidentCount_const_inv_of_isRegular`.
* `(1.6)` unit cube `[0, 1]^n` (lines 164–166): `unitCube_integral_exp_sum_ne_zero`,
  `unitCube_norm_integral_exp_sum_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open MeasureTheory ProbabilityTheory

/-! ### 1. Statistical Physics: Graph and Hypergraph Multi-Spin Partition Functions -/

private lemma card_filter_edgeFinset_mem_toFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V).toFinset).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter v]
  refine Finset.card_bij (fun e _ ↦ (e : Sym2 V)) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun e he ↦ ?_
  · rw [Finset.mem_filter, Sym2.mem_toFinset] at he; exact Finset.mem_filter.mpr ⟨e.2, he.2⟩
  · rw [Finset.mem_filter] at he
    exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_toFinset.mpr he.2⟩, rfl⟩

/-- Zero-free disc for pairwise spin partition functions on a finite simple graph `G` when each
measurable edge potential `φ e` is Hamming `1`-Lipschitz and depends only on `e`'s endpoints. -/
theorem graph_spin_partition_ne_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X : V → Type*} [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v))
    [∀ v, IsProbabilityMeasure (μ v)] (φ : G.edgeFinset → (∀ v, X v) → ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (max 1 G.maxDegree : ℝ))) (hmeas : ∀ e, Measurable (φ e))
    (hlip : ∀ e, IsHammingOneLipschitz (φ e))
    (hdep : ∀ e : G.edgeFinset, DependsOnCoords (e : Sym2 V).toFinset (φ e)) :
    ∫ x, Complex.exp (z * ∑ e : G.edgeFinset, φ e x) ∂Measure.pi μ ≠ 0 := by
  have hz2 : ‖z‖ ≤ 1 / (3 * ((max 1 G.maxDegree : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) - 1)) := by
    convert hz using 2; norm_num
  exact integral_exp_sum_ne_zero_of_isHammingOneLipschitz μ φ (fun e ↦ (e : Sym2 V).toFinset)
    (le_refl 2) (le_max_left 1 G.maxDegree) hz2 hmeas hlip hdep
    (fun e ↦ (G.card_toFinset_mem_edgeFinset e).le) fun v ↦
      (card_filter_edgeFinset_mem_toFinset G v).trans_le
        ((G.degree_le_maxDegree v).trans (le_max_right 1 G.maxDegree))

/-- Quantitative upper and lower modulus bounds for pairwise spin partition functions on `G`. -/
theorem graph_spin_partition_norm_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, IsProbabilityMeasure (μ v)]
    (φ : G.edgeFinset → (∀ v, X v) → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1 / (3 * (max 1 G.maxDegree : ℝ)))
    (hmeas : ∀ e, Measurable (φ e)) (hlip : ∀ e, IsHammingOneLipschitz (φ e))
    (hdep : ∀ e : G.edgeFinset, DependsOnCoords (e : Sym2 V).toFinset (φ e))
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ e x, ‖φ e x‖ ≤ L) :
    Real.exp (-‖z‖ * (G.edgeFinset.card : ℝ) * L) * Real.cos (Real.pi / 4) ^ Fintype.card V ≤
        ‖∫ x, Complex.exp (z * ∑ e : G.edgeFinset, φ e x) ∂Measure.pi μ‖ ∧
      ‖∫ x, Complex.exp (z * ∑ e : G.edgeFinset, φ e x) ∂Measure.pi μ‖ ≤
        Real.exp (‖z‖ * (G.edgeFinset.card : ℝ) * L) := by
  have hz2 : ‖z‖ ≤ 1 / (3 * ((max 1 G.maxDegree : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) - 1)) := by
    convert hz using 2; norm_num
  have hb := norm_integral_exp_sum_bounds_of_isHammingOneLipschitz μ φ
    (fun e ↦ (e : Sym2 V).toFinset) (le_refl 2) (le_max_left 1 G.maxDegree) hz2 hmeas hlip hdep
    (fun e ↦ (G.card_toFinset_mem_edgeFinset e).le)
    (fun v ↦ (card_filter_edgeFinset_mem_toFinset G v).trans_le
      ((G.degree_le_maxDegree v).trans (le_max_right 1 G.maxDegree))) hL hbound
  have hcos : Real.pi / (4 * Real.sqrt (((2 : ℕ) : ℝ) - 1)) = Real.pi / 4 := by norm_num
  simpa only [Fintype.card_coe, hcos] using hb

private lemma card_filter_edges_mem_inc {V E : Type*} (H : MultiHypergraph V E) (v : V)
    {d : DecidablePred fun e : H.edges ↦ v ∈ H.inc (e : E)} :
    (@Finset.filter H.edges (fun e ↦ v ∈ H.inc (e : E)) d Finset.univ).card = H.degree v := by
  rw [MultiHypergraph.degree_def]
  refine Finset.card_bij (fun e _ ↦ (e : E))
    (fun e he ↦ MultiHypergraph.mem_incEdges_iff.mpr
      ⟨e.2, ((@Finset.mem_filter H.edges _ d Finset.univ e).mp he).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
  rcases MultiHypergraph.mem_incEdges_iff.mp he with ⟨heE, hv⟩
  exact ⟨⟨e, heE⟩, (@Finset.mem_filter H.edges _ d Finset.univ ⟨e, heE⟩).mpr
    ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-- Zero-free disc for multi-spin partition functions on a `MultiHypergraph V E` when hyperedges
have size at most `r ≥ 2` and vertices have degree at most `c ≥ 1`. -/
theorem multiHypergraph_spin_partition_ne_zero {V E : Type*} [Fintype V] (H : MultiHypergraph V E)
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v))
    [∀ v, IsProbabilityMeasure (μ v)] (φ : H.edges → (∀ v, X v) → ℂ) {r c : ℕ} (hr : 2 ≤ r)
    (hc : 1 ≤ c) {z : ℂ} (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hmeas : ∀ e, Measurable (φ e)) (hlip : ∀ e, IsHammingOneLipschitz (φ e))
    (hdep : ∀ e : H.edges, DependsOnCoords (H.inc (e : E)) (φ e))
    (hrank : ∀ e ∈ H.edges, (H.inc e).card ≤ r) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ c) :
    ∫ x, Complex.exp (z * ∑ e : H.edges, φ e x) ∂Measure.pi μ ≠ 0 := by
  classical
  refine integral_exp_sum_ne_zero_of_isHammingOneLipschitz μ φ (fun e ↦ H.inc (e : E))
    hr hc hz hmeas hlip hdep (fun e ↦ hrank e.1 e.2) fun v ↦ ?_
  rw [card_filter_edges_mem_inc]
  exact if hv : v ∈ H.verts then hdeg v hv else by rw [H.degree_eq_zero_of_notMem hv]; omega

/-- Quantitative modulus bounds for multi-spin partition functions on a `MultiHypergraph V E`. -/
theorem multiHypergraph_spin_partition_norm_bounds {V E : Type*} [Fintype V]
    (H : MultiHypergraph V E) {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, IsProbabilityMeasure (μ v)] (φ : H.edges → (∀ v, X v) → ℂ)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1))) (hmeas : ∀ e, Measurable (φ e))
    (hlip : ∀ e, IsHammingOneLipschitz (φ e))
    (hdep : ∀ e : H.edges, DependsOnCoords (H.inc (e : E)) (φ e))
    (hrank : ∀ e ∈ H.edges, (H.inc e).card ≤ r) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ c)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ e x, ‖φ e x‖ ≤ L) :
    Real.exp (-‖z‖ * (H.edges.card : ℝ) * L) *
        Real.cos (Real.pi / (4 * Real.sqrt ((r : ℝ) - 1))) ^ Fintype.card V ≤
      ‖∫ x, Complex.exp (z * ∑ e : H.edges, φ e x) ∂Measure.pi μ‖ ∧
      ‖∫ x, Complex.exp (z * ∑ e : H.edges, φ e x) ∂Measure.pi μ‖ ≤
        Real.exp (‖z‖ * (H.edges.card : ℝ) * L) := by
  classical
  simpa only [Fintype.card_coe] using
    norm_integral_exp_sum_bounds_of_isHammingOneLipschitz μ φ (fun e ↦ H.inc (e : E))
      hr hc hz hmeas hlip hdep (fun e ↦ hrank e.1 e.2) (fun v ↦ by
        rw [card_filter_edges_mem_inc]
        exact if hv : v ∈ H.verts then hdeg v hv else by rw [H.degree_eq_zero_of_notMem hv]; omega)
      hL hbound

/-- Zero-free disc for multi-spin partition functions on a set-based `Hypergraph V` over a finite
vertex type, controlled by `max 2 H.maxRank` and `max 1 H.maxDegree`. -/
theorem hypergraph_spin_partition_ne_zero {V : Type*} [Fintype V] (H : Hypergraph V)
    [Fintype H.edgeSet] {X : V → Type*} [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v))
    [∀ v, IsProbabilityMeasure (μ v)] (φ : H.edgeSet → (∀ v, X v) → ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (max 1 H.maxDegree : ℝ) * Real.sqrt ((max 2 H.maxRank : ℝ) - 1)))
    (hmeas : ∀ e, Measurable (φ e)) (hlip : ∀ e, IsHammingOneLipschitz (φ e))
    (hdep : ∀ e : H.edgeSet, DependsOnCoords (Set.toFinite (e : Set V)).toFinset (φ e)) :
    ∫ x, Complex.exp (z * ∑ e : H.edgeSet, φ e x) ∂Measure.pi μ ≠ 0 := by
  classical
  have hz' : ‖z‖ ≤ 1 /
      (3 * ((max 1 H.maxDegree : ℕ) : ℝ) * Real.sqrt (((max 2 H.maxRank : ℕ) : ℝ) - 1)) := by
    convert hz using 3 <;> push_cast <;> rfl
  refine integral_exp_sum_ne_zero_of_isHammingOneLipschitz μ φ
    (fun e : H.edgeSet ↦ (Set.toFinite (e : Set V)).toFinset)
    (le_max_left 2 H.maxRank) (le_max_left 1 H.maxDegree) hz' hmeas hlip hdep
    (fun e ↦ by
      rw [← Set.ncard_eq_toFinset_card (e : Set V) (Set.toFinite _)]
      exact (H.le_maxRank_of_mem (Set.toFinite H.edgeSet) e.2).trans (le_max_right 2 H.maxRank))
    fun v ↦ ?_
  have hcard : (Finset.univ.filter fun e : H.edgeSet ↦
      v ∈ (Set.toFinite (e : Set V)).toFinset).card = H.degree v := by
    rw [Hypergraph.degree_def, Set.ncard_eq_toFinset_card _ (Set.toFinite (H.incEdges v))]
    refine Finset.card_bij (fun e _ ↦ (e : Set V))
      (fun e he ↦ (Set.Finite.mem_toFinset _).mpr (Hypergraph.mem_incEdges_iff.mpr
        ⟨e.2, (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).2⟩))
      (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
    rcases Hypergraph.mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp he) with ⟨heE, hv⟩
    exact ⟨⟨e, heE⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr hv⟩, rfl⟩
  rw [hcard]
  exact if hv : v ∈ H.vertexSet then
    (H.degree_le_maxDegree (Set.toFinite H.vertexSet) hv).trans (le_max_right 1 H.maxDegree)
  else by rw [H.degree_eq_zero_of_notMem hv]; omega

/-! ### 2. Edge-Coloring Models and Tensor Network Contractions -/

/-- Finset of active edge subtypes `{e : H.edges | (e : E) ∈ H.incEdges v}` incident to `v`. -/
noncomputable def incEdgeFinset {V E : Type*} (H : MultiHypergraph V E) (v : V) :
    Finset H.edges :=
  @Finset.filter H.edges (fun e ↦ (e : E) ∈ H.incEdges v) (Classical.decPred _) Finset.univ
/-- Definitional equation for `incEdgeFinset`. -/
theorem incEdgeFinset_def {V E : Type*} (H : MultiHypergraph V E) (v : V) :
    incEdgeFinset H v = @Finset.filter H.edges (fun e ↦ (e : E) ∈ H.incEdges v)
      (Classical.decPred _) Finset.univ := by rfl
/-- Membership characterization for `incEdgeFinset`. -/
@[simp] theorem mem_incEdgeFinset_iff {V E : Type*} {H : MultiHypergraph V E} {v : V}
    {e : H.edges} : e ∈ incEdgeFinset H v ↔ v ∈ H.inc (e : E) := by
  rw [incEdgeFinset_def, @Finset.mem_filter H.edges _ (Classical.decPred _) Finset.univ e,
    MultiHypergraph.mem_incEdges_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨Finset.mem_univ _, e.2, h⟩⟩

/-- Cardinality of `incEdgeFinset H v` equals `H.degree v` (and `(H.dual.inc v).card`). -/
theorem card_incEdgeFinset {V E : Type*} (H : MultiHypergraph V E) (v : V) :
    (incEdgeFinset H v).card = H.degree v := by
  rw [← card_filter_edges_mem_inc H v (d := Classical.decPred _)]; congr 1; ext e
  rw [mem_incEdgeFinset_iff, @Finset.mem_filter H.edges _ (Classical.decPred _) Finset.univ e]
  exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, fun h ↦ h.2⟩

/-- Transpose `(r, c)` duality: the number of vertices in `H.verts` whose incident-edge finset
contains `e : H.edges` equals `(H.inc e).card` (`H.dual.degree e`). -/
theorem card_filter_verts_mem_incEdgeFinset {V E : Type*} (H : MultiHypergraph V E) (e : H.edges)
    {d : DecidablePred fun v : H.verts ↦ e ∈ incEdgeFinset H (v : V)} :
    (@Finset.filter H.verts (fun v ↦ e ∈ incEdgeFinset H (v : V)) d Finset.univ).card =
      (H.inc (e : E)).card := by
  refine Finset.card_bij (fun v _ ↦ (v : V))
    (fun v hv ↦ mem_incEdgeFinset_iff.mp ((@Finset.mem_filter H.verts _ d Finset.univ v).mp hv).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦ ?_
  exact ⟨⟨v, H.inc_subset_verts e.2 hv⟩,
    (@Finset.mem_filter H.verts _ d Finset.univ ⟨v, H.inc_subset_verts e.2 hv⟩).mpr
      ⟨Finset.mem_univ _, mem_incEdgeFinset_iff.mpr hv⟩, rfl⟩

/-- Tensor network contraction (edge-coloring partition function) of `H` over `q`-colorings
`x : H.edges → Fin q`, summing `∏ v ∈ H.verts, ψ v x` over all edge colorings. -/
noncomputable def tensorNetworkContraction {V E : Type*} (H : MultiHypergraph V E) {q : ℕ}
    (ψ : V → (H.edges → Fin q) → ℂ) : ℂ := by
  classical exact ∑ x : H.edges → Fin q, ∏ v ∈ H.verts, ψ v x
/-- Finite-sum equation for `tensorNetworkContraction`. -/
theorem tensorNetworkContraction_def {V E : Type*} [DecidableEq E] (H : MultiHypergraph V E)
    {q : ℕ} (ψ : V → (H.edges → Fin q) → ℂ) :
    tensorNetworkContraction H ψ = ∑ x : H.edges → Fin q, ∏ v ∈ H.verts, ψ v x := by
  unfold tensorNetworkContraction; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

private lemma integral_fintype_uniformOn_pi {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (f : (ι → α) → ℂ) :
    (Fintype.card α : ℂ) ^ Fintype.card ι *
        ∫ x : ι → α, f x ∂Measure.pi (fun _ : ι ↦ uniformOn (Set.univ : Set α)) =
      ∑ x : ι → α, f x := by
  have hpi : Measure.pi (fun _ : ι ↦ uniformOn (Set.univ : Set α)) =
      uniformOn (Set.univ : Set (ι → α)) := by rw [← uniformOn_pi]; simp
  rw [hpi, integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hreal : (uniformOn (Set.univ : Set (ι → α))).real {x} =
      ((Fintype.card α : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [Measure.real, uniformOn_univ, Measure.count_singleton' MeasurableSet.of_discrete,
      ENNReal.toReal_div, ENNReal.toReal_one, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    simp [one_div]
  rw [hreal, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    one_mul]

/-- Exact identity expressing `tensorNetworkContraction H ψ` with `ψ v x = Complex.exp (φ v x)` as
`(q : ℂ) ^ H.edges.card` times the expectation under the product uniform measure. -/
theorem tensorNetworkContraction_eq_card_pow_mul_integral {V E : Type*} (H : MultiHypergraph V E)
    {q : ℕ} [NeZero q] (ψ φ : V → (H.edges → Fin q) → ℂ)
    (hψ : ∀ v ∈ H.verts, ∀ x, ψ v x = Complex.exp (φ v x)) :
    tensorNetworkContraction H ψ = (q : ℂ) ^ H.edges.card *
      ∫ x : H.edges → Fin q, Complex.exp (∑ v ∈ H.verts, φ v x)
        ∂Measure.pi (fun _ : H.edges ↦ uniformOn (Set.univ : Set (Fin q))) := by
  classical
  have hcard := integral_fintype_uniformOn_pi (ι := H.edges) (α := Fin q)
    (fun x ↦ Complex.exp (∑ v ∈ H.verts, φ v x))
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  rw [hcard, tensorNetworkContraction_def]; exact Finset.sum_congr (by ext; simp) fun x _ ↦ by
    rw [Complex.exp_sum]; exact Finset.prod_congr rfl fun v hv ↦ hψ v hv x
private lemma edge_pi_exp_sum_ne_zero {V E α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (H : MultiHypergraph V E) (μ : H.edges → Measure α)
    [∀ e, IsProbabilityMeasure (μ e)] (φ : V → (H.edges → α) → ℂ) {r c : ℕ} (hr : 2 ≤ r)
    (hc : 1 ≤ c) {w : ℂ} (hw : ‖w‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hlip : ∀ v ∈ H.verts, IsHammingOneLipschitz (φ v))
    (hdep : ∀ v ∈ H.verts, DependsOnCoords (incEdgeFinset H v) (φ v))
    (hdeg : ∀ v ∈ H.verts, H.degree v ≤ r) (hrank : ∀ e ∈ H.edges, (H.inc e).card ≤ c) :
    ∫ x : H.edges → α, Complex.exp (w * ∑ v ∈ H.verts, φ v x) ∂Measure.pi μ ≠ 0 := by
  classical
  have hsum : ∀ x : H.edges → α, Complex.exp (w * ∑ v ∈ H.verts, φ v x) =
      Complex.exp (w * ∑ v : H.verts, φ (v : V) x) := fun x ↦ by
    rw [← Finset.sum_attach H.verts]; rfl
  simp_rw [hsum]
  exact integral_exp_sum_ne_zero_of_isHammingOneLipschitz μ
    (fun v : H.verts ↦ φ (v : V)) (fun v : H.verts ↦ incEdgeFinset H (v : V))
    hr hc hw (fun _ ↦ Measurable.of_discrete) (fun v ↦ hlip v.1 v.2) (fun v ↦ hdep v.1 v.2)
    (fun v ↦ (card_incEdgeFinset H v.1).trans_le (hdeg v.1 v.2)) fun e ↦ by
      rw [card_filter_verts_mem_incEdgeFinset]; exact hrank e.1 e.2
/-- Zero-free disc for hypergraph edge-coloring / tensor network contractions when vertex degrees
are at most `r ≥ 2`, hyperedge sizes are at most `c ≥ 1`, and `‖z‖ ≤ 1 / (3 c √(r - 1))`. -/
theorem tensorNetworkContraction_ne_zero {V E : Type*} (H : MultiHypergraph V E) {q : ℕ} [NeZero q]
    (ψ φ : V → (H.edges → Fin q) → ℂ) {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hψ : ∀ v ∈ H.verts, ∀ x, ψ v x = Complex.exp (z * φ v x))
    (hlip : ∀ v ∈ H.verts, IsHammingOneLipschitz (φ v))
    (hdep : ∀ v ∈ H.verts, DependsOnCoords (incEdgeFinset H v) (φ v))
    (hdeg : ∀ v ∈ H.verts, H.degree v ≤ r) (hrank : ∀ e ∈ H.edges, (H.inc e).card ≤ c) :
    tensorNetworkContraction H ψ ≠ 0 := by
  classical
  rw [tensorNetworkContraction_eq_card_pow_mul_integral H ψ (fun v x ↦ z * φ v x) hψ]
  simp_rw [← Finset.mul_sum]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    (edge_pi_exp_sum_ne_zero H _ φ hr hc hz hlip hdep hdeg hrank)
/-- Tensor network contraction on a finite simple graph `G` over `x : G.edgeFinset → Fin q`. -/
noncomputable def graphTensorNetworkContraction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (ψ : V → (G.edgeFinset → Fin q) → ℂ) : ℂ :=
  ∑ x : G.edgeFinset → Fin q, ∏ v : V, ψ v x
/-- Definitional equation for `graphTensorNetworkContraction`. -/
theorem graphTensorNetworkContraction_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (ψ : V → (G.edgeFinset → Fin q) → ℂ) :
    graphTensorNetworkContraction G ψ = ∑ x : G.edgeFinset → Fin q, ∏ v : V, ψ v x := by rfl
/-- Uniform-expectation bridge for `graphTensorNetworkContraction`. -/
theorem graphTensorNetworkContraction_eq_card_pow_mul_integral {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} [NeZero q]
    (ψ φ : V → (G.edgeFinset → Fin q) → ℂ) (hψ : ∀ v x, ψ v x = Complex.exp (φ v x)) :
    graphTensorNetworkContraction G ψ = (q : ℂ) ^ G.edgeFinset.card *
      ∫ x : G.edgeFinset → Fin q, Complex.exp (∑ v : V, φ v x)
        ∂Measure.pi (fun _ : G.edgeFinset ↦ uniformOn (Set.univ : Set (Fin q))) := by
  have hcard := integral_fintype_uniformOn_pi (ι := G.edgeFinset) (α := Fin q)
    (fun x ↦ Complex.exp (∑ v : V, φ v x))
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  rw [hcard, graphTensorNetworkContraction_def]; exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Complex.exp_sum]; exact Finset.prod_congr rfl fun v _ ↦ hψ v x

/-- Zero-free disc for graph tensor network contractions (`c = 2`, `r = max 2 G.maxDegree`):
`graphTensorNetworkContraction G ψ ≠ 0` whenever `‖z‖ ≤ 1 / (6 * √(max 2 G.maxDegree - 1))`. -/
theorem graphTensorNetworkContraction_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} [NeZero q]
    (ψ φ : V → (G.edgeFinset → Fin q) → ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (6 * Real.sqrt ((max 2 G.maxDegree : ℝ) - 1)))
    (hψ : ∀ v x, ψ v x = Complex.exp (z * φ v x)) (hlip : ∀ v, IsHammingOneLipschitz (φ v))
    (hdep : ∀ v, DependsOnCoords
      (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V).toFinset) (φ v)) :
    graphTensorNetworkContraction G ψ ≠ 0 := by
  rw [graphTensorNetworkContraction_eq_card_pow_mul_integral G ψ (fun v x ↦ z * φ v x) hψ]
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))) ?_
  simp_rw [← Finset.mul_sum]
  have hz2 : ‖z‖ ≤ 1 / (3 * ((2 : ℕ) : ℝ) * Real.sqrt (((max 2 G.maxDegree : ℕ) : ℝ) - 1)) := by
    convert hz using 2; push_cast; ring
  refine integral_exp_sum_ne_zero_of_isHammingOneLipschitz
    (fun _ : G.edgeFinset ↦ uniformOn (Set.univ : Set (Fin q))) φ
    (fun v ↦ Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V).toFinset)
    (le_max_left 2 G.maxDegree) (by decide : 1 ≤ 2) hz2 (fun _ ↦ Measurable.of_discrete) hlip hdep
    (fun v ↦ (card_filter_edgeFinset_mem_toFinset G v).trans_le
      ((G.degree_le_maxDegree v).trans (le_max_right 2 G.maxDegree))) fun e ↦ ?_
  have hfeq : (Finset.univ.filter fun v : V ↦
      e ∈ Finset.univ.filter fun e' : G.edgeFinset ↦ v ∈ (e' : Sym2 V).toFinset) =
      (e : Sym2 V).toFinset := by ext v; simp
  rw [hfeq, G.card_toFinset_mem_edgeFinset e]

/-! ### 3. Hypergraph Perfect Matchings, Exponential Tilts, and Bernoulli Edge Selection -/

/-- Number of selected edges incident to `v` under a Boolean edge selection `M`. -/
noncomputable def selectedIncidentCount {V E : Type*} (H : MultiHypergraph V E)
    (M : H.edges → Bool) (v : V) : ℕ := ((incEdgeFinset H v).filter fun e ↦ M e = true).card
/-- Definitional equation for `selectedIncidentCount`. -/
theorem selectedIncidentCount_def {V E : Type*} (H : MultiHypergraph V E) (M : H.edges → Bool)
    (v : V) :
    selectedIncidentCount H M v = ((incEdgeFinset H v).filter fun e ↦ M e = true).card := by rfl
/-- `selectedIncidentCount H · v` depends only on `incEdgeFinset H v`. -/
theorem dependsOnCoords_selectedIncidentCount {V E : Type*} (H : MultiHypergraph V E) (v : V) :
    DependsOnCoords (incEdgeFinset H v) (fun M : H.edges → Bool ↦ selectedIncidentCount H M v) := by
  rw [dependsOnCoords_iff]; intro M₁ M₂ hM; simp only [selectedIncidentCount_def]
  exact congrArg Finset.card (Finset.filter_congr fun e he ↦ by rw [hM e he])

/-- Changing a single edge in `M` alters `selectedIncidentCount` at any vertex by at most `1`. -/
theorem abs_selectedIncidentCount_sub_le_one {V E : Type*} (H : MultiHypergraph V E) (v : V)
    {M₁ M₂ : H.edges → Bool} {e₀ : H.edges} (h : ∀ e, e ≠ e₀ → M₁ e = M₂ e) :
    |(selectedIncidentCount H M₁ v : ℝ) - (selectedIncidentCount H M₂ v : ℝ)| ≤ 1 := by
  classical
  have hsum : ∀ M, (selectedIncidentCount H M v : ℝ) =
      ∑ e ∈ incEdgeFinset H v, if M e then (1 : ℝ) else 0 := fun M ↦ by
    rw [selectedIncidentCount_def, Finset.card_filter]; push_cast; rfl
  rw [hsum M₁, hsum M₂, ← Finset.sum_sub_distrib]
  by_cases he₀ : e₀ ∈ incEdgeFinset H v
  · rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by simp [h e hne]) (fun hn ↦ (hn he₀).elim)]
    cases M₁ e₀ <;> cases M₂ e₀ <;> norm_num
  · rw [Finset.sum_eq_zero fun e he ↦ by simp [h e (fun hEq ↦ he₀ (hEq ▸ he))]]; norm_num

/-- A Boolean edge selection `M` is a *perfect matching* of `H` if every `v ∈ H.verts` belongs to
exactly one selected hyperedge. -/
def IsPerfectMatching {V E : Type*} (H : MultiHypergraph V E) (M : H.edges → Bool) : Prop :=
  ∀ v ∈ H.verts, selectedIncidentCount H M v = 1
/-- Characterization of `IsPerfectMatching`. -/
@[simp] theorem isPerfectMatching_iff {V E : Type*} {H : MultiHypergraph V E} {M : H.edges → Bool} :
    IsPerfectMatching H M ↔ ∀ v ∈ H.verts, selectedIncidentCount H M v = 1 := by rfl

/-- Summing `∏ v ∈ H.verts, (if selectedIncidentCount H M v = 1 then 1 else 0)` over Boolean edge
selections counts the exact number of perfect matchings of `H`. -/
theorem sum_prod_indicator_eq_card_perfectMatchings {V E : Type*} [DecidableEq E]
    (H : MultiHypergraph V E) :
    (∑ M : H.edges → Bool,
      ∏ v ∈ H.verts, (if selectedIncidentCount H M v = 1 then (1 : ℂ) else 0)) =
      (Nat.card {M : H.edges → Bool // IsPerfectMatching H M} : ℂ) := by
  classical
  have hterm : ∀ M : H.edges → Bool,
      (∏ v ∈ H.verts, (if selectedIncidentCount H M v = 1 then (1 : ℂ) else 0)) =
        if IsPerfectMatching H M then 1 else 0 := fun M ↦ by
    by_cases hM : IsPerfectMatching H M
    · simp only [hM, ↓reduceIte]
      exact Finset.prod_eq_one fun v hv ↦ by simp [isPerfectMatching_iff.mp hM v hv]
    · simp only [hM, ↓reduceIte]; rw [isPerfectMatching_iff] at hM; push Not at hM
      rcases hM with ⟨v, hv, hne⟩; exact Finset.prod_eq_zero hv (by simp [hne])
  simp_rw [hterm, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Viewing `x : H.edges → Fin 2` as edge selections (`x e = 1`), the `0`/`1` vertex-indicator
`tensorNetworkContraction` equals the number of perfect matchings of `H`. -/
theorem tensorNetworkContraction_eq_card_perfectMatchings {V E : Type*} (H : MultiHypergraph V E) :
    tensorNetworkContraction H
      (fun v (x : H.edges → Fin 2) ↦
        if selectedIncidentCount H (fun e ↦ decide (x e = 1)) v = 1 then 1 else 0) =
      (Nat.card {M : H.edges → Bool // IsPerfectMatching H M} : ℂ) := by
  classical
  rw [tensorNetworkContraction_def, ← sum_prod_indicator_eq_card_perfectMatchings H]
  refine Finset.sum_bij (fun x _ e ↦ decide (x e = 1)) (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ h ↦ funext fun e ↦ ?_) (fun M _ ↦ ⟨fun e ↦ if M e then 1 else 0,
      Finset.mem_univ _, funext fun e ↦ by dsimp only; by_cases hMe : M e = true <;> simp [hMe]⟩)
    fun _ _ ↦ rfl
  have he := congrFun h e
  revert he; generalize x₁ e = a; generalize x₂ e = b; fin_cases a <;> fin_cases b <;> decide

/-- Single-vertex matching-violation indicator (`0` if `count = 1`, else `1`). -/
noncomputable def matchingViolationIndicator {V E : Type*} (H : MultiHypergraph V E) (v : V)
    (M : H.edges → Bool) : ℂ := if selectedIncidentCount H M v = 1 then 0 else 1
/-- Definitional equation for `matchingViolationIndicator`. -/
theorem matchingViolationIndicator_def {V E : Type*} (H : MultiHypergraph V E) (v : V)
    (M : H.edges → Bool) :
    matchingViolationIndicator H v M = if selectedIncidentCount H M v = 1 then 0 else 1 := by rfl
/-- `matchingViolationIndicator H v` depends only on `incEdgeFinset H v` and is Hamming
`1`-Lipschitz. -/
theorem matchingViolationIndicator_spec {V E : Type*} (H : MultiHypergraph V E) (v : V) :
    DependsOnCoords (incEdgeFinset H v) (matchingViolationIndicator H v) ∧
      IsHammingOneLipschitz (matchingViolationIndicator H v) :=
  ⟨(dependsOnCoords_selectedIncidentCount H v).comp (fun k ↦ if k = 1 then (0 : ℂ) else 1), by
    rw [isHammingOneLipschitz_iff]; intro _ _ _ _
    simp only [matchingViolationIndicator_def]; split_ifs <;> norm_num⟩

/-- Number of vertices in `H.verts` where the perfect-matching condition `count = 1` fails. -/
noncomputable def matchingViolationCount {V E : Type*} (H : MultiHypergraph V E)
    (M : H.edges → Bool) : ℕ :=
  (@Finset.filter V (fun v ↦ selectedIncidentCount H M v ≠ 1) (Classical.decPred _) H.verts).card
/-- Definitional equation for `matchingViolationCount`. -/
theorem matchingViolationCount_def {V E : Type*} (H : MultiHypergraph V E) (M : H.edges → Bool) :
    matchingViolationCount H M = (@Finset.filter V (fun v ↦ selectedIncidentCount H M v ≠ 1)
      (Classical.decPred _) H.verts).card := by rfl
/-- `matchingViolationCount H M = 0` if and only if `M` is a perfect matching of `H`. -/
theorem matchingViolationCount_eq_zero_iff {V E : Type*} (H : MultiHypergraph V E)
    (M : H.edges → Bool) : matchingViolationCount H M = 0 ↔ IsPerfectMatching H M := by
  rw [matchingViolationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    isPerfectMatching_iff]
  refine ⟨fun h v hv ↦ by_contra fun hne ↦
    h v ((@Finset.mem_filter V _ (Classical.decPred _) H.verts v).mpr ⟨hv, hne⟩), fun h v hv ↦ ?_⟩
  rcases (@Finset.mem_filter V _ (Classical.decPred _) H.verts v).mp hv with ⟨hvV, hne⟩
  exact hne (h v hvV)

/-- Step-tilted perfect-matching partition function assigning factor `1` at vertices with
`selectedIncidentCount H M v = 1` and `1 - δ` otherwise. -/
noncomputable def stepTiltedMatchingSum {V E : Type*} (H : MultiHypergraph V E) (δ : ℝ) : ℂ := by
  classical exact ∑ M : H.edges → Bool,
    ∏ v ∈ H.verts, if selectedIncidentCount H M v = 1 then (1 : ℂ) else ((1 - δ : ℝ) : ℂ)
/-- Finite-sum equation for `stepTiltedMatchingSum`. -/
theorem stepTiltedMatchingSum_def {V E : Type*} [DecidableEq E] (H : MultiHypergraph V E)
    (δ : ℝ) : stepTiltedMatchingSum H δ = ∑ M : H.edges → Bool, ∏ v ∈ H.verts,
      if selectedIncidentCount H M v = 1 then (1 : ℂ) else ((1 - δ : ℝ) : ℂ) := by
  unfold stepTiltedMatchingSum; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Every edge selection `M` violating the matching condition at `b` vertices contributes exact
weight `(1 - δ) ^ b`, and every perfect matching contributes weight `1`. -/
theorem prod_stepTiltedWeight_eq {V E : Type*} (H : MultiHypergraph V E) (δ : ℝ)
    (M : H.edges → Bool) :
    (∏ v ∈ H.verts, (if selectedIncidentCount H M v = 1 then (1 : ℂ) else ((1 - δ : ℝ) : ℂ))) =
        ((1 - δ : ℝ) : ℂ) ^ matchingViolationCount H M ∧
      (IsPerfectMatching H M →
        (∏ v ∈ H.verts,
          (if selectedIncidentCount H M v = 1 then (1 : ℂ) else ((1 - δ : ℝ) : ℂ))) = 1) := by
  classical
  have hconv : matchingViolationCount H M =
      (H.verts.filter fun v ↦ ¬ selectedIncidentCount H M v = 1).card := by
    rw [matchingViolationCount_def]; congr 1; ext v; simp
  have hprod :
      (∏ v ∈ H.verts, (if selectedIncidentCount H M v = 1 then (1 : ℂ) else ((1 - δ : ℝ) : ℂ))) =
        ((1 - δ : ℝ) : ℂ) ^ matchingViolationCount H M := by
    rw [hconv, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  exact ⟨hprod, fun hM ↦ by rw [hprod, (matchingViolationCount_eq_zero_iff H M).mpr hM, pow_zero]⟩

/-- Complexified step-tilted partition function
`∑ M, Complex.exp (z * log(1 - δ) * ∑ v ∈ H.verts, matchingViolationIndicator H v M)`. -/
noncomputable def complexStepTiltedPartition {V E : Type*} (H : MultiHypergraph V E)
    (δ : ℝ) (z : ℂ) : ℂ := by
  classical
  exact ∑ M : H.edges → Bool,
    Complex.exp (z * ((Real.log (1 - δ) : ℝ) : ℂ) * ∑ v ∈ H.verts, matchingViolationIndicator H v M)
/-- Finite-sum equation for `complexStepTiltedPartition`. -/
theorem complexStepTiltedPartition_def {V E : Type*} [DecidableEq E] (H : MultiHypergraph V E)
    (δ : ℝ) (z : ℂ) : complexStepTiltedPartition H δ z = ∑ M : H.edges → Bool,
      Complex.exp (z * ((Real.log (1 - δ) : ℝ) : ℂ) *
        ∑ v ∈ H.verts, matchingViolationIndicator H v M) := by
  unfold complexStepTiltedPartition; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- For `δ < 1`, `complexStepTiltedPartition H δ 1` equals `stepTiltedMatchingSum H δ`. -/
theorem complexStepTiltedPartition_one {V E : Type*} (H : MultiHypergraph V E) {δ : ℝ}
    (hδ : δ < 1) : complexStepTiltedPartition H δ 1 = stepTiltedMatchingSum H δ := by
  classical
  rw [complexStepTiltedPartition_def, stepTiltedMatchingSum_def]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [one_mul, Finset.mul_sum, Complex.exp_sum]; refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [matchingViolationIndicator_def]; split_ifs
  · simp
  · rw [mul_one, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
private lemma sum_bool_exp_ne_zero {V E : Type*} [DecidableEq E] (H : MultiHypergraph V E)
    (φ : V → (H.edges → Bool) → ℂ) {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hlip : ∀ v ∈ H.verts, IsHammingOneLipschitz (φ v))
    (hdep : ∀ v ∈ H.verts, DependsOnCoords (incEdgeFinset H v) (φ v))
    (hdeg : ∀ v ∈ H.verts, H.degree v ≤ r) (hrank : ∀ e ∈ H.edges, (H.inc e).card ≤ c) :
    (∑ M : H.edges → Bool, Complex.exp (w * ∑ v ∈ H.verts, φ v M)) ≠ 0 := by
  rw [← integral_fintype_uniformOn_pi]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (edge_pi_exp_sum_ne_zero H _ φ hr hc hw hlip hdep hdeg hrank)
/-- Nonvanishing of `complexStepTiltedPartition H δ z` whenever `0 ≤ δ < 1` and
`‖z‖ * (-Real.log (1 - δ)) ≤ 1 / (3 c √(r - 1))`. -/
theorem complexStepTiltedPartition_ne_zero {V E : Type*} (H : MultiHypergraph V E) {r c : ℕ}
    (hr : 2 ≤ r) (hc : 1 ≤ c) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ r)
    (hrank : ∀ e ∈ H.edges, (H.inc e).card ≤ c) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {z : ℂ}
    (hz : ‖z‖ * (-Real.log (1 - δ)) ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1))) :
    complexStepTiltedPartition H δ z ≠ 0 := by
  classical
  have hnorm : ‖z * ((Real.log (1 - δ) : ℝ) : ℂ)‖ ≤
      1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith))]; exact hz
  rw [complexStepTiltedPartition_def]
  exact sum_bool_exp_ne_zero H (matchingViolationIndicator H) hr hc hnorm
    (fun v _ ↦ (matchingViolationIndicator_spec H v).2)
    (fun v _ ↦ (matchingViolationIndicator_spec H v).1) hdeg hrank

/-- Explicit `δ = Ω(1 / (c √r))` complex-neighborhood zero-freeness: for
`0 ≤ δ ≤ 1 / (6 c √(r - 1))`, `complexStepTiltedPartition H δ z ≠ 0` on `‖z‖ ≤ 5 / 3` and
`stepTiltedMatchingSum H δ ≠ 0`. -/
theorem complexStepTiltedPartition_ne_zero_of_delta_le {V E : Type*} (H : MultiHypergraph V E)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ r)
    (hrank : ∀ e ∈ H.edges, (H.inc e).card ≤ c) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1))) :
    (∀ z : ℂ, ‖z‖ ≤ 5 / 3 → complexStepTiltedPartition H δ z ≠ 0) ∧
      stepTiltedMatchingSum H δ ≠ 0 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hsqrt : 1 ≤ Real.sqrt ((r : ℝ) - 1) := Real.one_le_sqrt.mpr (by linarith)
  have hδ6 : δ ≤ 1 / 6 := hδ.trans
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith))
  have hlog_le : -Real.log (1 - δ) ≤ 1 / (5 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)) := by
    have hEq : δ / (1 - δ) + 1 = (1 - δ)⁻¹ := by
      have : 1 - δ ≠ 0 := by linarith
      field_simp; ring
    have hb : -Real.log (1 - δ) ≤ δ / (1 - δ) := by
      rw [← Real.log_inv]
      exact (Real.log_le_log (inv_pos.mpr (by linarith))
        (by simpa only [hEq] using Real.add_one_le_exp (δ / (1 - δ)))).trans_eq (Real.log_exp _)
    have hdiv : δ / (1 - δ) ≤ (6 / 5) * δ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    exact hb.trans (hdiv.trans ((mul_le_mul_of_nonneg_left hδ (by norm_num)).trans_eq
      (by field_simp)))
  have hz_all : ∀ z : ℂ, ‖z‖ ≤ 5 / 3 → complexStepTiltedPartition H δ z ≠ 0 := fun z hz ↦
    complexStepTiltedPartition_ne_zero H hr hc hdeg hrank hδ0 (by linarith)
      ((mul_le_mul hz hlog_le (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith)))
        (by norm_num)).trans_eq (by field_simp))
  exact ⟨hz_all, by
    rw [← complexStepTiltedPartition_one H (by linarith)]; exact hz_all 1 (by norm_num)⟩

/-- Linear-violation potential `|selectedIncidentCount H M v - 1|` valued in `ℂ`. -/
noncomputable def linearMatchingViolation {V E : Type*} (H : MultiHypergraph V E) (v : V)
    (M : H.edges → Bool) : ℂ := ((|(selectedIncidentCount H M v : ℝ) - 1| : ℝ) : ℂ)
/-- Definitional equation for `linearMatchingViolation`. -/
theorem linearMatchingViolation_def {V E : Type*} (H : MultiHypergraph V E) (v : V)
    (M : H.edges → Bool) :
    linearMatchingViolation H v M = ((|(selectedIncidentCount H M v : ℝ) - 1| : ℝ) : ℂ) := by rfl
/-- `linearMatchingViolation H v` depends only on `incEdgeFinset H v` and is `1`-Lipschitz. -/
theorem linearMatchingViolation_spec {V E : Type*} (H : MultiHypergraph V E) (v : V) :
    DependsOnCoords (incEdgeFinset H v) (linearMatchingViolation H v) ∧
      IsHammingOneLipschitz (linearMatchingViolation H v) := by
  refine ⟨(dependsOnCoords_selectedIncidentCount H v).comp
    (fun k : ℕ ↦ ((|(k : ℝ) - 1| : ℝ) : ℂ)), ?_⟩
  rw [isHammingOneLipschitz_iff]; intro M₁ M₂ _ h
  rw [linearMatchingViolation_def, linearMatchingViolation_def, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]; exact abs_selectedIncidentCount_sub_le_one H v h

/-- Zero-free disc for the linear-violation exponentially tilted matching sum when
`‖z‖ ≤ 1 / (3 c √(r - 1))`. -/
theorem linearTiltedMatchingSum_ne_zero {V E : Type*} [DecidableEq E] (H : MultiHypergraph V E)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ r)
    (hrank : ∀ e ∈ H.edges, (H.inc e).card ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1))) :
    (∑ M : H.edges → Bool,
      Complex.exp (-z * ∑ v ∈ H.verts, linearMatchingViolation H v M)) ≠ 0 :=
  sum_bool_exp_ne_zero H (linearMatchingViolation H) hr hc (by simpa only [norm_neg] using hz)
    (fun v _ ↦ (linearMatchingViolation_spec H v).2)
    (fun v _ ↦ (linearMatchingViolation_spec H v).1) hdeg hrank
/-- Zero-free disc for hypergraph Boolean edge-selection partition functions under arbitrary
independent Bernoulli edge probabilities `p : H.edges → unitInterval`. -/
theorem bernoulli_edge_partition_ne_zero {V E : Type*} (H : MultiHypergraph V E)
    (p : H.edges → unitInterval) (φ : V → (H.edges → Bool) → ℂ) {r c : ℕ} (hr : 2 ≤ r)
    (hc : 1 ≤ c) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ r)
    (hrank : ∀ e ∈ H.edges, (H.inc e).card ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hlip : ∀ v ∈ H.verts, IsHammingOneLipschitz (φ v))
    (hdep : ∀ v ∈ H.verts, DependsOnCoords (incEdgeFinset H v) (φ v)) :
    ∫ M : H.edges → Bool, Complex.exp (z * ∑ v ∈ H.verts, φ v M)
      ∂Measure.pi (fun e ↦ bernoulliMeasure true false (p e)) ≠ 0 :=
  edge_pi_exp_sum_ne_zero H _ φ hr hc hz hlip hdep hdeg hrank
/-- Under independent Bernoulli edge selection `p`, the expected number of selected edges
incident to `v` equals `∑ e ∈ incEdgeFinset H v, (p e : ℝ)`. -/
theorem integral_selectedIncidentCount_bernoulli {V E : Type*} (H : MultiHypergraph V E)
    (p : H.edges → unitInterval) (v : V) :
    (∫ M : H.edges → Bool, (selectedIncidentCount H M v : ℝ)
      ∂Measure.pi (fun e ↦ bernoulliMeasure true false (p e))) =
      ∑ e ∈ incEdgeFinset H v, (p e : ℝ) := by
  classical
  have hsum : (fun M : H.edges → Bool ↦ (selectedIncidentCount H M v : ℝ)) =
      fun M ↦ ∑ e ∈ incEdgeFinset H v, if M e then (1 : ℝ) else 0 := by
    ext M; rw [selectedIncidentCount_def, Finset.card_filter]; push_cast; rfl
  rw [hsum, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hmp := MeasureTheory.measurePreserving_eval
    (fun e' : H.edges ↦ bernoulliMeasure true false (p e')) e
  have hf : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) := Measurable.of_discrete
  have hev : (∫ M : H.edges → Bool, (if M e then (1 : ℝ) else 0)
      ∂Measure.pi (fun e' ↦ bernoulliMeasure true false (p e'))) =
      ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂bernoulliMeasure true false (p e) := by
    rw [← hmp.map_eq]; symm
    exact integral_map (measurable_pi_apply e).aemeasurable hf.aestronglyMeasurable
  rw [hev, integral_bernoulliMeasure]; simp
/-- Edge probability assignment `p : H.edges → unitInterval` is a *fractional perfect matching*
of `H` if incident edge probabilities sum to `1` at every `v ∈ H.verts`. -/
def IsFractionalPerfectMatching {V E : Type*} (H : MultiHypergraph V E)
    (p : H.edges → unitInterval) : Prop := ∀ v ∈ H.verts, ∑ e ∈ incEdgeFinset H v, (p e : ℝ) = 1
/-- Characterization of `IsFractionalPerfectMatching`. -/
@[simp] theorem isFractionalPerfectMatching_iff {V E : Type*} {H : MultiHypergraph V E}
    {p : H.edges → unitInterval} :
    IsFractionalPerfectMatching H p ↔ ∀ v ∈ H.verts, ∑ e ∈ incEdgeFinset H v, (p e : ℝ) = 1 :=
  by rfl
/-- Expected selected incident count at `v ∈ H.verts` is `1` for any fractional perfect matching. -/
theorem integral_selectedIncidentCount_of_isFractionalPerfectMatching {V E : Type*}
    (H : MultiHypergraph V E) {p : H.edges → unitInterval} (hp : IsFractionalPerfectMatching H p)
    {v : V} (hv : v ∈ H.verts) : (∫ M : H.edges → Bool, (selectedIncidentCount H M v : ℝ)
      ∂Measure.pi (fun e ↦ bernoulliMeasure true false (p e))) = 1 := by
  rw [integral_selectedIncidentCount_bernoulli, hp v hv]
/-- On an `r`-regular `H` (`1 ≤ r`), constant weight `1 / r` is a fractional perfect matching. -/
theorem isFractionalPerfectMatching_const_inv_of_isRegular {V E : Type*} (H : MultiHypergraph V E)
    {r : ℕ} (hr : 1 ≤ r) (hreg : H.IsRegular r) :
    IsFractionalPerfectMatching H (fun _ ↦ ⟨1 / (r : ℝ), ⟨by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hr) (Nat.cast_nonneg r)⟩⟩) := by
  rw [isFractionalPerfectMatching_iff]; intro v hv
  have hdeg := (card_incEdgeFinset H v).trans (MultiHypergraph.isRegular_iff.mp hreg v hv)
  simp [hdeg, Nat.cast_ne_zero.mpr (by omega : r ≠ 0)]
/-- On an `r`-regular `H` (`1 ≤ r`), `1 / r`-Bernoulli edge selection gives expected incident
selected count `1` at every `v ∈ H.verts`. -/
theorem integral_selectedIncidentCount_const_inv_of_isRegular {V E : Type*}
    (H : MultiHypergraph V E) {r : ℕ} (hr : 1 ≤ r) (hreg : H.IsRegular r)
    {v : V} (hv : v ∈ H.verts) : (∫ M : H.edges → Bool, (selectedIncidentCount H M v : ℝ)
      ∂Measure.pi (fun _ ↦ bernoulliMeasure true false ⟨1 / (r : ℝ), ⟨by positivity,
        div_le_one_of_le₀ (by exact_mod_cast hr) (Nat.cast_nonneg r)⟩⟩)) = 1 :=
  integral_selectedIncidentCount_of_isFractionalPerfectMatching H
    (isFractionalPerfectMatching_const_inv_of_isRegular H hr hreg) hv

/-! ### 4. Numerical Integration on the Unit Cube `[0, 1]^n` -/

/-- Zero-free disc for Lebesgue integration of `Complex.exp (z * ∑ i : Fin m, φ i x)` over
`Fin n → unitInterval`. -/
theorem unitCube_integral_exp_sum_ne_zero {n m : ℕ} (φ : Fin m → (Fin n → unitInterval) → ℂ)
    (J : Fin m → Finset (Fin n)) {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1))) (hmeas : ∀ i, Measurable (φ i))
    (hlip : ∀ i, IsHammingOneLipschitz (φ i)) (hdep : ∀ i, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i, (J i).card ≤ r)
    (hdeg : ∀ j, (Finset.univ.filter fun i : Fin m ↦ j ∈ J i).card ≤ c) :
    (∫ x : Fin n → unitInterval, Complex.exp (z * ∑ i : Fin m, φ i x)) ≠ 0 :=
  integral_exp_sum_ne_zero_fin (fun _ : Fin n ↦ (volume : Measure unitInterval))
    φ J hr hc hz hmeas hlip hdep hcard hdeg
/-- Quantitative modulus bounds for Lebesgue integration over `Fin n → unitInterval`. -/
theorem unitCube_norm_integral_exp_sum_bounds {n m : ℕ} (φ : Fin m → (Fin n → unitInterval) → ℂ)
    (J : Fin m → Finset (Fin n)) {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1))) (hmeas : ∀ i, Measurable (φ i))
    (hlip : ∀ i, IsHammingOneLipschitz (φ i)) (hdep : ∀ i, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i, (J i).card ≤ r)
    (hdeg : ∀ j, (Finset.univ.filter fun i : Fin m ↦ j ∈ J i).card ≤ c)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ i x, ‖φ i x‖ ≤ L) :
    Real.exp (-‖z‖ * (m : ℝ) * L) * Real.cos (Real.pi / (4 * Real.sqrt ((r : ℝ) - 1))) ^ n ≤
      ‖∫ x : Fin n → unitInterval, Complex.exp (z * ∑ i : Fin m, φ i x)‖ ∧
      ‖∫ x : Fin n → unitInterval, Complex.exp (z * ∑ i : Fin m, φ i x)‖ ≤
        Real.exp (‖z‖ * (m : ℝ) * L) :=
  norm_integral_exp_sum_bounds_fin (fun _ : Fin n ↦ (volume : Measure unitInterval))
    φ J hr hc hz hmeas hlip hdep hcard hdeg hL hbound

/-! ### 5. Concrete Non-Vacuity Witness -/

private lemma selectedIncidentCount_univ {V E : Type*} [Fintype E] [DecidableEq V]
    (H : MultiHypergraph V E) (hE : H.edges = Finset.univ) (f : E → Bool) (v : V) :
    selectedIncidentCount H (fun e ↦ f e.1) v =
      (Finset.univ.filter fun e : E ↦ v ∈ H.inc e ∧ f e = true).card := by
  classical
  rw [selectedIncidentCount_def]
  refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun e he ↦ ?_
  · rw [Finset.mem_filter, mem_incEdgeFinset_iff] at he; exact Finset.mem_filter.mpr ⟨by simp, he⟩
  · rcases Finset.mem_filter.mp he with ⟨_, hv, hf⟩
    exact ⟨⟨e, hE ▸ Finset.mem_univ e⟩,
      Finset.mem_filter.mpr ⟨mem_incEdgeFinset_iff.mpr hv, hf⟩, rfl⟩

/-- Concrete non-vacuity witness on `MultiHypergraph.regularCycleWitness` (`r = 2`, `c = 2`, zero
perfect matchings yet nonvanishing step-tilted and linear-violation sums and unit `1 / 2`-Bernoulli
incident expectation) and `MultiHypergraph.nonuniformWitness` (positive matching witness). -/
theorem regularCycleWitness_tilted_matching_nonvacuity :
    (∃ M, IsPerfectMatching MultiHypergraph.nonuniformWitness M) ∧
      (¬ ∃ M, IsPerfectMatching MultiHypergraph.regularCycleWitness M) ∧
      stepTiltedMatchingSum MultiHypergraph.regularCycleWitness (1 / 12) ≠ 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 5 / 3 →
        complexStepTiltedPartition MultiHypergraph.regularCycleWitness (1 / 12) z ≠ 0) ∧
      (∑ M : MultiHypergraph.regularCycleWitness.edges → Bool,
        Complex.exp (-(1 / 6 : ℂ) * ∑ v ∈ MultiHypergraph.regularCycleWitness.verts,
          linearMatchingViolation MultiHypergraph.regularCycleWitness v M)) ≠ 0 ∧
      (∀ v ∈ MultiHypergraph.regularCycleWitness.verts,
        (∫ M : MultiHypergraph.regularCycleWitness.edges → Bool,
          (selectedIncidentCount MultiHypergraph.regularCycleWitness M v : ℝ)
          ∂Measure.pi (fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)) = 1) := by
  obtain ⟨hunif, hreg, _⟩ := MultiHypergraph.regularCycleWitness_spec
  have hdeg : ∀ v ∈ MultiHypergraph.regularCycleWitness.verts,
      MultiHypergraph.regularCycleWitness.degree v ≤ 2 :=
    fun v hv ↦ (MultiHypergraph.isRegular_iff.mp hreg v hv).le
  have hrank : ∀ e ∈ MultiHypergraph.regularCycleWitness.edges,
      (MultiHypergraph.regularCycleWitness.inc e).card ≤ 2 :=
    fun e he ↦ (MultiHypergraph.isUniform_iff.mp hunif e he).le
  have hδ : (1 / 12 : ℝ) ≤ 1 / (6 * (2 : ℝ) * Real.sqrt ((2 : ℝ) - 1)) := by norm_num
  have hz : ‖(1 / 6 : ℂ)‖ ≤ 1 / (3 * (2 : ℝ) * Real.sqrt ((2 : ℝ) - 1)) := by
    rw [show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
  obtain ⟨hcplx, hstep⟩ := complexStepTiltedPartition_ne_zero_of_delta_le _
    (le_refl 2) (by norm_num) hdeg hrank (by norm_num) hδ
  refine ⟨?_, ?_, hstep, hcplx, ?_, fun v hv ↦ ?_⟩
  · rcases MultiHypergraph.nonuniformWitness_def with ⟨_, hE, h0, h1, h2⟩
    refine ⟨fun e ↦ decide ((e : Fin 3) ≠ 0), isPerfectMatching_iff.mpr fun v _ ↦ ?_⟩
    rw [selectedIncidentCount_univ _ hE (fun e ↦ decide (e ≠ 0))]
    have hcard : ∀ u : Fin 4, (Finset.univ.filter fun e : Fin 3 ↦
        u ∈ MultiHypergraph.nonuniformWitness.inc e ∧ decide (e ≠ 0) = true) =
        if u = 3 then {2} else {1} := fun u ↦ by
      fin_cases u <;> (ext e; fin_cases e <;> simp [h0, h1, h2])
    rw [hcard v]; split_ifs <;> rfl
  · rcases MultiHypergraph.regularCycleWitness_def with ⟨hV, hE, h0, h1, h2⟩
    rintro ⟨M, hM⟩
    let f : Fin 3 → Bool := fun e ↦ M ⟨e, hE ▸ Finset.mem_univ e⟩
    have hf : ∀ v : Fin 3,
        (if v ∈ MultiHypergraph.regularCycleWitness.inc 0 ∧ f 0 = true then 1 else 0) +
        (if v ∈ MultiHypergraph.regularCycleWitness.inc 1 ∧ f 1 = true then 1 else 0) +
        (if v ∈ MultiHypergraph.regularCycleWitness.inc 2 ∧ f 2 = true then 1 else 0) = 1 :=
      fun v ↦ by
        have hv := isPerfectMatching_iff.mp hM v (hV ▸ Finset.mem_univ v)
        rwa [selectedIncidentCount_univ _ hE f v, Finset.card_filter, Fin.sum_univ_three] at hv
    have c0 := hf 0; have c1 := hf 1; have c2 := hf 2
    rw [h0, h1, h2] at c0 c1 c2
    revert c0 c1 c2; generalize f 0 = b0; generalize f 1 = b1; generalize f 2 = b2; decide +revert
  · exact linearTiltedMatchingSum_ne_zero MultiHypergraph.regularCycleWitness
      (le_refl 2) (by norm_num) hdeg hrank hz
  · convert integral_selectedIncidentCount_const_inv_of_isRegular
      MultiHypergraph.regularCycleWitness (r := 2) (by norm_num) hreg hv using 3

end Papers.arxiv_2406_04179
