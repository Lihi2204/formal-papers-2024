module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonwoo Kang, Heehyun Park, "Accelerated
   Evaluation of Ollivier-Ricci Curvature Lower Bounds: Bridging Theory and Computation",
   arXiv:2405.13302 (v1), https://arxiv.org/abs/2405.13302v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Papers.arxiv_2405_13302.GraphBounds

/-!
# Accelerated Ollivier–Ricci Curvature Lower Bounds on Hypergraphs

Formalization of Section 5 (`\label{section:curv_hyper}`, lines 279–293) and Appendix B
(`\label{section:hypergraphs}`, lines 591–623) of Kang and Park (`arXiv:2405.13302v1`),
applying the integer-metric Wasserstein upper bound to the hypergraph
curvature framework of Coupette, Dalleiger, and Rieck.

## Main declarations

- `Papers.arxiv_2405_13302.hyperPrimalGraph`,
  `Papers.arxiv_2405_13302.instFactConnectedHyperPrimalGraph`: Gaifman primal `2`-section
  induced on `V(H)` carrying the exact hypergraph shortest-walk metric.
- `Papers.arxiv_2405_13302.equalNodesMeasure`, `Papers.arxiv_2405_13302.equalEdgesMeasure`,
  `Papers.arxiv_2405_13302.weightedEdgesMeasure`: Equal-Nodes (`μ^{EN}`), Equal-Edges (`μ^{EE}`),
  and Weighted-Edges (`μ^{WE}`) random-walk local probability measures (`main.tex`, lines 595–602),
  together with proofs that all three are unit-ball-supported probability measures.
- `Papers.arxiv_2405_13302.hyperAggA`, `Papers.arxiv_2405_13302.hyperAggB`,
  `Papers.arxiv_2405_13302.hyperAggM`, `Papers.arxiv_2405_13302.hyperEdgeCurvature`:
  average (`AGG_A`), barycenter (`AGG_B`), and maximum (`AGG_M`) edge aggregation functions
  and edge curvature `κ(e) = 1 - AGG(e)` (`main.tex`, lines 289, 604–613).
- `Papers.arxiv_2405_13302.hyperNodeNeighborhoodCurvature`,
  `Papers.arxiv_2405_13302.hyperNodeEdgeCurvature`: neighborhood-averaged (`κ^𝒩`) and
  edge-averaged (`κ^E`) node curvatures (`main.tex`, lines 618–623).
- `Papers.arxiv_2405_13302.hyperPairWasserstein_le_fastBound`,
  `Papers.arxiv_2405_13302.hyperAggA_le_fastBound`,
  `Papers.arxiv_2405_13302.fastHyperEdgeCurvatureA_le`,
  `Papers.arxiv_2405_13302.fastHyperNodeNeighborhoodCurvature_le`: fast linear-time upper
  bounds on hypergraph Wasserstein distances and `AGG_A` and lower bounds on hyperedge and
  neighborhood node curvatures.

## Source correspondence

- `\label{section:curv_hyper}` (`main.tex`, lines 279–293) and `\label{section:hypergraphs}`
  (`main.tex`, lines 591–623): all definitions and fast lower-bound theorems in this module.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2405_13302

section HypergraphCarrier

variable {V : Type*} (H : Hypergraph V)

/-- Induced Gaifman primal graph `H.primalGraph.induce H.vertexSet` on the vertex set `H.vertexSet`,
whose shortest-path metric coincides with `Hypergraph.dist`. -/
def hyperPrimalGraph : SimpleGraph H.vertexSet :=
  H.primalGraph.induce H.vertexSet

/-- Definitional unfolding for `hyperPrimalGraph`. -/
lemma hyperPrimalGraph_def : hyperPrimalGraph H = H.primalGraph.induce H.vertexSet := rfl

/-- Adjacency in `hyperPrimalGraph H` characterizes distinct vertices sharing a hyperedge of `H`. -/
theorem hyperPrimalGraph_adj_iff (u v : H.vertexSet) :
    (hyperPrimalGraph H).Adj u v ↔ u.1 ≠ v.1 ∧ H.Adj u.1 v.1 := by
  rw [hyperPrimalGraph_def, SimpleGraph.induce_adj, Hypergraph.primalGraph_adj]

/-- Connectivity of `H` implies connectivity of `hyperPrimalGraph H`. -/
instance instFactConnectedHyperPrimalGraph [hc : Fact H.IsConnected] :
    Fact (hyperPrimalGraph H).Connected := by
  have : Nonempty H.vertexSet := ⟨⟨hc.out.1.some, hc.out.1.some_mem⟩⟩
  exact ⟨SimpleGraph.Connected.mk fun u v ↦
    (H.primalGraph_induce_reachable_iff (u := u) (v := v)).2 (hc.out.2 u.2 v.2)⟩

/-- Natural distance in `hyperPrimalGraph H` equals `H.dist`. -/
theorem hyperPrimalGraph_dist_eq [hc : Fact H.IsConnected] (u v : H.vertexSet) :
    (hyperPrimalGraph H).dist u v = H.dist u.1 v.1 := by
  have hr_g : (hyperPrimalGraph H).Reachable u v :=
    (instFactConnectedHyperPrimalGraph H).out u v
  have hr_h : H.VertReachable u.1 v.1 := hc.out.2 u.2 v.2
  apply Nat.cast_injective (R := ℕ∞)
  rw [hr_g.coe_dist_eq_edist, hyperPrimalGraph_def,
    ← H.edist_eq_primalGraph_induce_edist u v, Hypergraph.dist_def,
    ENat.natCast_toNat (H.edist_ne_top_iff_vertReachable.2 hr_h)]

end HypergraphCarrier

/-! ### 1. Three Hypergraph Local Probability Measures (`main.tex`, lines 595–602) -/

section HypergraphMeasures

variable {V : Type*} [Fintype V] (H : Hypergraph V)

/-- Finite set of hyperedges of `H` incident to vertex `u`. -/
noncomputable def finIncidentEdges [DecidableEq V] (u : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun e : Finset V ↦ (e : Set V) ∈ H.edgeSet ∧ u ∈ e

lemma mem_finIncidentEdges_iff [DecidableEq V] {u : V} {e : Finset V} :
    e ∈ finIncidentEdges H u ↔ (e : Set V) ∈ H.edgeSet ∧ u ∈ e := by
  classical
  simp [finIncidentEdges]

/-- Finite set of hyperedges of `H` incident to `u` with cardinality `≥ 2`. -/
noncomputable def finNonSingletonEdges [DecidableEq V] (u : V) : Finset (Finset V) :=
  (finIncidentEdges H u).filter fun e ↦ 2 ≤ e.card

lemma mem_finNonSingletonEdges_iff [DecidableEq V] {u : V} {e : Finset V} :
    e ∈ finNonSingletonEdges H u ↔ (e : Set V) ∈ H.edgeSet ∧ u ∈ e ∧ 2 ≤ e.card := by
  simp [finNonSingletonEdges, mem_finIncidentEdges_iff, and_assoc]

/-- Finite set of primal neighbors of `u : H.vertexSet` in `hyperPrimalGraph H`. -/
noncomputable def finPrimalNeighbors (u : H.vertexSet) : Finset H.vertexSet := by
  classical
  exact Finset.univ.filter fun v : H.vertexSet ↦ (hyperPrimalGraph H).Adj u v

lemma mem_finPrimalNeighbors_iff {u v : H.vertexSet} :
    v ∈ finPrimalNeighbors H u ↔ (hyperPrimalGraph H).Adj u v := by
  classical
  simp [finPrimalNeighbors]

/-- **Equal-Nodes Random Walk (`μ_x^{EN}`, `main.tex`, line 596).**
Assigns uniform probability `1 / |𝒩(x)|` to each neighbor `y ∈ 𝒩(x)` in the primal graph. -/
noncomputable def equalNodesMeasure (x : (hyperPrimalGraph H).WithGraphDist) :
    Measure (hyperPrimalGraph H).WithGraphDist :=
  ((finPrimalNeighbors H x.toVert).card : ℝ≥0∞)⁻¹ •
    ∑ y ∈ finPrimalNeighbors H x.toVert,
      Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y)

/-- Definitional unfolding for `equalNodesMeasure`. -/
lemma equalNodesMeasure_def (x : (hyperPrimalGraph H).WithGraphDist) :
    equalNodesMeasure H x =
      ((finPrimalNeighbors H x.toVert).card : ℝ≥0∞)⁻¹ •
        ∑ y ∈ finPrimalNeighbors H x.toVert,
          Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y) :=
  rfl

private lemma measure_finset_sum_apply_hg {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [Fintype V] in
private lemma dirac_ofVert_singleton_hg (y : H.vertexSet)
    (z : (hyperPrimalGraph H).WithGraphDist) [Decidable (y = z.toVert)] :
    (Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y)) {z} =
      if y = z.toVert then 1 else 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases hyz : y = z.toVert
  · subst hyz
    have heq : (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) z.toVert) = z :=
      SimpleGraph.WithGraphDist.ext rfl
    simp [Set.indicator, heq]
  · have hne : (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y) ≠ z :=
      fun h ↦ hyz (congrArg SimpleGraph.WithGraphDist.toVert h)
    simp [Set.indicator, hne, hyz]

/-- Singleton evaluation of `equalNodesMeasure`. -/
theorem equalNodesMeasure_singleton (x z : (hyperPrimalGraph H).WithGraphDist)
    [Decidable ((hyperPrimalGraph H).Adj x.toVert z.toVert)] :
    equalNodesMeasure H x {z} =
      if (hyperPrimalGraph H).Adj x.toVert z.toVert then
        ((finPrimalNeighbors H x.toVert).card : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  rw [equalNodesMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply_hg]
  rw [Finset.sum_congr rfl (fun y _ ↦ dirac_ofVert_singleton_hg H y z),
    Finset.sum_ite_eq' _ z.toVert]
  by_cases hadj : (hyperPrimalGraph H).Adj x.toVert z.toVert
  · simp [hadj, (mem_finPrimalNeighbors_iff H).2 hadj]
  · simp [hadj, show z.toVert ∉ finPrimalNeighbors H x.toVert from
      fun h ↦ hadj ((mem_finPrimalNeighbors_iff H).1 h)]

/-- When `x` has a primal neighbor, `equalNodesMeasure H x` is a probability measure. -/
theorem isProbabilityMeasure_equalNodesMeasure {x : (hyperPrimalGraph H).WithGraphDist}
    (hne : (finPrimalNeighbors H x.toVert).Nonempty) :
    IsProbabilityMeasure (equalNodesMeasure H x) := by
  refine ⟨?_⟩
  rw [equalNodesMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply_hg]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne')
    (ENNReal.natCast_ne_top _)

omit [Fintype V] in
private lemma not_adj_of_one_lt_dist_hg [Fact H.IsConnected]
    {x z : (hyperPrimalGraph H).WithGraphDist} (hgt : 1 < dist x z) :
    ¬ (hyperPrimalGraph H).Adj x.toVert z.toVert := by
  intro hadj
  have hd1 : dist x z = 1 := by
    change ((hyperPrimalGraph H).dist x.toVert z.toVert : ℝ) = 1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_one]
  linarith

/-- `equalNodesMeasure H` is supported on closed unit balls of
`(hyperPrimalGraph H).WithGraphDist`. -/
theorem isUnitBallSupported_equalNodesMeasure [Fact H.IsConnected] :
    IsUnitBallSupported (equalNodesMeasure H) := by
  classical
  intro x z hgt
  rw [equalNodesMeasure_singleton]
  simp [not_adj_of_one_lt_dist_hg H hgt]

/-- **Equal-Edges Random Walk (`μ_x^{EE}`, `main.tex`, line 599).**
Uniformly selects a non-singleton hyperedge `e ∋ x` (`|e| ≥ 2`) and then uniformly selects a
distinct vertex `y ∈ e \ {x}`, giving transition probability
`(1 / |{e ∋ x | |e| ≥ 2}|) * ∑_{e ⊇ {x, y}} 1 / (|e| - 1)` for `y ≠ x`. -/
noncomputable def equalEdgesMeasure [DecidableEq V] (x : (hyperPrimalGraph H).WithGraphDist) :
    Measure (hyperPrimalGraph H).WithGraphDist :=
  ∑ y ∈ finPrimalNeighbors H x.toVert,
    ENNReal.ofReal (((finNonSingletonEdges H x.toVert.1).card : ℝ)⁻¹ *
      ∑ e ∈ (finNonSingletonEdges H x.toVert.1).filter (fun e ↦ y.1 ∈ e),
        ((e.card - 1 : ℕ) : ℝ)⁻¹) •
      Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y)

/-- Definitional unfolding for `equalEdgesMeasure`. -/
lemma equalEdgesMeasure_def [DecidableEq V] (x : (hyperPrimalGraph H).WithGraphDist) :
    equalEdgesMeasure H x =
      ∑ y ∈ finPrimalNeighbors H x.toVert,
        ENNReal.ofReal (((finNonSingletonEdges H x.toVert.1).card : ℝ)⁻¹ *
          ∑ e ∈ (finNonSingletonEdges H x.toVert.1).filter (fun e ↦ y.1 ∈ e),
            ((e.card - 1 : ℕ) : ℝ)⁻¹) •
          Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y) :=
  rfl

/-- Singleton evaluation of `equalEdgesMeasure`. -/
theorem equalEdgesMeasure_singleton [DecidableEq V] (x z : (hyperPrimalGraph H).WithGraphDist)
    [Decidable ((hyperPrimalGraph H).Adj x.toVert z.toVert)] :
    equalEdgesMeasure H x {z} =
      if (hyperPrimalGraph H).Adj x.toVert z.toVert then
        ENNReal.ofReal (((finNonSingletonEdges H x.toVert.1).card : ℝ)⁻¹ *
          ∑ e ∈ (finNonSingletonEdges H x.toVert.1).filter (fun e ↦ z.toVert.1 ∈ e),
            ((e.card - 1 : ℕ) : ℝ)⁻¹)
      else 0 := by
  classical
  rw [equalEdgesMeasure_def, measure_finset_sum_apply_hg]
  have hterm : ∀ y ∈ finPrimalNeighbors H x.toVert,
      (ENNReal.ofReal (((finNonSingletonEdges H x.toVert.1).card : ℝ)⁻¹ *
        ∑ e ∈ (finNonSingletonEdges H x.toVert.1).filter (fun e ↦ y.1 ∈ e),
          ((e.card - 1 : ℕ) : ℝ)⁻¹) •
        Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y)) {z} =
        if y = z.toVert then
          ENNReal.ofReal (((finNonSingletonEdges H x.toVert.1).card : ℝ)⁻¹ *
            ∑ e ∈ (finNonSingletonEdges H x.toVert.1).filter (fun e ↦ z.toVert.1 ∈ e),
              ((e.card - 1 : ℕ) : ℝ)⁻¹)
        else 0 := by
    intro y _
    rw [smul_apply, smul_eq_mul, dirac_ofVert_singleton_hg H y z]
    by_cases hyz : y = z.toVert <;> simp [hyz]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ z.toVert]
  by_cases hadj : (hyperPrimalGraph H).Adj x.toVert z.toVert
  · simp [hadj, (mem_finPrimalNeighbors_iff H).2 hadj]
  · simp [hadj, show z.toVert ∉ finPrimalNeighbors H x.toVert from
      fun h ↦ hadj ((mem_finPrimalNeighbors_iff H).1 h)]

/-- Whenever `x` belongs to at least one hyperedge of cardinality `≥ 2`, `equalEdgesMeasure H x`
is a probability measure. -/
theorem isProbabilityMeasure_equalEdgesMeasure [DecidableEq V]
    {x : (hyperPrimalGraph H).WithGraphDist}
    (hne : (finNonSingletonEdges H x.toVert.1).Nonempty) :
    IsProbabilityMeasure (equalEdgesMeasure H x) := by
  refine ⟨?_⟩
  let inc := finNonSingletonEdges H x.toVert.1
  have hcard_pos : (0 : ℝ) < (inc.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hne)
  rw [equalEdgesMeasure_def, measure_finset_sum_apply_hg]
  have hterm : ∀ y ∈ finPrimalNeighbors H x.toVert,
      (ENNReal.ofReal ((inc.card : ℝ)⁻¹ *
        ∑ e ∈ inc.filter (fun e ↦ y.1 ∈ e), ((e.card - 1 : ℕ) : ℝ)⁻¹) •
        Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y)) Set.univ =
        ENNReal.ofReal ((inc.card : ℝ)⁻¹ *
          ∑ e ∈ inc.filter (fun e ↦ y.1 ∈ e), ((e.card - 1 : ℕ) : ℝ)⁻¹) := by
    intro y _
    simp
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))),
    ← Finset.mul_sum]
  have hswap : ∑ y ∈ finPrimalNeighbors H x.toVert,
      ∑ e ∈ inc.filter (fun e ↦ y.1 ∈ e), ((e.card - 1 : ℕ) : ℝ)⁻¹ =
      ∑ e ∈ inc, ∑ _y ∈ finPrimalNeighbors H x.toVert with _y.1 ∈ e,
        ((e.card - 1 : ℕ) : ℝ)⁻¹ := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hedge : ∀ e ∈ inc,
      (∑ _y ∈ finPrimalNeighbors H x.toVert with _y.1 ∈ e, ((e.card - 1 : ℕ) : ℝ)⁻¹) = 1 := by
    intro e he
    obtain ⟨heE, hxe, hcard2⟩ := (mem_finNonSingletonEdges_iff H).1 he
    have hbij : ((finPrimalNeighbors H x.toVert).filter (fun y : H.vertexSet ↦ y.1 ∈ e)).card =
        (e.erase x.toVert.1).card := by
      refine Finset.card_bij (fun (y : H.vertexSet) _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyN, hye⟩ := Finset.mem_filter.1 hy
        obtain ⟨hxy, _⟩ := (hyperPrimalGraph_adj_iff H x.toVert y).1
          ((mem_finPrimalNeighbors_iff H).1 hyN)
        exact Finset.mem_erase.2 ⟨hxy.symm, hye⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro v hv
        obtain ⟨hvx, hve⟩ := Finset.mem_erase.1 hv
        have hvV : v ∈ H.vertexSet := H.mem_vertexSet_of_mem_edgeSet heE hve
        refine ⟨⟨v, hvV⟩, Finset.mem_filter.2 ⟨(mem_finPrimalNeighbors_iff H).2
          ((hyperPrimalGraph_adj_iff H x.toVert ⟨v, hvV⟩).2
            ⟨hvx.symm, ⟨(e : Set V), heE, hxe, hve⟩⟩), hve⟩, rfl⟩
    simp only [Finset.sum_const, hbij, Finset.card_erase_of_mem hxe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega))
  rw [Finset.sum_congr rfl hedge, Finset.sum_const, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hcard_pos.ne', ENNReal.ofReal_one]

/-- `equalEdgesMeasure H` is supported on closed unit balls of
`(hyperPrimalGraph H).WithGraphDist`. -/
theorem isUnitBallSupported_equalEdgesMeasure [DecidableEq V] [Fact H.IsConnected] :
    IsUnitBallSupported (equalEdgesMeasure H) := by
  classical
  intro x z hgt
  rw [equalEdgesMeasure_singleton]
  simp [not_adj_of_one_lt_dist_hg H hgt]

/-- Total incident hyperedge weight `∑_{f ∋ x} (|f| - 1)` for the Weighted-Edges random walk
(`main.tex`, line 602). -/
noncomputable def weightedEdgeTotalRank [DecidableEq V] (u : V) : ℝ :=
  ∑ f ∈ finIncidentEdges H u, ((f.card - 1 : ℕ) : ℝ)

/-- Definitional unfolding for `weightedEdgeTotalRank`. -/
lemma weightedEdgeTotalRank_def [DecidableEq V] (u : V) :
    weightedEdgeTotalRank H u = ∑ f ∈ finIncidentEdges H u, ((f.card - 1 : ℕ) : ℝ) := rfl

/-- **Weighted-Edges Random Walk (`μ_x^{WE}`, `main.tex`, line 602).**
Selects a hyperedge `e ∋ x` proportional to `|e| - 1` and then selects `y ∈ e \ {x}` uniformly,
giving transition probability
`∑_{e ⊇ {x, y}} ((|e| - 1) / ∑_{f ∋ x} (|f| - 1)) * (1 / (|e| - 1))`. -/
noncomputable def weightedEdgesMeasure [DecidableEq V] (x : (hyperPrimalGraph H).WithGraphDist) :
    Measure (hyperPrimalGraph H).WithGraphDist :=
  ∑ y ∈ finPrimalNeighbors H x.toVert,
    ENNReal.ofReal (∑ e ∈ (finIncidentEdges H x.toVert.1).filter (fun e ↦ y.1 ∈ e),
      (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
        ((e.card - 1 : ℕ) : ℝ)⁻¹) •
      Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y)

/-- Definitional unfolding for `weightedEdgesMeasure`. -/
lemma weightedEdgesMeasure_def [DecidableEq V] (x : (hyperPrimalGraph H).WithGraphDist) :
    weightedEdgesMeasure H x =
      ∑ y ∈ finPrimalNeighbors H x.toVert,
        ENNReal.ofReal (∑ e ∈ (finIncidentEdges H x.toVert.1).filter (fun e ↦ y.1 ∈ e),
          (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
            ((e.card - 1 : ℕ) : ℝ)⁻¹) •
          Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y) :=
  rfl

/-- Singleton evaluation of `weightedEdgesMeasure`. -/
theorem weightedEdgesMeasure_singleton [DecidableEq V] (x z : (hyperPrimalGraph H).WithGraphDist)
    [Decidable ((hyperPrimalGraph H).Adj x.toVert z.toVert)] :
    weightedEdgesMeasure H x {z} =
      if (hyperPrimalGraph H).Adj x.toVert z.toVert then
        ENNReal.ofReal (∑ e ∈ (finIncidentEdges H x.toVert.1).filter (fun e ↦ z.toVert.1 ∈ e),
          (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
            ((e.card - 1 : ℕ) : ℝ)⁻¹)
      else 0 := by
  classical
  rw [weightedEdgesMeasure_def, measure_finset_sum_apply_hg]
  have hterm : ∀ y ∈ finPrimalNeighbors H x.toVert,
      (ENNReal.ofReal (∑ e ∈ (finIncidentEdges H x.toVert.1).filter (fun e ↦ y.1 ∈ e),
        (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
          ((e.card - 1 : ℕ) : ℝ)⁻¹) •
        Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y)) {z} =
        if y = z.toVert then
          ENNReal.ofReal (∑ e ∈ (finIncidentEdges H x.toVert.1).filter (fun e ↦ z.toVert.1 ∈ e),
            (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
              ((e.card - 1 : ℕ) : ℝ)⁻¹)
        else 0 := by
    intro y _
    rw [smul_apply, smul_eq_mul, dirac_ofVert_singleton_hg H y z]
    by_cases hyz : y = z.toVert <;> simp [hyz]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ z.toVert]
  by_cases hadj : (hyperPrimalGraph H).Adj x.toVert z.toVert
  · simp [hadj, (mem_finPrimalNeighbors_iff H).2 hadj]
  · simp [hadj, show z.toVert ∉ finPrimalNeighbors H x.toVert from
      fun h ↦ hadj ((mem_finPrimalNeighbors_iff H).1 h)]

/-- Whenever `x` belongs to at least one hyperedge of cardinality `≥ 2`, `weightedEdgesMeasure H x`
is a probability measure. -/
theorem isProbabilityMeasure_weightedEdgesMeasure [DecidableEq V]
    {x : (hyperPrimalGraph H).WithGraphDist}
    (hne : (finNonSingletonEdges H x.toVert.1).Nonempty) :
    IsProbabilityMeasure (weightedEdgesMeasure H x) := by
  refine ⟨?_⟩
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨he₀E, hxe₀, hcard₀⟩ := (mem_finNonSingletonEdges_iff H).1 he₀
  have h1 : (0 : ℝ) < ((e₀.card - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have htot_pos : 0 < weightedEdgeTotalRank H x.toVert.1 := by
    rw [weightedEdgeTotalRank_def]
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun f : Finset V ↦ ((f.card - 1 : ℕ) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) ((mem_finIncidentEdges_iff H).2 ⟨he₀E, hxe₀⟩))
  rw [weightedEdgesMeasure_def, measure_finset_sum_apply_hg]
  have hterm : ∀ y ∈ finPrimalNeighbors H x.toVert,
      (ENNReal.ofReal (∑ e ∈ (finIncidentEdges H x.toVert.1).filter (fun e ↦ y.1 ∈ e),
        (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
          ((e.card - 1 : ℕ) : ℝ)⁻¹) •
        Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) y)) Set.univ =
        ENNReal.ofReal (∑ e ∈ (finIncidentEdges H x.toVert.1).filter (fun e ↦ y.1 ∈ e),
          (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
            ((e.card - 1 : ℕ) : ℝ)⁻¹) := by
    intro y _
    simp
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hswap : ∑ y ∈ finPrimalNeighbors H x.toVert,
      ∑ e ∈ (finIncidentEdges H x.toVert.1).filter (fun e ↦ y.1 ∈ e),
        (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
          ((e.card - 1 : ℕ) : ℝ)⁻¹ =
      ∑ e ∈ finIncidentEdges H x.toVert.1,
        ∑ _y ∈ finPrimalNeighbors H x.toVert with _y.1 ∈ e,
          (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
            ((e.card - 1 : ℕ) : ℝ)⁻¹ := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hedge : ∀ e ∈ finIncidentEdges H x.toVert.1,
      (∑ _y ∈ finPrimalNeighbors H x.toVert with _y.1 ∈ e,
        (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
          ((e.card - 1 : ℕ) : ℝ)⁻¹) =
      ((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1 := by
    intro e he
    obtain ⟨heE, hxe⟩ := (mem_finIncidentEdges_iff H).1 he
    have hbij : ((finPrimalNeighbors H x.toVert).filter (fun y : H.vertexSet ↦ y.1 ∈ e)).card =
        (e.erase x.toVert.1).card := by
      refine Finset.card_bij (fun (y : H.vertexSet) _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyN, hye⟩ := Finset.mem_filter.1 hy
        obtain ⟨hxy, _⟩ := (hyperPrimalGraph_adj_iff H x.toVert y).1
          ((mem_finPrimalNeighbors_iff H).1 hyN)
        exact Finset.mem_erase.2 ⟨hxy.symm, hye⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro v hv
        obtain ⟨hvx, hve⟩ := Finset.mem_erase.1 hv
        have hvV : v ∈ H.vertexSet := H.mem_vertexSet_of_mem_edgeSet heE hve
        refine ⟨⟨v, hvV⟩, Finset.mem_filter.2 ⟨(mem_finPrimalNeighbors_iff H).2
          ((hyperPrimalGraph_adj_iff H x.toVert ⟨v, hvV⟩).2
            ⟨hvx.symm, ⟨(e : Set V), heE, hxe, hve⟩⟩), hve⟩, rfl⟩
    simp only [Finset.sum_const, hbij, Finset.card_erase_of_mem hxe, nsmul_eq_mul]
    by_cases hcard1 : e.card ≤ 1
    · have h0 : e.card - 1 = 0 := by omega
      simp [h0]
    · have hne0 : ((e.card - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      calc ((e.card - 1 : ℕ) : ℝ) *
            ((((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) *
              ((e.card - 1 : ℕ) : ℝ)⁻¹)
          = (((e.card - 1 : ℕ) : ℝ) * ((e.card - 1 : ℕ) : ℝ)⁻¹) *
              (((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1) := by ring
        _ = ((e.card - 1 : ℕ) : ℝ) / weightedEdgeTotalRank H x.toVert.1 := by
            rw [mul_inv_cancel₀ hne0, one_mul]
  rw [Finset.sum_congr rfl hedge, ← Finset.sum_div, ← weightedEdgeTotalRank_def,
    div_self htot_pos.ne', ENNReal.ofReal_one]

/-- `weightedEdgesMeasure H` is supported on closed unit balls of
`(hyperPrimalGraph H).WithGraphDist`. -/
theorem isUnitBallSupported_weightedEdgesMeasure [DecidableEq V] [Fact H.IsConnected] :
    IsUnitBallSupported (weightedEdgesMeasure H) := by
  classical
  intro x z hgt
  rw [weightedEdgesMeasure_singleton]
  simp [not_adj_of_one_lt_dist_hg H hgt]

end HypergraphMeasures

/-! ### 2. Aggregation Functions, Hypergraph Curvatures, and Fast Bounds
(`main.tex`, lines 604–623) -/

section HypergraphCurvatures

variable {V : Type*} (H : Hypergraph V) [Fact H.IsConnected]

/-- **Average Aggregation Function `AGG_A(e)` (`main.tex`, line 605).**
For a hyperedge `e : Finset V` (`(e : Set V) ⊆ H.vertexSet`),
`AGG_A(e) = (|e| * (|e| - 1))⁻¹ * ∑_{i ∈ e} ∑_{j ∈ e, j ≠ i} W₁(μ_i, μ_j).toReal`. -/
noncomputable def hyperAggA [DecidableEq V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (e : Finset V) (he : (e : Set V) ⊆ H.vertexSet) : ℝ :=
  (((e.card * (e.card - 1) : ℕ) : ℝ))⁻¹ *
    ∑ i ∈ e.attach, ∑ j ∈ e.attach with j ≠ i,
      (TauCeti.wassersteinEDist 1
        (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) ⟨i.1, he i.2⟩))
        (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) ⟨j.1, he j.2⟩))).toReal

/-- Definitional unfolding for `hyperAggA`. -/
lemma hyperAggA_def [DecidableEq V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (e : Finset V) (he : (e : Set V) ⊆ H.vertexSet) :
    hyperAggA H μ e he =
      (((e.card * (e.card - 1) : ℕ) : ℝ))⁻¹ *
        ∑ i ∈ e.attach, ∑ j ∈ e.attach with j ≠ i,
          (TauCeti.wassersteinEDist 1
            (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) ⟨i.1, he i.2⟩))
            (μ (SimpleGraph.WithGraphDist.ofVert
              (Γ := hyperPrimalGraph H) ⟨j.1, he j.2⟩))).toReal :=
  rfl

/-- **Barycenter Aggregation Function `AGG_B(e)` (`main.tex`, lines 608–609).**
`AGG_B(e) = (|e| - 1)⁻¹ * inf_{ν ∈ 𝒫(H.vertexSet)} ∑_{i ∈ e} W₁(μ_i, ν).toReal`. -/
noncomputable def hyperAggB
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (e : Finset V) (he : (e : Set V) ⊆ H.vertexSet) : ℝ :=
  (((e.card - 1 : ℕ) : ℝ))⁻¹ *
    sInf { r : ℝ | ∃ (ν : Measure (hyperPrimalGraph H).WithGraphDist),
      IsProbabilityMeasure ν ∧
      r = ∑ i ∈ e.attach, (TauCeti.wassersteinEDist 1
        (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) ⟨i.1, he i.2⟩))
        ν).toReal }

/-- Definitional unfolding for `hyperAggB`. -/
lemma hyperAggB_def
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (e : Finset V) (he : (e : Set V) ⊆ H.vertexSet) :
    hyperAggB H μ e he =
      (((e.card - 1 : ℕ) : ℝ))⁻¹ *
        sInf { r : ℝ | ∃ (ν : Measure (hyperPrimalGraph H).WithGraphDist),
          IsProbabilityMeasure ν ∧
          r = ∑ i ∈ e.attach, (TauCeti.wassersteinEDist 1
            (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) ⟨i.1, he i.2⟩))
            ν).toReal } :=
  rfl

/-- **Maximum Aggregation Function `AGG_M(e)` (`main.tex`, line 612).**
`AGG_M(e) = sup { W₁(μ_i, μ_j).toReal | i, j ∈ e, i ≠ j }`. -/
noncomputable def hyperAggM
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (e : Finset V) (he : (e : Set V) ⊆ H.vertexSet) : ℝ :=
  sSup { r : ℝ | ∃ (i j : e), i ≠ j ∧
    r = (TauCeti.wassersteinEDist 1
      (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) ⟨i.1, he i.2⟩))
      (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) ⟨j.1, he j.2⟩))).toReal }

/-- Definitional unfolding for `hyperAggM`. -/
lemma hyperAggM_def
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (e : Finset V) (he : (e : Set V) ⊆ H.vertexSet) :
    hyperAggM H μ e he =
      sSup { r : ℝ | ∃ (i j : e), i ≠ j ∧
        r = (TauCeti.wassersteinEDist 1
          (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) ⟨i.1, he i.2⟩))
          (μ (SimpleGraph.WithGraphDist.ofVert
            (Γ := hyperPrimalGraph H) ⟨j.1, he j.2⟩))).toReal } :=
  rfl

omit [Fact H.IsConnected] in
/-- **Hyperedge Curvature (`main.tex`, line 289):** `κ(e) = 1 - AGG(e)`. -/
def hyperEdgeCurvature (agg : ℝ) : ℝ := 1 - agg

omit [Fact H.IsConnected] in
/-- Definitional unfolding for `hyperEdgeCurvature`. -/
lemma hyperEdgeCurvature_def (agg : ℝ) : hyperEdgeCurvature agg = 1 - agg := rfl

/-- **Neighborhood-Averaged Node Curvature `κ^𝒩(i)` (`main.tex`, line 619).**
`κ^𝒩(i) = |𝒩(i)|⁻¹ * ∑_{j ∈ 𝒩(i)} κ(i, j)`. -/
noncomputable def hyperNodeNeighborhoodCurvature [Fintype V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (i : H.vertexSet) : ℝ :=
  ((finPrimalNeighbors H i).card : ℝ)⁻¹ *
    ∑ j ∈ finPrimalNeighbors H i,
      ollivierCurvature (localKernel μ)
        (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) i)
        (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) j)

/-- Definitional unfolding for `hyperNodeNeighborhoodCurvature`. -/
lemma hyperNodeNeighborhoodCurvature_def [Fintype V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (i : H.vertexSet) :
    hyperNodeNeighborhoodCurvature H μ i =
      ((finPrimalNeighbors H i).card : ℝ)⁻¹ *
        ∑ j ∈ finPrimalNeighbors H i,
          ollivierCurvature (localKernel μ)
            (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) i)
            (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) j) :=
  rfl

omit [Fact H.IsConnected] in
/-- **Edge-Averaged Node Curvature `κ^E(i)` (`main.tex`, line 622).**
`κ^E(i) = d_i⁻¹ * ∑_{e ∋ i} κ(e)`. -/
noncomputable def hyperNodeEdgeCurvature [Fintype V] [DecidableEq V]
    (edgeCurv : Finset V → ℝ) (i : V) : ℝ :=
  ((finIncidentEdges H i).card : ℝ)⁻¹ *
    ∑ e ∈ finIncidentEdges H i, edgeCurv e

omit [Fact H.IsConnected] in
/-- Definitional unfolding for `hyperNodeEdgeCurvature`. -/
lemma hyperNodeEdgeCurvature_def [Fintype V] [DecidableEq V]
    (edgeCurv : Finset V → ℝ) (i : V) :
    hyperNodeEdgeCurvature H edgeCurv i =
      ((finIncidentEdges H i).card : ℝ)⁻¹ *
        ∑ e ∈ finIncidentEdges H i, edgeCurv e :=
  rfl

/-- Common primal neighbors of two vertices `u, v : H.vertexSet` in
`(hyperPrimalGraph H).WithGraphDist`. -/
noncomputable def hyperCommonNeighbors [Fintype V] (u v : H.vertexSet) :
    Finset (hyperPrimalGraph H).WithGraphDist := by
  classical
  exact (finPrimalNeighbors H u ∩ finPrimalNeighbors H v).image
    (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H))

/-- Characterization of `hyperCommonNeighbors H u v` via distance `1` in
`(hyperPrimalGraph H).WithGraphDist`. -/
theorem mem_hyperCommonNeighbors_iff [Fintype V] (u v : H.vertexSet)
    (z : (hyperPrimalGraph H).WithGraphDist) :
    z ∈ hyperCommonNeighbors H u v ↔
      dist (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u) z = 1 ∧
      dist (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v) z = 1 := by
  classical
  simp only [hyperCommonNeighbors, Finset.mem_image, Finset.mem_inter, mem_finPrimalNeighbors_iff]
  constructor
  · rintro ⟨w, ⟨huw, hvw⟩, rfl⟩
    exact ⟨by change ((hyperPrimalGraph H).dist u w : ℝ) = 1
              rw [SimpleGraph.dist_eq_one_iff_adj.2 huw, Nat.cast_one],
           by change ((hyperPrimalGraph H).dist v w : ℝ) = 1
              rw [SimpleGraph.dist_eq_one_iff_adj.2 hvw, Nat.cast_one]⟩
  · rintro ⟨huz, hvz⟩
    have huz' : ((hyperPrimalGraph H).dist u z.toVert : ℝ) = (1 : ℕ) := by simpa using huz
    have hvz' : ((hyperPrimalGraph H).dist v z.toVert : ℝ) = (1 : ℕ) := by simpa using hvz
    have huw : (hyperPrimalGraph H).Adj u z.toVert :=
      SimpleGraph.dist_eq_one_iff_adj.1 (Nat.cast_injective huz')
    have hvw : (hyperPrimalGraph H).Adj v z.toVert :=
      SimpleGraph.dist_eq_one_iff_adj.1 (Nat.cast_injective hvz')
    exact ⟨z.toVert, ⟨huw, hvw⟩, SimpleGraph.WithGraphDist.ext rfl⟩

/-- **Fast Hypergraph Pairwise Wasserstein Bound (`main.tex`, Section 5, line 292).**
For any unit-ball-supported finitely supported local probability measure family `μ` on a finite
connected hypergraph `H` and distinct vertices `u, v ∈ H.vertexSet` sharing a hyperedge
(`H.Adj u.1 v.1`) with `μ_u(u) ≤ μ_v(v)`,
`W₁(μ_u, μ_v).toReal ≤ fastWassersteinBound μ (hyperCommonNeighbors H u v) u v`. -/
theorem hyperPairWasserstein_le_fastBound [Fintype V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    [∀ z, IsProbabilityMeasure (μ z)]
    (hsupp : IsUnitBallSupported μ) (hfin : IsFinitelySupported μ)
    {u v : H.vertexSet} (huv : (hyperPrimalGraph H).Adj u v)
    (hlazy :
      (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u)
          {SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u}).toReal ≤
      (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v)
          {SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v}).toReal) :
    (TauCeti.wassersteinEDist 1
        (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u))
        (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v))).toReal ≤
      fastWassersteinBound μ (hyperCommonNeighbors H u v)
        (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u)
        (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v) := by
  have hd : dist (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u)
      (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v) = 1 := by
    change ((hyperPrimalGraph H).dist u v : ℝ) = 1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 huv, Nat.cast_one]
  exact wassersteinEDist_le_fastWassersteinBound
    (isIntegerMetric_withGraphDist (hyperPrimalGraph H)) μ hsupp hfin hd hlazy
    (mem_hyperCommonNeighbors_iff H u v)

/-- Symmetric fast pairwise Wasserstein upper bound without ordering laziness between `u` and
`v`. -/
noncomputable def symFastWassersteinBound [Fintype V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (u v : H.vertexSet) : ℝ :=
  if (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u)
        {SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u}).toReal ≤
      (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v)
        {SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v}).toReal then
    fastWassersteinBound μ (hyperCommonNeighbors H u v)
      (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u)
      (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v)
  else
    fastWassersteinBound μ (hyperCommonNeighbors H v u)
      (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v)
      (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u)

omit [Fact H.IsConnected] in
/-- Definitional unfolding for `symFastWassersteinBound`. -/
lemma symFastWassersteinBound_def [Fintype V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    (u v : H.vertexSet) :
    symFastWassersteinBound H μ u v =
      if (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u)
            {SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u}).toReal ≤
          (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v)
            {SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v}).toReal then
        fastWassersteinBound μ (hyperCommonNeighbors H u v)
          (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u)
          (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v)
      else
        fastWassersteinBound μ (hyperCommonNeighbors H v u)
          (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v)
          (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u) :=
  rfl

/-- Symmetric fast pairwise Wasserstein bound holds for any adjacent pair `u ~ v`. -/
theorem hyperPairWasserstein_le_symFastBound [Fintype V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    [∀ z, IsProbabilityMeasure (μ z)]
    (hsupp : IsUnitBallSupported μ) (hfin : IsFinitelySupported μ)
    {u v : H.vertexSet} (huv : (hyperPrimalGraph H).Adj u v) :
    (TauCeti.wassersteinEDist 1
        (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) u))
        (μ (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) v))).toReal ≤
      symFastWassersteinBound H μ u v := by
  rw [symFastWassersteinBound_def]
  split_ifs with hlazy
  · exact hyperPairWasserstein_le_fastBound H μ hsupp hfin huv hlazy
  · push Not at hlazy
    have : Finite (hyperPrimalGraph H).WithGraphDist :=
      Finite.of_injective (fun x ↦ x.toVert) (fun _ _ h ↦ SimpleGraph.WithGraphDist.ext h)
    have : DiscreteMeasurableSpace
        ((hyperPrimalGraph H).WithGraphDist × (hyperPrimalGraph H).WithGraphDist) :=
      ⟨fun s ↦ s.toFinite.measurableSet⟩
    rw [TauCeti.wassersteinEDist_comm (hd := Measurable.of_discrete)]
    exact hyperPairWasserstein_le_fastBound H μ hsupp hfin huv.symm hlazy.le

/-- **Fast Average Aggregation Upper Bound (`main.tex`, Section 5, line 292).**
For any hyperedge `e ∈ H.edgeSet`, `hyperAggA H μ e he` is bounded above by the average of
`symFastWassersteinBound H μ i j` over distinct `i, j ∈ e`. -/
theorem hyperAggA_le_fastBound [Fintype V] [DecidableEq V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    [∀ z, IsProbabilityMeasure (μ z)]
    (hsupp : IsUnitBallSupported μ) (hfin : IsFinitelySupported μ)
    {e : Finset V} (heE : (e : Set V) ∈ H.edgeSet) :
    hyperAggA H μ e (H.subset_vertexSet_of_mem_edgeSet heE) ≤
      (((e.card * (e.card - 1) : ℕ) : ℝ))⁻¹ *
        ∑ i ∈ e.attach, ∑ j ∈ e.attach with j ≠ i,
          symFastWassersteinBound H μ
            ⟨i.1, H.subset_vertexSet_of_mem_edgeSet heE i.2⟩
            ⟨j.1, H.subset_vertexSet_of_mem_edgeSet heE j.2⟩ := by
  rw [hyperAggA_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hne : j ≠ i := (Finset.mem_filter.1 hj).2
  have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h.symm)
  have hadj : (hyperPrimalGraph H).Adj
      ⟨i.1, H.subset_vertexSet_of_mem_edgeSet heE i.2⟩
      ⟨j.1, H.subset_vertexSet_of_mem_edgeSet heE j.2⟩ :=
    (hyperPrimalGraph_adj_iff H _ _).2 ⟨hne_val, ⟨(e : Set V), heE, i.2, j.2⟩⟩
  exact hyperPairWasserstein_le_symFastBound H μ hsupp hfin hadj

/-- **Fast Hyperedge Curvature Lower Bound (`main.tex`, lines 289, 292).**
For any hyperedge `e ∈ H.edgeSet`,
`1 - (fast AGG_A bound) ≤ hyperEdgeCurvature (hyperAggA H μ e he)`. -/
theorem fastHyperEdgeCurvatureA_le [Fintype V] [DecidableEq V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    [∀ z, IsProbabilityMeasure (μ z)]
    (hsupp : IsUnitBallSupported μ) (hfin : IsFinitelySupported μ)
    {e : Finset V} (heE : (e : Set V) ∈ H.edgeSet) :
    1 - (((e.card * (e.card - 1) : ℕ) : ℝ))⁻¹ *
        ∑ i ∈ e.attach, ∑ j ∈ e.attach with j ≠ i,
          symFastWassersteinBound H μ
            ⟨i.1, H.subset_vertexSet_of_mem_edgeSet heE i.2⟩
            ⟨j.1, H.subset_vertexSet_of_mem_edgeSet heE j.2⟩ ≤
      hyperEdgeCurvature (hyperAggA H μ e (H.subset_vertexSet_of_mem_edgeSet heE)) := by
  rw [hyperEdgeCurvature_def]
  linarith [hyperAggA_le_fastBound H μ hsupp hfin heE]

/-- **Fast Neighborhood-Averaged Node Curvature Lower Bound (`main.tex`, lines 292, 619).**
For any vertex `i : H.vertexSet`, `hyperNodeNeighborhoodCurvature H μ i` is bounded below by the
neighborhood average of `1 - symFastWassersteinBound H μ i j`. -/
theorem fastHyperNodeNeighborhoodCurvature_le [Fintype V]
    (μ : (hyperPrimalGraph H).WithGraphDist → Measure (hyperPrimalGraph H).WithGraphDist)
    [∀ z, IsProbabilityMeasure (μ z)]
    (hsupp : IsUnitBallSupported μ) (hfin : IsFinitelySupported μ) (i : H.vertexSet) :
    ((finPrimalNeighbors H i).card : ℝ)⁻¹ *
        ∑ j ∈ finPrimalNeighbors H i, (1 - symFastWassersteinBound H μ i j) ≤
      hyperNodeNeighborhoodCurvature H μ i := by
  rw [hyperNodeNeighborhoodCurvature_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hadj : (hyperPrimalGraph H).Adj i j := (mem_finPrimalNeighbors_iff H).1 hj
  have hd : dist (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) i)
      (SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph H) j) = 1 := by
    change ((hyperPrimalGraph H).dist i j : ℝ) = 1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_one]
  rw [ollivierCurvature_localKernel_of_dist_eq_one _ hd]
  linarith [hyperPairWasserstein_le_symFastBound H μ hsupp hfin hadj]

end HypergraphCurvatures

end Papers.arxiv_2405_13302
