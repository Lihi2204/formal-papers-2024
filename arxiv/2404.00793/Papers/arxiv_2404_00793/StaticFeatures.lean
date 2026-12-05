module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourens Touwen, Doina Bucur, Remco van der
   Hofstad, Alessandro Garavaglia, Nelly Litvak, "Learning the mechanisms of network growth",
   arXiv:2404.00793 (v1), https://arxiv.org/abs/2404.00793, DOI:
   https://doi.org/10.1038/s41598-024-61940-4 10.1038/s41598-024-61940-4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2404_00793.DynamicFeatures
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

/-!
# Underlying Undirected Graphs and the 36 Static Network Features

This module formalizes the underlying undirected simple graph of a `DynamicNetwork`, Newman degree
assortativity, bridges to the canonical `SimpleGraph` triangle-count and clustering carriers
(`SimpleGraph.vertexCliqueCount`, `SimpleGraph.triangleCount`, `SimpleGraph.vertexClusteringCoeff`,
and `SimpleGraph.globalClusteringCoeff`), $k$-cores and vertex coreness bridged to
`SimpleGraph.degeneracy`, the 36-dimensional `StaticFeatureVector` (2 global features, 4 × 4
summary moments, and 18 quantiles), and an explicit non-degenerate citation network witness on
`Fin 6`. Verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.00793».DynamicNetwork.undirectedAdj`,
  `Papers.«arxiv-2404.00793».DynamicNetwork.undirectedGraph`,
  `Papers.«arxiv-2404.00793».DynamicNetwork.undirectedGraph_le_top`: underlying undirected simple
  graph of a dynamic network obtained by forgetting edge orientations and collapsing parallel or
  reciprocal edges while removing self-loops.
- `Papers.«arxiv-2404.00793».dartMeasure`,
  `Papers.«arxiv-2404.00793».assortativity`,
  `Papers.«arxiv-2404.00793».assortativity_mem_Icc`,
  `Papers.«arxiv-2404.00793».assortativity_eq_zero_of_regular`: uniform dart measure and Newman
  degree assortativity coefficient in $[-1, 1]$, vanishing on all regular graphs (including `⊤` and
  `⊥`).
- `Papers.«arxiv-2404.00793».triangleCountAt_eq_two_mul_vertexCliqueCount_three`,
  `Papers.«arxiv-2404.00793».orderedTriangleCount_eq_six_mul_triangleCount`,
  `Papers.«arxiv-2404.00793».vertexClusteringCoeff_eq_div_choose_two`,
  `Papers.«arxiv-2404.00793».globalClusteringCoeff_eq_three_mul_triangleCount_div`,
  `Papers.«arxiv-2404.00793».vertexClusteringCoeff_eq_zero_of_cliqueFree`,
  `Papers.«arxiv-2404.00793».globalClusteringCoeff_eq_zero_of_cliqueFree`: bridges between
  ordered/unordered triangle counts (`SimpleGraph.triangleCountAt`,
  `SimpleGraph.orderedTriangleCount`, `SimpleGraph.vertexCliqueCount`, `SimpleGraph.triangleCount`)
  and binomial-denominator formulas, complete-graph evaluations, and triangle-free vanishing for
  `SimpleGraph.vertexClusteringCoeff` and `SimpleGraph.globalClusteringCoeff`.
- `Papers.«arxiv-2404.00793».IsKCore`,
  `Papers.«arxiv-2404.00793».maxKCore`,
  `Papers.«arxiv-2404.00793».vertexCoreness`,
  `Papers.«arxiv-2404.00793».maxKCore_eq_empty_iff_isSubgraphDegenerate`,
  `Papers.«arxiv-2404.00793».sup_vertexCoreness_eq_degeneracy`,
  `Papers.«arxiv-2404.00793».vertexCoreness_le_degeneracy`: $k$-cores, maximal $k$-cores, vertex
  coreness numbers, and the structural equivalence with graph degeneracy.
- `Papers.«arxiv-2404.00793».vertexMin`,
  `Papers.«arxiv-2404.00793».vertexMax`,
  `Papers.«arxiv-2404.00793».vertexMean`,
  `Papers.«arxiv-2404.00793».vertexStd`,
  `Papers.«arxiv-2404.00793».vertexQuantile`,
  `Papers.«arxiv-2404.00793».StaticFeatureVector`,
  `Papers.«arxiv-2404.00793».DynamicNetwork.staticFeatures`:
  empirical vertex distribution summaries, quantiles, and the 36 static features.
- `Papers.«arxiv-2404.00793».sampleCitationNetwork`: explicit non-degenerate 6-vertex citation
  network witness bridging static and dynamic features.

## Source correspondence

From `main.tex` (`arXiv:2404.00793v1`):

- Section 2.2 ("Static features") & Section 4.1 ("Static features"):
  `DynamicNetwork.undirectedGraph`, `assortativity`,
  `triangleCountAt_eq_two_mul_vertexCliqueCount_three`,
  `orderedTriangleCount_eq_six_mul_triangleCount`,
  `vertexClusteringCoeff_eq_div_choose_two`,
  `globalClusteringCoeff_eq_three_mul_triangleCount_div`, `IsKCore`, `maxKCore`,
  `vertexCoreness`, `degreeQuantileLevels`, `corenessQuantileLevels`, `trianglesQuantileLevels`,
  `clusteringQuantileLevels`, `StaticFeatureVector`, `DynamicNetwork.staticFeatures`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2404_00793

/-! ### 1. Underlying Undirected Graph of a `DynamicNetwork` -/

namespace DynamicNetwork

section UndirectedGraph

variable {V E : Type*}

/-- Undirected adjacency relation on `V` induced by a `DynamicNetwork V E`: distinct vertices `u`
and `v` are adjacent iff some directed edge in `E` connects them in either direction. -/
def undirectedAdj (G : DynamicNetwork V E) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

/-- Unfolding identity for `DynamicNetwork.undirectedAdj`. -/
lemma undirectedAdj_def (G : DynamicNetwork V E) (u v : V) :
    G.undirectedAdj u v =
      (u ≠ v ∧ ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) := rfl

/-- Logical characterization of `DynamicNetwork.undirectedAdj`. -/
@[simp, grind =]
lemma undirectedAdj_iff (G : DynamicNetwork V E) (u v : V) :
    G.undirectedAdj u v ↔
      u ≠ v ∧ ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) := Iff.rfl

/-- Decidability of `DynamicNetwork.undirectedAdj` when `E` is finite and `V` has decidable
equality. -/
instance instDecidableRelUndirectedAdj (G : DynamicNetwork V E) [Fintype E] [DecidableEq V] :
    DecidableRel G.undirectedAdj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ e : E,
    (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)))

/-- Underlying undirected simple graph of a `DynamicNetwork V E`, obtained by forgetting edge
directions, collapsing parallel or reciprocal edges, and removing self-loops. -/
def undirectedGraph (G : DynamicNetwork V E) : SimpleGraph V where
  Adj := G.undirectedAdj
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ he.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding identity for `DynamicNetwork.undirectedGraph`. -/
lemma undirectedGraph_def (G : DynamicNetwork V E) :
    G.undirectedGraph =
      { Adj := G.undirectedAdj
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ he.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `G.undirectedGraph`. -/
@[simp, grind =]
theorem undirectedGraph_adj (G : DynamicNetwork V E) (u v : V) :
    G.undirectedGraph.Adj u v ↔
      u ≠ v ∧ ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) := Iff.rfl

/-- Decidability of adjacency in `G.undirectedGraph` when `E` is finite and `V` has decidable
equality. -/
instance instDecidableRelUndirectedGraphAdj (G : DynamicNetwork V E) [Fintype E] [DecidableEq V] :
    DecidableRel G.undirectedGraph.Adj :=
  G.instDecidableRelUndirectedAdj

/-- Every underlying undirected graph is bounded above by the complete graph `⊤`. -/
theorem undirectedGraph_le_top (G : DynamicNetwork V E) : G.undirectedGraph ≤ ⊤ :=
  le_top

/-- A directed edge between distinct vertices induces an undirected edge in `G.undirectedGraph`. -/
theorem undirectedGraph_adj_of_edge (G : DynamicNetwork V E) {e : E} {u v : V}
    (hsrc : G.src e = u) (hdst : G.dst e = v) (hne : u ≠ v) :
    G.undirectedGraph.Adj u v :=
  ⟨hne, ⟨e, Or.inl ⟨hsrc, hdst⟩⟩⟩

end UndirectedGraph

end DynamicNetwork

/-! ### 2. Newman Degree Assortativity (`assortativity`) -/

section Assortativity

variable {V : Type*}

/-- Discrete measurable space on the darts of a simple graph. -/
scoped instance dartMeasurableSpace (G : SimpleGraph V) : MeasurableSpace G.Dart := ⊤

/-- Uniform probability measure on `G.Dart` (and the zero measure when `G` has no edges), obtained
by conditioning `Measure.count` on `Set.univ`. -/
noncomputable def dartMeasure (G : SimpleGraph V) : Measure G.Dart :=
  ProbabilityTheory.uniformOn (Set.univ : Set G.Dart)

/-- Unfolding identity for `dartMeasure`. -/
lemma dartMeasure_def (G : SimpleGraph V) :
    dartMeasure G = ProbabilityTheory.uniformOn (Set.univ : Set G.Dart) := rfl

/-- Expressing `dartMeasure G` as the normalized counting measure on `G.Dart`. -/
theorem dartMeasure_eq_smul_count (G : SimpleGraph V) [Fintype G.Dart] :
    dartMeasure G = ((Fintype.card G.Dart : ℕ) : ℝ≥0∞)⁻¹ • (Measure.count : Measure G.Dart) := by
  ext s _
  rw [dartMeasure_def, ProbabilityTheory.uniformOn_univ, smul_apply, smul_eq_mul,
    ENNReal.div_eq_inv_mul, mul_comm]

/-- On an edgeless graph (`IsEmpty G.Dart`), `dartMeasure G` is the zero measure. -/
theorem dartMeasure_of_isEmpty (G : SimpleGraph V) [IsEmpty G.Dart] : dartMeasure G = 0 := by
  have huniv : (Set.univ : Set G.Dart) = ∅ := Set.univ_eq_empty_iff.mpr inferInstance
  rw [dartMeasure_def, huniv, ProbabilityTheory.uniformOn_empty_meas]

/-- On a finite-dart graph with at least one dart, `dartMeasure G` is a probability measure. -/
scoped instance instIsProbabilityMeasureDartMeasure (G : SimpleGraph V) [Finite G.Dart]
    [Nonempty G.Dart] : IsProbabilityMeasure (dartMeasure G) := by
  rw [dartMeasure_def]
  exact ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- On any graph with finitely many darts, `dartMeasure G` is a finite measure. -/
scoped instance instIsFiniteMeasureDartMeasure (G : SimpleGraph V) [Finite G.Dart] :
    IsFiniteMeasure (dartMeasure G) := by
  rcases isEmpty_or_nonempty G.Dart with hE | hNE
  · rw [dartMeasure_of_isEmpty]
    infer_instance
  · infer_instance

/-- On a finite-dart graph with at least one dart, `dartMeasure G` coincides with the empirical
probability measure of the identity on `G.Dart`. -/
theorem dartMeasure_eq_empiricalMeasure (G : SimpleGraph V) [Fintype G.Dart] [Nonempty G.Dart] :
    dartMeasure G =
      (TauCeti.Probability.empiricalMeasureOfFintype (id : G.Dart → G.Dart) : Measure G.Dart) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn, Measure.map_id,
    dartMeasure_def]

private lemma memLp_dartDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (proj : G.Dart → V) :
    MemLp (fun d : G.Dart ↦ (G.degree (proj d) : ℝ)) 2 (dartMeasure G) := by
  refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
    (Fintype.card V : ℝ) (Filter.Eventually.of_forall fun d ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (G.degree_lt_card_verts (proj d)).le

/-- Newman degree assortativity coefficient of a finite simple graph `G`: the Pearson linear
correlation between `(G.degree d.fst : ℝ)` and `(G.degree d.snd : ℝ)` under `dartMeasure G`. -/
noncomputable def assortativity (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  ProbabilityTheory.pearsonCorr
    (fun d : G.Dart ↦ (G.degree d.fst : ℝ))
    (fun d : G.Dart ↦ (G.degree d.snd : ℝ))
    (dartMeasure G)

/-- Unfolding identity for `assortativity`. -/
lemma assortativity_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    assortativity G =
      ProbabilityTheory.pearsonCorr
        (fun d : G.Dart ↦ (G.degree d.fst : ℝ))
        (fun d : G.Dart ↦ (G.degree d.snd : ℝ))
        (dartMeasure G) := rfl

/-- Newman degree assortativity always lies in `[-1, 1]`. -/
theorem assortativity_mem_Icc (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    assortativity G ∈ Set.Icc (-1) 1 := by
  rw [assortativity_def]
  exact ProbabilityTheory.pearsonCorr_mem_Icc
    (memLp_dartDegree G fun d ↦ d.fst) (memLp_dartDegree G fun d ↦ d.snd)

/-- Every `k`-regular finite graph has Newman degree assortativity `0`. -/
theorem assortativity_eq_zero_of_regular (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) : assortativity G = 0 := by
  rw [assortativity_def]
  rcases isEmpty_or_nonempty G.Dart with hE | hNE
  · rw [dartMeasure_of_isEmpty, ProbabilityTheory.pearsonCorr_zero_measure]
  · have hconst : (fun d : G.Dart ↦ (G.degree d.fst : ℝ)) = fun _ ↦ (k : ℝ) := by
      ext d; exact Nat.cast_inj.mpr (hreg d.fst)
    rw [hconst]
    exact ProbabilityTheory.pearsonCorr_const_left (k : ℝ) _

/-- The complete graph `⊤` has Newman degree assortativity `0`. -/
@[simp]
theorem assortativity_top (V : Type*) [Fintype V] [DecidableEq V] :
    assortativity (⊤ : SimpleGraph V) = 0 :=
  assortativity_eq_zero_of_regular (⊤ : SimpleGraph V) SimpleGraph.IsRegularOfDegree.top

/-- The edgeless graph `⊥` has Newman degree assortativity `0`. -/
@[simp]
theorem assortativity_bot (V : Type*) [Fintype V] :
    assortativity (⊥ : SimpleGraph V) = 0 :=
  assortativity_eq_zero_of_regular (⊥ : SimpleGraph V) SimpleGraph.IsRegularOfDegree.bot

/-- Finite-sum formula for `assortativity G` when `G` has at least one dart, clearing the
dart-count denominator so all summands are integer differences cast to `ℝ`. -/
theorem assortativity_eq_sum_div (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Nonempty G.Dart] :
    assortativity G =
      (∑ d : G.Dart,
        ((Fintype.card G.Dart : ℝ) * (G.degree d.fst : ℝ) -
          ∑ d' : G.Dart, (G.degree d'.fst : ℝ)) *
        ((Fintype.card G.Dart : ℝ) * (G.degree d.snd : ℝ) -
          ∑ d' : G.Dart, (G.degree d'.fst : ℝ))) /
      (∑ d : G.Dart,
        ((Fintype.card G.Dart : ℝ) * (G.degree d.fst : ℝ) -
          ∑ d' : G.Dart, (G.degree d'.fst : ℝ)) ^ 2) := by
  set N : ℝ := (Fintype.card G.Dart : ℝ)
  set S₁ : ℝ := ∑ d' : G.Dart, (G.degree d'.fst : ℝ)
  set μD : ℝ := N⁻¹ * S₁
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  set X : G.Dart → ℝ := fun d ↦ (G.degree d.fst : ℝ)
  set Y : G.Dart → ℝ := fun d ↦ (G.degree d.snd : ℝ)
  let e : G.Dart ≃ G.Dart :=
    { toFun := SimpleGraph.Dart.symm
      invFun := SimpleGraph.Dart.symm
      left_inv := SimpleGraph.Dart.symm_symm
      right_inv := SimpleGraph.Dart.symm_symm }
  have hmeanX : (dartMeasure G)[X] = μD := by
    rw [dartMeasure_eq_empiricalMeasure,
      TauCeti.Probability.integral_empiricalMeasureOfFintype
        (measurable_of_countable _).stronglyMeasurable]
    simp [X, μD, N, S₁]
  have hS_symm : (∑ d : G.Dart, Y d) = S₁ := Equiv.sum_comp e X
  have hmeanY : (dartMeasure G)[Y] = μD := by
    rw [dartMeasure_eq_empiricalMeasure,
      TauCeti.Probability.integral_empiricalMeasureOfFintype
        (measurable_of_countable _).stronglyMeasurable]
    simp [μD, N, hS_symm]
  have hcov : cov[X, Y; dartMeasure G] = N⁻¹ * ∑ d : G.Dart, (X d - μD) * (Y d - μD) := by
    rw [ProbabilityTheory.covariance, hmeanX, hmeanY, dartMeasure_eq_empiricalMeasure,
      TauCeti.Probability.integral_empiricalMeasureOfFintype
        (measurable_of_countable _).stronglyMeasurable]
    simp [N]
  have hvar_eq : ∀ Z : G.Dart → ℝ,
      Var[Z; dartMeasure G] = N⁻¹ * ∑ d : G.Dart, (Z d - (dartMeasure G)[Z]) ^ 2 := by
    intro Z
    rw [← ProbabilityTheory.covariance_self (measurable_of_countable _).aemeasurable,
      ProbabilityTheory.covariance, dartMeasure_eq_empiricalMeasure,
      TauCeti.Probability.integral_empiricalMeasureOfFintype
        (measurable_of_countable _).stronglyMeasurable]
    simp [N, sq]
  have hvarX : Var[X; dartMeasure G] = N⁻¹ * ∑ d : G.Dart, (X d - μD) ^ 2 := by
    rw [hvar_eq X, hmeanX]
  have hvarY : Var[Y; dartMeasure G] = Var[X; dartMeasure G] := by
    rw [hvar_eq Y, hmeanY, hvarX]
    congr 1
    exact Equiv.sum_comp e (fun d : G.Dart ↦ (X d - μD) ^ 2)
  rw [assortativity_def]
  have hcorr : ProbabilityTheory.pearsonCorr X Y (dartMeasure G) =
      cov[X, Y; dartMeasure G] / (√Var[X; dartMeasure G] * √Var[Y; dartMeasure G]) :=
    ProbabilityTheory.pearsonCorr_def X Y (dartMeasure G)
  change ProbabilityTheory.pearsonCorr X Y (dartMeasure G) = _
  rw [hcorr, hvarY, Real.mul_self_sqrt (ProbabilityTheory.variance_nonneg X _), hcov, hvarX]
  have hmul : N * μD = S₁ := mul_inv_cancel_left₀ hN_ne S₁
  have hnum : (∑ d : G.Dart, (N * X d - S₁) * (N * Y d - S₁)) =
      N ^ 2 * ∑ d : G.Dart, (X d - μD) * (Y d - μD) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← hmul]; ring
  have hden : (∑ d : G.Dart, (N * X d - S₁) ^ 2) =
      N ^ 2 * ∑ d : G.Dart, (X d - μD) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← hmul]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hN_ne),
    mul_div_mul_left _ _ (inv_ne_zero hN_ne)]

end Assortativity

/-! ### 3. Bridges to Canonical `SimpleGraph` Triangle and Clustering Carriers -/

section TrianglesAndClustering

variable {V : Type*}

private lemma mul_pred_eq_two_mul_choose_two (n : ℕ) :
    n * (n - 1) = 2 * n.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private lemma wedgeCount_eq_two_mul_sum_choose_two (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    G.wedgeCount = 2 * ∑ v : V, (G.degree v).choose 2 := by
  rw [G.wedgeCount_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ mul_pred_eq_two_mul_choose_two (G.degree v)

/-- Twice the vertex triangle count `G.vertexCliqueCount 3 v` equals the ordered neighbor-pair
triangle count `G.triangleCountAt v`. -/
theorem triangleCountAt_eq_two_mul_vertexCliqueCount_three (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.triangleCountAt v = 2 * G.vertexCliqueCount 3 v := by
  rw [G.triangleCountAt_eq_two_mul_card_edgeFinset_induce v,
    G.vertexCliqueCount_three_eq_card_edgeFinset_induce v]

/-- The number of triangles containing `v` is at most `(G.degree v).choose 2`. -/
theorem vertexCliqueCount_three_le_degree_choose_two (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.vertexCliqueCount 3 v ≤ (G.degree v).choose 2 := by
  have hle := G.triangleCountAt_le_degree_mul_pred v
  rw [triangleCountAt_eq_two_mul_vertexCliqueCount_three G v,
    mul_pred_eq_two_mul_choose_two (G.degree v)] at hle
  omega

/-- Six times the unordered triangle count `G.triangleCount` equals the ordered triangle count
`G.orderedTriangleCount`. -/
theorem orderedTriangleCount_eq_six_mul_triangleCount (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    G.orderedTriangleCount = 6 * G.triangleCount := by
  rw [G.orderedTriangleCount_def,
    Finset.sum_congr rfl fun v _ ↦ triangleCountAt_eq_two_mul_vertexCliqueCount_three G v,
    ← Finset.mul_sum, G.sum_vertexCliqueCount_three_eq]
  ring

/-- Expressing the local clustering coefficient `G.vertexClusteringCoeff v` as the ratio of the
vertex triangle count `G.vertexCliqueCount 3 v` to `(G.degree v).choose 2`. -/
theorem vertexClusteringCoeff_eq_div_choose_two (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    G.vertexClusteringCoeff v =
      (G.vertexCliqueCount 3 v : ℝ) / ((G.degree v).choose 2 : ℝ) := by
  rw [G.vertexClusteringCoeff_def, triangleCountAt_eq_two_mul_vertexCliqueCount_three G v,
    mul_pred_eq_two_mul_choose_two (G.degree v)]
  push_cast
  exact mul_div_mul_left _ _ two_ne_zero

/-- Expressing the global clustering coefficient (transitivity) `G.globalClusteringCoeff` as three
times the unordered triangle count `G.triangleCount` divided by `∑ v, (G.degree v).choose 2`. -/
theorem globalClusteringCoeff_eq_three_mul_triangleCount_div (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    G.globalClusteringCoeff =
      (3 * G.triangleCount : ℝ) / (∑ v : V, ((G.degree v).choose 2 : ℝ)) := by
  rw [G.globalClusteringCoeff_def, orderedTriangleCount_eq_six_mul_triangleCount G,
    wedgeCount_eq_two_mul_sum_choose_two G]
  have hsix : ((6 * G.triangleCount : ℕ) : ℝ) = 2 * (3 * G.triangleCount : ℝ) := by
    push_cast; ring
  have hwed : ((2 * ∑ v : V, (G.degree v).choose 2 : ℕ) : ℝ) =
      2 * ∑ v : V, ((G.degree v).choose 2 : ℝ) := by
    push_cast; rfl
  rw [hsix, hwed, mul_div_mul_left _ _ two_ne_zero]

/-- Expressing `G.globalClusteringCoeff` as the sum of vertex triangle counts divided by the sum
of `(G.degree v).choose 2` over all vertices. -/
theorem globalClusteringCoeff_eq_sum_vertexCliqueCount_div (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    G.globalClusteringCoeff =
      (∑ v : V, (G.vertexCliqueCount 3 v : ℝ)) / (∑ v : V, ((G.degree v).choose 2 : ℝ)) := by
  rw [globalClusteringCoeff_eq_three_mul_triangleCount_div G]
  congr 1
  exact_mod_cast G.sum_vertexCliqueCount_three_eq.symm

/-- On the complete graph `⊤`, every vertex belongs to `(Fintype.card V - 1).choose 2` triangles.
-/
theorem vertexCliqueCount_three_completeGraph (V : Type*) [Fintype V] [DecidableEq V] (v : V) :
    (⊤ : SimpleGraph V).vertexCliqueCount 3 v = (Fintype.card V - 1).choose 2 := by
  have h := triangleCountAt_eq_two_mul_vertexCliqueCount_three (⊤ : SimpleGraph V) v
  have hsub : Fintype.card V - 2 = (Fintype.card V - 1) - 1 := by omega
  rw [SimpleGraph.triangleCountAt_top, hsub, mul_pred_eq_two_mul_choose_two] at h
  omega

/-- In a complete graph on at least `3` vertices, every vertex has local clustering coefficient
`1`. -/
theorem vertexClusteringCoeff_completeGraph (V : Type*) [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card V) (v : V) :
    (⊤ : SimpleGraph V).vertexClusteringCoeff v = 1 :=
  SimpleGraph.vertexClusteringCoeff_top hcard v

/-- In any triangle-free graph (`G.CliqueFree 3`), every vertex has local clustering coefficient
`0`. -/
theorem vertexClusteringCoeff_eq_zero_of_cliqueFree (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (v : V) :
    G.vertexClusteringCoeff v = 0 := by
  classical
  rw [vertexClusteringCoeff_eq_div_choose_two G v,
    G.vertexCliqueCount_eq_zero_of_cliqueFree hcf v, Nat.cast_zero, zero_div]

/-- The complete graph on at least `3` vertices has global clustering coefficient `1`. -/
theorem globalClusteringCoeff_completeGraph (V : Type*) [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).globalClusteringCoeff = 1 :=
  SimpleGraph.globalClusteringCoeff_top hcard

/-- Every triangle-free graph (`G.CliqueFree 3`) has global clustering coefficient `0`. -/
theorem globalClusteringCoeff_eq_zero_of_cliqueFree (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    G.globalClusteringCoeff = 0 := by
  classical
  rw [globalClusteringCoeff_eq_three_mul_triangleCount_div G,
    G.triangleCount_eq_zero_iff.mpr hcf, Nat.cast_zero, mul_zero, zero_div]

end TrianglesAndClustering

/-! ### 4. $k$-Cores, Vertex Coreness, and Bridge to `SimpleGraph.degeneracy` -/

section KCoresAndCoreness

variable {V : Type*}

/-- A finite vertex subset `S : Finset V` is a `k`-core of `G` if every vertex `v ∈ S` has at
least `k` neighbors inside `S`. -/
def IsKCore (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Prop :=
  ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card

/-- Unfolding identity for `IsKCore`. -/
lemma isKCore_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    IsKCore G k S = ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card := rfl

/-- Logical characterization of `IsKCore`. -/
@[simp, grind =]
theorem isKCore_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    IsKCore G k S ↔ ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card := Iff.rfl

/-- Decidability of `IsKCore G k S`. -/
instance instDecidableIsKCore (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    Decidable (IsKCore G k S) :=
  decidable_of_iff' _ (isKCore_iff G k S)

/-- Every `k₂`-core is also a `k₁`-core for `k₁ ≤ k₂`. -/
theorem IsKCore.mono {G : SimpleGraph V} [DecidableRel G.Adj] {k₁ k₂ : ℕ} {S : Finset V}
    (h : IsKCore G k₂ S) (hk : k₁ ≤ k₂) : IsKCore G k₁ S :=
  fun v hv ↦ hk.trans (h v hv)

/-- The union of two `k`-cores is a `k`-core. -/
theorem IsKCore.union {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    {S₁ S₂ : Finset V} (h₁ : IsKCore G k S₁) (h₂ : IsKCore G k S₂) :
    IsKCore G k (S₁ ∪ S₂) := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv₁ | hv₂
  · exact (h₁ v hv₁).trans
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (h₂ v hv₂).trans
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right))

/-- Every finite subset of vertices is a `0`-core. -/
theorem isKCore_zero (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    IsKCore G 0 S := fun _ _ ↦ Nat.zero_le _

/-- The maximal `k`-core of a finite graph `G`, consisting of all vertices belonging to at least one
`k`-core of `G`. -/
noncomputable def maxKCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    Finset V :=
  let _ := Classical.decPred (fun v : V ↦ ∃ S : Finset V, IsKCore G k S ∧ v ∈ S)
  Finset.univ.filter (fun v ↦ ∃ S : Finset V, IsKCore G k S ∧ v ∈ S)

/-- Unfolding identity for `maxKCore`. -/
lemma maxKCore_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    maxKCore G k =
      let _ := Classical.decPred (fun v : V ↦ ∃ S : Finset V, IsKCore G k S ∧ v ∈ S)
      Finset.univ.filter (fun v ↦ ∃ S : Finset V, IsKCore G k S ∧ v ∈ S) := rfl

/-- Membership characterization for `maxKCore`. -/
@[simp, grind =]
theorem mem_maxKCore_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) (v : V) :
    v ∈ maxKCore G k ↔ ∃ S : Finset V, IsKCore G k S ∧ v ∈ S := by
  classical
  rw [maxKCore_def]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))

/-- Every `k`-core is contained in `maxKCore G k`. -/
theorem IsKCore.subset_maxKCore {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} (hS : IsKCore G k S) : S ⊆ maxKCore G k :=
  fun v hv ↦ (mem_maxKCore_iff G k v).mpr ⟨S, hS, hv⟩

/-- `maxKCore G k` is itself a `k`-core of `G`. -/
theorem isKCore_maxKCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    IsKCore G k (maxKCore G k) := by
  intro v hv
  obtain ⟨S, hS, hvS⟩ := (mem_maxKCore_iff G k v).mp hv
  exact (hS v hvS).trans (Finset.card_le_card (Finset.filter_subset_filter _ hS.subset_maxKCore))

/-- `maxKCore G` is antitone in `k`: larger `k` yields smaller maximal `k`-cores. -/
theorem antitone_maxKCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Antitone (maxKCore G) := by
  intro k₁ k₂ hk v hv
  obtain ⟨S, hS, hvS⟩ := (mem_maxKCore_iff G k₂ v).mp hv
  exact (mem_maxKCore_iff G k₁ v).mpr ⟨S, hS.mono hk, hvS⟩

/-- The maximal `0`-core is the entire vertex set `Finset.univ`. -/
@[simp, grind =]
theorem maxKCore_zero (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    maxKCore G 0 = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun v ↦ (isKCore_zero G Finset.univ).subset_maxKCore
    (Finset.mem_univ v)

/-- Whenever `Fintype.card V ≤ k`, no nonempty subset can be a `k`-core, so `maxKCore G k = ∅`. -/
theorem maxKCore_eq_empty_of_card_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hk : Fintype.card V ≤ k) : maxKCore G k = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hdeg : k ≤ ((maxKCore G k).filter (G.Adj v)).card := isKCore_maxKCore G k v hv
  have hsub : (maxKCore G k).filter (G.Adj v) ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨hw.2.ne', Finset.mem_univ w⟩
  have hlt : ((maxKCore G k).filter (G.Adj v)).card < Fintype.card V :=
    (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_univ v))
  omega

/-- Coreness of vertex `v` in `G`: the largest integer `k` such that `v` belongs to `maxKCore G k`.
-/
noncomputable def vertexCoreness (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : ℕ :=
  sSup {k : ℕ | v ∈ maxKCore G k}

/-- Unfolding identity for `vertexCoreness`. -/
lemma vertexCoreness_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    vertexCoreness G v = sSup {k : ℕ | v ∈ maxKCore G k} := rfl

private lemma bddAbove_setOf_mem_maxKCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : BddAbove {k : ℕ | v ∈ maxKCore G k} := by
  refine ⟨Fintype.card V, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hempty : maxKCore G k = ∅ := maxKCore_eq_empty_of_card_le G hlt.le
  rw [Set.mem_ofPred_eq, hempty] at hk
  exact Finset.notMem_empty v hk

private lemma nonempty_setOf_mem_maxKCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : {k : ℕ | v ∈ maxKCore G k}.Nonempty :=
  ⟨0, show v ∈ maxKCore G 0 by rw [maxKCore_zero]; exact Finset.mem_univ v⟩

/-- Galois characterization of `vertexCoreness`: `k ≤ vertexCoreness G v ↔ v ∈ maxKCore G k`. -/
theorem le_vertexCoreness_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} {v : V} :
    k ≤ vertexCoreness G v ↔ v ∈ maxKCore G k := by
  rw [vertexCoreness_def]
  refine ⟨fun hk ↦ ?_, fun hk ↦ le_csSup (bddAbove_setOf_mem_maxKCore G v) hk⟩
  have hmem : sSup {m : ℕ | v ∈ maxKCore G m} ∈ {m : ℕ | v ∈ maxKCore G m} :=
    Nat.sSup_mem (nonempty_setOf_mem_maxKCore G v) (bddAbove_setOf_mem_maxKCore G v)
  exact antitone_maxKCore G hk hmem

/-- The coreness of any vertex `v` is at most its degree `G.degree v`. -/
theorem vertexCoreness_le_degree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : vertexCoreness G v ≤ G.degree v := by
  have hv : v ∈ maxKCore G (vertexCoreness G v) := (le_vertexCoreness_iff G).mp le_rfl
  have hk : vertexCoreness G v ≤ ((maxKCore G (vertexCoreness G v)).filter (G.Adj v)).card :=
    isKCore_maxKCore G (vertexCoreness G v) v hv
  refine hk.trans ((Finset.card_le_card fun w hw ↦ ?_).trans_eq (G.card_neighborFinset_eq_degree v))
  rw [Finset.mem_filter] at hw
  exact (G.mem_neighborFinset v w).mpr hw.2

private lemma degree_top_eq (W : Type*) [Fintype W] [DecidableEq W] (v : W) :
    (⊤ : SimpleGraph W).degree v = Fintype.card W - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
    Finset.card_compl, Finset.card_singleton]

/-- Every vertex in the complete graph `⊤` has coreness `Fintype.card V - 1`. -/
theorem vertexCoreness_completeGraph (V : Type*) [Fintype V] [DecidableEq V] (v : V) :
    vertexCoreness (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
  refine le_antisymm ((vertexCoreness_le_degree (⊤ : SimpleGraph V) v).trans_eq
    (degree_top_eq V v)) ?_
  rw [le_vertexCoreness_iff]
  refine IsKCore.subset_maxKCore (S := Finset.univ) (fun w _ ↦ ?_) (Finset.mem_univ v)
  rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree,
    degree_top_eq V w]

/-- Bridge to graph degeneracy: `maxKCore G (d + 1) = ∅` if and only if `G` is
`d`-subgraph-degenerate. -/
theorem maxKCore_eq_empty_iff_isSubgraphDegenerate (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (d : ℕ) :
    maxKCore G (d + 1) = ∅ ↔ G.IsSubgraphDegenerate d := by
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  constructor
  · intro hempty S hSfin hSne
    set T : Finset V := hSfin.toFinset
    have hTne : T.Nonempty := hSfin.toFinset_nonempty.mpr hSne
    by_contra! hmin
    have hcore : IsKCore G (d + 1) T := by
      intro v hv
      have hlt : d < {w ∈ S | G.Adj v w}.ncard := hmin v (hSfin.mem_toFinset.mp hv)
      have hset : ({w ∈ S | G.Adj v w} : Set V) = ((T.filter (G.Adj v) : Finset V) : Set V) := by
        ext w; simp [T, hSfin.mem_toFinset]
      rw [hset, Set.ncard_coe_finset] at hlt
      exact hlt
    obtain ⟨v, hvT⟩ := hTne
    have hv_mem : v ∈ maxKCore G (d + 1) := hcore.subset_maxKCore hvT
    rw [hempty] at hv_mem
    exact Finset.notMem_empty v hv_mem
  · intro hdeg
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨v, hv, hncard⟩ := hdeg (maxKCore G (d + 1) : Set V) (Finset.finite_toSet _) ⟨u, hu⟩
    have hset : ({w ∈ (maxKCore G (d + 1) : Set V) | G.Adj v w} : Set V) =
        (((maxKCore G (d + 1)).filter (G.Adj v) : Finset V) : Set V) := by
      ext w; simp
    rw [hset, Set.ncard_coe_finset] at hncard
    have hcore := isKCore_maxKCore G (d + 1) v hv
    omega

/-- Every vertex's coreness is bounded above by the graph degeneracy `G.degeneracy`. -/
theorem vertexCoreness_le_degeneracy (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : vertexCoreness G v ≤ G.degeneracy := by
  cases hk : vertexCoreness G v with
  | zero => exact Nat.zero_le _
  | succ d =>
    have hv : v ∈ maxKCore G (d + 1) := (le_vertexCoreness_iff G).mp hk.ge
    have hne : maxKCore G (d + 1) ≠ ∅ := Finset.ne_empty_of_mem hv
    have hnot : ¬ G.IsSubgraphDegenerate d :=
      mt (maxKCore_eq_empty_iff_isSubgraphDegenerate G d).mpr hne
    rw [← G.degeneracy_le_iff_of_finite] at hnot
    omega

/-- On any finite graph, the supremum of vertex coreness equals `G.degeneracy`. -/
theorem sup_vertexCoreness_eq_degeneracy (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    Finset.univ.sup (vertexCoreness G) = G.degeneracy := by
  refine le_antisymm (Finset.sup_le fun v _ ↦ vertexCoreness_le_degeneracy G v) ?_
  rw [G.degeneracy_le_iff_of_finite, ← maxKCore_eq_empty_iff_isSubgraphDegenerate,
    Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hle : Finset.univ.sup (vertexCoreness G) + 1 ≤ vertexCoreness G v :=
    (le_vertexCoreness_iff G).mpr hv
  have hsup : vertexCoreness G v ≤ Finset.univ.sup (vertexCoreness G) :=
    Finset.le_sup (Finset.mem_univ v)
  omega

end KCoresAndCoreness

/-! ### 5. Empirical Vertex Summaries, Quantiles, and the 36 Static Features -/

section VertexSummariesAndStaticFeatures

section Summaries

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Minimum value of a vertex observable `f : V → ℝ` over a nonempty finite vertex set. -/
def vertexMin (f : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

/-- Unfolding identity for `vertexMin`. -/
lemma vertexMin_def (f : V → ℝ) :
    vertexMin f = Finset.univ.inf' Finset.univ_nonempty f := rfl

/-- `vertexMin f` bounds every vertex value `f v` from below. -/
theorem vertexMin_le (f : V → ℝ) (v : V) : vertexMin f ≤ f v :=
  Finset.inf'_le f (Finset.mem_univ v)

/-- Maximum value of a vertex observable `f : V → ℝ` over a nonempty finite vertex set. -/
def vertexMax (f : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

/-- Unfolding identity for `vertexMax`. -/
lemma vertexMax_def (f : V → ℝ) :
    vertexMax f = Finset.univ.sup' Finset.univ_nonempty f := rfl

/-- `vertexMax f` bounds every vertex value `f v` from above. -/
theorem le_vertexMax (f : V → ℝ) (v : V) : f v ≤ vertexMax f :=
  Finset.le_sup' f (Finset.mem_univ v)

/-- Empirical mean of a vertex observable `f : V → ℝ` under `empiricalMeasureOfFintype f`. -/
noncomputable def vertexMean (f : V → ℝ) : ℝ :=
  ∫ x : ℝ, x ∂(TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ)

/-- Unfolding identity for `vertexMean`. -/
lemma vertexMean_def (f : V → ℝ) :
    vertexMean f = ∫ x : ℝ, x ∂(TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ) :=
  rfl

/-- Explicit finite-sum evaluation of `vertexMean f`. -/
theorem vertexMean_eq_sum (f : V → ℝ) :
    vertexMean f = ((Fintype.card V : ℕ) : ℝ)⁻¹ * ∑ v : V, f v := by
  rw [vertexMean_def]
  exact TauCeti.Probability.integral_empiricalMeasureOfFintype stronglyMeasurable_id

/-- Empirical standard deviation of a vertex observable `f : V → ℝ` under
`empiricalMeasureOfFintype f`. -/
noncomputable def vertexStd (f : V → ℝ) : ℝ :=
  √(ProbabilityTheory.variance id
    (TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ))

/-- Unfolding identity for `vertexStd`. -/
lemma vertexStd_def (f : V → ℝ) :
    vertexStd f =
      √(ProbabilityTheory.variance id
        (TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ)) := rfl

/-- Explicit finite-sum formula for `vertexStd f`. -/
theorem vertexStd_eq_sqrt_sum (f : V → ℝ) :
    vertexStd f =
      √(((Fintype.card V : ℕ) : ℝ)⁻¹ * ∑ v : V, (f v - vertexMean f) ^ 2) := by
  rw [vertexStd_def, ← ProbabilityTheory.covariance_self aemeasurable_id,
    ProbabilityTheory.covariance]
  change √(∫ x : ℝ, (x - vertexMean f) * (x - vertexMean f)
    ∂(TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ)) = _
  have hsm : StronglyMeasurable (fun x : ℝ ↦ (x - vertexMean f) * (x - vertexMean f)) :=
    ((continuous_id.sub continuous_const).mul
      (continuous_id.sub continuous_const)).stronglyMeasurable
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hsm]
  simp_rw [sq]
  rfl

/-- Empirical vertex standard deviation is always nonnegative. -/
theorem vertexStd_nonneg (f : V → ℝ) : 0 ≤ vertexStd f :=
  Real.sqrt_nonneg _

/-- Empirical `q`-quantile of a vertex observable `f : V → ℝ` via `MeasureTheory.Measure.quantile`
applied to `empiricalMeasureOfFintype f`. -/
noncomputable def vertexQuantile (f : V → ℝ) (q : ℝ) : ℝ :=
  (TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ).quantile q

/-- Unfolding identity for `vertexQuantile`. -/
lemma vertexQuantile_def (f : V → ℝ) (q : ℝ) :
    vertexQuantile f q = (TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ).quantile q :=
  rfl

/-- `vertexQuantile f` is monotone nondecreasing on interior quantile levels `Set.Ioo 0 1`. -/
theorem monotone_vertexQuantile (f : V → ℝ) :
    MonotoneOn (vertexQuantile f) (Set.Ioo 0 1) :=
  MeasureTheory.Measure.monotoneOn_quantile _

/-- Galois characterization of `vertexQuantile f q` for `q ∈ Set.Ioo 0 1`:
`vertexQuantile f q ≤ x` iff the empirical CDF of `f` at `x` is at least `q`. -/
theorem vertexQuantile_le_iff (f : V → ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    vertexQuantile f q ≤ x ↔ q ≤ ProbabilityTheory.empiricalCdfOfFintype f x :=
  MeasureTheory.Measure.quantile_le_iff _ hq.1 hq.2

/-- Cardinality-fraction form of `vertexQuantile_le_iff` for `q ∈ Set.Ioo 0 1`. -/
theorem vertexQuantile_le_iff_div (f : V → ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    vertexQuantile f q ≤ x ↔
      q ≤ ((Finset.univ.filter (fun v ↦ f v ≤ x)).card : ℝ) / (Fintype.card V : ℝ) := by
  rw [vertexQuantile_le_iff f hq x, ProbabilityTheory.empiricalCdfOfFintype_apply, inv_mul_eq_div,
    Finset.card_filter, Nat.cast_sum]
  simp_rw [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero]

private lemma ae_mem_Icc_vertexMin_vertexMax (f : V → ℝ) :
    ∀ᵐ x ∂(TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ),
      x ∈ Set.Icc (vertexMin f) (vertexMax f) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    MeasureTheory.ae_finsetSum_measure_iff]
  intro v _
  refine Measure.ae_smul_measure ?_ _
  exact (MeasureTheory.ae_dirac_iff measurableSet_Icc).mpr ⟨vertexMin_le f v, le_vertexMax f v⟩

/-- Every interior quantile `vertexQuantile f q` (`q ∈ Set.Ioo 0 1`) lies in
`[vertexMin f, vertexMax f]`. -/
theorem vertexQuantile_mem_Icc (f : V → ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    vertexQuantile f q ∈ Set.Icc (vertexMin f) (vertexMax f) :=
  ordConnected_Icc.quantile_mem (ae_mem_Icc_vertexMin_vertexMax f) hq.1 hq.2

/-- Every interior quantile `vertexQuantile f q` (`q ∈ Set.Ioo 0 1`) is at least `vertexMin f`.
-/
theorem vertexMin_le_vertexQuantile (f : V → ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    vertexMin f ≤ vertexQuantile f q :=
  (vertexQuantile_mem_Icc f hq).1

/-- Every interior quantile `vertexQuantile f q` (`q ∈ Set.Ioo 0 1`) is at most `vertexMax f`.
-/
theorem vertexQuantile_le_vertexMax (f : V → ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    vertexQuantile f q ≤ vertexMax f :=
  (vertexQuantile_mem_Icc f hq).2

end Summaries

/-- The 5 empirical quantile levels `(0.125, 0.25, 0.5, 0.75, 0.875)` for the undirected vertex
degree distribution. -/
def degreeQuantileLevels : Fin 5 → ℝ :=
  ![0.125, 0.25, 0.5, 0.75, 0.875]

/-- Unfolding identity for `degreeQuantileLevels`. -/
lemma degreeQuantileLevels_def :
    degreeQuantileLevels = ![0.125, 0.25, 0.5, 0.75, 0.875] := rfl

/-- All 5 degree quantile levels lie strictly in `(0, 1)`. -/
theorem degreeQuantileLevels_mem_Ioo (i : Fin 5) :
    degreeQuantileLevels i ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> simp [degreeQuantileLevels_def] <;> norm_num

/-- The 3 empirical quantile levels `(0.25, 0.5, 0.75)` for the vertex coreness distribution. -/
def corenessQuantileLevels : Fin 3 → ℝ :=
  ![0.25, 0.5, 0.75]

/-- Unfolding identity for `corenessQuantileLevels`. -/
lemma corenessQuantileLevels_def :
    corenessQuantileLevels = ![0.25, 0.5, 0.75] := rfl

/-- All 3 coreness quantile levels lie strictly in `(0, 1)`. -/
theorem corenessQuantileLevels_mem_Ioo (i : Fin 3) :
    corenessQuantileLevels i ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> simp [corenessQuantileLevels_def] <;> norm_num

/-- The 5 upper-tail empirical quantile levels `(0.80, 0.90, 0.95, 0.97, 0.99)` for the vertex
triangle-count distribution. -/
def trianglesQuantileLevels : Fin 5 → ℝ :=
  ![0.80, 0.90, 0.95, 0.97, 0.99]

/-- Unfolding identity for `trianglesQuantileLevels`. -/
lemma trianglesQuantileLevels_def :
    trianglesQuantileLevels = ![0.80, 0.90, 0.95, 0.97, 0.99] := rfl

/-- All 5 triangle-count quantile levels lie strictly in `(0, 1)`. -/
theorem trianglesQuantileLevels_mem_Ioo (i : Fin 5) :
    trianglesQuantileLevels i ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> simp [trianglesQuantileLevels_def] <;> norm_num

/-- The 5 empirical quantile levels `(0.5, 0.6, 0.7, 0.8, 0.9)` for the vertex local clustering
coefficient distribution. -/
def clusteringQuantileLevels : Fin 5 → ℝ :=
  ![0.5, 0.6, 0.7, 0.8, 0.9]

/-- Unfolding identity for `clusteringQuantileLevels`. -/
lemma clusteringQuantileLevels_def :
    clusteringQuantileLevels = ![0.5, 0.6, 0.7, 0.8, 0.9] := rfl

/-- All 5 local clustering quantile levels lie strictly in `(0, 1)`. -/
theorem clusteringQuantileLevels_mem_Ioo (i : Fin 5) :
    clusteringQuantileLevels i ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> simp [clusteringQuantileLevels_def] <;> norm_num

/-- Distributional summary of a vertex observable, recording minimum, maximum, mean, standard
deviation, and `k` empirical quantiles. -/
@[ext]
structure VertexSummary (k : ℕ) where
  /-- Minimum vertex value. -/
  min : ℝ
  /-- Maximum vertex value. -/
  max : ℝ
  /-- Empirical mean vertex value. -/
  mean : ℝ
  /-- Empirical standard deviation of vertex values. -/
  std : ℝ
  /-- Empirical quantiles at the prescribed `k` levels. -/
  quantiles : Fin k → ℝ

/-- Computes the `VertexSummary k` of a vertex observable `f : V → ℝ` at quantile levels
`qs : Fin k → ℝ`. -/
noncomputable def summarizeVertexValues {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
    (f : V → ℝ) (qs : Fin k → ℝ) : VertexSummary k where
  min := vertexMin f
  max := vertexMax f
  mean := vertexMean f
  std := vertexStd f
  quantiles i := vertexQuantile f (qs i)

/-- Unfolding identity for `summarizeVertexValues`. -/
lemma summarizeVertexValues_def {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
    (f : V → ℝ) (qs : Fin k → ℝ) :
    summarizeVertexValues f qs =
      { min := vertexMin f
        max := vertexMax f
        mean := vertexMean f
        std := vertexStd f
        quantiles := fun i ↦ vertexQuantile f (qs i) } := rfl

/-- The 36-dimensional static feature vector of a network: 2 global features (`assortativity`,
`transitivity`) plus 4 vertex summaries (`degree`, `coreness`, `triangles`, `localClustering`),
each with 4 summary moments (`min`, `max`, `mean`, `std`) and `5 + 3 + 5 + 5 = 18` quantiles. -/
@[ext]
structure StaticFeatureVector where
  /-- Global degree assortativity coefficient. -/
  assortativity : ℝ
  /-- Global clustering coefficient (transitivity). -/
  transitivity : ℝ
  /-- Undirected degree summary (`4` moments + `5` quantiles = `9` features). -/
  degree : VertexSummary 5
  /-- Vertex coreness summary (`4` moments + `3` quantiles = `7` features). -/
  coreness : VertexSummary 3
  /-- Vertex triangle count summary (`4` moments + `5` quantiles = `9` features). -/
  triangles : VertexSummary 5
  /-- Local clustering coefficient summary (`4` moments + `5` quantiles = `9` features). -/
  localClustering : VertexSummary 5

/-- Total number of scalar features in `StaticFeatureVector`:
`2 + 4 * 4 + (5 + 3 + 5 + 5) = 36`. -/
def staticFeatureDim : ℕ :=
  2 + 4 * 4 + (5 + 3 + 5 + 5)

/-- Verification that `StaticFeatureVector` comprises exactly `36` scalar features. -/
theorem staticFeatureDim_eq : staticFeatureDim = 36 := rfl

/-- Flattens a `StaticFeatureVector` into its list of 36 scalar features. -/
def StaticFeatureVector.toList (v : StaticFeatureVector) : List ℝ :=
  [v.assortativity, v.transitivity,
   v.degree.min, v.degree.max, v.degree.mean, v.degree.std] ++
  List.ofFn v.degree.quantiles ++
  [v.coreness.min, v.coreness.max, v.coreness.mean, v.coreness.std] ++
  List.ofFn v.coreness.quantiles ++
  [v.triangles.min, v.triangles.max, v.triangles.mean, v.triangles.std] ++
  List.ofFn v.triangles.quantiles ++
  [v.localClustering.min, v.localClustering.max,
   v.localClustering.mean, v.localClustering.std] ++
  List.ofFn v.localClustering.quantiles

/-- Unfolding identity for `StaticFeatureVector.toList`. -/
lemma StaticFeatureVector.toList_def (v : StaticFeatureVector) :
    v.toList =
      [v.assortativity, v.transitivity,
       v.degree.min, v.degree.max, v.degree.mean, v.degree.std] ++
      List.ofFn v.degree.quantiles ++
      [v.coreness.min, v.coreness.max, v.coreness.mean, v.coreness.std] ++
      List.ofFn v.coreness.quantiles ++
      [v.triangles.min, v.triangles.max, v.triangles.mean, v.triangles.std] ++
      List.ofFn v.triangles.quantiles ++
      [v.localClustering.min, v.localClustering.max,
       v.localClustering.mean, v.localClustering.std] ++
      List.ofFn v.localClustering.quantiles := rfl

/-- Every `StaticFeatureVector` flattens to a list of length `36`. -/
theorem StaticFeatureVector.length_toList (v : StaticFeatureVector) :
    v.toList.length = 36 := by
  simp [StaticFeatureVector.toList_def]

/-- Computes the 36 static features of a `DynamicNetwork V E` from its underlying undirected
graph `G.undirectedGraph` using canonical `SimpleGraph` clustering and clique-count carriers. -/
noncomputable def DynamicNetwork.staticFeatures {V E : Type*} [Fintype V] [Nonempty V] [Fintype E]
    [DecidableEq V] (G : DynamicNetwork V E) : StaticFeatureVector where
  assortativity := assortativity G.undirectedGraph
  transitivity := G.undirectedGraph.globalClusteringCoeff
  degree := summarizeVertexValues
    (fun v : V ↦ (G.undirectedGraph.degree v : ℝ)) degreeQuantileLevels
  coreness := summarizeVertexValues
    (fun v : V ↦ (vertexCoreness G.undirectedGraph v : ℝ)) corenessQuantileLevels
  triangles := summarizeVertexValues
    (fun v : V ↦ (G.undirectedGraph.vertexCliqueCount 3 v : ℝ)) trianglesQuantileLevels
  localClustering := summarizeVertexValues
    (fun v : V ↦ G.undirectedGraph.vertexClusteringCoeff v) clusteringQuantileLevels

/-- Unfolding identity for `DynamicNetwork.staticFeatures`. -/
lemma DynamicNetwork.staticFeatures_def {V E : Type*} [Fintype V] [Nonempty V] [Fintype E]
    [DecidableEq V] (G : DynamicNetwork V E) :
    G.staticFeatures =
      { assortativity := assortativity G.undirectedGraph
        transitivity := G.undirectedGraph.globalClusteringCoeff
        degree := summarizeVertexValues
          (fun v : V ↦ (G.undirectedGraph.degree v : ℝ)) degreeQuantileLevels
        coreness := summarizeVertexValues
          (fun v : V ↦ (vertexCoreness G.undirectedGraph v : ℝ)) corenessQuantileLevels
        triangles := summarizeVertexValues
          (fun v : V ↦ (G.undirectedGraph.vertexCliqueCount 3 v : ℝ)) trianglesQuantileLevels
        localClustering := summarizeVertexValues
          (fun v : V ↦ G.undirectedGraph.vertexClusteringCoeff v) clusteringQuantileLevels } :=
  rfl

/-- The assortativity feature in `G.staticFeatures` always lies in `[-1, 1]`. -/
theorem DynamicNetwork.staticFeatures_assortativity_mem_Icc {V E : Type*} [Fintype V] [Nonempty V]
    [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) :
    G.staticFeatures.assortativity ∈ Set.Icc (-1) 1 :=
  assortativity_mem_Icc G.undirectedGraph

/-- The transitivity feature in `G.staticFeatures` always lies in `[0, 1]`. -/
theorem DynamicNetwork.staticFeatures_transitivity_mem_Icc {V E : Type*} [Fintype V] [Nonempty V]
    [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) :
    G.staticFeatures.transitivity ∈ Set.Icc 0 1 :=
  ⟨G.undirectedGraph.globalClusteringCoeff_nonneg,
    G.undirectedGraph.globalClusteringCoeff_le_one⟩

/-- All four standard-deviation features in `G.staticFeatures` are nonnegative. -/
theorem DynamicNetwork.staticFeatures_std_nonneg {V E : Type*} [Fintype V] [Nonempty V]
    [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) :
    0 ≤ G.staticFeatures.degree.std ∧
    0 ≤ G.staticFeatures.coreness.std ∧
    0 ≤ G.staticFeatures.triangles.std ∧
    0 ≤ G.staticFeatures.localClustering.std :=
  ⟨vertexStd_nonneg _, vertexStd_nonneg _, vertexStd_nonneg _, vertexStd_nonneg _⟩

/-- Every empirical quantile feature in `G.staticFeatures` lies between the corresponding vertex
minimum and maximum. -/
theorem DynamicNetwork.staticFeatures_quantiles_mem_Icc {V E : Type*} [Fintype V] [Nonempty V]
    [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) :
    (∀ i : Fin 5, G.staticFeatures.degree.quantiles i ∈
      Set.Icc G.staticFeatures.degree.min G.staticFeatures.degree.max) ∧
    (∀ i : Fin 3, G.staticFeatures.coreness.quantiles i ∈
      Set.Icc G.staticFeatures.coreness.min G.staticFeatures.coreness.max) ∧
    (∀ i : Fin 5, G.staticFeatures.triangles.quantiles i ∈
      Set.Icc G.staticFeatures.triangles.min G.staticFeatures.triangles.max) ∧
    (∀ i : Fin 5, G.staticFeatures.localClustering.quantiles i ∈
      Set.Icc G.staticFeatures.localClustering.min G.staticFeatures.localClustering.max) :=
  ⟨fun i ↦ vertexQuantile_mem_Icc _ (degreeQuantileLevels_mem_Ioo i),
   fun i ↦ vertexQuantile_mem_Icc _ (corenessQuantileLevels_mem_Ioo i),
   fun i ↦ vertexQuantile_mem_Icc _ (trianglesQuantileLevels_mem_Ioo i),
   fun i ↦ vertexQuantile_mem_Icc _ (clusteringQuantileLevels_mem_Ioo i)⟩

end VertexSummariesAndStaticFeatures

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witness (`sampleCitationNetwork`) -/

section Witness

/-- Edge sources for the 6-vertex, 7-edge citation network witness. -/
def sampleCitationSrc : Fin 7 → Fin 6 := ![1, 2, 2, 3, 4, 5, 5]

/-- Edge destinations for the 6-vertex, 7-edge citation network witness. -/
def sampleCitationDst : Fin 7 → Fin 6 := ![0, 0, 1, 0, 1, 2, 3]

/-- Every directed edge in the citation witness points from a newer vertex to a strictly older
vertex. -/
lemma sampleCitationDst_lt_src (e : Fin 7) :
    sampleCitationDst e < sampleCitationSrc e := by
  fin_cases e <;> decide

/-- Explicit 6-vertex, 7-edge growing citation network on `[0, 6]` with strictly increasing vertex
birth times `birthTime v = v + 1`, a seminal triangle `{0, 1, 2}`, and tail citations `3 → 0`,
`4 → 1`, `5 → 2`, `5 → 3`. -/
noncomputable def sampleCitationNetwork : DynamicNetwork (Fin 6) (Fin 7) where
  T := 6
  T_pos := by norm_num
  birthTime v := (v.1 : ℝ) + 1
  birthTime_nonneg v := by positivity
  birthTime_le v := by
    have hv : (v.1 : ℝ) ≤ 5 := Nat.cast_le.mpr (Nat.le_of_lt_succ v.isLt)
    linarith
  src := sampleCitationSrc
  dst := sampleCitationDst
  edgeTime e := ((sampleCitationSrc e).1 : ℝ) + 1
  edgeTime_pos e := by positivity
  edgeTime_le e := by
    have he : ((sampleCitationSrc e).1 : ℝ) ≤ 5 :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ (sampleCitationSrc e).isLt)
    linarith
  birthTime_src_le e := le_rfl
  birthTime_dst_le e := by
    have hlt : ((sampleCitationDst e).1 : ℝ) ≤ ((sampleCitationSrc e).1 : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_lt (sampleCitationDst_lt_src e))
    linarith

/-- Terminal observation time `T = 6` of `sampleCitationNetwork`. -/
@[simp]
lemma sampleCitationNetwork_T : sampleCitationNetwork.T = 6 := rfl

/-- Vertex arrival time `birthTime v = v + 1` in `sampleCitationNetwork`. -/
@[simp]
lemma sampleCitationNetwork_birthTime (v : Fin 6) :
    sampleCitationNetwork.birthTime v = (v.1 : ℝ) + 1 := rfl

/-- Edge-source map of `sampleCitationNetwork`. -/
@[simp]
lemma sampleCitationNetwork_src : sampleCitationNetwork.src = sampleCitationSrc := rfl

/-- Edge-destination map of `sampleCitationNetwork`. -/
@[simp]
lemma sampleCitationNetwork_dst : sampleCitationNetwork.dst = sampleCitationDst := rfl

/-- Edge-arrival time map of `sampleCitationNetwork`. -/
@[simp]
lemma sampleCitationNetwork_edgeTime (e : Fin 7) :
    sampleCitationNetwork.edgeTime e = ((sampleCitationSrc e).1 : ℝ) + 1 := rfl

/-- Computable companion simple graph on `Fin 6` matching `sampleCitationNetwork.undirectedGraph`.
-/
def sampleCitationGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ∃ e : Fin 7,
    (sampleCitationSrc e = u ∧ sampleCitationDst e = v) ∨
    (sampleCitationSrc e = v ∧ sampleCitationDst e = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ he.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `sampleCitationGraph`. -/
instance instDecidableRelSampleCitationGraphAdj : DecidableRel sampleCitationGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∃ e : Fin 7,
    (sampleCitationSrc e = u ∧ sampleCitationDst e = v) ∨
    (sampleCitationSrc e = v ∧ sampleCitationDst e = u)))

/-- `sampleCitationNetwork.undirectedGraph` coincides with the computable graph
`sampleCitationGraph`. -/
theorem sampleCitationNetwork_undirectedGraph_eq :
    sampleCitationNetwork.undirectedGraph = sampleCitationGraph := by
  ext u v
  rfl

private lemma vertexCoreness_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    vertexCoreness G₁ v = vertexCoreness G₂ v := by
  subst h; congr!

private lemma vertexCliqueCount_congr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂)
    (k : ℕ) (v : V) :
    G₁.vertexCliqueCount k v = G₂.vertexCliqueCount k v := by
  subst h; congr!

private lemma triangleCount_congr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.triangleCount = G₂.triangleCount := by
  subst h; congr!

private lemma vertexClusteringCoeff_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    G₁.vertexClusteringCoeff v = G₂.vertexClusteringCoeff v := by
  subst h; congr!

private lemma globalClusteringCoeff_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.globalClusteringCoeff = G₂.globalClusteringCoeff := by
  subst h; congr!

private lemma assortativity_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    assortativity G₁ = assortativity G₂ := by
  subst h; congr!

/-- Vertex arrival times in `sampleCitationNetwork` are strictly increasing. -/
theorem sampleCitationNetwork_birthTime_strictMono :
    StrictMono sampleCitationNetwork.birthTime := by
  intro u v huv
  simp only [sampleCitationNetwork_birthTime]
  exact add_lt_add_left (Nat.cast_lt.mpr huv) 1

private lemma sampleCitationGraph_deg_le_two_of_mem (w : Fin 6)
    (hw : w ∉ ({0, 1, 2} : Finset (Fin 6))) :
    sampleCitationGraph.degree w ≤ 2 := by
  fin_cases w
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · decide
  · decide
  · decide

private lemma sampleCitationGraph_triangle_deg (v : Fin 6) :
    (({0, 1, 2} : Finset (Fin 6)).filter (sampleCitationGraph.Adj v)).card ≤ 2 := by
  fin_cases v <;> decide

/-- In `sampleCitationNetwork.undirectedGraph`, vertices `0, 1, 2, 3, 5` belong to the `2`-core
while leaf `4` has degree `1` and therefore coreness `1`; the graph degeneracy is `2`. -/
theorem sampleCitationNetwork_coreness_and_degeneracy :
    vertexCoreness sampleCitationNetwork.undirectedGraph 0 = 2 ∧
    vertexCoreness sampleCitationNetwork.undirectedGraph 4 = 1 ∧
    sampleCitationNetwork.undirectedGraph.degeneracy = 2 := by
  rw [vertexCoreness_congr sampleCitationNetwork_undirectedGraph_eq 0,
    vertexCoreness_congr sampleCitationNetwork_undirectedGraph_eq 4,
    sampleCitationNetwork_undirectedGraph_eq]
  have h2core : IsKCore sampleCitationGraph 2 ({0, 1, 2, 3, 5} : Finset (Fin 6)) := by
    decide
  have hnot3 : ∀ v : Fin 6, v ∉ maxKCore sampleCitationGraph 3 := by
    intro v hv
    have hcore3 := isKCore_maxKCore sampleCitationGraph 3
    have hsub012 : maxKCore sampleCitationGraph 3 ⊆ ({0, 1, 2} : Finset (Fin 6)) := by
      intro w hw
      by_contra hnot
      have hw_deg : 3 ≤ sampleCitationGraph.degree w := (hcore3 w hw).trans
        (Finset.card_le_card fun z hz ↦
          (sampleCitationGraph.mem_neighborFinset w z).mpr (Finset.mem_filter.mp hz).2)
      have hw_le := sampleCitationGraph_deg_le_two_of_mem w hnot
      omega
    have hv_deg : 3 ≤ ((maxKCore sampleCitationGraph 3).filter
        (sampleCitationGraph.Adj v)).card := hcore3 v hv
    have hle : ((maxKCore sampleCitationGraph 3).filter
        (sampleCitationGraph.Adj v)).card ≤
        (({0, 1, 2} : Finset (Fin 6)).filter (sampleCitationGraph.Adj v)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub012)
    have htri := sampleCitationGraph_triangle_deg v
    omega
  have hmax3 : maxKCore sampleCitationGraph 3 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr hnot3
  have hcore0 : vertexCoreness sampleCitationGraph 0 = 2 := by
    refine le_antisymm ?_ ((le_vertexCoreness_iff sampleCitationGraph).mpr
      (h2core.subset_maxKCore (by decide)))
    by_contra! hlt
    exact hnot3 0 ((le_vertexCoreness_iff sampleCitationGraph).mp hlt)
  have h1core : IsKCore sampleCitationGraph 1 (Finset.univ : Finset (Fin 6)) := by decide
  have hcore4 : vertexCoreness sampleCitationGraph 4 = 1 := by
    refine le_antisymm ?_ ((le_vertexCoreness_iff sampleCitationGraph).mpr
      (h1core.subset_maxKCore (Finset.mem_univ 4)))
    exact (vertexCoreness_le_degree sampleCitationGraph 4).trans_eq (by decide)
  have hdeg2 : sampleCitationGraph.degeneracy = 2 := by
    refine le_antisymm ?_ (hcore0 ▸ vertexCoreness_le_degeneracy sampleCitationGraph 0)
    rw [sampleCitationGraph.degeneracy_le_iff_of_finite,
      ← maxKCore_eq_empty_iff_isSubgraphDegenerate]
    exact hmax3
  exact ⟨hcore0, hcore4, hdeg2⟩

/-- `sampleCitationNetwork.undirectedGraph` contains a unique triangle (`{0, 1, 2}`), has
nontrivial vertex clustering `1 / 3 ∈ (0, 1)` at vertex `0`, and has nontrivial global clustering
`3 / 11 ∈ (0, 1)`. -/
theorem sampleCitationNetwork_clustering_and_transitivity :
    sampleCitationNetwork.undirectedGraph.vertexCliqueCount 3 0 = 1 ∧
    sampleCitationNetwork.undirectedGraph.triangleCount = 1 ∧
    sampleCitationNetwork.undirectedGraph.vertexClusteringCoeff 0 = 1 / 3 ∧
    sampleCitationNetwork.undirectedGraph.vertexClusteringCoeff 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
    sampleCitationNetwork.undirectedGraph.globalClusteringCoeff = 3 / 11 ∧
    sampleCitationNetwork.undirectedGraph.globalClusteringCoeff ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [vertexCliqueCount_congr_eq sampleCitationNetwork_undirectedGraph_eq 3 0,
    triangleCount_congr_eq sampleCitationNetwork_undirectedGraph_eq,
    vertexClusteringCoeff_congr sampleCitationNetwork_undirectedGraph_eq 0,
    globalClusteringCoeff_congr sampleCitationNetwork_undirectedGraph_eq]
  have hvt0 : sampleCitationGraph.vertexCliqueCount 3 0 = 1 := by decide
  have hgt : sampleCitationGraph.triangleCount = 1 := by decide
  have hdeg0 : sampleCitationGraph.degree 0 = 3 := by decide
  have hlcc0 : sampleCitationGraph.vertexClusteringCoeff 0 = 1 / 3 := by
    rw [vertexClusteringCoeff_eq_div_choose_two, hvt0, hdeg0]
    norm_num
  have hct : (∑ v : Fin 6, ((sampleCitationGraph.degree v).choose 2 : ℝ)) = 11 := by
    exact_mod_cast (by decide : (∑ v : Fin 6, (sampleCitationGraph.degree v).choose 2) = 11)
  have htrans : sampleCitationGraph.globalClusteringCoeff = 3 / 11 := by
    rw [globalClusteringCoeff_eq_three_mul_triangleCount_div, hgt, hct]
    norm_num
  refine ⟨hvt0, hgt, hlcc0, ?_, htrans, ?_⟩
  · rw [hlcc0]; constructor <;> norm_num
  · rw [htrans]; constructor <;> norm_num

/-- `sampleCitationNetwork.undirectedGraph` is disassortative with exact Newman assortativity
`-2 / 19 ∈ (-1, 0)`. -/
theorem sampleCitationNetwork_assortativity :
    assortativity sampleCitationNetwork.undirectedGraph = -2 / 19 ∧
    assortativity sampleCitationNetwork.undirectedGraph ∈ Set.Ioo (-1 : ℝ) 0 ∧
    assortativity sampleCitationNetwork.undirectedGraph ≠ 0 := by
  rw [assortativity_congr sampleCitationNetwork_undirectedGraph_eq]
  have hadj01 : sampleCitationGraph.Adj 0 1 := by decide
  have _ : Nonempty sampleCitationGraph.Dart := ⟨⟨(0, 1), hadj01⟩⟩
  rw [assortativity_eq_sum_div]
  have hnum : (∑ d : sampleCitationGraph.Dart,
      ((Fintype.card sampleCitationGraph.Dart : ℝ) * (sampleCitationGraph.degree d.fst : ℝ) -
        ∑ d' : sampleCitationGraph.Dart, (sampleCitationGraph.degree d'.fst : ℝ)) *
      ((Fintype.card sampleCitationGraph.Dart : ℝ) * (sampleCitationGraph.degree d.snd : ℝ) -
        ∑ d' : sampleCitationGraph.Dart, (sampleCitationGraph.degree d'.fst : ℝ))) =
      (-112 : ℝ) := by
    exact_mod_cast (by decide :
      (∑ d : sampleCitationGraph.Dart,
        ((Fintype.card sampleCitationGraph.Dart : ℤ) * (sampleCitationGraph.degree d.fst : ℤ) -
          ∑ d' : sampleCitationGraph.Dart, (sampleCitationGraph.degree d'.fst : ℤ)) *
        ((Fintype.card sampleCitationGraph.Dart : ℤ) * (sampleCitationGraph.degree d.snd : ℤ) -
          ∑ d' : sampleCitationGraph.Dart, (sampleCitationGraph.degree d'.fst : ℤ))) = -112)
  have hden : (∑ d : sampleCitationGraph.Dart,
      ((Fintype.card sampleCitationGraph.Dart : ℝ) * (sampleCitationGraph.degree d.fst : ℝ) -
        ∑ d' : sampleCitationGraph.Dart, (sampleCitationGraph.degree d'.fst : ℝ)) ^ 2) =
      (1064 : ℝ) := by
    exact_mod_cast (by decide :
      (∑ d : sampleCitationGraph.Dart,
        ((Fintype.card sampleCitationGraph.Dart : ℤ) * (sampleCitationGraph.degree d.fst : ℤ) -
          ∑ d' : sampleCitationGraph.Dart, (sampleCitationGraph.degree d'.fst : ℤ)) ^ 2) = 1064)
  have hass : (-112 : ℝ) / 1064 = -2 / 19 := by norm_num
  rw [hnum, hden, hass]
  refine ⟨rfl, ⟨by norm_num, by norm_num⟩, by norm_num⟩

private lemma sampleCitationNetwork_inDegree_T (v : Fin 6) :
    sampleCitationNetwork.inDegreeAt sampleCitationNetwork.T v =
      (![3, 2, 1, 1, 0, 0] : Fin 6 → ℕ) v := by
  rw [sampleCitationNetwork.inDegreeAt_T_eq]
  simp only [sampleCitationNetwork_dst]
  fin_cases v <;> decide

private lemma sampleCitation_le_card (w : Fin 6) :
    ((Finset.univ.filter (fun u : Fin 6 ↦
      ((![3, 2, 1, 1, 0, 0] : Fin 6 → ℕ) u : ℝ) ≤
        ((![3, 2, 1, 1, 0, 0] : Fin 6 → ℕ) w : ℝ))).card : ℝ) =
    ((![6, 5, 4, 4, 2, 2] : Fin 6 → ℕ) w : ℝ) := by
  simp only [Nat.cast_le]
  exact_mod_cast (by fin_cases w <;> decide :
    (Finset.univ.filter (fun u : Fin 6 ↦
      (![3, 2, 1, 1, 0, 0] : Fin 6 → ℕ) u ≤ (![3, 2, 1, 1, 0, 0] : Fin 6 → ℕ) w)).card =
    (![6, 5, 4, 4, 2, 2] : Fin 6 → ℕ) w)

/-- All three tertile degree quantile groups (`r = 3`) of `sampleCitationNetwork` are nonempty:
`V_0 = {0, 1}`, `V_1 = {2, 3}`, and `V_2 = {4, 5}`. -/
theorem sampleCitationNetwork_degreeQuantileGroup_nonempty (j : Fin 3) :
    (sampleCitationNetwork.degreeQuantileGroup (by decide : 0 < 3) j).Nonempty := by
  have hcdf : ∀ w : Fin 6,
      sampleCitationNetwork.degreeCdf
        (sampleCitationNetwork.inDegreeAt sampleCitationNetwork.T w : ℝ) =
        (![1, 5 / 6, 2 / 3, 2 / 3, 1 / 3, 1 / 3] : Fin 6 → ℝ) w := by
    intro w
    rw [sampleCitationNetwork.degreeCdf_apply, Fintype.card_fin]
    simp_rw [sampleCitationNetwork_inDegree_T]
    rw [sampleCitation_le_card w]
    fin_cases w <;> norm_num
  fin_cases j
  · refine ⟨0, (sampleCitationNetwork.mem_degreeQuantileGroup_iff (by decide : 0 < 3) 0 0).mpr ?_⟩
    rw [hcdf 0]; norm_num
  · refine ⟨2, (sampleCitationNetwork.mem_degreeQuantileGroup_iff (by decide : 0 < 3) 1 2).mpr ?_⟩
    rw [hcdf 2]; norm_num
  · refine ⟨4, (sampleCitationNetwork.mem_degreeQuantileGroup_iff (by decide : 0 < 3) 2 4).mpr ?_⟩
    rw [hcdf 4]; norm_num

/-- Dynamic Feature Matrix properties of `sampleCitationNetwork` with 2 time cohorts and 3 degree
quantile groups: strictly positive total increment, unit-sum normalization, and vanishing of the
zero-in-degree column (`j = 2`). -/
theorem sampleCitationNetwork_dynamicFeatureMatrix_props (i : Fin 2) :
    0 < sampleCitationNetwork.totalDegreeIncrement (by decide : 0 < 3)
      (sampleCitationNetwork.timeCohortPartition (by decide : 0 < 2)) ∧
    ∑ i' : Fin 2, ∑ j' : Fin 3, sampleCitationNetwork.dynamicFeatureMatrix (by decide : 0 < 3)
      (sampleCitationNetwork.timeCohortPartition (by decide : 0 < 2)) i' j' = 1 ∧
    sampleCitationNetwork.dynamicFeatureMatrix (by decide : 0 < 3)
      (sampleCitationNetwork.timeCohortPartition (by decide : 0 < 2)) i 2 = 0 := by
  set P := sampleCitationNetwork.timeCohortPartition (by decide : 0 < 2)
  have hpos : 0 < sampleCitationNetwork.totalDegreeIncrement (by decide : 0 < 3) P :=
    sampleCitationNetwork.totalDegreeIncrement_pos_of_nonempty_edge
      (by decide : 0 < 2) (by decide : 0 < 3) P
  have hsum : ∑ i' : Fin 2, ∑ j' : Fin 3,
      sampleCitationNetwork.dynamicFeatureMatrix (by decide : 0 < 3) P i' j' = 1 :=
    sampleCitationNetwork.sum_dynamicFeatureMatrix_eq_one (by decide : 0 < 3) P hpos
  have hfrac : ((3 : ℕ) : ℝ)⁻¹ ≤
      ((Finset.univ.filter (fun v : Fin 6 ↦
        sampleCitationNetwork.inDegreeAt sampleCitationNetwork.T v = 0)).card : ℝ) /
        (Fintype.card (Fin 6) : ℝ) := by
    simp_rw [sampleCitationNetwork_inDegree_T]
    have hcard : (Finset.univ.filter (fun v : Fin 6 ↦
        (![3, 2, 1, 1, 0, 0] : Fin 6 → ℕ) v = 0)).card = 2 := by decide
    rw [hcard, Fintype.card_fin]
    norm_num
  have hcol := (sampleCitationNetwork.last_col_eq_zero_of_zero_inDegree_fraction
    (by decide : 0 < 3) P hfrac i).2
  exact ⟨hpos, hsum, hcol⟩

/-- The 36 static features of `sampleCitationNetwork` evaluate to assortativity `-2 / 19`,
transitivity `3 / 11`, maximum vertex triangle count `1`, and a 36-element feature vector. -/
theorem sampleCitationNetwork_staticFeatures_props :
    sampleCitationNetwork.staticFeatures.assortativity = -2 / 19 ∧
    sampleCitationNetwork.staticFeatures.transitivity = 3 / 11 ∧
    sampleCitationNetwork.staticFeatures.triangles.max = 1 ∧
    sampleCitationNetwork.staticFeatures.toList.length = 36 := by
  rw [DynamicNetwork.staticFeatures_def]
  have hmax : vertexMax
      (fun v : Fin 6 ↦ (sampleCitationNetwork.undirectedGraph.vertexCliqueCount 3 v : ℝ)) = 1 := by
    have hcongr : (fun v : Fin 6 ↦
        (sampleCitationNetwork.undirectedGraph.vertexCliqueCount 3 v : ℝ)) =
        fun v : Fin 6 ↦ (sampleCitationGraph.vertexCliqueCount 3 v : ℝ) := by
      ext v
      exact_mod_cast vertexCliqueCount_congr_eq sampleCitationNetwork_undirectedGraph_eq 3 v
    rw [hcongr, vertexMax_def]
    refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ ?_) ?_
    · exact_mod_cast (by fin_cases v <;> decide : sampleCitationGraph.vertexCliqueCount 3 v ≤ 1)
    · have h0 : (sampleCitationGraph.vertexCliqueCount 3 0 : ℝ) = 1 :=
        Nat.cast_eq_one.mpr (by decide)
      exact h0 ▸ Finset.le_sup'
        (fun v : Fin 6 ↦ (sampleCitationGraph.vertexCliqueCount 3 v : ℝ)) (Finset.mem_univ 0)
  exact ⟨sampleCitationNetwork_assortativity.1,
    sampleCitationNetwork_clustering_and_transitivity.2.2.2.2.1,
    hmax,
    StaticFeatureVector.length_toList _⟩

end Witness

end Papers.arxiv_2404_00793
