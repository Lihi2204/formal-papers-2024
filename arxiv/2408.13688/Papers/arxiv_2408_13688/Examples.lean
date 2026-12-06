module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Chou, "Finding the Center and
   Centroid of a Graph with Multiple Sources", arXiv:2408.13688,
   https://arxiv.org/abs/2408.13688. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2408_13688.MultiSourceAStar
public import Papers.arxiv_2408_13688.MultiSourceCentroid
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

/-!
# Worked Examples 1–3 and Intended-Domain Witnesses

This module formally verifies the three worked examples from Matthew Chou, *"Finding the Center
and Centroid of a Graph with Multiple Sources"* (`arXiv:2408.13688`), together with
center-vs.-centroid separation, asymmetric directed-graph, and real-weighted Euclidean witnesses:

* **Example 1 (`ex:example1`, `main.tex:271-342`)**: exhaustive multi-source Dijkstra (Algorithm 2)
  on the 8-vertex, 12-edge undirected positive-weight graph with sources `{1, 6}` explores all
  `8` vertices per source (`16` extractions total) and returns the unique center `Node 4` with
  maximum distance `4`.
* **Example 2 (`ex:example2`, `main.tex:397-423`)**: Algorithm 3 (and its immediate-stop variant)
  on the same graph terminates early with strictly fewer extractions while still returning the
  unique center `Node 4` with `minimax = 4`.
* **Example 3 (`ex:example3`, `main.tex:452-489, 492`)**: Algorithm 4 on the same graph explores
  `5/8` (`62.5%`) of vertices from `Node 1` and `6/8` (`75%`) from `Node 6` (`11/16 = 68.75%`
  total) and returns the optimal centroid `Node 4` with `minsum = 8`.
* **Section 2.1 cluster-weighting separation (`main.tex:132`)**: explicit undirected graph with
  disjoint `sourceCenter` and `sourceCentroid`.
* **Directed asymmetric witness**: joint non-vacuity witness on an asymmetric directed
  positive-weight graph (`main.tex:167`).
* **Real-weighted Euclidean witness (`main.tex:157, 167, 504`)**: explicit graph with irrational
  (`√2`) and rational (`5/2`) positive real edge weights in `ℝ` and an admissible, consistent
  Euclidean `maxSourceHeuristic`, instantiating `centerAlgo_optimal`,
  `centerStoppingAlgo_optimal`, `centroidAlgo_optimal`, and `astarCenterAlgo_optimal` on `W = ℝ`.

## Main definitions

* `Papers.arxiv_2408_13688.exampleGraph`, `Papers.arxiv_2408_13688.exampleSources`,
  `Papers.arxiv_2408_13688.exampleOrders`: the 8-vertex, 12-edge graph and source setup of
  Examples 1–3.
* `Papers.arxiv_2408_13688.clusterSeparationGraph`: undirected graph separating center from
  centroid (`main.tex:132`).
* `Papers.arxiv_2408_13688.directedWitnessGraph`: asymmetric directed positive-weight graph.
* `Papers.arxiv_2408_13688.realEuclideanGraph`, `Papers.arxiv_2408_13688.realEuclideanEst`,
  `Papers.arxiv_2408_13688.realEuclideanH`: positive real-weighted Euclidean A* witness (`W = ℝ`).

## Main results

* `Papers.arxiv_2408_13688.exampleGraph_radius_and_center`: `sourceRadius = 4` and unique
  `sourceCenter = {4}`.
* `Papers.arxiv_2408_13688.example1_center_exhaustive`: formal verification of Example 1.
* `Papers.arxiv_2408_13688.example2_center_early_stopping`: formal verification of Example 2.
* `Papers.arxiv_2408_13688.example3_centroid_early_stopping`: formal verification of Example 3.
* `Papers.arxiv_2408_13688.center_ne_centroid_cluster`: disjoint center and centroid witness.
* `Papers.arxiv_2408_13688.directed_multiSource_witness`: joint non-vacuity on an asymmetric
  directed positive-weight graph.
* `Papers.arxiv_2408_13688.real_euclidean_multiSource_witness`: joint non-vacuity and optimality
  over `ℝ` with irrational/fractional weights and Euclidean A* heuristic.
-/

public section

namespace Papers.arxiv_2408_13688

/-! ### The 8-Vertex, 12-Edge Graph of Examples 1, 2, and 3 -/

/-- The 8-vertex, 12-edge undirected positive-weight graph used throughout Examples 1, 2, and 3
(`main.tex:267-342, 393-423, 452-489`). Undirected edges:
`{0,1}:3, {0,2}:5, {0,4}:1, {1,3}:7, {1,5}:4, {2,3}:2, {2,6}:6, {3,7}:3, {4,5}:8, {4,6}:4,
{5,7}:2, {6,7}:5`. -/
@[expose] def exampleGraph : WeightedDigraph 8 ℕ where
  weight u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 => some 3
    | 0, 2 | 2, 0 => some 5
    | 0, 4 | 4, 0 => some 1
    | 1, 3 | 3, 1 => some 7
    | 1, 5 | 5, 1 => some 4
    | 2, 3 | 3, 2 => some 2
    | 2, 6 | 6, 2 => some 6
    | 3, 7 | 7, 3 => some 3
    | 4, 5 | 5, 4 => some 8
    | 4, 6 | 6, 4 => some 4
    | 5, 7 | 7, 5 => some 2
    | 6, 7 | 7, 6 => some 5
    | _, _ => none

/-- The two sources `Node 1` (PQ 0) and `Node 6` (PQ 1) of Examples 1–3. -/
@[expose] def exampleSources : Fin 2 → Fin 8
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 6

/-- The priority-queue tie-breaking vertex orders reproducing the exact extraction sequences of
Examples 1–3 (`main.tex:278-338`). -/
@[expose] def exampleOrders : Fin 2 → List (Fin 8)
  | ⟨0, _⟩ => [1, 0, 5, 4, 7, 3, 2, 6]
  | ⟨1, _⟩ => [6, 4, 7, 0, 2, 5, 3, 1]

theorem exampleGraph_isSymmetric : exampleGraph.IsSymmetric := by
  rw [WeightedDigraph.isSymmetric_iff]
  have h : ∀ u v : Fin 8, decide (exampleGraph.weight u v = exampleGraph.weight v u) = true := by
    decide
  intro u v
  exact of_decide_eq_true (h u v)

theorem exampleGraph_hasPosWeights : exampleGraph.HasPosWeights := by
  rw [WeightedDigraph.hasPosWeights_iff]
  have h : ∀ u v : Fin 8, (match exampleGraph.weight u v with
      | none => true
      | some c => decide (0 < c)) = true := by
    decide
  intro u v c he
  have huv := h u v
  rw [he] at huv
  exact of_decide_eq_true huv

/-- `exampleGraph` has exactly `12` undirected edges (`main.tex:267`). -/
theorem exampleGraph_undirected_edge_count :
    (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
      p.1.val < p.2.val ∧ (exampleGraph.weight p.1 p.2).isSome).card = 12 := by
  decide

theorem exampleSources_injective : Function.Injective exampleSources := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [exampleSources] at hab ⊢

theorem exampleOrders_complete (i : Fin 2) (v : Fin 8) : v ∈ exampleOrders i := by
  fin_cases i <;> fin_cases v <;> decide

/-- Exact shortest-path distances from `Node 1` and `Node 6` in `exampleGraph`. -/
theorem exampleGraph_exact_dists :
    (exampleGraph.dist 1 0 = 3 ∧ exampleGraph.dist 1 1 = 0 ∧ exampleGraph.dist 1 2 = 8 ∧
      exampleGraph.dist 1 3 = 7 ∧ exampleGraph.dist 1 4 = 4 ∧ exampleGraph.dist 1 5 = 4 ∧
      exampleGraph.dist 1 6 = 8 ∧ exampleGraph.dist 1 7 = 6) ∧
    (exampleGraph.dist 6 0 = 5 ∧ exampleGraph.dist 6 1 = 8 ∧ exampleGraph.dist 6 2 = 6 ∧
      exampleGraph.dist 6 3 = 8 ∧ exampleGraph.dist 6 4 = 4 ∧ exampleGraph.dist 6 5 = 7 ∧
      exampleGraph.dist 6 6 = 0 ∧ exampleGraph.dist 6 7 = 5) := by
  have h0 : ∀ v : Fin 8,
      toENat (((centerAlgo exampleGraph exampleSources exampleOrders).runs 0).distEst v) =
        exampleGraph.dist 1 v :=
    fun v ↦ centerAlgo_distEst_eq exampleGraph (WeightedDigraph.hasNonnegWeights_nat _)
      exampleSources exampleOrders_complete 0 v
  have h1 : ∀ v : Fin 8,
      toENat (((centerAlgo exampleGraph exampleSources exampleOrders).runs 1).distEst v) =
        exampleGraph.dist 6 v :=
    fun v ↦ centerAlgo_distEst_eq exampleGraph (WeightedDigraph.hasNonnegWeights_nat _)
      exampleSources exampleOrders_complete 1 v
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    first | rw [← h0] | rw [← h1]
    decide

/-- On `exampleGraph` with sources `{1, 6}`, the `S`-source radius is `4` and `Node 4` is the
unique `S`-source center (`main.tex:344`). -/
theorem exampleGraph_radius_and_center :
    let S := Finset.univ.image exampleSources
    exampleGraph.sourceRadius S = 4 ∧ exampleGraph.sourceCenter S = {4} := by
  have hopt := centerAlgo_optimal exampleGraph (WeightedDigraph.hasNonnegWeights_nat _)
    exampleSources exampleOrders_complete
  have hmm : (centerAlgo exampleGraph exampleSources exampleOrders).minimax = some 4 := by decide
  have hrad : exampleGraph.sourceRadius (Finset.univ.image exampleSources) = 4 := by
    rw [← hopt.2.1, hmm]; rfl
  refine ⟨hrad, ?_⟩
  ext v
  rw [WeightedDigraph.mem_sourceCenter_iff, Set.mem_singleton_iff, hrad,
    ← WeightedDigraph.indexedEccent_eq_sourceEccent]
  have hecc : exampleGraph.indexedEccent exampleSources v =
      toENat (optFinSup fun i ↦
        ((centerAlgo exampleGraph exampleSources exampleOrders).runs i).distEst v) := by
    rw [toENat_optFinSup]
    exact (WeightedDigraph.sup_eq_indexedEccent exampleGraph exampleSources
      (fun i ↦ centerAlgo_distEst_eq exampleGraph (WeightedDigraph.hasNonnegWeights_nat _)
        exampleSources exampleOrders_complete i v)).symm
  rw [hecc]
  fin_cases v <;> decide

/-- On `exampleGraph` with sources `{1, 6}`, the minimum `S`-source distance sum is `8` and
`Node 4` is an optimal `S`-source centroid (`main.tex:492`). -/
theorem exampleGraph_minDistSum_and_centroid :
    let S := Finset.univ.image exampleSources
    exampleGraph.minSourceDistSum S = 8 ∧
      (4 : Fin 8) ∈ exampleGraph.sourceCentroid S := by
  have hopt := centroidAlgo_optimal exampleGraph (WeightedDigraph.hasNonnegWeights_nat _)
    exampleSources_injective exampleOrders_complete
  have hms : (centroidAlgo exampleGraph exampleSources exampleOrders).minsum = some 8 := by decide
  have hbest : (centroidAlgo exampleGraph exampleSources exampleOrders).best = some 4 := by decide
  have hmin : exampleGraph.minSourceDistSum (Finset.univ.image exampleSources) = 8 := by
    rw [← hopt.2.1, hms]; rfl
  exact ⟨hmin, (hopt.2.2.2 4 hbest).1⟩

/-! ### Formal Verification of Examples 1, 2, and 3 -/

/-- **Example 1 (`ex:example1`, `main.tex:271-342`)**:
Algorithm 2 (`centerAlgo`) on `exampleGraph` with sources `{1, 6}` explores all `8` vertices from
each source (`16` extractions total) and returns `Node 4` with `minimax = 4`. -/
theorem example1_center_exhaustive :
    let res := centerAlgo exampleGraph exampleSources exampleOrders
    res.best = some 4 ∧ res.minimax = some 4 ∧
      (res.runs 0).extractions = 8 ∧ (res.runs 1).extractions = 8 ∧
      res.totalExtractions = 16 := by
  decide

/-- **Example 2 (`ex:example2`, `main.tex:397-423, 426`)**:
Algorithm 3 (`centerStoppingAlgo`) and its immediate-stop variant (`centerStoppingFastAlgo`) on
`exampleGraph` with sources `{1, 6}` both return the optimal center `Node 4` with `minimax = 4`
while exploring strictly fewer vertices than Example 1 (`9 < 16` under literal Algorithm 3,
`7 < 16` under immediate-stop — `4` relaxed from Node 1 and `3` from Node 6). Moreover, even
under the default tie-breaking order `List.finRange 8`, Algorithm 3 still returns `Node 4` with
`minimax = 4` and strictly fewer than `16` extractions. -/
theorem example2_center_early_stopping :
    let res := centerStoppingAlgo exampleGraph exampleSources exampleOrders
    let resFast := centerStoppingFastAlgo exampleGraph exampleSources exampleOrders
    let resDefault := centerStoppingAlgo exampleGraph exampleSources
    res.best = some 4 ∧ res.minimax = some 4 ∧
      (res.runs 0).extractions = 5 ∧ (res.runs 1).extractions = 4 ∧
      res.totalExtractions = 9 ∧
      res.totalExtractions <
        (centerAlgo exampleGraph exampleSources exampleOrders).totalExtractions ∧
      resFast.best = some 4 ∧ resFast.minimax = some 4 ∧
      (resFast.runs 0).extractions = 4 ∧ (resFast.runs 1).extractions = 3 ∧
      resFast.totalExtractions = 7 ∧
      resDefault.best = some 4 ∧ resDefault.minimax = some 4 ∧
      resDefault.totalExtractions < 16 := by
  decide

/-- **Example 3 (`ex:example3`, `main.tex:452-489, 492`)**:
Algorithm 4 (`centroidStoppingAlgo`) on `exampleGraph` with sources `{1, 6}` returns the optimal
centroid `Node 4` with `minsum = 8`, exploring `5/8` (`62.5%`) of vertices from `Node 1` and
`6/8` (`75%`) of vertices from `Node 6` (`11/16 = 68.75%` total, matching `main.tex:492`). -/
theorem example3_centroid_early_stopping :
    let res := centroidStoppingAlgo exampleGraph exampleSources exampleOrders
    res.best = some 4 ∧ res.minsum = some 8 ∧
      (res.runs 0).extractions = 5 ∧ (res.runs 1).extractions = 6 ∧
      res.totalExtractions = 11 ∧
      res.totalExtractions <
        (centroidAlgo exampleGraph exampleSources exampleOrders).totalExtractions := by
  decide

/-! ### Section 2.1 Cluster-Weighting Separation & Directed-Graph Joint Witness -/

/-- A 4-vertex undirected positive-weight path `0 —(1)— 1 —(2)— 2 —(2)— 3` with three sources
`{0, 1, 3}` (two clustered at `{0, 1}` and one distant at `3`), illustrating Section 2.1's
observation (`main.tex:132`) that the center equalizes maximum distances while the centroid
favors clusters of sources. -/
@[expose] def clusterSeparationGraph : WeightedDigraph 4 ℕ where
  weight u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 => some 1
    | 1, 2 | 2, 1 => some 2
    | 2, 3 | 3, 2 => some 2
    | _, _ => none

/-- Sources `(0, 1, 3)` for `clusterSeparationGraph`. -/
@[expose] def clusterSeparationSources : Fin 3 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3

theorem clusterSeparationSources_injective : Function.Injective clusterSeparationSources := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [clusterSeparationSources] at hab ⊢

/-- **Center vs. Centroid separation (`main.tex:132`)**: on `clusterSeparationGraph` with
sources `{0, 1, 3}`, the unique center is vertex `2` (eccentricity `3`) while the unique
centroid is vertex `1` (distance sum `5`), so `sourceCenter` and `sourceCentroid` are disjoint. -/
theorem center_ne_centroid_cluster :
    let S := Finset.univ.image clusterSeparationSources
    clusterSeparationGraph.IsSymmetric ∧
      clusterSeparationGraph.HasPosWeights ∧
      clusterSeparationGraph.sourceCenter S = {2} ∧
      clusterSeparationGraph.sourceCentroid S = {1} ∧
      Disjoint (clusterSeparationGraph.sourceCenter S)
        (clusterSeparationGraph.sourceCentroid S) := by
  have hord : ∀ (i : Fin 3) (v : Fin 4), v ∈ List.finRange 4 := fun _ v ↦ List.mem_finRange v
  have hsym : clusterSeparationGraph.IsSymmetric := by
    rw [WeightedDigraph.isSymmetric_iff]
    have h : ∀ u v : Fin 4,
        decide (clusterSeparationGraph.weight u v = clusterSeparationGraph.weight v u) = true := by
      decide
    intro u v; exact of_decide_eq_true (h u v)
  have hpos : clusterSeparationGraph.HasPosWeights := by
    rw [WeightedDigraph.hasPosWeights_iff]
    have h : ∀ u v : Fin 4, (match clusterSeparationGraph.weight u v with
        | none => true | some c => decide (0 < c)) = true := by
      decide
    intro u v c he
    have huv := h u v; rw [he] at huv; exact of_decide_eq_true huv
  have hoptC := centerAlgo_optimal clusterSeparationGraph (WeightedDigraph.hasNonnegWeights_nat _)
    clusterSeparationSources hord
  have hoptM := centroidAlgo_optimal clusterSeparationGraph (WeightedDigraph.hasNonnegWeights_nat _)
    clusterSeparationSources_injective hord
  have hrad : clusterSeparationGraph.sourceRadius
      (Finset.univ.image clusterSeparationSources) = 3 := by
    have hmm : (centerAlgo clusterSeparationGraph clusterSeparationSources).minimax = some 3 := by
      decide
    rw [← hoptC.2.1, hmm]; rfl
  have hmin : clusterSeparationGraph.minSourceDistSum
      (Finset.univ.image clusterSeparationSources) = 5 := by
    have hms : (centroidAlgo clusterSeparationGraph clusterSeparationSources).minsum = some 5 := by
      decide
    rw [← hoptM.2.1, hms]; rfl
  have hcenter : clusterSeparationGraph.sourceCenter
      (Finset.univ.image clusterSeparationSources) = {2} := by
    ext v
    rw [WeightedDigraph.mem_sourceCenter_iff, Set.mem_singleton_iff, hrad,
      ← WeightedDigraph.indexedEccent_eq_sourceEccent]
    have hecc : clusterSeparationGraph.indexedEccent clusterSeparationSources v =
        toENat (optFinSup fun i ↦
          ((centerAlgo clusterSeparationGraph clusterSeparationSources).runs i).distEst v) := by
      rw [toENat_optFinSup]
      exact (WeightedDigraph.sup_eq_indexedEccent clusterSeparationGraph clusterSeparationSources
        (fun i ↦ centerAlgo_distEst_eq clusterSeparationGraph
          (WeightedDigraph.hasNonnegWeights_nat _) clusterSeparationSources hord i v)).symm
    rw [hecc]
    fin_cases v <;> decide
  have hcentroid : clusterSeparationGraph.sourceCentroid
      (Finset.univ.image clusterSeparationSources) = {1} := by
    ext v
    rw [WeightedDigraph.mem_sourceCentroid_iff, Set.mem_singleton_iff, hmin,
      ← clusterSeparationGraph.indexedDistSum_eq_sourceDistSum clusterSeparationSources_injective]
    have hsum : clusterSeparationGraph.indexedDistSum clusterSeparationSources v =
        toENat (optFinSum fun i ↦
          ((centerAlgo clusterSeparationGraph clusterSeparationSources).runs i).distEst v) := by
      rw [toENat_optFinSum]
      exact (WeightedDigraph.sum_eq_indexedDistSum clusterSeparationGraph clusterSeparationSources
        (fun i ↦ centerAlgo_distEst_eq clusterSeparationGraph
          (WeightedDigraph.hasNonnegWeights_nat _) clusterSeparationSources hord i v)).symm
    rw [hsum]
    fin_cases v <;> decide
  refine ⟨hsym, hpos, hcenter, hcentroid, ?_⟩
  rw [hcenter, hcentroid]
  simp

/-- A 6-vertex asymmetric directed positive-weight graph witnessing joint non-vacuity of all
headline directed-graph theorems (`main.tex:167`): sources `0` and `1`, directed edges
`0 → 2 (2), 1 → 2 (3), 0 → 3 (5), 1 → 3 (1), 2 → 4 (4), 3 → 4 (1), 4 → 0 (9), 4 → 5 (10)`. -/
@[expose] def directedWitnessGraph : WeightedDigraph 6 ℕ where
  weight u v :=
    match u.val, v.val with
    | 0, 2 => some 2
    | 1, 2 => some 3
    | 0, 3 => some 5
    | 1, 3 => some 1
    | 2, 4 => some 4
    | 3, 4 => some 1
    | 4, 0 => some 9
    | 4, 5 => some 10
    | _, _ => none

/-- Sources `(0, 1)` for `directedWitnessGraph`. -/
@[expose] def directedWitnessSources : Fin 2 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

theorem directedWitnessSources_injective : Function.Injective directedWitnessSources := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [directedWitnessSources] at hab ⊢

/-- **Joint non-vacuity witness on an asymmetric directed positive-weight graph**:
verifies simultaneously that `directedWitnessGraph` is genuinely directed (`¬ IsSymmetric`),
has strictly positive weights (`HasPosWeights`), has distinct sources, and that Algorithm 2,
Algorithm 3, exhaustive A*, and exhaustive Centroid all find the exact optimal center (`Node 2`,
eccentricity `3`) and centroid (`Node 2`, sum `5`), with Algorithm 3 exploring strictly fewer
vertices than Algorithm 2 (`9 < 11`). -/
theorem directed_multiSource_witness :
    let S := Finset.univ.image directedWitnessSources
    ¬ directedWitnessGraph.IsSymmetric ∧
      directedWitnessGraph.HasPosWeights ∧
      directedWitnessGraph.sourceRadius S = 3 ∧
      (2 : Fin 6) ∈ directedWitnessGraph.sourceCenter S ∧
      directedWitnessGraph.minSourceDistSum S = 5 ∧
      (2 : Fin 6) ∈ directedWitnessGraph.sourceCentroid S ∧
      (centerStoppingAlgo directedWitnessGraph directedWitnessSources).best = some 2 ∧
      (centerStoppingAlgo directedWitnessGraph directedWitnessSources).totalExtractions <
        (centerAlgo directedWitnessGraph directedWitnessSources).totalExtractions := by
  have hord : ∀ (i : Fin 2) (v : Fin 6), v ∈ List.finRange 6 := fun _ v ↦ List.mem_finRange v
  have hnsym : ¬ directedWitnessGraph.IsSymmetric := by
    rw [WeightedDigraph.isSymmetric_iff]
    intro h
    have h02 := h 0 2
    simp [directedWitnessGraph] at h02
  have hpos : directedWitnessGraph.HasPosWeights := by
    rw [WeightedDigraph.hasPosWeights_iff]
    have h : ∀ u v : Fin 6, (match directedWitnessGraph.weight u v with
        | none => true | some c => decide (0 < c)) = true := by
      decide
    intro u v c he
    have huv := h u v; rw [he] at huv; exact of_decide_eq_true huv
  have hoptC := centerStoppingAlgo_optimal directedWitnessGraph
    (WeightedDigraph.hasNonnegWeights_nat _) directedWitnessSources hord
  have hoptM := centroidAlgo_optimal directedWitnessGraph
    (WeightedDigraph.hasNonnegWeights_nat _) directedWitnessSources_injective hord
  have hstop_best :
      (centerStoppingAlgo directedWitnessGraph directedWitnessSources).best = some 2 := by
    decide
  have hstop_mm :
      (centerStoppingAlgo directedWitnessGraph directedWitnessSources).minimax = some 3 := by
    decide
  have hcent_best :
      (centroidAlgo directedWitnessGraph directedWitnessSources).best = some 2 := by
    decide
  have hcent_ms :
      (centroidAlgo directedWitnessGraph directedWitnessSources).minsum = some 5 := by
    decide
  have hrad : directedWitnessGraph.sourceRadius (Finset.univ.image directedWitnessSources) = 3 := by
    rw [← hoptC.2.1, hstop_mm]; rfl
  have hmin : directedWitnessGraph.minSourceDistSum
      (Finset.univ.image directedWitnessSources) = 5 := by
    rw [← hoptM.2.1, hcent_ms]; rfl
  have hsave :
      (centerStoppingAlgo directedWitnessGraph directedWitnessSources).totalExtractions <
        (centerAlgo directedWitnessGraph directedWitnessSources).totalExtractions := by
    decide
  exact ⟨hnsym, hpos, hrad, (hoptC.2.2.2 2 hstop_best).1, hmin,
    (hoptM.2.2.2 2 hcent_best).1, hstop_best, hsave⟩

/-! ### Continuous Real-Weighted and Euclidean A* Witness (`W = ℝ`) -/

/-- Planar Euclidean coordinates `(0, 0), (1, 1), (2, 0)` for `realEuclideanGraph`. -/
@[expose] def euclidPt : Fin 3 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 1)
  | ⟨2, _⟩ => (2, 0)

/-- Planar Euclidean distance in `ℝ²` (`main.tex:157`). -/
@[expose] noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- A 3-vertex undirected positive real-weighted graph (`W = ℝ`) with irrational (`√2`) and
non-integer rational (`5/2`) weights: `{0,1} : √2`, `{1,2} : √2`, `{0,2} : 5/2`
(`main.tex:167`). -/
@[expose] noncomputable def realEuclideanGraph : WeightedDigraph 3 ℝ where
  weight u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 => some (Real.sqrt 2)
    | 1, 2 | 2, 1 => some (Real.sqrt 2)
    | 0, 2 | 2, 0 => some (5 / 2)
    | _, _ => none

/-- Sources `(0, 2)` for `realEuclideanGraph`. -/
@[expose] def realEuclideanSources : Fin 2 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2

/-- Pairwise Euclidean lower-bound distance estimate `est(v, s)` on `realEuclideanGraph`. -/
@[expose] noncomputable def realEuclideanEst (v s : Fin 3) : ℝ :=
  euclidDist (euclidPt v) (euclidPt s)

/-- Max-source Euclidean heuristic `h(v) = max_{s ∈ {0, 2}} ‖x_v - x_s‖₂` (Eq. (4),
`main.tex:157, 504`). -/
noncomputable def realEuclideanH : Fin 3 → ℝ :=
  maxSourceHeuristic realEuclideanEst (Finset.univ.image realEuclideanSources)

private theorem euclidDist_self (p : ℝ × ℝ) : euclidDist p p = 0 := by
  simp [euclidDist]

private theorem euclidDist_comm (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  simp only [euclidDist]
  ring_nf

private theorem euclidDist_triangle (p q r : ℝ × ℝ) :
    euclidDist p r ≤ euclidDist p q + euclidDist q r := by
  have h : ∀ a b : ℝ × ℝ, euclidDist a b = dist (⟨a.1, a.2⟩ : ℂ) ⟨b.1, b.2⟩ := by
    intro a b
    rw [euclidDist, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring_nf
  rw [h p r, h p q, h q r]
  exact dist_triangle _ _ _

private theorem euclidDist_pt_le_weight {u v : Fin 3} {c : ℝ}
    (h : realEuclideanGraph.weight u v = some c) :
    euclidDist (euclidPt u) (euclidPt v) ≤ c := by
  fin_cases u <;> fin_cases v <;> dsimp only [realEuclideanGraph] at h
  all_goals cases h
  all_goals
    simp only [euclidDist, euclidPt]
    solve
    | (apply le_of_eq; congr 1; norm_num)
    | (rw [Real.sqrt_le_left (by norm_num)]; norm_num)

private theorem euclidDist_le_walkWeight (s : Fin 3) :
    ∀ l : List (Fin 3),
      (euclidDist (euclidPt s) (euclidPt (l.getLastD s)) : WithTop ℝ) ≤
        realEuclideanGraph.walkWeight s l
  | [] => by simp [euclidDist_self]
  | v :: l => by
    rw [WeightedDigraph.walkWeight_cons]
    cases he : realEuclideanGraph.weight s v with
    | none => simp
    | some c =>
      have h1 : (euclidDist (euclidPt s) (euclidPt v) : WithTop ℝ) ≤ (c : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (euclidDist_pt_le_weight he)
      have h2 := euclidDist_le_walkWeight v l
      have htri : (euclidDist (euclidPt s) (euclidPt ((v :: l).getLastD s)) : WithTop ℝ) ≤
          (euclidDist (euclidPt s) (euclidPt v) : WithTop ℝ) +
            (euclidDist (euclidPt v) (euclidPt (l.getLastD v)) : WithTop ℝ) := by
        simpa only [List.getLastD_cons, ← WithTop.coe_add] using
          WithTop.coe_le_coe.mpr (euclidDist_triangle (euclidPt s) (euclidPt v)
            (euclidPt (l.getLastD v)))
      exact htri.trans (add_le_add h1 h2)

theorem realEuclideanGraph_isSymmetric : realEuclideanGraph.IsSymmetric := by
  rw [WeightedDigraph.isSymmetric_iff]
  intro u v
  fin_cases u <;> fin_cases v <;> rfl

theorem realEuclideanGraph_hasPosWeights : realEuclideanGraph.HasPosWeights := by
  rw [WeightedDigraph.hasPosWeights_iff]
  intro u v c h
  fin_cases u <;> fin_cases v <;> dsimp only [realEuclideanGraph] at h
  all_goals cases h
  all_goals first | exact Real.sqrt_pos.mpr (by norm_num) | norm_num

theorem realEuclideanSources_injective : Function.Injective realEuclideanSources := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [realEuclideanSources] at hab ⊢

theorem realEuclideanEst_admissible :
    IsAdmissibleEst realEuclideanGraph (Finset.univ.image realEuclideanSources)
      realEuclideanEst := by
  rw [isAdmissibleEst_iff]
  intro v s _
  by_cases hfin : realEuclideanGraph.dist s v = ⊤
  · simp [hfin]
  · obtain ⟨l, _, hl, hwl⟩ := realEuclideanGraph.exists_walk_eq_dist hfin
    rw [← hwl, ← hl, realEuclideanEst, euclidDist_comm]
    exact euclidDist_le_walkWeight s l

theorem realEuclideanH_consistent :
    IsConsistentHeuristic realEuclideanGraph realEuclideanH := by
  refine maxSourceHeuristic_consistent realEuclideanGraph_hasPosWeights.hasNonnegWeights
    fun u v c he s _ ↦ ?_
  exact (euclidDist_triangle (euclidPt u) (euclidPt v) (euclidPt s)).trans
    (add_le_add_left (euclidDist_pt_le_weight he) _)

private theorem realEuclideanGraph_dist_0_2_ge :
    ∀ l : List (Fin 3), l.getLastD 0 = 2 →
      ((5 / 2 : ℝ) : WithTop ℝ) ≤ realEuclideanGraph.walkWeight 0 l
  | [], hl => by simp at hl
  | v :: l, hl => by
    rw [List.getLastD_cons] at hl
    rw [WeightedDigraph.walkWeight_cons]
    have hnn := realEuclideanGraph_hasPosWeights.hasNonnegWeights
    fin_cases v <;> dsimp only at hl
    · simp [realEuclideanGraph]
    · have h01 : realEuclideanGraph.weight 0 1 = some (Real.sqrt 2) := by
        simp [realEuclideanGraph]
      have h12 : (Real.sqrt 2 : WithTop ℝ) ≤ realEuclideanGraph.walkWeight 1 l := by
        have h := euclidDist_le_walkWeight 1 l
        change l.getLastD 1 = 2 at hl
        rw [hl] at h
        have hd : euclidDist (euclidPt 1) (euclidPt 2) = Real.sqrt 2 := by
          simp [euclidDist, euclidPt]; norm_num
        rwa [hd] at h
      have h52 : (5 / 2 : ℝ) ≤ Real.sqrt 2 + Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      calc
        ((5 / 2 : ℝ) : WithTop ℝ) ≤ ((Real.sqrt 2 + Real.sqrt 2 : ℝ) : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr h52
        _ = (Real.sqrt 2 : WithTop ℝ) + (Real.sqrt 2 : WithTop ℝ) := WithTop.coe_add _ _
        _ ≤ toWithTop (realEuclideanGraph.weight 0 1) + realEuclideanGraph.walkWeight 1 l :=
          add_le_add (by simp [h01]) h12
    · have h02 : realEuclideanGraph.weight 0 2 = some (5 / 2) := by
        simp [realEuclideanGraph]
      have h2nn : 0 ≤ realEuclideanGraph.walkWeight 2 l :=
        (realEuclideanGraph.dist_nonneg hnn 2 (l.getLastD 2)).trans
          (realEuclideanGraph.dist_le_walkWeight hnn rfl)
      have hadd := add_le_add
        (le_of_eq (by simp [h02] : ((5 / 2 : ℝ) : WithTop ℝ) =
          toWithTop (realEuclideanGraph.weight 0 2))) h2nn
      simpa using hadd

/-- **Joint real-weighted Euclidean witness (`main.tex:157, 167, 504`)**:
Verifies over `W = ℝ` with irrational (`√2`) and rational (`5/2`) positive weights and the
Euclidean `maxSourceHeuristic` (`realEuclideanH`) that:
1. `realEuclideanEst` is admissible and `realEuclideanH` is consistent.
2. `sourceRadius S = √2` with unique center `1` (`sourceCenter S = {1}`).
3. `minSourceDistSum S = 5/2` with centroid `{0, 2}` (`sourceCentroid S = {0, 2}`).
4. `centerAlgo_optimal`, `centerStoppingAlgo_optimal`, `centroidAlgo_optimal`, and
   `astarCenterAlgo_optimal` all apply and return optimal solutions in `ℝ`. -/
theorem real_euclidean_multiSource_witness :
    let S := Finset.univ.image realEuclideanSources
    realEuclideanGraph.IsSymmetric ∧
      realEuclideanGraph.HasPosWeights ∧
      IsAdmissibleEst realEuclideanGraph S realEuclideanEst ∧
      IsConsistentHeuristic realEuclideanGraph realEuclideanH ∧
      realEuclideanGraph.sourceRadius S = (Real.sqrt 2 : WithTop ℝ) ∧
      realEuclideanGraph.sourceCenter S = {1} ∧
      realEuclideanGraph.minSourceDistSum S = ((5 / 2 : ℝ) : WithTop ℝ) ∧
      realEuclideanGraph.sourceCentroid S = {0, 2} ∧
      (toWithTop (centerAlgo realEuclideanGraph realEuclideanSources).minimax =
        realEuclideanGraph.sourceRadius S) ∧
      (toWithTop (centerStoppingAlgo realEuclideanGraph realEuclideanSources).minimax =
        realEuclideanGraph.sourceRadius S) ∧
      (toWithTop (centroidAlgo realEuclideanGraph realEuclideanSources).minsum =
        realEuclideanGraph.minSourceDistSum S) ∧
      (toWithTop (astarCenterAlgo realEuclideanGraph realEuclideanH
        realEuclideanSources).minimax = realEuclideanGraph.sourceRadius S) := by
  have hnn := realEuclideanGraph_hasPosWeights.hasNonnegWeights
  have hadm := (isAdmissibleEst_iff _ _ _).mp realEuclideanEst_admissible
  have hord : ∀ (i : Fin 2) (v : Fin 3), v ∈ List.finRange 3 := fun _ v ↦ List.mem_finRange v
  have hS : Finset.univ.image realEuclideanSources = {0, 2} := by
    ext x
    fin_cases x <;> simp [realEuclideanSources]
  have h0mem : (0 : Fin 3) ∈ Finset.univ.image realEuclideanSources := by rw [hS]; simp
  have h2mem : (2 : Fin 3) ∈ Finset.univ.image realEuclideanSources := by rw [hS]; simp
  have hSne : (Finset.univ.image realEuclideanSources).Nonempty := ⟨0, h0mem⟩
  have hd00 : realEuclideanGraph.dist 0 0 = 0 := realEuclideanGraph.dist_self hnn 0
  have hd22 : realEuclideanGraph.dist 2 2 = 0 := realEuclideanGraph.dist_self hnn 2
  have hd01 : realEuclideanGraph.dist 0 1 = (Real.sqrt 2 : WithTop ℝ) := by
    apply le_antisymm
    · have h := realEuclideanGraph.dist_le_walkWeight hnn (u := 0) (v := 1) (l := [1]) rfl
      simpa [realEuclideanGraph] using h
    · have h := hadm 1 0 h0mem
      have hd : realEuclideanEst 1 0 = Real.sqrt 2 := by
        simp [realEuclideanEst, euclidDist, euclidPt]; norm_num
      rwa [hd] at h
  have hd21 : realEuclideanGraph.dist 2 1 = (Real.sqrt 2 : WithTop ℝ) := by
    apply le_antisymm
    · have h := realEuclideanGraph.dist_le_walkWeight hnn (u := 2) (v := 1) (l := [1]) rfl
      simpa [realEuclideanGraph] using h
    · have h := hadm 1 2 h2mem
      have hd : realEuclideanEst 1 2 = Real.sqrt 2 := by
        simp [realEuclideanEst, euclidDist, euclidPt]; norm_num
      rwa [hd] at h
  have hd02 : realEuclideanGraph.dist 0 2 = ((5 / 2 : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · have h := realEuclideanGraph.dist_le_walkWeight hnn (u := 0) (v := 2) (l := [2]) rfl
      simpa [realEuclideanGraph] using h
    · rw [realEuclideanGraph.le_dist_iff]
      intro l _ hl
      exact realEuclideanGraph_dist_0_2_ge l hl
  have hd20 : realEuclideanGraph.dist 2 0 = ((5 / 2 : ℝ) : WithTop ℝ) := by
    rw [realEuclideanGraph.dist_symm realEuclideanGraph_isSymmetric, hd02]
  have hecc0 : realEuclideanGraph.sourceEccent (Finset.univ.image realEuclideanSources) 0 =
      ((5 / 2 : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · rw [realEuclideanGraph.sourceEccent_le_iff hSne 0]
      intro s hs
      rw [hS] at hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · rw [hd00]; exact WithTop.coe_le_coe.mpr (by norm_num)
      · rw [Finset.mem_singleton.mp hs, hd20]
    · exact hd20 ▸ realEuclideanGraph.dist_le_sourceEccent h2mem 0
  have hecc1 : realEuclideanGraph.sourceEccent (Finset.univ.image realEuclideanSources) 1 =
      (Real.sqrt 2 : WithTop ℝ) := by
    apply le_antisymm
    · rw [realEuclideanGraph.sourceEccent_le_iff hSne 1]
      intro s hs
      rw [hS] at hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · rw [hd01]
      · rw [Finset.mem_singleton.mp hs, hd21]
    · exact hd01 ▸ realEuclideanGraph.dist_le_sourceEccent h0mem 1
  have hecc2 : realEuclideanGraph.sourceEccent (Finset.univ.image realEuclideanSources) 2 =
      ((5 / 2 : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · rw [realEuclideanGraph.sourceEccent_le_iff hSne 2]
      intro s hs
      rw [hS] at hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · rw [hd02]
      · rw [Finset.mem_singleton.mp hs, hd22]; exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact hd02 ▸ realEuclideanGraph.dist_le_sourceEccent h0mem 2
  have hsqrt_lt : (Real.sqrt 2 : WithTop ℝ) < ((5 / 2 : ℝ) : WithTop ℝ) := by
    refine WithTop.coe_lt_coe.mpr ?_
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hrad : realEuclideanGraph.sourceRadius (Finset.univ.image realEuclideanSources) =
      (Real.sqrt 2 : WithTop ℝ) := by
    apply le_antisymm
    · rw [← hecc1]
      exact realEuclideanGraph.sourceRadius_le_sourceEccent _ 1
    · rw [realEuclideanGraph.le_sourceRadius_iff]
      intro v
      rcases hfin3 v with rfl | rfl | rfl
      · rw [hecc0]; exact hsqrt_lt.le
      · rw [hecc1]
      · rw [hecc2]; exact hsqrt_lt.le
  have hcenter :
      realEuclideanGraph.sourceCenter (Finset.univ.image realEuclideanSources) = {1} := by
    ext v
    rw [WeightedDigraph.mem_sourceCenter_iff, Set.mem_singleton_iff, hrad]
    rcases hfin3 v with rfl | rfl | rfl
    · simp [hecc0, hsqrt_lt.ne']
    · simp [hecc1]
    · simp [hecc2, hsqrt_lt.ne']
  have hsum_eq : ∀ v : Fin 3,
      realEuclideanGraph.sourceDistSum (Finset.univ.image realEuclideanSources) v =
        realEuclideanGraph.dist 0 v + realEuclideanGraph.dist 2 v := by
    intro v
    rw [← realEuclideanGraph.indexedDistSum_eq_sourceDistSum realEuclideanSources_injective v,
      ← realEuclideanGraph.sum_eq_indexedDistSum realEuclideanSources (fun _ ↦ rfl),
      Fin.sum_univ_two]
    rfl
  have hsum0 : realEuclideanGraph.sourceDistSum (Finset.univ.image realEuclideanSources) 0 =
      ((5 / 2 : ℝ) : WithTop ℝ) := by
    rw [hsum_eq 0, hd00, hd20, zero_add]
  have hsum1 : realEuclideanGraph.sourceDistSum (Finset.univ.image realEuclideanSources) 1 =
      (Real.sqrt 2 : WithTop ℝ) + (Real.sqrt 2 : WithTop ℝ) := by
    rw [hsum_eq 1, hd01, hd21]
  have hsum2 : realEuclideanGraph.sourceDistSum (Finset.univ.image realEuclideanSources) 2 =
      ((5 / 2 : ℝ) : WithTop ℝ) := by
    rw [hsum_eq 2, hd02, hd22, add_zero]
  have h52_lt : ((5 / 2 : ℝ) : WithTop ℝ) <
      (Real.sqrt 2 : WithTop ℝ) + (Real.sqrt 2 : WithTop ℝ) := by
    rw [← WithTop.coe_add]
    refine WithTop.coe_lt_coe.mpr ?_
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hmin : realEuclideanGraph.minSourceDistSum (Finset.univ.image realEuclideanSources) =
      ((5 / 2 : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · rw [← hsum0]
      exact realEuclideanGraph.minSourceDistSum_le_sourceDistSum _ 0
    · rw [realEuclideanGraph.le_minSourceDistSum_iff]
      intro v
      rcases hfin3 v with rfl | rfl | rfl
      · rw [hsum0]
      · rw [hsum1]; exact h52_lt.le
      · rw [hsum2]
  have hcentroid : realEuclideanGraph.sourceCentroid (Finset.univ.image realEuclideanSources) =
      {0, 2} := by
    ext v
    rw [WeightedDigraph.mem_sourceCentroid_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hmin]
    rcases hfin3 v with rfl | rfl | rfl
    · simp [hsum0]
    · rw [hsum1]
      simp only [Fin.reduceEq, or_self, iff_false]
      exact h52_lt.ne'
    · simp [hsum2]
  have hc1 := centerAlgo_optimal realEuclideanGraph hnn realEuclideanSources hord
  have hc2 := centerStoppingAlgo_optimal realEuclideanGraph hnn realEuclideanSources hord
  have hcm := centroidAlgo_optimal realEuclideanGraph hnn realEuclideanSources_injective hord
  have hca := astarCenterAlgo_optimal realEuclideanGraph hnn realEuclideanH_consistent
    realEuclideanSources hord
  exact ⟨realEuclideanGraph_isSymmetric, realEuclideanGraph_hasPosWeights,
    realEuclideanEst_admissible, realEuclideanH_consistent, hrad, hcenter, hmin, hcentroid,
    hc1.2.1, hc2.2.1, hcm.2.1, hca.2.1⟩

end Papers.arxiv_2408_13688
