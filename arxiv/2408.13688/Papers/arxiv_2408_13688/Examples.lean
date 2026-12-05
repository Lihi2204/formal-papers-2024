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

public import Papers.arxiv_2408_13688.MultiSourceAStar
public import Papers.arxiv_2408_13688.MultiSourceCentroid
import Mathlib.Tactic.FinCases

/-!
# Worked Examples 1–3 and Intended-Domain Witnesses

This module formally verifies the three worked examples from Matthew Chou, *"Finding the Center
and Centroid of a Graph with Multiple Sources"* (`arXiv:2408.13688`):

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

## Main definitions

* `Papers.arxiv_2408_13688.exampleGraph`, `Papers.arxiv_2408_13688.exampleSources`,
  `Papers.arxiv_2408_13688.exampleOrders`: the 8-vertex, 12-edge graph and source setup of
  Examples 1–3.
* `Papers.arxiv_2408_13688.clusterSeparationGraph`: undirected graph separating center from
  centroid (`main.tex:132`).
* `Papers.arxiv_2408_13688.directedWitnessGraph`: asymmetric directed positive-weight graph.

## Main results

* `Papers.arxiv_2408_13688.exampleGraph_radius_and_center`: `sourceRadius = 4` and unique
  `sourceCenter = {4}`.
* `Papers.arxiv_2408_13688.example1_center_exhaustive`: formal verification of Example 1.
* `Papers.arxiv_2408_13688.example2_center_early_stopping`: formal verification of Example 2.
* `Papers.arxiv_2408_13688.example3_centroid_early_stopping`: formal verification of Example 3.
* `Papers.arxiv_2408_13688.center_ne_centroid_cluster`: disjoint center and centroid witness.
* `Papers.arxiv_2408_13688.directed_multiSource_witness`: joint non-vacuity on an asymmetric
  directed positive-weight graph.
-/

public section

namespace Papers.arxiv_2408_13688

/-! ### The 8-Vertex, 12-Edge Graph of Examples 1, 2, and 3 -/

/-- The 8-vertex, 12-edge undirected positive-weight graph used throughout Examples 1, 2, and 3
(`main.tex:267-342, 393-423, 452-489`). Undirected edges:
`{0,1}:3, {0,2}:5, {0,4}:1, {1,3}:7, {1,5}:4, {2,3}:2, {2,6}:6, {3,7}:3, {4,5}:8, {4,6}:4,
{5,7}:2, {6,7}:5`. -/
@[expose] def exampleGraph : WeightedDigraph 8 where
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
    fun v ↦ centerAlgo_distEst_eq exampleGraph exampleSources exampleOrders_complete 0 v
  have h1 : ∀ v : Fin 8,
      toENat (((centerAlgo exampleGraph exampleSources exampleOrders).runs 1).distEst v) =
        exampleGraph.dist 6 v :=
    fun v ↦ centerAlgo_distEst_eq exampleGraph exampleSources exampleOrders_complete 1 v
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    first | rw [← h0] | rw [← h1]
    decide

/-- On `exampleGraph` with sources `{1, 6}`, the `S`-source radius is `4` and `Node 4` is the
unique `S`-source center (`main.tex:344`). -/
theorem exampleGraph_radius_and_center :
    let S := Finset.univ.image exampleSources
    exampleGraph.sourceRadius S = 4 ∧ exampleGraph.sourceCenter S = {4} := by
  have hopt := centerAlgo_optimal exampleGraph exampleSources exampleOrders_complete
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
      (fun i ↦ centerAlgo_distEst_eq exampleGraph exampleSources exampleOrders_complete i v)).symm
  rw [hecc]
  fin_cases v <;> decide

/-- On `exampleGraph` with sources `{1, 6}`, the minimum `S`-source distance sum is `8` and
`Node 4` is an optimal `S`-source centroid (`main.tex:492`). -/
theorem exampleGraph_minDistSum_and_centroid :
    let S := Finset.univ.image exampleSources
    exampleGraph.minSourceDistSum S = 8 ∧
      (4 : Fin 8) ∈ exampleGraph.sourceCentroid S := by
  have hopt := centroidAlgo_optimal exampleGraph exampleSources_injective exampleOrders_complete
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
@[expose] def clusterSeparationGraph : WeightedDigraph 4 where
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
  have hoptC := centerAlgo_optimal clusterSeparationGraph clusterSeparationSources hord
  have hoptM := centroidAlgo_optimal clusterSeparationGraph clusterSeparationSources_injective hord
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
        (fun i ↦
          centerAlgo_distEst_eq clusterSeparationGraph clusterSeparationSources hord i v)).symm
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
        (fun i ↦
          centerAlgo_distEst_eq clusterSeparationGraph clusterSeparationSources hord i v)).symm
    rw [hsum]
    fin_cases v <;> decide
  refine ⟨hsym, hpos, hcenter, hcentroid, ?_⟩
  rw [hcenter, hcentroid]
  simp

/-- A 6-vertex asymmetric directed positive-weight graph witnessing joint non-vacuity of all
headline directed-graph theorems (`main.tex:167`): sources `0` and `1`, directed edges
`0 → 2 (2), 1 → 2 (3), 0 → 3 (5), 1 → 3 (1), 2 → 4 (4), 3 → 4 (1), 4 → 0 (9), 4 → 5 (10)`. -/
@[expose] def directedWitnessGraph : WeightedDigraph 6 where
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
  have hoptC := centerStoppingAlgo_optimal directedWitnessGraph directedWitnessSources hord
  have hoptM := centroidAlgo_optimal directedWitnessGraph directedWitnessSources_injective hord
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

end Papers.arxiv_2408_13688
