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

public import Papers.arxiv_2405_13302.HypergraphCurvature

/-!
# Algorithm 1, Sum-Range Discrepancy Counterexample, and Sharp Curvature Benchmarks

Formalization of Section 4 (Algorithm 1, `main.tex`, lines 244–277) of Kang and
Park (`arXiv:2405.13302v1`), comparing the verbatim pseudocode of Algorithm 1 against the
repaired common-neighbor algorithm and establishing non-vacuity and sharpness across graphs,
lazy walks, weighted graphs, and hypergraphs.

## Main declarations

- `Papers.arxiv_2405_13302.verbatimAlgorithm1`: literal formalization of Algorithm 1
  (`main.tex`, lines 253–275), summing `max(ν_x(v), ν_y(v))` and
  `min(ν_x(v), ν_y(v))` over all `v ∈ V`.
- `Papers.arxiv_2405_13302.repairedAlgorithm1`,
  `Papers.arxiv_2405_13302.repairedAlgorithm1_eq_fastWassersteinBound`,
  `Papers.arxiv_2405_13302.wassersteinEDist_le_repairedAlgorithm1`: repaired `O(n)` algorithm
  summing strictly over common neighbors `C = {v ∈ X | dist x v = 1 ∧ dist y v = 1}`, matching
  Theorem 3.
- `Papers.arxiv_2405_13302.treeSixGraph`,
  `Papers.arxiv_2405_13302.verbatimAlgorithm1_treeSixGraph_eq`,
  `Papers.arxiv_2405_13302.four_thirds_lt_wassersteinEDist_treeSixGraph`,
  `Papers.arxiv_2405_13302.repairedAlgorithm1_treeSixGraph_eq`: connected 6-vertex tree
  counterexample proving that `verbatimAlgorithm1` outputs `4 / 3 < 5 / 3 ≤ W₁(μ_0, μ_1)`,
  whereas `repairedAlgorithm1` outputs the exact Wasserstein distance `5 / 3`.
- Sharp non-vacuity benchmarks on `K₃` (`⊤ : SimpleGraph (Fin 3)`), `1/2`-lazy `K₃`, weighted
  `K₃`, and a connected `3`-uniform hypergraph `hyperThreeGraph` on `Fin 4`.

## Source correspondence

- Algorithm 1 (`main.tex`, lines 253–275):
  `verbatimAlgorithm1`, `repairedAlgorithm1`, `wassersteinEDist_le_repairedAlgorithm1`.

## Formalization Notes

- Algorithm 1 (`main.tex`, line 260) sums over all vertices
  `v ∈ V` instead of common neighbors `v ~ x, v ~ y` (as stated in Theorem 3, lines 234–235).
  On `treeSixGraph` (edge `0 — 1` with two leaves attached to `0` and two leaves attached to `1`),
  `verbatimAlgorithm1` outputs `4 / 3 < 5 / 3 = W₁(μ_0, μ_1)`, violating the upper bound.
  See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2405_13302

/-! ### 1. Algorithm 1 (`main.tex`, lines 253–275) -/

section AlgorithmOne

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Literal formalization of Algorithm 1 (`main.tex`, lines 253–275),
which iterates `for all v ∈ V` over the entire vertex set `V`. -/
noncomputable def verbatimAlgorithm1 (V : Finset X) (μ : X → Measure X) (x y : X) : ℝ :=
  let α := lazinessParam μ x y
  let ν := nonLazyComponent α μ
  let maxSum := ∑ v ∈ V, max ((ν x {v}).toReal) ((ν y {v}).toReal)
  let minSum := ∑ v ∈ V, min ((ν x {v}).toReal) ((ν y {v}).toReal)
  let w0 := 1 - minSum
  let w1 := if 1 - (ν x {y}).toReal - (ν y {x}).toReal - maxSum > 0 then
      w0 + (1 - (ν x {y}).toReal - (ν y {x}).toReal - maxSum)
    else w0
  let w2 := if 1 - (ν x {y}).toReal - (ν y {x}).toReal - minSum > 0 then
      w1 + (1 - (ν x {y}).toReal - (ν y {x}).toReal - minSum)
    else w1
  α + (1 - α) * w2

omit [MetricSpace X] in
/-- Definitional unfolding for `verbatimAlgorithm1`. -/
lemma verbatimAlgorithm1_def (V : Finset X) (μ : X → Measure X) (x y : X) :
    verbatimAlgorithm1 V μ x y =
      let α := lazinessParam μ x y
      let ν := nonLazyComponent α μ
      let maxSum := ∑ v ∈ V, max ((ν x {v}).toReal) ((ν y {v}).toReal)
      let minSum := ∑ v ∈ V, min ((ν x {v}).toReal) ((ν y {v}).toReal)
      let w0 := 1 - minSum
      let w1 := if 1 - (ν x {y}).toReal - (ν y {x}).toReal - maxSum > 0 then
          w0 + (1 - (ν x {y}).toReal - (ν y {x}).toReal - maxSum)
        else w0
      let w2 := if 1 - (ν x {y}).toReal - (ν y {x}).toReal - minSum > 0 then
          w1 + (1 - (ν x {y}).toReal - (ν y {x}).toReal - minSum)
        else w1
      α + (1 - α) * w2 := by
  rfl

/-- Repaired Algorithm 1, restricting the loop in line 260 to
the common-neighbor set `C = {v ∈ X | dist x v = 1 ∧ dist y v = 1}` in accordance with Theorem 3
(`main.tex`, lines 234–235). -/
noncomputable def repairedAlgorithm1 (C : Finset X) (μ : X → Measure X) (x y : X) : ℝ :=
  let α := lazinessParam μ x y
  let ν := nonLazyComponent α μ
  let maxSum := ∑ v ∈ C, max ((ν x {v}).toReal) ((ν y {v}).toReal)
  let minSum := ∑ v ∈ C, min ((ν x {v}).toReal) ((ν y {v}).toReal)
  let w0 := 1 - minSum
  let w1 := if 1 - (ν x {y}).toReal - (ν y {x}).toReal - maxSum > 0 then
      w0 + (1 - (ν x {y}).toReal - (ν y {x}).toReal - maxSum)
    else w0
  let w2 := if 1 - (ν x {y}).toReal - (ν y {x}).toReal - minSum > 0 then
      w1 + (1 - (ν x {y}).toReal - (ν y {x}).toReal - minSum)
    else w1
  α + (1 - α) * w2

omit [MetricSpace X] in
/-- Repaired Algorithm 1 evaluates identically to `fastWassersteinBound` from Theorem 3. -/
theorem repairedAlgorithm1_eq_fastWassersteinBound (C : Finset X) (μ : X → Measure X) (x y : X) :
    repairedAlgorithm1 C μ x y = fastWassersteinBound μ C x y := by
  simp only [repairedAlgorithm1, fastWassersteinBound_def, jostLiuGeneralWassersteinBound_def,
    posPart_def, max_def]
  split_ifs <;> linarith

/-- **Repaired Algorithm 1 Soundness.**
Under the hypotheses of Theorem 3, `repairedAlgorithm1 C μ x y` is a valid upper bound on
`W₁(μ_x, μ_y)`. -/
theorem wassersteinEDist_le_repairedAlgorithm1 [DiscreteMeasurableSpace X]
    (hint : IsIntegerMetric X) (μ : X → Measure X) [∀ z, IsProbabilityMeasure (μ z)]
    (hsupp : IsUnitBallSupported μ) (hfin : IsFinitelySupported μ)
    {x y : X} (hdxy : dist x y = 1)
    (hlazy : (μ x {x}).toReal ≤ (μ y {y}).toReal)
    {C : Finset X} (hC : ∀ z, z ∈ C ↔ dist x z = 1 ∧ dist y z = 1) :
    (TauCeti.wassersteinEDist 1 (μ x) (μ y)).toReal ≤ repairedAlgorithm1 C μ x y := by
  rw [repairedAlgorithm1_eq_fastWassersteinBound]
  exact wassersteinEDist_le_fastWassersteinBound hint μ hsupp hfin hdxy hlazy hC

end AlgorithmOne

/-! ### 2. Graph Carrier & Computation Helpers -/

section GraphEvalHelpers

/-- Finite vertex set of `G.WithGraphDist` when `G` is a simple graph on `Fin n`. -/
noncomputable def finsetUnivWithGraphDist {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset G.WithGraphDist := by
  classical
  exact (Finset.univ : Finset (Fin n)).image (SimpleGraph.WithGraphDist.ofVert (Γ := G))

/-- Definitional characterization of `finsetUnivWithGraphDist` for any `DecidableEq` instance. -/
lemma finsetUnivWithGraphDist_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableEq G.WithGraphDist] :
    finsetUnivWithGraphDist G =
      (Finset.univ : Finset (Fin n)).image (SimpleGraph.WithGraphDist.ofVert (Γ := G)) := by
  ext z
  simp [finsetUnivWithGraphDist]

private lemma nonLazyComponent_zero_singleton {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : X → Measure X) (x z : X) :
    (nonLazyComponent 0 μ x {z}).toReal = (μ x {z}).toReal := by
  simp [nonLazyComponent_singleton]

private lemma lipschitzWith_one_withGraphDist {V : Type*} (G : SimpleGraph V) [Fact G.Connected]
    {φ : G.WithGraphDist → ℝ}
    (hadj : ∀ {u v : V}, G.Adj u v →
      |φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) u) -
        φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) v)| ≤ 1) :
    LipschitzWith 1 φ := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hreach : G.Reachable x.toVert y.toVert := (Fact.out : G.Connected) x.toVert y.toVert
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hwalk : ∀ {a b : V} (q : G.Walk a b),
      |φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) a) -
        φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) b)| ≤ (q.length : ℝ) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons u v w huv q ih =>
      calc
        |φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) u) -
            φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) w)|
          ≤ |φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) u) -
              φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) v)| +
            |φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) v) -
              φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) w)| := abs_sub_le _ _ _
        _ ≤ 1 + (q.length : ℝ) := add_le_add (hadj huv) ih
        _ = ((SimpleGraph.Walk.cons huv q).length : ℝ) := by
            simp [SimpleGraph.Walk.length_cons, add_comm]
  have hx : SimpleGraph.WithGraphDist.ofVert (Γ := G) x.toVert = x :=
    SimpleGraph.WithGraphDist.ext rfl
  have hy : SimpleGraph.WithGraphDist.ofVert (Γ := G) y.toVert = y :=
    SimpleGraph.WithGraphDist.ext rfl
  have hmain := hwalk p
  rw [hx, hy, hp] at hmain
  exact hmain

private lemma integrable_and_integral_sum_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (f : ι → α) (φ : α → ℝ) :
    Integrable φ (∑ i ∈ s, Measure.dirac (f i)) ∧
      ∫ z, φ z ∂(∑ i ∈ s, Measure.dirac (f i)) = ∑ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    have ha_int : Integrable φ (Measure.dirac (f a)) := integrable_dirac (by simp)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha_int.add_measure ih.1,
      by rw [integral_add_measure ha_int ih.1, integral_dirac, ih.2]⟩

private lemma integral_graphNeighborMeasure {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x : G.WithGraphDist) (φ : G.WithGraphDist → ℝ) :
    ∫ z, φ z ∂(graphNeighborMeasure G x) =
      (G.degree x.toVert : ℝ)⁻¹ *
        ∑ w ∈ G.neighborFinset x.toVert, φ (SimpleGraph.WithGraphDist.ofVert (Γ := G) w) := by
  rw [graphNeighborMeasure_def, integral_smul_measure,
    (integrable_and_integral_sum_dirac _ _ _).2,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

end GraphEvalHelpers

/-! ### 3. Counterexample to Verbatim Algorithm 1 (`README.md#formalization-notes`) -/

section Counterexample

/-- Adjacency predicate for the 6-vertex tree `T₆`: edge `0 — 1` with two leaves `2, 3` attached to
`0` and two leaves `4, 5` attached to `1`. -/
@[expose] def treeSixAdj (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) ||
  (v == 0 && (u == 1 || u == 2 || u == 3)) ||
  (u == 1 && (v == 4 || v == 5)) ||
  (v == 1 && (u == 4 || u == 5))

/-- Connected 6-vertex tree `T₆` (`0 — 1` with two leaves on each endpoint), demonstrating that
Algorithm 1 (`main.tex`, line 260) fails when summing over `v ∈ V` instead of
common neighbors. -/
@[expose] def treeSixGraph : SimpleGraph (Fin 6) where
  Adj u v := treeSixAdj u v = true
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [treeSixAdj]⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> simp [treeSixAdj]⟩

/-- Decidable adjacency for `treeSixGraph`. -/
instance instDecidableRelTreeSixGraphAdj : DecidableRel treeSixGraph.Adj :=
  fun u v ↦ Bool.decEq (treeSixAdj u v) true

/-- `treeSixGraph` is connected. -/
instance instFactConnectedTreeSixGraph : Fact treeSixGraph.Connected := by
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_⟩
  suffices h0 : ∀ w : Fin 6, treeSixGraph.Reachable 0 w from (h0 u).symm.trans (h0 v)
  intro w
  have h01 : treeSixGraph.Adj 0 1 := by change treeSixAdj 0 1 = true; decide
  have h02 : treeSixGraph.Adj 0 2 := by change treeSixAdj 0 2 = true; decide
  have h03 : treeSixGraph.Adj 0 3 := by change treeSixAdj 0 3 = true; decide
  have h14 : treeSixGraph.Adj 1 4 := by change treeSixAdj 1 4 = true; decide
  have h15 : treeSixGraph.Adj 1 5 := by change treeSixAdj 1 5 = true; decide
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable h01
  · exact SimpleGraph.Adj.reachable h02
  · exact SimpleGraph.Adj.reachable h03
  · exact (SimpleGraph.Adj.reachable h01).trans (SimpleGraph.Adj.reachable h14)
  · exact (SimpleGraph.Adj.reachable h01).trans (SimpleGraph.Adj.reachable h15)

private lemma treeSix_neighborFinset_zero : treeSixGraph.neighborFinset 0 = {1, 2, 3} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  fin_cases w <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> decide

private lemma treeSix_neighborFinset_one : treeSixGraph.neighborFinset 1 = {0, 4, 5} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  fin_cases w <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> decide

private lemma treeSix_degree_zero : treeSixGraph.degree 0 = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, treeSix_neighborFinset_zero]
  decide

private lemma treeSix_degree_one : treeSixGraph.degree 1 = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, treeSix_neighborFinset_one]
  decide

private lemma treeSix_singleton_zero (w : Fin 6) :
    (graphNeighborMeasure treeSixGraph
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0)
      {SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) w}).toReal =
      if treeSixAdj 0 w then 1 / 3 else 0 := by
  rw [graphNeighborMeasure_singleton, treeSix_degree_zero]
  by_cases h : treeSixAdj 0 w = true <;> simp [treeSixGraph, h]

private lemma treeSix_singleton_one (w : Fin 6) :
    (graphNeighborMeasure treeSixGraph
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1)
      {SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) w}).toReal =
      if treeSixAdj 1 w then 1 / 3 else 0 := by
  rw [graphNeighborMeasure_singleton, treeSix_degree_one]
  by_cases h : treeSixAdj 1 w = true <;> simp [treeSixGraph, h]

/-- On `treeSixGraph` at edge `(0, 1)`, `verbatimAlgorithm1` over the full vertex set outputs
`4 / 3`. -/
theorem verbatimAlgorithm1_treeSixGraph_eq :
    verbatimAlgorithm1 (finsetUnivWithGraphDist treeSixGraph)
      (graphNeighborMeasure treeSixGraph)
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0)
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1) = 4 / 3 := by
  classical
  let x0 := SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0
  let x1 := SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1
  change verbatimAlgorithm1 (finsetUnivWithGraphDist treeSixGraph)
    (graphNeighborMeasure treeSixGraph) x0 x1 = 4 / 3
  have hα : lazinessParam (graphNeighborMeasure treeSixGraph) x0 x1 = 0 := by
    simp [lazinessParam_def, x0, x1, treeSix_singleton_zero, treeSix_singleton_one, treeSixAdj]
  dsimp only [verbatimAlgorithm1, finsetUnivWithGraphDist]
  rw [hα,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg SimpleGraph.WithGraphDist.toVert h),
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg SimpleGraph.WithGraphDist.toVert h)]
  simp only [nonLazyComponent_zero_singleton, Fin.sum_univ_six, x0, x1,
    treeSix_singleton_zero, treeSix_singleton_one, treeSixAdj]
  norm_num

/-- On `treeSixGraph` at edge `(0, 1)`, `repairedAlgorithm1` with empty common-neighbor set `∅`
outputs `5 / 3`. -/
theorem repairedAlgorithm1_treeSixGraph_eq :
    repairedAlgorithm1 ∅ (graphNeighborMeasure treeSixGraph)
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0)
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1) = 5 / 3 := by
  let x0 := SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0
  let x1 := SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1
  change repairedAlgorithm1 ∅ (graphNeighborMeasure treeSixGraph) x0 x1 = 5 / 3
  have hα : lazinessParam (graphNeighborMeasure treeSixGraph) x0 x1 = 0 := by
    simp [lazinessParam_def, x0, x1, treeSix_singleton_zero, treeSix_singleton_one, treeSixAdj]
  dsimp only [repairedAlgorithm1]
  rw [hα]
  simp only [nonLazyComponent_zero_singleton, Finset.sum_empty, x0, x1,
    treeSix_singleton_zero, treeSix_singleton_one, treeSixAdj]
  norm_num

private def treeSixPotential (z : treeSixGraph.WithGraphDist) : ℝ :=
  match z.toVert with
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 0
  | 4 => 3
  | 5 => 3

/-- **Counterexample to Verbatim Algorithm 1 (`README.md#formalization-notes`).**
On `treeSixGraph` at edge `(0, 1)`, `W₁(μ_0, μ_1).toReal ≥ 5 / 3 > 4 / 3`, so
`verbatimAlgorithm1` (`4 / 3`) underestimates `W₁(μ_0, μ_1)` and fails to be an upper bound. -/
theorem four_thirds_lt_wassersteinEDist_treeSixGraph :
    verbatimAlgorithm1 (finsetUnivWithGraphDist treeSixGraph)
      (graphNeighborMeasure treeSixGraph)
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0)
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1) <
      (TauCeti.wassersteinEDist 1
        (graphNeighborMeasure treeSixGraph
          (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0))
        (graphNeighborMeasure treeSixGraph
          (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1))).toReal := by
  rw [verbatimAlgorithm1_treeSixGraph_eq]
  have hlip : LipschitzWith 1 treeSixPotential := by
    refine lipschitzWith_one_withGraphDist treeSixGraph fun {u v} huv ↦ ?_
    fin_cases u <;> fin_cases v <;> simp [treeSixGraph, treeSixAdj] at huv <;>
      simp [treeSixPotential] <;> norm_num
  have hint0 : ∫ z, treeSixPotential z ∂(graphNeighborMeasure treeSixGraph
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0)) = 2 / 3 := by
    rw [integral_graphNeighborMeasure]
    change (treeSixGraph.degree 0 : ℝ)⁻¹ *
      ∑ w ∈ treeSixGraph.neighborFinset 0,
        treeSixPotential (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) w) = 2 / 3
    rw [treeSix_degree_zero, treeSix_neighborFinset_zero]
    simp [treeSixPotential]
    norm_num
  have hint1 : ∫ z, treeSixPotential z ∂(graphNeighborMeasure treeSixGraph
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1)) = 7 / 3 := by
    rw [integral_graphNeighborMeasure]
    change (treeSixGraph.degree 1 : ℝ)⁻¹ *
      ∑ w ∈ treeSixGraph.neighborFinset 1,
        treeSixPotential (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) w) = 7 / 3
    rw [treeSix_degree_one, treeSix_neighborFinset_one]
    simp [treeSixPotential]
    norm_num
  have : IsProbabilityMeasure (graphNeighborMeasure treeSixGraph
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0)) :=
    isProbabilityMeasure_graphNeighborMeasure treeSixGraph (by rw [treeSix_degree_zero]; norm_num)
  have : IsProbabilityMeasure (graphNeighborMeasure treeSixGraph
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1)) :=
    isProbabilityMeasure_graphNeighborMeasure treeSixGraph (by rw [treeSix_degree_one]; norm_num)
  have hkr := integral_sub_integral_le_wassersteinEDist_one_toReal
    (μ := graphNeighborMeasure treeSixGraph
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1))
    (ν := graphNeighborMeasure treeSixGraph
      (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0))
    ((isFinitelySupported_def _).1
      (isFinitelySupported_graphNeighborMeasure treeSixGraph) _).choose_spec
    ((isFinitelySupported_def _).1
      (isFinitelySupported_graphNeighborMeasure treeSixGraph) _).choose_spec
    hlip
  have hfin : Finite treeSixGraph.WithGraphDist :=
    Finite.of_injective (fun x ↦ x.toVert) (fun _ _ h ↦ SimpleGraph.WithGraphDist.ext h)
  have : DiscreteMeasurableSpace (treeSixGraph.WithGraphDist × treeSixGraph.WithGraphDist) :=
    ⟨fun s ↦ s.toFinite.measurableSet⟩
  have hcomm :
      TauCeti.wassersteinEDist 1
        (graphNeighborMeasure treeSixGraph
          (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1))
        (graphNeighborMeasure treeSixGraph
          (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0)) =
      TauCeti.wassersteinEDist 1
        (graphNeighborMeasure treeSixGraph
          (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 0))
        (graphNeighborMeasure treeSixGraph
          (SimpleGraph.WithGraphDist.ofVert (Γ := treeSixGraph) 1)) :=
    TauCeti.wassersteinEDist_comm (hd := Measurable.of_discrete) 1 _ _
  rw [hcomm, hint1, hint0] at hkr
  linarith

end Counterexample

/-! ### 4. Sharp Non-Vacuity Benchmarks Across Paper Theorems -/

section Benchmarks

/-- The complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`) is connected. -/
scoped instance instFactConnectedTopFin3 : Fact (⊤ : SimpleGraph (Fin 3)).Connected := by
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_⟩
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable h

private lemma topFin3_neighborFinset_zero :
    (⊤ : SimpleGraph (Fin 3)).neighborFinset 0 = {1, 2} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases w <;> simp

private lemma topFin3_neighborFinset_one :
    (⊤ : SimpleGraph (Fin 3)).neighborFinset 1 = {0, 2} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases w <;> simp

private lemma topFin3_neighborFinset_two :
    (⊤ : SimpleGraph (Fin 3)).neighborFinset 2 = {0, 1} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases w <;> simp

private lemma topFin3_degree_zero : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, topFin3_neighborFinset_zero]
  decide

private lemma topFin3_degree_one : (⊤ : SimpleGraph (Fin 3)).degree 1 = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, topFin3_neighborFinset_one]
  decide

private lemma topFin3_degree_two : (⊤ : SimpleGraph (Fin 3)).degree 2 = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, topFin3_neighborFinset_two]
  decide

/-- On the triangle graph `K₃` (`⊤ : SimpleGraph (Fin 3)`), the Jost–Liu degree curvature bound
at edge `(0, 1)` evaluates to `1 / 2`. -/
theorem jostLiuDegreeCurvatureBound_K3 :
    jostLiuDegreeCurvatureBound (⊤ : SimpleGraph (Fin 3)) 0 1 = 1 / 2 := by
  have hinter : ((⊤ : SimpleGraph (Fin 3)).neighborFinset 0 ∩
      (⊤ : SimpleGraph (Fin 3)).neighborFinset 1).card = 1 := by
    rw [topFin3_neighborFinset_zero, topFin3_neighborFinset_one]
    decide
  rw [jostLiuDegreeCurvatureBound_def, topFin3_degree_zero, topFin3_degree_one, hinter]
  norm_num [posPart_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)]

/-- On `K₃`, `fastCurvatureBound` at edge `(0, 1)` with common neighbor `{2}` equals `1 / 2` and
lower-bounds the Ollivier–Ricci curvature `κ(0, 1)`. -/
theorem fastCurvatureBound_K3_sharp :
    fastCurvatureBound (graphNeighborMeasure (⊤ : SimpleGraph (Fin 3)))
      {SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 2}
      (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 0)
      (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 1) = 1 / 2 ∧
    (1 / 2 : ℝ) ≤
      ollivierCurvature (localKernel (graphNeighborMeasure (⊤ : SimpleGraph (Fin 3))))
        (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 0)
        (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 1) := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  let x0 := SimpleGraph.WithGraphDist.ofVert (Γ := K3) 0
  let x1 := SimpleGraph.WithGraphDist.ofVert (Γ := K3) 1
  let x2 := SimpleGraph.WithGraphDist.ofVert (Γ := K3) 2
  have hadj : K3.Adj 0 1 := by decide
  have hα : lazinessParam (graphNeighborMeasure K3) x0 x1 = 0 := by
    simp [lazinessParam_def, graphNeighborMeasure_singleton, x0, x1]
  have hfast : fastCurvatureBound (graphNeighborMeasure K3) {x2} x0 x1 = 1 / 2 := by
    rw [fastCurvatureBound_def, hα, jostLiuGeneralCurvatureBound_def]
    simp only [Finset.sum_singleton, nonLazyComponent_zero_singleton,
      graphNeighborMeasure_singleton, x0, x1, x2]
    have h01 : K3.Adj 0 1 := by decide
    have h10 : K3.Adj 1 0 := by decide
    have h02 : K3.Adj 0 2 := by decide
    have h12 : K3.Adj 1 2 := by decide
    have hd0 : K3.degree 0 = 2 := topFin3_degree_zero
    have hd1 : K3.degree 1 = 2 := topFin3_degree_one
    simp only [h01, h10, h02, h12, hd0, hd1, ↓reduceIte, ENNReal.toReal_inv]
    norm_num [posPart_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
  refine ⟨hfast, ?_⟩
  have hjl := jostLiuDegreeCurvatureBound_le_ollivierRicci K3 hadj
  rw [jostLiuDegreeCurvatureBound_K3,
    ← ollivierCurvature_localKernel_graphNeighborMeasure_eq K3 hadj] at hjl
  exact hjl

/-- For the `1/2`-lazy random walk on `K₃`,
`fastCurvatureBound` equals `1 / 4` and lower-bounds the lazy Ollivier–Ricci curvature. -/
theorem lazy_K3_curvature_benchmark :
    fastCurvatureBound
      (lazyMeasure (1 / 2) (graphNeighborMeasure (⊤ : SimpleGraph (Fin 3))))
      {SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 2}
      (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 0)
      (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 1) = 1 / 4 ∧
    (1 / 4 : ℝ) ≤
      ollivierCurvature
        (localKernel (lazyMeasure (1 / 2) (graphNeighborMeasure (⊤ : SimpleGraph (Fin 3)))))
        (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 0)
        (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 1) := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  let x0 := SimpleGraph.WithGraphDist.ofVert (Γ := K3) 0
  let x1 := SimpleGraph.WithGraphDist.ofVert (Γ := K3) 1
  let x2 := SimpleGraph.WithGraphDist.ofVert (Γ := K3) 2
  have hadj : K3.Adj 0 1 := by decide
  have hα : lazinessParam (lazyMeasure (1 / 2) (graphNeighborMeasure K3)) x0 x1 = 1 / 2 := by
    simp [lazinessParam_def, lazyMeasure_singleton, graphNeighborMeasure_singleton, x0, x1]
  have hnonlazy : ∀ a b : K3.WithGraphDist,
      (nonLazyComponent (1 / 2) (lazyMeasure (1 / 2) (graphNeighborMeasure K3)) a {b}).toReal =
        (graphNeighborMeasure K3 a {b}).toReal := by
    intro a b
    rw [nonLazyComponent_singleton, lazyMeasure_singleton]
    have hsub : ENNReal.ofReal (1 / 2) * Measure.dirac a {b} +
        ENNReal.ofReal (1 - 1 / 2) * graphNeighborMeasure K3 a {b} -
        ENNReal.ofReal (1 / 2) * Measure.dirac a {b} =
        ENNReal.ofReal (1 - 1 / 2) * graphNeighborMeasure K3 a {b} :=
      ENNReal.add_sub_cancel_left
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (by rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
              by_cases h : a = b <;> simp [Set.indicator, h]))
    rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hfast : fastCurvatureBound (lazyMeasure (1 / 2) (graphNeighborMeasure K3)) {x2} x0 x1 =
      1 / 4 := by
    rw [fastCurvatureBound_def, hα, jostLiuGeneralCurvatureBound_def]
    simp only [Finset.sum_singleton, hnonlazy, graphNeighborMeasure_singleton, x0, x1, x2]
    have h01 : K3.Adj 0 1 := by decide
    have h10 : K3.Adj 1 0 := by decide
    have h02 : K3.Adj 0 2 := by decide
    have h12 : K3.Adj 1 2 := by decide
    have hd0 : K3.degree 0 = 2 := topFin3_degree_zero
    have hd1 : K3.degree 1 = 2 := topFin3_degree_one
    simp only [h01, h10, h02, h12, hd0, hd1, ↓reduceIte, ENNReal.toReal_inv]
    norm_num [posPart_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
  refine ⟨hfast, ?_⟩
  have hd : dist x0 x1 = 1 := by
    change (K3.dist 0 1 : ℝ) = 1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_one]
  have : ∀ z : K3.WithGraphDist, IsProbabilityMeasure (graphNeighborMeasure K3 z) := by
    intro z
    refine isProbabilityMeasure_graphNeighborMeasure K3 ?_
    have hd0 : K3.degree 0 = 2 := topFin3_degree_zero
    have hd1 : K3.degree 1 = 2 := topFin3_degree_one
    have hd2 : K3.degree 2 = 2 := topFin3_degree_two
    rcases z with ⟨v⟩
    fin_cases v <;> simp [hd0, hd1, hd2]
  have hlazy_ge := ollivierCurvature_lazyMeasure_ge (α := 1 / 2) (by norm_num) (by norm_num)
    (graphNeighborMeasure K3)
    ((isFinitelySupported_def _).1 (isFinitelySupported_graphNeighborMeasure K3) x0).choose_spec
    ((isFinitelySupported_def _).1 (isFinitelySupported_graphNeighborMeasure K3) x1).choose_spec hd
  have hbase := fastCurvatureBound_K3_sharp.2
  change (1 / 2 : ℝ) ≤ ollivierCurvature (localKernel (graphNeighborMeasure K3)) x0 x1 at hbase
  linarith

/-- Symmetric positive edge weights on `K₃` with `w(0, 1) = 2` and `w(0, 2) = w(1, 2) = 1`. -/
def weightedK3Weight (u v : Fin 3) : ℝ :=
  if u = v then 0 else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 2 else 1

/-- Definitional unfolding for `weightedK3Weight`. -/
lemma weightedK3Weight_def (u v : Fin 3) :
    weightedK3Weight u v =
      if u = v then 0 else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 2 else 1 := by
  rfl

/-- `weightedK3Weight` is a valid positive symmetric edge weight on `K₃`. -/
theorem isPosEdgeWeight_weightedK3 :
    (⊤ : SimpleGraph (Fin 3)).IsPosEdgeWeight weightedK3Weight := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp [weightedK3Weight] at huv ⊢
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [weightedK3Weight]

/-- On weighted `K₃`, `weightedGraphCurvatureBound` at edge `(0, 1)`
equals `1 / 3` and lower-bounds the weighted Ollivier–Ricci curvature. -/
theorem weighted_K3_curvature_benchmark :
    weightedGraphCurvatureBound (⊤ : SimpleGraph (Fin 3)) weightedK3Weight 0 1 = 1 / 3 ∧
    (1 / 3 : ℝ) ≤
      ollivierCurvature
        (localKernel (weightedNeighborMeasure (⊤ : SimpleGraph (Fin 3)) weightedK3Weight))
        (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 0)
        (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 3))) 1) := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hadj : K3.Adj 0 1 := by decide
  have hinter : K3.neighborFinset 0 ∩ K3.neighborFinset 1 = {2} := by
    rw [topFin3_neighborFinset_zero, topFin3_neighborFinset_one]
    decide
  have hd0 : weightedDegree K3 weightedK3Weight 0 = 3 := by
    rw [weightedDegree_def, topFin3_neighborFinset_zero]
    simp [weightedK3Weight]
    norm_num
  have hd1 : weightedDegree K3 weightedK3Weight 1 = 3 := by
    rw [weightedDegree_def, topFin3_neighborFinset_one]
    simp [weightedK3Weight]
    norm_num
  have hbound : weightedGraphCurvatureBound K3 weightedK3Weight 0 1 = 1 / 3 := by
    rw [weightedGraphCurvatureBound_def, weightedGraphWassersteinBound_def, hinter,
      Finset.sum_singleton, Finset.sum_singleton, hd0, hd1]
    simp only [weightedK3Weight, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero, and_true,
      or_false, Fin.reduceEq, and_false, or_self]
    norm_num [posPart_of_nonpos (by norm_num : -(2 / 3 : ℝ) ≤ 0)]
  exact ⟨hbound, hbound ▸ weightedGraphCurvatureBound_le_ollivierCurvature K3
    isPosEdgeWeight_weightedK3 hadj⟩

/-- Connected `3`-uniform hypergraph `H₃` on `Fin 4` with hyperedges `{0, 1, 2}` and `{1, 2, 3}`. -/
def hyperThreeGraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))),
              ((({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)))}
  subset_vertexSet_of_mem_edgeSet' := by
    intro e _ x _
    exact Set.mem_univ x

/-- Definitional unfolding for `hyperThreeGraph`'s vertex and edge sets. -/
lemma hyperThreeGraph_def :
    hyperThreeGraph.vertexSet = Set.univ ∧
      hyperThreeGraph.edgeSet =
        {((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))),
         ((({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)))} := by
  exact ⟨rfl, rfl⟩

/-- `hyperThreeGraph` is connected (`Fact hyperThreeGraph.IsConnected`). -/
instance instFactConnectedHyperThreeGraph : Fact hyperThreeGraph.IsConnected := by
  refine ⟨⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩⟩
  rw [← hyperThreeGraph.primalGraph_induce_reachable_iff
    (u := ⟨u, Set.mem_univ u⟩) (v := ⟨v, Set.mem_univ v⟩)]
  have h01 : (hyperPrimalGraph hyperThreeGraph).Adj ⟨0, Set.mem_univ 0⟩ ⟨1, Set.mem_univ 1⟩ :=
    (hyperPrimalGraph_adj_iff hyperThreeGraph _ _).2
      ⟨by decide, ⟨((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))), by simp [hyperThreeGraph],
        by decide, by decide⟩⟩
  have h02 : (hyperPrimalGraph hyperThreeGraph).Adj ⟨0, Set.mem_univ 0⟩ ⟨2, Set.mem_univ 2⟩ :=
    (hyperPrimalGraph_adj_iff hyperThreeGraph _ _).2
      ⟨by decide, ⟨((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))), by simp [hyperThreeGraph],
        by decide, by decide⟩⟩
  have h13 : (hyperPrimalGraph hyperThreeGraph).Adj ⟨1, Set.mem_univ 1⟩ ⟨3, Set.mem_univ 3⟩ :=
    (hyperPrimalGraph_adj_iff hyperThreeGraph _ _).2
      ⟨by decide, ⟨((({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))), by simp [hyperThreeGraph],
        by decide, by decide⟩⟩
  have h0 : ∀ w : Fin 4,
      (hyperPrimalGraph hyperThreeGraph).Reachable ⟨0, Set.mem_univ 0⟩ ⟨w, Set.mem_univ w⟩ := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable h01
    · exact SimpleGraph.Adj.reachable h02
    · exact (SimpleGraph.Adj.reachable h01).trans (SimpleGraph.Adj.reachable h13)
  rw [← hyperPrimalGraph_def]
  exact (h0 u).symm.trans (h0 v)

/-- **Hypergraph Curvature Benchmark.**
On `hyperThreeGraph`, the Equal-Nodes random walk `equalNodesMeasure` is a unit-ball-supported
probability measure at every vertex, and `fastHyperEdgeCurvatureA_le` applies non-vacuously to
the 3-hyperedge `{0, 1, 2}`. -/
theorem hyperThreeGraph_equalNodes_benchmark :
    (∀ x : (hyperPrimalGraph hyperThreeGraph).WithGraphDist,
      IsProbabilityMeasure (equalNodesMeasure hyperThreeGraph x)) ∧
    IsUnitBallSupported (equalNodesMeasure hyperThreeGraph) ∧
    (∃ (e : Finset (Fin 4)) (he : (e : Set (Fin 4)) ∈ hyperThreeGraph.edgeSet),
      e.card = 3 ∧
      1 - (((e.card * (e.card - 1) : ℕ) : ℝ))⁻¹ *
          ∑ i ∈ e.attach, ∑ j ∈ e.attach with j ≠ i,
            symFastWassersteinBound hyperThreeGraph (equalNodesMeasure hyperThreeGraph)
              ⟨i.1, hyperThreeGraph.subset_vertexSet_of_mem_edgeSet he i.2⟩
              ⟨j.1, hyperThreeGraph.subset_vertexSet_of_mem_edgeSet he j.2⟩ ≤
        hyperEdgeCurvature
          (hyperAggA hyperThreeGraph (equalNodesMeasure hyperThreeGraph) e
            (hyperThreeGraph.subset_vertexSet_of_mem_edgeSet he))) := by
  classical
  have hprob : ∀ x : (hyperPrimalGraph hyperThreeGraph).WithGraphDist,
      IsProbabilityMeasure (equalNodesMeasure hyperThreeGraph x) := by
    intro x
    refine isProbabilityMeasure_equalNodesMeasure hyperThreeGraph ?_
    have hadj_of : ∀ {a b : Fin 4}, hyperThreeGraph.Adj a b → a ≠ b →
        ⟨b, Set.mem_univ b⟩ ∈ finPrimalNeighbors hyperThreeGraph ⟨a, Set.mem_univ a⟩ :=
      fun hab hne ↦ (mem_finPrimalNeighbors_iff hyperThreeGraph).2
        ((hyperPrimalGraph_adj_iff hyperThreeGraph _ _).2 ⟨hne, hab⟩)
    rcases x with ⟨⟨v, _⟩⟩
    fin_cases v
    · exact ⟨⟨1, Set.mem_univ 1⟩, hadj_of
        ⟨((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))), by simp [hyperThreeGraph],
          by decide, by decide⟩ (by decide)⟩
    · exact ⟨⟨0, Set.mem_univ 0⟩, hadj_of
        ⟨((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))), by simp [hyperThreeGraph],
          by decide, by decide⟩ (by decide)⟩
    · exact ⟨⟨0, Set.mem_univ 0⟩, hadj_of
        ⟨((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))), by simp [hyperThreeGraph],
          by decide, by decide⟩ (by decide)⟩
    · exact ⟨⟨1, Set.mem_univ 1⟩, hadj_of
        ⟨((({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))), by simp [hyperThreeGraph],
          by decide, by decide⟩ (by decide)⟩
  have hsupp := isUnitBallSupported_equalNodesMeasure hyperThreeGraph
  have hfin : IsFinitelySupported (equalNodesMeasure hyperThreeGraph) := by
    rw [isFinitelySupported_def]
    intro _
    let S : Finset (hyperPrimalGraph hyperThreeGraph).WithGraphDist :=
      (Finset.univ : Finset (Fin 4)).image fun w ↦
        SimpleGraph.WithGraphDist.ofVert (Γ := hyperPrimalGraph hyperThreeGraph)
          ⟨w, Set.mem_univ w⟩
    refine ⟨S, ?_⟩
    have huniv : (S : Set (hyperPrimalGraph hyperThreeGraph).WithGraphDist) = Set.univ := by
      ext z
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Set.mem_univ, iff_true]
      exact ⟨z.toVert.1, SimpleGraph.WithGraphDist.ext (Subtype.ext rfl)⟩
    rw [huniv, Set.compl_univ, measure_empty]
  have he : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∈ hyperThreeGraph.edgeSet := by
    simp [hyperThreeGraph]
  exact ⟨hprob, hsupp, ({0, 1, 2} : Finset (Fin 4)), he, by decide,
    fastHyperEdgeCurvatureA_le hyperThreeGraph
      (equalNodesMeasure hyperThreeGraph) hsupp hfin he⟩

end Benchmarks

end Papers.arxiv_2405_13302
