module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Chen, Johannes Schmidt-Hieber,
   Claire Donnat, Olga Klopp, "Understanding the Effect of GCN Convolutions in Regression
   Tasks", arXiv:2410.20068 (v1), https://arxiv.org/abs/2410.20068v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20068.CycleBounds
public import Papers.arxiv_2410_20068.TreeBounds

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs concrete finite graphs, signals, weights, and canonical probability spaces
jointly instantiating all main definitions and theorems of Chen, Schmidt-Hieber, Donnat, and Klopp
(`arXiv:2410.20068v1`):

- **Theorem 1 and Theorem 2 witnesses**: non-regular `SimpleGraph.pathGraph 3`, non-constant
  smooth signal `path3SmoothSignal`, nontrivial scalar weight `W = 1 / 2`, and the canonical
  noise process on `Fin 3 × Bool` jointly satisfying `thm_main_graphSage`, `thm_main_gcn`,
  `thm_main2`, and the linear GCN class / least-squares optimality definitions.
- **Locally rooted tree witnesses (Propositions 1 and 1')**:
  - $L = 0, d = 2$ on `SimpleGraph.pathGraph 3`,
  - $L = 1, d = 2$ on `SimpleGraph.cycleGraph 4`,
  - $L = 2, d = 2$ on `SimpleGraph.cycleGraph 7` (jointly instantiating `prop_tree_structure`),
  - $L = 1, d = 3$ on `completeBipartiteGraph (Fin 3) (Fin 3)` (jointly instantiating
    `prop_tree_structure_gcn`).
- **Bounded-degree path slow-decay witnesses (Propositions 2 and 2')**: `starTail6Graph` with
  root degree $d = 4$ and length-$2$ walk `0 → 4 → 5` through intermediate node `4` of degree
  $2 \le 3$, jointly instantiating `prop_tree_structure_slow_of_walk` and
  `prop_tree_structure_slow_gcn_of_walk`.
- **Attached-cycle witnesses (Propositions 3 and 3')**: pure cycle `SimpleGraph.cycleGraph 3` and
  the $4$-vertex lollipop graph `lollipop4Graph` (`Fin 4`, triangle `{0, 1, 2}` attached at vertex
  `0` to pendant `3`, so `(H \ {0}).Nonempty` and `degree 0 = 3`), jointly instantiating
  `HasAttachedCycle`, `prop_circle_lem_of_decomposition`, and `prop_circle_lem_gcn`.

## Main declarations

- `Papers.arxiv_2410_20068.path3SmoothSignal`, `thm_main_graphSage_path3_witness`,
  `thm_main_gcn_path3_witness`, `thm_main2_path3_witness`.
- `Papers.arxiv_2410_20068.isLocallyRootedTree_path3Graph_zero`,
  `isLocallyRootedTree_cycle4Graph_one`, `isLocallyRootedTree_cycle7Graph_two`,
  `exists_isLocallyRootedTree_k33_one`, `prop_tree_structure_cycle7_two_witness`,
  `prop_tree_structure_gcn_k33_one_witness`.
- `Papers.arxiv_2410_20068.starTail6Graph`, `prop_tree_structure_slow_starTail6_witness`,
  `prop_tree_structure_slow_gcn_starTail6_witness`.
- `Papers.arxiv_2410_20068.lollipop4Graph`, `hasAttachedCycle_cycle3Graph`,
  `hasAttachedCycle_lollipop4Graph`, `prop_circle_lem_lollipop4_witness`,
  `prop_circle_lem_gcn_lollipop4_witness`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_20068

open Finset Matrix MeasureTheory SimpleGraph
open scoped Matrix.Norms.Frobenius

section TreeProofHelper

private def closedBallFinsetComp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℕ → Finset V
  | 0 => {i}
  | k + 1 => (closedBallFinsetComp G i k).biUnion fun u ↦ insert u (G.neighborFinset u)

private lemma closedBallFinset_eq_comp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ∀ k : ℕ, G.closedBallFinset i k = closedBallFinsetComp G i k
  | 0 => SimpleGraph.closedBallFinset_zero G i
  | k + 1 => by
    ext j
    rw [mem_closedBallFinset_succ_iff, closedBallFinset_eq_comp G i k, closedBallFinsetComp,
      mem_biUnion]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    simp [SimpleGraph.withLoops_adj, eq_comm]

private lemma isTree_closedBallGraph_of_comp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i : V} {L : ℕ}
    (hcard : (∑ u ∈ closedBallFinsetComp G i L,
        ((closedBallFinsetComp G i L).filter (G.Adj u)).card) + 2 =
      2 * (closedBallFinsetComp G i L).card) :
    (G.closedBallGraph i L).IsTree := by
  classical
  let S := closedBallFinsetComp G i L
  have hmem : ∀ x : V, x ∈ S ↔ x ∈ G.closedBallSet i L := by
    intro x
    rw [← mem_closedBallFinset_iff_mem_closedBallSet G, closedBallFinset_eq_comp]
  let e : ↥S ≃ G.closedBallSet i L := Equiv.subtypeEquivRight hmem
  let iso : G.induce (S : Set V) ≃g G.closedBallGraph i L :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hdeg_sum :
      ∑ u : ↥S, (G.induce (S : Set V)).degree u =
        ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    calc
      ∑ u : ↥S, (G.induce (S : Set V)).degree u =
          ∑ u : ↥S, (S.filter (G.Adj u.1)).card := by
        refine sum_congr rfl fun u _ ↦ ?_
        rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree]
        refine card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hv
          exact mem_filter.mpr ⟨v.2, hv⟩
        · intro a _ b _ hEq
          exact Subtype.ext hEq
        · intro w hw
          rcases mem_filter.mp hw with ⟨hwS, hadj⟩
          exact ⟨⟨w, hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
      _ = ∑ u ∈ S, (S.filter (G.Adj u)).card := sum_coe_sort S (fun u ↦ (S.filter (G.Adj u)).card)
  have hedge_sum :
      2 * (G.induce (S : Set V)).edgeFinset.card = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
    exact hdeg_sum
  have hcard' : ∑ u ∈ S, (S.filter (G.Adj u)).card + 2 = 2 * S.card := hcard
  have hedge_card : (G.induce (S : Set V)).edgeFinset.card + 1 = S.card := by
    omega
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_closedBallGraph G i L, ?_⟩
  rw [Nat.card_congr iso.mapEdgeSet.symm, Nat.card_congr e.symm,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hfin : Fintype.card (G.induce (S : Set V)).edgeSet =
      (G.induce (S : Set V)).edgeFinset.card :=
    (Set.toFinset_card (G.induce (S : Set V)).edgeSet).symm
  rw [hfin]
  exact hedge_card

end TreeProofHelper

section MainTheoremWitnesses

/-- A non-constant linear signal on `SimpleGraph.pathGraph 3`. -/
noncomputable def path3SmoothSignal (i : Fin 3) : ℝ :=
  (i.val : ℝ) / 2

theorem path3SmoothSignal_def (i : Fin 3) :
    path3SmoothSignal i = (i.val : ℝ) / 2 := by
  rfl

theorem isGraphSageSmooth_path3SmoothSignal :
    IsGraphSageSmooth (pathGraph 3) path3SmoothSignal (1 / 2 : ℝ) := by
  rw [isGraphSageSmooth_def]
  intro i j hadj
  rw [path3SmoothSignal_def, path3SmoothSignal_def]
  fin_cases i <;> fin_cases j <;> revert hadj <;>
    simp [SimpleGraph.pathGraph_adj] <;> norm_num

theorem isGCNSmooth_path3SmoothSignal :
    IsGCNSmooth (pathGraph 3) path3SmoothSignal (1 : ℝ) := by
  rw [isGCNSmooth_def]
  intro i j hadj
  have hi_ge : (1 : ℝ) ≤ Real.sqrt (((pathGraph 3).degree i : ℝ) + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (((pathGraph 3).degree i : ℝ) + 1) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hj_ge : (1 : ℝ) ≤ Real.sqrt (((pathGraph 3).degree j : ℝ) + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (((pathGraph 3).degree j : ℝ) + 1) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hi_nonneg : 0 ≤ path3SmoothSignal i := by
    rw [path3SmoothSignal_def]
    positivity
  have hj_nonneg : 0 ≤ path3SmoothSignal j := by
    rw [path3SmoothSignal_def]
    positivity
  have hi_le : path3SmoothSignal i ≤ 1 := by
    rw [path3SmoothSignal_def]
    have hlt : (i.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith
  have hj_le : path3SmoothSignal j ≤ 1 := by
    rw [path3SmoothSignal_def]
    have hlt : (j.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith
  have h1 : 0 ≤ path3SmoothSignal i / Real.sqrt (((pathGraph 3).degree i : ℝ) + 1) :=
    div_nonneg hi_nonneg (by positivity)
  have h2 : 0 ≤ path3SmoothSignal j / Real.sqrt (((pathGraph 3).degree j : ℝ) + 1) :=
    div_nonneg hj_nonneg (by positivity)
  have h1_le : path3SmoothSignal i / Real.sqrt (((pathGraph 3).degree i : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hi_le.trans hi_ge)
  have h2_le : path3SmoothSignal j / Real.sqrt (((pathGraph 3).degree j : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hj_le.trans hj_ge)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Joint non-vacuity witness for Theorem 1 (GraphSAGE $P = S$) on the non-regular graph
`SimpleGraph.pathGraph 3`, non-constant signal `path3SmoothSignal`, nontrivial weight `W = 1 / 2`,
depth `L = 1`, and the canonical noise space on `Fin 3 × Bool`. -/
theorem thm_main_graphSage_path3_witness :
    let : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 3)) :=
      isProbabilityMeasure_canonicalNoiseMeasure (Fin 3)
    IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure (Fin 3)) (canonicalNoiseVec (Fin 3)) ∧
      IsGraphSageSmooth (pathGraph 3) path3SmoothSignal (1 / 2 : ℝ) ∧
      (1 / (Fintype.card (Fin 3) : ℝ)) *
          ∫ ω, ‖WithLp.toLp 2 ((1 / 2 : ℝ) • ((graphSageOp (pathGraph 3) ^ 1) *ᵥ
            responseVec path3SmoothSignal (canonicalNoiseVec (Fin 3)) ω) -
              path3SmoothSignal)‖ ^ 2 ∂(canonicalNoiseMeasure (Fin 3)) ≤
        (biasS path3SmoothSignal (1 / 2 : ℝ) 1 (1 / 2 : ℝ)) ^ 2 +
          (1 / 2 : ℝ) ^ 2 *
            (‖graphSageOp (pathGraph 3) ^ 1‖ ^ 2 / (Fintype.card (Fin 3) : ℝ)) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 3)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 3)
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 3)
  exact ⟨hε, isGraphSageSmooth_path3SmoothSignal,
    thm_main_graphSage (pathGraph 3) hε isGraphSageSmooth_path3SmoothSignal (by norm_num) 1
      (1 / 2 : ℝ)⟩

/-- Joint non-vacuity witness for Theorem 1 (GCN $P = T$) on `SimpleGraph.pathGraph 3`,
`path3SmoothSignal`, `W = 1 / 2`, `L = 1`, and the canonical noise space on `Fin 3 × Bool`. -/
theorem thm_main_gcn_path3_witness :
    let : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 3)) :=
      isProbabilityMeasure_canonicalNoiseMeasure (Fin 3)
    IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure (Fin 3)) (canonicalNoiseVec (Fin 3)) ∧
      IsGCNSmooth (pathGraph 3) path3SmoothSignal (1 : ℝ) ∧
      (1 / (Fintype.card (Fin 3) : ℝ)) *
          ∫ ω, ‖WithLp.toLp 2 ((1 / 2 : ℝ) • ((gcnOp (pathGraph 3) ^ 1) *ᵥ
            responseVec path3SmoothSignal (canonicalNoiseVec (Fin 3)) ω) -
              path3SmoothSignal)‖ ^ 2 ∂(canonicalNoiseMeasure (Fin 3)) ≤
        (biasT (pathGraph 3) path3SmoothSignal (1 : ℝ) 1 (1 / 2 : ℝ)) ^ 2 +
          (1 / 2 : ℝ) ^ 2 *
            (‖gcnOp (pathGraph 3) ^ 1‖ ^ 2 / (Fintype.card (Fin 3) : ℝ)) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 3)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 3)
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 3)
  exact ⟨hε, isGCNSmooth_path3SmoothSignal,
    thm_main_gcn (pathGraph 3) hε isGCNSmooth_path3SmoothSignal (by norm_num) 1 (1 / 2 : ℝ)⟩

/-- Joint non-vacuity witness for Theorem 2 on `SimpleGraph.pathGraph 3`, `path3SmoothSignal`,
`L = 1`, and the canonical noise space on `Fin 3 × Bool`. -/
theorem thm_main2_path3_witness :
    let : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 3)) :=
      isProbabilityMeasure_canonicalNoiseMeasure (Fin 3)
    IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure (Fin 3)) (canonicalNoiseVec (Fin 3)) ∧
      IsGraphSageSmooth (pathGraph 3) path3SmoothSignal (1 / 2 : ℝ) ∧
      (1 / (Fintype.card (Fin 3) : ℝ)) *
          ∫ ω, ‖WithLp.toLp 2 (localAvgEstimator (pathGraph 3) 1
            (responseVec path3SmoothSignal (canonicalNoiseVec (Fin 3)) ω) -
              path3SmoothSignal)‖ ^ 2 ∂(canonicalNoiseMeasure (Fin 3)) ≤
        (1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 +
          (1 / (Fintype.card (Fin 3) : ℝ)) *
            ∑ i : Fin 3, (1 / (((pathGraph 3).closedBallFinset i 1).card : ℝ)) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 3)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 3)
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 3)
  refine ⟨hε, isGraphSageSmooth_path3SmoothSignal, ?_⟩
  simpa using thm_main2 (pathGraph 3) hε isGraphSageSmooth_path3SmoothSignal (by norm_num) 1

end MainTheoremWitnesses

section TreeWitnesses

/-- At depth $L = 0$, the $3$-vertex path graph `pathGraph 3` around root `1` satisfies
`IsLocallyRootedTree` with degree $d = 2$. -/
theorem isLocallyRootedTree_path3Graph_zero :
    IsLocallyRootedTree (pathGraph 3) 0 (1 : Fin 3) 2 where
  isTree_induce := by
    have : Subsingleton ((pathGraph 3).closedBallSet (1 : Fin 3) 0) :=
      closedBallGraph_zero_subsingleton (pathGraph 3) 1
    have : Nonempty ((pathGraph 3).closedBallSet (1 : Fin 3) 0) :=
      ⟨(pathGraph 3).closedBallRoot 1 0⟩
    exact IsTree.of_subsingleton
  degree_eq := by
    intro v hv
    rw [SimpleGraph.closedBallFinset_zero, mem_singleton] at hv
    subst hv
    decide

/-- At depth $L = 1$, `cycleGraph 4` around root `0` satisfies `IsLocallyRootedTree` with
degree $d = 2$. -/
theorem isLocallyRootedTree_cycle4Graph_one :
    IsLocallyRootedTree (cycleGraph 4) 1 (0 : Fin 4) 2 where
  isTree_induce := isTree_closedBallGraph_of_comp (cycleGraph 4) (by decide)
  degree_eq := by
    intro v _
    exact cycleGraph_degree_three_le

/-- At depth $L = 2$, `cycleGraph 7` around root `0` satisfies `IsLocallyRootedTree` with
degree $d = 2$ (a genuine $5$-vertex path ball $5 - 6 - 0 - 1 - 2$). -/
theorem isLocallyRootedTree_cycle7Graph_two :
    IsLocallyRootedTree (cycleGraph 7) 2 (0 : Fin 7) 2 where
  isTree_induce := isTree_closedBallGraph_of_comp (cycleGraph 7) (by decide)
  degree_eq := by
    intro v _
    exact cycleGraph_degree_three_le

/-- Joint non-vacuity witness for Proposition 1 (`prop_tree_structure`) at $L = 2, d = 2$ on
`SimpleGraph.cycleGraph 7` and the canonical noise process on `Fin 7 × Bool`. -/
theorem prop_tree_structure_cycle7_two_witness :
    let : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 7)) :=
      isProbabilityMeasure_canonicalNoiseMeasure (Fin 7)
    IsLocallyRootedTree (cycleGraph 7) 2 (0 : Fin 7) 2 ∧
      IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure (Fin 7)) (canonicalNoiseVec (Fin 7)) ∧
      ∫ ω, (((graphSageOp (cycleGraph 7) ^ 2) *ᵥ
          canonicalNoiseVec (Fin 7) ω) (0 : Fin 7)) ^ 2 ∂(canonicalNoiseMeasure (Fin 7)) ≤
        4 * ((2 : ℝ) + 1) ^ (-(2 : ℤ)) * ((2 : ℝ) + 1) * (3 : ℝ) ^ (2 * 2) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 7)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 7)
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 7)
  exact ⟨isLocallyRootedTree_cycle7Graph_two, hε,
    prop_tree_structure hε isLocallyRootedTree_cycle7Graph_two⟩

@[instance_reducible]
private def k33AdjDec : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))

/-- At depth $L = 1$, the complete bipartite graph `completeBipartiteGraph (Fin 3) (Fin 3)`
($K_{3,3}$) around `Sum.inl 0` induces a $4$-vertex star $K_{1,3}$ and has uniform degree $d = 3$,
witnessing `IsLocallyRootedTree` with branching degree $d = 3 > 2$. -/
theorem exists_isLocallyRootedTree_k33_one :
    ∃ (_ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj),
      IsLocallyRootedTree (completeBipartiteGraph (Fin 3) (Fin 3)) 1 (Sum.inl 0) 3 := by
  refine ⟨k33AdjDec, ?_⟩
  refine @IsLocallyRootedTree.mk _ _ (completeBipartiteGraph (Fin 3) (Fin 3)) k33AdjDec 1
    (Sum.inl 0) 3 ?_ ?_
  · exact @isTree_closedBallGraph_of_comp _ _ _ (completeBipartiteGraph (Fin 3) (Fin 3))
      k33AdjDec (Sum.inl 0) 1 (by decide)
  · intro v _
    rcases v with v | v <;> fin_cases v <;> decide

/-- Joint non-vacuity witness for Proposition 1' (`prop_tree_structure_gcn`) at branching degree
$d = 3$, depth $L = 1$, on `completeBipartiteGraph (Fin 3) (Fin 3)` and the canonical noise process
on `(Fin 3 ⊕ Fin 3) × Bool`. -/
theorem prop_tree_structure_gcn_k33_one_witness :
    let : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 3 ⊕ Fin 3)) :=
      isProbabilityMeasure_canonicalNoiseMeasure (Fin 3 ⊕ Fin 3)
    ∃ (_ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj),
      IsLocallyRootedTree (completeBipartiteGraph (Fin 3) (Fin 3)) 1 (Sum.inl 0) 3 ∧
      IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure (Fin 3 ⊕ Fin 3))
        (canonicalNoiseVec (Fin 3 ⊕ Fin 3)) ∧
      ∫ ω, (((gcnOp (completeBipartiteGraph (Fin 3) (Fin 3)) ^ 1) *ᵥ
          canonicalNoiseVec (Fin 3 ⊕ Fin 3) ω) (Sum.inl 0)) ^ 2
          ∂(canonicalNoiseMeasure (Fin 3 ⊕ Fin 3)) ≤
        4 * ((3 : ℝ) + 1) ^ (-(1 : ℤ)) * ((1 : ℝ) + 1) * (3 : ℝ) ^ (2 * 1) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 3 ⊕ Fin 3)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 3 ⊕ Fin 3)
  have : MeasurableSingletonClass (Fin 3 ⊕ Fin 3) := ⟨fun x ↦ by
    rcases x with a | b
    · refine ⟨?_, ?_⟩
      · exact (by simp : MeasurableSet (Sum.inl ⁻¹' ({Sum.inl a} : Set (Fin 3 ⊕ Fin 3))))
      · exact (by simp : MeasurableSet (Sum.inr ⁻¹' ({Sum.inl a} : Set (Fin 3 ⊕ Fin 3))))
    · refine ⟨?_, ?_⟩
      · exact (by simp : MeasurableSet (Sum.inl ⁻¹' ({Sum.inr b} : Set (Fin 3 ⊕ Fin 3))))
      · exact (by simp : MeasurableSet (Sum.inr ⁻¹' ({Sum.inr b} : Set (Fin 3 ⊕ Fin 3))))⟩
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 3 ⊕ Fin 3)
  rcases exists_isLocallyRootedTree_k33_one with ⟨hdec, htree⟩
  let : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := hdec
  refine ⟨hdec, htree, hε, ?_⟩
  simpa using prop_tree_structure_gcn hε htree

end TreeWitnesses

section SlowDecayAndCycleWitnesses

/-- A $6$-vertex graph (`Fin 6`) where vertex `0` has degree $4$ (connected to `1, 2, 3, 4`) and
vertex `4` connects to `5` (`degree 4 = 2 ≤ 3`), witnessing Propositions 2 and 2' along the
length-$2$ walk `0 → 4 → 5`. -/
def starTail6Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v ↦ (u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (u = 4 ∧ v = 5)

theorem starTail6Graph_adj (u v : Fin 6) :
    starTail6Graph.Adj u v ↔
      u ≠ v ∧ ((u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (u = 4 ∧ v = 5) ∨
        (v = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4) ∨ (v = 4 ∧ u = 5)) := by
  rw [starTail6Graph, SimpleGraph.fromRel_adj]
  tauto

instance : DecidableRel starTail6Graph.Adj := fun u v ↦
  decidable_of_iff _ (starTail6Graph_adj u v).symm

private def starTail6Walk : starTail6Graph.Walk (0 : Fin 6) (5 : Fin 6) :=
  Walk.cons (by decide : starTail6Graph.Adj 0 4)
    (Walk.cons (by decide : starTail6Graph.Adj 4 5) Walk.nil)

/-- Joint non-vacuity witness for Proposition 2 (`prop_tree_structure_slow_of_walk`) at root degree
$d = 4$, depth $L = 2$, on `starTail6Graph` with `canonicalNoiseMeasure (Fin 6)`. -/
theorem prop_tree_structure_slow_starTail6_witness :
    let : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 6)) :=
      isProbabilityMeasure_canonicalNoiseMeasure (Fin 6)
    starTail6Graph.degree 0 = 4 ∧
      IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure (Fin 6)) (canonicalNoiseVec (Fin 6)) ∧
      ((4 : ℝ) + 1) ^ (-(2 : ℤ)) * (4 : ℝ) ^ (2 - 2 * (2 : ℤ)) ≤
        ∫ ω, (((graphSageOp starTail6Graph ^ 2) *ᵥ
          canonicalNoiseVec (Fin 6) ω) (0 : Fin 6)) ^ 2 ∂(canonicalNoiseMeasure (Fin 6)) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 6)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 6)
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 6)
  have hdeg0 : starTail6Graph.degree 0 = 4 := by decide
  have hlen : starTail6Walk.length = 2 := rfl
  have hinter : ∀ k : ℕ, 0 < k → k < 2 → starTail6Graph.degree (starTail6Walk.getVert k) ≤ 3 := by
    intro k hk0 hk2
    have hk1 : k = 1 := by omega
    subst hk1
    change starTail6Graph.degree 4 ≤ 3
    decide
  refine ⟨hdeg0, hε, ?_⟩
  simpa using prop_tree_structure_slow_of_walk starTail6Graph hε (L := 2) (by decide)
    starTail6Walk hlen hdeg0 hinter

/-- Joint non-vacuity witness for Proposition 2' (`prop_tree_structure_slow_gcn_of_walk`) at root
degree $d = 4$, endpoint degree $1$, depth $L = 2$, on `starTail6Graph`. -/
theorem prop_tree_structure_slow_gcn_starTail6_witness :
    let : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 6)) :=
      isProbabilityMeasure_canonicalNoiseMeasure (Fin 6)
    starTail6Graph.degree 0 = 4 ∧ starTail6Graph.degree 5 = 1 ∧
      IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure (Fin 6)) (canonicalNoiseVec (Fin 6)) ∧
      (4 : ℝ) ^ (2 - 2 * (2 : ℤ)) /
          (((4 : ℝ) + 1) * ((starTail6Graph.degree (5 : Fin 6) : ℝ) + 1)) ≤
        ∫ ω, (((gcnOp starTail6Graph ^ 2) *ᵥ
          canonicalNoiseVec (Fin 6) ω) (0 : Fin 6)) ^ 2 ∂(canonicalNoiseMeasure (Fin 6)) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 6)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 6)
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 6)
  have hdeg0 : starTail6Graph.degree 0 = 4 := by decide
  have hdeg5 : starTail6Graph.degree 5 = 1 := by decide
  have hlen : starTail6Walk.length = 2 := rfl
  have hinter : ∀ k : ℕ, 0 < k → k < 2 → starTail6Graph.degree (starTail6Walk.getVert k) ≤ 3 := by
    intro k hk0 hk2
    have hk1 : k = 1 := by omega
    subst hk1
    change starTail6Graph.degree 4 ≤ 3
    decide
  refine ⟨hdeg0, hdeg5, hε, ?_⟩
  simpa using prop_tree_structure_slow_gcn_of_walk starTail6Graph hε (L := 2) (by decide)
    starTail6Walk hlen hdeg0 hinter

/-- The canonical $3$-cycle graph `SimpleGraph.cycleGraph 3` satisfies `HasAttachedCycle` at vertex
$0$ with cycle length $r = 3$. -/
theorem hasAttachedCycle_cycle3Graph :
    HasAttachedCycle (cycleGraph 3) (0 : Fin 3) 3 := by
  rw [hasAttachedCycle_def]
  refine ⟨le_rfl, Function.Embedding.refl (Fin 3), rfl, ?_, ?_⟩
  · intro k
    fin_cases k <;> decide
  · intro k _
    exact cycleGraph_degree_three_le

/-- A $4$-vertex lollipop graph on `Fin 4`: the $3$-cycle `{0, 1, 2}` attached at vertex `0` to
the remainder `{0, 3}`, so `(H \ {0}).Nonempty` and `degree 0 = 3`. -/
def lollipop4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦ (u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3)

theorem lollipop4Graph_adj (u v : Fin 4) :
    lollipop4Graph.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3) ∨ (v = 0 ∧ u = 3)) := by
  rw [lollipop4Graph, SimpleGraph.fromRel_adj]
  tauto

instance : DecidableRel lollipop4Graph.Adj := fun u v ↦
  decidable_of_iff _ (lollipop4Graph_adj u v).symm

/-- Cycle vertex set `{0, 1, 2}` of `lollipop4Graph`. -/
def lollipop4CycleSet : Set (Fin 4) := {v | v.val < 3}

theorem lollipop4CycleSet_def : lollipop4CycleSet = {v : Fin 4 | v.val < 3} := by
  rfl

/-- Remainder vertex set `{0, 3}` of `lollipop4Graph`. -/
def lollipop4RemainderSet : Set (Fin 4) := {0, 3}

theorem lollipop4RemainderSet_def : lollipop4RemainderSet = ({0, 3} : Set (Fin 4)) := by
  rfl

private def lollipop4CycleIso : cycleGraph 3 ≃g lollipop4Graph.induce lollipop4CycleSet where
  toFun k := ⟨⟨k.val, by omega⟩, by rw [lollipop4CycleSet_def]; exact k.isLt⟩
  invFun v := ⟨v.1.val, by
    let x : Fin 4 := v.1
    have hx : x ∈ lollipop4CycleSet := v.2
    rw [lollipop4CycleSet_def] at hx
    exact hx⟩
  left_inv k := Fin.ext rfl
  right_inv v := Subtype.ext (Fin.ext rfl)
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

/-- The $4$-vertex lollipop graph `lollipop4Graph` decomposes into an induced $3$-cycle on
`{0, 1, 2}` and remainder `{0, 3}` (with `3 ∈ H \ {0}`), hence satisfies `HasAttachedCycle` at
vertex `0` with `degree 0 = 3`. -/
theorem hasAttachedCycle_lollipop4Graph :
    lollipop4Graph.degree 0 = 3 ∧
      (3 : Fin 4) ∈ lollipop4RemainderSet \ {0} ∧
      HasAttachedCycle lollipop4Graph (0 : Fin 4) 3 := by
  refine ⟨by decide, by simp [lollipop4RemainderSet_def], ?_⟩
  refine hasAttachedCycle_of_decomposition (C := lollipop4CycleSet) (H := lollipop4RemainderSet)
    le_rfl ?_ ?_ ?_ ⟨lollipop4CycleIso⟩
  · ext v
    fin_cases v <;> simp [lollipop4CycleSet_def, lollipop4RemainderSet_def]
  · ext v
    fin_cases v <;> simp [lollipop4CycleSet_def, lollipop4RemainderSet_def]
  · intro u hu v hv hadj
    fin_cases u <;> fin_cases v <;>
      simp [lollipop4CycleSet_def, lollipop4RemainderSet_def] at hu hv <;>
      revert hadj <;> decide

/-- Joint non-vacuity witness for Proposition 3 (`prop_circle_lem`) on `lollipop4Graph` at
$i = 0$, $r = 3$, $L = 1$ (with `degree 0 = 3`) and `canonicalNoiseMeasure (Fin 4)`. -/
theorem prop_circle_lem_lollipop4_witness :
    let : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 4)) :=
      isProbabilityMeasure_canonicalNoiseMeasure (Fin 4)
    lollipop4Graph.degree 0 = 3 ∧
      IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure (Fin 4)) (canonicalNoiseVec (Fin 4)) ∧
      (3 / (((lollipop4Graph.degree (0 : Fin 4) : ℝ) + 1) * ((3 : ℝ) - 1))) ^ 2 *
          (3 / 2 : ℝ) ^ (-(2 * (1 : ℤ))) ≤
        ∫ ω, (((graphSageOp lollipop4Graph ^ 1) *ᵥ
          canonicalNoiseVec (Fin 4) ω) (0 : Fin 4)) ^ 2 ∂(canonicalNoiseMeasure (Fin 4)) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 4)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 4)
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 4)
  refine ⟨hasAttachedCycle_lollipop4Graph.1, hε, ?_⟩
  simpa using prop_circle_lem hε hasAttachedCycle_lollipop4Graph.2.2 (L := 1) le_rfl

/-- Joint non-vacuity witness for Proposition 3' (`prop_circle_lem_gcn`) on `lollipop4Graph` at
$i = 0$, $r = 3$, $L = 1$ and `canonicalNoiseMeasure (Fin 4)`. -/
theorem prop_circle_lem_gcn_lollipop4_witness :
    let : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 4)) :=
      isProbabilityMeasure_canonicalNoiseMeasure (Fin 4)
    lollipop4Graph.degree 0 = 3 ∧
      IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure (Fin 4)) (canonicalNoiseVec (Fin 4)) ∧
      3 / (((lollipop4Graph.degree (0 : Fin 4) : ℝ) + 1) * ((3 : ℝ) - 1) ^ 2) *
          (3 / 2 : ℝ) ^ (-(2 * (1 : ℤ))) ≤
        ∫ ω, (((gcnOp lollipop4Graph ^ 1) *ᵥ
          canonicalNoiseVec (Fin 4) ω) (0 : Fin 4)) ^ 2 ∂(canonicalNoiseMeasure (Fin 4)) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 4)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 4)
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 4)
  refine ⟨hasAttachedCycle_lollipop4Graph.1, hε, ?_⟩
  simpa using prop_circle_lem_gcn hε hasAttachedCycle_lollipop4Graph.2.2 (L := 1) le_rfl

end SlowDecayAndCycleWitnesses

end Papers.arxiv_2410_20068
