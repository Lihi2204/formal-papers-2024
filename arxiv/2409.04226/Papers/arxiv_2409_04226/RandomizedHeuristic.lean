module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Dijkstra, Andrei Gagarin, Padraig
   Corcoran, Rhyd Lewis, "Greedy and randomized heuristics for optimization of k-domination
   models in digraphs and road networks", arXiv:2409.04226 (v1),
   https://arxiv.org/abs/2409.04226v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.KDomination.ProbabilisticBound
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Papers.arxiv_2409_04226.ErdosRenyiAndExperiments
public import Papers.arxiv_2409_04226.GreedyHeuristics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Upper Bound, Tuned Inclusion Probability, and Randomized Heuristic

This module formalizes Section 3.2, the multi-trial randomized heuristic design from Section 4,
and the in-degree parameter clamping and concrete Birmingham sample witnesses from Section 4.3 of
Dijkstra, Gagarin, Corcoran, and Lewis (`arXiv:2409.04226v1`):

1. **Simple-graph vs. digraph minimum-degree asymmetry and Theorem 1**:
   the simple-graph identity `G.minDegree = G.toDigraph.minOutDegree = G.toDigraph.minInDegree`
   (`simpleGraph_minOutDegree_toDigraph_eq_minDegree`, `simpleGraph_minDegree_toDigraph_eq`), a
   loopless `Fin 3` digraph witness `exists_loopless_digraph_minInDegree_ne_minOutDegree` with
   `δ⁻ = 0 ≠ 1 = δ⁺`, and the simple-graph probabilistic bound
   `simpleGraph_kDominationNumber_le_probBound`.
2. **Theorem 2 and explicit proof decomposition**:
   the binomial inequality and rearrangement `probBound_binom_le_binom_mul`, the binomial-theorem
   layer sum `probBound_binomial_sum_eq`, the exact `setBernoulli` layer probability
   `setBernoulli_inNbrSubset_layer_prob`, the uncovered-vertex layer inclusion
   `not_kCoveredSet_subset_iUnion_layer`, and the optimized bound
   `digraph_kDominationNumber_le_probBound`.
3. **Eq. (1) tuned inclusion probability `p(x)` and `§4.3` parameter clamping**:
   `tunedProb`, equivalence `tunedProb_natCast_eq_probDomOptimalProb` with
   `Digraph.probDomOptimalProb`, the boundary identity `tunedProb_eq_at_k`, interval membership
   `tunedProb_mem_Ioo`, the clamped in-degree parameter `tunedParam k x = max x k`, unit-interval
   coercion `tunedProbUnit`, and parameter-range verification `tunedProb_degreeParams_mem_Ioo`
   for `δ⁻`, `d⁻_ave`, `d⁻_med`, and `Δ⁻`.
4. **Algorithm 5, boundary laws, best-of-`T` trials, and Birmingham witness**:
   `randomizedHeuristicRun` combining initial selection with `twoCriteriaGreedyFrom` (`TCG` +
   `MDS`), `randomizedHeuristicMeasure` as the pushforward of `setBernoulli Set.univ p`,
   probability-measure and almost-sure minimality theorems, deterministic Dirac boundary laws at
   `p = 0`, `p = 1`, and `k = 0`, minimum-cardinality multi-trial selection `bestOfTrials` and
   `bestOfTenTrials` (`T = 10`), and `birminghamSample_randomized_witness` on
   `(reachabilityDigraph birminghamSampleNetwork 3).reverse`.

## Main declarations

- `simpleGraph_minOutDegree_toDigraph_eq_minDegree`, `simpleGraph_minDegree_toDigraph_eq`,
  `exists_loopless_digraph_minInDegree_ne_minOutDegree`,
  `simpleGraph_kDominationNumber_le_probBound`
- `probBound_binom_le_binom_mul`, `probBound_binomial_sum_eq`,
  `setBernoulli_inNbrSubset_layer_prob`, `not_kCoveredSet_subset_iUnion_layer`,
  `digraph_kDominationNumber_le_probBound`
- `tunedProb`, `tunedProb_natCast_eq_probDomOptimalProb`, `tunedProb_eq_at_k`,
  `tunedProb_mem_Ioo`, `tunedParam`, `tunedProb_tunedParam_mem_Ioo`, `tunedProbUnit`,
  `tunedProbUnit_coe_eq`, `tunedProbUnit_coe_eq_of_le`, `tunedProb_degreeParams_mem_Ioo`
- `randomizedHeuristicRun`, `randomizedHeuristicRun_empty`, `randomizedHeuristicRun_univ`,
  `isMinimalKDominatingFinset_randomizedHeuristicRun`, `randomizedHeuristicMeasure`,
  `instIsProbabilityMeasureRandomizedHeuristicMeasure`,
  `ae_isMinimalKDominatingFinset_randomizedHeuristicMeasure`,
  `randomizedHeuristicMeasure_zero`, `randomizedHeuristicMeasure_one`,
  `randomizedHeuristicMeasure_k_zero`, `bestOfTrials`, `bestOfTenTrials`,
  `birminghamSample_randomized_witness`

## Source correspondence

- `DiGraphs_v14a_arXiv.tex`:
  - Section 3.2.1 (*Using the probabilistic method*), Theorem 1, degree
    symmetry remark, and Theorem 2:
    `simpleGraph_minOutDegree_toDigraph_eq_minDegree`, `simpleGraph_minDegree_toDigraph_eq`,
    `exists_loopless_digraph_minInDegree_ne_minOutDegree`,
    `simpleGraph_kDominationNumber_le_probBound`, `probBound_binom_le_binom_mul`,
    `probBound_binomial_sum_eq`, `setBernoulli_inNbrSubset_layer_prob`,
    `not_kCoveredSet_subset_iUnion_layer`, `digraph_kDominationNumber_le_probBound`.
  - Section 3.2.2 (*Combining and tuning the randomized and greedy heuristics*), Algorithm 5,
    and Eq. (1):
    `tunedProb`, `tunedProb_natCast_eq_probDomOptimalProb`, `tunedProb_eq_at_k`,
    `tunedProb_mem_Ioo`, `tunedParam`, `tunedProb_tunedParam_mem_Ioo`, `tunedProbUnit`,
    `tunedProbUnit_coe_eq`, `tunedProbUnit_coe_eq_of_le`, `tunedProb_degreeParams_mem_Ioo`,
    `randomizedHeuristicRun`, `isMinimalKDominatingFinset_randomizedHeuristicRun`,
    `randomizedHeuristicMeasure`, `ae_isMinimalKDominatingFinset_randomizedHeuristicMeasure`,
    `randomizedHeuristicMeasure_zero`, `randomizedHeuristicMeasure_one`,
    `randomizedHeuristicMeasure_k_zero`.
  - Section 4 (`T = 10` trials) and Section 4.3 (parameter clamping and Birmingham road networks):
    `bestOfTrials`, `bestOfTenTrials`, `birminghamSample_randomized_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_04226

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### 1. Simple-Graph Degree Symmetry, Digraph Asymmetry, and Theorem 1 -/

section SimpleGraphSymmetryAndThm1

/-- The minimum out-degree of the bidirected digraph `G.toDigraph` equals `G.minDegree`. -/
theorem simpleGraph_minOutDegree_toDigraph_eq_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.minOutDegree = G.minDegree := by
  calc
    G.toDigraph.minOutDegree
        = G.toDigraph.reverse.minOutDegree := by rw [G.reverse_toDigraph]
    _ = G.toDigraph.minInDegree := Digraph.minOutDegree_reverse G.toDigraph
    _ = G.minDegree := G.minInDegree_toDigraph_eq_minDegree

/-- For a finite simple graph `G`, `G.minDegree`, `G.toDigraph.minOutDegree`, and
`G.toDigraph.minInDegree` all coincide. -/
theorem simpleGraph_minDegree_toDigraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.minDegree = G.toDigraph.minOutDegree ∧
      G.toDigraph.minOutDegree = G.toDigraph.minInDegree :=
  ⟨(simpleGraph_minOutDegree_toDigraph_eq_minDegree G).symm,
    (simpleGraph_minOutDegree_toDigraph_eq_minDegree G).trans
      G.minInDegree_toDigraph_eq_minDegree.symm⟩

private def asymmDegAdj (u v : Fin 3) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

private instance : DecidableRel asymmDegAdj := fun u v ↦ by
  dsimp [asymmDegAdj]
  infer_instance

/-- Explicit witness on `Fin 3` of a loopless digraph whose minimum in-degree and minimum
out-degree differ (`δ⁻(D) = 0 ≠ 1 = δ⁺(D)`), separating general digraphs from bidirected simple
graphs. -/
theorem exists_loopless_digraph_minInDegree_ne_minOutDegree :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.minInDegree ≠ D.minOutDegree := by
  let D : Digraph (Fin 3) := ⟨asymmDegAdj⟩
  have hloop : D.IsLoopless := by
    rw [Digraph.isLoopless_iff]
    intro v
    fin_cases v <;> decide
  have hin0 : D.inDegree 0 = 0 := by
    rw [Digraph.inDegree_eq_zero_iff]
    intro u
    fin_cases u <;> decide
  have hminIn : D.minInDegree = 0 :=
    Nat.eq_zero_of_le_zero ((D.minInDegree_le 0).trans_eq hin0)
  have hout : ∀ v : Fin 3, 1 ≤ D.outDegree v := by
    intro v
    rw [Nat.succ_le_iff, Digraph.outDegree_pos_iff]
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
  have hminOut : 1 ≤ D.minOutDegree := Digraph.le_minOutDegree_iff.mpr hout
  refine ⟨D, hloop, ?_⟩
  omega

/-- Probabilistic upper bound on the $k$-domination number $\gamma_k(G)$ of a finite simple graph
$G$ with $1 \le k \le \delta(G)$. -/
theorem simpleGraph_kDominationNumber_le_probBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ G.minDegree) :
    (G.kDominationNumber k : ℝ) ≤
      (1 - ((G.minDegree - k + 1 : ℕ) : ℝ) /
        (((G.minDegree.choose (k - 1) : ℝ) ^
            (1 / ((G.minDegree - k + 1 : ℕ) : ℝ))) *
          ((1 + ((G.minDegree - k + 1 : ℕ) : ℝ)) ^
            (1 + 1 / ((G.minDegree - k + 1 : ℕ) : ℝ))))) *
        (Fintype.card V : ℝ) :=
  G.kDominationNumber_le_probBound hk1 hkδ

end SimpleGraphSymmetryAndThm1

/-! ### 2. Theorem 2 and Paper Proof Decomposition -/

section DigraphProbabilisticBound

/-- Binomial bound and identity for `1 ≤ k ≤ δ` and `m < k`:
`δ.choose m ≤ (δ - m).choose (δ - k + 1) * δ.choose m = δ.choose (k - 1) * (k - 1).choose m`. -/
theorem probBound_binom_le_binom_mul {δ k m : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ δ) (hmk : m < k) :
    δ.choose m ≤ ((δ - m).choose (δ - k + 1)) * δ.choose m ∧
      ((δ - m).choose (δ - k + 1)) * δ.choose m = δ.choose (k - 1) * (k - 1).choose m := by
  have hmk1 : m ≤ k - 1 := (Nat.le_sub_iff_add_le hk1).mpr hmk
  have hle_sub : δ - k + 1 ≤ δ - m := by omega
  refine ⟨Nat.le_mul_of_pos_left _ (Nat.choose_pos hle_sub), ?_⟩
  have hdiff : (δ - m) - (δ - k + 1) = k - 1 - m := by omega
  have hsymm : (δ - m).choose (k - 1 - m) = (δ - m).choose (δ - k + 1) := by
    rw [← hdiff]
    exact Nat.choose_symm hle_sub
  calc
    ((δ - m).choose (δ - k + 1)) * δ.choose m
        = δ.choose m * (δ - m).choose (k - 1 - m) := by rw [← hsymm, mul_comm]
    _ = δ.choose (k - 1) * (k - 1).choose m := (Nat.choose_mul hmk1).symm

/-- Binomial-theorem reduction: summing
`((k - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (δ - m + 1)` over `m < k` equals
`(1 - p) ^ (δ - k + 2)`. -/
theorem probBound_binomial_sum_eq {δ k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ δ) (p : ℝ) :
    ∑ m ∈ Finset.range k, ((k - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (δ - m + 1) =
      (1 - p) ^ (δ - k + 2) := by
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by rw [hk_eq]
  have hterm : ∀ m ∈ Finset.range ((k - 1) + 1),
      ((k - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (δ - m + 1) =
        (1 - p) ^ (δ - k + 2) *
          (p ^ m * (1 - p) ^ (k - 1 - m) * ((k - 1).choose m : ℝ)) := by
    intro m hm
    have hmk : m ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hexp : δ - m + 1 = (δ - k + 2) + (k - 1 - m) := by omega
    rw [hexp, pow_add]
    ring
  calc
    ∑ m ∈ Finset.range k, ((k - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (δ - m + 1)
        = ∑ m ∈ Finset.range ((k - 1) + 1),
            ((k - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (δ - m + 1) := by rw [hrange]
    _ = ∑ m ∈ Finset.range ((k - 1) + 1),
          (1 - p) ^ (δ - k + 2) *
            (p ^ m * (1 - p) ^ (k - 1 - m) * ((k - 1).choose m : ℝ)) :=
          Finset.sum_congr rfl hterm
    _ = (1 - p) ^ (δ - k + 2) *
          ∑ m ∈ Finset.range ((k - 1) + 1),
            p ^ m * (1 - p) ^ (k - 1 - m) * ((k - 1).choose m : ℝ) :=
          (Finset.mul_sum _ _ _).symm
    _ = (1 - p) ^ (δ - k + 2) * (p + (1 - p)) ^ (k - 1) := by
          rw [← add_pow p (1 - p) (k - 1)]
    _ = (1 - p) ^ (δ - k + 2) := by simp

private lemma mem_powersetCard_inter_disjoint_iff {V : Type*} [Fintype V] [DecidableEq V] {v : V}
    {S : Finset V} (m : ℕ) (X : Set V) :
    (v ∉ X ∧ (by classical exact (S ∩ X.toFinset).card) = m) ↔
      ∃ T ∈ S.powersetCard m,
        (T : Set V) ⊆ X ∧ Disjoint ((insert v (S \ T) : Finset V) : Set V) X := by
  classical
  constructor
  · rintro ⟨hvX, hcard⟩
    refine ⟨S ∩ X.toFinset, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hcard⟩,
      ?_, ?_⟩
    · intro u hu
      have hu' := Finset.mem_inter.mp (Finset.mem_coe.mp hu)
      exact Set.mem_toFinset.mp hu'.2
    · rw [Finset.coe_insert, Set.disjoint_insert_left]
      refine ⟨hvX, Set.disjoint_left.mpr fun u hu huX ↦ ?_⟩
      have hu' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)
      exact hu'.2 (Finset.mem_inter.mpr ⟨hu'.1, Set.mem_toFinset.mpr huX⟩)
  · rintro ⟨T, hT, hTX, hdisj⟩
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    rw [Finset.coe_insert, Set.disjoint_insert_left] at hdisj
    have hvX : v ∉ X := hdisj.1
    have hST_disj : Disjoint ((S \ T : Finset V) : Set V) X := hdisj.2
    have heq : S ∩ X.toFinset = T := by
      ext u
      simp only [Finset.mem_inter, Set.mem_toFinset]
      refine ⟨fun ⟨huS, huX⟩ ↦ ?_, fun huT ↦ ⟨hTS huT, hTX huT⟩⟩
      by_contra huT
      exact Set.disjoint_left.mp hST_disj
        (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨huS, huT⟩)) huX
    exact ⟨hvX, heq ▸ hTcard⟩

/-- Exact layer probability: for a fixed `δ`-subset `S ⊆ V` not containing `v` and any `m : ℕ`,
the `setBernoulli Set.univ p` probability of `{X | v ∉ X ∧ (S ∩ X.toFinset).card = m}` is
`δ.choose m * p ^ m * (1 - p) ^ (δ - m + 1)`. -/
theorem setBernoulli_inNbrSubset_layer_prob {V : Type*} [Fintype V] {v : V} {S : Finset V}
    {δ m : ℕ} (hvS : v ∉ S) (hScard : S.card = δ) (p : unitInterval) :
    (setBer((Set.univ : Set V), p)).real
        {X : Set V | v ∉ X ∧ (by classical exact (S ∩ X.toFinset).card) = m} =
      (δ.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1) := by
  classical
  let ℱ : Finset (Finset V) := S.powersetCard m
  let E : Finset V → Set (Set V) := fun T ↦
    {X : Set V | (T : Set V) ⊆ X ∧ Disjoint ((insert v (S \ T) : Finset V) : Set V) X}
  have hset_eq :
      {X : Set V | v ∉ X ∧ (by classical exact (S ∩ X.toFinset).card) = m} =
        ⋃ T ∈ ℱ, E T := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact mem_powersetCard_inter_disjoint_iff m X
  have hdisj : (ℱ : Set (Finset V)).PairwiseDisjoint E := by
    intro T₁ hT₁ T₂ hT₂ hne
    refine Set.disjoint_left.mpr fun X hX₁ hX₂ ↦ ?_
    obtain ⟨hT₁S, -⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT₁)
    obtain ⟨hT₂S, -⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT₂)
    have h1 : S ∩ X.toFinset = T₁ := by
      ext u
      simp only [Finset.mem_inter, Set.mem_toFinset]
      refine ⟨fun ⟨huS, huX⟩ ↦ ?_, fun huT ↦ ⟨hT₁S huT, hX₁.1 huT⟩⟩
      by_contra huT
      exact Set.disjoint_left.mp hX₁.2
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huS, huT⟩))) huX
    have h2 : S ∩ X.toFinset = T₂ := by
      ext u
      simp only [Finset.mem_inter, Set.mem_toFinset]
      refine ⟨fun ⟨huS, huX⟩ ↦ ?_, fun huT ↦ ⟨hT₂S huT, hX₂.1 huT⟩⟩
      by_contra huT
      exact Set.disjoint_left.mp hX₂.2
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huS, huT⟩))) huX
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ T ∈ ℱ, MeasurableSet (E T) := fun _ _ ↦ MeasurableSet.of_discrete
  have hterm : ∀ T ∈ ℱ, (setBer((Set.univ : Set V), p)).real (E T) =
      (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1) := fun T hT ↦ by
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hvT : v ∉ T := fun hv ↦ hvS (hTS hv)
    have hTC : Disjoint T (insert v (S \ T)) :=
      Finset.disjoint_insert_right.mpr ⟨hvT, disjoint_sdiff_self_right⟩
    have hCcard : (insert v (S \ T)).card = δ - m + 1 := by
      have hv_sdiff : v ∉ S \ T := fun hv ↦ hvS (Finset.mem_sdiff.mp hv).1
      rw [Finset.card_insert_of_notMem hv_sdiff, Finset.card_sdiff_of_subset hTS, hScard, hTcard]
    dsimp only [E]
    rw [setBernoulli_real_subset_inter_disjoint_finset p
        (Set.subset_univ _) (Set.subset_univ _) hTC,
      hTcard, hCcard]
  rw [hset_eq, measureReal_biUnion_finset hdisj hmeas, Finset.sum_congr rfl hterm,
    Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hScard]
  ring

/-- Layer inclusion: any vertex set `X` not `k`-covering `v` excludes `v` and intersects any
subset `S ⊆ D.inNbrFinset v` in at most `k - 1` vertices. -/
theorem not_kCoveredSet_subset_iUnion_layer {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ)
    (v : V) {S : Finset V} (hSN : S ⊆ D.inNbrFinset v) :
    {X : Set V | v ∉ D.kCoveredSet k X} ⊆
      ⋃ m ∈ Finset.range k,
        {X : Set V | v ∉ X ∧ (by classical exact (S ∩ X.toFinset).card) = m} := by
  classical
  intro X hX
  rw [Set.mem_ofPred_eq, D.mem_kCoveredSet_iff, not_or] at hX
  rcases hX with ⟨hvX, hcard_not⟩
  refine Set.mem_iUnion₂.mpr ⟨(S ∩ X.toFinset).card, Finset.mem_range.mpr ?_, hvX, rfl⟩
  by_contra hge
  push Not at hge
  apply hcard_not
  have hsub : ((S ∩ X.toFinset : Finset V) : Set V) ⊆ D.inNeighborSet v ∩ X := by
    intro u hu
    obtain ⟨huS, huX⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hu)
    exact ⟨D.mem_inNeighborSet_iff.mpr (D.mem_inNbrFinset_iff.mp (hSN huS)),
      Set.mem_toFinset.mp huX⟩
  calc
    (k : ℕ∞) ≤ ((S ∩ X.toFinset).card : ℕ∞) := Nat.cast_le.mpr hge
    _ = ((S ∩ X.toFinset : Finset V) : Set V).encard := (Set.encard_coe_eq_coe_finsetCard _).symm
    _ ≤ (D.inNeighborSet v ∩ X).encard := Set.encard_le_encard hsub

/-- Binomial layer-sum upper bound: for a loopless finite digraph `D` with
`1 ≤ k ≤ D.minInDegree`, the probability that `v` is not `k`-covered by a `setBer(Set.univ, p)`
sample is bounded by the `m < k` binomial layer sum and hence by
`D.minInDegree.choose (k - 1) * (1 - p) ^ (D.minInDegree - k + 2)`. -/
theorem setBernoulli_not_kCoveredSet_le_binomSum {V : Type*} [Fintype V] (D : Digraph V)
    (hD : D.IsLoopless) {k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ D.minInDegree) (p : unitInterval)
    (v : V) :
    (setBer((Set.univ : Set V), p)).real {X : Set V | v ∉ D.kCoveredSet k X} ≤
      ∑ m ∈ Finset.range k,
        (D.minInDegree.choose m : ℝ) * (p : ℝ) ^ m *
          (1 - (p : ℝ)) ^ (D.minInDegree - m + 1) ∧
      ∑ m ∈ Finset.range k,
          (D.minInDegree.choose m : ℝ) * (p : ℝ) ^ m *
            (1 - (p : ℝ)) ^ (D.minInDegree - m + 1) ≤
        (D.minInDegree.choose (k - 1) : ℝ) *
          (1 - (p : ℝ)) ^ (D.minInDegree - k + 2) := by
  classical
  set δ : ℕ := D.minInDegree
  have hδ_le : δ ≤ (D.inNbrFinset v).card := by
    rw [D.card_inNbrFinset_eq]
    exact D.minInDegree_le v
  obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq hδ_le
  have hvS : v ∉ S := fun hv ↦ hD.not_adj_self v (D.mem_inNbrFinset_iff.mp (hSN hv))
  let B : ℕ → Set (Set V) := fun m ↦
    {X : Set V | v ∉ X ∧ (by classical exact (S ∩ X.toFinset).card) = m}
  have hsub := not_kCoveredSet_subset_iUnion_layer D k v hSN
  have hmono : (setBer((Set.univ : Set V), p)).real {X : Set V | v ∉ D.kCoveredSet k X} ≤
      (setBer((Set.univ : Set V), p)).real (⋃ m ∈ Finset.range k, B m) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hunion : (setBer((Set.univ : Set V), p)).real (⋃ m ∈ Finset.range k, B m) ≤
      ∑ m ∈ Finset.range k, (setBer((Set.univ : Set V), p)).real (B m) :=
    measureReal_biUnion_finset_le (Finset.range k) B
  have hprob : ∑ m ∈ Finset.range k, (setBer((Set.univ : Set V), p)).real (B m) =
      ∑ m ∈ Finset.range k,
        (δ.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1) :=
    Finset.sum_congr rfl fun m _ ↦ setBernoulli_inNbrSubset_layer_prob hvS hScard p
  refine ⟨(hmono.trans hunion).trans_eq hprob, ?_⟩
  have hterm_le : ∀ m ∈ Finset.range k,
      (δ.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1) ≤
        (δ.choose (k - 1) : ℝ) *
          (((k - 1).choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1)) := by
    intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    obtain ⟨hle_nat, heq_nat⟩ := probBound_binom_le_binom_mul hk1 hkδ hmk
    have hle_real : (δ.choose m : ℝ) ≤ (δ.choose (k - 1) * (k - 1).choose m : ℕ) := by
      exact_mod_cast hle_nat.trans_eq heq_nat
    have hpow_nn : 0 ≤ (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1) := by
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      positivity
    calc
      (δ.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1)
          = (δ.choose m : ℝ) * ((p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1)) := by ring
      _ ≤ ((δ.choose (k - 1) * (k - 1).choose m : ℕ) : ℝ) *
            ((p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1)) :=
          mul_le_mul_of_nonneg_right hle_real hpow_nn
      _ = (δ.choose (k - 1) : ℝ) *
            (((k - 1).choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1)) := by
          push_cast
          ring
  calc
    ∑ m ∈ Finset.range k, (δ.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1)
        ≤ ∑ m ∈ Finset.range k, (δ.choose (k - 1) : ℝ) *
            (((k - 1).choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1)) :=
          Finset.sum_le_sum hterm_le
    _ = (δ.choose (k - 1) : ℝ) *
          ∑ m ∈ Finset.range k,
            ((k - 1).choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (δ - m + 1) :=
          (Finset.mul_sum _ _ _).symm
    _ = (δ.choose (k - 1) : ℝ) * (1 - (p : ℝ)) ^ (δ - k + 2) := by
          rw [probBound_binomial_sum_eq hk1 hkδ (p : ℝ)]

/-- Probabilistic upper bound on the directed $k$-domination number $\gamma_k(D)$ of a loopless
finite digraph $D$ with $1 \le k \le \delta^-(D)$. -/
theorem digraph_kDominationNumber_le_probBound {V : Type*} [Fintype V] (D : Digraph V)
    (hD : D.IsLoopless) {k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ D.minInDegree) :
    (D.kDominationNumber k : ℝ) ≤
      (1 - ((D.minInDegree - k + 1 : ℕ) : ℝ) /
        (((D.minInDegree.choose (k - 1) : ℝ) ^
            (1 / ((D.minInDegree - k + 1 : ℕ) : ℝ))) *
          ((1 + ((D.minInDegree - k + 1 : ℕ) : ℝ)) ^
            (1 + 1 / ((D.minInDegree - k + 1 : ℕ) : ℝ))))) *
        (Fintype.card V : ℝ) :=
  D.kDominationNumber_le_probBound hD hk1 hkδ

end DigraphProbabilisticBound

/-! ### 3. Tuned Inclusion Probability `p(x)` (Eq. (1)) and Section 4.3 Clamping -/

section TunedProbability

/-- Tuned vertex-inclusion probability `p(x)`:
`p(x) = 1 - 1 / ((choose ⌊x⌋ (k - 1) * (x - k + 2)) ^ (1 / (x - k + 1)))`. -/
noncomputable def tunedProb (k : ℕ) (x : ℝ) : ℝ :=
  1 - 1 / (((Nat.floor x).choose (k - 1) : ℝ) * (x - (k : ℝ) + 2)) ^
    (1 / (x - (k : ℝ) + 1))

/-- Definitional unfolding of `tunedProb`. -/
lemma tunedProb_def (k : ℕ) (x : ℝ) :
    tunedProb k x =
      1 - 1 / (((Nat.floor x).choose (k - 1) : ℝ) * (x - (k : ℝ) + 2)) ^
        (1 / (x - (k : ℝ) + 1)) := (rfl)

/-- When `x = δ` is a natural number satisfying `k ≤ δ`, `tunedProb k (δ : ℝ)` coincides with
`Digraph.probDomOptimalProb δ k`. -/
theorem tunedProb_natCast_eq_probDomOptimalProb {δ k : ℕ} (hkδ : k ≤ δ) :
    tunedProb k (δ : ℝ) = Digraph.probDomOptimalProb δ k := by
  rw [tunedProb_def, Digraph.probDomOptimalProb_def, Nat.floor_natCast]
  have hcast : ((δ - k + 1 : ℕ) : ℝ) = (δ : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkδ, Nat.cast_one]
  rw [hcast]
  have htwo : 1 + ((δ : ℝ) - (k : ℝ) + 1) = (δ : ℝ) - (k : ℝ) + 2 := by ring
  rw [htwo]

/-- At `x = k` with `1 ≤ k`, `tunedProb k k` evaluates to `1 - 1 / (2 * k)`. -/
theorem tunedProb_eq_at_k {k : ℕ} (hk : 1 ≤ k) :
    tunedProb k (k : ℝ) = 1 - 1 / (2 * (k : ℝ)) := by
  rw [tunedProb_def, Nat.floor_natCast]
  have hchoose : k.choose (k - 1) = k := by
    have hsub : k - (k - 1) = 1 := by omega
    rw [← Nat.choose_symm (Nat.sub_le k 1), hsub, Nat.choose_one_right]
  rw [hchoose]
  have hexp : (k : ℝ) - (k : ℝ) + 1 = 1 := by ring
  have hfac : (k : ℝ) - (k : ℝ) + 2 = 2 := by ring
  rw [hexp, hfac, div_one, Real.rpow_one, mul_comm]

/-- For every `1 ≤ k` and real parameter `x ≥ k`, `tunedProb k x` lies strictly in `(0, 1)`. -/
theorem tunedProb_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hkx : (k : ℝ) ≤ x) :
    tunedProb k x ∈ Set.Ioo 0 1 := by
  have hk_le_floor : k ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hkx)
  have hk1_le : k - 1 ≤ Nat.floor x := (Nat.sub_lt hk zero_lt_one).le.trans hk_le_floor
  have hc_ge : (1 : ℝ) ≤ ((Nat.floor x).choose (k - 1) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.choose_pos hk1_le)
  have h2_ge : (2 : ℝ) ≤ x - (k : ℝ) + 2 := by linarith
  have hbase_gt : 1 < ((Nat.floor x).choose (k - 1) : ℝ) * (x - (k : ℝ) + 2) := by
    nlinarith
  have hexp_pos : 0 < 1 / (x - (k : ℝ) + 1) := by
    have hden : 0 < x - (k : ℝ) + 1 := by linarith
    positivity
  have hrpow_gt :
      1 < (((Nat.floor x).choose (k - 1) : ℝ) * (x - (k : ℝ) + 2)) ^
        (1 / (x - (k : ℝ) + 1)) :=
    Real.one_lt_rpow hbase_gt hexp_pos
  have hinv_pos :
      0 < 1 / (((Nat.floor x).choose (k - 1) : ℝ) * (x - (k : ℝ) + 2)) ^
        (1 / (x - (k : ℝ) + 1)) := by
    positivity
  have hinv_lt :
      1 / (((Nat.floor x).choose (k - 1) : ℝ) * (x - (k : ℝ) + 2)) ^
        (1 / (x - (k : ℝ) + 1)) < 1 :=
    (div_lt_one (by positivity)).mpr hrpow_gt
  rw [Set.mem_Ioo, tunedProb_def]
  exact ⟨by linarith, by linarith⟩

/-- Clamped in-degree parameter `max x k`, replacing any in-degree parameter `x < k` (such as
`δ⁻ = 0` on road networks with dead-ends) by `k`. -/
def tunedParam (k : ℕ) (x : ℝ) : ℝ := max x (k : ℝ)

/-- Definitional unfolding of `tunedParam`. -/
lemma tunedParam_def (k : ℕ) (x : ℝ) : tunedParam k x = max x (k : ℝ) := (rfl)

/-- When `(k : ℝ) ≤ x`, clamping `tunedParam k x` leaves `x` unchanged. -/
@[simp] theorem tunedParam_of_le {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) :
    tunedParam k x = x := by
  rw [tunedParam_def]
  exact max_eq_left h

/-- When `x ≤ (k : ℝ)`, clamping `tunedParam k x` evaluates to `(k : ℝ)`. -/
@[simp] theorem tunedParam_of_lt {k : ℕ} {x : ℝ} (h : x ≤ (k : ℝ)) :
    tunedParam k x = (k : ℝ) := by
  rw [tunedParam_def]
  exact max_eq_right h

/-- The clamped parameter `tunedParam k x` is always at least `(k : ℝ)`. -/
theorem le_tunedParam (k : ℕ) (x : ℝ) : (k : ℝ) ≤ tunedParam k x :=
  le_max_right x (k : ℝ)

/-- The clamped parameter `tunedParam k x` is always at least `x`. -/
theorem self_le_tunedParam (k : ℕ) (x : ℝ) : x ≤ tunedParam k x :=
  le_max_left x (k : ℝ)

/-- For every `1 ≤ k` and every `x : ℝ`, `tunedProb k (tunedParam k x)` lies strictly in
`(0, 1)`. -/
theorem tunedProb_tunedParam_mem_Ioo {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    tunedProb k (tunedParam k x) ∈ Set.Ioo 0 1 :=
  tunedProb_mem_Ioo hk (le_tunedParam k x)

/-- Unit-interval realization of the tuned inclusion probability
`tunedProb k (tunedParam k x)`. -/
noncomputable def tunedProbUnit (k : ℕ) (x : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (tunedProb k (tunedParam k x))

/-- Definitional unfolding of `tunedProbUnit`. -/
lemma tunedProbUnit_def (k : ℕ) (x : ℝ) :
    tunedProbUnit k x = Set.projIcc 0 1 zero_le_one (tunedProb k (tunedParam k x)) := (rfl)

/-- For `1 ≤ k`, `tunedProbUnit k x` coerces exactly to `tunedProb k (tunedParam k x)`. -/
theorem tunedProbUnit_coe_eq {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    (tunedProbUnit k x : ℝ) = tunedProb k (tunedParam k x) := by
  have hmem := tunedProb_tunedParam_mem_Ioo hk x
  have hIcc : tunedProb k (tunedParam k x) ∈ Set.Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2.le⟩
  rw [tunedProbUnit_def]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hIcc)

/-- When `1 ≤ k` and `(k : ℝ) ≤ x`, `tunedProbUnit k x` coerces directly to `tunedProb k x`. -/
theorem tunedProbUnit_coe_eq_of_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hkx : (k : ℝ) ≤ x) :
    (tunedProbUnit k x : ℝ) = tunedProb k x := by
  rw [tunedProbUnit_coe_eq hk x, tunedParam_of_le hkx]

/-- For any finite digraph `D` and `1 ≤ k`, the tuned probabilities at the clamped in-degree
parameters `δ⁻`, `d⁻_ave`, `d⁻_med`, and `Δ⁻` all lie strictly in `(0, 1)`. -/
theorem tunedProb_degreeParams_mem_Ioo {V : Type*} [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    tunedProb k (tunedParam k (D.minInDegree : ℝ)) ∈ Set.Ioo 0 1 ∧
      tunedProb k (tunedParam k D.averageInDegree) ∈ Set.Ioo 0 1 ∧
      tunedProb k (tunedParam k D.medianInDegree) ∈ Set.Ioo 0 1 ∧
      tunedProb k (tunedParam k (D.maxInDegree : ℝ)) ∈ Set.Ioo 0 1 :=
  ⟨tunedProb_tunedParam_mem_Ioo hk _, tunedProb_tunedParam_mem_Ioo hk _,
    tunedProb_tunedParam_mem_Ioo hk _, tunedProb_tunedParam_mem_Ioo hk _⟩

/-- Whenever `1 ≤ k ≤ D.minInDegree` on a nonempty finite digraph `D`, all four degree parameters
`δ⁻`, `d⁻_ave`, `d⁻_med`, and `Δ⁻` lie in `[k, Δ⁻]` (`roadNetwork_degree_parameter_ordering`), so
clamping leaves them unchanged and `tunedProb k` yields valid `unitInterval` probabilities in
`(0, 1)`. -/
theorem tunedProb_degreeParams_of_le {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    {k : ℕ} (hk : 1 ≤ k) (hkδ : k ≤ D.minInDegree) :
    (k : ℝ) ≤ D.averageInDegree ∧ D.averageInDegree ≤ (D.maxInDegree : ℝ) ∧
      (k : ℝ) ≤ D.medianInDegree ∧ D.medianInDegree ≤ (D.maxInDegree : ℝ) ∧
      (tunedProbUnit k (D.minInDegree : ℝ) : ℝ) = tunedProb k (D.minInDegree : ℝ) ∧
      (tunedProbUnit k D.averageInDegree : ℝ) = tunedProb k D.averageInDegree ∧
      (tunedProbUnit k D.medianInDegree : ℝ) = tunedProb k D.medianInDegree ∧
      (tunedProbUnit k (D.maxInDegree : ℝ) : ℝ) = tunedProb k (D.maxInDegree : ℝ) ∧
      tunedProb k (D.minInDegree : ℝ) ∈ Set.Ioo 0 1 ∧
      tunedProb k D.averageInDegree ∈ Set.Ioo 0 1 ∧
      tunedProb k D.medianInDegree ∈ Set.Ioo 0 1 ∧
      tunedProb k (D.maxInDegree : ℝ) ∈ Set.Ioo 0 1 := by
  obtain ⟨hmin_ave, have_max, hmin_med, hmed_max⟩ := roadNetwork_degree_parameter_ordering D
  have hk_min : (k : ℝ) ≤ (D.minInDegree : ℝ) := Nat.cast_le.mpr hkδ
  have hk_ave : (k : ℝ) ≤ D.averageInDegree := hk_min.trans hmin_ave
  have hk_med : (k : ℝ) ≤ D.medianInDegree := hk_min.trans hmin_med
  have hk_max : (k : ℝ) ≤ (D.maxInDegree : ℝ) := hk_ave.trans have_max
  exact ⟨hk_ave, have_max, hk_med, hmed_max,
    tunedProbUnit_coe_eq_of_le hk hk_min, tunedProbUnit_coe_eq_of_le hk hk_ave,
    tunedProbUnit_coe_eq_of_le hk hk_med, tunedProbUnit_coe_eq_of_le hk hk_max,
    tunedProb_mem_Ioo hk hk_min, tunedProb_mem_Ioo hk hk_ave,
    tunedProb_mem_Ioo hk hk_med, tunedProb_mem_Ioo hk hk_max⟩

end TunedProbability

/-! ### 4. Algorithm 5, Boundary Laws, Best-of-`T` Trials, and Witness -/

section RandomizedHeuristicAndTrials

/-- One deterministic completion-and-pruning pass of the randomized heuristic: given an initial
vertex subset `X : Set V`, complete it via Two-Criteria Greedy (`twoCriteriaGreedyFrom`) and
prune to a minimal `k`-dominating finset via `minimalKDominatingSubset`. -/
noncomputable def randomizedHeuristicRun {V : Type*} [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X : Set V) : Finset V :=
  twoCriteriaGreedyFrom D k (by classical exact X.toFinset)

/-- Definitional unfolding of `randomizedHeuristicRun`. -/
lemma randomizedHeuristicRun_def {V : Type*} [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X : Set V) :
    randomizedHeuristicRun D k X =
      twoCriteriaGreedyFrom D k (by classical exact X.toFinset) := (rfl)

/-- Evaluating `randomizedHeuristicRun` on a finset coerced to `Set V`. -/
lemma randomizedHeuristicRun_coe {V : Type*} [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X : Finset V) :
    randomizedHeuristicRun D k (X : Set V) = twoCriteriaGreedyFrom D k X := by
  rw [randomizedHeuristicRun_def]
  congr 1
  ext u
  simp

/-- Starting `randomizedHeuristicRun` at `∅` recovers deterministic Two-Criteria Greedy
(`twoCriteriaGreedy D k`). -/
@[simp] theorem randomizedHeuristicRun_empty {V : Type*} [Fintype V] (D : Digraph V)
    [LinearOrder V] (k : ℕ) :
    randomizedHeuristicRun D k ∅ = twoCriteriaGreedy D k := by
  rw [randomizedHeuristicRun_def, twoCriteriaGreedy_def]
  congr 1
  ext u
  simp

/-- Starting `randomizedHeuristicRun` at `Set.univ` skips construction and runs `MDS` pruning on
`Finset.univ`. -/
@[simp] theorem randomizedHeuristicRun_univ {V : Type*} [Fintype V] (D : Digraph V)
    [LinearOrder V] (k : ℕ) :
    randomizedHeuristicRun D k Set.univ = minimalKDominatingSubset D k Finset.univ := by
  rw [randomizedHeuristicRun_def, ← twoCriteriaGreedyBuildFrom_univ D k,
    ← twoCriteriaGreedyFrom_def]
  congr 1
  ext u
  simp

/-- At `k = 0`, `randomizedHeuristicRun` always returns `∅`. -/
@[simp] theorem randomizedHeuristicRun_zero {V : Type*} [Fintype V] (D : Digraph V)
    [LinearOrder V] (X : Set V) :
    randomizedHeuristicRun D 0 X = ∅ := by
  rw [randomizedHeuristicRun_def, twoCriteriaGreedyFrom_zero]

/-- For every `1 ≤ k` and every initial sample `X : Set V`, `randomizedHeuristicRun D k X` returns
a minimal `k`-dominating finset of `D`. -/
theorem isMinimalKDominatingFinset_randomizedHeuristicRun {V : Type*} [Fintype V]
    (D : Digraph V) [LinearOrder V] {k : ℕ} (hk : 1 ≤ k) (X : Set V) :
    D.IsMinimalKDominatingFinset k (randomizedHeuristicRun D k X) := by
  rw [randomizedHeuristicRun_def]
  exact isMinimalKDominatingFinset_twoCriteriaGreedyFrom D hk _

/-- For every `1 ≤ k` and every initial sample `X : Set V`, the `k`-domination number of `D` is
at most `(randomizedHeuristicRun D k X).card`. -/
theorem kDominationNumber_le_card_randomizedHeuristicRun {V : Type*} [Fintype V] (D : Digraph V)
    [LinearOrder V] {k : ℕ} (hk : 1 ≤ k) (X : Set V) :
    D.kDominationNumber k ≤ (randomizedHeuristicRun D k X).card :=
  D.kDominationNumber_le_of_isKDominatingFinset
    (isMinimalKDominatingFinset_randomizedHeuristicRun D hk X).isKDominatingFinset

/-- Measurability of `randomizedHeuristicRun D k : Set V → Finset V` when `V` is finite. -/
theorem measurable_randomizedHeuristicRun {V : Type*} [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) :
    Measurable (randomizedHeuristicRun D k) :=
  Measurable.of_discrete

/-- Output probability distribution of the randomized heuristic with inclusion probability
`p : unitInterval`: the pushforward of `setBer(Set.univ, p)` along
`randomizedHeuristicRun D k`. -/
noncomputable def randomizedHeuristicMeasure {V : Type*} [Fintype V] (D : Digraph V)
    [LinearOrder V] (k : ℕ) (p : unitInterval) : Measure (Finset V) :=
  (setBer((Set.univ : Set V), p)).map (randomizedHeuristicRun D k)

/-- Definitional unfolding of `randomizedHeuristicMeasure`. -/
lemma randomizedHeuristicMeasure_def {V : Type*} [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (p : unitInterval) :
    randomizedHeuristicMeasure D k p =
      (setBer((Set.univ : Set V), p)).map (randomizedHeuristicRun D k) := (rfl)

/-- `randomizedHeuristicMeasure D k p` is a probability measure on `Finset V`. -/
instance instIsProbabilityMeasureRandomizedHeuristicMeasure {V : Type*} [Fintype V]
    (D : Digraph V) [LinearOrder V] (k : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (randomizedHeuristicMeasure D k p) :=
  ⟨by
    rw [randomizedHeuristicMeasure_def,
      Measure.map_apply (measurable_randomizedHeuristicRun D k) .univ,
      Set.preimage_univ, measure_univ]⟩

/-- For `1 ≤ k`, `randomizedHeuristicMeasure D k p` is supported almost surely on minimal
`k`-dominating finsets of `D`. -/
theorem ae_isMinimalKDominatingFinset_randomizedHeuristicMeasure {V : Type*} [Fintype V]
    (D : Digraph V) [LinearOrder V] {k : ℕ} (hk : 1 ≤ k) (p : unitInterval) :
    ∀ᵐ Y ∂randomizedHeuristicMeasure D k p, D.IsMinimalKDominatingFinset k Y := by
  rw [ae_iff, randomizedHeuristicMeasure_def,
    Measure.map_apply (measurable_randomizedHeuristicRun D k) MeasurableSet.of_discrete]
  have hpre : randomizedHeuristicRun D k ⁻¹' {Y : Finset V | ¬ D.IsMinimalKDominatingFinset k Y} =
      ∅ := by
    ext X
    simp [isMinimalKDominatingFinset_randomizedHeuristicRun D hk X]
  rw [hpre, measure_empty]

/-- At `p = 0`, the randomized heuristic reduces deterministically to Two-Criteria Greedy
(`Measure.dirac (twoCriteriaGreedy D k)`). -/
@[simp] theorem randomizedHeuristicMeasure_zero {V : Type*} [Fintype V] (D : Digraph V)
    [LinearOrder V] (k : ℕ) :
    randomizedHeuristicMeasure D k 0 = Measure.dirac (twoCriteriaGreedy D k) := by
  rw [randomizedHeuristicMeasure_def, setBernoulli_zero,
    Measure.map_dirac' (measurable_randomizedHeuristicRun D k), randomizedHeuristicRun_empty]

/-- At `p = 1`, the randomized heuristic starts from `Set.univ` and reduces deterministically to
`MDS` pruning on `Finset.univ`. -/
@[simp] theorem randomizedHeuristicMeasure_one {V : Type*} [Fintype V] (D : Digraph V)
    [LinearOrder V] (k : ℕ) :
    randomizedHeuristicMeasure D k 1 =
      Measure.dirac (minimalKDominatingSubset D k Finset.univ) := by
  rw [randomizedHeuristicMeasure_def, setBernoulli_one,
    Measure.map_dirac' (measurable_randomizedHeuristicRun D k), randomizedHeuristicRun_univ]

/-- At `k = 0`, the randomized heuristic returns `∅` with probability `1`. -/
@[simp] theorem randomizedHeuristicMeasure_k_zero {V : Type*} [Fintype V] (D : Digraph V)
    [LinearOrder V] (p : unitInterval) :
    randomizedHeuristicMeasure D 0 p = Measure.dirac ∅ := by
  have hfn : randomizedHeuristicRun D 0 = fun _ ↦ (∅ : Finset V) :=
    funext (randomizedHeuristicRun_zero D)
  rw [randomizedHeuristicMeasure_def, hfn, Measure.map_const, measure_univ, one_smul]

private lemma mem_argminBy_le {α : Type*} {W : Finset α} {score : α → ℕ} {u w : α}
    (hu : u ∈ argminBy W score) (hw : w ∈ W) : score u ≤ score w :=
  (Finset.mem_filter.mp hu).2 w hw

/-- Best-of-`T` trial selector: given `0 < T` independent outputs `runs : Fin T → Finset V`,
picks the earliest trial index achieving the minimum cardinality via `argminBy` and
`linearMinSelect`. -/
def bestOfTrials {V : Type*} {T : ℕ} (hT : 0 < T) (runs : Fin T → Finset V) : Finset V :=
  have hU : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  let bestIdx := linearMinSelect (argminBy Finset.univ (fun t : Fin T ↦ (runs t).card))
    (argminBy_nonempty Finset.univ hU (fun t : Fin T ↦ (runs t).card))
  runs bestIdx.1

/-- Definitional unfolding of `bestOfTrials`. -/
lemma bestOfTrials_def {V : Type*} {T : ℕ} (hT : 0 < T) (runs : Fin T → Finset V) :
    bestOfTrials hT runs =
      have hU : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      let bestIdx := linearMinSelect (argminBy Finset.univ (fun t : Fin T ↦ (runs t).card))
        (argminBy_nonempty Finset.univ hU (fun t : Fin T ↦ (runs t).card))
      runs bestIdx.1 := (rfl)

/-- `bestOfTrials hT runs` equals `runs t` for some trial index `t : Fin T`. -/
theorem bestOfTrials_exists_eq {V : Type*} {T : ℕ} (hT : 0 < T) (runs : Fin T → Finset V) :
    ∃ t : Fin T, bestOfTrials hT runs = runs t := by
  rw [bestOfTrials_def]
  exact ⟨_, rfl⟩

/-- `bestOfTrials hT runs` achieves cardinality at most `(runs t).card` for every trial `t`. -/
theorem bestOfTrials_card_le {V : Type*} {T : ℕ} (hT : 0 < T) (runs : Fin T → Finset V)
    (t : Fin T) :
    (bestOfTrials hT runs).card ≤ (runs t).card := by
  have hU : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  let bestIdx := linearMinSelect (argminBy Finset.univ (fun s : Fin T ↦ (runs s).card))
    (argminBy_nonempty Finset.univ hU (fun s : Fin T ↦ (runs s).card))
  have hmem : bestIdx.1 ∈ argminBy Finset.univ (fun s : Fin T ↦ (runs s).card) := bestIdx.2
  have hle := mem_argminBy_le hmem (Finset.mem_univ t)
  rw [bestOfTrials_def]
  exact hle

/-- If every trial `runs t` is a minimal `k`-dominating finset of `D`, then so is
`bestOfTrials hT runs`. -/
theorem bestOfTrials_isMinimalKDominatingFinset {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ)
    {T : ℕ} (hT : 0 < T) (runs : Fin T → Finset V)
    (hruns : ∀ t : Fin T, D.IsMinimalKDominatingFinset k (runs t)) :
    D.IsMinimalKDominatingFinset k (bestOfTrials hT runs) := by
  obtain ⟨t, ht⟩ := bestOfTrials_exists_eq hT runs
  exact ht ▸ hruns t

/-- If every trial `runs t` is a `k`-dominating finset of `D`, then `D.kDominationNumber k` is at
most `(bestOfTrials hT runs).card`. -/
theorem bestOfTrials_kDominationNumber_le_card {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ)
    {T : ℕ} (hT : 0 < T) (runs : Fin T → Finset V)
    (hruns : ∀ t : Fin T, D.IsKDominatingFinset k (runs t)) :
    D.kDominationNumber k ≤ (bestOfTrials hT runs).card := by
  obtain ⟨t, ht⟩ := bestOfTrials_exists_eq hT runs
  rw [ht]
  exact D.kDominationNumber_le_of_isKDominatingFinset (hruns t)

/-- Best-of-`10` trial selector for the randomized heuristic. -/
def bestOfTenTrials {V : Type*} (runs : Fin 10 → Finset V) : Finset V :=
  bestOfTrials (by decide) runs

/-- Definitional unfolding of `bestOfTenTrials`. -/
lemma bestOfTenTrials_def {V : Type*} (runs : Fin 10 → Finset V) :
    bestOfTenTrials runs = bestOfTrials (by decide) runs := (rfl)

/-- `bestOfTenTrials runs` equals one of the `10` trial outcomes. -/
theorem bestOfTenTrials_exists_eq {V : Type*} (runs : Fin 10 → Finset V) :
    ∃ t : Fin 10, bestOfTenTrials runs = runs t :=
  bestOfTrials_exists_eq (by decide) runs

/-- `bestOfTenTrials runs` has cardinality at most `(runs t).card` for every `t : Fin 10`. -/
theorem bestOfTenTrials_card_le {V : Type*} (runs : Fin 10 → Finset V) (t : Fin 10) :
    (bestOfTenTrials runs).card ≤ (runs t).card :=
  bestOfTrials_card_le (by decide) runs t

/-- Concrete Birmingham road-network randomized-heuristic witness on
`R := (reachabilityDigraph birminghamSampleNetwork 3).reverse`: demonstrates parameter clamping
`tunedParam 1 R.minInDegree = 1` (`p = 1 / 2`) and `tunedParam 2 R.minInDegree = 2` (`p = 3 / 4`),
un-clamped average/median in-degrees `13 / 5` and `3`, and minimal `k`-domination with exact
domination-number lower bounds `2 ≤ card` (`k = 1`) and `3 ≤ card` (`k = 2`) for arbitrary
initial vertex samples and `bestOfTenTrials`. -/
theorem birminghamSample_randomized_witness :
    let R := (reachabilityDigraph birminghamSampleNetwork 3).reverse
    tunedParam 1 (R.minInDegree : ℝ) = 1 ∧
      tunedProb 1 (tunedParam 1 (R.minInDegree : ℝ)) = 1 / 2 ∧
      (tunedProbUnit 1 (R.minInDegree : ℝ) : ℝ) = 1 / 2 ∧
      tunedParam 2 (R.minInDegree : ℝ) = 2 ∧
      tunedProb 2 (tunedParam 2 (R.minInDegree : ℝ)) = 3 / 4 ∧
      (tunedProbUnit 2 (R.minInDegree : ℝ) : ℝ) = 3 / 4 ∧
      tunedParam 2 R.averageInDegree = 13 / 5 ∧
      tunedParam 2 R.medianInDegree = 3 ∧
      (∀ X : Set (Fin 5),
        R.IsMinimalKDominatingFinset 1 (randomizedHeuristicRun R 1 X) ∧
          2 ≤ (randomizedHeuristicRun R 1 X).card) ∧
      (∀ X : Set (Fin 5),
        R.IsMinimalKDominatingFinset 2 (randomizedHeuristicRun R 2 X) ∧
          3 ≤ (randomizedHeuristicRun R 2 X).card) ∧
      (∀ runs : Fin 10 → Set (Fin 5),
        R.IsMinimalKDominatingFinset 2
            (bestOfTenTrials fun t ↦ randomizedHeuristicRun R 2 (runs t)) ∧
          3 ≤ (bestOfTenTrials fun t ↦ randomizedHeuristicRun R 2 (runs t)).card) := by
  intro R
  have hmin0 : (R.minInDegree : ℝ) = 0 := by
    exact_mod_cast birminghamSample_minInDegree_zero
  have hp1 : tunedParam 1 (R.minInDegree : ℝ) = 1 := by
    rw [hmin0, tunedParam_of_lt (k := 1) (x := 0) (by norm_num)]
    norm_num
  have hprob1 : tunedProb 1 (tunedParam 1 (R.minInDegree : ℝ)) = 1 / 2 := by
    rw [hp1, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, tunedProb_eq_at_k (k := 1) (by decide)]
    norm_num
  have hunit1 : (tunedProbUnit 1 (R.minInDegree : ℝ) : ℝ) = 1 / 2 := by
    rw [tunedProbUnit_coe_eq (k := 1) (by decide), hprob1]
  have hp2 : tunedParam 2 (R.minInDegree : ℝ) = 2 := by
    rw [hmin0, tunedParam_of_lt (k := 2) (x := 0) (by norm_num)]
    norm_num
  have hprob2 : tunedProb 2 (tunedParam 2 (R.minInDegree : ℝ)) = 3 / 4 := by
    rw [hp2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, tunedProb_eq_at_k (k := 2) (by decide)]
    norm_num
  have hunit2 : (tunedProbUnit 2 (R.minInDegree : ℝ) : ℝ) = 3 / 4 := by
    rw [tunedProbUnit_coe_eq (k := 2) (by decide), hprob2]
  have have_param : tunedParam 2 R.averageInDegree = 13 / 5 := by
    rw [birminghamSample_averageInDegree]
    exact tunedParam_of_le (k := 2) (by norm_num)
  have hmed_param : tunedParam 2 R.medianInDegree = 3 := by
    rw [birminghamSample_medianInDegree]
    exact tunedParam_of_le (k := 2) (by norm_num)
  have hk1_runs : ∀ X : Set (Fin 5),
      R.IsMinimalKDominatingFinset 1 (randomizedHeuristicRun R 1 X) ∧
        2 ≤ (randomizedHeuristicRun R 1 X).card := fun X ↦
    ⟨isMinimalKDominatingFinset_randomizedHeuristicRun R (k := 1) (by decide) X,
      birminghamSample_kDominationNumber_one ▸
        kDominationNumber_le_card_randomizedHeuristicRun R (k := 1) (by decide) X⟩
  have hk2_runs : ∀ X : Set (Fin 5),
      R.IsMinimalKDominatingFinset 2 (randomizedHeuristicRun R 2 X) ∧
        3 ≤ (randomizedHeuristicRun R 2 X).card := fun X ↦
    ⟨isMinimalKDominatingFinset_randomizedHeuristicRun R (k := 2) (by decide) X,
      birminghamSample_kDominationNumber_two ▸
        kDominationNumber_le_card_randomizedHeuristicRun R (k := 2) (by decide) X⟩
  have hk2_ten : ∀ runs : Fin 10 → Set (Fin 5),
      R.IsMinimalKDominatingFinset 2
          (bestOfTenTrials fun t ↦ randomizedHeuristicRun R 2 (runs t)) ∧
        3 ≤ (bestOfTenTrials fun t ↦ randomizedHeuristicRun R 2 (runs t)).card := fun runs ↦
    ⟨bestOfTrials_isMinimalKDominatingFinset R 2 (by decide) _ fun t ↦ (hk2_runs (runs t)).1,
      birminghamSample_kDominationNumber_two ▸
        bestOfTrials_kDominationNumber_le_card R 2 (by decide) _
          fun t ↦ (hk2_runs (runs t)).1.isKDominatingFinset⟩
  exact ⟨hp1, hprob1, hunit1, hp2, hprob2, hunit2, have_param, hmed_param,
    hk1_runs, hk2_runs, hk2_ten⟩

end RandomizedHeuristicAndTrials

end Papers.arxiv_2409_04226
