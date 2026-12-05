module

/- Source paper attribution (adapted work):
   Adapted from: Raphael Steiner, "Fractional chromatic number vs. Hall ratio",
   arXiv:2411.16465 (v1), https://arxiv.org/abs/2411.16465 (Combinatorica,
   https://doi.org/10.1007/s00493-025-00164-0). Copyright (c) 2024 Raphael Steiner,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import PaperLib.Combinatorics.FractionalColoring.Duality
import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Unbalanced Block Random Graphs and Fractional Chromatic Number Lower Bounds

This module formalizes Section 2 of Raphael Steiner, *Fractional chromatic number vs. Hall ratio*
(`arXiv:2411.16465v1`), under standard Lean axioms, together with reusable union-bound and
expectation lemmas for the unbalanced block random graph model used across Sections 2, 3, and 4.

Given pairwise disjoint finite vertex blocks $B_0, \dots, B_{k-1}$ ordered with decreasing sizes
$|B_0| \ge \dots \ge |B_{k-1}|$, the random graph $G_{\mathcal{B}}$ on $\bigcup_{i=0}^{k-1} B_i$
keeps each block $B_i$ independent and includes each cross-block pair $\{u, v\}$ with $u \in B_i$,
$v \in B_j$ ($i < j$) independently with probability $1 / |B_j| = 1 / |B_{\max(i, j)}|$.

## Main declarations

- **Block random graph construction**: `Papers.arxiv_2411_16465.blockUnion`,
  `Papers.arxiv_2411_16465.card_blockUnion`, `Papers.arxiv_2411_16465.fintypeCard_blockUnion`,
  `Papers.arxiv_2411_16465.existsUnique_mem_block`, `Papers.arxiv_2411_16465.blockIndex`,
  `Papers.arxiv_2411_16465.mem_block_blockIndex`, `Papers.arxiv_2411_16465.blockIndex_eq_iff`,
  `Papers.arxiv_2411_16465.ncard_blockIndex_eq`, `Papers.arxiv_2411_16465.blockEdgeProb`,
  `Papers.arxiv_2411_16465.coe_blockEdgeProb_same`,
  `Papers.arxiv_2411_16465.coe_blockEdgeProb_of_lt`, `Papers.arxiv_2411_16465.blockRandomMeasure`,
  `Papers.arxiv_2411_16465.isIndepSet_block_of_pos_weight`,
  `Papers.arxiv_2411_16465.ae_isIndepSet_block_blockRandomMeasure`, and
  `Papers.arxiv_2411_16465.exists_pairwise_disjoint_finset_of_sizes`.
- **Reusable probability and expectation bounds**:
  `Papers.arxiv_2411_16465.nat_choose_le_exp_mul_div_pow`,
  `Papers.arxiv_2411_16465.blockRandomMeasure_exists_subgraph_le`,
  `Papers.arxiv_2411_16465.integral_ncard_edgeSet_ge_eq_blockRandomMeasure`, and
  `Papers.arxiv_2411_16465.integral_ncard_edgeSet_ge_le_blockRandomMeasure`.
- **Fractional chromatic number lower bound**:
  `Papers.arxiv_2411_16465.blockRandomMeasure_fractionalChromaticNumber_le`,
  `Papers.arxiv_2411_16465.blockRandomMeasure_fractionalChromaticNumber_le_ennreal`,
  `Papers.arxiv_2411_16465.isBigO_blockRandom_error`,
  `Papers.arxiv_2411_16465.tendsto_blockRandom_error_zero`, and
  `Papers.arxiv_2411_16465.tendsto_blockRandomMeasure_fractionalChromaticNumber_gt`.
- **Literal index-direction model and counterexample**:
  `Papers.arxiv_2411_16465.blockEdgeProbLiteral`,
  `Papers.arxiv_2411_16465.blockRandomMeasureLiteral`, and
  `Papers.arxiv_2411_16465.exists_counterexample_blockRandomMeasureLiteral`.

## Source correspondence

- `arXiv:2411.16465v1`, Section 2:
  - Construction 2.1: `Papers.arxiv_2411_16465.blockUnion`, `Papers.arxiv_2411_16465.blockIndex`,
    `Papers.arxiv_2411_16465.blockEdgeProb`, `Papers.arxiv_2411_16465.blockRandomMeasure`.
  - Lemma 2.2: `Papers.arxiv_2411_16465.blockRandomMeasure_fractionalChromaticNumber_le`,
    `Papers.arxiv_2411_16465.blockRandomMeasure_fractionalChromaticNumber_le_ennreal`,
    `Papers.arxiv_2411_16465.isBigO_blockRandom_error`,
    `Papers.arxiv_2411_16465.tendsto_blockRandom_error_zero`,
    `Papers.arxiv_2411_16465.tendsto_blockRandomMeasure_fractionalChromaticNumber_gt`.
- `arXiv:2411.16465v1`, Section 3 Claim 3.2 and Section 4 Claim 4.2:
  `Papers.arxiv_2411_16465.nat_choose_le_exp_mul_div_pow`,
  `Papers.arxiv_2411_16465.blockRandomMeasure_exists_subgraph_le`,
  `Papers.arxiv_2411_16465.integral_ncard_edgeSet_ge_eq_blockRandomMeasure`,
  `Papers.arxiv_2411_16465.integral_ncard_edgeSet_ge_le_blockRandomMeasure`.
-/

public section

namespace Papers.arxiv_2411_16465

open Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped Asymptotics ENNReal Finset Topology

/-! ### 1. Disjoint Block Unions, Block Indices, and Block Random Graph Measure -/

section Construction

variable {α : Type*} {k : ℕ}

/-- The vertex finset $\bigcup_{i=0}^{k-1} B_i$ of a finite family of vertex blocks
`B : Fin k → Finset α`, defined without requiring decidable equality on `α`. -/
noncomputable def blockUnion (B : Fin k → Finset α) : Finset α :=
  (Set.toFinite (⋃ i : Fin k, (B i : Set α))).toFinset

/-- Definitional characterization of `blockUnion`. -/
theorem blockUnion_def (B : Fin k → Finset α) :
    blockUnion B = (Set.toFinite (⋃ i : Fin k, (B i : Set α))).toFinset := by rfl

/-- A vertex belongs to `blockUnion B` if and only if it belongs to some block `B i`. -/
@[simp, grind =]
theorem mem_blockUnion_iff {B : Fin k → Finset α} {x : α} :
    x ∈ blockUnion B ↔ ∃ i : Fin k, x ∈ B i := by simp [blockUnion]

/-- For pairwise disjoint blocks `B : Fin k → Finset α`, `#(blockUnion B)` equals `∑ i, #(B i)`. -/
theorem card_blockUnion {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B)) :
    #(blockUnion B) = ∑ i : Fin k, #(B i) := by
  classical
  have hEq : blockUnion B = Finset.univ.biUnion B := by ext x; simp [mem_blockUnion_iff]
  rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]

/-- For pairwise disjoint blocks `B : Fin k → Finset α`, `Fintype.card ↥(blockUnion B)` equals
`∑ i, #(B i)`. -/
theorem fintypeCard_blockUnion {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B)) :
    Fintype.card ↥(blockUnion B) = ∑ i : Fin k, #(B i) :=
  (Fintype.card_coe (blockUnion B)).trans (card_blockUnion hdisj)

/-- Every vertex of `blockUnion B` belongs to a unique block `B i` when `B` is pairwise disjoint. -/
theorem existsUnique_mem_block {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    (u : ↥(blockUnion B)) : ∃! i : Fin k, u.1 ∈ B i := by
  obtain ⟨i, hi⟩ := mem_blockUnion_iff.mp u.2
  exact ⟨i, hi, fun _ hj ↦ by_contra fun hij ↦ Finset.disjoint_left.mp (hdisj hij) hj hi⟩

/-- The unique block index `i : Fin k` containing `u : ↥(blockUnion B)`. -/
noncomputable def blockIndex {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    (u : ↥(blockUnion B)) : Fin k :=
  (existsUnique_mem_block hdisj u).choose

/-- Definitional characterization of `blockIndex`. -/
theorem blockIndex_def {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    (u : ↥(blockUnion B)) : blockIndex hdisj u = (existsUnique_mem_block hdisj u).choose := by rfl

/-- Every vertex `u : ↥(blockUnion B)` belongs to `B (blockIndex hdisj u)`. -/
theorem mem_block_blockIndex {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    (u : ↥(blockUnion B)) : u.1 ∈ B (blockIndex hdisj u) :=
  (existsUnique_mem_block hdisj u).choose_spec.1

/-- The block index of `u : ↥(blockUnion B)` equals `i` if and only if `u.1 ∈ B i`. -/
@[simp]
theorem blockIndex_eq_iff {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    (u : ↥(blockUnion B)) (i : Fin k) : blockIndex hdisj u = i ↔ u.1 ∈ B i :=
  ⟨fun h ↦ h ▸ mem_block_blockIndex hdisj u,
    fun hu ↦ ((existsUnique_mem_block hdisj u).choose_spec.2 i hu).symm⟩

private noncomputable def blockFiberFinset {B : Fin k → Finset α}
    (hdisj : Pairwise (Disjoint on B)) (i : Fin k) : Finset ↥(blockUnion B) := by
  classical exact Finset.univ.filter fun u : ↥(blockUnion B) ↦ blockIndex hdisj u = i

private lemma mem_blockFiberFinset_iff {B : Fin k → Finset α}
    (hdisj : Pairwise (Disjoint on B)) {i : Fin k} {u : ↥(blockUnion B)} :
    u ∈ blockFiberFinset hdisj i ↔ blockIndex hdisj u = i := by
  classical
  rw [blockFiberFinset, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

@[simp]
private lemma card_blockFiberFinset {B : Fin k → Finset α}
    (hdisj : Pairwise (Disjoint on B)) (i : Fin k) : #(blockFiberFinset hdisj i) = #(B i) :=
  Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ (blockIndex_eq_iff hdisj u i).mp ((mem_blockFiberFinset_iff hdisj).mp hu))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, mem_blockUnion_iff.mpr ⟨i, hx⟩⟩,
      (mem_blockFiberFinset_iff hdisj).mpr ((blockIndex_eq_iff hdisj _ i).mpr hx), rfl⟩)

private lemma pairwiseDisjoint_blockFiberFinset {B : Fin k → Finset α}
    (hdisj : Pairwise (Disjoint on B)) (s : Set (Fin k)) :
    s.PairwiseDisjoint (blockFiberFinset hdisj) := fun _ _ _ _ hij ↦
  Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦ hij <|
    ((mem_blockFiberFinset_iff hdisj).mp hu₁).symm.trans ((mem_blockFiberFinset_iff hdisj).mp hu₂)

private lemma biUnion_univ_blockFiberFinset {B : Fin k → Finset α}
    (hdisj : Pairwise (Disjoint on B)) [DecidableEq ↥(blockUnion B)] :
    (Finset.univ : Finset ↥(blockUnion B)) = Finset.univ.biUnion (blockFiberFinset hdisj) := by
  ext u
  rw [Finset.mem_biUnion]
  exact ⟨fun _ ↦ ⟨blockIndex hdisj u, Finset.mem_univ _,
    (mem_blockFiberFinset_iff hdisj).mpr rfl⟩, fun _ ↦ Finset.mem_univ u⟩

/-- The fiber of `blockIndex hdisj` over `i : Fin k` has cardinality `#(B i)`. -/
theorem ncard_blockIndex_eq {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    (i : Fin k) : {u : ↥(blockUnion B) | blockIndex hdisj u = i}.ncard = #(B i) := by
  have hEq : {u : ↥(blockUnion B) | blockIndex hdisj u = i} =
      (blockFiberFinset hdisj i : Set ↥(blockUnion B)) :=
    Set.ext fun _ ↦ (mem_blockFiberFinset_iff hdisj).symm
  rw [hEq, Set.ncard_coe_finset, card_blockFiberFinset]

private lemma one_le_card_block_max {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    (u v : ↥(blockUnion B)) : 1 ≤ #(B (max (blockIndex hdisj u) (blockIndex hdisj v))) := by
  rcases max_choice (blockIndex hdisj u) (blockIndex hdisj v) with h | h <;> rw [h]
  · exact Finset.card_pos.mpr ⟨u.1, mem_block_blockIndex hdisj u⟩
  · exact Finset.card_pos.mpr ⟨v.1, mem_block_blockIndex hdisj v⟩

private lemma one_le_card_block_min {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    (u v : ↥(blockUnion B)) : 1 ≤ #(B (min (blockIndex hdisj u) (blockIndex hdisj v))) := by
  rcases min_choice (blockIndex hdisj u) (blockIndex hdisj v) with h | h <;> rw [h]
  · exact Finset.card_pos.mpr ⟨u.1, mem_block_blockIndex hdisj u⟩
  · exact Finset.card_pos.mpr ⟨v.1, mem_block_blockIndex hdisj v⟩

/-- Edge-probability assignment on `Sym2 ↥(blockUnion B)` for the unbalanced block random graph:
`0` on same-block pairs and `1 / |B_{max(i, j)}|` across distinct blocks `B_i` and `B_j`. -/
noncomputable def blockEdgeProb (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B)) :
    Sym2 ↥(blockUnion B) → unitInterval :=
  Sym2.lift
    ⟨fun u v ↦ ⟨if blockIndex hdisj u = blockIndex hdisj v then 0
        else 1 / (#(B (max (blockIndex hdisj u) (blockIndex hdisj v))) : ℝ), by
        split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨by positivity, div_le_one_of_le₀
            (by exact_mod_cast one_le_card_block_max hdisj u v) (by positivity)⟩⟩,
    fun u v ↦ Subtype.ext <| by
      dsimp only; by_cases h : blockIndex hdisj u = blockIndex hdisj v
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), max_comm]⟩

/-- Evaluation formula for `blockEdgeProb` on an unordered vertex pair `s(u, v)`. -/
@[grind =]
theorem blockEdgeProb_def (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B))
    (u v : ↥(blockUnion B)) : (blockEdgeProb B hdisj s(u, v) : ℝ) =
      if blockIndex hdisj u = blockIndex hdisj v then 0
      else 1 / (#(B (max (blockIndex hdisj u) (blockIndex hdisj v))) : ℝ) := by rfl

/-- On vertices in distinct blocks, `blockEdgeProb` equals `1 / |B_{max(i, j)}|`. -/
theorem coe_blockEdgeProb_of_ne {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    {u v : ↥(blockUnion B)} (h : blockIndex hdisj u ≠ blockIndex hdisj v) :
    (blockEdgeProb B hdisj s(u, v) : ℝ) =
      1 / (#(B (max (blockIndex hdisj u) (blockIndex hdisj v))) : ℝ) := by
  rw [blockEdgeProb_def, ite_eq_right h]

/-- Within a single block, `blockEdgeProb` evaluates to `0`. -/
@[simp, grind =]
theorem coe_blockEdgeProb_same {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    {u v : ↥(blockUnion B)} (h : blockIndex hdisj u = blockIndex hdisj v) :
    (blockEdgeProb B hdisj s(u, v) : ℝ) = 0 := by rw [blockEdgeProb_def, ite_eq_left h]

/-- For `blockIndex hdisj u < blockIndex hdisj v`, `blockEdgeProb` equals `1 / |B_j|`. -/
@[simp, grind =]
theorem coe_blockEdgeProb_of_lt {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    {u v : ↥(blockUnion B)} (h : blockIndex hdisj u < blockIndex hdisj v) :
    (blockEdgeProb B hdisj s(u, v) : ℝ) = 1 / (#(B (blockIndex hdisj v)) : ℝ) := by
  rw [coe_blockEdgeProb_of_ne hdisj h.ne, max_eq_right h.le]

/-- Probability distribution of the unbalanced block random graph $G_{\mathcal{B}}$ on
`↥(blockUnion B)`, realized via `SimpleGraph.inhomogeneousRandomMeasure`. -/
noncomputable def blockRandomMeasure (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B)) :
    Measure (SimpleGraph ↥(blockUnion B)) :=
  inhomogeneousRandomMeasure ↥(blockUnion B) (blockEdgeProb B hdisj)

/-- Definitional equality between `blockRandomMeasure` and `inhomogeneousRandomMeasure`. -/
theorem blockRandomMeasure_def (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B)) :
    blockRandomMeasure B hdisj =
      inhomogeneousRandomMeasure ↥(blockUnion B) (blockEdgeProb B hdisj) := by rfl

/-- `blockRandomMeasure B hdisj` is a probability measure on `SimpleGraph ↥(blockUnion B)`. -/
instance instIsProbabilityMeasureBlockRandomMeasure (B : Fin k → Finset α)
    (hdisj : Pairwise (Disjoint on B)) : IsProbabilityMeasure (blockRandomMeasure B hdisj) :=
  instIsProbabilityMeasureInhomogeneousRandomMeasure ↥(blockUnion B) (blockEdgeProb B hdisj)

/-- In any graph `G` of positive `inhomogeneousWeight` under `blockEdgeProb B hdisj`, every block
`{u | blockIndex hdisj u = i}` is an independent set. -/
theorem isIndepSet_block_of_pos_weight {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    {G : SimpleGraph ↥(blockUnion B)} (hpos : 0 < inhomogeneousWeight (blockEdgeProb B hdisj) G)
    (i : Fin k) : G.IsIndepSet {u : ↥(blockUnion B) | blockIndex hdisj u = i} := by
  intro u hu v hv _ hadj
  have he := (inhomogeneousWeight_pos_iff.mp hpos).1 s(u, v) (G.mem_edgeSet.mpr hadj)
  rw [coe_blockEdgeProb_same hdisj (hu.trans hv.symm)] at he; exact lt_irrefl 0 he

/-- Almost every graph sampled from `blockRandomMeasure B hdisj` has every block as an independent
set. -/
theorem ae_isIndepSet_block_blockRandomMeasure (B : Fin k → Finset α)
    (hdisj : Pairwise (Disjoint on B)) :
    ∀ᵐ G ∂(blockRandomMeasure B hdisj),
      ∀ i : Fin k, G.IsIndepSet {u : ↥(blockUnion B) | blockIndex hdisj u = i} := by
  rw [blockRandomMeasure_def, ae_iff_inhomogeneousRandomMeasure]
  exact fun _ hpos i ↦ isIndepSet_block_of_pos_weight hdisj hpos i

/-- Any prescribed tuple of block sizes `b : Fin k → ℕ` is realized by pairwise disjoint intervals
`Finset.Ico` in `ℕ`. -/
theorem exists_pairwise_disjoint_finset_of_sizes (b : Fin k → ℕ) :
    ∃ B : Fin k → Finset ℕ, Pairwise (Disjoint on B) ∧ ∀ i : Fin k, #(B i) = b i := by
  let off : Fin k → ℕ := fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), b j
  let B : Fin k → Finset ℕ := fun i ↦ Finset.Ico (off i) (off i + b i)
  have hle : ∀ {i j : Fin k}, i < j → off i + b i ≤ off j := fun {i j} hij ↦ by
    have hsub : Insert.insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
      intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr').2.trans hij⟩
    rw [add_comm, ← Finset.sum_insert (by simp : i ∉ Finset.univ.filter (· < i))]
    exact Finset.sum_le_sum_of_subset hsub
  refine ⟨B, fun i j hij ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, fun i ↦ by simp [B]⟩
  have h₁ := Finset.mem_Ico.mp hx₁; have h₂ := Finset.mem_Ico.mp hx₂
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := hle hlt; omega
  · have := hle hgt; omega

end Construction

/-! ### 2. Binomial Bound, Subgraph-Placement Union Bound, and Expected Block-Union Edges -/

section ReusableBounds

private lemma inhomogeneousRandomMeasure_real_present {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {A : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag) :
    (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | ∀ e ∈ A, e ∈ G.edgeSet} =
      ∏ e ∈ A, (p e : ℝ) := by
  have hEq : {G : SimpleGraph V | ∀ e ∈ A, e ∈ G.edgeSet} =
      {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ (∅ : Finset (Sym2 V)),
        e ∉ G.edgeSet)} := by ext G; simp
  rw [measureReal_def, hEq, inhomogeneousRandomMeasure_cylinder p hA
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.disjoint_empty_right A)]
  simp only [Finset.prod_empty, mul_one]
  exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ (p e).2.1)

private lemma inhomogeneousRandomMeasure_real_absent {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {B : Finset (Sym2 V)} (hB : ∀ e ∈ B, ¬ e.IsDiag) :
    (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | ∀ e ∈ B, e ∉ G.edgeSet} =
      ∏ e ∈ B, (1 - (p e : ℝ)) := by
  have hEq : {G : SimpleGraph V | ∀ e ∈ B, e ∉ G.edgeSet} =
      {G : SimpleGraph V | (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
        (∀ e ∈ B, e ∉ G.edgeSet)} := by ext G; simp
  rw [measureReal_def, hEq, inhomogeneousRandomMeasure_cylinder p
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) hB (Finset.disjoint_empty_left B)]
  simp only [Finset.prod_empty, one_mul]
  exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (p e).2.2)

/-- Elementary upper bound $\binom{m}{t} \le (e m / t)^t$ for every integer $t \ge 1$ and
$m \in \mathbb{N}$. -/
theorem nat_choose_le_exp_mul_div_pow {m t : ℕ} (ht : 1 ≤ t) :
    (m.choose t : ℝ) ≤ (Real.exp 1 * m / t) ^ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have htf_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hdesc : t.factorial * m.choose t ≤ m ^ t :=
    Nat.descFactorial_eq_factorial_mul_choose m t ▸ Nat.descFactorial_le_pow m t
  have hexp : (t : ℝ) ^ t ≤ (Real.exp 1) ^ t * (t.factorial : ℝ) :=
    (div_le_iff₀ htf_pos).mp <|
      (Finset.single_le_sum (f := fun i : ℕ ↦ (t : ℝ) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self t))).trans <|
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg t) (t + 1)).trans_eq
          (by rw [← Real.exp_nat_mul, mul_one])
  have hmain : (m.choose t : ℝ) * (t : ℝ) ^ t * (t.factorial : ℝ) ≤
      (Real.exp 1 * m) ^ t * (t.factorial : ℝ) := calc
    (m.choose t : ℝ) * (t : ℝ) ^ t * (t.factorial : ℝ)
        = ((t.factorial * m.choose t : ℕ) : ℝ) * (t : ℝ) ^ t := by push_cast; ring
    _ ≤ ((m ^ t : ℕ) : ℝ) * (t : ℝ) ^ t := by gcongr
    _ = (m : ℝ) ^ t * (t : ℝ) ^ t := by push_cast; rfl
    _ ≤ (m : ℝ) ^ t * ((Real.exp 1) ^ t * (t.factorial : ℝ)) := by gcongr
    _ = (Real.exp 1 * m) ^ t * (t.factorial : ℝ) := by rw [mul_pow]; ring
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos ht_pos t)).mpr (le_of_mul_le_mul_right hmain htf_pos)

private lemma card_offDiag_sym2_finset {V : Type*} [DecidableEq V] (S : Finset V) :
    #(S.sym2.filter (¬ ·.IsDiag)) = (#S).choose 2 := by
  have hbij : #(S.sym2.filter (¬ ·.IsDiag)) = #(nonDiagSym2Finset ↥S) := by
    symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
    · have hnd := mem_nonDiagSym2Finset_iff.mp he
      induction e using Sym2.ind with | _ u v =>
      refine Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr fun w hw ↦ ?_,
        (Sym2.isDiag_map Subtype.val_injective).not.mpr hnd⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact Subtype.prop _
    · obtain ⟨hmem, hnd⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ u v =>
      refine ⟨s(⟨u, Finset.mem_sym2_iff.mp hmem u (Sym2.mem_mk_left u v)⟩,
          ⟨v, Finset.mem_sym2_iff.mp hmem v (Sym2.mem_mk_right u v)⟩),
        mem_nonDiagSym2Finset_iff.mpr fun hd ↦
          hnd ((Sym2.isDiag_map Subtype.val_injective).mpr hd), rfl⟩
  rw [hbij, card_nonDiagSym2Finset, Fintype.card_coe]

/-- Union-bound estimate for the existence of an `s`-vertex, `r`-edge subgraph inside a vertex
subset `U` supported on blocks of index at most `m`: the probability under `blockRandomMeasure` is
at most $\binom{|U|}{s}\binom{\binom{s}{2}}{r} (1 / |B_m|)^r$. -/
theorem blockRandomMeasure_exists_subgraph_le {α : Type*} {k : ℕ}
    (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hanti : Antitone (fun i : Fin k ↦ #(B i))) {m : Fin k} (hm : 0 < #(B m))
    {U : Set ↥(blockUnion B)} (hU : ∀ u ∈ U, blockIndex hdisj u ≤ m) (s r : ℕ) :
    (blockRandomMeasure B hdisj).real
        {G : SimpleGraph ↥(blockUnion B) |
          ∃ H : G.Subgraph, H.verts ⊆ U ∧ H.verts.ncard = s ∧ H.edgeSet.ncard = r} ≤
      (U.ncard.choose s : ℝ) * ((s.choose 2).choose r : ℝ) * (1 / (#(B m) : ℝ)) ^ r := by
  classical
  let V := ↥(blockUnion B)
  let hUfin : U.Finite := Set.toFinite U
  let Ufin : Finset V := hUfin.toFinset
  have hUcard : #Ufin = U.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  let offDiag : Finset V → Finset (Sym2 V) := fun S ↦ S.sym2.filter (¬ ·.IsDiag)
  let cyl : Finset (Sym2 V) → Set (SimpleGraph V) := fun E ↦ {G | ∀ e ∈ E, e ∈ G.edgeSet}
  have hprob_edge : ∀ {e : Sym2 V}, e ∈ Ufin.sym2 →
      (blockEdgeProb B hdisj e : ℝ) ≤ 1 / (#(B m) : ℝ) := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    have hu : u ∈ U := hUfin.mem_toFinset.mp (Finset.mem_sym2_iff.mp he u (Sym2.mem_mk_left u v))
    have hv : v ∈ U := hUfin.mem_toFinset.mp (Finset.mem_sym2_iff.mp he v (Sym2.mem_mk_right u v))
    by_cases hsame : blockIndex hdisj u = blockIndex hdisj v
    · rw [coe_blockEdgeProb_same hdisj hsame]; positivity
    · rw [coe_blockEdgeProb_of_ne hdisj hsame]
      exact one_div_le_one_div_of_le (by exact_mod_cast hm)
        (by exact_mod_cast hanti (max_le (hU u hu) (hU v hv)))
  have hcyl_le : ∀ S ∈ Finset.powersetCard s Ufin, ∀ E ∈ Finset.powersetCard r (offDiag S),
      (blockRandomMeasure B hdisj).real (cyl E) ≤ (1 / (#(B m) : ℝ)) ^ r := by
    intro S hS E hE
    obtain ⟨hS_sub, _⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hE_sub, hE_card⟩ := Finset.mem_powersetCard.mp hE
    rw [blockRandomMeasure_def, inhomogeneousRandomMeasure_real_present (blockEdgeProb B hdisj)
      (fun e he ↦ (Finset.mem_filter.mp (hE_sub he)).2)]
    exact (Finset.prod_le_prod₀ (fun e _ ↦ (blockEdgeProb B hdisj e).2.1) fun e he ↦
      hprob_edge (Finset.sym2_mono hS_sub (Finset.mem_filter.mp (hE_sub he)).1)).trans_eq
        (by rw [Finset.prod_const, hE_card])
  have hsub : {G : SimpleGraph V | ∃ H : G.Subgraph,
      H.verts ⊆ U ∧ H.verts.ncard = s ∧ H.edgeSet.ncard = r} ⊆
        ⋃ S ∈ Finset.powersetCard s Ufin, ⋃ E ∈ Finset.powersetCard r (offDiag S), cyl E := by
    intro G ⟨H, hH_sub, hH_v, hH_e⟩
    let S : Finset V := (Set.toFinite H.verts).toFinset
    let E : Finset (Sym2 V) := (Set.toFinite H.edgeSet).toFinset
    have hS_mem : S ∈ Finset.powersetCard s Ufin := Finset.mem_powersetCard.mpr
      ⟨fun u hu ↦ hUfin.mem_toFinset.mpr (hH_sub ((Set.Finite.mem_toFinset _).mp hu)),
        by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hH_v]⟩
    have hE_mem : E ∈ Finset.powersetCard r (offDiag S) := Finset.mem_powersetCard.mpr
      ⟨fun e he ↦ by
        have heH := (Set.Finite.mem_toFinset _).mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr fun u hu ↦
          (Set.Finite.mem_toFinset _).mpr (H.mem_verts_of_mem_edge heH hu),
          G.not_isDiag_of_mem_edgeSet (H.edgeSet_subset heH)⟩,
        by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hH_e]⟩
    exact Set.mem_iUnion₂.mpr ⟨S, hS_mem, Set.mem_iUnion₂.mpr ⟨E, hE_mem,
      fun e he ↦ H.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he)⟩⟩
  calc
    (blockRandomMeasure B hdisj).real {G : SimpleGraph V | ∃ H : G.Subgraph,
        H.verts ⊆ U ∧ H.verts.ncard = s ∧ H.edgeSet.ncard = r}
        ≤ ∑ S ∈ Finset.powersetCard s Ufin,
            ∑ E ∈ Finset.powersetCard r (offDiag S), (blockRandomMeasure B hdisj).real (cyl E) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans <|
        (measureReal_biUnion_finset_le _ _).trans <|
          Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ Finset.powersetCard s Ufin,
          ∑ _E ∈ Finset.powersetCard r (offDiag S), (1 / (#(B m) : ℝ)) ^ r :=
      Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun E hE ↦ hcyl_le S hS E hE
    _ = ∑ S ∈ Finset.powersetCard s Ufin,
          (((s.choose 2).choose r : ℝ) * (1 / (#(B m) : ℝ)) ^ r) :=
      Finset.sum_congr rfl fun S hS ↦ by
        rw [Finset.sum_const, Finset.card_powersetCard, card_offDiag_sym2_finset,
          (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
    _ = (U.ncard.choose s : ℝ) * ((s.choose 2).choose r : ℝ) * (1 / (#(B m) : ℝ)) ^ r := by
      rw [Finset.sum_const, Finset.card_powersetCard, hUcard, nsmul_eq_mul, mul_assoc]

private lemma card_fin_filter_gt {k : ℕ} (ℓ : Fin k) :
    #(Finset.univ.filter (fun ℓ' : Fin k ↦ ℓ < ℓ')) = k - 1 - ℓ.1 := by
  have hbij : #(Finset.univ.filter (fun ℓ' : Fin k ↦ ℓ < ℓ')) = #(Finset.Ico (ℓ.1 + 1) k) :=
    Finset.card_bij (fun ℓ' _ ↦ ℓ'.1)
      (fun ℓ' hℓ' ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hℓ').2, ℓ'.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]; omega

/-- Exact expected number of edges of `blockRandomMeasure B hdisj` with both endpoints in
`{u | m ≤ blockIndex hdisj u}` when all blocks are nonempty:
$\sum_{\ell \ge m} (k - 1 - \ell) |B_\ell|$. -/
theorem integral_ncard_edgeSet_ge_eq_blockRandomMeasure {α : Type*} {k : ℕ}
    (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hpos : ∀ i : Fin k, 0 < #(B i)) (m : Fin k) :
    ∫ G, ({e ∈ G.edgeSet | ∀ u ∈ e, m ≤ blockIndex hdisj u}.ncard : ℝ)
        ∂(blockRandomMeasure B hdisj) =
      ∑ ℓ ∈ Finset.univ.filter (m ≤ ·), (((k - 1 - ℓ.1) * #(B ℓ) : ℕ) : ℝ) := by
  classical
  let V := ↥(blockUnion B)
  let S : Finset (Sym2 V) := (nonDiagSym2Finset V).filter fun e ↦ ∀ u ∈ e, m ≤ blockIndex hdisj u
  have hfun : (fun G : SimpleGraph V ↦
      ({e ∈ G.edgeSet | ∀ u ∈ e, m ≤ blockIndex hdisj u}.ncard : ℝ)) =
      (fun G : SimpleGraph V ↦ ((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ)) := funext fun G ↦ by
    congr 2; ext e
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe, S, Finset.mem_filter,
      mem_nonDiagSym2Finset_iff]
    exact ⟨fun ⟨he, hu⟩ ↦ ⟨he, G.not_isDiag_of_mem_edgeSet he, hu⟩, fun ⟨he, _, hu⟩ ↦ ⟨he, hu⟩⟩
  rw [hfun, blockRandomMeasure_def, integral_ncard_edgeSet_inter_inhomogeneousRandomMeasure
    (blockEdgeProb B hdisj) (fun _ he ↦ mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp he).1)]
  let S_diff : Finset (Sym2 V) := S.filter fun e : Sym2 V ↦ (blockEdgeProb B hdisj e : ℝ) ≠ 0
  have hS_sub : S_diff ⊆ S := Finset.filter_subset _ S
  have hsum_diff : ∑ e ∈ S, (blockEdgeProb B hdisj e : ℝ) =
      ∑ e ∈ S_diff, (blockEdgeProb B hdisj e : ℝ) := by
    rw [← Finset.sum_subset hS_sub]
    exact fun e heS hnot ↦ by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨heS, hne⟩)
  let P_ord : Finset (V × V) := Finset.univ.filter fun p ↦
    m ≤ blockIndex hdisj p.1 ∧ blockIndex hdisj p.1 < blockIndex hdisj p.2
  have hbij : ∑ e ∈ S_diff, (blockEdgeProb B hdisj e : ℝ) =
      ∑ p ∈ P_ord, (1 / (#(B (blockIndex hdisj p.2)) : ℝ)) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun _ hp₁ _ hp₂ hEq ↦ ?_)
      (fun e he ↦ ?_)
      (fun p hp ↦ (coe_blockEdgeProb_of_lt hdisj (Finset.mem_filter.mp hp).2.2).symm)
    · obtain ⟨_, hm₁, hlt⟩ := Finset.mem_filter.mp hp
      have hne_v : p.1 ≠ p.2 := fun h ↦ hlt.ne (congrArg (blockIndex hdisj) h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hne_v), fun u hu ↦ ?_⟩, ?_⟩
      · rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact hm₁
        · exact hm₁.trans hlt.le
      · rw [coe_blockEdgeProb_of_lt hdisj hlt]
        have hpos₂ : (0 : ℝ) < (#(B (blockIndex hdisj p.2)) : ℝ) :=
          by exact_mod_cast hpos (blockIndex hdisj p.2)
        positivity
    · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h12, h21⟩
      · exact Prod.ext h1 h2
      · exact False.elim (lt_asymm (Finset.mem_filter.mp hp₁).2.2
          (h12 ▸ h21 ▸ (Finset.mem_filter.mp hp₂).2.2))
    · obtain ⟨heS, hne0⟩ := Finset.mem_filter.mp he
      obtain ⟨_, hm_all⟩ := Finset.mem_filter.mp heS
      induction e using Sym2.ind with | _ u v =>
      rcases lt_or_gt_of_ne (fun hsame ↦ hne0 (coe_blockEdgeProb_same hdisj hsame)) with hlt | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hm_all u (Sym2.mem_mk_left u v), hlt⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hm_all v (Sym2.mem_mk_right u v), hgt⟩, Sym2.eq_swap⟩
  rw [hsum_diff, hbij]
  let idxPairs : Finset (Sigma fun _ : Fin k ↦ Fin k) :=
    (Finset.univ.filter (m ≤ ·)).sigma fun ℓ ↦ Finset.univ.filter (ℓ < ·)
  have hpart : P_ord =
      idxPairs.biUnion (fun q ↦ blockFiberFinset hdisj q.1 ×ˢ blockFiberFinset hdisj q.2) := by
    ext ⟨u, v⟩
    simp only [P_ord, idxPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_sigma, Finset.mem_product, mem_blockFiberFinset_iff]
    exact ⟨fun ⟨hmu, hlt⟩ ↦ ⟨⟨blockIndex hdisj u, blockIndex hdisj v⟩, ⟨hmu, hlt⟩, rfl, rfl⟩,
      fun ⟨⟨ℓ, ℓ'⟩, ⟨hmℓ, hlt⟩, hu, hv⟩ ↦ ⟨hu ▸ hmℓ, hu.symm ▸ hv.symm ▸ hlt⟩⟩
  have hdisj_fib : (idxPairs : Set (Sigma fun _ : Fin k ↦ Fin k)).PairwiseDisjoint
      (fun q ↦ blockFiberFinset hdisj q.1 ×ˢ blockFiberFinset hdisj q.2) := by
    intro q₁ _ q₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨u, v⟩ h₁ h₂ ↦ hne ?_
    have hfst := ((mem_blockFiberFinset_iff hdisj).mp (Finset.mem_product.mp h₁).1).symm.trans
      ((mem_blockFiberFinset_iff hdisj).mp (Finset.mem_product.mp h₂).1)
    have hsnd := ((mem_blockFiberFinset_iff hdisj).mp (Finset.mem_product.mp h₁).2).symm.trans
      ((mem_blockFiberFinset_iff hdisj).mp (Finset.mem_product.mp h₂).2)
    cases q₁; cases q₂; subst hfst; subst hsnd; rfl
  rw [hpart, Finset.sum_biUnion hdisj_fib, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hinner : ∀ ℓ' ∈ Finset.univ.filter (ℓ < ·),
      ∑ p ∈ blockFiberFinset hdisj ℓ ×ˢ blockFiberFinset hdisj ℓ',
          (1 / (#(B (blockIndex hdisj p.2)) : ℝ)) = (#(B ℓ) : ℝ) := fun ℓ' _ ↦ by
    have hcongr : ∑ p ∈ blockFiberFinset hdisj ℓ ×ˢ blockFiberFinset hdisj ℓ',
        (1 / (#(B (blockIndex hdisj p.2)) : ℝ)) =
        ∑ _p ∈ blockFiberFinset hdisj ℓ ×ˢ blockFiberFinset hdisj ℓ', (1 / (#(B ℓ') : ℝ)) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(mem_blockFiberFinset_iff hdisj).mp (Finset.mem_product.mp hp).2]
    rw [hcongr, Finset.sum_const, Finset.card_product, card_blockFiberFinset,
      card_blockFiberFinset, nsmul_eq_mul, Nat.cast_mul]
    have hpos' : ((#(B ℓ') : ℝ)) ≠ 0 := by exact_mod_cast (hpos ℓ').ne'
    field_simp [hpos']
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_fin_filter_gt, nsmul_eq_mul,
    Nat.cast_mul]

/-- Upper bound $k^2 |B_m|$ on the expected number of edges of `blockRandomMeasure B hdisj` with
both endpoints in `{u | m ≤ blockIndex hdisj u}` when the block sizes are antitone and positive. -/
theorem integral_ncard_edgeSet_ge_le_blockRandomMeasure {α : Type*} {k : ℕ}
    (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hanti : Antitone (fun i : Fin k ↦ #(B i))) (hpos : ∀ i : Fin k, 0 < #(B i)) (m : Fin k) :
    ∫ G, ({e ∈ G.edgeSet | ∀ u ∈ e, m ≤ blockIndex hdisj u}.ncard : ℝ)
        ∂(blockRandomMeasure B hdisj) ≤
      (k : ℝ) ^ 2 * (#(B m) : ℝ) := by
  rw [integral_ncard_edgeSet_ge_eq_blockRandomMeasure B hdisj hpos m]
  calc
    ∑ ℓ ∈ Finset.univ.filter (m ≤ ·), (((k - 1 - ℓ.1) * #(B ℓ) : ℕ) : ℝ)
        ≤ ∑ _ℓ ∈ Finset.univ.filter (m ≤ ·), ((k : ℝ) * (#(B m) : ℝ)) :=
      Finset.sum_le_sum fun ℓ hℓ ↦ by
        exact_mod_cast Nat.mul_le_mul (by omega) (hanti (Finset.mem_filter.mp hℓ).2)
    _ = (#(Finset.univ.filter (m ≤ ·)) : ℝ) * ((k : ℝ) * (#(B m) : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * ((k : ℝ) * (#(B m) : ℝ)) := by
      have hcard : #(Finset.univ.filter (m ≤ ·)) ≤ k :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      gcongr
    _ = (k : ℝ) ^ 2 * (#(B m) : ℝ) := by ring

end ReusableBounds

/-! ### 3. Fractional Chromatic Number Lower Bound (Lemma 2.2) -/

section FractionalChromaticLowerBound

private lemma log_ek_div_log_le {k : ℕ} (hk : 3 ≤ k) :
    Real.log (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ)) ≤ (5 * Real.log (k : ℝ) - 1) / 2 := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_gt1 : 1 < Real.log (k : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hk3)
  have hlog_log_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlogk_gt1
  rw [Real.log_div (by positivity) (by linarith), Real.log_mul (Real.exp_pos 1).ne' hk_pos.ne',
    Real.log_exp]
  linarith

private lemma log_sub_two_sq_div_le {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : (k : ℝ) ≤ x) :
    Real.log x - 2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * x ≤ -(Real.log (k : ℝ)) ^ 2 := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_gt1 : 1 < Real.log (k : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hk3)
  have hlog_yk := Real.log_le_sub_one_of_pos (div_pos (hk_pos.trans_le hx) hk_pos)
  have hlog_x : Real.log x = Real.log (k : ℝ) + Real.log (x / (k : ℝ)) := by
    rw [Real.log_div (hk_pos.trans_le hx).ne' hk_pos.ne']; ring
  have hy1 : 0 ≤ x / (k : ℝ) - 1 := sub_nonneg.mpr ((one_le_div hk_pos).mpr hx)
  have hsq : (1 : ℝ) ≤ 2 * (Real.log (k : ℝ)) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq hy1
  have hident : 2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * x =
      2 * (Real.log (k : ℝ)) ^ 2 * (x / (k : ℝ)) := by ring
  have hklog : Real.log (k : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith
  linarith

private lemma exists_indepSet_profile_of_fractionalChromaticNumber_le {α : Type*} {k : ℕ}
    (hk : 3 ≤ k) (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hmin : ∀ i : Fin k, k ≤ #(B i)) {G : SimpleGraph ↥(blockUnion B)}
    (hG : G.fractionalChromaticNumber ≤ (k : ℝ) / (10 * Real.log (k : ℝ))) :
    ∃ t : Fin k → ℕ,
      (∀ i : Fin k, t i = 0 ∨
        (Real.log (k : ℝ) / (k : ℝ) * (#(B i) : ℝ) ≤ (t i : ℝ) ∧ t i ≤ #(B i))) ∧
      9 * Real.log (k : ℝ) ≤ ∑ i : Fin k, (t i : ℝ) / (#(B i) : ℝ) ∧
      ∃ J : Finset ↥(blockUnion B), G.IsIndepSet (J : Set ↥(blockUnion B)) ∧
        ∀ i : Fin k, #(J.filter (fun u ↦ blockIndex hdisj u = i)) = t i := by
  classical
  let V := ↥(blockUnion B)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hBi_pos : ∀ i : Fin k, (0 : ℝ) < (#(B i) : ℝ) :=
    fun i ↦ by exact_mod_cast lt_of_lt_of_le (by omega) (hmin i)
  let w : V → ℝ := fun u ↦ 1 / (#(B (blockIndex hdisj u)) : ℝ)
  have hw_sum : ∑ u : V, w u = (k : ℝ) := by
    rw [biUnion_univ_blockFiberFinset hdisj,
      Finset.sum_biUnion (pairwiseDisjoint_blockFiberFinset hdisj _)]
    have hblock : ∀ i : Fin k, ∑ u ∈ blockFiberFinset hdisj i, w u = 1 := fun i ↦ by
      have hc : ∑ u ∈ blockFiberFinset hdisj i, w u =
          ∑ _u ∈ blockFiberFinset hdisj i, (1 / (#(B i) : ℝ)) :=
        Finset.sum_congr rfl fun u hu ↦ by
          dsimp only [w]; rw [(mem_blockFiberFinset_iff hdisj).mp hu]
      rw [hc, Finset.sum_const, card_blockFiberFinset, nsmul_eq_mul]
      exact mul_one_div_cancel (hBi_pos i).ne'
    simp_rw [hblock]; simp
  have hex_I : ∃ S : Finset V, S ∈ G.indepSets ∧ 10 * Real.log (k : ℝ) ≤ ∑ u ∈ S, w u := by
    by_contra hno; push Not at hno
    obtain ⟨I_max, hI_mem, hI_ge⟩ := Finset.exists_max_image G.indepSets
      (fun S ↦ ∑ u ∈ S, w u) ⟨∅, G.empty_mem_indepSets⟩
    let M : ℝ := ∑ u ∈ I_max, w u
    have hx₀ : (B ⟨0, by omega⟩).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hmin ⟨0, by omega⟩))
    let u₀ : V := ⟨hx₀.choose, mem_blockUnion_iff.mpr ⟨⟨0, by omega⟩, hx₀.choose_spec⟩⟩
    have hM_pos : 0 < M := lt_of_lt_of_le (one_div_pos.mpr (hBi_pos (blockIndex hdisj u₀)))
      (by simpa only [M, w, Finset.sum_singleton] using hI_ge {u₀} (G.singleton_mem_indepSets u₀))
    have hμ' : G.IsFractionalClique (fun u ↦ w u / M) :=
      ⟨fun u ↦ div_nonneg (one_div_nonneg.mpr (hBi_pos (blockIndex hdisj u)).le) hM_pos.le,
        fun S hS ↦ by rw [← Finset.sum_div]; exact (div_le_one hM_pos).mpr (hI_ge S hS)⟩
    have hle' := (le_fractionalCliqueNumber_of_isFractionalClique hμ').trans
      (G.fractionalCliqueNumber_eq_fractionalChromaticNumber.le.trans hG)
    rw [← Finset.sum_div, hw_sum] at hle'
    linarith [div_lt_div_of_pos_left hk_pos hM_pos (hno I_max hI_mem)]
  obtain ⟨S₀, hI_ind, hI_sum⟩ := hex_I
  have hI_sum_blocks : ∑ u ∈ S₀, w u =
      ∑ i : Fin k, (#(S₀.filter (fun u ↦ blockIndex hdisj u = i)) : ℝ) / (#(B i) : ℝ) := by
    have hpartI : S₀ = Finset.univ.biUnion (fun i : Fin k ↦
        S₀.filter (fun u ↦ blockIndex hdisj u = i)) := by
      ext u; rw [Finset.mem_biUnion]
      exact ⟨fun hu ↦ ⟨blockIndex hdisj u, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩,
        fun ⟨_, _, hu⟩ ↦ (Finset.mem_filter.mp hu).1⟩
    have hdisjI : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun i : Fin k ↦ S₀.filter (fun u ↦ blockIndex hdisj u = i)) := fun _ _ _ _ hij ↦
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hij ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    conv_lhs => rw [hpartI]
    rw [Finset.sum_biUnion hdisjI]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : ∑ u ∈ S₀.filter (fun u ↦ blockIndex hdisj u = i), w u =
        ∑ _u ∈ S₀.filter (fun u ↦ blockIndex hdisj u = i), (1 / (#(B i) : ℝ)) :=
      Finset.sum_congr rfl fun u hu ↦ by dsimp only [w]; rw [(Finset.mem_filter.mp hu).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  let heavy : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦
    Real.log (k : ℝ) / (k : ℝ) * (#(B i) : ℝ) ≤ (#(S₀.filter (fun u ↦ blockIndex hdisj u = i)) : ℝ)
  let J : Finset V := heavy.biUnion fun i ↦ S₀.filter (fun u ↦ blockIndex hdisj u = i)
  have hJ_ind : G.IsIndepSet (J : Set V) :=
    (mem_indepSets_iff.mp hI_ind).mono (Finset.coe_subset.mpr
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _))
  have hJ_inter : ∀ i : Fin k, J.filter (fun u ↦ blockIndex hdisj u = i) =
      if i ∈ heavy then S₀.filter (fun u ↦ blockIndex hdisj u = i) else ∅ := by
    intro i; ext u; by_cases hi : i ∈ heavy
    · simp only [J, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨_, _, huI, _⟩, hui⟩ ↦ ⟨huI, hui⟩, fun ⟨huI, hui⟩ ↦ ⟨⟨i, hi, huI, hui⟩, hui⟩⟩
    · simp only [J, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_biUnion, Finset.notMem_empty,
        iff_false, not_and]
      rintro ⟨j, hj, _, huj⟩ hui; exact hi (hui ▸ huj ▸ hj)
  let t : Fin k → ℕ := fun i ↦ #(J.filter (fun u ↦ blockIndex hdisj u = i))
  refine ⟨t, fun i ↦ ?_, ?_, J, hJ_ind, fun _ ↦ rfl⟩
  · dsimp only [t]; rw [hJ_inter i]; by_cases hi : i ∈ heavy
    · rw [ite_eq_left hi]; refine Or.inr ⟨(Finset.mem_filter.mp hi).2, ?_⟩
      exact (Finset.card_le_card fun u hu ↦ (mem_blockFiberFinset_iff hdisj).mpr
        (Finset.mem_filter.mp hu).2).trans_eq (card_blockFiberFinset hdisj i)
    · rw [ite_eq_right hi]; exact Or.inl Finset.card_empty
  · have hsplit : ∑ i : Fin k, (#(S₀.filter (fun u ↦ blockIndex hdisj u = i)) : ℝ) / (#(B i) : ℝ) =
        (∑ i ∈ heavy, (t i : ℝ) / (#(B i) : ℝ)) +
          ∑ i ∈ Finset.univ \ heavy,
            (#(S₀.filter (fun u ↦ blockIndex hdisj u = i)) : ℝ) / (#(B i) : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin k ↦ Real.log (k : ℝ) / (k : ℝ) * (#(B i) : ℝ) ≤
          (#(S₀.filter (fun u ↦ blockIndex hdisj u = i)) : ℝ))]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i hi ↦ by dsimp only [t]; rw [hJ_inter i, ite_eq_left hi])
        (Finset.sum_congr (by ext i; simp [heavy]) fun _ _ ↦ rfl)
    have hlight : ∑ i ∈ Finset.univ \ heavy,
        (#(S₀.filter (fun u ↦ blockIndex hdisj u = i)) : ℝ) / (#(B i) : ℝ) ≤
          Real.log (k : ℝ) := calc
      ∑ i ∈ Finset.univ \ heavy,
          (#(S₀.filter (fun u ↦ blockIndex hdisj u = i)) : ℝ) / (#(B i) : ℝ)
          ≤ ∑ _i : Fin k, (Real.log (k : ℝ) / (k : ℝ)) :=
        (Finset.sum_le_sum fun i hi ↦ (div_le_iff₀ (hBi_pos i)).mpr <| le_of_lt <|
          not_le.mp fun hle ↦ (Finset.mem_sdiff.mp hi).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)).trans <|
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
      _ = Real.log (k : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hk_pos.ne']
    have hsum_t : ∑ i : Fin k, (t i : ℝ) / (#(B i) : ℝ) =
        ∑ i ∈ heavy, (t i : ℝ) / (#(B i) : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ heavy)]
      intro i _ hnot
      dsimp only [t]; rw [hJ_inter i, ite_eq_right hnot, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hI_sum_blocks, hsplit] at hI_sum; linarith

private lemma quadratic_cross_block_sum_ge {k : ℕ} (b t : Fin k → ℕ)
    (hanti : Antitone b) (hb_pos : ∀ i : Fin k, 0 < b i) (ht_le : ∀ i : Fin k, t i ≤ b i)
    (P : Finset (Fin k)) (hsum : 9 * Real.log (k : ℝ) ≤ ∑ i ∈ P, (t i : ℝ) / (b i : ℝ)) :
    (9 * Real.log (k : ℝ) - 1) / 2 * (∑ i ∈ P, (t i : ℝ)) ≤
      ∑ p ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2), (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.2 : ℝ) := by
  classical
  have hbp : ∀ i : Fin k, (0 : ℝ) < (b i : ℝ) := fun i ↦ by exact_mod_cast hb_pos i
  let ltSet := (P ×ˢ P).filter (fun p ↦ p.1 < p.2)
  have hstep1 : ∑ p ∈ ltSet, (1 / 2 : ℝ) *
        ((t p.1 : ℝ) * (t p.2 : ℝ) / (b p.1 : ℝ) + (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.2 : ℝ)) ≤
      ∑ p ∈ ltSet, (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.2 : ℝ) :=
    Finset.sum_le_sum fun p hp ↦ by
      have hdiv : (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.1 : ℝ) ≤
          (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.2 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (hbp p.2)
          (by exact_mod_cast hanti (Finset.mem_filter.mp hp).2.le)
      linarith
  have hstep2 : ∑ p ∈ ltSet, (1 / 2 : ℝ) *
        ((t p.1 : ℝ) * (t p.2 : ℝ) / (b p.1 : ℝ) + (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.2 : ℝ)) =
      (1 / 2 : ℝ) * ∑ p ∈ P.offDiag, (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.1 : ℝ) := by
    let gtSet := (P ×ˢ P).filter (fun p ↦ p.2 < p.1)
    have hunion : P.offDiag = ltSet ∪ gtSet := by
      ext ⟨i, j⟩; simp only [Finset.mem_offDiag, ltSet, gtSet, Finset.mem_filter,
        Finset.mem_product, Finset.mem_union]
      exact ⟨fun ⟨hi, hj, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨⟨hi, hj⟩, ·⟩) (⟨⟨hi, hj⟩, ·⟩),
        fun h ↦ h.elim (fun ⟨⟨hi, hj⟩, hlt⟩ ↦ ⟨hi, hj, hlt.ne⟩)
          (fun ⟨⟨hi, hj⟩, hgt⟩ ↦ ⟨hi, hj, hgt.ne'⟩)⟩
    have hdisj_lg : Disjoint ltSet gtSet := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    have hswap : ∑ p ∈ gtSet, (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.1 : ℝ) =
        ∑ p ∈ ltSet, (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.2 : ℝ) :=
      Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2,
            (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2,
            (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩, (Finset.mem_filter.mp hp).2⟩,
          rfl⟩) (fun _ _ ↦ by dsimp only; ring)
    rw [hunion, Finset.sum_union hdisj_lg, hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hstep3 : ∑ p ∈ P.offDiag, (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.1 : ℝ) =
      (∑ i ∈ P, (t i : ℝ) / (b i : ℝ)) * (∑ j ∈ P, (t j : ℝ)) -
        ∑ i ∈ P, (t i : ℝ) ^ 2 / (b i : ℝ) := by
    have hprod : (∑ i ∈ P, (t i : ℝ) / (b i : ℝ)) * (∑ j ∈ P, (t j : ℝ)) =
        (∑ i ∈ P, (t i : ℝ) ^ 2 / (b i : ℝ)) +
          ∑ p ∈ P.offDiag, (t p.1 : ℝ) * (t p.2 : ℝ) / (b p.1 : ℝ) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag P), Finset.sum_diag]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _)
    linarith
  have hdiag_le : ∑ i ∈ P, (t i : ℝ) ^ 2 / (b i : ℝ) ≤ ∑ i ∈ P, (t i : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ by
      have h1 : (t i : ℝ) / (b i : ℝ) ≤ 1 := (div_le_one (hbp i)).mpr (by exact_mod_cast ht_le i)
      rw [sq, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have hsum_t : 0 ≤ ∑ i ∈ P, (t i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hsum hsum_t
  dsimp only [ltSet] at hstep1 hstep2; linarith

private lemma blockRandomMeasure_indepSet_profile_le {α : Type*} {k : ℕ}
    (hk : 3 ≤ k) (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hanti : Antitone (fun i : Fin k ↦ #(B i))) (hmin : ∀ i : Fin k, k ≤ #(B i))
    (t : Fin k → ℕ)
    (ht_cond : ∀ i : Fin k, t i = 0 ∨
      (Real.log (k : ℝ) / (k : ℝ) * (#(B i) : ℝ) ≤ (t i : ℝ) ∧ t i ≤ #(B i)))
    (ht_sum : 9 * Real.log (k : ℝ) ≤ ∑ i : Fin k, (t i : ℝ) / (#(B i) : ℝ)) :
    (blockRandomMeasure B hdisj).real
        {G : SimpleGraph ↥(blockUnion B) |
          ∃ J : Finset ↥(blockUnion B), G.IsIndepSet (J : Set ↥(blockUnion B)) ∧
            ∀ i : Fin k, #(J.filter (fun u ↦ blockIndex hdisj u = i)) = t i} ≤
      Real.exp (-2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < t i), (#(B i) : ℝ)) := by
  classical
  let V := ↥(blockUnion B)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hk3)
  let P : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 0 < t i)
  let choices : Finset (∀ i : Fin k, Finset V) :=
    Fintype.piFinset fun i : Fin k ↦ Finset.powersetCard (t i) (blockFiberFinset hdisj i)
  let crossPairs : (∀ i : Fin k, Finset V) → Finset (Sym2 V) := fun S ↦
    ((P ×ˢ P).filter (fun p ↦ p.1 < p.2)).biUnion fun p ↦
      (S p.1 ×ˢ S p.2).image (fun uv : V × V ↦ s(uv.1, uv.2))
  let cylNoEdge : Finset (Sym2 V) → Set (SimpleGraph V) := fun E ↦ {G | ∀ e ∈ E, e ∉ G.edgeSet}
  have hsub : {G : SimpleGraph V | ∃ J : Finset V, G.IsIndepSet (J : Set V) ∧
      ∀ i : Fin k, #(J.filter (fun u ↦ blockIndex hdisj u = i)) = t i} ⊆
        ⋃ S ∈ choices, cylNoEdge (crossPairs S) := by
    intro G ⟨J, hJ_ind, hJ_card⟩
    let S : ∀ i : Fin k, Finset V := fun i ↦ J.filter (fun u ↦ blockIndex hdisj u = i)
    have hS_mem : S ∈ choices := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_powersetCard.mpr
      ⟨fun u hu ↦ (mem_blockFiberFinset_iff hdisj).mpr (Finset.mem_filter.mp hu).2, hJ_card i⟩
    refine Set.mem_iUnion₂.mpr ⟨S, hS_mem, fun e he heG ↦ ?_⟩
    obtain ⟨p, hp, he_img⟩ := Finset.mem_biUnion.mp he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he_img
    obtain ⟨huS, hvS⟩ := Finset.mem_product.mp huv
    have huv_ne : u ≠ v := fun h ↦ (Finset.mem_filter.mp hp).2.ne <|
      (Finset.mem_filter.mp huS).2.symm.trans
        ((congrArg (blockIndex hdisj) h).trans (Finset.mem_filter.mp hvS).2)
    exact hJ_ind (Finset.mem_filter.mp huS).1 (Finset.mem_filter.mp hvS).1 huv_ne
      (G.mem_edgeSet.mp heG)
  have hcyl_le : ∀ S ∈ choices,
      (blockRandomMeasure B hdisj).real (cylNoEdge (crossPairs S)) ≤
        ∏ p ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2),
          Real.exp (-(t p.1 : ℝ) * (t p.2 : ℝ) / (#(B p.2) : ℝ)) := by
    intro S hS
    have hS_spec := Fintype.mem_piFinset.mp hS
    have hmem_idx : ∀ {i : Fin k} {u : V}, u ∈ S i → blockIndex hdisj u = i := fun {i u} hu ↦
      (mem_blockFiberFinset_iff hdisj).mp ((Finset.mem_powersetCard.mp (hS_spec i)).1 hu)
    have hnd : ∀ e ∈ crossPairs S, ¬ e.IsDiag := by
      intro e he
      obtain ⟨p, hp, he_img⟩ := Finset.mem_biUnion.mp he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he_img
      obtain ⟨huS, hvS⟩ := Finset.mem_product.mp huv
      exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ (Finset.mem_filter.mp hp).2.ne
        ((hmem_idx huS).symm.trans ((congrArg (blockIndex hdisj) h).trans (hmem_idx hvS)))
    have hdisj_cross : (((P ×ˢ P).filter (fun p ↦ p.1 < p.2) : Finset (Fin k × Fin k)) :
        Set (Fin k × Fin k)).PairwiseDisjoint
        (fun p ↦ (S p.1 ×ˢ S p.2).image (fun uv : V × V ↦ s(uv.1, uv.2))) := by
      intro p₁ hp₁ p₂ hp₂ hne
      refine Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ hne ?_
      obtain ⟨⟨u₁, v₁⟩, huv₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨⟨u₂, v₂⟩, huv₂, hEq⟩ := Finset.mem_image.mp he₂
      have hu₁ := hmem_idx (Finset.mem_product.mp huv₁).1
      have hv₁ := hmem_idx (Finset.mem_product.mp huv₁).2
      have hu₂ := hmem_idx (Finset.mem_product.mp huv₂).1
      have hv₂ := hmem_idx (Finset.mem_product.mp huv₂).2
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Prod.ext (hu₁.symm.trans hu₂) (hv₁.symm.trans hv₂)
      · exact False.elim (lt_asymm (Finset.mem_filter.mp hp₁).2
          (hu₁ ▸ hv₁ ▸ hu₂.symm ▸ hv₂.symm ▸ (Finset.mem_filter.mp hp₂).2))
    rw [blockRandomMeasure_def,
      inhomogeneousRandomMeasure_real_absent (blockEdgeProb B hdisj) hnd,
      Finset.prod_biUnion hdisj_cross]
    refine Finset.prod_le_prod₀
      (fun _ _ ↦ Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (blockEdgeProb B hdisj e).2.2)
      fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hinj : Set.InjOn (fun uv : V × V ↦ s(uv.1, uv.2))
        ((S p.1 ×ˢ S p.2 : Finset (V × V)) : Set (V × V)) := by
      intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (hlt.ne ((hmem_idx (Finset.mem_product.mp h₁).1).symm.trans
          (hmem_idx (Finset.mem_product.mp h₂).2)))
    rw [Finset.prod_image hinj]
    have hcongr : ∏ uv ∈ S p.1 ×ˢ S p.2, (1 - (blockEdgeProb B hdisj s(uv.1, uv.2) : ℝ)) =
        ∏ _uv ∈ S p.1 ×ˢ S p.2, (1 - 1 / (#(B p.2) : ℝ)) :=
      Finset.prod_congr rfl fun ⟨u, v⟩ huv ↦ by
        have hu := hmem_idx (Finset.mem_product.mp huv).1
        have hv := hmem_idx (Finset.mem_product.mp huv).2
        rw [coe_blockEdgeProb_of_lt hdisj (hu.symm ▸ hv.symm ▸ hlt), hv]
    have h1sub_nonneg : 0 ≤ 1 - 1 / (#(B p.2) : ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀
        (by exact_mod_cast (show 1 ≤ #(B p.2) from lt_of_lt_of_le (by omega) (hmin p.2)))
        (by positivity))
    have h1sub_le : 1 - 1 / (#(B p.2) : ℝ) ≤ Real.exp (-(1 / (#(B p.2) : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (#(B p.2) : ℝ)))]
    rw [hcongr, Finset.prod_const, Finset.card_product,
      (Finset.mem_powersetCard.mp (hS_spec p.1)).2, (Finset.mem_powersetCard.mp (hS_spec p.2)).2]
    exact (pow_le_pow_left₀ h1sub_nonneg h1sub_le _).trans_eq <| by
      rw [← Real.exp_nat_mul, Nat.cast_mul]; congr 1; ring
  have hchoices_card : (#choices : ℝ) ≤
      ∏ i ∈ P, (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ)) ^ (t i) := by
    have hcard_eq : (#choices : ℝ) = ∏ i ∈ P, ((#(B i)).choose (t i) : ℝ) := by
      rw [Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_subset (Finset.subset_univ P)]
      · exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Finset.card_powersetCard, card_blockFiberFinset]
      · intro i _ hnot
        have ht0 : t i = 0 := Nat.eq_zero_of_not_pos fun hp ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        simp [ht0]
    rw [hcard_eq]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i hi ↦ ?_
    have hti_pos : 1 ≤ t i := (Finset.mem_filter.mp hi).2
    have hti_ge := ((ht_cond i).resolve_left (by omega)).1
    have hti_rpos : (0 : ℝ) < (t i : ℝ) := by exact_mod_cast hti_pos
    have hfrac_le : Real.exp 1 * (#(B i) : ℝ) / (t i : ℝ) ≤
        Real.exp 1 * (k : ℝ) / Real.log (k : ℝ) := by
      rw [div_le_div_iff₀ hti_rpos hlogk_pos]
      have hmul2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hti_ge (Real.exp_pos 1).le) hk_pos.le
      have hrew : Real.exp 1 * (Real.log (k : ℝ) / (k : ℝ) * (#(B i) : ℝ)) * (k : ℝ) =
          Real.exp 1 * (#(B i) : ℝ) * Real.log (k : ℝ) := by field_simp [hk_pos.ne']
      linarith
    exact (nat_choose_le_exp_mul_div_pow hti_pos).trans
      (pow_le_pow_left₀ (by positivity) hfrac_le (t i))
  have hprod_choices_exp :
      (∏ i ∈ P, (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ)) ^ (t i)) *
        (∏ p ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2),
          Real.exp (-(t p.1 : ℝ) * (t p.2 : ℝ) / (#(B p.2) : ℝ))) =
      Real.exp (Real.log (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ)) * (∑ i ∈ P, (t i : ℝ)) -
        ∑ p ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2),
          (t p.1 : ℝ) * (t p.2 : ℝ) / (#(B p.2) : ℝ)) := by
    have hek_pos : 0 < Real.exp 1 * (k : ℝ) / Real.log (k : ℝ) := by positivity
    have h1 : ∏ i ∈ P, (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ)) ^ (t i) =
        Real.exp (Real.log (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ)) * (∑ i ∈ P, (t i : ℝ))) := by
      have hc : ∏ i ∈ P, (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ)) ^ (t i) =
          ∏ i ∈ P, Real.exp ((t i : ℝ) * Real.log (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ))) :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hek_pos, mul_comm]
      rw [hc, ← Real.exp_sum, ← Finset.sum_mul, mul_comm]
    have h2 : ∏ p ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2),
          Real.exp (-(t p.1 : ℝ) * (t p.2 : ℝ) / (#(B p.2) : ℝ)) =
        Real.exp (-∑ p ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2),
          (t p.1 : ℝ) * (t p.2 : ℝ) / (#(B p.2) : ℝ)) := by
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [h1, h2, ← Real.exp_add, sub_eq_add_neg]
  have ht_sum_P : 9 * Real.log (k : ℝ) ≤ ∑ i ∈ P, (t i : ℝ) / (#(B i) : ℝ) := by
    rwa [← Finset.sum_subset (Finset.subset_univ P) fun i _ hnot ↦ by
      have ht0 : t i = 0 := Nat.eq_zero_of_not_pos fun hp ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
      simp [ht0]] at ht_sum
  have hquad := quadratic_cross_block_sum_ge (fun i ↦ #(B i)) t hanti
    (fun i ↦ lt_of_lt_of_le (by omega) (hmin i))
    (fun i ↦ (ht_cond i).elim (fun h0 ↦ by simp [h0]) And.right) P ht_sum_P
  have hsum_t_ge : Real.log (k : ℝ) / (k : ℝ) * (∑ i ∈ P, (#(B i) : ℝ)) ≤
      ∑ i ∈ P, (t i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ ((ht_cond i).resolve_left (Finset.mem_filter.mp hi).2.ne').1
  have hsum_t_nonneg : 0 ≤ ∑ i ∈ P, (t i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hexp_arg_le :
      Real.log (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ)) * (∑ i ∈ P, (t i : ℝ)) -
        (∑ p ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2),
          (t p.1 : ℝ) * (t p.2 : ℝ) / (#(B p.2) : ℝ)) ≤
      -2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * (∑ i ∈ P, (#(B i) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (log_ek_div_log_le hk) hsum_t_nonneg
    have h2 := mul_le_mul_of_nonpos_left hsum_t_ge (show -2 * Real.log (k : ℝ) ≤ 0 by linarith)
    have hrew : -2 * Real.log (k : ℝ) * (Real.log (k : ℝ) / (k : ℝ) * (∑ i ∈ P, (#(B i) : ℝ))) =
        -2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * (∑ i ∈ P, (#(B i) : ℝ)) := by ring
    linarith
  calc
    (blockRandomMeasure B hdisj).real
        {G : SimpleGraph V | ∃ J : Finset V, G.IsIndepSet (J : Set V) ∧
          ∀ i : Fin k, #(J.filter (fun u ↦ blockIndex hdisj u = i)) = t i}
        ≤ ∑ S ∈ choices, (blockRandomMeasure B hdisj).real (cylNoEdge (crossPairs S)) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ (#choices : ℝ) * ∏ p ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2),
          Real.exp (-(t p.1 : ℝ) * (t p.2 : ℝ) / (#(B p.2) : ℝ)) :=
      (Finset.sum_le_sum fun S hS ↦ hcyl_le S hS).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (∏ i ∈ P, (Real.exp 1 * (k : ℝ) / Real.log (k : ℝ)) ^ (t i)) *
          (∏ p ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2),
            Real.exp (-(t p.1 : ℝ) * (t p.2 : ℝ) / (#(B p.2) : ℝ))) :=
      mul_le_mul_of_nonneg_right hchoices_card (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    _ ≤ Real.exp (-2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * (∑ i ∈ P, (#(B i) : ℝ))) :=
      hprod_choices_exp ▸ Real.exp_le_exp.mpr hexp_arg_le

/-- Fractional chromatic number tail bound for the unbalanced block random graph: for $k \ge 3$ and
pairwise disjoint blocks $B_0, \dots, B_{k-1}$ with $|B_0| \ge \dots \ge |B_{k-1}| \ge k$,
$$\mathbb{P}\!\left[\chi_f(G_{\mathcal{B}}) \le \frac{k}{10 \log k}\right]
  \le \left(1 + k^{-\log k}\right)^k - 1.$$ -/
theorem blockRandomMeasure_fractionalChromaticNumber_le {α : Type*} {k : ℕ}
    (hk : 3 ≤ k) (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hanti : Antitone (fun i : Fin k ↦ #(B i))) (hmin : ∀ i : Fin k, k ≤ #(B i)) :
    (blockRandomMeasure B hdisj).real
        {G : SimpleGraph ↥(blockUnion B) |
          G.fractionalChromaticNumber ≤ (k : ℝ) / (10 * Real.log (k : ℝ))} ≤
      (1 + (k : ℝ) ^ (-Real.log (k : ℝ))) ^ k - 1 := by
  classical
  let V := ↥(blockUnion B)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  let box : Finset (Fin k → ℕ) := Fintype.piFinset fun i : Fin k ↦ Finset.Icc 0 #(B i)
  let Tset : Finset (Fin k → ℕ) := box.filter fun t ↦
    (∀ i : Fin k, t i = 0 ∨
      (Real.log (k : ℝ) / (k : ℝ) * (#(B i) : ℝ) ≤ (t i : ℝ) ∧ t i ≤ #(B i))) ∧
    9 * Real.log (k : ℝ) ≤ ∑ i : Fin k, (t i : ℝ) / (#(B i) : ℝ)
  let Ev : (Fin k → ℕ) → Set (SimpleGraph V) := fun t ↦
    {G | ∃ J : Finset V, G.IsIndepSet (J : Set V) ∧
      ∀ i : Fin k, #(J.filter (fun u ↦ blockIndex hdisj u = i)) = t i}
  have hsub_ev : {G : SimpleGraph V |
      G.fractionalChromaticNumber ≤ (k : ℝ) / (10 * Real.log (k : ℝ))} ⊆ ⋃ t ∈ Tset, Ev t := by
    intro G hG
    obtain ⟨t, ht_cond, ht_sum, J, hJ_ind, hJ_card⟩ :=
      exists_indepSet_profile_of_fractionalChromaticNumber_le hk B hdisj hmin hG
    have ht_box : t ∈ box := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr
      ⟨Nat.zero_le _, (ht_cond i).elim (fun h0 ↦ by simp [h0]) And.right⟩
    exact Set.mem_iUnion₂.mpr
      ⟨t, Finset.mem_filter.mpr ⟨ht_box, ht_cond, ht_sum⟩, J, hJ_ind, hJ_card⟩
  let suppOf : (Fin k → ℕ) → Finset (Fin k) := fun t ↦ Finset.univ.filter (fun i : Fin k ↦ 0 < t i)
  let nonEmptySubs : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.erase ∅
  have hsupp_mem : ∀ t ∈ Tset, suppOf t ∈ nonEmptySubs := by
    intro t ht
    have ht_sum := (Finset.mem_filter.mp ht).2.2
    refine Finset.mem_erase.mpr ⟨fun hemp ↦ ?_, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    have h0 : ∀ i : Fin k, t i = 0 := fun i ↦ by_contra fun hne ↦ by
      have hm : i ∈ suppOf t := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne⟩
      rw [hemp] at hm; exact Finset.notMem_empty i hm
    simp only [h0, Nat.cast_zero, zero_div, Finset.sum_const_zero] at ht_sum
    have : 0 < Real.log (k : ℝ) :=
      lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hk3)
    linarith
  have hcard_fiber_le : ∀ P ∈ nonEmptySubs,
      #(Tset.filter (fun t ↦ suppOf t = P)) ≤ ∏ i ∈ P, #(B i) := by
    intro P _
    let posBox : Finset (Fin k → ℕ) := Fintype.piFinset fun i : Fin k ↦
      if i ∈ P then Finset.Icc 1 #(B i) else {0}
    have hsub_pos : Tset.filter (fun t ↦ suppOf t = P) ⊆ posBox := by
      intro t ht; obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht
      have ht_box := Fintype.mem_piFinset.mp (Finset.mem_filter.mp htT).1
      refine Fintype.mem_piFinset.mpr fun i ↦ ?_
      by_cases hi : i ∈ suppOf t
      · rw [ite_eq_left hi]
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_Icc.mp (ht_box i)).2⟩
      · rw [ite_eq_right hi, Finset.mem_singleton]
        exact Nat.eq_zero_of_not_pos fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
    calc
      #(Tset.filter (fun t ↦ suppOf t = P)) ≤ #posBox := Finset.card_le_card hsub_pos
      _ = ∏ i : Fin k, #(if i ∈ P then Finset.Icc 1 #(B i) else {0}) := Fintype.card_piFinset _
      _ = ∏ i ∈ P, #(B i) := by
        rw [← Finset.prod_subset (Finset.subset_univ P)]
        · exact Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi, Nat.card_Icc]; omega
        · intro i _ hi; rw [ite_eq_right hi, Finset.card_singleton]
  calc
    (blockRandomMeasure B hdisj).real
        {G : SimpleGraph V | G.fractionalChromaticNumber ≤ (k : ℝ) / (10 * Real.log (k : ℝ))}
        ≤ ∑ t ∈ Tset,
            Real.exp (-2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * ∑ i ∈ suppOf t, (#(B i) : ℝ)) :=
      (measureReal_mono hsub_ev (measure_ne_top _ _)).trans <|
        (measureReal_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun t ht ↦
          blockRandomMeasure_indepSet_profile_le hk B hdisj hanti hmin t
            (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
    _ = ∑ P ∈ nonEmptySubs, (#(Tset.filter (fun t ↦ suppOf t = P)) : ℝ) *
          Real.exp (-2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * ∑ i ∈ P, (#(B i) : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hsupp_mem]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      have hc : ∑ t ∈ Tset.filter (fun t ↦ suppOf t = P),
          Real.exp (-2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * ∑ i ∈ suppOf t, (#(B i) : ℝ)) =
          ∑ _t ∈ Tset.filter (fun t ↦ suppOf t = P),
            Real.exp (-2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * ∑ i ∈ P, (#(B i) : ℝ)) :=
        Finset.sum_congr rfl fun _ ht ↦ by rw [(Finset.mem_filter.mp ht).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ P ∈ nonEmptySubs, ((∏ i ∈ P, (#(B i) : ℝ)) *
          Real.exp (-2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * ∑ i ∈ P, (#(B i) : ℝ))) :=
      Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_right
        (by rw [← Nat.cast_prod]; exact_mod_cast hcard_fiber_le P hP) (Real.exp_pos _).le
    _ = ∑ P ∈ nonEmptySubs, ∏ i ∈ P, Real.exp (Real.log (#(B i) : ℝ) -
          2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * (#(B i) : ℝ)) := by
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      have h1 : ∏ i ∈ P, (#(B i) : ℝ) = ∏ i ∈ P, Real.exp (Real.log (#(B i) : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ (Real.exp_log
          (by exact_mod_cast lt_of_lt_of_le (by omega) (hmin i))).symm
      rw [h1, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← Real.exp_add]; congr 1; ring
    _ = (∏ i : Fin k, (1 + Real.exp (Real.log (#(B i) : ℝ) -
          2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * (#(B i) : ℝ)))) - 1 := by
      have hprod := Finset.prod_one_add (Finset.univ : Finset (Fin k))
        (f := fun i : Fin k ↦ Real.exp (Real.log (#(B i) : ℝ) -
          2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * (#(B i) : ℝ)))
      have herase := Finset.add_sum_erase ((Finset.univ : Finset (Fin k)).powerset)
        (fun P ↦ ∏ i ∈ P, Real.exp (Real.log (#(B i) : ℝ) -
          2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) * (#(B i) : ℝ))) (Finset.empty_mem_powerset _)
      simp only [Finset.prod_empty] at herase; dsimp only [nonEmptySubs]; linarith
    _ ≤ (∏ _i : Fin k, (1 + (k : ℝ) ^ (-Real.log (k : ℝ)))) - 1 :=
      sub_le_sub_right (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
        have hBi_ge : (k : ℝ) ≤ (#(B i) : ℝ) := by exact_mod_cast hmin i
        have hexp_le := Real.exp_le_exp.mpr (log_sub_two_sq_div_le hk hBi_ge)
        have hrpow : Real.exp (-(Real.log (k : ℝ)) ^ 2) = (k : ℝ) ^ (-Real.log (k : ℝ)) := by
          rw [Real.rpow_def_of_pos hk_pos]; congr 1; ring
        linarith) 1
    _ = (1 + (k : ℝ) ^ (-Real.log (k : ℝ))) ^ k - 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `ℝ≥0∞`-measure formulation of `blockRandomMeasure_fractionalChromaticNumber_le`. -/
theorem blockRandomMeasure_fractionalChromaticNumber_le_ennreal {α : Type*} {k : ℕ}
    (hk : 3 ≤ k) (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hanti : Antitone (fun i : Fin k ↦ #(B i))) (hmin : ∀ i : Fin k, k ≤ #(B i)) :
    blockRandomMeasure B hdisj
        {G : SimpleGraph ↥(blockUnion B) |
          G.fractionalChromaticNumber ≤ (k : ℝ) / (10 * Real.log (k : ℝ))} ≤
      ENNReal.ofReal ((1 + (k : ℝ) ^ (-Real.log (k : ℝ))) ^ k - 1) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (blockRandomMeasure B hdisj) _)]
  exact ENNReal.ofReal_le_ofReal
    (blockRandomMeasure_fractionalChromaticNumber_le hk B hdisj hanti hmin)

private lemma blockRandom_error_le_two_mul (k : ℕ) (hk : 3 ≤ k) :
    0 ≤ (1 + (k : ℝ) ^ (-Real.log (k : ℝ))) ^ k - 1 ∧
      (1 + (k : ℝ) ^ (-Real.log (k : ℝ))) ^ k - 1 ≤
        2 * (k : ℝ) ^ (1 - Real.log (k : ℝ)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_gt1 : 1 < Real.log (k : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hk3)
  let x : ℝ := (k : ℝ) * (k : ℝ) ^ (-Real.log (k : ℝ))
  have hx_eq : x = (k : ℝ) ^ (1 - Real.log (k : ℝ)) := by
    dsimp only [x]; rw [← Real.rpow_one_add' hk_pos.le (by linarith), sub_eq_add_neg]
  have hx_pos : 0 < x := hx_eq ▸ Real.rpow_pos_of_pos hk_pos _
  have hx_le_one : x ≤ 1 :=
    hx_eq ▸ Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hnonneg : 0 ≤ (1 + (k : ℝ) ^ (-Real.log (k : ℝ))) ^ k - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (Real.rpow_nonneg hk_pos.le _)))
  have hpow_le_exp : (1 + (k : ℝ) ^ (-Real.log (k : ℝ))) ^ k ≤ Real.exp x :=
    (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp ((k : ℝ) ^ (-Real.log (k : ℝ)))]) k).trans_eq
      (Real.exp_nat_mul _ k).symm
  have habs := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_pos hx_pos]; exact hx_le_one)
  rw [abs_of_pos hx_pos] at habs
  have hexp_le : Real.exp x - 1 ≤ 2 * x := (le_abs_self _).trans habs
  exact ⟨hnonneg, by rw [← hx_eq]; linarith⟩

/-- Big-O asymptotic bound from Lemma 2.2:
$(1 + k^{-\log k})^k - 1 = O(k^{1 - \log k})$ as $k \to \infty$. -/
theorem isBigO_blockRandom_error :
    (fun k : ℕ ↦ (1 + (k : ℝ) ^ (-Real.log (k : ℝ))) ^ k - 1) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (1 - Real.log (k : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  obtain ⟨h0, hle⟩ := blockRandom_error_le_two_mul k hk
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
  exact hle

/-- The error bound $(1 + k^{-\log k})^k - 1$ tends to $0$ as $k \to \infty$. -/
theorem tendsto_blockRandom_error_zero :
    Filter.Tendsto (fun k : ℕ ↦ (1 + (k : ℝ) ^ (-Real.log (k : ℝ))) ^ k - 1)
      Filter.atTop (𝓝 0) := by
  have hg : Filter.Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) ^ (-1 : ℝ)) Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using Filter.Tendsto.const_mul (2 : ℝ)
      ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (g := fun k : ℕ ↦ 2 * (k : ℝ) ^ (-1 : ℝ))
    (Filter.eventually_ge_atTop 3 |>.mono fun k hk ↦ (blockRandom_error_le_two_mul k hk).1) ?_ hg
  filter_upwards [Filter.eventually_ge_atTop 8] with k hk
  have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog8 : 2 ≤ Real.log (8 : ℝ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9; push_cast; linarith
  have hlogk : 2 ≤ Real.log (k : ℝ) := hlog8.trans (Real.log_le_log (by norm_num) hk8)
  exact ((blockRandom_error_le_two_mul k (by omega)).2).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num))

/-- With probability tending to `1` as $k \to \infty$, the unbalanced block random graph satisfies
$\chi_f(G_{\mathcal{B}}) > k / (10 \log k)$. -/
theorem tendsto_blockRandomMeasure_fractionalChromaticNumber_gt {α ι : Type*} {l : Filter ι}
    {k : ι → ℕ} (hk : Filter.Tendsto k l Filter.atTop) (B : ∀ n : ι, Fin (k n) → Finset α)
    (hdisj : ∀ n : ι, Pairwise (Disjoint on B n))
    (hanti : ∀ n : ι, Antitone (fun i : Fin (k n) ↦ #(B n i)))
    (hmin : ∀ n : ι, ∀ i : Fin (k n), k n ≤ #(B n i)) :
    Filter.Tendsto
      (fun n : ι ↦ (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          (k n : ℝ) / (10 * Real.log (k n : ℝ)) < G.fractionalChromaticNumber})
      l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_blockRandom_error_zero.comp hk))
    tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hk.eventually (Filter.eventually_ge_atTop 3)] with n hn
  let A : Set (SimpleGraph ↥(blockUnion (B n))) :=
    {G | G.fractionalChromaticNumber ≤ (k n : ℝ) / (10 * Real.log (k n : ℝ))}
  have hcompl : {G : SimpleGraph ↥(blockUnion (B n)) |
      (k n : ℝ) / (10 * Real.log (k n : ℝ)) < G.fractionalChromaticNumber} = Aᶜ := by
    ext G; simp [A]
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite A).measurableSet]
  exact sub_le_sub_left
    (blockRandomMeasure_fractionalChromaticNumber_le hn (B n) (hdisj n) (hanti n) (hmin n)) 1

end FractionalChromaticLowerBound

/-! ### 4. Literal Index-Direction Model and Compiling Counterexample -/

section LiteralCounterexample

/-- Edge-probability assignment corresponding to the literal index inequality $i > j \mapsto
1 / |B_j|$ in Construction 2.1 (`1 / |B_{min(i, j)}|` across distinct blocks). -/
noncomputable def blockEdgeProbLiteral {α : Type*} {k : ℕ}
    (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B)) :
    Sym2 ↥(blockUnion B) → unitInterval :=
  Sym2.lift
    ⟨fun u v ↦ ⟨if blockIndex hdisj u = blockIndex hdisj v then 0
        else 1 / (#(B (min (blockIndex hdisj u) (blockIndex hdisj v))) : ℝ), by
        split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨by positivity, div_le_one_of_le₀
            (by exact_mod_cast one_le_card_block_min hdisj u v) (by positivity)⟩⟩,
    fun u v ↦ Subtype.ext <| by
      dsimp only; by_cases h : blockIndex hdisj u = blockIndex hdisj v
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), min_comm]⟩

/-- Evaluation formula for `blockEdgeProbLiteral` on an unordered vertex pair `s(u, v)`. -/
@[grind =]
theorem blockEdgeProbLiteral_def {α : Type*} {k : ℕ}
    (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B)) (u v : ↥(blockUnion B)) :
    (blockEdgeProbLiteral B hdisj s(u, v) : ℝ) =
      if blockIndex hdisj u = blockIndex hdisj v then 0
      else 1 / (#(B (min (blockIndex hdisj u) (blockIndex hdisj v))) : ℝ) := by rfl

/-- Within a single block, `blockEdgeProbLiteral` evaluates to `0`. -/
@[simp, grind =]
theorem coe_blockEdgeProbLiteral_same {α : Type*} {k : ℕ}
    {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    {u v : ↥(blockUnion B)} (h : blockIndex hdisj u = blockIndex hdisj v) :
    (blockEdgeProbLiteral B hdisj s(u, v) : ℝ) = 0 := by
  rw [blockEdgeProbLiteral_def, ite_eq_left h]

/-- For `blockIndex hdisj v < blockIndex hdisj u` (`i > j`), `blockEdgeProbLiteral` equals
`1 / |B_j|`. -/
@[simp, grind =]
theorem coe_blockEdgeProbLiteral_of_gt {α : Type*} {k : ℕ}
    {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    {u v : ↥(blockUnion B)} (h : blockIndex hdisj v < blockIndex hdisj u) :
    (blockEdgeProbLiteral B hdisj s(u, v) : ℝ) = 1 / (#(B (blockIndex hdisj v)) : ℝ) := by
  rw [blockEdgeProbLiteral_def, ite_eq_right h.ne', min_eq_right h.le]

/-- Inhomogeneous random graph probability measure on `↥(blockUnion B)` using the literal
`1 / |B_{min(i, j)}|` edge probabilities. -/
noncomputable def blockRandomMeasureLiteral {α : Type*} {k : ℕ}
    (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B)) :
    Measure (SimpleGraph ↥(blockUnion B)) :=
  inhomogeneousRandomMeasure ↥(blockUnion B) (blockEdgeProbLiteral B hdisj)

/-- Definitional equality between `blockRandomMeasureLiteral` and `inhomogeneousRandomMeasure`. -/
theorem blockRandomMeasureLiteral_def {α : Type*} {k : ℕ}
    (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B)) :
    blockRandomMeasureLiteral B hdisj =
      inhomogeneousRandomMeasure ↥(blockUnion B) (blockEdgeProbLiteral B hdisj) := by rfl

/-- `blockRandomMeasureLiteral B hdisj` is a probability measure on
`SimpleGraph ↥(blockUnion B)`. -/
instance instIsProbabilityMeasureBlockRandomMeasureLiteral {α : Type*} {k : ℕ}
    (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B)) :
    IsProbabilityMeasure (blockRandomMeasureLiteral B hdisj) :=
  instIsProbabilityMeasureInhomogeneousRandomMeasure ↥(blockUnion B)
    (blockEdgeProbLiteral B hdisj)

private lemma fractionalChromaticNumber_le_two_of_no_later_two {α : Type*} {k : ℕ}
    {B : Fin k → Finset α} (hdisj : Pairwise (Disjoint on B))
    {G : SimpleGraph ↥(blockUnion B)}
    (hind : ∀ i : Fin k, G.IsIndepSet {u : ↥(blockUnion B) | blockIndex hdisj u = i})
    (hdeg : ∀ u v₁ v₂ : ↥(blockUnion B), blockIndex hdisj u < blockIndex hdisj v₁ →
      blockIndex hdisj u < blockIndex hdisj v₂ → G.Adj u v₁ → G.Adj u v₂ → v₁ = v₂) :
    G.fractionalChromaticNumber ≤ 2 := by
  have hsubdeg : G.IsSubgraphDegenerate 1 := by
    intro S hSfin ⟨u₀, hu₀⟩; classical
    obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image hSfin.toFinset (blockIndex hdisj)
      ⟨u₀, hSfin.mem_toFinset.mpr hu₀⟩
    have hsub : {w ∈ S | G.Adj u w}.Subsingleton := fun v₁ hv₁ v₂ hv₂ ↦
      hdeg u v₁ v₂
        (lt_of_le_of_ne (hu_min v₁ (hSfin.mem_toFinset.mpr hv₁.1))
          fun heq ↦ hind (blockIndex hdisj u) rfl heq.symm hv₁.2.ne hv₁.2)
        (lt_of_le_of_ne (hu_min v₂ (hSfin.mem_toFinset.mpr hv₂.1))
          fun heq ↦ hind (blockIndex hdisj u) rfl heq.symm hv₂.2.ne hv₂.2) hv₁.2 hv₂.2
    exact ⟨u, hSfin.mem_toFinset.mp hu_mem,
      (Set.ncard_le_one_iff (Set.toFinite {w ∈ S | G.Adj u w})).mpr
        (fun {v₁ v₂} hv₁ hv₂ ↦ hsub hv₁ hv₂)⟩
  obtain ⟨C⟩ := hsubdeg.colorable_of_finite
  simpa using C.fractionalChromaticNumber_le

private lemma half_le_blockRandomMeasureLiteral_le_two {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    (B : Fin k → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hanti : Antitone (fun i : Fin k ↦ #(B i))) (hmin : ∀ i : Fin k, k ≤ #(B i))
    (hratio : ∀ (i : Fin k) (hi : i.1 + 1 < k),
      2 * k ^ 3 * (#(B ⟨i.1 + 1, hi⟩)) ^ 2 ≤ #(B i)) :
    (1 / 2 : ℝ) ≤ (blockRandomMeasureLiteral B hdisj).real
      {G : SimpleGraph ↥(blockUnion B) | G.fractionalChromaticNumber ≤ 2} := by
  classical
  let V := ↥(blockUnion B)
  let sameEdge : Set (SimpleGraph V) :=
    {G | ∃ e ∈ G.edgeSet, (blockEdgeProbLiteral B hdisj e : ℝ) = 0}
  let forkTriples : Finset (V × V × V) := Finset.univ.filter fun q : V × V × V ↦
    q.2.1 ≠ q.2.2 ∧ blockIndex hdisj q.1 < blockIndex hdisj q.2.1 ∧
      blockIndex hdisj q.1 < blockIndex hdisj q.2.2
  let forkEvent : (V × V × V) → Set (SimpleGraph V) := fun q ↦
    {G | s(q.1, q.2.1) ∈ G.edgeSet ∧ s(q.1, q.2.2) ∈ G.edgeSet}
  let badEvent : Set (SimpleGraph V) := sameEdge ∪ ⋃ q ∈ forkTriples, forkEvent q
  have hsame_zero : (blockRandomMeasureLiteral B hdisj).real sameEdge = 0 := by
    have hm0 : blockRandomMeasureLiteral B hdisj sameEdge = 0 := by
      rw [blockRandomMeasureLiteral_def, inhomogeneousRandomMeasure_apply, Finset.sum_eq_zero_iff]
      intro G _; by_cases hG : G ∈ sameEdge
      · rw [Set.indicator_of_mem hG, ENNReal.ofReal_eq_zero]; obtain ⟨e, heG, hp0⟩ := hG
        exact le_of_not_gt fun hpos ↦ by linarith [(inhomogeneousWeight_pos_iff.mp hpos).1 e heG]
      · simp [hG]
    rw [measureReal_def, hm0, ENNReal.toReal_zero]
  have hfork_prob : ∀ q ∈ forkTriples,
      (blockRandomMeasureLiteral B hdisj).real (forkEvent q) =
        (1 / (#(B (blockIndex hdisj q.1)) : ℝ)) ^ 2 := by
    intro q hq
    have hqf := Finset.mem_filter.mp hq
    have hv12 : q.2.1 ≠ q.2.2 := hqf.2.1
    have hlt1 : blockIndex hdisj q.1 < blockIndex hdisj q.2.1 := hqf.2.2.1
    have hlt2 : blockIndex hdisj q.1 < blockIndex hdisj q.2.2 := hqf.2.2.2
    let e₁ : Sym2 V := s(q.2.1, q.1); let e₂ : Sym2 V := s(q.2.2, q.1)
    have he₁₂_ne : e₁ ≠ e₂ := fun hEq ↦ (Sym2.eq_iff.mp hEq).elim (fun h ↦ hv12 h.1)
      (fun h ↦ hlt2.ne (congrArg (blockIndex hdisj) h.2))
    have hA_nd : ∀ e ∈ ({e₁, e₂} : Finset (Sym2 V)), ¬ e.IsDiag := fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hlt1.ne' (congrArg (blockIndex hdisj) h)
      · rw [Finset.mem_singleton.mp he']
        exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hlt2.ne' (congrArg (blockIndex hdisj) h)
    have hfork_eq : forkEvent q = {G | ∀ e ∈ ({e₁, e₂} : Finset (Sym2 V)), e ∈ G.edgeSet} := by
      ext G; simp [forkEvent, e₁, e₂, Sym2.eq_swap]
    rw [hfork_eq, blockRandomMeasureLiteral_def,
      inhomogeneousRandomMeasure_real_present (blockEdgeProbLiteral B hdisj) hA_nd,
      Finset.prod_insert (Finset.mem_singleton.not.mpr he₁₂_ne), Finset.prod_singleton,
      coe_blockEdgeProbLiteral_of_gt hdisj hlt1, coe_blockEdgeProbLiteral_of_gt hdisj hlt2, sq]
  have hcard_later : ∀ (i : Fin k) (hi : i.1 + 1 < k),
      (#(Finset.univ.filter (fun v : V ↦ i < blockIndex hdisj v)) : ℝ) ≤
        (k : ℝ) * (#(B ⟨i.1 + 1, hi⟩) : ℝ) := by
    intro i hi
    let latIdx : Finset (Fin k) := Finset.univ.filter (i < ·)
    have hpart_lat : Finset.univ.filter (fun v : V ↦ i < blockIndex hdisj v) =
        latIdx.biUnion (blockFiberFinset hdisj) := by
      ext v; rw [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨blockIndex hdisj v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
        (mem_blockFiberFinset_iff hdisj).mpr rfl⟩,
        fun ⟨j, hj, hv⟩ ↦ ⟨Finset.mem_univ _,
          ((mem_blockFiberFinset_iff hdisj).mp hv).symm ▸ (Finset.mem_filter.mp hj).2⟩⟩
    have hnat : #(Finset.univ.filter (fun v : V ↦ i < blockIndex hdisj v)) ≤
        k * #(B ⟨i.1 + 1, hi⟩) := by
      rw [hpart_lat, Finset.card_biUnion (pairwiseDisjoint_blockFiberFinset hdisj _)]
      calc
        ∑ j ∈ latIdx, #(blockFiberFinset hdisj j) ≤ ∑ _j ∈ latIdx, #(B ⟨i.1 + 1, hi⟩) :=
          Finset.sum_le_sum fun j hj ↦ (card_blockFiberFinset hdisj j).trans_le <|
            hanti (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt
              (Fin.lt_def.mp (Finset.mem_filter.mp hj).2)))
        _ = #latIdx * #(B ⟨i.1 + 1, hi⟩) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ k * #(B ⟨i.1 + 1, hi⟩) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
    exact_mod_cast hnat
  have hle_u : ∑ q ∈ forkTriples, (blockRandomMeasureLiteral B hdisj).real (forkEvent q) ≤
      ∑ u : V,
        (#(Finset.univ.filter (fun v : V ↦ blockIndex hdisj u < blockIndex hdisj v)) : ℝ) ^ 2 *
          (1 / (#(B (blockIndex hdisj u)) : ℝ)) ^ 2 := by
    rw [Finset.sum_congr rfl hfork_prob]
    let f : V → Finset (V × V × V) := fun u ↦
      ((Finset.univ.filter (fun v : V ↦ blockIndex hdisj u < blockIndex hdisj v)) ×ˢ
        (Finset.univ.filter (fun v : V ↦ blockIndex hdisj u < blockIndex hdisj v))).map
        ⟨fun p ↦ (u, p.1, p.2), fun _ _ h ↦
          Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2⟩
    have hsub_fk : forkTriples ⊆ Finset.univ.biUnion f := fun ⟨u, v₁, v₂⟩ hq ↦ by
      have hqf := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_map.mpr
        ⟨(v₁, v₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqf.2.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqf.2.2.2⟩⟩, rfl⟩⟩
    have hdisj_fk : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint f :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h₁; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h₂
        exact (Prod.mk.inj hEq).1.symm
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_fk (fun _ _ _ ↦ by positivity)).trans_eq ?_
    rw [Finset.sum_biUnion hdisj_fk]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_map]; change ∑ _x ∈ _, (1 / (#(B (blockIndex hdisj u)) : ℝ)) ^ 2 = _
    rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, ← sq]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsum_blocks : ∑ u : V,
      (#(Finset.univ.filter (fun v : V ↦ blockIndex hdisj u < blockIndex hdisj v)) : ℝ) ^ 2 *
        (1 / (#(B (blockIndex hdisj u)) : ℝ)) ^ 2 ≤ 1 / 2 := by
    have hpart_u := biUnion_univ_blockFiberFinset hdisj
    conv_lhs => arg 1; rw [hpart_u]
    rw [Finset.sum_biUnion (pairwiseDisjoint_blockFiberFinset hdisj _)]
    have hblock_le : ∀ i : Fin k, ∑ u ∈ blockFiberFinset hdisj i,
        (#(Finset.univ.filter (fun v : V ↦ blockIndex hdisj u < blockIndex hdisj v)) : ℝ) ^ 2 *
          (1 / (#(B (blockIndex hdisj u)) : ℝ)) ^ 2 ≤ 1 / (2 * (k : ℝ)) := by
      intro i; by_cases hi : i.1 + 1 < k
      · have hc : ∑ u ∈ blockFiberFinset hdisj i,
            (#(Finset.univ.filter (fun v : V ↦ blockIndex hdisj u < blockIndex hdisj v)) : ℝ) ^ 2 *
              (1 / (#(B (blockIndex hdisj u)) : ℝ)) ^ 2 =
            (#(B i) : ℝ) *
              (#(Finset.univ.filter (fun v : V ↦ i < blockIndex hdisj v)) : ℝ) ^ 2 *
              (1 / (#(B i) : ℝ)) ^ 2 := by
          rw [Finset.sum_congr rfl fun u hu ↦ by rw [(mem_blockFiberFinset_iff hdisj).mp hu],
            Finset.sum_const, card_blockFiberFinset, nsmul_eq_mul, mul_assoc]
        let inext : Fin k := ⟨i.1 + 1, hi⟩
        have hBi_ge : 2 * (k : ℝ) ^ 3 * (#(B inext) : ℝ) ^ 2 ≤ (#(B i) : ℝ) := by
          have := hratio i hi; exact_mod_cast this
        have hBi_pos : (0 : ℝ) < (#(B i) : ℝ) := by exact_mod_cast hk.trans (hmin i)
        have hlat := hcard_later i hi
        have h1 : (#(B i) : ℝ) *
            (#(Finset.univ.filter (fun v : V ↦ i < blockIndex hdisj v)) : ℝ) ^ 2 *
            (1 / (#(B i) : ℝ)) ^ 2 ≤
            (#(B i) : ℝ) * ((k : ℝ) * (#(B inext) : ℝ)) ^ 2 * (1 / (#(B i) : ℝ)) ^ 2 := by gcongr
        have h2 : (#(B i) : ℝ) * ((k : ℝ) * (#(B inext) : ℝ)) ^ 2 * (1 / (#(B i) : ℝ)) ^ 2 =
            ((k : ℝ) * (#(B inext) : ℝ)) ^ 2 / (#(B i) : ℝ) := by field_simp [hBi_pos.ne']
        have h3 : ((k : ℝ) * (#(B inext) : ℝ)) ^ 2 / (#(B i) : ℝ) ≤ 1 / (2 * (k : ℝ)) := by
          rw [div_le_div_iff₀ hBi_pos (by positivity)]; linarith
        rw [hc]; exact h1.trans (h2.trans_le h3)
      · have hempty : ∀ u ∈ blockFiberFinset hdisj i,
            Finset.univ.filter (fun v : V ↦ blockIndex hdisj u < blockIndex hdisj v) = ∅ := by
          intro u hu; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          rw [(mem_blockFiberFinset_iff hdisj).mp hu]
          have hv := (blockIndex hdisj v).2; exact Fin.le_iff_val_le_val.mpr (by omega)
        rw [Finset.sum_eq_zero fun u hu ↦ by rw [hempty u hu]; simp]; positivity
    refine (Finset.sum_le_sum fun i _ ↦ hblock_le i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hk_pos.ne']
  have hbad_le : (blockRandomMeasureLiteral B hdisj).real badEvent ≤ 1 / 2 := by
    have hu := measureReal_union_le (μ := blockRandomMeasureLiteral B hdisj) sameEdge
      (⋃ q ∈ forkTriples, forkEvent q)
    have hbi := measureReal_biUnion_finset_le (μ := blockRandomMeasureLiteral B hdisj)
      forkTriples forkEvent
    have hsum_fork := hle_u.trans hsum_blocks
    dsimp only [badEvent]; linarith
  have hcompl_sub : badEventᶜ ⊆ {G : SimpleGraph V | G.fractionalChromaticNumber ≤ 2} := by
    intro G hG
    have hind : ∀ i : Fin k, G.IsIndepSet {u : V | blockIndex hdisj u = i} :=
      fun _ u hu v hv _ hadj ↦ hG <| Or.inl ⟨s(u, v), G.mem_edgeSet.mpr hadj,
        coe_blockEdgeProbLiteral_same hdisj (hu.trans hv.symm)⟩
    have hdeg : ∀ u v₁ v₂ : V, blockIndex hdisj u < blockIndex hdisj v₁ →
        blockIndex hdisj u < blockIndex hdisj v₂ → G.Adj u v₁ → G.Adj u v₂ → v₁ = v₂ :=
      fun u v₁ v₂ hlt1 hlt2 hadj1 hadj2 ↦ by_contra fun hne ↦ hG <| Or.inr <|
        Set.mem_iUnion₂.mpr ⟨(u, v₁, v₂),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hlt1, hlt2⟩,
          G.mem_edgeSet.mpr hadj1, G.mem_edgeSet.mpr hadj2⟩
    exact fractionalChromaticNumber_le_two_of_no_later_two hdisj hind hdeg
  have hcompl_prob := probReal_compl_eq_one_sub (μ := blockRandomMeasureLiteral B hdisj)
    (Set.toFinite badEvent).measurableSet
  have hmono := measureReal_mono (μ := blockRandomMeasureLiteral B hdisj) hcompl_sub
    (measure_ne_top _ _)
  linarith

/-- Concrete counterexample at $k = 100$ showing that Lemma 2.2 fails under the literal
`i > j \mapsto 1 / |B_j|` formula (`blockRandomMeasureLiteral`): for suitable pairwise disjoint
blocks $B_0, \dots, B_{99}$ in $\mathbb{N}$ with $|B_0| \ge \dots \ge |B_{99}| \ge 100$, the
probability that $\chi_f(G) \le 100 / (10 \log 100)$ exceeds $(1 + 100^{-\log 100})^{100} - 1$. -/
theorem exists_counterexample_blockRandomMeasureLiteral :
    ∃ (B : Fin 100 → Finset ℕ) (hdisj : Pairwise (Disjoint on B)),
      Antitone (fun i : Fin 100 ↦ #(B i)) ∧
      (∀ i : Fin 100, 100 ≤ #(B i)) ∧
      (1 + (100 : ℝ) ^ (-Real.log 100)) ^ 100 - 1 <
        (blockRandomMeasureLiteral B hdisj).real
          {G : SimpleGraph ↥(blockUnion B) |
            G.fractionalChromaticNumber ≤ (100 : ℝ) / (10 * Real.log 100)} := by
  let b : Fin 100 → ℕ := fun i ↦ 100 ^ (3 ^ (101 - i.1))
  obtain ⟨B, hdisj, hBcard⟩ := exists_pairwise_disjoint_finset_of_sizes b
  have hanti : Antitone (fun i : Fin 100 ↦ #(B i)) := fun i j hij ↦ by
    dsimp only; rw [hBcard i, hBcard j]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hmin : ∀ i : Fin 100, 100 ≤ #(B i) := fun i ↦ by
    rw [hBcard i]; exact (show 100 = 100 ^ 1 by norm_num) ▸
      Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
  have hratio : ∀ (i : Fin 100) (hi : i.1 + 1 < 100),
      2 * 100 ^ 3 * (#(B ⟨i.1 + 1, hi⟩)) ^ 2 ≤ #(B i) := fun i hi ↦ by
    rw [hBcard i, hBcard ⟨i.1 + 1, hi⟩]; dsimp only [b]
    let m : ℕ := 3 ^ (101 - (i.1 + 1))
    have hm4 : 4 ≤ m := (by norm_num : 4 ≤ 3 ^ 2).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ 101 - (i.1 + 1)))
    rw [show 3 ^ (101 - i.1) = m + m * 2 by
        dsimp only [m]; rw [show 101 - i.1 = (101 - (i.1 + 1)) + 1 by omega, pow_succ]; ring,
      pow_add, ← pow_mul]
    exact Nat.mul_le_mul_right (100 ^ (m * 2))
      ((by norm_num : 2 * 100 ^ 3 ≤ 100 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) hm4))
  refine ⟨B, hdisj, hanti, hmin, ?_⟩
  have h100_log : Real.log (100 : ℝ) = 2 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (100 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (5 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; rfl
  have hlog100_lt5 : Real.log (100 : ℝ) < 5 := by
    linarith [h100_log, Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog100_gt4 : 4 < Real.log (100 : ℝ) := by
    linarith [h100_log, Real.log_two_gt_d9, Real.log_five_gt_d9]
  have htwo_le_thresh : (2 : ℝ) ≤ (100 : ℝ) / (10 * Real.log (100 : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hle : (1 + (100 : ℝ) ^ (-Real.log (100 : ℝ))) ^ 100 - 1 ≤
      2 * (100 : ℝ) ^ (1 - Real.log (100 : ℝ)) := by
    simpa using (blockRandom_error_le_two_mul 100 (by norm_num)).2
  have hmul : 2 * (100 : ℝ) ^ (1 - Real.log (100 : ℝ)) ≤ 2 * (1 / 1000000 : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : 1 - Real.log (100 : ℝ) ≤ -3)) (by norm_num)).trans_eq (by norm_num)
  have hhalf := (half_le_blockRandomMeasureLiteral_le_two (by norm_num) B hdisj hanti hmin
    hratio).trans <| measureReal_mono (s₂ := {G | G.fractionalChromaticNumber ≤
      (100 : ℝ) / (10 * Real.log (100 : ℝ))}) (fun _ hG ↦ le_trans hG htwo_le_thresh)
      (measure_ne_top _ _)
  linarith

end LiteralCounterexample

end Papers.arxiv_2411_16465
