module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Mastikhina, Oleg Senkevich, Dmitry
   Sirotkin, Danila Demin, Stanislav Moiseev, "An improvement of degree-based hashing (DBH)
   graph partition method, using a novel metric", arXiv:2404.07624,
   https://arxiv.org/abs/2404.07624. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Cut Partition Metrics, EdgePartition2D, and the RF–MSIDS Lower Bound

Formalization of Sections 2, 3.1, and 5.3 (`\label{metrics_chap}`,
Theorem `\label{inequality}`) of Mastikhina, Senkevich, Sirotkin, Demin, and Moiseev,
*An improvement of degree-based hashing (DBH) graph partition method, using a novel metric*
(`arXiv:2404.07624`), proved under standard Lean axioms.

## Main definitions

- `partEdges`, `innerDegree`, `partVertices`, `replicaPartitions`, `vertexReplication`:
  vertex-cut edge partition incidence sets and per-partition inner degrees.
- `balance`, `replicationFactor`, `repeatedVertices`, `frontierVertices`,
  `partFrontierVertices`, `communicationCost`, `partSumInnerDegSq`, `msids`:
  the six vertex-cut quality metrics of Section 2 (`eq:balance`–`eq:msids`).
- `edgePartition2D`: the 2D grid edge partitioner of Section 3.1.
- `digraphEdgeFinset`, `digraphInnerDegree`, `digraphReplicationFactor`, `digraphMsids`:
  directed-graph counterparts on `Digraph V` (Section 1).

## Main results

- `replicationFactor_eq_avg_vertexReplication` and `partSumInnerDegSq_eq_sum_partVertices`:
  equivalence of the Section 2 and Section 5.3 formulations of `RF` and `MSIDS`.
- `vertexReplication_edgePartition2D_le` and `replicationFactor_edgePartition2D_le`:
  the `2k - 1` replication-factor bound for `EdgePartition2D` on `k^2` partitions (Section 3.1).
- `rf_mul_msids_ge`: Theorem 5.3 (`\label{inequality}`, `main.tex:530-586`), proving
  `4 * |E|^2 / (m * |V|) ≤ RF * MSIDS` for every finite simple graph and `m`-way edge partition.
- `digraph_rf_mul_msids_ge`: the analogous lower bound for directed graphs (`Digraph V`).
- `rf_mul_msids_tightness_witness`: exact equality on `K_4` partitioned into `3` perfect matchings.
-/

public section

namespace Papers.arxiv_2404_07624

section SimpleGraphMetrics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of edges of `G` assigned to partition `i` by edge partition `π`. -/
def partEdges (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) : Finset G.edgeFinset :=
  Finset.univ.filter fun e ↦ π e = i

/-- The inner degree `d(i, v)` of vertex `v` in partition `i` (Section 2.2, `main.tex:107`;
Section 5.3, `main.tex:522`), defined as the number of edges in partition `i` incident to `v`. -/
def innerDegree (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) (v : V) : ℕ :=
  (Finset.univ.filter fun e : G.edgeFinset ↦ π e = i ∧ v ∈ (e : Sym2 V)).card

/-- The set `V(E_i)` of vertices incident to at least one edge in partition `i`
(`main.tex:76`). -/
def partVertices (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e : G.edgeFinset, π e = i ∧ v ∈ (e : Sym2 V)

/-- The set `A(v)` of partitions containing a replica of vertex `v` (`main.tex:317`). -/
def replicaPartitions (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (v : V) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ v ∈ partVertices G π i

/-- The vertex replication factor `ρ(v) = |A(v)|`, i.e., the number of partitions containing
vertex `v` (`main.tex:317`, `main.tex:516`). -/
def vertexReplication (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (v : V) : ℕ :=
  (replicaPartitions G π v).card

/-- The set of vertices that appear in at least one partition (`ρ(v) > 0`). -/
def activeVertices (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < vertexReplication G π v

/-- Balance metric `B = (max_i |E_i|) / (|E| / m)` (`\label{eq:balance}`, `main.tex:68`). -/
noncomputable def balance (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) : ℝ :=
  ((Finset.univ.sup fun i : Fin m ↦ (partEdges G π i).card : ℕ) : ℝ) /
    ((G.edgeFinset.card : ℝ) / (m : ℝ))

/-- Replication factor `RF = ∑_{i=1}^m |V(E_i)| / |V|` (`\label{eq:rf}`, `main.tex:73`). -/
noncomputable def replicationFactor (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) : ℝ :=
  ∑ i : Fin m, ((partVertices G π i).card : ℝ) / (Fintype.card V : ℝ)

/-- Number of repeated vertices `R = ∑_{i=1}^m |V(E_i)| - |V|`
(`\label{eq:r}`, `main.tex:81`). -/
noncomputable def repeatedVertices (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) : ℝ :=
  (∑ i : Fin m, ((partVertices G π i).card : ℝ)) - (Fintype.card V : ℝ)

/-- Frontier vertices: vertices appearing in more than one partition (`main.tex:84`). -/
def frontierVertices (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) : Finset V :=
  Finset.univ.filter fun v ↦ 1 < vertexReplication G π v

/-- Frontier vertices `F(E_i)` incident to edges in partition `i` (`main.tex:91`). -/
def partFrontierVertices (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) : Finset V :=
  partVertices G π i ∩ frontierVertices G π

/-- Communication cost `C = ∑_{i=1}^m |F(E_i)|`
(`\label{eq:communication_cost}`, `main.tex:88`). -/
def communicationCost (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) : ℕ :=
  ∑ i : Fin m, (partFrontierVertices G π i).card

/-- Sum of squared inner degrees on a single partition `i`: `∑_{v ∈ V} d(i, v)^2`. -/
def partSumInnerDegSq (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) : ℕ :=
  ∑ v : V, (innerDegree G π i v) ^ 2

/-- Maximal sum of inner degrees squared `MSIDS = max_j ∑_{v ∈ V} d(j, v)^2`
(`\label{eq:msids}`, `main.tex:104`, `main.tex:525`). -/
def msids (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) : ℕ :=
  Finset.univ.sup fun i : Fin m ↦ partSumInnerDegSq G π i

omit [DecidableEq V] in
/-- Membership characterization for `partEdges`. -/
theorem mem_partEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) (e : G.edgeFinset) :
    e ∈ partEdges G π i ↔ π e = i := by
  simp only [partEdges, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `partVertices`. -/
theorem mem_partVertices_iff (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) (v : V) :
    v ∈ partVertices G π i ↔ ∃ e : G.edgeFinset, π e = i ∧ v ∈ (e : Sym2 V) := by
  simp only [partVertices, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `replicaPartitions`. -/
theorem mem_replicaPartitions_iff (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (v : V) (i : Fin m) :
    i ∈ replicaPartitions G π v ↔ v ∈ partVertices G π i := by
  simp only [replicaPartitions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A vertex belongs to partition `i` iff its inner degree in partition `i` is positive. -/
theorem mem_partVertices_iff_innerDegree_pos (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) (v : V) :
    v ∈ partVertices G π i ↔ 0 < innerDegree G π i v := by
  rw [mem_partVertices_iff, innerDegree, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

/-- If `v ∉ V(E_i)`, then `d(i, v) = 0` (`main.tex:552`). -/
theorem innerDegree_eq_zero_of_not_mem_partVertices (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (π : G.edgeFinset → Fin m) {i : Fin m} {v : V} (hv : v ∉ partVertices G π i) :
    innerDegree G π i v = 0 := by
  have hnot : ¬ 0 < innerDegree G π i v := by
    rwa [← mem_partVertices_iff_innerDegree_pos]
  omega

/-- If `i ∉ A(v)`, then `d(i, v) = 0`. -/
theorem innerDegree_eq_zero_of_not_mem_replicaPartitions (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (π : G.edgeFinset → Fin m) {i : Fin m} {v : V}
    (hi : i ∉ replicaPartitions G π v) : innerDegree G π i v = 0 := by
  apply innerDegree_eq_zero_of_not_mem_partVertices
  rwa [← mem_replicaPartitions_iff]

omit [DecidableEq V] in
/-- Partition sizes sum to the total number of edges `|E|`. -/
theorem sum_partEdges_card (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) :
    ∑ i : Fin m, (partEdges G π i).card = G.edgeFinset.card := by
  have h1 :
      ∑ i : Fin m, (partEdges G π i).card =
        (Finset.univ : Finset G.edgeFinset).card := by
    simpa [partEdges] using
      (Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [h1, Finset.card_univ, Fintype.card_coe]

omit [DecidableEq V] in
/-- The balance metric is always at least `1` when `m > 0` and `|E| > 0`. -/
theorem one_le_balance (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm : 0 < m) (hE : 0 < G.edgeFinset.card) (π : G.edgeFinset → Fin m) :
    1 ≤ balance G π := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hE_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE
  have hden_pos : 0 < (G.edgeFinset.card : ℝ) / (m : ℝ) := div_pos hE_pos hm_pos
  rw [balance, one_le_div hden_pos, div_le_iff₀ hm_pos]
  let maxPart : ℕ := Finset.univ.sup fun j : Fin m ↦ (partEdges G π j).card
  have hsum : G.edgeFinset.card ≤ m * maxPart := by
    calc G.edgeFinset.card
        = ∑ i : Fin m, (partEdges G π i).card := (sum_partEdges_card G π).symm
      _ ≤ ∑ _i : Fin m, maxPart :=
          Finset.sum_le_sum fun i _ ↦
            Finset.le_sup (f := fun j : Fin m ↦ (partEdges G π j).card) (Finset.mem_univ i)
      _ = m * maxPart := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsumR : (G.edgeFinset.card : ℝ) ≤ (maxPart : ℝ) * (m : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact hsum)
  exact hsumR

/-- For each vertex `v`, the sum of inner degrees across all partitions equals `deg(v)`. -/
theorem sum_innerDegree_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (v : V) :
    ∑ i : Fin m, innerDegree G π i v = G.degree v := by
  let inc : Finset G.edgeFinset := Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)
  have hfiber :
      ∑ i : Fin m, innerDegree G π i v = inc.card := by
    have hcard :=
      Finset.card_eq_sum_card_fiberwise (f := π) (s := inc) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
    rw [hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold innerDegree
    congr 1
    ext e
    simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [hfiber, ← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun e _ ↦ (e : Sym2 V)) ?_ ?_ ?_
  · intro e he
    simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp e.property, he⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro s hs
    rw [SimpleGraph.mem_incidenceFinset] at hs
    exact ⟨⟨s, SimpleGraph.mem_edgeFinset.mpr hs.1⟩,
      by simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, hs.2], rfl⟩

/-- The sum of inner degrees over all vertices in partition `i` equals `2 |E_i|`
(`main.tex:141`). -/
theorem sum_innerDegree_eq_two_mul_partEdges (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) :
    ∑ v : V, innerDegree G π i v = 2 * (partEdges G π i).card := by
  have hswap :
      ∑ v : V, innerDegree G π i v =
        ∑ e ∈ partEdges G π i, (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V)).card := by
    have hL : ∑ v : V, innerDegree G π i v =
        ∑ v : V, ∑ e : G.edgeFinset, if π e = i ∧ v ∈ (e : Sym2 V) then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [innerDegree, Finset.sum_boole]
      simp only [Nat.cast_id]
    have hR : ∑ e ∈ partEdges G π i, (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V)).card =
        ∑ e : G.edgeFinset, ∑ v : V, if π e = i ∧ v ∈ (e : Sym2 V) then 1 else 0 := by
      rw [partEdges, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases h : π e = i
      · simp only [h, true_and, ↓reduceIte]
        rw [Finset.sum_boole]
        simp only [Nat.cast_id]
      · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  have htwo : ∀ e : G.edgeFinset,
      (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V)).card = 2 := by
    intro e
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hs)
      have hset : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b)) = {a, b} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
          Finset.mem_insert, Finset.mem_singleton]
      rw [hset, Finset.card_pair hab]
  calc ∑ e ∈ partEdges G π i, (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V)).card
      = ∑ _e ∈ partEdges G π i, 2 := Finset.sum_congr rfl fun e _ ↦ htwo e
    _ = 2 * (partEdges G π i).card := by
        simp only [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Expressing `ρ(v)` as a sum of partition-membership indicators. -/
theorem vertexReplication_eq_sum_indicator (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (v : V) :
    (vertexReplication G π v : ℝ) =
      ∑ j : Fin m, if v ∈ partVertices G π j then (1 : ℝ) else 0 := by
  rw [vertexReplication, replicaPartitions, Finset.sum_boole]

/-- Double counting: `∑_i |V(E_i)| = ∑_v ρ(v)`. -/
theorem sum_partVertices_card_eq_sum_vertexReplication (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (π : G.edgeFinset → Fin m) :
    ∑ i : Fin m, (partVertices G π i).card = ∑ v : V, vertexReplication G π v := by
  have hL : ∑ i : Fin m, (partVertices G π i).card =
      ∑ i : Fin m, ∑ v : V, if v ∈ partVertices G π i then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_boole]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  have hR : ∑ v : V, vertexReplication G π v =
      ∑ v : V, ∑ i : Fin m, if v ∈ partVertices G π i then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [vertexReplication, replicaPartitions, Finset.sum_boole]
    simp only [Nat.cast_id]
  rw [hL, hR, Finset.sum_comm]

/-- Equivalence between Section 2 (`eq:rf`, `main.tex:73`) and Section 5.3 (`main.tex:519`,
`main.tex:528`) definitions of replication factor: `RF = (1 / |V|) * ∑_{v ∈ V} ρ(v)`. -/
theorem replicationFactor_eq_avg_vertexReplication (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (π : G.edgeFinset → Fin m) :
    replicationFactor G π =
      (1 / (Fintype.card V : ℝ)) * ∑ v : V, (vertexReplication G π v : ℝ) := by
  rw [replicationFactor, ← Finset.sum_div, one_div_mul_eq_div]
  congr 1
  exact_mod_cast sum_partVertices_card_eq_sum_vertexReplication G π

/-- Relation between repeated vertices `R` and replication factor `RF` (`main.tex:73, 81`):
`R = |V| * (RF - 1)` when `V` is nonempty. -/
theorem repeatedVertices_eq_card_mul_rf_sub_one [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (π : G.edgeFinset → Fin m) :
    repeatedVertices G π = (Fintype.card V : ℝ) * (replicationFactor G π - 1) := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [repeatedVertices, replicationFactor, ← Finset.sum_div]
  field_simp

/-- Communication cost equals the sum of replica counts over frontier vertices (`main.tex:88`). -/
theorem communicationCost_eq_sum_frontier (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) :
    communicationCost G π = ∑ v ∈ frontierVertices G π, vertexReplication G π v := by
  have hL : communicationCost G π =
      ∑ i : Fin m, ∑ v ∈ frontierVertices G π, if v ∈ partVertices G π i then 1 else 0 := by
    rw [communicationCost]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partFrontierVertices, Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
  have hR : ∑ v ∈ frontierVertices G π, vertexReplication G π v =
      ∑ v ∈ frontierVertices G π, ∑ i : Fin m, if v ∈ partVertices G π i then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [vertexReplication, replicaPartitions, Finset.sum_boole]
    simp only [Nat.cast_id]
  rw [hL, hR, Finset.sum_comm]

/-- Equivalence between Section 2.2 (`eq:msids`, `main.tex:104`) and Section 5.3 (`main.tex:525`,
`main.tex:528`) definitions of per-partition sum of inner degrees squared: summing over `V`
agrees with summing over `V(E_j)`. -/
theorem partSumInnerDegSq_eq_sum_partVertices (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) :
    partSumInnerDegSq G π i = ∑ v ∈ partVertices G π i, (innerDegree G π i v) ^ 2 := by
  rw [partSumInnerDegSq]
  refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
  rw [innerDegree_eq_zero_of_not_mem_partVertices G π hv]
  norm_num

/-- Every partition's sum of squared inner degrees is at most `MSIDS` (`main.tex:540`). -/
theorem partSumInnerDegSq_le_msids (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) (i : Fin m) :
    partSumInnerDegSq G π i ≤ msids G π :=
  Finset.le_sup (f := fun j : Fin m ↦ partSumInnerDegSq G π j) (Finset.mem_univ i)

/-- Summing `MSIDS ≥ ∑_v d(i, v)^2` over all `m` partitions yields
`∑_i ∑_v d(i, v)^2 ≤ m * MSIDS` (`main.tex:543`). -/
theorem sum_partSumInnerDegSq_le (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) :
    ∑ i : Fin m, partSumInnerDegSq G π i ≤ m * msids G π := by
  calc ∑ i : Fin m, partSumInnerDegSq G π i
      ≤ ∑ _i : Fin m, msids G π :=
        Finset.sum_le_sum fun i _ ↦ partSumInnerDegSq_le_msids G π i
    _ = m * msids G π := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Per-vertex quadratic-mean vs arithmetic-mean inequality (`main.tex:558-560`):
`deg(v)^2 ≤ ρ(v) * ∑_i d(i, v)^2`. -/
theorem sq_degree_le_vertexReplication_mul_sum_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (π : G.edgeFinset → Fin m) (v : V) :
    (G.degree v) ^ 2 ≤ vertexReplication G π v * ∑ i : Fin m, (innerDegree G π i v) ^ 2 := by
  have hsum : G.degree v = ∑ i ∈ replicaPartitions G π v, innerDegree G π i v := by
    rw [← sum_innerDegree_eq_degree G π v]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    exact innerDegree_eq_zero_of_not_mem_replicaPartitions G π hi
  have hsq : ∑ i : Fin m, (innerDegree G π i v) ^ 2 =
      ∑ i ∈ replicaPartitions G π v, (innerDegree G π i v) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [innerDegree_eq_zero_of_not_mem_replicaPartitions G π hi]
    norm_num
  rw [hsum, hsq, vertexReplication]
  exact sq_sum_le_card_mul_sum_sq

/-- Intermediate inequality from the proof of Theorem 5.3 (`main.tex:558-560`), summing over
active vertices (`ρ(v) > 0`) to avoid division by zero on isolated vertices:
`∑_{v ∈ V_+} d(v)^2 / ρ(v) ≤ ∑_v ∑_i d(i, v)^2`. -/
theorem sum_sq_degree_div_replication_le (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (π : G.edgeFinset → Fin m) :
    ∑ v ∈ activeVertices G π, (G.degree v : ℝ) ^ 2 / (vertexReplication G π v : ℝ) ≤
      ∑ v : V, ∑ i : Fin m, (innerDegree G π i v : ℝ) ^ 2 := by
  calc ∑ v ∈ activeVertices G π, (G.degree v : ℝ) ^ 2 / (vertexReplication G π v : ℝ)
      ≤ ∑ v ∈ activeVertices G π, ∑ i : Fin m, (innerDegree G π i v : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hpos : (0 : ℝ) < (vertexReplication G π v : ℝ) := by
          simp only [activeVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Nat.cast_pos.mpr hv
        rw [div_le_iff₀ hpos]
        have hnat : (G.degree v) ^ 2 ≤
            (∑ i : Fin m, (innerDegree G π i v) ^ 2) * vertexReplication G π v := by
          rw [mul_comm]
          exact sq_degree_le_vertexReplication_mul_sum_sq G π v
        exact_mod_cast hnat
    _ ≤ ∑ v : V, ∑ i : Fin m, (innerDegree G π i v : ℝ) ^ 2 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun v ↦ ?_
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Cauchy–Bunyakovsky–Schwarz step without square roots: if `d_v^2 ≤ r_v * s_v` pointwise on
nonnegative reals `r_v, s_v`, then `(∑_v d_v)^2 ≤ (∑_v r_v) * (∑_v s_v)`. -/
private theorem sq_sum_le_sum_mul_sum_of_sq_le {ι : Type*} (t : Finset ι)
    {d r s : ι → ℝ} (hr : ∀ v ∈ t, 0 ≤ r v) (hs : ∀ v ∈ t, 0 ≤ s v)
    (h : ∀ v ∈ t, (d v) ^ 2 ≤ r v * s v) :
    (∑ v ∈ t, d v) ^ 2 ≤ (∑ v ∈ t, r v) * (∑ v ∈ t, s v) := by
  have hpair : ∀ u ∈ t, ∀ v ∈ t, 2 * (d u * d v) ≤ r u * s v + r v * s u := by
    intro u hu v hv
    have hru := hr u hu
    have hrv := hr v hv
    have hsu := hs u hu
    have hsv := hs v hv
    have h1 := h u hu
    have h2 := h v hv
    have hprod : (d u * d v) ^ 2 ≤ (r u * s u) * (r v * s v) := by
      calc (d u * d v) ^ 2 = (d u) ^ 2 * (d v) ^ 2 := by ring
        _ ≤ (r u * s u) * (r v * s v) := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hru hsu)
    have hsq : (2 * (d u * d v)) ^ 2 ≤ (r u * s v + r v * s u) ^ 2 := by
      nlinarith [sq_nonneg (r u * s v - r v * s u)]
    have hnn2 : 0 ≤ r u * s v + r v * s u := by positivity
    nlinarith [hsq, hnn2]
  have hsum :
      ∑ u ∈ t, ∑ v ∈ t, 2 * (d u * d v) ≤
        ∑ u ∈ t, ∑ v ∈ t, (r u * s v + r v * s u) :=
    Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpair u hu v hv
  have hL : ∑ u ∈ t, ∑ v ∈ t, 2 * (d u * d v) = 2 * (∑ v ∈ t, d v) ^ 2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hR : ∑ u ∈ t, ∑ v ∈ t, (r u * s v + r v * s u) =
      2 * ((∑ v ∈ t, r v) * (∑ v ∈ t, s v)) := by
    simp_rw [Finset.sum_add_distrib]
    have hA : ∑ u ∈ t, ∑ v ∈ t, r u * s v = (∑ u ∈ t, r u) * (∑ v ∈ t, s v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum t _ _).symm
    have hB : ∑ u ∈ t, ∑ v ∈ t, r v * s u = (∑ u ∈ t, r u) * (∑ v ∈ t, s v) := by
      rw [Finset.sum_comm]
      exact hA
    linarith
  linarith

/-- **Theorem 5.3** (`\label{inequality}`, `main.tex:530-586`): for any finite simple graph
`G = (V, E)` on a nonempty vertex set and any partition `π` of its edges into `m > 0` parts,
the replication factor `RF` and maximal sum of inner degrees squared `MSIDS` satisfy
`RF * MSIDS ≥ 4 * |E|^2 / (m * |V|)`. -/
theorem rf_mul_msids_ge [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 0 < m) (π : G.edgeFinset → Fin m) :
    4 * (G.edgeFinset.card : ℝ) ^ 2 / ((m : ℝ) * (Fintype.card V : ℝ)) ≤
      replicationFactor G π * (msids G π : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : (0 : ℝ) < (m : ℝ) * (Fintype.card V : ℝ) := mul_pos hm_pos hV_pos
  -- Step 1: Swap order of summation and apply Cauchy–Schwarz across vertices.
  have hcs :
      (∑ v : V, (G.degree v : ℝ)) ^ 2 ≤
        (∑ v : V, (vertexReplication G π v : ℝ)) *
          (∑ v : V, ∑ i : Fin m, (innerDegree G π i v : ℝ) ^ 2) := by
    refine sq_sum_le_sum_mul_sum_of_sq_le Finset.univ
      (fun v _ ↦ Nat.cast_nonneg _)
      (fun v _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (fun v _ ↦ ?_)
    exact_mod_cast sq_degree_le_vertexReplication_mul_sum_sq G π v
  -- Step 2: Handshake lemma gives `(∑ v, d(v))^2 = 4 |E|^2`.
  have hhand : (∑ v : V, (G.degree v : ℝ)) ^ 2 = 4 * (G.edgeFinset.card : ℝ) ^ 2 := by
    have hnat : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have hreal : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hnat
    rw [hreal]
    ring
  -- Step 3: Upper-bound the double sum by `m * MSIDS`.
  have hmsids :
      ∑ v : V, ∑ i : Fin m, (innerDegree G π i v : ℝ) ^ 2 ≤
        (m : ℝ) * (msids G π : ℝ) := by
    rw [Finset.sum_comm]
    have hnat : ∑ i : Fin m, ∑ v : V, (innerDegree G π i v) ^ 2 ≤ m * msids G π :=
      sum_partSumInnerDegSq_le G π
    exact_mod_cast hnat
  -- Step 4: Combine and divide by `m * |V| > 0`.
  have hprod :
      4 * (G.edgeFinset.card : ℝ) ^ 2 ≤
        (∑ v : V, (vertexReplication G π v : ℝ)) * ((m : ℝ) * (msids G π : ℝ)) := by
    calc 4 * (G.edgeFinset.card : ℝ) ^ 2
        = (∑ v : V, (G.degree v : ℝ)) ^ 2 := hhand.symm
      _ ≤ (∑ v : V, (vertexReplication G π v : ℝ)) *
            (∑ v : V, ∑ i : Fin m, (innerDegree G π i v : ℝ) ^ 2) := hcs
      _ ≤ (∑ v : V, (vertexReplication G π v : ℝ)) * ((m : ℝ) * (msids G π : ℝ)) :=
          mul_le_mul_of_nonneg_left hmsids (Finset.sum_nonneg fun v _ ↦ Nat.cast_nonneg _)
  rw [div_le_iff₀ hden_pos, replicationFactor_eq_avg_vertexReplication]
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hV_pos
  have hEq :
      (1 / (Fintype.card V : ℝ) * ∑ v : V, (vertexReplication G π v : ℝ)) * (msids G π : ℝ) *
        ((m : ℝ) * (Fintype.card V : ℝ)) =
      (∑ v : V, (vertexReplication G π v : ℝ)) * ((m : ℝ) * (msids G π : ℝ)) := by
    field_simp
  linarith

end SimpleGraphMetrics

section EdgePartition2D

/-- Ordered endpoints `(min u v, max u v)` of an unordered edge `e : Sym2 V`. -/
private def orderedEndpoints {V : Type*} [LinearOrder V] (e : Sym2 V) : V × V :=
  Sym2.lift ⟨fun u v ↦ (min u v, max u v), fun u v ↦ by
    simp only [min_comm, max_comm]⟩ e

private theorem mem_iff_eq_orderedEndpoints {V : Type*} [LinearOrder V] {e : Sym2 V} {v : V} :
    v ∈ e ↔ v = (orderedEndpoints e).1 ∨ v = (orderedEndpoints e).2 := by
  induction e using Sym2.ind with
  | _ a b =>
    change v ∈ s(a, b) ↔ v = min a b ∨ v = max a b
    rw [Sym2.mem_iff]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, or_comm]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `EdgePartition2D` on a `k × k` grid of `k * k` partitions (Section 3.1, `main.tex:162-171`):
maps each edge `{u, v}` (ordered as `min u v ≤ max u v`) to the grid cell
`h(min u v) * k + h(max u v) : Fin (k * k)`. -/
def edgePartition2D (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (h : V → Fin k) (e : G.edgeFinset) : Fin (k * k) :=
  let p := orderedEndpoints (e : Sym2 V)
  ⟨(h p.1).val * k + (h p.2).val, by
    have h1 : (h p.1).val + 1 ≤ k := (h p.1).isLt
    have h2 : (h p.2).val < k := (h p.2).isLt
    calc (h p.1).val * k + (h p.2).val
        < (h p.1).val * k + k := Nat.add_lt_add_left h2 _
      _ = ((h p.1).val + 1) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k h1⟩

/-- Every vertex has at most `2k - 1` replicas under `EdgePartition2D` on `k^2` partitions
(`main.tex:168`). -/
theorem vertexReplication_edgePartition2D_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (h : V → Fin k) (v : V) :
    vertexReplication G (edgePartition2D G h) v ≤ 2 * k - 1 := by
  let row : Finset (Fin (k * k)) :=
    Finset.univ.image fun c : Fin k ↦
      ⟨(h v).val * k + c.val, by
        have h1 : (h v).val + 1 ≤ k := (h v).isLt
        have h2 : c.val < k := c.isLt
        calc (h v).val * k + c.val < (h v).val * k + k := Nat.add_lt_add_left h2 _
          _ = ((h v).val + 1) * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k h1⟩
  let col : Finset (Fin (k * k)) :=
    Finset.univ.image fun r : Fin k ↦
      ⟨r.val * k + (h v).val, by
        have h1 : r.val + 1 ≤ k := r.isLt
        have h2 : (h v).val < k := (h v).isLt
        calc r.val * k + (h v).val < r.val * k + k := Nat.add_lt_add_left h2 _
          _ = (r.val + 1) * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k h1⟩
  let diag : Fin (k * k) :=
    ⟨(h v).val * k + (h v).val, by
      have h1 : (h v).val + 1 ≤ k := (h v).isLt
      have h2 : (h v).val < k := (h v).isLt
      calc (h v).val * k + (h v).val < (h v).val * k + k := Nat.add_lt_add_left h2 _
        _ = ((h v).val + 1) * k := by ring
        _ ≤ k * k := Nat.mul_le_mul_right k h1⟩
  have hsub : replicaPartitions G (edgePartition2D G h) v ⊆ row ∪ col := by
    intro i hi
    rw [mem_replicaPartitions_iff, mem_partVertices_iff] at hi
    rcases hi with ⟨e, he_eq, hv_mem⟩
    rw [Finset.mem_union]
    rw [mem_iff_eq_orderedEndpoints] at hv_mem
    rcases hv_mem with hv1 | hv2
    · left
      rw [← he_eq]
      exact Finset.mem_image.mpr ⟨h (orderedEndpoints (e : Sym2 V)).2, Finset.mem_univ _, by
        ext; simp [edgePartition2D, hv1]⟩
    · right
      rw [← he_eq]
      exact Finset.mem_image.mpr ⟨h (orderedEndpoints (e : Sym2 V)).1, Finset.mem_univ _, by
        ext; simp [edgePartition2D, hv2]⟩
  have hdiag_inter : diag ∈ row ∩ col := by
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image.mpr ⟨h v, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨h v, Finset.mem_univ _, rfl⟩⟩
  have hrow_card : row.card ≤ k :=
    (Finset.card_image_le).trans (by simp only [Finset.card_univ, Fintype.card_fin, le_refl])
  have hcol_card : col.card ≤ k :=
    (Finset.card_image_le).trans (by simp only [Finset.card_univ, Fintype.card_fin, le_refl])
  have hinter_pos : 1 ≤ (row ∩ col).card := Finset.card_pos.mpr ⟨diag, hdiag_inter⟩
  have hunion : (row ∪ col).card + (row ∩ col).card = row.card + col.card :=
    Finset.card_union_add_card_inter row col
  have hcard : (replicaPartitions G (edgePartition2D G h) v).card ≤ (row ∪ col).card :=
    Finset.card_le_card hsub
  rw [vertexReplication]
  omega

/-- The overall replication factor of `EdgePartition2D` on `k^2` partitions is at most
`2k - 1` (Section 3.1, `main.tex:164, 168`). -/
theorem replicationFactor_edgePartition2D_le [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) (h : V → Fin k) :
    replicationFactor G (edgePartition2D G h) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [replicationFactor_eq_avg_vertexReplication, one_div_mul_eq_div, div_le_iff₀ hV_pos]
  calc ∑ v : V, (vertexReplication G (edgePartition2D G h) v : ℝ)
      ≤ ∑ _v : V, ((2 * k - 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        exact_mod_cast vertexReplication_edgePartition2D_le G hk h v
    _ = ((2 * k - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end EdgePartition2D

section DigraphMetrics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of directed edges `E ⊆ V × V` of a finite digraph `D`. -/
def digraphEdgeFinset (D : Digraph V) [DecidableRel D.Adj] : Finset (V × V) :=
  Finset.univ.filter fun e ↦ D.Adj e.1 e.2

/-- Total incidence degree `d(v) = outdeg(v) + indeg(v)` of vertex `v` in digraph `D`. -/
def digraphDegree (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun e : digraphEdgeFinset D ↦ e.1.1 = v).card +
    (Finset.univ.filter fun e : digraphEdgeFinset D ↦ e.1.2 = v).card

/-- Inner incidence degree `d(i, v)` of vertex `v` in partition `i` of a directed graph `D`:
counts outgoing and incoming edges of `v` assigned to partition `i`. -/
def digraphInnerDegree (D : Digraph V) [DecidableRel D.Adj] {m : ℕ}
    (π : digraphEdgeFinset D → Fin m) (i : Fin m) (v : V) : ℕ :=
  (Finset.univ.filter fun e : digraphEdgeFinset D ↦ π e = i ∧ e.1.1 = v).card +
    (Finset.univ.filter fun e : digraphEdgeFinset D ↦ π e = i ∧ e.1.2 = v).card

/-- Vertex set `V(E_i)` of partition `i` for a directed-graph edge partition. -/
def digraphPartVertices (D : Digraph V) [DecidableRel D.Adj] {m : ℕ}
    (π : digraphEdgeFinset D → Fin m) (i : Fin m) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e : digraphEdgeFinset D, π e = i ∧ (e.1.1 = v ∨ e.1.2 = v)

/-- Vertex replication factor `ρ(v)` in a directed-graph edge partition. -/
def digraphVertexReplication (D : Digraph V) [DecidableRel D.Adj] {m : ℕ}
    (π : digraphEdgeFinset D → Fin m) (v : V) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ v ∈ digraphPartVertices D π i).card

/-- Replication factor `RF` for a directed-graph edge partition. -/
noncomputable def digraphReplicationFactor (D : Digraph V) [DecidableRel D.Adj] {m : ℕ}
    (π : digraphEdgeFinset D → Fin m) : ℝ :=
  ∑ i : Fin m, ((digraphPartVertices D π i).card : ℝ) / (Fintype.card V : ℝ)

/-- Maximal sum of inner degrees squared `MSIDS` for a directed-graph edge partition. -/
def digraphMsids (D : Digraph V) [DecidableRel D.Adj] {m : ℕ}
    (π : digraphEdgeFinset D → Fin m) : ℕ :=
  Finset.univ.sup fun i : Fin m ↦ ∑ v : V, (digraphInnerDegree D π i v) ^ 2

/-- Handshake lemma for directed graphs: `∑_{v ∈ V} (outdeg(v) + indeg(v)) = 2 |E|`. -/
theorem sum_digraphDegree_eq_twice_card_edges (D : Digraph V) [DecidableRel D.Adj] :
    ∑ v : V, digraphDegree D v = 2 * (digraphEdgeFinset D).card := by
  have hfst :
      ∑ v : V, (Finset.univ.filter fun e : digraphEdgeFinset D ↦ e.1.1 = v).card =
        (digraphEdgeFinset D).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun e : digraphEdgeFinset D ↦ e.1.1)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [← h, Finset.card_univ, Fintype.card_coe]
  have hsnd :
      ∑ v : V, (Finset.univ.filter fun e : digraphEdgeFinset D ↦ e.1.2 = v).card =
        (digraphEdgeFinset D).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun e : digraphEdgeFinset D ↦ e.1.2)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [← h, Finset.card_univ, Fintype.card_coe]
  simp only [digraphDegree, Finset.sum_add_distrib, hfst, hsnd, two_mul]

/-- Directed-graph companion of **Theorem 5.3** (`\label{inequality}`, `main.tex:43, 530-586`):
for any finite directed graph `D = (V, E)` on a nonempty vertex set and any `m`-way edge
partition `π` (`m > 0`), `RF * MSIDS ≥ 4 * |E|^2 / (m * |V|)`. -/
theorem digraph_rf_mul_msids_ge [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    {m : ℕ} (hm : 0 < m) (π : digraphEdgeFinset D → Fin m) :
    4 * ((digraphEdgeFinset D).card : ℝ) ^ 2 / ((m : ℝ) * (Fintype.card V : ℝ)) ≤
      digraphReplicationFactor D π * (digraphMsids D π : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : (0 : ℝ) < (m : ℝ) * (Fintype.card V : ℝ) := mul_pos hm_pos hV_pos
  have hsum_deg : ∀ v : V, ∑ i : Fin m, digraphInnerDegree D π i v = digraphDegree D v := by
    intro v
    simp only [digraphInnerDegree, Finset.sum_add_distrib, digraphDegree]
    congr 1
    · have h := Finset.card_eq_sum_card_fiberwise (f := π)
        (s := Finset.univ.filter fun e : digraphEdgeFinset D ↦ e.1.1 = v)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      rw [h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    · have h := Finset.card_eq_sum_card_fiberwise (f := π)
        (s := Finset.univ.filter fun e : digraphEdgeFinset D ↦ e.1.2 = v)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      rw [h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hzero : ∀ v i, v ∉ digraphPartVertices D π i → digraphInnerDegree D π i v = 0 := by
    intro v i hv
    simp only [digraphPartVertices, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists, not_and, not_or] at hv
    simp only [digraphInnerDegree, Nat.add_eq_zero_iff, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact ⟨fun e _ h ↦ (hv e h.1).1 h.2, fun e _ h ↦ (hv e h.1).2 h.2⟩
  have hv_sq : ∀ v : V,
      (digraphDegree D v) ^ 2 ≤
        digraphVertexReplication D π v * ∑ i : Fin m, (digraphInnerDegree D π i v) ^ 2 := by
    intro v
    let rv : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ v ∈ digraphPartVertices D π i
    have h1 : digraphDegree D v = ∑ i ∈ rv, digraphInnerDegree D π i v := by
      rw [← hsum_deg v]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      apply hzero
      simpa [rv] using hi
    have h2 : ∑ i : Fin m, (digraphInnerDegree D π i v) ^ 2 =
        ∑ i ∈ rv, (digraphInnerDegree D π i v) ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have hz := hzero v i (by simpa [rv] using hi)
      rw [hz]; norm_num
    rw [h1, h2, digraphVertexReplication]
    exact sq_sum_le_card_mul_sum_sq
  have hcs :
      (∑ v : V, (digraphDegree D v : ℝ)) ^ 2 ≤
        (∑ v : V, (digraphVertexReplication D π v : ℝ)) *
          (∑ v : V, ∑ i : Fin m, (digraphInnerDegree D π i v : ℝ) ^ 2) := by
    refine sq_sum_le_sum_mul_sum_of_sq_le Finset.univ
      (fun v _ ↦ Nat.cast_nonneg _)
      (fun v _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (fun v _ ↦ ?_)
    exact_mod_cast hv_sq v
  have hhand :
      (∑ v : V, (digraphDegree D v : ℝ)) ^ 2 = 4 * ((digraphEdgeFinset D).card : ℝ) ^ 2 := by
    have hreal : ∑ v : V, (digraphDegree D v : ℝ) = 2 * ((digraphEdgeFinset D).card : ℝ) := by
      exact_mod_cast sum_digraphDegree_eq_twice_card_edges D
    rw [hreal]; ring
  have hmsids :
      ∑ v : V, ∑ i : Fin m, (digraphInnerDegree D π i v : ℝ) ^ 2 ≤
        (m : ℝ) * (digraphMsids D π : ℝ) := by
    rw [Finset.sum_comm]
    have hnat : ∑ i : Fin m, ∑ v : V, (digraphInnerDegree D π i v) ^ 2 ≤ m * digraphMsids D π := by
      calc ∑ i : Fin m, ∑ v : V, (digraphInnerDegree D π i v) ^ 2
          ≤ ∑ _i : Fin m, digraphMsids D π := Finset.sum_le_sum fun i _ ↦
            Finset.le_sup (f := fun j : Fin m ↦ ∑ v : V, (digraphInnerDegree D π j v) ^ 2)
              (Finset.mem_univ i)
        _ = m * digraphMsids D π := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hnat
  have hdc : ∑ i : Fin m, (digraphPartVertices D π i).card =
      ∑ v : V, digraphVertexReplication D π v := by
    have hL : ∑ i : Fin m, (digraphPartVertices D π i).card =
        ∑ i : Fin m, ∑ v : V, if v ∈ digraphPartVertices D π i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_boole]; simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    have hR : ∑ v : V, digraphVertexReplication D π v =
        ∑ v : V, ∑ i : Fin m, if v ∈ digraphPartVertices D π i then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [digraphVertexReplication, Finset.sum_boole]; simp only [Nat.cast_id]
    rw [hL, hR, Finset.sum_comm]
  have hrf : digraphReplicationFactor D π =
      (1 / (Fintype.card V : ℝ)) * ∑ v : V, (digraphVertexReplication D π v : ℝ) := by
    rw [digraphReplicationFactor, ← Finset.sum_div, one_div_mul_eq_div]
    congr 1; exact_mod_cast hdc
  have hprod :
      4 * ((digraphEdgeFinset D).card : ℝ) ^ 2 ≤
        (∑ v : V, (digraphVertexReplication D π v : ℝ)) * ((m : ℝ) * (digraphMsids D π : ℝ)) := by
    calc 4 * ((digraphEdgeFinset D).card : ℝ) ^ 2
        = (∑ v : V, (digraphDegree D v : ℝ)) ^ 2 := hhand.symm
      _ ≤ (∑ v : V, (digraphVertexReplication D π v : ℝ)) *
            (∑ v : V, ∑ i : Fin m, (digraphInnerDegree D π i v : ℝ) ^ 2) := hcs
      _ ≤ (∑ v : V, (digraphVertexReplication D π v : ℝ)) * ((m : ℝ) * (digraphMsids D π : ℝ)) :=
          mul_le_mul_of_nonneg_left hmsids (Finset.sum_nonneg fun v _ ↦ Nat.cast_nonneg _)
  rw [div_le_iff₀ hden_pos, hrf]
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hV_pos
  have hEq :
      (1 / (Fintype.card V : ℝ) * ∑ v : V, (digraphVertexReplication D π v : ℝ)) *
        (digraphMsids D π : ℝ) * ((m : ℝ) * (Fintype.card V : ℝ)) =
      (∑ v : V, (digraphVertexReplication D π v : ℝ)) * ((m : ℝ) * (digraphMsids D π : ℝ)) := by
    field_simp
  linarith

end DigraphMetrics

section TightnessWitness

/-- The `3`-matching edge partition of `K_4`: assigns each edge `{a, b}` of
`⊤ : SimpleGraph (Fin 4)` to partition `0` (`{0,1},{2,3}`), `1` (`{0,2},{1,3}`), or
`2` (`{0,3},{1,2}`). -/
private def k4MatchingPartition : (⊤ : SimpleGraph (Fin 4)).edgeFinset → Fin 3 :=
  fun e ↦
    Sym2.lift ⟨fun a b : Fin 4 ↦
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then (0 : Fin 3)
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
      else 2,
      by decide⟩ e.1

/-- Non-degenerate tightness witness for **Theorem 5.3** (`rf_mul_msids_ge`): on the complete graph
`K_4` partitioned into `m = 3` edge-disjoint perfect matchings, `|V| = 4`, `|E| = 6`, `RF = 3`,
`MSIDS = 4`, and `RF * MSIDS = 4 * |E|^2 / (m * |V|) = 12`. -/
theorem rf_mul_msids_tightness_witness :
    ∃ (π : (⊤ : SimpleGraph (Fin 4)).edgeFinset → Fin 3),
      (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 ∧
      replicationFactor (⊤ : SimpleGraph (Fin 4)) π = 3 ∧
      msids (⊤ : SimpleGraph (Fin 4)) π = 4 ∧
      replicationFactor (⊤ : SimpleGraph (Fin 4)) π *
        (msids (⊤ : SimpleGraph (Fin 4)) π : ℝ) =
      4 * ((⊤ : SimpleGraph (Fin 4)).edgeFinset.card : ℝ) ^ 2 /
        ((3 : ℝ) * (Fintype.card (Fin 4) : ℝ)) := by
  refine ⟨k4MatchingPartition, ?_, ?_, ?_, ?_⟩
  · decide
  · rw [replicationFactor_eq_avg_vertexReplication]
    have hsum :
        ∑ v : Fin 4, vertexReplication (⊤ : SimpleGraph (Fin 4)) k4MatchingPartition v = 12 := by
      decide
    have hsumR :
        ∑ v : Fin 4,
          (vertexReplication (⊤ : SimpleGraph (Fin 4)) k4MatchingPartition v : ℝ) = 12 := by
      exact_mod_cast hsum
    rw [hsumR]
    norm_num
  · decide
  · have hE : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
    have hM : msids (⊤ : SimpleGraph (Fin 4)) k4MatchingPartition = 4 := by decide
    have hsum :
        ∑ v : Fin 4, vertexReplication (⊤ : SimpleGraph (Fin 4)) k4MatchingPartition v = 12 := by
      decide
    have hsumR :
        ∑ v : Fin 4,
          (vertexReplication (⊤ : SimpleGraph (Fin 4)) k4MatchingPartition v : ℝ) = 12 := by
      exact_mod_cast hsum
    rw [replicationFactor_eq_avg_vertexReplication, hsumR, hE, hM]
    norm_num

end TightnessWitness

end Papers.arxiv_2404_07624

