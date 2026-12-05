module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Markovich, Maksim Ryzhov, Marijus
   Vaičiulis, "Inferences for Random Graphs Evolved by Clustering Attachment", arXiv:2403.00551
   (v1), https://arxiv.org/abs/2403.00551. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Evolution Step, Triangle Counts, and Clustering Coefficients (`arXiv:2403.00551v1`)

Foundational combinatorial definitions and single-step attachment identities for finite undirected
simple graphs evolving by appending a new node connected to a prescribed subset of existing nodes:

1. **Node and total triangle counts**: `nodeTriangleCount` ($\Delta_v$, number of links between
   neighbors of $v$, proved equal to the number of $3$-cliques containing $v$ and half of
   `SimpleGraph.triangleCountAt`), `totalTriangleCountReal` ($\Delta = \frac{1}{3} \sum_v \Delta_v$,
   proved equal to the number of $3$-cliques and `SimpleGraph.orderedTriangleCount / 6`), and the
   piecewise clustering-coefficient characterization `vertexClusteringCoeff_eq_piecewise`.
2. **Active clustering vertices**: `activeClusteringVertices` ($\tilde{V} = \{v : c_v > 0\}$) and
   `activeCompleteGraph` ($(\tilde{V}, \tilde{E})$).
3. **Single-step node attachment**: `appendNode G W` on `Fin (n + 1)` attaching vertex
   `Fin.last n` to `W : Finset (Fin n)`, with exact update formulas for edges, degrees, node
   triangles, total triangles, vertex clustering coefficients (both disconnected and connected
   attachment pairs), and persistence of `activeClusteringVertices`.
4. **Deterministic graph sequences**: `caDeterministicSeq` and linear growth of vertex and edge
   counts ($\|V_t\| = \|V_0\| + t$, $\|E_t\| = \|E_0\| + m_0 t$, and $\|E_t\| / \|V_t\| \to m_0$).

## Main declarations

- `Papers.arxiv_2403_00551.nodeTriangleCount`,
  `Papers.arxiv_2403_00551.two_mul_nodeTriangleCount`,
  `Papers.arxiv_2403_00551.nodeTriangleCount_eq_card_cliqueFinset`,
  `Papers.arxiv_2403_00551.totalTriangleCountReal`,
  `Papers.arxiv_2403_00551.totalTriangleCountReal_eq_card_cliqueFinset`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_eq_piecewise`:
  node triangle counts, total triangle counts, and piecewise clustering coefficients.
- `Papers.arxiv_2403_00551.activeClusteringVertices`,
  `Papers.arxiv_2403_00551.activeCompleteGraph`:
  vertices with strictly positive clustering coefficient and the complete graph on them.
- `Papers.arxiv_2403_00551.appendNode`,
  `Papers.arxiv_2403_00551.card_edgeFinset_appendNode`,
  `Papers.arxiv_2403_00551.degree_appendNode_castSucc`,
  `Papers.arxiv_2403_00551.degree_appendNode_last`,
  `Papers.arxiv_2403_00551.nodeTriangleCount_appendNode_castSucc`,
  `Papers.arxiv_2403_00551.nodeTriangleCount_appendNode_last`,
  `Papers.arxiv_2403_00551.totalTriangleCountReal_appendNode`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_appendNode_castSucc_of_notMem`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_appendNode_pair_not_adj`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_appendNode_pair_adj`,
  `Papers.arxiv_2403_00551.castSucc_mem_activeClusteringVertices_appendNode`:
  exact combinatorial and clustering update laws under single-node attachment.
- `Papers.arxiv_2403_00551.caDeterministicSeq`,
  `Papers.arxiv_2403_00551.card_edgeFinset_caDeterministicSeq`,
  `Papers.arxiv_2403_00551.tendsto_edge_div_vertex_caDeterministicSeq`:
  linear growth of vertices and edges in deterministic attachment sequences.

## Source correspondence

- `Sec1.tex` (`arXiv:2403.00551v1`):
  - Evolution rules (i)–(ii), Eq. `\label{clustering}`, active set $\tilde{V}_t$, and linear growth
    $\|V_t\| = \|V_0\| + t$, $\|E_t\| = \|E_0\| + m_0 t$, $\|E_t\| / \|V_t\| \to m_0$.
- `Sec2ANOR.tex` (`arXiv:2403.00551v1`):
  - Mean clustering coefficient Eq. `\label{av-clust}`.
- `subsec3.2ANOR.tex` & `appendix.tex` (`arXiv:2403.00551v1`):
  - Clustering update Eqs. `\label{20}`–`\label{21}` and total triangle count Eq. `\label{df04}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset SimpleGraph
open scoped Topology

namespace Papers.arxiv_2403_00551

section TriangleAndClustering

variable {V : Type*} [Fintype V]

/-- Number of links between neighbors of vertex `v` in a finite simple graph `G` ($\Delta_v$). -/
def nodeTriangleCount (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (G.induce (G.neighborSet v)).edgeFinset.card

/-- Definitional unfolding of `nodeTriangleCount`. -/
theorem nodeTriangleCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    nodeTriangleCount G v = (G.induce (G.neighborSet v)).edgeFinset.card :=
  rfl

/-- Twice `nodeTriangleCount G v` equals `G.triangleCountAt v`. -/
theorem two_mul_nodeTriangleCount (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * nodeTriangleCount G v = G.triangleCountAt v :=
  (G.triangleCountAt_eq_two_mul_card_edgeFinset_induce v).symm

/-- `nodeTriangleCount G v` equals the number of `3`-cliques (triangles) of `G` containing `v`. -/
theorem nodeTriangleCount_eq_card_cliqueFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    nodeTriangleCount G v = ((G.cliqueFinset 3).filter (v ∈ ·)).card := by
  classical
  rw [nodeTriangleCount_def]
  refine Finset.card_bij
    (fun e _ ↦ insert v (Finset.image Subtype.val e.toFinset)) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x.1 y.1 := he
      have hvx : G.Adj v x.1 := x.2
      have hvy : G.Adj v y.1 := y.2
      have himg : Finset.image Subtype.val (s(x, y) : Sym2 (G.neighborSet v)).toFinset =
          ({x.1, y.1} : Finset V) := by
        ext z
        simp only [Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨w, rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨x, Or.inl rfl, rfl⟩
          · exact ⟨y, Or.inr rfl, rfl⟩
      rw [himg, Finset.mem_filter, mem_cliqueFinset_iff, Finset.mem_insert]
      refine ⟨?_, Or.inl rfl⟩
      rw [is3Clique_iff]
      exact ⟨v, x.1, y.1, hvx, hvy, hxy, rfl⟩
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_edgeFinset] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hx₁v : x₁.1 ≠ v := x₁.2.ne.symm
        have hy₁v : y₁.1 ≠ v := y₁.2.ne.symm
        have himg₁ : Finset.image Subtype.val (s(x₁, y₁) : Sym2 (G.neighborSet v)).toFinset =
            ({x₁.1, y₁.1} : Finset V) := by
          ext z; simp [Sym2.mem_iff]; aesop
        have himg₂ : Finset.image Subtype.val (s(x₂, y₂) : Sym2 (G.neighborSet v)).toFinset =
            ({x₂.1, y₂.1} : Finset V) := by
          ext z; simp [Sym2.mem_iff]; aesop
        rw [himg₁, himg₂] at heq
        have hx₁_mem : x₁.1 ∈ ({x₂.1, y₂.1} : Finset V) := by
          have hmem : x₁.1 ∈ insert v ({x₂.1, y₂.1} : Finset V) := by
            rw [← heq]; simp
          rcases Finset.mem_insert.mp hmem with h | h
          · exact False.elim (hx₁v h)
          · exact h
        have hy₁_mem : y₁.1 ∈ ({x₂.1, y₂.1} : Finset V) := by
          have hmem : y₁.1 ∈ insert v ({x₂.1, y₂.1} : Finset V) := by
            rw [← heq]; simp
          rcases Finset.mem_insert.mp hmem with h | h
          · exact False.elim (hy₁v h)
          · exact h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem hy₁_mem
        have hxy₁ : x₁.1 ≠ y₁.1 := (he₁ : G.Adj x₁.1 y₁.1).ne
        rcases hx₁_mem with hx₁ | hx₁ <;> rcases hy₁_mem with hy₁ | hy₁
        · exact False.elim (hxy₁ (hx₁.trans hy₁.symm))
        · have hx' : x₁ = x₂ := Subtype.ext hx₁
          have hy' : y₁ = y₂ := Subtype.ext hy₁
          subst hx' hy'; rfl
        · have hx' : x₁ = y₂ := Subtype.ext hx₁
          have hy' : y₁ = x₂ := Subtype.ext hy₁
          subst hx' hy'; exact Sym2.eq_swap
        · exact False.elim (hxy₁ (hx₁.trans hy₁.symm))
  · intro T hT
    rw [Finset.mem_filter, mem_cliqueFinset_iff, is3Clique_iff] at hT
    obtain ⟨⟨a, b, c, hab, hac, hbc, rfl⟩, hvT⟩ := hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
    rcases hvT with rfl | hvb | hvc
    · refine ⟨s(⟨b, hab⟩, ⟨c, hac⟩), mem_edgeFinset.mpr hbc, ?_⟩
      ext z; simp [Sym2.mem_iff]; aesop
    · subst hvb
      refine ⟨s(⟨a, hab.symm⟩, ⟨c, hbc⟩), mem_edgeFinset.mpr hac, ?_⟩
      ext z; simp [Sym2.mem_iff]; aesop
    · subst hvc
      refine ⟨s(⟨a, hac.symm⟩, ⟨b, hbc.symm⟩), mem_edgeFinset.mpr hab, ?_⟩
      ext z; simp [Sym2.mem_iff]; aesop

/-- Node triangle count is bounded above by `G.degree v * (G.degree v - 1) / 2`. -/
theorem two_mul_nodeTriangleCount_le (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * nodeTriangleCount G v ≤ G.degree v * (G.degree v - 1) := by
  rw [two_mul_nodeTriangleCount]
  exact G.triangleCountAt_le_degree_mul_pred v

/-- Piecewise formula for `G.vertexClusteringCoeff v`: `0` when `G.degree v ≤ 1`, and
`2 * nodeTriangleCount G v / (G.degree v * (G.degree v - 1))` when `2 ≤ G.degree v`. -/
theorem vertexClusteringCoeff_eq_piecewise (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.vertexClusteringCoeff v =
      if G.degree v ≤ 1 then 0
      else (2 * (nodeTriangleCount G v : ℝ)) /
        ((G.degree v : ℝ) * ((G.degree v : ℝ) - 1)) := by
  split_ifs with hdeg
  · exact G.vertexClusteringCoeff_eq_zero_of_degree_le_one hdeg
  · rw [G.vertexClusteringCoeff_def, ← two_mul_nodeTriangleCount]
    push_cast
    have h1 : 1 ≤ G.degree v := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]

/-- Total count of triangles in `G` defined by $\Delta = \frac{1}{3} \sum_{v \in V} \Delta_v$. -/
noncomputable def totalTriangleCountReal (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (nodeTriangleCount G v : ℝ)) / 3

/-- Definitional unfolding of `totalTriangleCountReal`. -/
theorem totalTriangleCountReal_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalTriangleCountReal G = (∑ v : V, (nodeTriangleCount G v : ℝ)) / 3 :=
  rfl

/-- Six times `totalTriangleCountReal G` equals `G.orderedTriangleCount`. -/
theorem six_mul_totalTriangleCountReal (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * totalTriangleCountReal G = (G.orderedTriangleCount : ℝ) := by
  rw [totalTriangleCountReal_def, G.orderedTriangleCount_def]
  have hsum : (∑ v : V, (G.triangleCountAt v : ℝ)) =
      ∑ v : V, 2 * (nodeTriangleCount G v : ℝ) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact_mod_cast (two_mul_nodeTriangleCount G v).symm
  rw [Nat.cast_sum, hsum, ← Finset.mul_sum]
  ring

/-- `totalTriangleCountReal G` is nonnegative. -/
theorem totalTriangleCountReal_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ totalTriangleCountReal G := by
  rw [totalTriangleCountReal_def]
  exact div_nonneg (Finset.sum_nonneg fun v _ ↦ Nat.cast_nonneg _) (by norm_num)

/-- Sum of node triangle counts over all vertices equals three times the number of `3`-cliques. -/
theorem sum_nodeTriangleCount_eq_three_mul_card_cliqueFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, nodeTriangleCount G v = 3 * (G.cliqueFinset 3).card := by
  classical
  have h1 : ∑ v : V, nodeTriangleCount G v =
      ∑ v : V, ((G.cliqueFinset 3).filter (v ∈ ·)).card :=
    Finset.sum_congr rfl fun v _ ↦ nodeTriangleCount_eq_card_cliqueFinset G v
  rw [h1]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∑ T ∈ G.cliqueFinset 3, ∑ v : V, (if v ∈ T then 1 else 0) =
      ∑ T ∈ G.cliqueFinset 3, 3 := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [mem_cliqueFinset_iff] at hT
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hT.card_eq]
  rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- `totalTriangleCountReal G` equals the cardinality of `G.cliqueFinset 3`. -/
theorem totalTriangleCountReal_eq_card_cliqueFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    totalTriangleCountReal G = ((G.cliqueFinset 3).card : ℝ) := by
  classical
  rw [totalTriangleCountReal_def]
  have h : (∑ v : V, (nodeTriangleCount G v : ℝ)) = 3 * ((G.cliqueFinset 3).card : ℝ) := by
    exact_mod_cast sum_nodeTriangleCount_eq_three_mul_card_cliqueFinset G
  rw [h]
  ring

/-- Set of vertices with strictly positive local clustering coefficient ($\tilde{V}_t$). -/
noncomputable def activeClusteringVertices (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  by
    classical
    exact Finset.univ.filter fun v ↦ 0 < G.vertexClusteringCoeff v

/-- Membership characterization for `activeClusteringVertices`. -/
@[simp, grind =]
theorem mem_activeClusteringVertices (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ activeClusteringVertices G ↔ 0 < G.vertexClusteringCoeff v := by
  classical
  simp [activeClusteringVertices]

/-- A vertex belongs to `activeClusteringVertices G` iff its node triangle count is positive. -/
theorem mem_activeClusteringVertices_iff_nodeTriangleCount_pos (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    v ∈ activeClusteringVertices G ↔ 0 < nodeTriangleCount G v := by
  rw [mem_activeClusteringVertices, vertexClusteringCoeff_eq_piecewise]
  split_ifs with hdeg
  · constructor
    · intro h; exact False.elim (lt_irrefl 0 h)
    · intro h
      have hle := two_mul_nodeTriangleCount_le G v
      have hzero : G.degree v * (G.degree v - 1) = 0 := by
        simp [Nat.sub_eq_zero_of_le hdeg]
      omega
  · have hden_pos : (0 : ℝ) < (G.degree v : ℝ) * ((G.degree v : ℝ) - 1) := by
      have h2 : (2 : ℝ) ≤ G.degree v := by exact_mod_cast (by omega : 2 ≤ G.degree v)
      nlinarith
    rw [div_pos_iff_of_pos_right hden_pos]
    constructor
    · intro h
      have hpos : (0 : ℝ) < nodeTriangleCount G v := by linarith
      exact_mod_cast hpos
    · intro h
      have hpos : (0 : ℝ) < nodeTriangleCount G v := by exact_mod_cast h
      linarith

/-- Complete graph $(\tilde{V}, \tilde{E})$ on the active clustering vertices. -/
noncomputable def activeCompleteGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (activeClusteringVertices G) :=
  ⊤

end TriangleAndClustering

section AppendNode

/-- Single-step attachment graph on `Fin (n + 1)` obtained from `G : SimpleGraph (Fin n)` by
appending vertex `Fin.last n` and connecting it to every vertex in `W : Finset (Fin n)`. -/
def appendNode {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj x y :=
    if hx : x.1 < n then
      if hy : y.1 < n then G.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
      else ⟨x.1, hx⟩ ∈ W
    else
      if hy : y.1 < n then ⟨y.1, hy⟩ ∈ W
      else False
  symm := ⟨fun x y h ↦ by
    by_cases hx : x.1 < n <;> by_cases hy : y.1 < n
    · simp only [dite_eq_left hx, dite_eq_left hy] at h ⊢
      exact (G.adj_comm _ _).mp h
    · simp only [dite_eq_left hx, dite_eq_right hy] at h ⊢
      exact h
    · simp only [dite_eq_right hx, dite_eq_left hy] at h ⊢
      exact h
    · simp only [dite_eq_right hx, dite_eq_right hy] at h⟩
  loopless := ⟨fun x h ↦ by
    by_cases hx : x.1 < n
    · simp only [dite_eq_left hx] at h
      exact G.loopless.irrefl ⟨x.1, hx⟩ h
    · simp only [dite_eq_right hx] at h⟩

instance instDecidableRelAppendNodeAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) :
    DecidableRel (appendNode G W).Adj := fun x y ↦ by
  dsimp [appendNode]
  infer_instance

/-- Adjacency between two existing vertices `i.castSucc` and `j.castSucc` in `appendNode G W`. -/
@[simp, grind =]
theorem appendNode_adj_castSucc_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (i j : Fin n) :
    (appendNode G W).Adj i.castSucc j.castSucc ↔ G.Adj i j := by
  dsimp [appendNode]
  simp only [i.isLt, j.isLt, ↓reduceIte]

/-- Adjacency between the new vertex `Fin.last n` and `j.castSucc` in `appendNode G W`. -/
@[simp, grind =]
theorem appendNode_adj_last_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (j : Fin n) :
    (appendNode G W).Adj (Fin.last n) j.castSucc ↔ j ∈ W := by
  dsimp [appendNode]
  rw [dite_eq_right (Nat.lt_irrefl n)]
  simp only [j.isLt, ↓reduceIte]

/-- Adjacency between `i.castSucc` and the new vertex `Fin.last n` in `appendNode G W`. -/
@[simp, grind =]
theorem appendNode_adj_castSucc_last {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (i : Fin n) :
    (appendNode G W).Adj i.castSucc (Fin.last n) ↔ i ∈ W := by
  dsimp [appendNode]
  simp only [i.isLt, ↓reduceIte, dite_eq_right (Nat.lt_irrefl n)]

/-- Irreflexivity of `appendNode G W` at `Fin.last n`. -/
theorem not_appendNode_adj_last_last {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    ¬ (appendNode G W).Adj (Fin.last n) (Fin.last n) := by
  dsimp [appendNode]
  rw [dite_eq_right (Nat.lt_irrefl n), dite_eq_right (Nat.lt_irrefl n)]
  exact id

/-- Neighbor finset of an existing vertex `v.castSucc` in `appendNode G W`. -/
theorem neighborFinset_appendNode_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) (v : Fin n) :
    (appendNode G W).neighborFinset v.castSucc =
      if v ∈ W then
        insert (Fin.last n) ((G.neighborFinset v).map Fin.castSuccEmb)
      else
        (G.neighborFinset v).map Fin.castSuccEmb := by
  ext x
  induction x using Fin.lastCases with
  | last =>
    by_cases hv : v ∈ W <;> simp [hv, mem_neighborFinset]
  | cast u =>
    by_cases hv : v ∈ W <;> simp [hv, mem_neighborFinset, Fin.castSucc_inj]

/-- Neighbor finset of the newly appended vertex `Fin.last n` in `appendNode G W`. -/
theorem neighborFinset_appendNode_last {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) :
    (appendNode G W).neighborFinset (Fin.last n) = W.map Fin.castSuccEmb := by
  ext x
  induction x using Fin.lastCases with
  | last => simp [mem_neighborFinset]
  | cast u => simp [mem_neighborFinset, Fin.castSucc_inj]

/-- Degree of an existing vertex `v.castSucc` in `appendNode G W`. -/
@[simp]
theorem degree_appendNode_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) (v : Fin n) :
    (appendNode G W).degree v.castSucc =
      if v ∈ W then G.degree v + 1 else G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_appendNode_castSucc]
  split_ifs with hv
  · rw [Finset.card_insert_of_notMem]
    · simp [card_neighborFinset_eq_degree]
    · simp
  · simp [card_neighborFinset_eq_degree]

/-- Degree of an existing vertex `v.castSucc` is nondecreasing under `appendNode`. -/
theorem degree_le_degree_appendNode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) (v : Fin n) :
    G.degree v ≤ (appendNode G W).degree v.castSucc := by
  rw [degree_appendNode_castSucc]
  split_ifs <;> omega

/-- Degree of the newly appended vertex `Fin.last n` equals `W.card`. -/
@[simp]
theorem degree_appendNode_last {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) :
    (appendNode G W).degree (Fin.last n) = W.card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_appendNode_last, Finset.card_map]

/-- Number of edges in `appendNode G W` equals `G.edgeFinset.card + W.card`. -/
@[simp]
theorem card_edgeFinset_appendNode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) :
    (appendNode G W).edgeFinset.card = G.edgeFinset.card + W.card := by
  have hsum : ∑ x : Fin (n + 1), (appendNode G W).degree x =
      2 * G.edgeFinset.card + 2 * W.card := by
    rw [Fin.sum_univ_castSucc]
    simp_rw [degree_appendNode_castSucc, degree_appendNode_last]
    have hpt : ∀ x : Fin n,
        (if x ∈ W then G.degree x + 1 else G.degree x) =
          G.degree x + if x ∈ W then 1 else 0 := fun x ↦ by
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun x _ ↦ hpt x, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_eq_sum_ones,
      G.sum_degrees_eq_twice_card_edges]
    ring
  have h2 := (appendNode G W).sum_degrees_eq_twice_card_edges
  omega

private lemma two_mul_card_edgeFinset_induce {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) :
    2 * (G.induce (W : Set (Fin n))).edgeFinset.card =
      ∑ u ∈ W, ∑ w ∈ W, if G.Adj u w then 1 else 0 := by
  rw [two_mul_card_edgeFinset, Finset.card_filter, Fintype.sum_prod_type]
  dsimp only
  have hsub : ∀ f : Fin n → ℕ, (∑ x : W, f x.1) = ∑ u ∈ W, f u :=
    fun f ↦ Finset.sum_coe_sort W f
  refine Eq.trans ?_ (hsub (fun u ↦ ∑ w ∈ W, if G.Adj u w then 1 else 0))
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← hsub fun w ↦ if G.Adj x.1 w then 1 else 0]
  exact Finset.sum_congr rfl fun y _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma triangleCountAt_appendNode_castSucc_aux {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) (v : Fin n) :
    (appendNode G W).triangleCountAt v.castSucc =
      G.triangleCountAt v + 2 * (if v ∈ W then (W.filter (G.Adj v)).card else 0) := by
  rw [triangleCountAt_eq_sum_neighborFinset, neighborFinset_appendNode_castSucc]
  split_ifs with hv
  · rw [Finset.sum_insert (by simp)]
    have hfirst : ∑ w ∈ insert (Fin.last n) ((G.neighborFinset v).map Fin.castSuccEmb),
        (if (appendNode G W).Adj (Fin.last n) w then 1 else 0) =
        (W.filter (G.Adj v)).card := by
      rw [Finset.sum_insert (by simp)]
      simp only [not_appendNode_adj_last_last, ↓reduceIte, zero_add, Finset.sum_map,
        Fin.castSuccEmb_apply, appendNode_adj_last_castSucc]
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u
      simp [mem_neighborFinset, and_comm]
    have hrest : ∑ u ∈ (G.neighborFinset v).map Fin.castSuccEmb,
        ∑ w ∈ insert (Fin.last n) ((G.neighborFinset v).map Fin.castSuccEmb),
          (if (appendNode G W).Adj u w then 1 else 0) =
        G.triangleCountAt v + (W.filter (G.Adj v)).card := by
      rw [Finset.sum_map]
      have hinner : ∀ u ∈ G.neighborFinset v,
          (∑ w ∈ insert (Fin.last n) ((G.neighborFinset v).map Fin.castSuccEmb),
            if (appendNode G W).Adj (Fin.castSuccEmb u) w then 1 else 0) =
          (if u ∈ W then 1 else 0) +
            ∑ w ∈ G.neighborFinset v, if G.Adj u w then 1 else 0 := by
        intro u _
        rw [Finset.sum_insert (by simp), Finset.sum_map]
        simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib,
        ← G.triangleCountAt_eq_sum_neighborFinset]
      have hfilter : ∑ u ∈ G.neighborFinset v, (if u ∈ W then 1 else 0) =
          (W.filter (G.Adj v)).card := by
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u
        simp [mem_neighborFinset, and_comm]
      rw [hfilter, add_comm]
    rw [hfirst, hrest]
    ring
  · rw [Finset.sum_map, G.triangleCountAt_eq_sum_neighborFinset, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp

/-- Node triangle count of an existing vertex `v.castSucc` in `appendNode G W`: unchanged if
`v ∉ W`, and increased by `(W.filter (G.Adj v)).card` if `v ∈ W`. -/
theorem nodeTriangleCount_appendNode_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) (v : Fin n) :
    nodeTriangleCount (appendNode G W) v.castSucc =
      nodeTriangleCount G v + if v ∈ W then (W.filter (G.Adj v)).card else 0 := by
  have h1 := two_mul_nodeTriangleCount (appendNode G W) v.castSucc
  have h2 := two_mul_nodeTriangleCount G v
  have h3 := triangleCountAt_appendNode_castSucc_aux G W v
  omega

/-- Node triangle count of an existing vertex `v.castSucc` is nondecreasing under `appendNode`. -/
theorem nodeTriangleCount_le_nodeTriangleCount_appendNode {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) (v : Fin n) :
    nodeTriangleCount G v ≤ nodeTriangleCount (appendNode G W) v.castSucc := by
  rw [nodeTriangleCount_appendNode_castSucc]
  exact Nat.le_add_right _ _

/-- Node triangle count of the newly appended vertex `Fin.last n` in `appendNode G W` equals the
number of edges of `G` with both endpoints in `W`. -/
theorem nodeTriangleCount_appendNode_last {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) :
    nodeTriangleCount (appendNode G W) (Fin.last n) =
      (G.induce (W : Set (Fin n))).edgeFinset.card := by
  have h1 : 2 * nodeTriangleCount (appendNode G W) (Fin.last n) =
      (appendNode G W).triangleCountAt (Fin.last n) :=
    two_mul_nodeTriangleCount (appendNode G W) (Fin.last n)
  have h2 := two_mul_card_edgeFinset_induce G W
  have h3 : (appendNode G W).triangleCountAt (Fin.last n) =
      ∑ u ∈ W, ∑ w ∈ W, if G.Adj u w then 1 else 0 := by
    rw [triangleCountAt_eq_sum_neighborFinset, neighborFinset_appendNode_last, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp
  omega

/-- Exact update of `totalTriangleCountReal` under `appendNode G W`: it increases by the number
of edges in `G` with both endpoints in `W`. -/
theorem totalTriangleCountReal_appendNode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) :
    totalTriangleCountReal (appendNode G W) =
      totalTriangleCountReal G + ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ) := by
  have hind : ∑ v ∈ W, (W.filter (G.Adj v)).card =
      2 * (G.induce (W : Set (Fin n))).edgeFinset.card := by
    rw [two_mul_card_edgeFinset_induce]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
  have hnat : ∑ x : Fin (n + 1), nodeTriangleCount (appendNode G W) x =
      (∑ v : Fin n, nodeTriangleCount G v) +
        3 * (G.induce (W : Set (Fin n))).edgeFinset.card := by
    rw [Fin.sum_univ_castSucc]
    simp_rw [nodeTriangleCount_appendNode_castSucc, nodeTriangleCount_appendNode_last,
      Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, hind]
    ring
  rw [totalTriangleCountReal_def, totalTriangleCountReal_def]
  have hreal : (∑ x : Fin (n + 1), (nodeTriangleCount (appendNode G W) x : ℝ)) =
      (∑ v : Fin n, (nodeTriangleCount G v : ℝ)) +
        3 * ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ) := by
    exact_mod_cast hnat
  rw [hreal]
  ring

/-- Total triangle count is nondecreasing under `appendNode`. -/
theorem totalTriangleCountReal_le_appendNode {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) :
    totalTriangleCountReal G ≤ totalTriangleCountReal (appendNode G W) := by
  rw [totalTriangleCountReal_appendNode]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- When `W = {j₁, j₂}` with `j₁ ≠ j₂`, the number of edges of `G` induced on `W` is `1` if
`G.Adj j₁ j₂` and `0` otherwise. -/
theorem card_edgeFinset_induce_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    (G.induce (({j₁, j₂} : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      if G.Adj j₁ j₂ then 1 else 0 := by
  have h2 : 2 * (G.induce (({j₁, j₂} : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      if G.Adj j₁ j₂ then 2 else 0 := by
    rw [two_mul_card_edgeFinset_induce, Finset.sum_pair hne, Finset.sum_pair hne,
      Finset.sum_pair hne]
    by_cases hadj : G.Adj j₁ j₂
    · have hji : G.Adj j₂ j₁ := hadj.symm
      simp [hadj, hji]
    · have hji : ¬ G.Adj j₂ j₁ := fun h ↦ hadj h.symm
      simp [hadj, hji]
  by_cases hadj : G.Adj j₁ j₂
  · simp only [hadj, ↓reduceIte] at h2 ⊢; omega
  · simp only [hadj, ↓reduceIte] at h2 ⊢; omega

/-- For `W = {j₁, j₂}` with `j₁ ≠ j₂`, the new node's triangle count is `1` if `G.Adj j₁ j₂`
and `0` otherwise. -/
theorem nodeTriangleCount_appendNode_pair_last {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    nodeTriangleCount (appendNode G {j₁, j₂}) (Fin.last n) = if G.Adj j₁ j₂ then 1 else 0 := by
  rw [nodeTriangleCount_appendNode_last]
  exact card_edgeFinset_induce_pair G hne

/-- For `W = {j₁, j₂}` with `j₁ ≠ j₂`, the node triangle count of `j₁.castSucc` increases by `1`
if `G.Adj j₁ j₂` and stays unchanged otherwise. -/
theorem nodeTriangleCount_appendNode_pair_left {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    nodeTriangleCount (appendNode G {j₁, j₂}) j₁.castSucc =
      nodeTriangleCount G j₁ + if G.Adj j₁ j₂ then 1 else 0 := by
  rw [nodeTriangleCount_appendNode_castSucc]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  congr 1
  have hf : ({j₁, j₂} : Finset (Fin n)).filter (G.Adj j₁) =
      if G.Adj j₁ j₂ then {j₂} else ∅ := by
    by_cases hadj : G.Adj j₁ j₂
    · simp only [hadj, ↓reduceIte]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx, hadjx⟩
        · subst hx
          exact False.elim (G.loopless.irrefl _ hadjx)
        · exact hx
      · intro hx
        subst hx
        exact ⟨Or.inr rfl, hadj⟩
    · simp only [hadj, ↓reduceIte]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (hx | hx) hadjx
      · subst hx
        exact G.loopless.irrefl _ hadjx
      · subst hx
        exact hadj hadjx
  rw [hf]
  split_ifs <;> simp

/-- For `W = {j₁, j₂}` with `j₁ ≠ j₂`, the node triangle count of `j₂.castSucc` increases by `1`
if `G.Adj j₁ j₂` and stays unchanged otherwise. -/
theorem nodeTriangleCount_appendNode_pair_right {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    nodeTriangleCount (appendNode G {j₁, j₂}) j₂.castSucc =
      nodeTriangleCount G j₂ + if G.Adj j₁ j₂ then 1 else 0 := by
  have hpair : ({j₁, j₂} : Finset (Fin n)) = {j₂, j₁} := Finset.pair_comm j₁ j₂
  rw [hpair, nodeTriangleCount_appendNode_pair_left G hne.symm]
  simp only [G.adj_comm j₂ j₁]

/-- For `v ∉ W`, the local clustering coefficient of `v.castSucc` is unchanged under
`appendNode`. -/
theorem vertexClusteringCoeff_appendNode_castSucc_of_notMem {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) {v : Fin n} (hv : v ∉ W) :
    (appendNode G W).vertexClusteringCoeff v.castSucc = G.vertexClusteringCoeff v := by
  rw [vertexClusteringCoeff_eq_piecewise, vertexClusteringCoeff_eq_piecewise,
    degree_appendNode_castSucc, nodeTriangleCount_appendNode_castSucc]
  simp only [hv, ↓reduceIte, add_zero]

/-- For `W = {j₁, j₂}` with `j₁ ≠ j₂` and `¬ G.Adj j₁ j₂`, the newly appended node has clustering
coefficient `0`. -/
theorem vertexClusteringCoeff_appendNode_pair_last_not_adj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hadj : ¬ G.Adj j₁ j₂) :
    (appendNode G {j₁, j₂}).vertexClusteringCoeff (Fin.last n) = 0 := by
  rw [vertexClusteringCoeff_eq_piecewise, degree_appendNode_last, Finset.card_pair hne,
    nodeTriangleCount_appendNode_pair_last G hne]
  simp only [hadj, ↓reduceIte]
  norm_num

/-- For `W = {j₁, j₂}` with `j₁ ≠ j₂` and `G.Adj j₁ j₂`, the newly appended node has clustering
coefficient `1`. -/
theorem vertexClusteringCoeff_appendNode_pair_last_adj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hadj : G.Adj j₁ j₂) :
    (appendNode G {j₁, j₂}).vertexClusteringCoeff (Fin.last n) = 1 := by
  rw [vertexClusteringCoeff_eq_piecewise, degree_appendNode_last, Finset.card_pair hne,
    nodeTriangleCount_appendNode_pair_last G hne]
  simp only [hadj, ↓reduceIte]
  norm_num

/-- For `W = {j₁, j₂}` with `j₁ ≠ j₂` and `¬ G.Adj j₁ j₂`, the clustering coefficient of
`j₁.castSucc` is `0` when `G.degree j₁ ≤ 1`, and
`((G.degree j₁ - 1) / (G.degree j₁ + 1)) * G.vertexClusteringCoeff j₁` when `2 ≤ G.degree j₁`. -/
theorem vertexClusteringCoeff_appendNode_pair_not_adj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hadj : ¬ G.Adj j₁ j₂) :
    (appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc =
      if G.degree j₁ ≤ 1 then 0
      else (((G.degree j₁ : ℝ) - 1) / ((G.degree j₁ : ℝ) + 1)) * G.vertexClusteringCoeff j₁ := by
  rw [vertexClusteringCoeff_eq_piecewise, vertexClusteringCoeff_eq_piecewise G,
    degree_appendNode_castSucc, nodeTriangleCount_appendNode_pair_left G hne]
  simp only [Finset.mem_insert_self, ↓reduceIte, hadj, add_zero]
  by_cases hdeg : G.degree j₁ ≤ 1
  · simp only [hdeg, ↓reduceIte]
    have htr0 : nodeTriangleCount G j₁ = 0 := by
      have hle := two_mul_nodeTriangleCount_le G j₁
      have hzero : G.degree j₁ * (G.degree j₁ - 1) = 0 := by simp [Nat.sub_eq_zero_of_le hdeg]
      omega
    simp [htr0]
  · have hdeg1 : ¬ (G.degree j₁ + 1 ≤ 1) := by omega
    simp only [hdeg, hdeg1, ↓reduceIte]
    push_cast
    have hk : (2 : ℝ) ≤ G.degree j₁ := by exact_mod_cast (by omega : 2 ≤ G.degree j₁)
    have hk0 : (G.degree j₁ : ℝ) ≠ 0 := by linarith
    have hk_sub : (G.degree j₁ : ℝ) - 1 ≠ 0 := by linarith
    have hk_add : (G.degree j₁ : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    rw [add_sub_cancel_right]
    exact mul_div_cancel_right₀ _ hk0

/-- For `W = {j₁, j₂}` with `j₁ ≠ j₂` and `G.Adj j₁ j₂`, the clustering coefficient of
`j₁.castSucc` is `1` when `G.degree j₁ = 1`, and
`((G.degree j₁ - 1) / (G.degree j₁ + 1)) * G.vertexClusteringCoeff j₁ +
2 / (G.degree j₁ * (G.degree j₁ + 1))` when `2 ≤ G.degree j₁`. -/
theorem vertexClusteringCoeff_appendNode_pair_adj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hadj : G.Adj j₁ j₂) :
    (appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc =
      if G.degree j₁ = 1 then 1
      else (((G.degree j₁ : ℝ) - 1) / ((G.degree j₁ : ℝ) + 1)) * G.vertexClusteringCoeff j₁ +
        2 / ((G.degree j₁ : ℝ) * ((G.degree j₁ : ℝ) + 1)) := by
  have hk_pos : 1 ≤ G.degree j₁ := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨j₂, (G.mem_neighborFinset j₁ j₂).mpr hadj⟩
  rw [vertexClusteringCoeff_eq_piecewise, vertexClusteringCoeff_eq_piecewise G,
    degree_appendNode_castSucc, nodeTriangleCount_appendNode_pair_left G hne]
  simp only [Finset.mem_insert_self, ↓reduceIte, hadj]
  by_cases hdeg1 : G.degree j₁ = 1
  · have htr0 : nodeTriangleCount G j₁ = 0 := by
      have hle := two_mul_nodeTriangleCount_le G j₁
      rw [hdeg1] at hle
      omega
    simp only [hdeg1, htr0]
    norm_num
  · have h2 : 2 ≤ G.degree j₁ := by omega
    have hnot1 : ¬ (G.degree j₁ + 1 ≤ 1) := by omega
    have hnot2 : ¬ (G.degree j₁ ≤ 1) := by omega
    simp only [hdeg1, hnot1, hnot2, ↓reduceIte]
    push_cast
    have hk : (2 : ℝ) ≤ G.degree j₁ := by exact_mod_cast h2
    have hk0 : (G.degree j₁ : ℝ) ≠ 0 := by linarith
    have hk_sub : (G.degree j₁ : ℝ) - 1 ≠ 0 := by linarith
    have hk_add : (G.degree j₁ : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    rw [add_sub_cancel_right]
    exact div_self hk0

/-- Every vertex in `activeClusteringVertices G` remains in
`activeClusteringVertices (appendNode G W)` after appending a new node. -/
theorem castSucc_mem_activeClusteringVertices_appendNode {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) {v : Fin n}
    (hv : v ∈ activeClusteringVertices G) :
    v.castSucc ∈ activeClusteringVertices (appendNode G W) := by
  rw [mem_activeClusteringVertices_iff_nodeTriangleCount_pos] at hv ⊢
  exact lt_of_lt_of_le hv (nodeTriangleCount_le_nodeTriangleCount_appendNode G W v)

/-- The cardinality of `activeClusteringVertices` is nondecreasing under `appendNode`. -/
theorem card_activeClusteringVertices_le_appendNode {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) :
    (activeClusteringVertices G).card ≤
      (activeClusteringVertices (appendNode G W)).card := by
  refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
  · intro v hv
    exact castSucc_mem_activeClusteringVertices_appendNode G W hv
  · intro u _ v _ huv
    exact Fin.castSucc_inj.mp huv

end AppendNode

section DeterministicEvolution

/-- Deterministic graph sequence starting from `G₀ : SimpleGraph (Fin n₀)` where at each step `t`
a new vertex is appended and connected to `W t : Finset (Fin (n₀ + t))`. -/
def caDeterministicSeq {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    (W : (t : ℕ) → Finset (Fin (n₀ + t))) : (t : ℕ) → SimpleGraph (Fin (n₀ + t))
  | 0 => G₀
  | t + 1 => appendNode (caDeterministicSeq G₀ W t) (W t)

instance instDecidableRelCaDeterministicSeqAdj {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] (W : (t : ℕ) → Finset (Fin (n₀ + t))) (t : ℕ) :
    DecidableRel (caDeterministicSeq G₀ W t).Adj := by
  induction t with
  | zero => dsimp [caDeterministicSeq]; infer_instance
  | succ t ih => dsimp [caDeterministicSeq]; infer_instance

/-- At step `0`, `caDeterministicSeq G₀ W 0` equals `G₀`. -/
@[simp]
theorem caDeterministicSeq_zero {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    (W : (t : ℕ) → Finset (Fin (n₀ + t))) :
    caDeterministicSeq G₀ W 0 = G₀ :=
  rfl

/-- At step `t + 1`, `caDeterministicSeq G₀ W (t + 1)` equals
`appendNode (caDeterministicSeq G₀ W t) (W t)`. -/
@[simp]
theorem caDeterministicSeq_succ {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    (W : (t : ℕ) → Finset (Fin (n₀ + t))) (t : ℕ) :
    caDeterministicSeq G₀ W (t + 1) = appendNode (caDeterministicSeq G₀ W t) (W t) :=
  rfl

/-- Linear growth of the number of edges $\|E_t\| = \|E_0\| + m_0 t$ when each step attaches to
`m₀` existing nodes. -/
theorem card_edgeFinset_caDeterministicSeq {n₀ m₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] (W : (t : ℕ) → Finset (Fin (n₀ + t)))
    (hW : ∀ t, (W t).card = m₀) (t : ℕ) :
    (caDeterministicSeq G₀ W t).edgeFinset.card = G₀.edgeFinset.card + m₀ * t := by
  induction t with
  | zero =>
    change G₀.edgeFinset.card = G₀.edgeFinset.card + m₀ * 0
    ring
  | succ t ih =>
    have hcard : (caDeterministicSeq G₀ W (t + 1)).edgeFinset.card =
        (appendNode (caDeterministicSeq G₀ W t) (W t)).edgeFinset.card :=
      congrArg (fun inst : Fintype (appendNode (caDeterministicSeq G₀ W t) (W t)).edgeSet ↦
        (@edgeFinset _ (appendNode (caDeterministicSeq G₀ W t) (W t)) inst).card)
        (Subsingleton.elim _ _)
    rw [hcard, card_edgeFinset_appendNode, ih, hW t]
    ring

/-- Convergence of the edge-to-vertex ratio $\|E_t\| / \|V_t\| \to m_0$ as $t \to \infty$. -/
theorem tendsto_edge_div_vertex_caDeterministicSeq {n₀ m₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] (W : (t : ℕ) → Finset (Fin (n₀ + t)))
    (hW : ∀ t, (W t).card = m₀) :
    Tendsto
      (fun t : ℕ ↦ ((caDeterministicSeq G₀ W t).edgeFinset.card : ℝ) / ((n₀ + t : ℕ) : ℝ))
      atTop (nhds (m₀ : ℝ)) := by
  have hev : (fun t : ℕ ↦
      ((caDeterministicSeq G₀ W t).edgeFinset.card : ℝ) / ((n₀ + t : ℕ) : ℝ)) =ᶠ[atTop]
      fun t : ℕ ↦ ((G₀.edgeFinset.card : ℝ) / (t : ℝ) + (m₀ : ℝ)) / ((n₀ : ℝ) / (t : ℝ) + 1) := by
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    have hcard := card_edgeFinset_caDeterministicSeq G₀ W hW t
    dsimp only
    rw [hcard]
    push_cast
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [tendsto_congr' hev]
  have hzero1 : Tendsto (fun t : ℕ ↦ (G₀.edgeFinset.card : ℝ) / (t : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hzero2 : Tendsto (fun t : ℕ ↦ (n₀ : ℝ) / (t : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun t : ℕ ↦ (G₀.edgeFinset.card : ℝ) / (t : ℝ) + (m₀ : ℝ))
      atTop (nhds (0 + (m₀ : ℝ))) :=
    hzero1.add tendsto_const_nhds
  have hden : Tendsto (fun t : ℕ ↦ (n₀ : ℝ) / (t : ℝ) + 1) atTop (nhds (0 + 1)) :=
    hzero2.add tendsto_const_nhds
  simpa only [Pi.div_def, zero_add, div_one] using hnum.div hden (by norm_num)

end DeterministicEvolution

end Papers.arxiv_2403_00551
