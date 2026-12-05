module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Allan Lo, Cong Luo,
   Jie Ma, and Yi Zhao, "Complete tripartite subgraphs of balanced tripartite graphs with large
   minimum degree", arXiv:2411.19773, https://arxiv.org/abs/2411.19773. Original paper copyright
   (c) 2024-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2411_19773.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangle Supersaturation in Balanced Tripartite Graphs

This module establishes the quadratic-linear lower bound and exact even-$n$ formula for the
minimum number of triangles $f(n, t)$ (`minTrianglesBalancedTripartite`) in an
$n$-balanced tripartite graph $G = G_3(n)$ (`IsBalancedTripartite`) of minimum degree
$\delta(G) \ge n + t$, formalized in Lean with standard axioms:

1. **Triangle counting via the tripartite complement $K_3(n) \setminus H$**:
   for any spanning subgraph $H \le K_3(n)$ (`SimpleGraph.completeEquipartiteGraph 3 n`), deleting
   the edges of $H$ from $K_3(n)$ destroys at most $n \cdot |E(H)|$ triangles, with exact equality
   $\#(K_3(n) \setminus H).\mathrm{cliqueFinset}\ 3 + n \cdot \#H.\mathrm{edgeFinset} = n^3$
   whenever no triangle of $K_3(n)$ contains two edges of $H$.
2. **General supersaturation lower bound**:
   every $n$-balanced tripartite graph $G$ with $\delta(G) \ge n + t$ has at least
   $n^2 (3 t - n) / 2$ triangles (expressed over $\mathbb{R}$ so that no natural-number
   subtraction truncation or integer-division rounding occurs when $3 t < n$ or $n$ is odd),
   hence $n^2 (3 t - n) / 2 \le f(n, t)$ for $1 \le t \le n$.
3. **Extremal cyclic half-bipartite shift construction for even $n$ and $t \ge n / 2$**:
   splitting each part $\mathrm{Fin}\ n$ into halves $A_i = \{j < n / 2\}$ and
   $B_i = \{j \ge n / 2\}$ and taking $H$ to be the union of $(n - t)$-regular cyclic-shift
   bipartite graphs between $B_i$ and $A_{i + 1}$ yields an $(n + t)$-regular balanced tripartite
   graph $G = K_3(n) \setminus H$ in which no triangle of $K_3(n)$ contains two missing edges,
   proving $f(n, t) = n^2 (3 t - n) / 2$ whenever $n$ is even and $t \ge n / 2$.
4. **Concrete non-vacuity and strict-improvement benchmarks**:
   exact evaluations $f(4, 2) = 16$ and $f(4, 3) = 40$ (strictly exceeding the cubic bound
   $3^3 = 27$ at $(n, t) = (4, 3)$).

## Main declarations

- **Tripartite complement triangle bounds and identities**:
  `card_cliqueFinset_three_sdiff_completeEquipartiteGraph_ge`,
  `card_cliqueFinset_three_sdiff_completeEquipartiteGraph_eq`.
- **General triangle supersaturation lower bounds**:
  `card_cliqueFinset_three_ge_of_isBalancedTripartite`,
  `minTrianglesBalancedTripartite_ge`.
- **Extremal half-bipartite cyclic-shift construction**:
  `halfBipartiteShiftComplement`,
  `halfBipartiteShiftComplement_le_completeEquipartiteGraph`,
  `isRegularOfDegree_halfBipartiteShiftComplement`,
  `card_edgeFinset_halfBipartiteShiftComplement`,
  `extremalBalancedTripartiteGraph`,
  `extremalBalancedTripartiteGraph_le_completeEquipartiteGraph`,
  `isBalancedTripartite_extremalBalancedTripartiteGraph`,
  `isRegularOfDegree_extremalBalancedTripartiteGraph`,
  `minDegree_extremalBalancedTripartiteGraph`,
  `card_cliqueFinset_three_extremalBalancedTripartiteGraph`,
  `card_cliqueFinset_three_extremalBalancedTripartiteGraph_real`.
- **Exact even-$n$ formula and combined supersaturation theorem**:
  `minTrianglesBalancedTripartite_eq_nat_of_even`,
  `minTrianglesBalancedTripartite_eq_of_even`,
  `minTrianglesBalancedTripartite_ge_and_eq_of_even`.
- **Concrete benchmarks**:
  `minTrianglesBalancedTripartite_four_two`,
  `minTrianglesBalancedTripartite_four_three`,
  `pow_three_lt_minTrianglesBalancedTripartite_four_three`.

## Source correspondence

Corresponds to `revised_mindegree_triangles.tex`:
- Section 1, `\label{2t^3 triangles}` (and Section 2 proof):
  `card_cliqueFinset_three_ge_of_isBalancedTripartite`,
  `minTrianglesBalancedTripartite_ge`,
  `extremalBalancedTripartiteGraph`,
  `card_cliqueFinset_three_extremalBalancedTripartiteGraph`,
  `minTrianglesBalancedTripartite_eq_nat_of_even`,
  `minTrianglesBalancedTripartite_eq_of_even`,
  `minTrianglesBalancedTripartite_ge_and_eq_of_even`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_19773

open SimpleGraph Finset

/-! ### 1. Tripartite Complement Identities and Triangle Supersaturation Lower Bound -/

section ComplementAndLowerBound

private theorem fin_three_eq_zero_of_zmod {k : Fin 3} (h : (k.val : ZMod 3) = 0) : k = 0 := by
  decide +revert

private theorem fin_three_eq_one_of_zmod {k : Fin 3} (h : (k.val : ZMod 3) = 1) : k = 1 := by
  decide +revert

private theorem fin_three_eq_two_of_zmod {k : Fin 3} (h : (k.val : ZMod 3) = 2) : k = 2 := by
  decide +revert

private def partEdges01 {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ H.Adj (0, p.1) (1, p.2)

private def partEdges12 {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ H.Adj (1, p.1) (2, p.2)

private def partEdges02 {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ H.Adj (0, p.1) (2, p.2)

private lemma card_partEdges_eq_sum {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj]
    (i j : Fin 3) :
    #(Finset.univ.filter fun p : Fin n × Fin n ↦ H.Adj (i, p.1) (j, p.2)) =
      ∑ a : Fin n, ∑ b : Fin n, if H.Adj (i, a) (j, b) then 1 else 0 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]

private lemma sum_fin_three (f : Fin 3 → ℕ) :
    (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]
  simp [Nat.add_assoc]

private lemma sum_adj_diag_eq_zero {n : ℕ} {H : SimpleGraph (Fin 3 × Fin n)} [DecidableRel H.Adj]
    (hle : H ≤ completeEquipartiteGraph 3 n) (i : Fin 3) :
    (∑ a : Fin n, ∑ b : Fin n, if H.Adj (i, a) (i, b) then 1 else 0) = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  have hnot : ¬ H.Adj (i, a) (i, b) := fun hadj ↦ hle hadj rfl
  simp [hnot]

private lemma sum_adj_comm {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj]
    (i j : Fin 3) :
    (∑ a : Fin n, ∑ b : Fin n, if H.Adj (j, a) (i, b) then 1 else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if H.Adj (i, a) (j, b) then 1 else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [H.adj_comm]

private lemma card_partEdges_sum_eq_card_edgeFinset {n : ℕ}
    {H : SimpleGraph (Fin 3 × Fin n)} [DecidableRel H.Adj]
    (hle : H ≤ completeEquipartiteGraph 3 n) :
    #(partEdges01 H) + #(partEdges12 H) + #(partEdges02 H) = #H.edgeFinset := by
  let dirCount : Fin 3 → Fin 3 → ℕ := fun i j ↦
    ∑ a : Fin n, ∑ b : Fin n, if H.Adj (i, a) (j, b) then 1 else 0
  have hdeg_sum : (∑ u : Fin 3 × Fin n, H.degree u) =
      ∑ i : Fin 3, ∑ j : Fin 3, dirCount i j := by
    have hdeg_u : ∀ u : Fin 3 × Fin n,
        H.degree u = ∑ v : Fin 3 × Fin n, if H.Adj u v then 1 else 0 := fun u ↦ by
      rw [← H.card_neighborFinset_eq_degree u, H.neighborFinset_eq_filter, Finset.card_filter]
    simp_rw [hdeg_u, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hexpand : (∑ i : Fin 3, ∑ j : Fin 3, dirCount i j) =
      2 * (#(partEdges01 H) + #(partEdges12 H) + #(partEdges02 H)) := by
    rw [sum_fin_three, sum_fin_three, sum_fin_three, sum_fin_three]
    have h00 : dirCount 0 0 = 0 := sum_adj_diag_eq_zero hle 0
    have h11 : dirCount 1 1 = 0 := sum_adj_diag_eq_zero hle 1
    have h22 : dirCount 2 2 = 0 := sum_adj_diag_eq_zero hle 2
    have h10 : dirCount 1 0 = dirCount 0 1 := sum_adj_comm H 0 1
    have h20 : dirCount 2 0 = dirCount 0 2 := sum_adj_comm H 0 2
    have h21 : dirCount 2 1 = dirCount 1 2 := sum_adj_comm H 1 2
    have he01 : #(partEdges01 H) = dirCount 0 1 := card_partEdges_eq_sum H 0 1
    have he12 : #(partEdges12 H) = dirCount 1 2 := card_partEdges_eq_sum H 1 2
    have he02 : #(partEdges02 H) = dirCount 0 2 := card_partEdges_eq_sum H 0 2
    omega
  have htwice := H.sum_degrees_eq_twice_card_edges
  omega

private lemma card_cliqueFinset_three_eq_card_triples {n : ℕ}
    (G : SimpleGraph (Fin 3 × Fin n)) [DecidableRel G.Adj]
    (hle : G ≤ completeEquipartiteGraph 3 n) :
    #(G.cliqueFinset 3) =
      #{t : Fin n × Fin n × Fin n |
        G.Adj (0, t.1) (1, t.2.1) ∧ G.Adj (1, t.2.1) (2, t.2.2) ∧ G.Adj (0, t.1) (2, t.2.2)} := by
  have hB := le_completeEquipartiteGraph_three_iff.mp hle
  rw [(isBalancedTripartiteWith_iff.mp hB).1.card_cliqueFinset_three]
  refine Finset.card_bij (fun p _ ↦ (p.1.2, p.2.1.2, p.2.2.2)) ?_ ?_ ?_
  · intro ⟨u, v, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_equipartiteTripartition_iff] at hp
    have hu : u = (0, u.2) := Prod.ext (fin_three_eq_zero_of_zmod hp.1.1) rfl
    have hv : v = (1, v.2) := Prod.ext (fin_three_eq_one_of_zmod hp.1.2.1) rfl
    have hw : w = (2, w.2) := Prod.ext (fin_three_eq_two_of_zmod hp.1.2.2) rfl
    rw [hu, hv, hw] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · intro ⟨u₁, v₁, w₁⟩ hp₁ ⟨u₂, v₂, w₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, mem_equipartiteTripartition_iff] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext
      (Prod.ext ((fin_three_eq_zero_of_zmod hp₁.1.1).trans
        (fin_three_eq_zero_of_zmod hp₂.1.1).symm) heq.1)
      (Prod.ext
        (Prod.ext ((fin_three_eq_one_of_zmod hp₁.1.2.1).trans
          (fin_three_eq_one_of_zmod hp₂.1.2.1).symm) heq.2.1)
        (Prod.ext ((fin_three_eq_two_of_zmod hp₁.1.2.2).trans
          (fin_three_eq_two_of_zmod hp₂.1.2.2).symm) heq.2.2))
  · intro ⟨a, b, c⟩ ht
    rw [Finset.mem_filter] at ht
    refine ⟨((0, a), (1, b), (2, c)), Finset.mem_filter.mpr ⟨?_, ht.2.1, ht.2.2.1, ht.2.2.2⟩, rfl⟩
    simp only [Finset.mem_product, mem_equipartiteTripartition_iff]
    exact ⟨by decide, by decide, by decide⟩

private def badTriples01 {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t ↦ H.Adj (0, t.1) (1, t.2.1)

private def badTriples12 {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t ↦ H.Adj (1, t.2.1) (2, t.2.2)

private def badTriples02 {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t ↦ H.Adj (0, t.1) (2, t.2.2)

private lemma card_badTriples01 {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    #(badTriples01 H) = n * #(partEdges01 H) := by
  have hbij : #(badTriples01 H) = #(partEdges01 H ×ˢ (Finset.univ : Finset (Fin n))) := by
    refine Finset.card_bij (fun t _ ↦ ((t.1, t.2.1), t.2.2)) ?_ ?_ ?_
    · intro ⟨a, b, c⟩ ht
      rw [badTriples01, Finset.mem_filter] at ht
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩,
        Finset.mem_univ _⟩
    · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
    · intro ⟨⟨a, b⟩, c⟩ hp
      rw [Finset.mem_product, partEdges01, Finset.mem_filter] at hp
      exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

private lemma card_badTriples12 {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    #(badTriples12 H) = n * #(partEdges12 H) := by
  have hbij : #(badTriples12 H) = #((Finset.univ : Finset (Fin n)) ×ˢ partEdges12 H) := by
    refine Finset.card_bij (fun t _ ↦ (t.1, (t.2.1, t.2.2))) ?_ ?_ ?_
    · intro ⟨a, b, c⟩ ht
      rw [badTriples12, Finset.mem_filter] at ht
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩⟩
    · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    · intro ⟨a, ⟨b, c⟩⟩ hp
      rw [Finset.mem_product, partEdges12, Finset.mem_filter] at hp
      exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma card_badTriples02 {n : ℕ} (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    #(badTriples02 H) = n * #(partEdges02 H) := by
  have hbij : #(badTriples02 H) = #((Finset.univ : Finset (Fin n)) ×ˢ partEdges02 H) := by
    refine Finset.card_bij (fun t _ ↦ (t.2.1, (t.1, t.2.2))) ?_ ?_ ?_
    · intro ⟨a, b, c⟩ ht
      rw [badTriples02, Finset.mem_filter] at ht
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩⟩
    · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
    · intro ⟨b, ⟨a, c⟩⟩ hp
      rw [Finset.mem_product, partEdges02, Finset.mem_filter] at hp
      exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma card_cliqueFinset_three_sdiff_add_badTriples (n : ℕ)
    (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj] :
    #((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) +
      #(badTriples01 H ∪ badTriples12 H ∪ badTriples02 H) = n ^ 3 := by
  rw [card_cliqueFinset_three_eq_card_triples (completeEquipartiteGraph 3 n \ H) sdiff_le]
  have hset :
      ({t : Fin n × Fin n × Fin n |
        (completeEquipartiteGraph 3 n \ H).Adj (0, t.1) (1, t.2.1) ∧
          (completeEquipartiteGraph 3 n \ H).Adj (1, t.2.1) (2, t.2.2) ∧
          (completeEquipartiteGraph 3 n \ H).Adj (0, t.1) (2, t.2.2)} :
        Finset (Fin n × Fin n × Fin n)) =
      Finset.univ \ (badTriples01 H ∪ badTriples12 H ∪ badTriples02 H) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      badTriples01, badTriples12, badTriples02, sdiff_adj, completeEquipartiteGraph_adj]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    tauto
  rw [hset, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma degree_sdiff_add_degree_completeEquipartiteGraph {n : ℕ}
    {H : SimpleGraph (Fin 3 × Fin n)} [DecidableRel H.Adj]
    (hle : H ≤ completeEquipartiteGraph 3 n) (v : Fin 3 × Fin n) :
    (completeEquipartiteGraph 3 n \ H).degree v + H.degree v = 2 * n := by
  have hsub : H.neighborFinset v ⊆ (completeEquipartiteGraph 3 n).neighborFinset v := fun w hw ↦
    ((completeEquipartiteGraph 3 n).mem_neighborFinset v w).mpr
      (hle ((H.mem_neighborFinset v w).mp hw))
  rw [← (completeEquipartiteGraph 3 n \ H).card_neighborFinset_eq_degree v,
    ← H.card_neighborFinset_eq_degree v, neighborFinset_sdiff,
    Finset.card_sdiff_add_card_eq_card hsub,
    (completeEquipartiteGraph 3 n).card_neighborFinset_eq_degree v,
    degree_completeEquipartiteGraph v]

/-- Deleting a spanning subgraph `H ≤ completeEquipartiteGraph 3 n` from
`completeEquipartiteGraph 3 n` destroys at most `n * #H.edgeFinset` triangles:
`n ^ 3 ≤ #((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) + n * #H.edgeFinset`. -/
theorem card_cliqueFinset_three_sdiff_completeEquipartiteGraph_ge {n : ℕ}
    (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj]
    (hle : H ≤ completeEquipartiteGraph 3 n) :
    n ^ 3 ≤ #((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) + n * #H.edgeFinset := by
  have hsum := card_cliqueFinset_three_sdiff_add_badTriples n H
  have hunion :
      #(badTriples01 H ∪ badTriples12 H ∪ badTriples02 H) ≤ n * #H.edgeFinset := by
    calc
      #(badTriples01 H ∪ badTriples12 H ∪ badTriples02 H)
        ≤ #(badTriples01 H ∪ badTriples12 H) + #(badTriples02 H) := Finset.card_union_le _ _
      _ ≤ #(badTriples01 H) + #(badTriples12 H) + #(badTriples02 H) :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = n * (#(partEdges01 H) + #(partEdges12 H) + #(partEdges02 H)) := by
          rw [card_badTriples01, card_badTriples12, card_badTriples02]; ring
      _ = n * #H.edgeFinset := by rw [card_partEdges_sum_eq_card_edgeFinset hle]
  omega

/-- When no triangle `(0, a), (1, b), (2, c)` of `completeEquipartiteGraph 3 n` contains two edges
of `H ≤ completeEquipartiteGraph 3 n`, each edge of `H` destroys a disjoint set of `n` triangles:
`#((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) + n * #H.edgeFinset = n ^ 3`. -/
theorem card_cliqueFinset_three_sdiff_completeEquipartiteGraph_eq {n : ℕ}
    (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj]
    (hle : H ≤ completeEquipartiteGraph 3 n)
    (hdisj : ∀ a b c : Fin n,
      ¬ (H.Adj (0, a) (1, b) ∧ H.Adj (1, b) (2, c)) ∧
        ¬ (H.Adj (1, b) (2, c) ∧ H.Adj (0, a) (2, c)) ∧
        ¬ (H.Adj (0, a) (1, b) ∧ H.Adj (0, a) (2, c))) :
    #((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) + n * #H.edgeFinset = n ^ 3 := by
  have hd01_12 : Disjoint (badTriples01 H) (badTriples12 H) :=
    Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 ↦ by
      rw [badTriples01, Finset.mem_filter] at h1
      rw [badTriples12, Finset.mem_filter] at h2
      exact (hdisj a b c).1 ⟨h1.2, h2.2⟩
  have hd12_02 : Disjoint (badTriples12 H) (badTriples02 H) :=
    Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 ↦ by
      rw [badTriples12, Finset.mem_filter] at h1
      rw [badTriples02, Finset.mem_filter] at h2
      exact (hdisj a b c).2.1 ⟨h1.2, h2.2⟩
  have hd01_02 : Disjoint (badTriples01 H) (badTriples02 H) :=
    Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 ↦ by
      rw [badTriples01, Finset.mem_filter] at h1
      rw [badTriples02, Finset.mem_filter] at h2
      exact (hdisj a b c).2.2 ⟨h1.2, h2.2⟩
  have hunion :
      #(badTriples01 H ∪ badTriples12 H ∪ badTriples02 H) = n * #H.edgeFinset := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd01_02, hd12_02⟩),
      Finset.card_union_of_disjoint hd01_12, card_badTriples01, card_badTriples12,
      card_badTriples02, ← card_partEdges_sum_eq_card_edgeFinset hle]
    ring
  rw [← hunion]
  exact card_cliqueFinset_three_sdiff_add_badTriples n H

private lemma twice_card_triangles_ge_of_sdiff_completeEquipartiteGraph {n d : ℕ}
    (H : SimpleGraph (Fin 3 × Fin n)) [DecidableRel H.Adj]
    (hle : H ≤ completeEquipartiteGraph 3 n) (hdeg : ∀ v : Fin 3 × Fin n, H.degree v ≤ d) :
    2 * n ^ 3 ≤ 2 * #((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) + 3 * n ^ 2 * d := by
  have htwice_edges : 2 * #H.edgeFinset ≤ 3 * n * d := by
    calc
      2 * #H.edgeFinset = ∑ v : Fin 3 × Fin n, H.degree v :=
        H.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _v : Fin 3 × Fin n, d := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = 3 * n * d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]
  have hge := card_cliqueFinset_three_sdiff_completeEquipartiteGraph_ge H hle
  calc
    2 * n ^ 3 ≤ 2 * (#((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) + n * #H.edgeFinset) :=
      Nat.mul_le_mul_left 2 hge
    _ = 2 * #((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) + n * (2 * #H.edgeFinset) := by
      ring
    _ ≤ 2 * #((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) + n * (3 * n * d) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left n htwice_edges) _
    _ = 2 * #((completeEquipartiteGraph 3 n \ H).cliqueFinset 3) + 3 * n ^ 2 * d := by ring

private lemma card_cliqueFinset_three_ge_of_le_completeEquipartiteGraph {n t : ℕ}
    (G : SimpleGraph (Fin 3 × Fin n)) [DecidableRel G.Adj]
    (hle : G ≤ completeEquipartiteGraph 3 n) (hdeg : n + t ≤ G.minDegree) :
    ((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2 ≤ (#(G.cliqueFinset 3) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hKH_eq : completeEquipartiteGraph 3 n \ (completeEquipartiteGraph 3 n \ G) = G := by
      ext u v
      simp only [sdiff_adj]
      exact ⟨fun ⟨hK, hnH⟩ ↦ by_contra fun hnG ↦ hnH ⟨hK, hnG⟩,
        fun hG ↦ ⟨hle hG, fun ⟨_, hnG⟩ ↦ hnG hG⟩⟩
    have hclique_eq :
        #((completeEquipartiteGraph 3 n \ (completeEquipartiteGraph 3 n \ G)).cliqueFinset 3) =
          #(G.cliqueFinset 3) := by
      congr 1; ext s; simp only [mem_cliqueFinset_iff, hKH_eq]
    have hdeg_G : ∀ v : Fin 3 × Fin n,
        G.degree v + (completeEquipartiteGraph 3 n \ G).degree v = 2 * n := fun v ↦ by
      have hdeg_sdiff :
          (completeEquipartiteGraph 3 n \ (completeEquipartiteGraph 3 n \ G)).degree v =
            G.degree v := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        congr 1; ext w; simp only [mem_neighborFinset, hKH_eq]
      rw [← hdeg_sdiff]
      exact degree_sdiff_add_degree_completeEquipartiteGraph sdiff_le v
    have v₀ : Fin 3 × Fin n := (0, ⟨0, hn⟩)
    have ht_le_n : t ≤ n := by
      have hv₀ := hdeg_G v₀
      have hm₀ := hdeg.trans (G.minDegree_le_degree v₀)
      omega
    have hH_deg : ∀ v : Fin 3 × Fin n,
        (completeEquipartiteGraph 3 n \ G).degree v ≤ n - t := fun v ↦ by
      have hv := hdeg_G v
      have hm := hdeg.trans (G.minDegree_le_degree v)
      omega
    have htri_nat : 2 * n ^ 3 ≤ 2 * #(G.cliqueFinset 3) + 3 * n ^ 2 * (n - t) := by
      have h := twice_card_triangles_ge_of_sdiff_completeEquipartiteGraph
        (completeEquipartiteGraph 3 n \ G) sdiff_le hH_deg
      rwa [hclique_eq] at h
    have htri_real :
        (2 : ℝ) * (n : ℝ) ^ 3 ≤
          2 * (#(G.cliqueFinset 3) : ℝ) + 3 * (n : ℝ) ^ 2 * ((n - t : ℕ) : ℝ) := by
      exact_mod_cast htri_nat
    rw [Nat.cast_sub ht_le_n] at htri_real
    linarith

/-- Lower bound on the extremal triangle function $f(n, t)$: for `1 ≤ t` and `t ≤ n`,
`((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2 ≤ (minTrianglesBalancedTripartite n t : ℝ)`. -/
theorem minTrianglesBalancedTripartite_ge {n t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ n) :
    ((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2 ≤ (minTrianglesBalancedTripartite n t : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (ht₁.trans ht₂)
  have hne : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
  have hreg : (completeEquipartiteGraph 3 n).IsRegularOfDegree (2 * n) :=
    fun v ↦ by simpa using degree_completeEquipartiteGraph v
  have hK_deg : n + t ≤ (completeEquipartiteGraph 3 n).minDegree := by
    rw [hreg.minDegree_eq]; omega
  obtain ⟨G, instG, hle, hdeg, hm⟩ := Nat.sInf_mem
    (⟨_, completeEquipartiteGraph 3 n, inferInstance, le_rfl, hK_deg, rfl⟩ :
      {m : ℕ | ∃ (G : SimpleGraph (Fin 3 × Fin n)) (_ : DecidableRel G.Adj),
        G ≤ completeEquipartiteGraph 3 n ∧
          n + t ≤ G.minDegree ∧ #(G.cliqueFinset 3) = m}.Nonempty)
  rw [minTrianglesBalancedTripartite_def, ← hm]
  exact card_cliqueFinset_three_ge_of_le_completeEquipartiteGraph G hle hdeg

/-- Every `n`-balanced tripartite graph `G` of minimum degree `n + t ≤ G.minDegree` contains at
least `n ^ 2 * (3 * t - n) / 2` triangles. -/
theorem card_cliqueFinset_three_ge_of_isBalancedTripartite
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n t : ℕ} (hG : IsBalancedTripartite G n) (hdeg : n + t ≤ G.minDegree) :
    ((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2 ≤ (#(G.cliqueFinset 3) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.eq_zero_or_pos t with rfl | ht₁
    · have hnonneg : (0 : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) := Nat.cast_nonneg _
      have hpow : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      linarith
    · obtain ⟨P, hP⟩ := isBalancedTripartite_iff.mp hG
      have ht₂ : t ≤ n := by
        have hmin := hP.minDegree_le
        omega
      exact (minTrianglesBalancedTripartite_ge ht₁ ht₂).trans
        (Nat.cast_le.mpr (minTrianglesBalancedTripartite_le_of_isBalancedTripartite G hG hdeg))

end ComplementAndLowerBound

/-! ### 2. Extremal Cyclic Half-Bipartite Shift Construction for Even $n$ and $t \ge n / 2$ -/

section ExtremalConstruction

/-- Tripartite complement graph $H \le K_3(n)$ for even `n` and `n / 2 ≤ t ≤ n`, formed by joining
each vertex `(i, b)` in the upper half `n / 2 ≤ b` of part `i` to the `n - t` cyclically shifted
vertices `((i + 1) % 3, a)` in the lower half `a < n / 2` of part `i + 1`. -/
def halfBipartiteShiftComplement (n t : ℕ) : SimpleGraph (Fin 3 × Fin n) :=
  SimpleGraph.fromRel fun u v ↦
    v.1.val = (u.1.val + 1) % 3 ∧ n / 2 ≤ u.2.val ∧ v.2.val < n / 2 ∧
      (if u.2.val - n / 2 ≤ v.2.val then v.2.val - (u.2.val - n / 2)
        else v.2.val + n / 2 - (u.2.val - n / 2)) < n - t

theorem halfBipartiteShiftComplement_def (n t : ℕ) :
    halfBipartiteShiftComplement n t =
      SimpleGraph.fromRel fun u v ↦
        v.1.val = (u.1.val + 1) % 3 ∧ n / 2 ≤ u.2.val ∧ v.2.val < n / 2 ∧
          (if u.2.val - n / 2 ≤ v.2.val then v.2.val - (u.2.val - n / 2)
            else v.2.val + n / 2 - (u.2.val - n / 2)) < n - t := rfl

/-- Decidability of adjacency in `halfBipartiteShiftComplement`. -/
instance instDecidableRelHalfBipartiteShiftComplementAdj (n t : ℕ) :
    DecidableRel (halfBipartiteShiftComplement n t).Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun u v : Fin 3 × Fin n ↦
    v.1.val = (u.1.val + 1) % 3 ∧ n / 2 ≤ u.2.val ∧ v.2.val < n / 2 ∧
      (if u.2.val - n / 2 ≤ v.2.val then v.2.val - (u.2.val - n / 2)
        else v.2.val + n / 2 - (u.2.val - n / 2)) < n - t).Adj

@[simp, grind =] theorem halfBipartiteShiftComplement_adj {n t : ℕ} {u v : Fin 3 × Fin n} :
    (halfBipartiteShiftComplement n t).Adj u v ↔
      (v.1.val = (u.1.val + 1) % 3 ∧ n / 2 ≤ u.2.val ∧ v.2.val < n / 2 ∧
        (if u.2.val - n / 2 ≤ v.2.val then v.2.val - (u.2.val - n / 2)
          else v.2.val + n / 2 - (u.2.val - n / 2)) < n - t) ∨
      (u.1.val = (v.1.val + 1) % 3 ∧ n / 2 ≤ v.2.val ∧ u.2.val < n / 2 ∧
        (if v.2.val - n / 2 ≤ u.2.val then u.2.val - (v.2.val - n / 2)
          else u.2.val + n / 2 - (v.2.val - n / 2)) < n - t) := by
  rw [halfBipartiteShiftComplement_def, SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨_, hge, hlt, _⟩ | ⟨_, hge, hlt, _⟩ <;> omega

/-- `halfBipartiteShiftComplement n t` is a spanning subgraph of
`completeEquipartiteGraph 3 n`. -/
theorem halfBipartiteShiftComplement_le_completeEquipartiteGraph (n t : ℕ) :
    halfBipartiteShiftComplement n t ≤ completeEquipartiteGraph 3 n := by
  intro u v hadj
  rw [halfBipartiteShiftComplement_adj] at hadj
  rw [completeEquipartiteGraph_adj]
  intro hfst
  have hu := u.1.isLt
  have hv := v.1.isLt
  have hval : u.1.val = v.1.val := congrArg Fin.val hfst
  rcases hadj with ⟨hmod, -⟩ | ⟨hmod, -⟩ <;> omega

/-- For `t ≤ n`, `Even n`, and `n / 2 ≤ t`, every vertex in `halfBipartiteShiftComplement n t` has
degree `n - t`. -/
theorem isRegularOfDegree_halfBipartiteShiftComplement {n t : ℕ}
    (ht₂ : t ≤ n) (hn : Even n) (ht_half : n / 2 ≤ t) :
    (halfBipartiteShiftComplement n t).IsRegularOfDegree (n - t) := by
  intro ⟨i, x⟩
  obtain ⟨m, hm_eq⟩ := hn
  have hm_div : n / 2 = m := by omega
  have hx_lt : x.val < 2 * m := by have := x.isLt; omega
  have hm_pos : 0 < m := by omega
  have hk_le : n - t ≤ m := by omega
  have hi_lt : i.val < 3 := i.isLt
  rw [← (halfBipartiteShiftComplement n t).card_neighborFinset_eq_degree (i, x)]
  by_cases hx_half : m ≤ x.val
  · let jNext : Fin 3 := ⟨(i.val + 1) % 3, by omega⟩
    let b' : ℕ := x.val - m
    let fwd : Fin (n - t) → Fin 3 × Fin n := fun d ↦
      (jNext, ⟨if b' + d.val < m then b' + d.val else b' + d.val - m, by split_ifs <;> omega⟩)
    refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (n - t))))
      (fun d _ ↦ fwd d) ?_ ?_ ?_).symm.trans (by simp)
    · intro d _
      have hd_lt : d.val < n - t := d.isLt
      rw [mem_neighborFinset, halfBipartiteShiftComplement_adj]
      dsimp only [fwd, jNext, b']
      refine Or.inl ⟨rfl, by omega, ?_, ?_⟩
      · rw [hm_div]; split_ifs <;> omega
      · rw [hm_div]; split_ifs <;> omega
    · intro d₁ _ d₂ _ heq
      have hd₁ : d₁.val < n - t := d₁.isLt
      have hd₂ : d₂.val < n - t := d₂.isLt
      have h2 : (fwd d₁).2.val = (fwd d₂).2.val := congrArg (fun p ↦ p.2.val) heq
      dsimp only [fwd] at h2
      exact Fin.ext (by split_ifs at h2 <;> omega)
    · intro ⟨j, y⟩ hjy
      have hj_lt : j.val < 3 := j.isLt
      rw [mem_neighborFinset, halfBipartiteShiftComplement_adj] at hjy
      dsimp only at hjy
      rcases hjy with ⟨hj_mod, _, hy_lt, hdist⟩ | ⟨_, _, hx_lt_half, _⟩
      · rw [hm_div] at hy_lt hdist
        refine ⟨⟨if x.val - m ≤ y.val then y.val - (x.val - m)
            else y.val + m - (x.val - m), hdist⟩, Finset.mem_univ _, ?_⟩
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only [fwd, jNext]; omega
        · dsimp only [fwd, b']
          split_ifs <;> omega
      · omega
  · let jPrev : Fin 3 := ⟨(i.val + 2) % 3, by omega⟩
    let bwd : Fin (n - t) → Fin 3 × Fin n := fun d ↦
      (jPrev, ⟨if d.val ≤ x.val then m + (x.val - d.val) else m + (x.val + m - d.val),
        by split_ifs <;> omega⟩)
    refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (n - t))))
      (fun d _ ↦ bwd d) ?_ ?_ ?_).symm.trans (by simp)
    · intro d _
      have hd_lt : d.val < n - t := d.isLt
      rw [mem_neighborFinset, halfBipartiteShiftComplement_adj]
      dsimp only [bwd, jPrev]
      refine Or.inr ⟨by omega, ?_, by omega, ?_⟩
      · rw [hm_div]; split_ifs <;> omega
      · rw [hm_div]; split_ifs <;> omega
    · intro d₁ _ d₂ _ heq
      have hd₁ : d₁.val < n - t := d₁.isLt
      have hd₂ : d₂.val < n - t := d₂.isLt
      have h2 : (bwd d₁).2.val = (bwd d₂).2.val := congrArg (fun p ↦ p.2.val) heq
      dsimp only [bwd] at h2
      exact Fin.ext (by split_ifs at h2 <;> omega)
    · intro ⟨j, y⟩ hjy
      have hj_lt : j.val < 3 := j.isLt
      have hy_lt_n : y.val < 2 * m := by have := y.isLt; omega
      rw [mem_neighborFinset, halfBipartiteShiftComplement_adj] at hjy
      dsimp only at hjy
      rcases hjy with ⟨_, hx_ge_half, _, _⟩ | ⟨hi_mod, hy_ge_half, _, hdist⟩
      · omega
      · rw [hm_div] at hy_ge_half hdist
        refine ⟨⟨if y.val - m ≤ x.val then x.val - (y.val - m)
            else x.val + m - (y.val - m), hdist⟩, Finset.mem_univ _, ?_⟩
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only [bwd, jPrev]; omega
        · dsimp only [bwd]
          split_ifs <;> omega

/-- Twice the number of edges of `halfBipartiteShiftComplement n t` equals `3 * n * (n - t)` when
`t ≤ n`, `Even n`, and `n / 2 ≤ t`, hence `#(halfBipartiteShiftComplement n t).edgeFinset =
3 * (n / 2) * (n - t)`. -/
theorem card_edgeFinset_halfBipartiteShiftComplement {n t : ℕ}
    (ht₂ : t ≤ n) (hn : Even n) (ht_half : n / 2 ≤ t) :
    #(halfBipartiteShiftComplement n t).edgeFinset = 3 * (n / 2) * (n - t) := by
  have hreg := isRegularOfDegree_halfBipartiteShiftComplement ht₂ hn ht_half
  have htwice := (halfBipartiteShiftComplement n t).sum_degrees_eq_twice_card_edges
  have hsum : (∑ v : Fin 3 × Fin n, (halfBipartiteShiftComplement n t).degree v) =
      3 * n * (n - t) := by
    simp_rw [hreg.degree_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul]
  obtain ⟨m, rfl⟩ := hn
  have hm_div : (m + m) / 2 = m := by omega
  rw [hsum] at htwice
  rw [hm_div]
  have hlin : 3 * (m + m) * (m + m - t) = 2 * (3 * m * (m + m - t)) := by ring
  omega

/-- Extremal `(n + t)`-regular balanced tripartite graph
`completeEquipartiteGraph 3 n \ halfBipartiteShiftComplement n t` achieving
`n ^ 2 * (3 * t - n) / 2` triangles for even `n` and `n / 2 ≤ t ≤ n`. -/
def extremalBalancedTripartiteGraph (n t : ℕ) : SimpleGraph (Fin 3 × Fin n) :=
  completeEquipartiteGraph 3 n \ halfBipartiteShiftComplement n t

theorem extremalBalancedTripartiteGraph_def (n t : ℕ) :
    extremalBalancedTripartiteGraph n t =
      completeEquipartiteGraph 3 n \ halfBipartiteShiftComplement n t := rfl

/-- Decidability of adjacency in `extremalBalancedTripartiteGraph`. -/
instance instDecidableRelExtremalBalancedTripartiteGraphAdj (n t : ℕ) :
    DecidableRel (extremalBalancedTripartiteGraph n t).Adj :=
  inferInstanceAs
    (DecidableRel (completeEquipartiteGraph 3 n \ halfBipartiteShiftComplement n t).Adj)

@[simp, grind =] theorem extremalBalancedTripartiteGraph_adj {n t : ℕ} {u v : Fin 3 × Fin n} :
    (extremalBalancedTripartiteGraph n t).Adj u v ↔
      u.1 ≠ v.1 ∧ ¬ (halfBipartiteShiftComplement n t).Adj u v := by
  rw [extremalBalancedTripartiteGraph_def, sdiff_adj, completeEquipartiteGraph_adj]

/-- `extremalBalancedTripartiteGraph n t` is a spanning subgraph of
`completeEquipartiteGraph 3 n`. -/
theorem extremalBalancedTripartiteGraph_le_completeEquipartiteGraph (n t : ℕ) :
    extremalBalancedTripartiteGraph n t ≤ completeEquipartiteGraph 3 n := by
  rw [extremalBalancedTripartiteGraph_def]
  exact sdiff_le

/-- `extremalBalancedTripartiteGraph n t` is an `n`-balanced tripartite graph. -/
theorem isBalancedTripartite_extremalBalancedTripartiteGraph (n t : ℕ) :
    IsBalancedTripartite (extremalBalancedTripartiteGraph n t) n :=
  isBalancedTripartite_of_le_completeEquipartiteGraph_three
    (extremalBalancedTripartiteGraph_le_completeEquipartiteGraph n t)

/-- For `t ≤ n`, `Even n`, and `n / 2 ≤ t`, `extremalBalancedTripartiteGraph n t` is regular of
degree `n + t`. -/
theorem isRegularOfDegree_extremalBalancedTripartiteGraph {n t : ℕ}
    (ht₂ : t ≤ n) (hn : Even n) (ht_half : n / 2 ≤ t) :
    (extremalBalancedTripartiteGraph n t).IsRegularOfDegree (n + t) := by
  intro v
  have hsum :
      (extremalBalancedTripartiteGraph n t).degree v +
        (halfBipartiteShiftComplement n t).degree v = 2 * n :=
    degree_sdiff_add_degree_completeEquipartiteGraph
      (halfBipartiteShiftComplement_le_completeEquipartiteGraph n t) v
  have hH := isRegularOfDegree_halfBipartiteShiftComplement ht₂ hn ht_half v
  omega

/-- For `1 ≤ t`, `t ≤ n`, `Even n`, and `n / 2 ≤ t`, the minimum degree of
`extremalBalancedTripartiteGraph n t` equals `n + t`. -/
theorem minDegree_extremalBalancedTripartiteGraph {n t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ n) (hn : Even n) (ht_half : n / 2 ≤ t) :
    (extremalBalancedTripartiteGraph n t).minDegree = n + t := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (ht₁.trans ht₂)
  have hne : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn_pos⟩)⟩
  exact (isRegularOfDegree_extremalBalancedTripartiteGraph ht₂ hn ht_half).minDegree_eq

private lemma no_two_edges_in_triangle_halfBipartiteShiftComplement (n t : ℕ) (a b c : Fin n) :
    ¬ ((halfBipartiteShiftComplement n t).Adj (0, a) (1, b) ∧
        (halfBipartiteShiftComplement n t).Adj (1, b) (2, c)) ∧
      ¬ ((halfBipartiteShiftComplement n t).Adj (1, b) (2, c) ∧
        (halfBipartiteShiftComplement n t).Adj (0, a) (2, c)) ∧
      ¬ ((halfBipartiteShiftComplement n t).Adj (0, a) (1, b) ∧
        (halfBipartiteShiftComplement n t).Adj (0, a) (2, c)) := by
  have h01 : (halfBipartiteShiftComplement n t).Adj (0, a) (1, b) →
      n / 2 ≤ a.val ∧ b.val < n / 2 := by
    rw [halfBipartiteShiftComplement_adj]
    rintro (⟨_, ha, hb, _⟩ | ⟨hmod, _⟩)
    · exact ⟨ha, hb⟩
    · change (0 : ℕ) = (1 + 1) % 3 at hmod; omega
  have h12 : (halfBipartiteShiftComplement n t).Adj (1, b) (2, c) →
      n / 2 ≤ b.val ∧ c.val < n / 2 := by
    rw [halfBipartiteShiftComplement_adj]
    rintro (⟨_, hb, hc, _⟩ | ⟨hmod, _⟩)
    · exact ⟨hb, hc⟩
    · change (1 : ℕ) = (2 + 1) % 3 at hmod; omega
  have h02 : (halfBipartiteShiftComplement n t).Adj (0, a) (2, c) →
      n / 2 ≤ c.val ∧ a.val < n / 2 := by
    rw [halfBipartiteShiftComplement_adj]
    rintro (⟨hmod, _⟩ | ⟨_, hc, ha, _⟩)
    · change (2 : ℕ) = (0 + 1) % 3 at hmod; omega
    · exact ⟨hc, ha⟩
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have := h01 h₁; have := h12 h₂; omega
  · have := h12 h₁; have := h02 h₂; omega
  · have := h01 h₁; have := h02 h₂; omega

/-- Exact natural-number triangle count of `extremalBalancedTripartiteGraph n t` for `t ≤ n`,
`Even n`, and `n / 2 ≤ t`:
`#((extremalBalancedTripartiteGraph n t).cliqueFinset 3) = n ^ 2 * (3 * t - n) / 2`. -/
theorem card_cliqueFinset_three_extremalBalancedTripartiteGraph {n t : ℕ}
    (ht₂ : t ≤ n) (hn : Even n) (ht_half : n / 2 ≤ t) :
    #((extremalBalancedTripartiteGraph n t).cliqueFinset 3) = n ^ 2 * (3 * t - n) / 2 := by
  have hadd :
      #((extremalBalancedTripartiteGraph n t).cliqueFinset 3) +
        n * #(halfBipartiteShiftComplement n t).edgeFinset = n ^ 3 :=
    card_cliqueFinset_three_sdiff_completeEquipartiteGraph_eq
      (halfBipartiteShiftComplement n t)
      (halfBipartiteShiftComplement_le_completeEquipartiteGraph n t)
      (no_two_edges_in_triangle_halfBipartiteShiftComplement n t)
  rw [card_edgeFinset_halfBipartiteShiftComplement ht₂ hn ht_half] at hadd
  obtain ⟨m, rfl⟩ := hn
  have hm_div : (m + m) / 2 = m := by omega
  rw [hm_div] at hadd ht_half
  have htwice :
      2 * #((extremalBalancedTripartiteGraph (m + m) t).cliqueFinset 3) =
        (m + m) ^ 2 * (3 * t - (m + m)) := by
    have hpoly :
        (m + m) ^ 2 * (3 * t - (m + m)) + 2 * ((m + m) * (3 * m * (m + m - t))) =
          2 * (m + m) ^ 3 := by
      have hsub1 : 3 * t - (m + m) + 3 * (m + m - t) = 2 * (m + m) := by omega
      calc
        (m + m) ^ 2 * (3 * t - (m + m)) + 2 * ((m + m) * (3 * m * (m + m - t)))
          = (m + m) ^ 2 * (3 * t - (m + m) + 3 * (m + m - t)) := by ring
        _ = (m + m) ^ 2 * (2 * (m + m)) := by rw [hsub1]
        _ = 2 * (m + m) ^ 3 := by ring
    omega
  rw [← htwice, Nat.mul_div_right _ Nat.zero_lt_two]

private lemma cast_even_formula_eq_real {n t : ℕ} (hn : Even n) (ht_half : n / 2 ≤ t) :
    ((n ^ 2 * (3 * t - n) / 2 : ℕ) : ℝ) = ((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2 := by
  obtain ⟨m, rfl⟩ := hn
  have hn_le_3t : m + m ≤ 3 * t := by omega
  have hmul : (m + m) ^ 2 * (3 * t - (m + m)) = 2 * (2 * m ^ 2 * (3 * t - (m + m))) := by ring
  rw [hmul, Nat.mul_div_right _ Nat.zero_lt_two]
  push_cast [Nat.cast_sub hn_le_3t]
  ring

/-- Exact real-valued triangle count of `extremalBalancedTripartiteGraph n t` for `t ≤ n`,
`Even n`, and `n / 2 ≤ t`:
`(#((extremalBalancedTripartiteGraph n t).cliqueFinset 3) : ℝ) =
((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2`. -/
theorem card_cliqueFinset_three_extremalBalancedTripartiteGraph_real {n t : ℕ}
    (ht₂ : t ≤ n) (hn : Even n) (ht_half : n / 2 ≤ t) :
    (#((extremalBalancedTripartiteGraph n t).cliqueFinset 3) : ℝ) =
      ((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2 := by
  rw [card_cliqueFinset_three_extremalBalancedTripartiteGraph ht₂ hn ht_half]
  exact cast_even_formula_eq_real hn ht_half

/-- Exact natural-number evaluation of the extremal triangle function $f(n, t)$ when `1 ≤ t ≤ n`,
`Even n`, and `n / 2 ≤ t`:
`minTrianglesBalancedTripartite n t = n ^ 2 * (3 * t - n) / 2`. -/
theorem minTrianglesBalancedTripartite_eq_nat_of_even {n t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ n) (hn : Even n) (ht_half : n / 2 ≤ t) :
    minTrianglesBalancedTripartite n t = n ^ 2 * (3 * t - n) / 2 := by
  apply le_antisymm
  · have hdeg : n + t ≤ (extremalBalancedTripartiteGraph n t).minDegree :=
      (minDegree_extremalBalancedTripartiteGraph ht₁ ht₂ hn ht_half).symm.le
    exact (minTrianglesBalancedTripartite_le_of_isBalancedTripartite
      (extremalBalancedTripartiteGraph n t)
      (isBalancedTripartite_extremalBalancedTripartiteGraph n t) hdeg).trans_eq
      (card_cliqueFinset_three_extremalBalancedTripartiteGraph ht₂ hn ht_half)
  · have hge := minTrianglesBalancedTripartite_ge ht₁ ht₂
    rw [← cast_even_formula_eq_real hn ht_half] at hge
    exact Nat.cast_le.mp hge

/-- Exact real-valued evaluation of the extremal triangle function $f(n, t)$ when `1 ≤ t ≤ n`,
`Even n`, and `(n : ℝ) / 2 ≤ (t : ℝ)`:
`(minTrianglesBalancedTripartite n t : ℝ) = ((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2`. -/
theorem minTrianglesBalancedTripartite_eq_of_even {n t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ n) (hn : Even n) (ht_half : (n : ℝ) / 2 ≤ (t : ℝ)) :
    (minTrianglesBalancedTripartite n t : ℝ) =
      ((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2 := by
  have ht_half_nat : n / 2 ≤ t := by
    obtain ⟨m, rfl⟩ := hn
    have hm_div : (m + m) / 2 = m := by omega
    rw [hm_div]
    have hm_real : (m : ℝ) ≤ (t : ℝ) := by push_cast at ht_half; linarith
    exact Nat.cast_le.mp hm_real
  rw [minTrianglesBalancedTripartite_eq_nat_of_even ht₁ ht₂ hn ht_half_nat]
  exact cast_even_formula_eq_real hn ht_half_nat

/-- Combined supersaturation lower bound and even-`n` equality for $f(n, t)$: for `1 ≤ t ≤ n`,
`((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2 ≤ (minTrianglesBalancedTripartite n t : ℝ)`, with
equality whenever `Even n` and `(n : ℝ) / 2 ≤ (t : ℝ)`. -/
theorem minTrianglesBalancedTripartite_ge_and_eq_of_even {n t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ n) :
    ((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2 ≤
        (minTrianglesBalancedTripartite n t : ℝ) ∧
      (Even n → (n : ℝ) / 2 ≤ (t : ℝ) →
        (minTrianglesBalancedTripartite n t : ℝ) =
          ((n : ℝ) ^ 2 * (3 * (t : ℝ) - (n : ℝ))) / 2) :=
  ⟨minTrianglesBalancedTripartite_ge ht₁ ht₂,
    fun hn ht_half ↦ minTrianglesBalancedTripartite_eq_of_even ht₁ ht₂ hn ht_half⟩

end ExtremalConstruction

/-! ### 3. Concrete Non-Vacuity and Strict-Improvement Benchmarks -/

section Benchmarks

/-- Concrete evaluation at `(n, t) = (4, 2)`: the minimum number of triangles in a `4`-balanced
tripartite graph of minimum degree at least `6` is `16`, achieved by the `6`-regular graph
`extremalBalancedTripartiteGraph 4 2`. -/
theorem minTrianglesBalancedTripartite_four_two :
    minTrianglesBalancedTripartite 4 2 = 16 := by
  rw [minTrianglesBalancedTripartite_eq_nat_of_even (by decide) (by decide) ⟨2, rfl⟩ (by decide)]
  decide

/-- Concrete evaluation at `(n, t) = (4, 3)`: the minimum number of triangles in a `4`-balanced
tripartite graph of minimum degree at least `7` is `40`, achieved by the `7`-regular graph
`extremalBalancedTripartiteGraph 4 3`. -/
theorem minTrianglesBalancedTripartite_four_three :
    minTrianglesBalancedTripartite 4 3 = 40 := by
  rw [minTrianglesBalancedTripartite_eq_nat_of_even (by decide) (by decide) ⟨2, rfl⟩ (by decide)]
  decide

/-- At `(n, t) = (4, 3)` (`t = 3 > (√3 - 1) / 2 * 4`), the quadratic-linear supersaturation bound
`minTrianglesBalancedTripartite 4 3 = 40` strictly exceeds the Bollobás–Erdős–Szemerédi cubic
lower bound `3 ^ 3 = 27`. -/
theorem pow_three_lt_minTrianglesBalancedTripartite_four_three :
    3 ^ 3 < minTrianglesBalancedTripartite 4 3 := by
  rw [minTrianglesBalancedTripartite_four_three]
  decide

end Benchmarks

end Papers.arxiv_2411_19773
