module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Márton Marits, "Cover numbers by certain graph families", arXiv:2412.08980v1 (2024-12-12),
   https://arxiv.org/abs/2412.08980v1. Original paper copyright (c) 2024 Márton Marits, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.EdgeCover
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Unipolar

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Unipolar Edge Covering Numbers of Hypercube Graphs

This module formalizes the unipolar edge covering number of the $d$-dimensional binary hypercube
graph $Q_d = \mathrm{hypercubeGraph}\ d$:

1. **Coordinate-matching subgraphs**: `Papers.arxiv_2412_08980.hypercubeCoordSubgraph d i` (the
   perfect matching of $Q_d$ consisting of edges along coordinate $i$), showing that each is a
   cluster graph and hence unipolar, and that their supremum equals `hypercubeGraph d`, yielding
   `edgeCoveringNumber SimpleGraph.IsUnipolar ≤ d`.
2. **Unipolar subgraph edge bound in $Q_d$**: every unipolar spanning subgraph $H \le Q_d$
   ($d \ge 1$) has at most $2^{d - 1} + 2(d - 1)$ edges.
3. **Exact unipolar covering number for $d \ge 8$**: combining the edge bound with
   $|E(Q_d)| = d \cdot 2^{d - 1}$ and the exponential-vs-quadratic bound
   $2(d - 1)^2 < 2^{d - 1}$ ($d \ge 8$) proves that `hypercubeGraph d` is bipartite with
   unipolar edge covering number equal to `d`, gives the existential `Fin n` statement matching
   `thm:uniplarge`, and verifies the threshold `d = 8`.

## Main declarations

- `Papers.arxiv_2412_08980.hypercubeCoordSubgraph`,
  `Papers.arxiv_2412_08980.hypercubeCoordSubgraph_def`,
  `Papers.arxiv_2412_08980.hypercubeCoordSubgraph_adj`,
  `Papers.arxiv_2412_08980.hypercubeCoordSubgraph_le`,
  `Papers.arxiv_2412_08980.isClusterGraph_hypercubeCoordSubgraph`,
  `Papers.arxiv_2412_08980.isUnipolar_hypercubeCoordSubgraph`,
  `Papers.arxiv_2412_08980.iSup_hypercubeCoordSubgraph_eq`,
  `Papers.arxiv_2412_08980.isEdgeCovering_isUnipolar_hypercubeGraph`,
  `Papers.arxiv_2412_08980.edgeCoveringNumber_isUnipolar_hypercubeGraph_le`.
- `Papers.arxiv_2412_08980.card_edgeFinset_le_of_isUnipolar_le_hypercube`.
- `Papers.arxiv_2412_08980.two_mul_sq_lt_two_pow`,
  `Papers.arxiv_2412_08980.edgeCoveringNumber_isUnipolar_hypercubeGraph`,
  `Papers.arxiv_2412_08980.exists_isBipartite_edgeCoveringNumber_isUnipolar_eq`,
  `Papers.arxiv_2412_08980.edgeCoveringNumber_isUnipolar_hypercubeGraph_eight`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.08980v1`):
- Coordinate-matching unipolar covering and upper bound `≤ d` ↔ `ll. 232–235`.
- Unipolar subgraph edge bound `2 ^ (d - 1) + 2 * (d - 1)` ↔ `ll. 236–237`.
- Exponential lower bound and `edgeCoveringNumber SimpleGraph.IsUnipolar = d` for `d ≥ 8` ↔
  `ll. 172–174`, `ll. 238–243`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_08980

open Finset SimpleGraph

/-! ### 1. Coordinate-Matching Subgraphs of `Q_d` -/

section CoordSubgraph

/-- Updating coordinate `i` by Boolean negation is involutive on `Fin d → Bool`. -/
private lemma update_not_symm {d : ℕ} {i : Fin d} {x y : Fin d → Bool}
    (h : y = Function.update x i (!x i)) : x = Function.update y i (!y i) := by
  subst h
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

private lemma update_not_ne {d : ℕ} {i : Fin d} (x : Fin d → Bool) :
    x ≠ Function.update x i (!x i) := fun h ↦
  Bool.not_ne_self (x i) (by simpa using congrFun h.symm i)

/-- The coordinate-matching subgraph of `hypercubeGraph d` along coordinate `i : Fin d`, joining
two bitstrings if and only if one is obtained from the other by negating coordinate `i`. -/
def hypercubeCoordSubgraph (d : ℕ) (i : Fin d) : SimpleGraph (Fin d → Bool) where
  Adj x y := y = Function.update x i (!x i)
  symm := ⟨fun _ _ h ↦ by
    subst h
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]⟩
  loopless := ⟨fun x h ↦ Bool.not_ne_self (x i) (by simpa using congrFun h.symm i)⟩

/-- Definitional expansion of `hypercubeCoordSubgraph`. -/
lemma hypercubeCoordSubgraph_def (d : ℕ) (i : Fin d) :
    hypercubeCoordSubgraph d i =
      { Adj := fun x y ↦ y = Function.update x i (!x i)
        symm := ⟨fun _ _ h ↦ by
          subst h
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]⟩
        loopless := ⟨fun x h ↦ Bool.not_ne_self (x i) (by simpa using congrFun h.symm i)⟩ } := by
  rfl

/-- Adjacency characterization of `hypercubeCoordSubgraph`. -/
@[simp, grind =]
theorem hypercubeCoordSubgraph_adj {d : ℕ} {i : Fin d} {x y : Fin d → Bool} :
    (hypercubeCoordSubgraph d i).Adj x y ↔ y = Function.update x i (!x i) :=
  Iff.rfl

/-- Each coordinate-matching subgraph `hypercubeCoordSubgraph d i` is a spanning subgraph of
`hypercubeGraph d`. -/
theorem hypercubeCoordSubgraph_le (d : ℕ) (i : Fin d) :
    hypercubeCoordSubgraph d i ≤ hypercubeGraph d := fun _ _ h ↦
  hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, h⟩

/-- Each coordinate-matching subgraph `hypercubeCoordSubgraph d i` is a cluster graph. -/
theorem isClusterGraph_hypercubeCoordSubgraph (d : ℕ) (i : Fin d) :
    (hypercubeCoordSubgraph d i).IsClusterGraph := by
  rw [isClusterGraph_iff_adj_trans]
  intro a b c hab hbc
  left
  rw [hypercubeCoordSubgraph_adj] at hab hbc
  exact (update_not_symm hab).trans hbc.symm

/-- Each coordinate-matching subgraph `hypercubeCoordSubgraph d i` is unipolar. -/
theorem isUnipolar_hypercubeCoordSubgraph (d : ℕ) (i : Fin d) :
    (hypercubeCoordSubgraph d i).IsUnipolar :=
  (isClusterGraph_hypercubeCoordSubgraph d i).isUnipolar

/-- The coordinate-matching subgraphs `hypercubeCoordSubgraph d i` (`i : Fin d`) cover all edges
of `hypercubeGraph d`. -/
theorem iSup_hypercubeCoordSubgraph_eq (d : ℕ) :
    (⨆ i : Fin d, hypercubeCoordSubgraph d i) = hypercubeGraph d := by
  ext x y
  simp only [iSup_adj, hypercubeCoordSubgraph_adj, hypercubeGraph_adj_iff_exists_update_not]

/-- The `d`-dimensional hypercube graph `hypercubeGraph d` admits a `d`-edge covering by unipolar
subgraphs. -/
theorem isEdgeCovering_isUnipolar_hypercubeGraph (d : ℕ) :
    (hypercubeGraph d).IsEdgeCovering SimpleGraph.IsUnipolar d :=
  (isEdgeCovering_iff _ _ _).mpr
    ⟨hypercubeCoordSubgraph d, isUnipolar_hypercubeCoordSubgraph d,
      iSup_hypercubeCoordSubgraph_eq d⟩

/-- The unipolar edge covering number of `hypercubeGraph d` is at most `d`. -/
theorem edgeCoveringNumber_isUnipolar_hypercubeGraph_le (d : ℕ) :
    (hypercubeGraph d).edgeCoveringNumber SimpleGraph.IsUnipolar ≤ d :=
  (isEdgeCovering_isUnipolar_hypercubeGraph d).edgeCoveringNumber_le

end CoordSubgraph

/-! ### 2. Edge Bound for Unipolar Subgraphs of `Q_d` -/

section UnipolarEdgeBound

private lemma card_edgeFinset_le_half_card_of_isClusterGraph_of_cliqueFree_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hclust : G.IsClusterGraph) (hcf : G.CliqueFree 3) :
    2 * #G.edgeFinset ≤ Fintype.card V := by
  classical
  have hdeg : ∀ v : V, G.degree v ≤ 1 := by
    intro v
    by_contra hlt
    push Not at hlt
    rw [← card_neighborFinset_eq_degree] at hlt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
    rw [mem_neighborFinset] at hx hy
    rcases (isClusterGraph_iff_adj_trans.mp hclust) hx.symm hy with rfl | hadj
    · exact hxy rfl
    · exact hcf {v, x, y} (is3Clique_triple_iff.mpr ⟨hx, hy, hadj⟩)
  calc
    2 * #G.edgeFinset = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = Fintype.card V := by simp

private lemma card_incidenceFinset_le_of_le_hypercube {d : ℕ}
    {H : SimpleGraph (Fin d → Bool)} [DecidableRel H.Adj]
    (hle : H ≤ hypercubeGraph d) (a : Fin d → Bool) :
    #(H.incidenceFinset a) ≤ d := by
  calc
    #(H.incidenceFinset a) = H.degree a := H.card_incidenceFinset_eq_degree a
    _ ≤ (hypercubeGraph d).degree a := degree_le_of_le hle
    _ = d := degree_hypercubeGraph a

/-- Any unipolar spanning subgraph `H ≤ hypercubeGraph d` (`1 ≤ d`) has at most
`2 ^ (d - 1) + 2 * (d - 1)` edges. -/
theorem card_edgeFinset_le_of_isUnipolar_le_hypercube {d : ℕ} (hd : 1 ≤ d)
    {H : SimpleGraph (Fin d → Bool)} [DecidableRel H.Adj]
    (hle : H ≤ hypercubeGraph d) (hunip : H.IsUnipolar) :
    #H.edgeFinset ≤ 2 ^ (d - 1) + 2 * (d - 1) := by
  classical
  have hH_col : H.Colorable 2 := (isBipartite_hypercubeGraph d).mono_left hle
  have hH_cf : H.CliqueFree 3 := hH_col.cliqueFree (by decide : 2 < 3)
  obtain ⟨A, B, hAB⟩ := isUnipolar_iff.mp hunip
  let Af : Finset (Fin d → Bool) := A.toFinset
  let Bf : Finset (Fin d → Bool) := B.toFinset
  have hAf_coe : (Af : Set (Fin d → Bool)) = A := Set.coe_toFinset A
  have hBf_coe : (Bf : Set (Fin d → Bool)) = B := Set.coe_toFinset B
  have hdisj : Disjoint Af Bf := Set.disjoint_toFinset.mpr hAB.disjoint
  have huniv : Af ∪ Bf = Finset.univ := by
    apply Finset.coe_injective
    simp only [Finset.coe_union, hAf_coe, hBf_coe, hAB.union_eq_univ, Finset.coe_univ]
  have hcard_sum : Af.card + Bf.card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ']
  have hpow_pos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
  have hB_edges : 2 * #{e ∈ H.edgeFinset | e.toFinset ⊆ Bf} ≤ Bf.card := by
    have hBf_card : Fintype.card B = Bf.card := by
      rw [← Set.toFinset_card B]
    have hB_cf : (H.induce B).CliqueFree 3 := by
      rw [cliqueFree_induce_iff]
      exact hH_cf.cliqueFreeOn
    let fB : ↑Bf → B := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
    let gB : B → ↑Bf := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
    have hcard_eq : #{e ∈ H.edgeFinset | e.toFinset ⊆ Bf} = #(H.induce B).edgeFinset := by
      rw [card_filter_edgeFinset_toFinset_subset Bf]
      refine Finset.card_bij' (fun e _ ↦ e.map fB) (fun e _ ↦ e.map gB) ?_ ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with | _ u v
        simpa [fB, mem_edgeFinset] using he
      · intro e he
        induction e using Sym2.ind with | _ u v
        simpa [gB, mem_edgeFinset] using he
      · intro e _
        induction e using Sym2.ind with | _ u v
        simp [fB, gB]
      · intro e _
        induction e using Sym2.ind with | _ u v
        simp [fB, gB]
    rw [hcard_eq, ← hBf_card]
    exact card_edgeFinset_le_half_card_of_isClusterGraph_of_cliqueFree_three
      hAB.isClusterGraph_induce hB_cf
  have hAf_clique : H.IsClique (Af : Set (Fin d → Bool)) := hAf_coe ▸ hAB.isClique
  have hAf_le : Af.card ≤ 2 := hAf_clique.card_le_of_colorable hH_col
  have hmem_Bf_of_not_mem_Af : ∀ {e : Sym2 (Fin d → Bool)},
      (∀ a ∈ Af, a ∉ e) → e.toFinset ⊆ Bf := by
    intro e hno v hv
    have hv_mem : v ∈ Af ∪ Bf := huniv ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv_mem with hvA | hvB
    · exact absurd (Sym2.mem_toFinset.mp hv) (hno v hvA)
    · exact hvB
  rcases Nat.lt_trichotomy Af.card 1 with h0 | h1 | hgt1
  · have hAf_empty : Af = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : H.edgeFinset ⊆ {e ∈ H.edgeFinset | e.toFinset ⊆ Bf} := by
      intro e he
      refine Finset.mem_filter.mpr ⟨he, hmem_Bf_of_not_mem_Af fun a ha ↦ ?_⟩
      simp [hAf_empty] at ha
    have hcard_le : #H.edgeFinset ≤ #{e ∈ H.edgeFinset | e.toFinset ⊆ Bf} :=
      Finset.card_le_card hsub
    have hBf_eq : Bf.card = 2 * 2 ^ (d - 1) := by
      rw [hAf_empty, Finset.card_empty, zero_add, hpow] at hcard_sum
      exact hcard_sum
    omega
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hsub : H.edgeFinset ⊆ {e ∈ H.edgeFinset | e.toFinset ⊆ Bf} ∪ H.incidenceFinset a := by
      intro e he
      by_cases hea : e ∈ H.incidenceFinset a
      · exact Finset.mem_union_right _ hea
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ?_⟩)
        refine hmem_Bf_of_not_mem_Af fun v hv hve ↦ hea ?_
        rw [ha, Finset.mem_singleton] at hv
        subst hv
        exact mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he, hve⟩
    have hcard_le : #H.edgeFinset ≤
        #{e ∈ H.edgeFinset | e.toFinset ⊆ Bf} + #(H.incidenceFinset a) :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hdeg_le : #(H.incidenceFinset a) ≤ d := card_incidenceFinset_le_of_le_hypercube hle a
    have hBf_eq : Bf.card = 2 * 2 ^ (d - 1) - 1 := by
      rw [h1, hpow] at hcard_sum
      omega
    omega
  · have h2 : Af.card = 2 := by omega
    obtain ⟨a₁, a₂, hne, ha⟩ := Finset.card_eq_two.mp h2
    have hsub : H.edgeFinset ⊆
        {e ∈ H.edgeFinset | e.toFinset ⊆ Bf} ∪
          (H.incidenceFinset a₁ ∪ H.incidenceFinset a₂) := by
      intro e he
      by_cases he1 : e ∈ H.incidenceFinset a₁
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ he1)
      · by_cases he2 : e ∈ H.incidenceFinset a₂
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ he2)
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ?_⟩)
          refine hmem_Bf_of_not_mem_Af fun v hv hve ↦ ?_
          rw [ha, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact he1 (mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he, hve⟩)
          · exact he2 (mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he, hve⟩)
    have ha₁_mem : a₁ ∈ A := hAf_coe ▸ (ha ▸ Finset.mem_insert_self a₁ {a₂})
    have ha₂_mem : a₂ ∈ A :=
      hAf_coe ▸ (ha ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
    have hadj : H.Adj a₁ a₂ := hAB.isClique ha₁_mem ha₂_mem hne
    have hinter_mem : s(a₁, a₂) ∈ H.incidenceFinset a₁ ∩ H.incidenceFinset a₂ := by
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact mem_incidenceFinset.mpr ((H.mk'_mem_incidenceSet_iff).mpr ⟨hadj, Or.inl rfl⟩)
      · exact mem_incidenceFinset.mpr ((H.mk'_mem_incidenceSet_iff).mpr ⟨hadj, Or.inr rfl⟩)
    have hinter_pos : 1 ≤ #(H.incidenceFinset a₁ ∩ H.incidenceFinset a₂) :=
      Finset.card_pos.mpr ⟨s(a₁, a₂), hinter_mem⟩
    have hunion_add :=
      Finset.card_union_add_card_inter (H.incidenceFinset a₁) (H.incidenceFinset a₂)
    have hdeg1 : #(H.incidenceFinset a₁) ≤ d := card_incidenceFinset_le_of_le_hypercube hle a₁
    have hdeg2 : #(H.incidenceFinset a₂) ≤ d := card_incidenceFinset_le_of_le_hypercube hle a₂
    have hcard_le : #H.edgeFinset ≤
        #{e ∈ H.edgeFinset | e.toFinset ⊆ Bf} +
          #(H.incidenceFinset a₁ ∪ H.incidenceFinset a₂) :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hBf_eq : Bf.card = 2 * 2 ^ (d - 1) - 2 := by
      rw [h2, hpow] at hcard_sum
      omega
    omega

end UnipolarEdgeBound

/-! ### 3. Exponential Lower Bound and `edgeCoveringNumber` for `d ≥ 8` -/

section ExactValue

/-- For every `d ≥ 8`, `2 * (d - 1) ^ 2 < 2 ^ (d - 1)`. -/
theorem two_mul_sq_lt_two_pow {d : ℕ} (hd : 8 ≤ d) : 2 * (d - 1) ^ 2 < 2 ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hmain : ∀ k : ℕ, 2 * (k + 7) ^ 2 < 2 ^ (k + 7) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hsq : (k + 8) ^ 2 ≤ 2 * (k + 7) ^ 2 := by
        have hk : 0 ≤ k * k + 12 * k + 34 := by omega
        linarith only [hk]
      calc
        2 * (k + 1 + 7) ^ 2 = 2 * (k + 8) ^ 2 := by ring
        _ ≤ 2 * (2 * (k + 7) ^ 2) := by omega
        _ < 2 * 2 ^ (k + 7) := by omega
        _ = 2 ^ (k + 1 + 7) := by ring
  have hsub : k + 8 - 1 = k + 7 := by omega
  rw [hsub]
  exact hmain k

private lemma mul_unipolar_bound_lt_card_edges {d : ℕ} (hd : 8 ≤ d) :
    (d - 1) * (2 ^ (d - 1) + 2 * (d - 1)) < d * 2 ^ (d - 1) := by
  have hsq : 2 * (d - 1) ^ 2 < 2 ^ (d - 1) := two_mul_sq_lt_two_pow hd
  calc
    (d - 1) * (2 ^ (d - 1) + 2 * (d - 1)) = (d - 1) * 2 ^ (d - 1) + 2 * (d - 1) ^ 2 := by ring
    _ < (d - 1) * 2 ^ (d - 1) + 2 ^ (d - 1) := by omega
    _ = ((d - 1) + 1) * 2 ^ (d - 1) := by ring
    _ = d * 2 ^ (d - 1) := by rw [Nat.sub_add_cancel (by omega)]

/-- For every `d ≥ 8`, `hypercubeGraph d` is bipartite and has unipolar edge covering number
equal to `d`. -/
theorem edgeCoveringNumber_isUnipolar_hypercubeGraph {d : ℕ} (hd : 8 ≤ d) :
    (hypercubeGraph d).IsBipartite ∧
      (hypercubeGraph d).edgeCoveringNumber SimpleGraph.IsUnipolar = d := by
  refine ⟨isBipartite_hypercubeGraph d,
    le_antisymm (edgeCoveringNumber_isUnipolar_hypercubeGraph_le d) ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hle_sub :
      (hypercubeGraph d).edgeCoveringNumber SimpleGraph.IsUnipolar ≤ ((d - 1 : ℕ) : ℕ∞) := by
    have hcast : ((d : ℕ) : ℕ∞) = (((d - 1 : ℕ) + 1 : ℕ) : ℕ∞) := by
      rw [Nat.sub_add_cancel (by omega)]
    rw [hcast, Nat.cast_add, Nat.cast_one] at hlt
    exact Order.le_of_lt_add_one hlt
  have hne_bot : hypercubeGraph d ≠ ⊥ := by
    rw [ne_eq, hypercubeGraph_eq_bot_iff]
    omega
  have hcov : (hypercubeGraph d).IsEdgeCovering SimpleGraph.IsUnipolar (d - 1) :=
    (edgeCoveringNumber_le_coe_iff_of_ne_bot hne_bot).mp hle_sub
  have hcard := card_edgeFinset_le_of_isEdgeCovering hcov
    (fun H hH hunip _ ↦ card_edgeFinset_le_of_isUnipolar_le_hypercube (by omega) hH hunip)
  rw [card_edgeFinset_hypercubeGraph d] at hcard
  exact (mul_unipolar_bound_lt_card_edges hd).not_ge hcard

/-- **Theorem (`thm:uniplarge`, existential form)**: for every `d ≥ 8`, there exists a finite
bipartite simple graph `Q` on `Fin n` whose unipolar edge covering number equals `d`. -/
theorem exists_isBipartite_edgeCoveringNumber_isUnipolar_eq {d : ℕ} (hd : 8 ≤ d) :
    ∃ (n : ℕ) (Q : SimpleGraph (Fin n)),
      Q.IsBipartite ∧ Q.edgeCoveringNumber SimpleGraph.IsUnipolar = d := by
  obtain ⟨hbip, hcov⟩ := edgeCoveringNumber_isUnipolar_hypercubeGraph hd
  let e : (Fin d → Bool) ≃ Fin (Fintype.card (Fin d → Bool)) :=
    Fintype.equivFin (Fin d → Bool)
  let Q : SimpleGraph (Fin (Fintype.card (Fin d → Bool))) := (hypercubeGraph d).comap e.symm
  let iso : hypercubeGraph d ≃g Q :=
    { toEquiv := e
      map_rel_iff' := by simp [Q] }
  have hQ_bip : Q.IsBipartite := hbip.of_hom iso.symm.toHom
  have hQ_cov : (hypercubeGraph d).edgeCoveringNumber SimpleGraph.IsUnipolar =
      Q.edgeCoveringNumber SimpleGraph.IsUnipolar :=
    iso.edgeCoveringNumber_eq
      (fun K _ hK ↦ Embedding.isUnipolar
        (⟨⟨iso.symm, iso.symm.injective⟩, fun {_ _} ↦ Iff.rfl⟩ : K.comap iso.symm ↪g K) hK)
      (fun K _ hK ↦ Embedding.isUnipolar
        (⟨⟨iso, iso.injective⟩, fun {_ _} ↦ Iff.rfl⟩ : K.comap iso ↪g K) hK)
  exact ⟨Fintype.card (Fin d → Bool), Q, hQ_bip, hQ_cov.symm.trans hcov⟩

/-- Concrete check of `edgeCoveringNumber_isUnipolar_hypercubeGraph` at the threshold `d = 8`. -/
theorem edgeCoveringNumber_isUnipolar_hypercubeGraph_eight :
    (hypercubeGraph 8).IsBipartite ∧
      (hypercubeGraph 8).edgeCoveringNumber SimpleGraph.IsUnipolar = 8 :=
  edgeCoveringNumber_isUnipolar_hypercubeGraph (by decide)

end ExactValue

end Papers.arxiv_2412_08980
