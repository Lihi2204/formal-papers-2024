/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savari Prabhu, T. Jenifer Janany, Sandi
   Klavžar, "Metric dimensions of generalized Sierpiński graphs over squares", arXiv:2404.00771v1,
   https://arxiv.org/abs/2404.00771v1, DOI: https://doi.org/10.1016/j.amc.2025.129528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph

/-!
# Twin Bounds, Bipartite Metric Domination, and Generalized Sierpiński Graphs over $C_4$

This module formalizes the foundational graph-theoretic framework from S. Prabhu, T. Jenifer Janany,
and Sandi Klavžar, *Metric Dimensions of Generalized Sierpiński Graphs over Squares*
(`arXiv:2404.00771v1`, `gsemd15arXiv.tex`), covering:

1. **Generalized Sierpiński graphs $S_{C_4}^r$**: base isomorphism $S_{C_4}^1 \simeq_g C_4$,
   prefix-block decomposition (disjointness, covering, isometricity, and induced block isomorphisms
   to $S_{C_4}^r$), connectedness, bipartiteness, triangle-freeness for every $r : \mathbb{N}$, and
   spanning-subgraph embedding of $S_{C_4}^r$ into the $2r$-cube $Q_{2r}$.
2. **Twin bounds and bipartite metric domination**: lower bounds for metric and fault-tolerant
   metric dimension in terms of twin vertices and twin classes, exact doubling $\dim'(G) = 2\dim(G)$
   when every twin set has cardinality $2$ and $\dim(G)$ equals the number of twin sets, and
   preservation of (fault-tolerant) metric generators as (fault-tolerant) edge metric generators on
   connected bipartite graphs.
3. **Edge-metric twin bounds, $|V| = 2$ counterexamples, and exact necessity**: explicit
   counterexamples on $K_2$ refuting the unrestricted twin intersection and edge-metric lower
   bounds, the repaired versions under $3 \le \mathrm{card}(V)$, isomorphism of any connected
   $2$-vertex graph with $K_2$, and the exact equivalence showing that failure of the edge-metric
   twin bounds occurs if and only if $|V(G)| = 2$.

## Main declarations

* `SimpleGraph.sierpinskiSquareOneIso`,
  `SimpleGraph.sierpinskiSquarePrefixIso`,
  `SimpleGraph.sierpinskiGraph_cycleGraph_four_prefix_block`,
  `SimpleGraph.connected_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.isBipartite_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.cliqueFree_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.sierpinskiGraph_cycleGraph_four_spanning_subgraph_hypercube`.
* `SimpleGraph.metricDim_and_faultTolerantMetricDim_twin_bounds`,
  `SimpleGraph.faultTolerantMetricDim_eq_two_mul_metricDim_of_forall_ncard_eq_two`,
  `SimpleGraph.bipartite_edgeMetric_of_metric`,
  `SimpleGraph.bipartite_edgeMetricDim_le_of_metric`.
* `SimpleGraph.completeGraph_fin_two_edgeMetricBasis_counterexample`,
  `SimpleGraph.completeGraph_fin_two_edgeMetricDim_twin_counterexample`,
  `SimpleGraph.Connected.one_le_ncard_inter_of_isEdgeMetricBasis_of_isTwin_of_three_le_natCard`,
  `SimpleGraph.Connected.isEdgeMetricBasis_twin_inter_and_swap_of_three_le_natCard`,
  `SimpleGraph.Connected.edgeMetric_twin_bounds_of_three_le_natCard`,
  `SimpleGraph.Connected.iso_completeGraph_fin_two_of_natCard_eq_two`,
  `SimpleGraph.Connected.edgeMetric_twin_bound_fails_iff_natCard_eq_two`.

## Source correspondence

* `gsemd15arXiv.tex` (`arXiv:2404.00771v1`):
  * Section 1 ($S_G^1 \cong G$): `SimpleGraph.sierpinskiSquareOneIso`,
    `SimpleGraph.sierpinskiSquareOneIso_apply`,
    `SimpleGraph.sierpinskiSquareOneIso_symm_apply`.
  * Section 3 (`\label{sec:twins}`):
    * `\label{mdlbd}`: `SimpleGraph.metricDim_and_faultTolerantMetricDim_twin_bounds`,
      `SimpleGraph.faultTolerantMetricDim_eq_two_mul_metricDim_of_forall_ncard_eq_two`.
    * `\label{emdubd}`: `SimpleGraph.bipartite_edgeMetric_of_metric`,
      `SimpleGraph.bipartite_edgeMetricDim_le_of_metric`.
    * `\label{twincor}`:
      `SimpleGraph.Connected.one_le_ncard_inter_of_isEdgeMetricBasis_of_isTwin_of_three_le_natCard`,
      `SimpleGraph.Connected.isEdgeMetricBasis_twin_inter_and_swap_of_three_le_natCard`
      (using `SimpleGraph.IsEdgeMetricBasis.diff_singleton_union_of_isTwin`).
    * `\label{emdlbd}`: `SimpleGraph.Connected.edgeMetric_twin_bounds_of_three_le_natCard`,
      `SimpleGraph.Connected.iso_completeGraph_fin_two_of_natCard_eq_two`,
      `SimpleGraph.Connected.edgeMetric_twin_bound_fails_iff_natCard_eq_two`.
    * Counterexamples at $|V(G)| = 2$:
      `SimpleGraph.completeGraph_fin_two_edgeMetricBasis_counterexample`,
      `SimpleGraph.completeGraph_fin_two_edgeMetricDim_twin_counterexample`.
  * Section 4 (prefix partition and structure of $S_{C_4}^r$):
    `SimpleGraph.sierpinskiSquarePrefixIso`,
    `SimpleGraph.sierpinskiGraph_cycleGraph_four_prefix_block`,
    `SimpleGraph.connected_sierpinskiGraph_cycleGraph_four`,
    `SimpleGraph.isBipartite_sierpinskiGraph_cycleGraph_four`,
    `SimpleGraph.cliqueFree_sierpinskiGraph_cycleGraph_four`.
  * Section 6 ($S_{C_4}^r$ as a spanning subgraph of $Q_{2r}$):
    `Papers.arxiv_2404_00771.sierpinskiGraph_cycleGraph_four_spanning_subgraph_hypercube`.
-/

@[expose] public section

namespace Papers.arxiv_2404_00771

open SimpleGraph

/-! ### 1. Generalized Sierpiński Graphs over $C_4$ -/

section SierpinskiC4

/-- Canonical graph isomorphism between `(cycleGraph 4).sierpinskiGraph 1` and `cycleGraph 4`. -/
def sierpinskiSquareOneIso :
    (cycleGraph 4).sierpinskiGraph 1 ≃g cycleGraph 4 :=
  sierpinskiGraphOneIso (cycleGraph 4)

@[simp]
theorem sierpinskiSquareOneIso_apply (x : Fin 1 → Fin 4) :
    sierpinskiSquareOneIso x = x 0 := rfl

@[simp]
theorem sierpinskiSquareOneIso_symm_apply (a : Fin 4) :
    sierpinskiSquareOneIso.symm a = Function.const (Fin 1) a := rfl

/-- Graph isomorphism between the induced subgraph of `(cycleGraph 4).sierpinskiGraph (r + 1)` on
the prefix block `sierpinskiPrefixSet (Fin 4) r i` and `(cycleGraph 4).sierpinskiGraph r`. -/
def sierpinskiSquarePrefixIso (r : ℕ) (i : Fin 4) :
    ((cycleGraph 4).sierpinskiGraph (r + 1)).induce (sierpinskiPrefixSet (Fin 4) r i) ≃g
      (cycleGraph 4).sierpinskiGraph r :=
  (cycleGraph 4).sierpinskiInducePrefixIso r i

@[simp]
theorem sierpinskiSquarePrefixIso_apply (r : ℕ) (i : Fin 4)
    (x : sierpinskiPrefixSet (Fin 4) r i) :
    sierpinskiSquarePrefixIso r i x = Fin.tail x.1 := rfl

@[simp]
theorem sierpinskiSquarePrefixIso_symm_apply (r : ℕ) (i : Fin 4) (u : Fin r → Fin 4) :
    (sierpinskiSquarePrefixIso r i).symm u =
      ⟨Fin.cons i u, mem_sierpinskiPrefixSet.mpr (Fin.cons_zero (α := fun _ ↦ Fin 4) i u)⟩ := rfl

/-- Prefix-block decomposition of `(cycleGraph 4).sierpinskiGraph (r + 1)`: the four prefix blocks
`sierpinskiPrefixSet (Fin 4) r i` are pairwise disjoint with union `Set.univ`, `Fin.cons a` is
isometric, each induced prefix block is isometric in the ambient graph, and each induced prefix
block is isomorphic to `(cycleGraph 4).sierpinskiGraph r`. -/
theorem sierpinskiGraph_cycleGraph_four_prefix_block (r : ℕ) :
    (Pairwise fun a b : Fin 4 ↦
      Disjoint (sierpinskiPrefixSet (Fin 4) r a) (sierpinskiPrefixSet (Fin 4) r b)) ∧
    (⋃ a : Fin 4, sierpinskiPrefixSet (Fin 4) r a) = Set.univ ∧
    (∀ (a : Fin 4) (u w : Fin r → Fin 4),
      ((cycleGraph 4).sierpinskiGraph (r + 1)).dist (Fin.cons a u) (Fin.cons a w) =
        ((cycleGraph 4).sierpinskiGraph r).dist u w) ∧
    (∀ (i : Fin 4) (x y : sierpinskiPrefixSet (Fin 4) r i),
      (((cycleGraph 4).sierpinskiGraph (r + 1)).induce
          (sierpinskiPrefixSet (Fin 4) r i)).dist x y =
        ((cycleGraph 4).sierpinskiGraph (r + 1)).dist x.1 y.1) ∧
    (∀ i : Fin 4,
      Nonempty (((cycleGraph 4).sierpinskiGraph (r + 1)).induce
        (sierpinskiPrefixSet (Fin 4) r i) ≃g (cycleGraph 4).sierpinskiGraph r)) := by
  refine ⟨pairwise_disjoint_sierpinskiPrefixSet (Fin 4) r,
    iUnion_sierpinskiPrefixSet_eq_univ (Fin 4) r,
    fun a u w ↦ sierpinskiGraph_succ_dist_cons (cycleGraph 4) r a u w,
    fun i x y ↦ ?_,
    fun i ↦ ⟨sierpinskiSquarePrefixIso r i⟩⟩
  let iso := (cycleGraph 4).sierpinskiInducePrefixIso r i
  have hdist : (((cycleGraph 4).sierpinskiGraph (r + 1)).induce
      (sierpinskiPrefixSet (Fin 4) r i)).dist x y =
      ((cycleGraph 4).sierpinskiGraph r).dist (Fin.tail x.1) (Fin.tail y.1) := by
    simpa [iso, sierpinskiInducePrefixIso_apply] using (iso.dist_eq x y).symm
  have hx : Fin.cons i (Fin.tail x.1) = x.1 := by
    funext k
    cases k using Fin.cases with
    | zero => exact (mem_sierpinskiPrefixSet.mp x.2).symm
    | succ _ => rfl
  have hy : Fin.cons i (Fin.tail y.1) = y.1 := by
    funext k
    cases k using Fin.cases with
    | zero => exact (mem_sierpinskiPrefixSet.mp y.2).symm
    | succ _ => rfl
  rw [hdist, ← sierpinskiGraph_succ_dist_cons (cycleGraph 4) r i (Fin.tail x.1) (Fin.tail y.1),
    hx, hy]

private lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite :=
  ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)⟩

/-- For every `r : ℕ`, `(cycleGraph 4).sierpinskiGraph r` is connected. -/
theorem connected_sierpinskiGraph_cycleGraph_four (r : ℕ) :
    ((cycleGraph 4).sierpinskiGraph r).Connected :=
  (connected_cycleGraph_add_one (n := 3)).sierpinskiGraph r

/-- For every `r : ℕ`, `(cycleGraph 4).sierpinskiGraph r` is bipartite. -/
theorem isBipartite_sierpinskiGraph_cycleGraph_four (r : ℕ) :
    ((cycleGraph 4).sierpinskiGraph r).IsBipartite :=
  isBipartite_cycleGraph_four.sierpinskiGraph r

/-- For every `r : ℕ`, `(cycleGraph 4).sierpinskiGraph r` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_sierpinskiGraph_cycleGraph_four (r : ℕ) :
    ((cycleGraph 4).sierpinskiGraph r).CliqueFree 3 :=
  (isBipartite_sierpinskiGraph_cycleGraph_four r).cliqueFree (by decide)

/-- For every `r : ℕ`, `(cycleGraph 4).sierpinskiGraph r` embeds via the Gray-code bijection
`sierpinskiSquareHypercubeEquiv r` as a spanning subgraph of `hypercubeGraph (2 * r)`. -/
theorem sierpinskiGraph_cycleGraph_four_spanning_subgraph_hypercube (r : ℕ) :
    ((cycleGraph 4).sierpinskiGraph r).map (sierpinskiSquareHypercubeEquiv r).toEmbedding ≤
      hypercubeGraph (2 * r) :=
  map_sierpinskiSquareHypercubeEquiv_le_hypercubeGraph r

end SierpinskiC4

/-! ### 2. Twin Bounds and Bipartite Metric Domination -/

section TwinAndBipartiteBounds

variable {V : Type*}

/-- Twin lower bounds and doubling equality for metric and fault-tolerant metric dimensions on a
finite connected simple graph:
(i) `G.twinVertices.ncard - G.twinSets.ncard ≤ G.metricDim`,
(ii) `G.twinVertices.ncard ≤ G.faultTolerantMetricDim`, and
(iii) if every twin set has cardinality `2` and `G.metricDim = G.twinSets.ncard`, then
`G.faultTolerantMetricDim = 2 * G.twinSets.ncard`. -/
theorem metricDim_and_faultTolerantMetricDim_twin_bounds [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    (G.twinVertices.ncard - G.twinSets.ncard ≤ G.metricDim) ∧
      (G.twinVertices.ncard ≤ G.faultTolerantMetricDim) ∧
      ((∀ C ∈ G.twinSets, C.ncard = 2) → G.metricDim = G.twinSets.ncard →
        G.faultTolerantMetricDim = 2 * G.twinSets.ncard) := by
  refine ⟨ncard_twinVertices_sub_ncard_twinSets_le_metricDim G, ?_,
    fun hcard hdim ↦ faultTolerantMetricDim_eq_two_mul_of_forall_ncard_eq_two hcard hdim⟩
  obtain ⟨F, hFcard, hF⟩ := G.exists_finset_card_eq_faultTolerantMetricDim
  have hsub : G.twinVertices ⊆ (F : Set V) := by
    intro u hu
    obtain ⟨v, huv⟩ := (mem_twinVertices G u).mp hu
    by_contra huF
    have htwo := (hconn.isFaultTolerantMetricGenerator_iff_exists_two_dist (F : Set V)).mp hF
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne, hd₁, hd₂⟩ := htwo huv.ne
    let ψ : G ≃g G := twinSwapIso (Or.inr huv)
    have hsw : ∀ w ∈ (F : Set V), w ≠ v → G.dist w u = G.dist w v := fun w hwF hwv ↦ by
      have hwu : w ≠ u := fun h ↦ huF (h ▸ hwF)
      simpa [ψ, hwu, hwv] using (ψ.dist_eq w u).symm
    by_cases hw₁v : w₁ = v
    · exact hd₂ (hsw w₂ hw₂ fun h ↦ hwne (h.trans hw₁v.symm).symm)
    · exact hd₁ (hsw w₁ hw₁ hw₁v)
  simpa [Set.ncard_coe_finset, hFcard] using Set.ncard_le_ncard hsub F.finite_toSet

/-- If every twin set of a finite graph `G` has cardinality `2` and
`G.metricDim = G.twinSets.ncard`, then `G.faultTolerantMetricDim = 2 * G.metricDim`. -/
theorem faultTolerantMetricDim_eq_two_mul_metricDim_of_forall_ncard_eq_two [Finite V]
    {G : SimpleGraph V} (hcard : ∀ C ∈ G.twinSets, C.ncard = 2)
    (hdim : G.metricDim = G.twinSets.ncard) :
    G.faultTolerantMetricDim = 2 * G.metricDim := by
  rw [faultTolerantMetricDim_eq_two_mul_of_forall_ncard_eq_two hcard hdim, hdim]

/-- On any connected bipartite simple graph, every metric generator is an edge metric generator and
every fault-tolerant metric generator is a fault-tolerant edge metric generator. -/
theorem bipartite_edgeMetric_of_metric {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) :
    (∀ ⦃S : Set V⦄, G.IsMetricGenerator S → G.IsEdgeMetricGenerator S) ∧
      (∀ ⦃F : Set V⦄, G.IsFaultTolerantMetricGenerator F →
        G.IsFaultTolerantEdgeMetricGenerator F) :=
  ⟨fun _ hS ↦ hconn.isEdgeMetricGenerator_of_isBipartite hbip hS,
    fun _ hF ↦ hconn.isFaultTolerantEdgeMetricGenerator_of_isBipartite hbip hF⟩

/-- On any finite connected bipartite simple graph, `G.edgeMetricDim ≤ G.metricDim` and
`G.faultTolerantEdgeMetricDim ≤ G.faultTolerantMetricDim`. -/
theorem bipartite_edgeMetricDim_le_of_metric [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) :
    G.edgeMetricDim ≤ G.metricDim ∧
      G.faultTolerantEdgeMetricDim ≤ G.faultTolerantMetricDim :=
  ⟨hconn.edgeMetricDim_le_metricDim_of_isBipartite hbip,
    hconn.faultTolerantEdgeMetricDim_le_faultTolerantMetricDim_of_isBipartite hbip⟩

end TwinAndBipartiteBounds

/-! ### 3. Counterexamples on $K_2$ and Repaired Edge-Metric Twin Bounds -/

section EdgeMetricTwinsAndErrata

private lemma subsingleton_edgeSet_completeGraph_fin_two :
    Subsingleton (completeGraph (Fin 2)).edgeSet := by
  refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hs : ∀ x y : Fin 2, x ≠ y → s(x, y) = s(0, 1) := fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | rfl | exact Sym2.eq_swap
      have h1 : (completeGraph (Fin 2)).Adj a b := by simpa using he₁
      have h2 : (completeGraph (Fin 2)).Adj c d := by simpa using he₂
      dsimp only; rw [hs a b h1.ne, hs c d h2.ne]

/-- Counterexample on `completeGraph (Fin 2)` refuting the unrestricted claim that every edge
metric basis of a connected graph meets every twin pair `{u, v}`: `∅ ⊂ Set.univ` is an edge
metric basis of `completeGraph (Fin 2)`, `0` and `1` are twins, and `(∅ ∩ {0, 1}).ncard = 0`. -/
theorem completeGraph_fin_two_edgeMetricBasis_counterexample :
    (completeGraph (Fin 2)).Connected ∧
      (completeGraph (Fin 2)).IsTwin (0 : Fin 2) 1 ∧
      (completeGraph (Fin 2)).IsEdgeMetricBasis (∅ : Set (Fin 2)) ∧
      (∅ : Set (Fin 2)) ⊂ (Set.univ : Set (Fin 2)) ∧
      ((∅ : Set (Fin 2)) ∩ {0, 1}).ncard = 0 := by
  have hsub := subsingleton_edgeSet_completeGraph_fin_two
  have hgen : (completeGraph (Fin 2)).IsEdgeMetricGenerator (∅ : Set (Fin 2)) := by
    rw [isEdgeMetricGenerator_def]
    intro e₁ e₂ hne
    exact (hne (Subsingleton.elim e₁ e₂)).elim
  refine ⟨connected_top, isTwin_completeGraph_fin_two_zero_one, ?_,
    Set.empty_ssubset.mpr Set.univ_nonempty, by simp⟩
  rw [isEdgeMetricBasis_iff]
  exact ⟨Set.finite_empty, hgen, by simp [edgeMetricDim_completeGraph_fin_two]⟩

private lemma twinVertices_completeGraph_fin_two_eq_univ :
    (completeGraph (Fin 2)).twinVertices = Set.univ := by
  ext u
  rw [mem_twinVertices, isTwinVertex_iff]
  refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
  fin_cases u
  · exact ⟨1, isTwin_completeGraph_fin_two_zero_one⟩
  · exact ⟨0, isTwin_completeGraph_fin_two_zero_one.symm⟩

private lemma twinSets_completeGraph_fin_two_eq_singleton :
    (completeGraph (Fin 2)).twinSets = {Set.univ} := by
  ext C
  rw [mem_twinSets, isTwinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, -, rfl⟩
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, twinSetoid_iff]
    fin_cases u <;> fin_cases v
    · exact Or.inl rfl
    · exact Or.inr isTwin_completeGraph_fin_two_zero_one
    · exact Or.inr isTwin_completeGraph_fin_two_zero_one.symm
    · exact Or.inl rfl
  · rintro rfl
    refine ⟨0, ⟨1, isTwin_completeGraph_fin_two_zero_one⟩, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_iff, twinSetoid_iff]
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr isTwin_completeGraph_fin_two_zero_one

/-- Counterexample on `completeGraph (Fin 2)` refuting the unrestricted edge-metric twin lower
bounds: `completeGraph (Fin 2)` is connected with `twinVertices.ncard = 2` and `twinSets.ncard = 1`,
yet `edgeMetricDim < 2 - 1` and `faultTolerantEdgeMetricDim < 2`. -/
theorem completeGraph_fin_two_edgeMetricDim_twin_counterexample :
    (completeGraph (Fin 2)).Connected ∧
      (completeGraph (Fin 2)).twinVertices.ncard = 2 ∧
      (completeGraph (Fin 2)).twinSets.ncard = 1 ∧
      (completeGraph (Fin 2)).edgeMetricDim <
        (completeGraph (Fin 2)).twinVertices.ncard - (completeGraph (Fin 2)).twinSets.ncard ∧
      (completeGraph (Fin 2)).faultTolerantEdgeMetricDim <
        (completeGraph (Fin 2)).twinVertices.ncard := by
  have htw : (completeGraph (Fin 2)).twinVertices.ncard = 2 := by
    rw [twinVertices_completeGraph_fin_two_eq_univ, Set.ncard_univ, Nat.card_fin]
  have hts : (completeGraph (Fin 2)).twinSets.ncard = 1 := by
    rw [twinSets_completeGraph_fin_two_eq_singleton, Set.ncard_singleton]
  refine ⟨connected_top, htw, hts, ?_, ?_⟩
  · rw [edgeMetricDim_completeGraph_fin_two, htw, hts]; decide
  · rw [faultTolerantEdgeMetricDim_completeGraph_fin_two, htw]; decide

private lemma exists_three_ne_of_three_le_natCard {V : Type*} (h : 3 ≤ Nat.card V) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card V)
  exact ⟨a, b, c, hab, hbc, hac⟩

/-- In a connected graph with `3 ≤ Nat.card V`, any edge metric basis meets every pair of twins
`{u, v}` in at least one vertex. -/
theorem Connected.one_le_ncard_inter_of_isEdgeMetricBasis_of_isTwin_of_three_le_natCard
    {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (h3 : 3 ≤ Nat.card V)
    {S : Set V} (hS : G.IsEdgeMetricBasis S) {u v : V} (ht : G.IsTwin u v) :
    1 ≤ (S ∩ {u, v}).ncard :=
  hconn.one_le_ncard_inter_of_isEdgeMetricBasis_of_isTwin
    (exists_three_ne_of_three_le_natCard h3) hS ht

/-- In a connected graph with `3 ≤ Nat.card V`, any edge metric basis `S` meets every pair of
twins `{u, v}` in at least one vertex, and replacing `u ∈ S` by `v ∉ S` yields another edge
metric basis. -/
theorem Connected.isEdgeMetricBasis_twin_inter_and_swap_of_three_le_natCard
    {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (h3 : 3 ≤ Nat.card V)
    {S : Set V} (hS : G.IsEdgeMetricBasis S) {u v : V} (ht : G.IsTwin u v) :
    1 ≤ (S ∩ {u, v}).ncard ∧
      (u ∈ S → v ∉ S → G.IsEdgeMetricBasis ((S \ {u}) ∪ {v})) :=
  ⟨Connected.one_le_ncard_inter_of_isEdgeMetricBasis_of_isTwin_of_three_le_natCard hconn h3 hS ht,
    fun hu hv ↦ hS.diff_singleton_union_of_isTwin ht hu hv⟩

/-- On any finite connected graph with `3 ≤ Nat.card V`,
`G.twinVertices.ncard - G.twinSets.ncard ≤ G.edgeMetricDim` and
`G.twinVertices.ncard ≤ G.faultTolerantEdgeMetricDim`. -/
theorem Connected.edgeMetric_twin_bounds_of_three_le_natCard {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (h3 : 3 ≤ Nat.card V) :
    G.twinVertices.ncard - G.twinSets.ncard ≤ G.edgeMetricDim ∧
      G.twinVertices.ncard ≤ G.faultTolerantEdgeMetricDim :=
  ⟨hconn.ncard_twinVertices_sub_ncard_twinSets_le_edgeMetricDim h3,
    hconn.ncard_twinVertices_le_faultTolerantEdgeMetricDim h3⟩

/-- Every connected graph on a vertex type of cardinality `2` is isomorphic to
`completeGraph (Fin 2)`. -/
theorem Connected.iso_completeGraph_fin_two_of_natCard_eq_two {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : Nat.card V = 2) :
    Nonempty (G ≃g completeGraph (Fin 2)) := by
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let e : V ≃ Fin 2 := Finite.equivFinOfCardEq hcard
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  simp only [completeGraph_eq_top, top_adj, e.injective.ne_iff]
  refine ⟨fun hab ↦ ?_, fun hadj ↦ G.ne_of_adj hadj⟩
  obtain ⟨p⟩ := hconn a b
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ c _ hadj _ =>
    have hca : c ≠ a := G.ne_of_adj hadj.symm
    have hcb : c = b := by
      have h1 : e c ≠ e a := e.injective.ne hca
      have h2 : e a ≠ e b := e.injective.ne hab
      have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
      apply e.injective
      rcases h01 (e a) with ha | ha <;> rcases h01 (e b) with hb | hb <;>
        rcases h01 (e c) with hc | hc <;> simp_all
    exact hcb ▸ hadj

/-- On a finite connected graph with at least one twin set, either of the edge-metric twin bounds
fails if and only if `Nat.card V = 2` (equivalently `G ≃g completeGraph (Fin 2)`). -/
theorem Connected.edgeMetric_twin_bound_fails_iff_natCard_eq_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (htw : G.twinSets.Nonempty) :
    G.edgeMetricDim < G.twinVertices.ncard - G.twinSets.ncard ∨
        G.faultTolerantEdgeMetricDim < G.twinVertices.ncard ↔
      Nat.card V = 2 := by
  constructor
  · intro hfail
    obtain ⟨C, hC⟩ := htw
    have h2C : 2 ≤ C.ncard := two_le_ncard_of_mem_twinSets hC
    have hC_le : C.ncard ≤ Nat.card V := by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ C) Set.finite_univ
    by_contra hne2
    have h3 : 3 ≤ Nat.card V := by omega
    have hbounds := Connected.edgeMetric_twin_bounds_of_three_le_natCard hconn h3
    omega
  · intro hcard
    obtain ⟨f⟩ := Connected.iso_completeGraph_fin_two_of_natCard_eq_two hconn hcard
    have hce := completeGraph_fin_two_edgeMetricDim_twin_counterexample
    rw [f.edgeMetricDim_eq, f.faultTolerantEdgeMetricDim_eq,
      f.ncard_twinVertices_eq, f.ncard_twinSets_eq]
    exact Or.inl hce.2.2.2.1

end EdgeMetricTwinsAndErrata

end Papers.arxiv_2404_00771
