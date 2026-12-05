module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2405_00429.CliquesGadget
public import Papers.arxiv_2405_00429.PartiteGadget
public import Papers.arxiv_2405_00429.SubgraphSearchObs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Subgraph Enumeration, Disjoint Uncovered Subgraphs, and Unweighted Speed-Ups

This module formalizes three components of the running-time analysis of Paluch and Wasylkiewicz
(`arXiv:2405.00429v1`), proved under standard Lean axioms:

1. **Local subgraph enumeration**: the closed edge neighborhood `edgeLocalBox G v u` of size at
   most `2 * (t + 1)` and local adjacency table of size at most `4 * (t + 1) ^ 2`, the support
   inclusion `verts_subset_closedEdgeNeighborhood`, the local subtype search procedure
   `findKpqNaive` (`lem_find_kpq_naive`), and the explicit complement-star `(t + 1)`-clique search
   `findKtViaComplementStar`.
2. **Pairwise vertex-disjointness of uncovered forbidden subgraphs**: any two distinct forbidden
   `K^p_q` subgraphs (`uncovered_kpq_pairwiseDisjoint`) or restricted forbidden subgraphs
   (`uncovered_forbiddenRestricted_pairwiseDisjoint`) left uncovered by a co-`t`-matching in a
   `t`-bounded graph (`3 ≤ t`) are vertex-disjoint, yielding linear `|V| / t` and `2|E| / t^2`
   cardinality bounds.
3. **Unweighted `O(\sqrt{n} m)` reduction**: Gabow's unweighted work parameter
   `gabowUnweightedWork`, degree-clamped capacities `clampedUpper`, the minimum-cardinality to
   maximum-cardinality `(l, b)`-matching reduction `lem_running_minimum_cardinality`, the
   degree-bounded minimum-cardinality refinement `lem_running_bounded_degree` via
   `tightenedUpper`, and concrete `6 \sqrt{|V|} |E|` instantiations on `cliquesAuxGraph` and
   `partiteAuxGraph`.

## Main declarations

- `Papers.arxiv_2405_00429.edgeLocalBox`,
  `Papers.arxiv_2405_00429.verts_subset_closedEdgeNeighborhood`,
  `Papers.arxiv_2405_00429.findKpqNaive`,
  `Papers.arxiv_2405_00429.lem_find_kpq_naive`,
  `Papers.arxiv_2405_00429.findKtEdgeStar`,
  `Papers.arxiv_2405_00429.findKtViaComplementStar`.
- `Papers.arxiv_2405_00429.uncovered_kpq_pairwiseDisjoint`,
  `Papers.arxiv_2405_00429.uncovered_forbiddenRestricted_pairwiseDisjoint`,
  `Papers.arxiv_2405_00429.uncovered_kpq_card_le`,
  `Papers.arxiv_2405_00429.uncovered_forbiddenRestricted_card_le`.
- `Papers.arxiv_2405_00429.gabowUnweightedWork`,
  `Papers.arxiv_2405_00429.clampedUpper`,
  `Papers.arxiv_2405_00429.isIntervalMatching_clampedUpper_iff`,
  `Papers.arxiv_2405_00429.auxCapProject`,
  `Papers.arxiv_2405_00429.lem_running_minimum_cardinality`,
  `Papers.arxiv_2405_00429.tightenedUpper`,
  `Papers.arxiv_2405_00429.lem_running_bounded_degree`,
  `Papers.arxiv_2405_00429.cliques_unweighted_speedup`,
  `Papers.arxiv_2405_00429.partite_unweighted_speedup`.

## Source correspondence

`running.tex` (`arXiv:2405.00429v1`), Section 6 (`line 12`),
Subsection 6.2 (`lines 65-100`: `thm:gabow-unweighted`, `lem:running-minimum-cardinality`,
`lem:running-bounded-degree`), and Subsection 6.3 (`lines 108-110, 191-263`:
`lem:find-kpq-naive`, `obs:cliques-kt-stars`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Graph Finset
open scoped Graph

/-! ### 1. Explicit Local Subgraph Enumeration -/

section LocalSubgraphEnumeration

variable {V : Type*}

/-- Closed edge neighborhood `N_G(v) ∪ N_G(u)` of a vertex pair `(v, u)` in a finite simple graph
`G`, bounding the vertex support of every complete equipartite subgraph containing `s(v, u)`. -/
def edgeLocalBox (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v u : V) : Finset V :=
  G.neighborFinset v ∪ G.neighborFinset u

/-- Definitional unfolding of `edgeLocalBox`. -/
theorem edgeLocalBox_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v u : V) :
    edgeLocalBox G v u = G.neighborFinset v ∪ G.neighborFinset u := by rfl

/-- Membership characterization for `edgeLocalBox`. -/
@[simp, grind =]
theorem mem_edgeLocalBox {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v u w : V} :
    w ∈ edgeLocalBox G v u ↔ G.Adj v w ∨ G.Adj u w := by
  simp [edgeLocalBox_def]

/-- In a `t`-bounded graph `G`, `edgeLocalBox G v u` has at most `2 * (t + 1)` vertices. -/
theorem card_edgeLocalBox_le {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} (hG : IsBoundedGraph G t) (v u : V) :
    (edgeLocalBox G v u).card ≤ 2 * (t + 1) := by
  rw [edgeLocalBox_def]
  have hle := Finset.card_union_le (G.neighborFinset v) (G.neighborFinset u)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
  have hv := (isBoundedGraph_iff G t).mp hG v
  have hu := (isBoundedGraph_iff G t).mp hG u
  omega

/-- In a `t`-bounded graph `G`, the local pair table `edgeLocalBox G v u ×ˢ edgeLocalBox G v u`
has cardinality at most `4 * (t + 1) ^ 2`. -/
theorem card_product_edgeLocalBox_le {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (hG : IsBoundedGraph G t) (v u : V) :
    (edgeLocalBox G v u ×ˢ edgeLocalBox G v u).card ≤ 4 * (t + 1) ^ 2 := by
  have hc := card_edgeLocalBox_le hG v u
  rw [Finset.card_product]
  calc (edgeLocalBox G v u).card * (edgeLocalBox G v u).card
      ≤ (2 * (t + 1)) * (2 * (t + 1)) := Nat.mul_le_mul hc hc
    _ = 4 * (t + 1) ^ 2 := by ring

/-- Local support inclusion: for any edge `s(v, u) ∈ H.edges` of `H : G.EquipartiteSubgraph p q`,
every vertex of `H` belongs to `edgeLocalBox G v u`, which in a `((p - 1) * q)`-bounded graph has
cardinality at most `2 * ((p - 1) * q + 1)` and pair table of size at most
`4 * ((p - 1) * q + 1) ^ 2`. -/
theorem verts_subset_closedEdgeNeighborhood {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p q : ℕ} {H : G.EquipartiteSubgraph p q} {v u : V}
    (he : s(v, u) ∈ H.edges) :
    H.verts ⊆ edgeLocalBox G v u := by
  obtain ⟨c₀, hc₀, c₁, hc₁, hne, hv₀, hu₁⟩ := EquipartiteSubgraph.mk_mem_edges.mp he
  intro w hw
  obtain ⟨cw, hcw, hwc⟩ := EquipartiteSubgraph.mem_verts.mp hw
  rw [mem_edgeLocalBox]
  by_cases hcw₀ : cw = c₀
  · subst hcw₀
    exact Or.inr (H.adj_of_ne c₁ hc₁ cw hc₀ hne.symm u hu₁ w hwc)
  · exact Or.inl (H.adj_of_ne c₀ hc₀ cw hcw (Ne.symm hcw₀) v hv₀ w hwc)

/-- Lift a `K^p_q` subgraph of the induced subgraph `G.induce (S : Set V)` to `G`. -/
def liftInduceKpq {G : SimpleGraph V} {p q : ℕ} {S : Finset V}
    (H₀ : (G.induce (S : Set V)).EquipartiteSubgraph p q) :
    G.EquipartiteSubgraph p q :=
  let emb : ↥(S : Set V) ↪ V := Function.Embedding.subtype _
  let mapClass : Finset ↥(S : Set V) ↪ Finset V :=
    ⟨fun c₀ ↦ c₀.map emb, Finset.map_injective emb⟩
  mkEquipartiteSubgraph (H₀.classes.map mapClass) H₀.two_le H₀.one_le
    (by rw [Finset.card_map, H₀.card_classes])
    (fun c hc ↦ by
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hc
      exact (Finset.card_map emb).trans (H₀.card_mem c₀ hc₀))
    (fun c₁ hc₁ c₂ hc₂ hne x hx y hy ↦ by
      obtain ⟨c₁₀, hc₁₀, rfl⟩ := Finset.mem_map.mp hc₁
      obtain ⟨c₂₀, hc₂₀, rfl⟩ := Finset.mem_map.mp hc₂
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
      exact H₀.adj_of_ne c₁₀ hc₁₀ c₂₀ hc₂₀ (fun h ↦ hne (congrArg mapClass h)) x₀ hx₀ y₀ hy₀)

/-- Vertex membership in `liftInduceKpq H₀`. -/
theorem mem_verts_liftInduceKpq {G : SimpleGraph V} {p q : ℕ} {S : Finset V}
    (H₀ : (G.induce (S : Set V)).EquipartiteSubgraph p q) (w : V) :
    w ∈ (liftInduceKpq H₀).verts ↔ ∃ x ∈ H₀.verts, (x : V) = w := by
  rw [EquipartiteSubgraph.mem_verts]
  constructor
  · rintro ⟨c, hc, hwc⟩
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hwc
    exact ⟨x, EquipartiteSubgraph.mem_verts.mpr ⟨c₀, hc₀, hx⟩, rfl⟩
  · rintro ⟨x, hxV, rfl⟩
    obtain ⟨c₀, hc₀, hx⟩ := EquipartiteSubgraph.mem_verts.mp hxV
    refine ⟨c₀.map (Function.Embedding.subtype _), ?_, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
    exact Finset.mem_map.mpr ⟨c₀, hc₀, rfl⟩

private lemma map_subtype_filter_univ {S c : Finset V} [DecidableEq V] (hsub : c ⊆ S) :
    (Finset.filter (fun x : ↥(S : Set V) ↦ (x : V) ∈ c) Finset.univ).map
      (Function.Embedding.subtype _) = c := by
  ext y
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  · intro hyc
    exact ⟨⟨y, hsub hyc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc⟩, rfl⟩

/-- Restrict a `K^p_q` subgraph `H` of `G` with `H.verts ⊆ S` to `G.induce (S : Set V)`. -/
def restrictInduceKpq {G : SimpleGraph V} [DecidableEq V] {p q : ℕ} {S : Finset V}
    (H : G.EquipartiteSubgraph p q) (hsub : H.verts ⊆ S) :
    (G.induce (S : Set V)).EquipartiteSubgraph p q :=
  let preC : Finset V → Finset ↥(S : Set V) := fun c ↦
    Finset.filter (fun x : ↥(S : Set V) ↦ (x : V) ∈ c) Finset.univ
  have hmap : ∀ {c : Finset V}, c ∈ H.classes → (preC c).map (Function.Embedding.subtype _) = c :=
    fun {c} hc ↦ map_subtype_filter_univ fun _ hx ↦
      hsub (EquipartiteSubgraph.mem_verts_of_mem hc hx)
  have hinj : Set.InjOn preC (H.classes : Set (Finset V)) := fun c₁ hc₁ c₂ hc₂ heq ↦ by
    rw [← hmap hc₁, ← hmap hc₂, heq]
  mkEquipartiteSubgraph (H.classes.image preC) H.two_le H.one_le
    ((Finset.card_image_of_injOn hinj).trans H.card_classes)
    (fun c₀ hc₀ ↦ by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc₀
      have hm := congrArg Finset.card (hmap hc)
      rwa [Finset.card_map, H.card_mem c hc] at hm)
    (fun c₁₀ hc₁₀ c₂₀ hc₂₀ hne x hx y hy ↦ by
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hc₁₀
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hc₂₀
      exact H.adj_of_ne c₁ hc₁ c₂ hc₂ (fun h ↦ hne (congrArg preC h))
        x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2)

/-- Lifting `restrictInduceKpq H hsub` recovers `H`. -/
@[simp]
theorem liftInduceKpq_restrictInduceKpq {G : SimpleGraph V} [DecidableEq V] {p q : ℕ}
    {S : Finset V} (H : G.EquipartiteSubgraph p q) (hsub : H.verts ⊆ S) :
    liftInduceKpq (restrictInduceKpq H hsub) = H := by
  ext c
  change c ∈ ((H.classes.image fun c ↦
      Finset.filter (fun x : ↥(S : Set V) ↦ (x : V) ∈ c) Finset.univ).map
    ⟨fun c₀ ↦ c₀.map (Function.Embedding.subtype _),
      Finset.map_injective (Function.Embedding.subtype _)⟩) ↔ c ∈ H.classes
  rw [Finset.mem_map]
  constructor
  · rintro ⟨_, hc₀, rfl⟩
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hc₀
    dsimp only [Function.Embedding.coeFn_mk]
    rwa [map_subtype_filter_univ (fun _ hx ↦ hsub (EquipartiteSubgraph.mem_verts_of_mem hc₁ hx))]
  · intro hc
    exact ⟨_, Finset.mem_image.mpr ⟨c, hc, rfl⟩,
      map_subtype_filter_univ (fun _ hx ↦ hsub (EquipartiteSubgraph.mem_verts_of_mem hc hx))⟩

/-- Local enumeration on the small subtype `↥(edgeLocalBox G v u : Set V)` returning all `K^p_q`
subgraphs supported in `edgeLocalBox G v u` that contain `v`. -/
noncomputable def findKpqEdgeLocal (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p q : ℕ) (v u : V) : Finset (G.EquipartiteSubgraph p q) :=
  ((Finset.univ : Finset ((G.induce (edgeLocalBox G v u : Set V)).EquipartiteSubgraph p q)).image
    liftInduceKpq).filter fun H ↦ v ∈ H.verts

/-- Local subgraph search procedure enumerating `K^p_q` subgraphs on the local box
`edgeLocalBox G v u` across at most two neighbors `u ∈ (G.neighborFinset v).toList.take 2`. -/
noncomputable def findKpqNaive (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p q : ℕ) (v : V) : Finset (G.EquipartiteSubgraph p q) :=
  ((G.neighborFinset v).toList.take 2).toFinset.biUnion fun u ↦ findKpqEdgeLocal G p q v u

/-- Definitional unfolding of `findKpqNaive`. -/
theorem findKpqNaive_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p q : ℕ) (v : V) :
    findKpqNaive G p q v =
      ((G.neighborFinset v).toList.take 2).toFinset.biUnion fun u ↦
        findKpqEdgeLocal G p q v u := by rfl

private lemma take_two_pair_of_two_le {s : Finset V} (hs : 2 ≤ s.card) :
    ∃ u₁ u₂ : V, u₁ ∈ s ∧ u₂ ∈ s ∧ u₁ ≠ u₂ ∧ s.toList.take 2 = [u₁, u₂] := by
  have hlen : (s.toList.take 2).length = 2 := by
    rw [List.length_take, Finset.length_toList]; omega
  have hnd : (s.toList.take 2).Nodup := s.nodup_toList.take
  match heq : s.toList.take 2 with
  | [a, b] =>
    rw [heq] at hnd
    exact ⟨a, b, Finset.mem_toList.mp (List.mem_of_mem_take (by rw [heq]; simp)),
      Finset.mem_toList.mp (List.mem_of_mem_take (by rw [heq]; simp)),
      by simpa using (List.nodup_cons.mp hnd).1, rfl⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp [heq] at hlen

/-- Soundness, completeness, and `O(t^2)` local-box size bounds for `findKpqNaive`: in any
`((p - 1) * q)`-bounded graph `G` with `2 ≤ (p - 1) * q`, `findKpqNaive G p q v` returns all and
only the `K^p_q` subgraphs of `G` containing `v`, inspecting at most `2` neighbors of `v` with
each local box of size at most `2 * ((p - 1) * q + 1)` and pair table at most
`4 * ((p - 1) * q + 1) ^ 2`. -/
theorem lem_find_kpq_naive {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {p q : ℕ} (hG : IsBoundedGraph G ((p - 1) * q)) (ht : 2 ≤ (p - 1) * q) (v : V) :
    (∀ H : G.EquipartiteSubgraph p q, H ∈ findKpqNaive G p q v ↔ v ∈ H.verts) ∧
    ((G.neighborFinset v).toList.take 2).length ≤ 2 ∧
    ∀ u ∈ (G.neighborFinset v).toList.take 2,
      (edgeLocalBox G v u).card ≤ 2 * ((p - 1) * q + 1) ∧
      (edgeLocalBox G v u ×ˢ edgeLocalBox G v u).card ≤ 4 * ((p - 1) * q + 1) ^ 2 := by
  refine ⟨fun H ↦ ?_, List.length_take_le 2 _, fun u _ ↦
    ⟨card_edgeLocalBox_le hG v u, card_product_edgeLocalBox_le hG v u⟩⟩
  rw [findKpqNaive_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, _, hH⟩
    exact (Finset.mem_filter.mp hH).2
  · intro hv
    have hdeg := degree_ge_of_mem_kpq hv
    obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, htake⟩ := take_two_pair_of_two_le (s := G.neighborFinset v)
      (by rw [G.card_neighborFinset_eq_degree]; omega)
    obtain ⟨u, huL, hvu⟩ : ∃ u ∈ (G.neighborFinset v).toList.take 2, s(v, u) ∈ H.edges :=
      (kpq_contains_one_of_two_edges hG hv ((G.mem_neighborFinset v u₁).mp hu₁)
        ((G.mem_neighborFinset v u₂).mp hu₂) hu₁₂).elim
        (fun h ↦ ⟨u₁, by rw [htake]; simp, h⟩)
        (fun h ↦ ⟨u₂, by rw [htake]; simp, h⟩)
    have hsub := verts_subset_closedEdgeNeighborhood hvu
    refine ⟨u, List.mem_toFinset.mpr huL, Finset.mem_filter.mpr ⟨?_, hv⟩⟩
    exact Finset.mem_image.mpr ⟨restrictInduceKpq H hsub, Finset.mem_univ _,
      liftInduceKpq_restrictInduceKpq H hsub⟩

/-- Boolean check that `(G.induce (S : Set V))ᶜ` has empty edge set (`S` is a clique in `G`). -/
def isComplEmptyOn (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : Bool :=
  decide (∀ y : ↥(S : Set V), ∀ z : ↥(S : Set V), ¬ (G.induce (S : Set V))ᶜ.Adj y z)

/-- Boolean check that every edge of `(G.induce (S : Set V))ᶜ` is incident to `x` (`S.erase x` is
a clique in `G`). -/
def isComplStarCenterOn (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (x : V) : Bool :=
  decide (∀ y : ↥(S : Set V), ∀ z : ↥(S : Set V),
    (G.induce (S : Set V))ᶜ.Adj y z → (y : V) = x ∨ (z : V) = x)

/-- Edge-level complement-star search returning all `(t + 1)`-clique vertex sets containing an
edge `(v, u)` by inspecting `Γ := edgeGamma G v u` and `A := insert v (insert u Γ)`. -/
def findKtEdgeStar (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (t : ℕ) (v u : V) : Finset (Finset V) :=
  if G.Adj v u then
    let Γ := edgeGamma G v u
    let A := insert v (insert u Γ)
    if Γ.card = t - 1 then
      if isComplEmptyOn G A then {A} else ∅
    else if Γ.card = t then
      if isComplEmptyOn G A then
        Γ.image fun x ↦ A.erase x
      else
        (Γ.filter fun x ↦ isComplStarCenterOn G A x).image fun x ↦ A.erase x
    else ∅
  else ∅

private lemma isComplEmptyOn_eq_true_iff {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} :
    isComplEmptyOn G S = true ↔ G.IsClique (S : Set V) := by
  rw [isComplEmptyOn, decide_eq_true_iff]
  constructor
  · intro h a ha b hb hab
    by_contra hnadj
    exact h ⟨a, ha⟩ ⟨b, hb⟩ ⟨fun heq ↦ hab (congrArg Subtype.val heq), hnadj⟩
  · intro h y z hyz
    exact hyz.2 (h y.2 z.2 (fun heq ↦ hyz.1 (Subtype.ext heq)))

private lemma isComplStarCenterOn_eq_true_iff {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {S : Finset V} {x : V} :
    isComplStarCenterOn G S x = true ↔ G.IsClique ((S.erase x : Finset V) : Set V) := by
  rw [isComplStarCenterOn, decide_eq_true_iff]
  constructor
  · intro h a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_erase] at ha hb
    by_contra hnadj
    rcases h ⟨a, ha.2⟩ ⟨b, hb.2⟩ ⟨fun heq ↦ hab (congrArg Subtype.val heq), hnadj⟩ with hax | hbx
    · exact ha.1 hax
    · exact hb.1 hbx
  · intro h y z hyz
    by_contra hnot; push Not at hnot
    have hy : (y : V) ∈ (S.erase x : Finset V) := Finset.mem_erase.mpr ⟨hnot.1, y.2⟩
    have hz : (z : V) ∈ (S.erase x : Finset V) := Finset.mem_erase.mpr ⟨hnot.2, z.2⟩
    exact hyz.2 (h hy hz (fun heq ↦ hyz.1 (Subtype.ext heq)))

private lemma card_insert_endpoints_edgeGamma {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v u : V} (hadj : G.Adj v u) :
    (insert v (insert u (edgeGamma G v u))).card = (edgeGamma G v u).card + 2 := by
  obtain ⟨hv, hu⟩ := endpoints_notMem_edgeGamma G v u
  have hvu : v ≠ u := G.ne_of_adj hadj
  rw [Finset.card_insert_of_notMem (by simp [hvu, hv]), Finset.card_insert_of_notMem hu]

private lemma findKtEdgeStar_of_card_eq_sub_one {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} {v u : V} (hadj : G.Adj v u)
    (hc : (edgeGamma G v u).card = t - 1) :
    findKtEdgeStar G t v u =
      if isComplEmptyOn G (insert v (insert u (edgeGamma G v u))) then
        {insert v (insert u (edgeGamma G v u))}
      else ∅ := by
  unfold findKtEdgeStar
  simp only [hadj, ↓reduceIte, hc]

private lemma findKtEdgeStar_of_card_eq {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {v u : V} (hadj : G.Adj v u)
    (hc : (edgeGamma G v u).card = t) :
    findKtEdgeStar G t v u =
      ((edgeGamma G v u).filter fun x ↦
        isComplStarCenterOn G (insert v (insert u (edgeGamma G v u))) x).image
          fun x ↦ (insert v (insert u (edgeGamma G v u))).erase x := by
  have hne : t ≠ t - 1 := by omega
  unfold findKtEdgeStar
  simp only [hadj, ↓reduceIte, hc, hne]
  split_ifs with hem
  · congr 1
    ext x
    rw [Finset.mem_filter]
    refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun h ↦ h.1⟩
    exact isComplStarCenterOn_eq_true_iff.mpr
      ((isComplEmptyOn_eq_true_iff.mp hem).subset
        (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
  · rfl

/-- When `Γ := edgeGamma G v u` has size `t` and `A := insert v (insert u Γ)` is not a
`(t + 2)`-clique, `findKtEdgeStar G t v u` returns at most `2` cliques (at most two star centers
in `(G.induce A)ᶜ`). -/
theorem findKtEdgeStar_nonClique_card_le_two {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {v u : V} (hadj : G.Adj v u)
    (hΓ : (edgeGamma G v u).card = t)
    (hnot : ¬ G.IsNClique (t + 2) (insert v (insert u (edgeGamma G v u)))) :
    (findKtEdgeStar G t v u).card ≤ 2 := by
  rw [findKtEdgeStar_of_card_eq ht hadj hΓ]
  set Γ := edgeGamma G v u
  set A := insert v (insert u Γ)
  have hAcard : A.card = t + 2 := by rw [card_insert_endpoints_edgeGamma hadj, hΓ]
  have hnot_empty : isComplEmptyOn G A ≠ true := fun he ↦
    hnot ⟨isComplEmptyOn_eq_true_iff.mp he, hAcard⟩
  have hex : ∃ y z : ↥(A : Set V), (G.induce (A : Set V))ᶜ.Adj y z := by
    by_contra hall; push Not at hall
    exact hnot_empty (by simp [isComplEmptyOn, hall])
  obtain ⟨y₀, z₀, hyz₀⟩ := hex
  have hsub : (Γ.filter fun x ↦ isComplStarCenterOn G A x) ⊆ {(y₀ : V), (z₀ : V)} := by
    intro x hx
    obtain ⟨hxΓ, hstar⟩ := Finset.mem_filter.mp hx
    have hcliq : G.IsNClique (t + 1) (A.erase x) :=
      ⟨isComplStarCenterOn_eq_true_iff.mp hstar,
        by rw [Finset.card_erase_of_mem (by simp [A, hxΓ]), hAcard]; omega⟩
    let H : G.EquipartiteSubgraph (t + 1) 1 := (EquipartiteSubgraph.cliqueEquiv ht).symm
      ⟨A.erase x, hcliq⟩
    have hHverts : H.verts = A.erase x := EquipartiteSubgraph.cliqueEquiv_symm_verts ht _
    have hx_sdiff : x ∈ A \ H.verts := by
      rw [hHverts, Finset.mem_sdiff]; exact ⟨by simp [A, hxΓ], Finset.notMem_erase x A⟩
    rcases obs_cliques_kt_stars hAcard (hHverts ▸ Finset.erase_subset x A) hx_sdiff hyz₀ with
      rfl | rfl <;> simp
  exact Finset.card_image_le.trans ((Finset.card_le_card hsub).trans Finset.card_le_two)

/-- Soundness of `findKtEdgeStar` without degree assumptions: every returned vertex set is a
`(t + 1)`-clique containing `v` and `u`. -/
theorem findKtEdgeStar_sound {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) {v u : V} {S : Finset V} (hS : S ∈ findKtEdgeStar G t v u) :
    G.IsNClique (t + 1) S ∧ v ∈ S ∧ u ∈ S := by
  by_cases hadj : G.Adj v u
  · by_cases hc1 : (edgeGamma G v u).card = t - 1
    · rw [findKtEdgeStar_of_card_eq_sub_one hadj hc1] at hS
      split_ifs at hS with hem
      · obtain rfl := Finset.mem_singleton.mp hS
        refine ⟨⟨isComplEmptyOn_eq_true_iff.mp hem, ?_⟩, by simp, by simp⟩
        rw [card_insert_endpoints_edgeGamma hadj, hc1]; omega
      · exact False.elim (Finset.notMem_empty S hS)
    · by_cases hc2 : (edgeGamma G v u).card = t
      · rw [findKtEdgeStar_of_card_eq ht hadj hc2] at hS
        obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨hxΓ, hstar⟩ := Finset.mem_filter.mp hxf
        obtain ⟨hvΓ, huΓ⟩ := endpoints_notMem_edgeGamma G v u
        refine ⟨⟨isComplStarCenterOn_eq_true_iff.mp hstar, ?_⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ hvΓ (h ▸ hxΓ), by simp⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ huΓ (h ▸ hxΓ), by simp⟩⟩
        rw [Finset.card_erase_of_mem (by simp [hxΓ]), card_insert_endpoints_edgeGamma hadj, hc2]
        omega
      · unfold findKtEdgeStar at hS
        simp only [hadj, ↓reduceIte, hc1, hc2] at hS
        exact False.elim (Finset.notMem_empty S hS)
  · unfold findKtEdgeStar at hS
    simp only [hadj, ↓reduceIte] at hS
    exact False.elim (Finset.notMem_empty S hS)

/-- Exact characterization of `findKtEdgeStar` in a `t`-bounded graph: for `1 ≤ t` and
`G.Adj v u`, `S ∈ findKtEdgeStar G t v u` iff `S` is a `(t + 1)`-clique containing `v` and `u`. -/
theorem mem_findKtEdgeStar_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (hG : IsBoundedGraph G t) {v u : V}
    (hadj : G.Adj v u) (S : Finset V) :
    S ∈ findKtEdgeStar G t v u ↔ G.IsNClique (t + 1) S ∧ v ∈ S ∧ u ∈ S := by
  refine ⟨findKtEdgeStar_sound ht, fun ⟨hcliq, hvS, huS⟩ ↦ ?_⟩
  set Γ := edgeGamma G v u
  set A := insert v (insert u Γ)
  have hvu : v ≠ u := G.ne_of_adj hadj
  have hS_sub_Γ : (S.erase v).erase u ⊆ Γ := fun w hw ↦ by
    rw [Finset.mem_erase] at hw
    obtain ⟨hwu, hwv'⟩ := hw
    obtain ⟨hwv, hwS⟩ := Finset.mem_erase.mp hwv'
    exact (mem_commonNeighbors (G := G)).mpr
      ⟨hcliq.isClique hvS hwS hwv.symm, hcliq.isClique huS hwS hwu.symm⟩
  have hS_sub_A : S ⊆ A := fun w hw ↦ by
    by_cases hwv : w = v
    · simp [A, hwv]
    · by_cases hwu : w = u
      · simp [A, hwu]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (hS_sub_Γ (Finset.mem_erase.mpr ⟨hwu, Finset.mem_erase.mpr ⟨hwv, hw⟩⟩)))
  have hΓ_ge : t - 1 ≤ Γ.card := by
    have hc : ((S.erase v).erase u).card = t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu.symm, huS⟩),
        Finset.card_erase_of_mem hvS, hcliq.card_eq]
      omega
    exact hc ▸ Finset.card_le_card hS_sub_Γ
  have hΓ_le : Γ.card ≤ t := by
    have hle := edgeGamma_card_add_le hG hadj
    change Γ.card + (edgeGammaLeft G v u).card ≤ t at hle; omega
  rcases (by omega : Γ.card = t - 1 ∨ Γ.card = t) with hc1 | hc2
  · have hAcard : A.card = t + 1 := by rw [card_insert_endpoints_edgeGamma hadj, hc1]; omega
    have hSA : S = insert v (insert u (edgeGamma G v u)) :=
      Finset.eq_of_subset_of_card_le hS_sub_A (by rw [hAcard, hcliq.card_eq])
    rw [findKtEdgeStar_of_card_eq_sub_one hadj hc1, ← hSA,
      isComplEmptyOn_eq_true_iff.mpr hcliq.isClique]
    simp
  · rw [findKtEdgeStar_of_card_eq ht hadj hc2]
    have hAcard : A.card = t + 2 := by rw [card_insert_endpoints_edgeGamma hadj, hc2]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hS_sub_A, hAcard, hcliq.card_eq]; omega)
    obtain ⟨hxA, hxNotS⟩ := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)
    have hxΓ : x ∈ Γ := by
      rcases Finset.mem_insert.mp hxA with rfl | hx'
      · exact absurd hvS hxNotS
      · rcases Finset.mem_insert.mp hx' with rfl | hxΓ
        · exact absurd huS hxNotS
        · exact hxΓ
    have hAer : A.erase x = S := by
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
        (by rw [Finset.card_erase_of_mem hxA, hAcard, hcliq.card_eq]; omega)
      obtain ⟨hwx, hwA⟩ := Finset.mem_erase.mp hw
      by_contra hwNotS
      have hw_sd : w ∈ A \ S := Finset.mem_sdiff.mpr ⟨hwA, hwNotS⟩
      rw [hx, Finset.mem_singleton] at hw_sd
      exact hwx hw_sd
    have hstar : isComplStarCenterOn G A x = true := by
      rw [isComplStarCenterOn_eq_true_iff, hAer]; exact hcliq.isClique
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxΓ, hstar⟩, hAer⟩

/-- Vertex-level complement-star `(t + 1)`-clique search procedure inspecting at most two
neighbors `u ∈ (G.neighborFinset v).toList.take 2` via `findKtEdgeStar` and converting each found
clique to `G.EquipartiteSubgraph (t + 1) 1`. -/
noncomputable def findKtViaComplementStar (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (t : ℕ) (v : V) : Finset (G.EquipartiteSubgraph (t + 1) 1) :=
  if ht : 1 ≤ t then
    let sets := ((G.neighborFinset v).toList.take 2).toFinset.biUnion fun u ↦
      findKtEdgeStar G t v u
    sets.attach.image fun S ↦
      (EquipartiteSubgraph.cliqueEquiv ht).symm ⟨S.1, by
        obtain ⟨u, _, hSu⟩ := Finset.mem_biUnion.mp S.2
        exact (findKtEdgeStar_sound ht hSu).1⟩
  else ∅

/-- In any `t`-bounded graph `G` with `2 ≤ t`, `findKtViaComplementStar G t v` finds all and only
the `(t + 1)`-cliques (`G.EquipartiteSubgraph (t + 1) 1`) containing `v`. -/
theorem findKtViaComplementStar_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) (hG : IsBoundedGraph G t) (v : V)
    (H : G.EquipartiteSubgraph (t + 1) 1) :
    H ∈ findKtViaComplementStar G t v ↔ v ∈ H.verts := by
  have ht1 : 1 ≤ t := by omega
  simp only [findKtViaComplementStar, ht1, ↓reduceDIte, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [EquipartiteSubgraph.cliqueEquiv_symm_verts]
    obtain ⟨u, _, hSu⟩ := Finset.mem_biUnion.mp hS
    exact (findKtEdgeStar_sound ht1 hSu).2.1
  · intro hv
    have hG' : IsBoundedGraph G (((t + 1) - 1) * 1) := by simpa using hG
    have hdeg := degree_ge_of_mem_kpq hv
    obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, htake⟩ := take_two_pair_of_two_le (s := G.neighborFinset v)
      (by rw [G.card_neighborFinset_eq_degree]; omega)
    obtain ⟨u, huL, hvu⟩ : ∃ u ∈ (G.neighborFinset v).toList.take 2, s(v, u) ∈ H.edges :=
      (kpq_contains_one_of_two_edges hG' hv ((G.mem_neighborFinset v u₁).mp hu₁)
        ((G.mem_neighborFinset v u₂).mp hu₂) hu₁₂).elim
        (fun h ↦ ⟨u₁, by rw [htake]; simp, h⟩)
        (fun h ↦ ⟨u₂, by rw [htake]; simp, h⟩)
    have hcliq : G.IsNClique (t + 1) H.verts := by
      have hc := (H.cliqueEquiv ht1).2
      rwa [EquipartiteSubgraph.cliqueEquiv_apply_coe] at hc
    have huH : u ∈ H.verts :=
      EquipartiteSubgraph.mem_verts_of_mem_edges hvu (Sym2.mem_mk_right v u)
    have hmem : H.verts ∈ ((G.neighborFinset v).toList.take 2).toFinset.biUnion
        (fun w ↦ findKtEdgeStar G t v w) :=
      Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huL,
        (mem_findKtEdgeStar_iff ht1 hG (H.adj_of_mk_mem_edges hvu) H.verts).mpr
          ⟨hcliq, hv, huH⟩⟩
    refine ⟨H.verts, hmem, ?_⟩
    apply (EquipartiteSubgraph.cliqueEquiv ht1 (G := G)).injective
    ext x
    simp [EquipartiteSubgraph.cliqueEquiv_apply_coe]

end LocalSubgraphEnumeration

/-! ### 2. Pairwise Vertex-Disjointness of Uncovered Forbidden Subgraphs -/

section UncoveredDisjointness

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma mem_coTMatching_of_uncovered_extra_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    {p q : ℕ} (hG : IsBoundedGraph G ((p - 1) * q)) {Mbar : Finset (Sym2 V)}
    (hMbar : G.IsCoTMatching ((p - 1) * q) Mbar) {H : G.EquipartiteSubgraph p q}
    (hunc : H.edges ∩ Mbar = ∅) {v : V} (hv : v ∈ H.verts) {e₀ : Sym2 V}
    (he₀G : e₀ ∈ G.edgeFinset) (hve₀ : v ∈ e₀) (he₀NotH : e₀ ∉ H.edges) :
    G.degree v = (p - 1) * q + 1 ∧ e₀ ∈ Mbar := by
  set incG := G.edgeFinset.filter fun e ↦ v ∈ e
  set incH := H.edges.filter fun e ↦ v ∈ e
  have hincG_card : incG.card = G.degree v := by
    rw [← SimpleGraph.edgeDegree_def, G.edgeDegree_edgeFinset]
  have hincH_card : incH.card = (p - 1) * q := H.degree_in_edges hv
  have hins_sub : insert e₀ incH ⊆ incG :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨he₀G, hve₀⟩)
      (Finset.filter_subset_filter _ H.edges_subset_edgeFinset)
  have he₀_not_incH : e₀ ∉ incH := fun h ↦ he₀NotH (Finset.mem_filter.mp h).1
  have hins_card : (insert e₀ incH).card = (p - 1) * q + 1 := by
    rw [Finset.card_insert_of_notMem he₀_not_incH, hincH_card]
  have hdeg_le := (isBoundedGraph_iff G ((p - 1) * q)).mp hG v
  have hdeg_ge : (p - 1) * q + 1 ≤ G.degree v := by
    rw [← hins_card, ← hincG_card]; exact Finset.card_le_card hins_sub
  have hdeg_eq : G.degree v = (p - 1) * q + 1 := by omega
  have hinc_eq : incG = insert e₀ incH :=
    (Finset.eq_of_subset_of_card_le hins_sub (by rw [hincG_card, hdeg_eq, hins_card])).symm
  obtain ⟨hMsub, hco_deg⟩ :=
    (SimpleGraph.isCoTMatching_iff_of_degree_le G ((isBoundedGraph_iff G _).mp hG) Mbar).mp hMbar
  obtain ⟨e₁, he₁M, hve₁⟩ := edgeDegree_pos_iff.mp (hco_deg v hdeg_eq)
  have he₁_inc : e₁ ∈ insert e₀ incH := hinc_eq ▸ Finset.mem_filter.mpr ⟨hMsub he₁M, hve₁⟩
  rcases Finset.mem_insert.mp he₁_inc with rfl | he₁H
  · exact ⟨hdeg_eq, he₁M⟩
  · exact False.elim (Finset.notMem_empty e₁
      (hunc ▸ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he₁H).1, he₁M⟩))

/-- In a `((p - 1) * q)`-bounded graph `G` with `3 ≤ (p - 1) * q`, any two distinct `K^p_q`
subgraphs `H₁ ≠ H₂` that are both uncovered by a co-`((p - 1) * q)`-matching `Mbar` are
vertex-disjoint. -/
theorem uncovered_kpq_pairwiseDisjoint {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (ht : 3 ≤ (p - 1) * q) (hG : IsBoundedGraph G ((p - 1) * q)) {Mbar : Finset (Sym2 V)}
    (hMbar : G.IsCoTMatching ((p - 1) * q) Mbar) {H₁ H₂ : G.EquipartiteSubgraph p q}
    (hne : H₁ ≠ H₂) (hunc₁ : H₁.edges ∩ Mbar = ∅) (hunc₂ : H₂.edges ∩ Mbar = ∅) :
    Disjoint H₁.verts H₂.verts := by
  by_contra hnot
  obtain ⟨w₀, hw₀₁, hw₀₂⟩ := Finset.not_disjoint_iff.mp hnot
  have hov : (H₁.verts ∩ H₂.verts).Nonempty := ⟨w₀, Finset.mem_inter.mpr ⟨hw₀₁, hw₀₂⟩⟩
  by_cases hveq : H₁.verts = H₂.verts
  · have he_ne : H₁.edges ≠ H₂.edges := fun h ↦ hne (EquipartiteSubgraph.ext_edges.mpr h)
    have he_card : H₁.edges.card = H₂.edges.card := by
      have h1 := H₁.two_mul_card_edges; have h2 := H₂.two_mul_card_edges; omega
    have hnot_sub : ¬ H₂.edges ⊆ H₁.edges := fun hsub ↦
      he_ne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨e₀, he₀₂, he₀₁⟩ := Finset.not_subset.mp hnot_sub
    induction e₀ using Sym2.ind with
    | _ a b =>
      have ha₁ : a ∈ H₁.verts :=
        hveq ▸ EquipartiteSubgraph.mem_verts_of_mem_edges he₀₂ (Sym2.mem_mk_left a b)
      have he₀M := (mem_coTMatching_of_uncovered_extra_edge hG hMbar hunc₁ ha₁
        (H₂.edges_subset_edgeFinset he₀₂) (Sym2.mem_mk_left a b) he₀₁).2
      exact Finset.notMem_empty s(a, b) (hunc₂ ▸ Finset.mem_inter.mpr ⟨he₀₂, he₀M⟩)
  · have hnot_sub : ¬ H₂.verts ⊆ H₁.verts := fun hsub ↦
      hveq (Finset.eq_of_subset_of_card_le hsub (by rw [H₁.card_verts, H₂.card_verts])).symm
    obtain ⟨u₂, hu₂H₂, hu₂NotH₁⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨d₂, hd₂, hu₂d₂⟩ := EquipartiteSubgraph.mem_verts.mp hu₂H₂
    have hsdiff_le : (H₁.verts \ H₂.verts).card ≤ 2 := by
      by_cases hp3 : 3 ≤ p
      · exact (card_sdiff_kpq_le_one_of_three_le hp3 hG hov).trans (by decide)
      · have hp2 : p = 2 := by have := H₁.two_le; omega
        subst hp2
        exact card_sdiff_kpq_le_two_of_two (by omega) (by simpa using hG) hov
    have hinter_ge : p * q - 2 ≤ (H₁.verts ∩ H₂.verts).card := by
      have := Finset.card_sdiff_add_card_inter H₁.verts H₂.verts
      rw [H₁.card_verts] at this; omega
    have hd₂_inter_le : ((H₁.verts ∩ H₂.verts) ∩ d₂).card ≤ q - 1 := by
      have hsub : (H₁.verts ∩ H₂.verts) ∩ d₂ ⊆ d₂.erase u₂ := fun x hx ↦ by
        obtain ⟨hx₁₂, hxd⟩ := Finset.mem_inter.mp hx
        obtain ⟨hx₁, _⟩ := Finset.mem_inter.mp hx₁₂
        exact Finset.mem_erase.mpr ⟨fun h ↦ hu₂NotH₁ (h ▸ hx₁), hxd⟩
      exact (Finset.card_le_card hsub).trans
        (by rw [Finset.card_erase_of_mem hu₂d₂, H₂.card_mem d₂ hd₂])
    have hpq_split : p * q = (p - 1) * q + q := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by have := H₁.two_le; omega)]
    obtain ⟨v, hv⟩ : ((H₁.verts ∩ H₂.verts) \ d₂).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter (H₁.verts ∩ H₂.verts) d₂; omega)
    obtain ⟨hv_inter, hvNotd₂⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv_inter
    obtain ⟨d₁, hd₁, hvd₁⟩ := EquipartiteSubgraph.mem_verts.mp hv₂
    have he₀₂ : s(v, u₂) ∈ H₂.edges := EquipartiteSubgraph.mk_mem_edges.mpr
      ⟨d₁, hd₁, d₂, hd₂, fun h ↦ hvNotd₂ (h ▸ hvd₁), hvd₁, hu₂d₂⟩
    have he₀₁ : s(v, u₂) ∉ H₁.edges := fun h ↦
      hu₂NotH₁ (EquipartiteSubgraph.mem_verts_of_mem_edges h (Sym2.mem_mk_right v u₂))
    have he₀M := (mem_coTMatching_of_uncovered_extra_edge hG hMbar hunc₁ hv₁
      (H₂.edges_subset_edgeFinset he₀₂) (Sym2.mem_mk_left v u₂) he₀₁).2
    exact Finset.notMem_empty s(v, u₂) (hunc₂ ▸ Finset.mem_inter.mpr ⟨he₀₂, he₀M⟩)

omit [Fintype V] in
private lemma not_isCoveredBy_iff_inter_eq_empty {G : SimpleGraph V} {t : ℕ}
    {F : ForbiddenRestricted G t} {M : Finset (Sym2 V)} :
    ¬ F.IsCoveredBy M ↔ F.edges ∩ M = ∅ := by
  rw [ForbiddenRestricted.isCoveredBy_iff, Finset.eq_empty_iff_forall_notMem]
  push Not
  exact ⟨fun h e he ↦ h e (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp he).2,
    fun h e heF heM ↦ h e (Finset.mem_inter.mpr ⟨heF, heM⟩)⟩

omit [Fintype V] in
/-- Decidability of `ForbiddenRestricted.IsCoveredBy` for a finite edge set `M`. -/
scoped instance instDecidablePredIsCoveredBy {G : SimpleGraph V} {t : ℕ} (M : Finset (Sym2 V)) :
    DecidablePred fun F : ForbiddenRestricted G t ↦ F.IsCoveredBy M :=
  fun F ↦ inferInstanceAs (Decidable (F.edges ∩ M).Nonempty)

private lemma uncovered_kt_ktt_disjoint {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : 3 ≤ t) (hG : IsBoundedGraph G t) {Mbar : Finset (Sym2 V)}
    (hMbar : G.IsCoTMatching t Mbar) {H₁ : G.EquipartiteSubgraph (t + 1) 1}
    {H₂ : G.EquipartiteSubgraph 2 t} (hunc₁ : H₁.edges ∩ Mbar = ∅)
    (hunc₂ : H₂.edges ∩ Mbar = ∅) :
    Disjoint H₁.verts H₂.verts := by
  by_contra hnot
  obtain ⟨w₀, hw₀₁, hw₀₂⟩ := Finset.not_disjoint_iff.mp hnot
  have hov : (H₁.verts ∩ H₂.verts).Nonempty := ⟨w₀, Finset.mem_inter.mpr ⟨hw₀₁, hw₀₂⟩⟩
  obtain ⟨rfl, hsub, _⟩ := cliques_kt_ktt_overlap ht hG hov
  have h1card : H₁.verts.card = 4 := H₁.card_verts
  have h2card : H₂.verts.card = 6 := H₂.card_verts
  obtain ⟨u₂, hu₂⟩ : (H₂.verts \ H₁.verts).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_sdiff_of_subset hsub, h2card, h1card]; decide)
  obtain ⟨hu₂H₂, hu₂NotH₁⟩ := Finset.mem_sdiff.mp hu₂
  obtain ⟨d₂, hd₂, hu₂d₂⟩ := EquipartiteSubgraph.mem_verts.mp hu₂H₂
  have hd₂_card : d₂.card = 3 := H₂.card_mem d₂ hd₂
  obtain ⟨v, hv⟩ : (H₁.verts \ d₂).Nonempty := Finset.card_pos.mp (by
    have := Finset.le_card_sdiff d₂ H₁.verts; omega)
  obtain ⟨hv₁, hvNotd₂⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨d₁, hd₁, hvd₁⟩ := EquipartiteSubgraph.mem_verts.mp (hsub hv₁)
  have he₀₂ : s(v, u₂) ∈ H₂.edges := EquipartiteSubgraph.mk_mem_edges.mpr
    ⟨d₁, hd₁, d₂, hd₂, fun h ↦ hvNotd₂ (h ▸ hvd₁), hvd₁, hu₂d₂⟩
  have he₀₁ : s(v, u₂) ∉ H₁.edges := fun h ↦
    hu₂NotH₁ (EquipartiteSubgraph.mem_verts_of_mem_edges h (Sym2.mem_mk_right v u₂))
  have he₀M := (mem_coTMatching_of_uncovered_extra_edge (by simpa using hG) (by simpa using hMbar)
    hunc₁ hv₁ (H₂.edges_subset_edgeFinset he₀₂) (Sym2.mem_mk_left v u₂) he₀₁).2
  exact Finset.notMem_empty s(v, u₂) (hunc₂ ▸ Finset.mem_inter.mpr ⟨he₀₂, he₀M⟩)

/-- In a `t`-bounded graph `G` with `3 ≤ t`, any two distinct forbidden restricted subgraphs
`F₁ ≠ F₂ : ForbiddenRestricted G t` both uncovered by a co-`t`-matching `Mbar` are
vertex-disjoint. -/
theorem uncovered_forbiddenRestricted_pairwiseDisjoint {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} (ht : 3 ≤ t) (hG : IsBoundedGraph G t) {Mbar : Finset (Sym2 V)}
    (hMbar : G.IsCoTMatching t Mbar) {F₁ F₂ : ForbiddenRestricted G t} (hne : F₁ ≠ F₂)
    (hunc₁ : ¬ F₁.IsCoveredBy Mbar) (hunc₂ : ¬ F₂.IsCoveredBy Mbar) :
    Disjoint F₁.verts F₂.verts := by
  rw [not_isCoveredBy_iff_inter_eq_empty] at hunc₁ hunc₂
  cases F₁ with
  | kt H₁ =>
    cases F₂ with
    | kt H₂ =>
      exact uncovered_kpq_pairwiseDisjoint (by simpa using ht) (by simpa using hG)
        (by simpa using hMbar) (fun h ↦ hne (congrArg ForbiddenRestricted.kt h)) hunc₁ hunc₂
    | ktt H₂ =>
      exact uncovered_kt_ktt_disjoint ht hG hMbar hunc₁ hunc₂
  | ktt H₁ =>
    cases F₂ with
    | kt H₂ =>
      exact (uncovered_kt_ktt_disjoint ht hG hMbar hunc₂ hunc₁).symm
    | ktt H₂ =>
      exact uncovered_kpq_pairwiseDisjoint (by simpa using ht) (by simpa using hG)
        (by simpa using hMbar) (fun h ↦ hne (congrArg ForbiddenRestricted.ktt h)) hunc₁ hunc₂

/-- Linear vertex and edge cardinality bounds on the number of `K^p_q` subgraphs left uncovered by
a co-`((p - 1) * q)`-matching `Mbar` in a `((p - 1) * q)`-bounded graph (`3 ≤ (p - 1) * q`). -/
theorem uncovered_kpq_card_le {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (ht : 3 ≤ (p - 1) * q) (hG : IsBoundedGraph G ((p - 1) * q)) {Mbar : Finset (Sym2 V)}
    (hMbar : G.IsCoTMatching ((p - 1) * q) Mbar) :
    let t := (p - 1) * q
    let U := (Finset.univ : Finset (G.EquipartiteSubgraph p q)).filter fun H ↦ H.edges ∩ Mbar = ∅
    U.card ≤ Fintype.card V / t ∧ U.card ≤ 2 * G.edgeFinset.card / (t * t) := by
  set t := (p - 1) * q
  set U := (Finset.univ : Finset (G.EquipartiteSubgraph p q)).filter fun H ↦ H.edges ∩ Mbar = ∅
  have hdisjV : (U : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint
      EquipartiteSubgraph.verts := fun H₁ h₁ H₂ h₂ hne ↦
    uncovered_kpq_pairwiseDisjoint ht hG hMbar hne
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hdisjE : (U : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint
      (fun H : G.EquipartiteSubgraph p q ↦ H.edges) := fun H₁ h₁ H₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.disjoint_left.mp (hdisjV h₁ h₂ hne)
          (EquipartiteSubgraph.mem_verts_of_mem_edges he₁ (Sym2.mem_mk_left a b))
          (EquipartiteSubgraph.mem_verts_of_mem_edges he₂ (Sym2.mem_mk_left a b))
  have ht_le_pq : ∀ _ : G.EquipartiteSubgraph p q, t ≤ p * q := fun _ ↦
    Nat.mul_le_mul_right q (Nat.sub_le p 1)
  have hv_bound : U.card * t ≤ Fintype.card V := by
    calc U.card * t
        = ∑ _ ∈ U, t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ H ∈ U, H.verts.card := Finset.sum_le_sum fun H _ ↦ by
          rw [H.card_verts]; exact ht_le_pq H
      _ = (U.biUnion EquipartiteSubgraph.verts).card := (Finset.card_biUnion hdisjV).symm
      _ ≤ Fintype.card V := (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
  have he_bound : U.card * (t * t) ≤ 2 * G.edgeFinset.card := by
    calc U.card * (t * t)
        = ∑ _ ∈ U, t * t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ H ∈ U, 2 * H.edges.card := Finset.sum_le_sum fun H _ ↦ by
          rw [H.two_mul_card_edges]; exact Nat.mul_le_mul_right t (ht_le_pq H)
      _ = 2 * (U.biUnion fun H ↦ H.edges).card := by
          rw [← Finset.mul_sum, Finset.card_biUnion hdisjE]
      _ ≤ 2 * G.edgeFinset.card := Nat.mul_le_mul_left 2 (Finset.card_le_card
          (Finset.biUnion_subset.mpr fun H _ ↦ H.edges_subset_edgeFinset))
  have ht_pos : 0 < t := by omega
  exact ⟨(Nat.le_div_iff_mul_le ht_pos).mpr hv_bound,
    (Nat.le_div_iff_mul_le (Nat.mul_pos ht_pos ht_pos)).mpr he_bound⟩

/-- Linear vertex (`|V| / t`) and edge (`2|E| / t^2`) cardinality bounds on the number of
forbidden restricted subgraphs left uncovered by a co-`t`-matching `Mbar` in a `t`-bounded graph
(`3 ≤ t`). -/
theorem uncovered_forbiddenRestricted_card_le {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : 3 ≤ t) (hG : IsBoundedGraph G t) {Mbar : Finset (Sym2 V)}
    (hMbar : G.IsCoTMatching t Mbar) :
    let U := (Finset.univ : Finset (ForbiddenRestricted G t)).filter fun F ↦ ¬ F.IsCoveredBy Mbar
    U.card ≤ Fintype.card V / t ∧ U.card ≤ 2 * G.edgeFinset.card / (t * t) := by
  set U := (Finset.univ : Finset (ForbiddenRestricted G t)).filter fun F ↦ ¬ F.IsCoveredBy Mbar
  have hdisjV : (U : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts :=
    fun F₁ h₁ F₂ h₂ hne ↦ uncovered_forbiddenRestricted_pairwiseDisjoint ht hG hMbar hne
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hdisjE : (U : Set (ForbiddenRestricted G t)).PairwiseDisjoint
      (fun F : ForbiddenRestricted G t ↦ F.edges) :=
    fun F₁ h₁ F₂ h₂ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        have hmem : ∀ F : ForbiddenRestricted G t, s(a, b) ∈ F.edges → a ∈ F.verts :=
          fun F he ↦ by
            cases F with
            | kt H => exact EquipartiteSubgraph.mem_verts_of_mem_edges he (Sym2.mem_mk_left a b)
            | ktt H => exact EquipartiteSubgraph.mem_verts_of_mem_edges he (Sym2.mem_mk_left a b)
        exact Finset.disjoint_left.mp (hdisjV h₁ h₂ hne) (hmem F₁ he₁) (hmem F₂ he₂)
  have hv_bound : U.card * t ≤ Fintype.card V := by
    calc U.card * t
        = ∑ _ ∈ U, t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ F ∈ U, F.verts.card := Finset.sum_le_sum fun F _ ↦ by
          cases F with
          | kt H => rw [ForbiddenRestricted.verts_kt, H.card_verts]; omega
          | ktt H => rw [ForbiddenRestricted.verts_ktt, H.card_verts]; omega
      _ = (U.biUnion ForbiddenRestricted.verts).card := (Finset.card_biUnion hdisjV).symm
      _ ≤ Fintype.card V := (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
  have he_bound : U.card * (t * t) ≤ 2 * G.edgeFinset.card := by
    calc U.card * (t * t)
        = ∑ _ ∈ U, t * t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ F ∈ U, 2 * F.edges.card := Finset.sum_le_sum fun F _ ↦ by
          cases F with
          | kt H =>
            rw [ForbiddenRestricted.edges_kt, H.two_mul_card_edges]
            have : t ≤ (t + 1) * 1 := by omega
            exact Nat.mul_le_mul this (by simp)
          | ktt H =>
            rw [ForbiddenRestricted.edges_ktt, H.two_mul_card_edges]
            exact Nat.mul_le_mul (by omega) (by simp)
      _ = 2 * (U.biUnion fun F ↦ F.edges).card := by
          rw [← Finset.mul_sum, Finset.card_biUnion hdisjE]
      _ ≤ 2 * G.edgeFinset.card := Nat.mul_le_mul_left 2 (Finset.card_le_card
          (Finset.biUnion_subset.mpr fun F _ ↦ F.edges_subset_edgeFinset))
  have ht_pos : 0 < t := by omega
  exact ⟨(Nat.le_div_iff_mul_le ht_pos).mpr hv_bound,
    (Nat.le_div_iff_mul_le (Nat.mul_pos ht_pos ht_pos)).mpr he_bound⟩

end UncoveredDisjointness

/-! ### 3. Unweighted Minimum-Cardinality Reduction and Bounded-Degree Speed-Up -/

section UnweightedReduction

/-- Work parameter `\sqrt{\sum_{v \in V(G')} b(v)} \cdot |E(G')|` of Gabow's unweighted
maximum-cardinality `(l, b)`-matching algorithm on a finite multigraph `G'`. -/
noncomputable def gabowUnweightedWork {α β : Type*} (G' : Graph α β) [Fintype V(G')]
    [Fintype G'.edgeSet] (b : V(G') → ℕ) : ℝ :=
  Real.sqrt (∑ v : V(G'), (b v : ℝ)) * (Fintype.card E(G') : ℝ)

/-- Definitional unfolding of `gabowUnweightedWork`. -/
theorem gabowUnweightedWork_def {α β : Type*} (G' : Graph α β) [Fintype V(G')]
    [Fintype G'.edgeSet] (b : V(G') → ℕ) :
    gabowUnweightedWork G' b =
      Real.sqrt (∑ v : V(G'), (b v : ℝ)) * (Fintype.card E(G') : ℝ) := by rfl

/-- `gabowUnweightedWork` is always nonnegative. -/
theorem gabowUnweightedWork_nonneg {α β : Type*} (G' : Graph α β) [Fintype V(G')]
    [Fintype G'.edgeSet] (b : V(G') → ℕ) :
    0 ≤ gabowUnweightedWork G' b :=
  mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

/-- Degree-clamped upper capacity `min (b v) (G'.incidentEdges {v}).card`, capping redundant
capacity upper bounds at the total incident degree of each vertex. -/
noncomputable def clampedUpper {α β : Type*} (G' : Graph α β) [Fintype G'.edgeSet]
    (b : V(G') → ℕ) (v : V(G')) : ℕ :=
  min (b v) (G'.incidentEdges {v}).card

/-- Definitional unfolding of `clampedUpper`. -/
theorem clampedUpper_def {α β : Type*} (G' : Graph α β) [Fintype G'.edgeSet]
    (b : V(G') → ℕ) :
    clampedUpper G' b = fun v ↦ min (b v) (G'.incidentEdges {v}).card := by rfl

/-- Pointwise evaluation of `clampedUpper`. -/
@[simp]
theorem clampedUpper_apply {α β : Type*} (G' : Graph α β) [Fintype G'.edgeSet]
    (b : V(G') → ℕ) (v : V(G')) :
    clampedUpper G' b v = min (b v) (G'.incidentEdges {v}).card := by rfl

/-- Clamping upper capacities at `(G'.incidentEdges {v}).card` leaves the set of
`(l, b)`-matchings unchanged. -/
@[simp]
theorem isIntervalMatching_clampedUpper_iff {α β : Type*} (G' : Graph α β) [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (M : Finset E(G')) :
    G'.IsIntervalMatching l (clampedUpper G' b) M ↔ G'.IsIntervalMatching l b M := by
  rw [Graph.isIntervalMatching_def, Graph.isIntervalMatching_def]
  refine forall_congr' fun v ↦ and_congr_right fun _ ↦ ?_
  have hdeg : G'.edgeIncCard M v ≤ (G'.incidentEdges {v}).card := by
    rw [← G'.edgeIncCard_univ_eq_card_incidentEdges]
    exact G'.edgeIncCard_mono (Finset.subset_univ M) v
  simp [clampedUpper_apply, le_min_iff, hdeg]

/-- Canonical equivalence between `V(G') ⊕ V(G')` and `V(G'.auxCapGraph l b)`. -/
def equivAuxCapVert {α β : Type*} (G' : Graph α β) (l b : V(G') → ℕ) :
    (V(G') ⊕ V(G')) ≃ V(G'.auxCapGraph l b) :=
  (Equiv.Set.univ (V(G') ⊕ V(G'))).symm

/-- Canonical equivalence between `E(G') ⊕ (v : V(G')) × Fin (b v - l v)` and
`E(G'.auxCapGraph l b)`. -/
def equivAuxCapEdge {α β : Type*} (G' : Graph α β) (l b : V(G') → ℕ) :
    (E(G') ⊕ (v : V(G')) × Fin (b v - l v)) ≃ E(G'.auxCapGraph l b) :=
  (Equiv.Set.univ _).symm

/-- Scoped `Fintype` instance on `V(G'.auxCapGraph l b)` when `V(G')` is finite. -/
noncomputable scoped instance instFintypeAuxCapVert {α β : Type*} (G' : Graph α β)
    [Fintype V(G')] (l b : V(G') → ℕ) : Fintype V(G'.auxCapGraph l b) :=
  Fintype.ofEquiv _ (equivAuxCapVert G' l b)

/-- Scoped `Fintype` instance on `E(G'.auxCapGraph l b)` when `V(G')` and `E(G')` are finite. -/
noncomputable scoped instance instFintypeAuxCapEdge {α β : Type*} (G' : Graph α β)
    [Fintype V(G')] [Fintype G'.edgeSet] (l b : V(G') → ℕ) :
    Fintype E(G'.auxCapGraph l b) :=
  Fintype.ofEquiv _ (equivAuxCapEdge G' l b)

/-- Projection from an edge subset `Mstar` of `G'.auxCapGraph l b` to `E(G')`, retaining all
original edges `Sum.inl e₀`. -/
def auxCapProject {α β : Type*} {G' : Graph α β} {l b : V(G') → ℕ}
    (Mstar : Finset E(G'.auxCapGraph l b)) : Finset E(G') :=
  Mstar.filterMap (fun e ↦ match e.1 with | .inl e₀ => some e₀ | .inr _ => none)
    (fun a a' _ h1 h2 ↦ by
      rcases a with ⟨x₁ | _, _⟩ <;> rcases a' with ⟨x₂ | _, _⟩
      · cases h1; cases h2; rfl
      · cases h2
      · cases h1
      · cases h1)

/-- Membership characterization for `auxCapProject`. -/
@[simp]
theorem mem_auxCapProject_iff {α β : Type*} {G' : Graph α β} {l b : V(G') → ℕ}
    (Mstar : Finset E(G'.auxCapGraph l b)) (e₀ : E(G')) :
    e₀ ∈ auxCapProject Mstar ↔
      (⟨.inl e₀, Set.mem_univ _⟩ : E(G'.auxCapGraph l b)) ∈ Mstar := by
  rw [auxCapProject, Finset.mem_filterMap]
  refine ⟨?_, fun h ↦ ⟨⟨.inl e₀, Set.mem_univ _⟩, h, rfl⟩⟩
  rintro ⟨⟨x | _, hx⟩, hm, hopt⟩
  · cases hopt; exact hm
  · cases hopt

private lemma auxCapProject_card_and_deg {α β : Type*} {G' : Graph α β} [Fintype V(G')]
    [G'.Loopless] {l b : V(G') → ℕ} (hlb : ∀ v : V(G'), l v ≤ b v)
    {Mstar : Finset E(G'.auxCapGraph l b)}
    (hMstar : (G'.auxCapGraph l b).IsIntervalMatching
      (G'.auxCapLower l b) (G'.auxCapUpper l b) Mstar) :
    G'.IsIntervalMatching l b (auxCapProject Mstar) ∧
      Mstar.card + (auxCapProject Mstar).card = ∑ v : V(G'), b v := by
  classical
  let Gstar := G'.auxCapGraph l b
  let twin (v : V(G')) : Finset (Fin (b v - l v)) :=
    Finset.univ.filter fun i ↦ (⟨.inr ⟨v, i⟩, Set.mem_univ _⟩ : E(Gstar)) ∈ Mstar
  let inlEmb : E(G') ↪ E(Gstar) :=
    ⟨fun e₀ ↦ ⟨.inl e₀, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩
  let inrEmb (v : V(G')) : Fin (b v - l v) ↪ E(Gstar) :=
    ⟨fun i ↦ ⟨.inr ⟨v, i⟩, Set.mem_univ _⟩,
      fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj (congrArg Subtype.val h))).2⟩
  have hMstar_eq : Mstar = (auxCapProject Mstar).map inlEmb ∪
      Finset.univ.biUnion fun v : V(G') ↦ (twin v).map (inrEmb v) := by
    ext ⟨e, he⟩
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_biUnion]
    rcases e with e₀ | ⟨v, i⟩
    · refine ⟨fun hm ↦ Or.inl ⟨e₀, (mem_auxCapProject_iff Mstar e₀).mpr hm, rfl⟩, ?_⟩
      rintro (⟨e₁, he₁, heq⟩ | ⟨u, _, hu⟩)
      · obtain rfl : e₁ = e₀ := Sum.inl.inj (congrArg Subtype.val heq)
        exact (mem_auxCapProject_iff Mstar e₁).mp he₁
      · obtain ⟨_, _, hi⟩ := Finset.mem_map.mp hu
        cases congrArg Subtype.val hi
    · refine ⟨fun hm ↦ Or.inr ⟨v, Finset.mem_univ v,
        Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩, rfl⟩⟩, ?_⟩
      rintro (⟨_, _, heq⟩ | ⟨u, _, hu⟩)
      · cases congrArg Subtype.val heq
      · obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hu
        have h1 := Sum.inr.inj (congrArg Subtype.val hij)
        obtain rfl : u = v := congrArg Sigma.fst h1
        obtain rfl : j = i := eq_of_heq (Sigma.ext_iff.mp h1).2
        exact (Finset.mem_filter.mp hj).2
  have hdisj_lr : ∀ (S : Finset E(G')) (v : V(G')) (T : Finset (Fin (b v - l v))),
      Disjoint (S.map inlEmb) (T.map (inrEmb v)) := fun S v T ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
      cases congrArg Subtype.val h
  have hpw : ((Finset.univ : Finset V(G')) : Set V(G')).PairwiseDisjoint
      fun v ↦ (twin v).map (inrEmb v) :=
    fun u _ w _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
      exact hne (congrArg Sigma.fst (Sum.inr.inj (congrArg Subtype.val h))).symm
  have hcard_Mstar : Mstar.card =
      (auxCapProject Mstar).card + ∑ v : V(G'), (twin v).card := by
    conv_lhs => rw [hMstar_eq]
    rw [Finset.card_union_of_disjoint
      ((Finset.disjoint_biUnion_right _ _ _).mpr fun v _ ↦ hdisj_lr _ v _),
      Finset.card_map, Finset.card_biUnion hpw]
    simp only [Finset.card_map]
  have hdeg_inl : ∀ v : V(G'),
      G'.edgeIncCard (auxCapProject Mstar) v + (twin v).card = b v := fun v ↦ by
    have hv := (Graph.isIntervalMatching_def _ _ _ _).mp hMstar ⟨.inl v, Set.mem_univ _⟩
    rw [Graph.auxCapLower_inl, Graph.auxCapUpper_inl] at hv
    have hinc_eq : Gstar.edgeIncCard Mstar ⟨.inl v, Set.mem_univ _⟩ = b v :=
      le_antisymm hv.2 hv.1
    refine Eq.trans ?_ hinc_eq
    rw [Graph.edgeIncCard_def, Graph.edgeIncCard_def]
    have hfilt : (Mstar.filter fun e ↦ Gstar.Inc e.1 (.inl v)) =
        (((auxCapProject Mstar).filter fun e₀ ↦ G'.Inc e₀.1 v.1).map inlEmb) ∪
          ((twin v).map (inrEmb v)) := by
      ext ⟨e, he⟩
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      rcases e with e₀ | ⟨u, i⟩
      · constructor
        · rintro ⟨hm, hinc⟩
          exact Or.inl ⟨e₀, Finset.mem_filter.mpr ⟨(mem_auxCapProject_iff Mstar e₀).mpr hm,
            (G'.auxCapGraph_inc_inl_inl l b e₀ v).mp hinc⟩, rfl⟩
        · rintro (⟨e₁, he₁, heq⟩ | ⟨_, _, hi⟩)
          · obtain rfl : e₁ = e₀ := Sum.inl.inj (congrArg Subtype.val heq)
            obtain ⟨he₁P, hinc⟩ := Finset.mem_filter.mp he₁
            exact ⟨(mem_auxCapProject_iff Mstar e₁).mp he₁P,
              (G'.auxCapGraph_inc_inl_inl l b e₁ v).mpr hinc⟩
          · cases congrArg Subtype.val hi
      · constructor
        · rintro ⟨hm, hinc⟩
          obtain rfl : v = u := (G'.auxCapGraph_inc_inr_inl l b u v i).mp hinc
          exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩, rfl⟩
        · rintro (⟨_, _, heq⟩ | ⟨j, hj, hij⟩)
          · cases congrArg Subtype.val heq
          · have h1 := Sum.inr.inj (congrArg Subtype.val hij)
            obtain rfl : v = u := congrArg Sigma.fst h1
            obtain rfl : j = i := eq_of_heq (Sigma.ext_iff.mp h1).2
            exact ⟨(Finset.mem_filter.mp hj).2, (G'.auxCapGraph_inc_inr_inl l b v v j).mpr rfl⟩
    rw [hfilt, Finset.card_union_of_disjoint (hdisj_lr _ v _), Finset.card_map, Finset.card_map]
  have hproj_im : G'.IsIntervalMatching l b (auxCapProject Mstar) :=
    (Graph.isIntervalMatching_def _ _ _ _).mpr fun v ↦ by
      have hcard_twin : (twin v).card ≤ b v - l v := by simpa using Finset.card_le_univ (twin v)
      have h1 := hdeg_inl v; have h2 := hlb v; omega
  refine ⟨hproj_im, ?_⟩
  calc Mstar.card + (auxCapProject Mstar).card
      = 2 * (auxCapProject Mstar).card + ∑ v : V(G'), (twin v).card := by
          rw [hcard_Mstar]; ring
    _ = (∑ v : V(G'), G'.edgeIncCard (auxCapProject Mstar) v) + ∑ v : V(G'), (twin v).card := by
          rw [G'.sum_edgeIncCard_eq_two_mul_card]
    _ = ∑ v : V(G'), (G'.edgeIncCard (auxCapProject Mstar) v + (twin v).card) :=
          Finset.sum_add_distrib.symm
    _ = ∑ v : V(G'), b v := Finset.sum_congr rfl fun v _ ↦ hdeg_inl v

/-- Minimum-cardinality `(l, b)`-matching reduction to maximum-cardinality `(l*, b*)`-matching on
`G* := G'.auxCapGraph l (clampedUpper G' b)`: `G*` is loopless and feasible, every
maximum-cardinality `(l*, b*)`-matching `M*` of `G*` projects via `auxCapProject` to a
minimum-cardinality `(l, b)`-matching of `G'`, `|V(G*)| = 2|V(G')|`, `|E(G*)| ≤ 3|E(G')|`,
`∑ b* ≤ 2 ∑ b`, and `gabowUnweightedWork G* b* ≤ 3 * √2 * gabowUnweightedWork G' b`. -/
theorem lem_running_minimum_cardinality {α β : Type*} {G' : Graph α β} [Fintype V(G')]
    [Fintype G'.edgeSet] [G'.Loopless] {l b : V(G') → ℕ}
    (hex : ∃ M : Finset E(G'), G'.IsIntervalMatching l b M) :
    let b₀ := clampedUpper G' b
    let Gstar := G'.auxCapGraph l b₀
    let lstar := G'.auxCapLower l b₀
    let bstar := G'.auxCapUpper l b₀
    (∃ Mstar : Finset E(Gstar), Gstar.IsIntervalMatching lstar bstar Mstar) ∧
    (∀ Mstar : Finset E(Gstar), Gstar.IsIntervalMatching lstar bstar Mstar →
      (∀ Nstar : Finset E(Gstar), Gstar.IsIntervalMatching lstar bstar Nstar →
        Nstar.card ≤ Mstar.card) →
      G'.IsIntervalMatching l b (auxCapProject Mstar) ∧
      (∀ N : Finset E(G'), G'.IsIntervalMatching l b N →
        (auxCapProject Mstar).card ≤ N.card) ∧
      Mstar.card + (auxCapProject Mstar).card = ∑ v : V(G'), b₀ v) ∧
    Fintype.card V(Gstar) = 2 * Fintype.card V(G') ∧
    Fintype.card E(Gstar) ≤ 3 * Fintype.card E(G') ∧
    (∑ x : V(Gstar), bstar x) ≤ 2 * ∑ v : V(G'), b v ∧
    gabowUnweightedWork Gstar bstar ≤ 3 * Real.sqrt 2 * gabowUnweightedWork G' b := by
  classical
  set b₀ := clampedUpper G' b
  let Gstar := G'.auxCapGraph l b₀
  let lstar := G'.auxCapLower l b₀
  let bstar := G'.auxCapUpper l b₀
  have hex₀ : ∃ M : Finset E(G'), G'.IsIntervalMatching l b₀ M := by
    obtain ⟨M, hM⟩ := hex; exact ⟨M, (isIntervalMatching_clampedUpper_iff G' l b M).mpr hM⟩
  have hlb₀ : ∀ v : V(G'), l v ≤ b₀ v := fun v ↦
    (G'.forall_le_of_exists_isIntervalMatching hex₀ v).1
  have hadm : ∃ Mstar : Finset E(Gstar), Gstar.IsIntervalMatching lstar bstar Mstar :=
    (G'.exists_isIntervalMatching_auxCapGraph_iff hlb₀).mp hex₀
  have hproj : ∀ Mstar : Finset E(Gstar), Gstar.IsIntervalMatching lstar bstar Mstar →
      (∀ Nstar : Finset E(Gstar), Gstar.IsIntervalMatching lstar bstar Nstar →
        Nstar.card ≤ Mstar.card) →
      G'.IsIntervalMatching l b (auxCapProject Mstar) ∧
      (∀ N : Finset E(G'), G'.IsIntervalMatching l b N →
        (auxCapProject Mstar).card ≤ N.card) ∧
      Mstar.card + (auxCapProject Mstar).card = ∑ v : V(G'), b₀ v := by
    intro Mstar hMstar hmax
    obtain ⟨hproj₀, hsumM⟩ := auxCapProject_card_and_deg hlb₀ hMstar
    refine ⟨(isIntervalMatching_clampedUpper_iff G' l b _).mp hproj₀, fun N hN ↦ ?_, hsumM⟩
    obtain ⟨N₀, hN₀, hN₀_min⟩ := Graph.exists_minCard_isIntervalMatching l b₀ hex₀
    have hN₀_le_N : N₀.card ≤ N.card :=
      hN₀_min N ((isIntervalMatching_clampedUpper_iff G' l b N).mpr hN)
    obtain ⟨Nstar, hNstar, _, hNstar_card⟩ :=
      Graph.exists_maxCard_isIntervalMatching_auxCapGraph hN₀ hN₀_min
    have hN₀_le_sum : 2 * N₀.card ≤ ∑ v : V(G'), b₀ v := hN₀.sum_bounds_le.2
    have hle_max := hmax Nstar hNstar
    omega
  have hcardV : Fintype.card V(Gstar) = 2 * Fintype.card V(G') := by
    rw [Fintype.card_congr (equivAuxCapVert G' l b₀).symm, Fintype.card_sum]
    omega
  have hsum_inc : ∑ v : V(G'), (G'.incidentEdges {v}).card = 2 * Fintype.card E(G') := by
    simp_rw [← G'.edgeIncCard_univ_eq_card_incidentEdges]
    rw [G'.sum_edgeIncCard_eq_two_mul_card, Finset.card_univ]
  have hcardE : Fintype.card E(Gstar) ≤ 3 * Fintype.card E(G') := by
    rw [Fintype.card_congr (equivAuxCapEdge G' l b₀).symm, Fintype.card_sum, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    have htwin_le : ∑ v : V(G'), (b₀ v - l v) ≤ 2 * Fintype.card E(G') :=
      (Finset.sum_le_sum fun v _ ↦
        (Nat.sub_le (b₀ v) (l v)).trans ((clampedUpper_apply G' b v).le.trans (min_le_right _ _))
        ).trans_eq hsum_inc
    omega
  have hsum_bstar : (∑ x : V(Gstar), bstar x) ≤ 2 * ∑ v : V(G'), b v := by
    let eqV := equivAuxCapVert G' l b₀
    rw [← Equiv.sum_comp eqV, Fintype.sum_sum_type]
    have h1 : (∑ v : V(G'), bstar (eqV (.inl v))) ≤ ∑ v : V(G'), b v :=
      Finset.sum_le_sum fun v _ ↦ by
        change G'.auxCapUpper l b₀ ⟨.inl v, Set.mem_univ _⟩ ≤ b v
        rw [Graph.auxCapUpper_inl]; exact min_le_left _ _
    have h2 : (∑ v : V(G'), bstar (eqV (.inr v))) ≤ ∑ v : V(G'), b v :=
      Finset.sum_le_sum fun v _ ↦ by
        change G'.auxCapUpper l b₀ ⟨.inr v, Set.mem_univ _⟩ ≤ b v
        rw [Graph.auxCapUpper_inr]
        exact (Nat.sub_le _ _).trans (min_le_left _ _)
    omega
  refine ⟨hadm, hproj, hcardV, hcardE, hsum_bstar, ?_⟩
  rw [gabowUnweightedWork_def, gabowUnweightedWork_def]
  have hb_cast : (∑ x : V(Gstar), (bstar x : ℝ)) ≤ 2 * (∑ v : V(G'), (b v : ℝ)) := by
    exact_mod_cast hsum_bstar
  have he_cast : (Fintype.card E(Gstar) : ℝ) ≤ 3 * (Fintype.card E(G') : ℝ) := by
    exact_mod_cast hcardE
  have hsqrt : Real.sqrt (∑ x : V(Gstar), (bstar x : ℝ)) ≤
      Real.sqrt 2 * Real.sqrt (∑ v : V(G'), (b v : ℝ)) :=
    (Real.sqrt_le_sqrt hb_cast).trans_eq (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _)
  calc Real.sqrt (∑ x : V(Gstar), (bstar x : ℝ)) * (Fintype.card E(Gstar) : ℝ)
      ≤ (Real.sqrt 2 * Real.sqrt (∑ v : V(G'), (b v : ℝ))) *
          (3 * (Fintype.card E(G') : ℝ)) :=
        mul_le_mul hsqrt he_cast (Nat.cast_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = 3 * Real.sqrt 2 *
          (Real.sqrt (∑ v : V(G'), (b v : ℝ)) * (Fintype.card E(G') : ℝ)) := by ring

/-- Tightened upper degree capacity `b'(v) = \deg_{M'_{init}}(v)` induced by an initial feasible
`(l, b)`-matching `M'_init` of `G'`. -/
noncomputable def tightenedUpper {α β : Type*} (G' : Graph α β) (M'_init : Finset E(G'))
    (v : V(G')) : ℕ :=
  G'.edgeIncCard M'_init v

/-- Definitional unfolding of `tightenedUpper`. -/
theorem tightenedUpper_def {α β : Type*} (G' : Graph α β) (M'_init : Finset E(G')) :
    tightenedUpper G' M'_init = fun v ↦ G'.edgeIncCard M'_init v := by rfl

/-- Pointwise evaluation of `tightenedUpper`. -/
@[simp]
theorem tightenedUpper_apply {α β : Type*} (G' : Graph α β) (M'_init : Finset E(G'))
    (v : V(G')) :
    tightenedUpper G' M'_init v = G'.edgeIncCard M'_init v := by rfl

/-- Given any `(l, b)`-matching `M'_init` of a finite loopless multigraph `G'`, there exists a
minimum-cardinality `(l, b)`-matching `N'` of `G'` whose vertex degrees are pointwise bounded
above by those of `M'_init`. -/
theorem lem_running_bounded_degree {α β : Type*} {G' : Graph α β} [Finite G'.edgeSet]
    [G'.Loopless] {l b : V(G') → ℕ} {M'_init : Finset E(G')}
    (hM' : G'.IsIntervalMatching l b M'_init) :
    ∃ N' : Finset E(G'), G'.IsIntervalMatching l b N' ∧
      (∀ K : Finset E(G'), G'.IsIntervalMatching l b K → N'.card ≤ K.card) ∧
      ∀ v : V(G'), G'.edgeIncCard N' v ≤ G'.edgeIncCard M'_init v :=
  Graph.exists_minCard_isIntervalMatching_degree_le hM'

/-- Summing `tightenedUpper G' M'_init` over all vertices of a finite loopless multigraph `G'`
equals `2 * M'_init.card`. -/
theorem sum_tightenedUpper {α β : Type*} (G' : Graph α β) [Fintype V(G')] [G'.Loopless]
    (M'_init : Finset E(G')) :
    ∑ v : V(G'), tightenedUpper G' M'_init v = 2 * M'_init.card :=
  G'.sum_edgeIncCard_eq_two_mul_card M'_init

/-- Under tightened capacities `tightenedUpper G' M'_init` for any feasible `(l, b)`-matching
`M'_init` of a finite loopless multigraph `G'`:
1. `(l, tightenedUpper G' M'_init)`-matchings exist (attaining minimum cardinality),
2. every minimum-cardinality `(l, tightenedUpper G' M'_init)`-matching is a minimum-cardinality
   `(l, b)`-matching of `G'`, and
3. `gabowUnweightedWork G' (tightenedUpper G' M'_init) = √(2 |M'_init|) * |E(G')|`. -/
theorem tightenedUpper_minCard_and_work {α β : Type*} {G' : Graph α β} [Fintype V(G')]
    [Fintype G'.edgeSet] [G'.Loopless] {l b : V(G') → ℕ} {M'_init : Finset E(G')}
    (hM' : G'.IsIntervalMatching l b M'_init) :
    let b' := tightenedUpper G' M'_init
    (∃ N' : Finset E(G'), G'.IsIntervalMatching l b' N' ∧
      ∀ K : Finset E(G'), G'.IsIntervalMatching l b' K → N'.card ≤ K.card) ∧
    (∀ N' : Finset E(G'), G'.IsIntervalMatching l b' N' →
      (∀ K : Finset E(G'), G'.IsIntervalMatching l b' K → N'.card ≤ K.card) →
      G'.IsIntervalMatching l b N' ∧
        ∀ K : Finset E(G'), G'.IsIntervalMatching l b K → N'.card ≤ K.card) ∧
    gabowUnweightedWork G' b' =
      Real.sqrt (2 * (M'_init.card : ℝ)) * (Fintype.card E(G') : ℝ) := by
  set b' := tightenedUpper G' M'_init
  have hM'd := (Graph.isIntervalMatching_def _ _ _ _).mp hM'
  have hM'_tight : G'.IsIntervalMatching l b' M'_init :=
    (Graph.isIntervalMatching_def _ _ _ _).mpr fun v ↦ ⟨(hM'd v).1, le_rfl⟩
  refine ⟨Graph.exists_minCard_isIntervalMatching l b' ⟨M'_init, hM'_tight⟩,
    fun N' hN' hmin' ↦ ?_, ?_⟩
  · have hN'_lb : G'.IsIntervalMatching l b N' :=
      G'.isIntervalMatching_mono_bounds hN' (fun _ ↦ le_rfl) (fun v ↦ (hM'd v).2)
    obtain ⟨N₀, hN₀_lb, hN₀_min, hN₀_deg⟩ := lem_running_bounded_degree hM'
    have hN₀_tight : G'.IsIntervalMatching l b' N₀ :=
      (Graph.isIntervalMatching_def _ _ _ _).mpr fun v ↦
        ⟨((Graph.isIntervalMatching_def _ _ _ _).mp hN₀_lb v).1, hN₀_deg v⟩
    exact ⟨hN'_lb, fun K hK ↦ (hmin' N₀ hN₀_tight).trans (hN₀_min K hK)⟩
  · rw [gabowUnweightedWork_def]
    have hsum : (∑ v : V(G'), (b' v : ℝ)) = 2 * (M'_init.card : ℝ) := by
      exact_mod_cast sum_tightenedUpper G' M'_init
    rw [hsum]

private lemma gabowWork_le_six_sqrt_of_linear_bounds {α β : Type*} {G' : Graph α β}
    [Fintype V(G')] [Fintype G'.edgeSet] [G'.Loopless] {M'_init : Finset E(G')} {n m : ℕ}
    (hM_card : M'_init.card ≤ 2 * n) (hE_card : Fintype.card E(G') ≤ 3 * m) :
    gabowUnweightedWork G' (tightenedUpper G' M'_init) ≤ 6 * Real.sqrt (n : ℝ) * (m : ℝ) := by
  rw [gabowUnweightedWork_def]
  have hsum : (∑ v : V(G'), (tightenedUpper G' M'_init v : ℝ)) ≤ 4 * (n : ℝ) := by
    have h1 := sum_tightenedUpper G' M'_init
    have h2 : ∑ v : V(G'), tightenedUpper G' M'_init v ≤ 4 * n := by omega
    exact_mod_cast h2
  have hsqrt : Real.sqrt (∑ v : V(G'), (tightenedUpper G' M'_init v : ℝ)) ≤
      2 * Real.sqrt (n : ℝ) := by
    calc Real.sqrt (∑ v : V(G'), (tightenedUpper G' M'_init v : ℝ))
        ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt 4 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _
      _ = 2 * Real.sqrt (n : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have he_cast : (Fintype.card E(G') : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hE_card
  calc Real.sqrt (∑ v : V(G'), (tightenedUpper G' M'_init v : ℝ)) * (Fintype.card E(G') : ℝ)
      ≤ (2 * Real.sqrt (n : ℝ)) * (3 * (m : ℝ)) :=
        mul_le_mul hsqrt he_cast (Nat.cast_nonneg _)
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = 6 * Real.sqrt (n : ℝ) * (m : ℝ) := by ring

end UnweightedReduction

/-! ### 4. Concrete `O(\sqrt{n} m)` Instantiations on Gadget Multigraphs -/

section ConcreteUnweightedSpeedups

variable {V : Type*}

/-- Constant unit edge-weight function `w(e) = 1` representing the unweighted variant. -/
def unitEdgeWeight (V : Type*) : Sym2 V → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `unitEdgeWeight`. -/
theorem unitEdgeWeight_def (V : Type*) : unitEdgeWeight V = fun _ ↦ 1 := by rfl

/-- Evaluation of `unitEdgeWeight`. -/
@[simp]
theorem unitEdgeWeight_apply (e : Sym2 V) : unitEdgeWeight V e = 1 := by rfl

/-- `unitEdgeWeight V` is nonnegative on every graph `G`. -/
theorem isNonnegWeight_unitEdgeWeight (G : SimpleGraph V) :
    IsNonnegWeight G (unitEdgeWeight V) :=
  fun _ _ ↦ zero_le_one

private lemma isPotential_half_unitEdgeWeight {G : SimpleGraph V} {p q : ℕ}
    (H : G.EquipartiteSubgraph p q) :
    H.IsPotential (unitEdgeWeight V) (fun _ ↦ (1 / 2 : ℝ)) :=
  (H.isPotential_iff _ _).mpr fun _ _ _ _ _ _ _ _ _ ↦ by simp; ring

/-- `unitEdgeWeight V` is vertex-induced on all `K_{t+1}` and `K_{t,t}` subgraphs of `G`. -/
theorem isRestrictedVertexInduced_unitEdgeWeight (G : SimpleGraph V) (t : ℕ) :
    IsRestrictedVertexInduced G t (unitEdgeWeight V) :=
  ⟨fun H ↦ (EquipartiteSubgraph.isVertexInduced_iff H _).mpr
      ⟨fun _ ↦ (1 / 2 : ℝ), isPotential_half_unitEdgeWeight H⟩,
   fun H ↦ (EquipartiteSubgraph.isVertexInduced_iff H _).mpr
      ⟨fun _ ↦ (1 / 2 : ℝ), isPotential_half_unitEdgeWeight H⟩⟩

/-- `unitEdgeWeight V` is vertex-induced on all `K^p_q` subgraphs of `G`. -/
theorem isPartiteVertexInduced_unitEdgeWeight (G : SimpleGraph V) (p q : ℕ) :
    IsPartiteVertexInduced G p q (unitEdgeWeight V) :=
  fun H ↦ (EquipartiteSubgraph.isVertexInduced_iff H _).mpr
    ⟨fun _ ↦ (1 / 2 : ℝ), isPotential_half_unitEdgeWeight H⟩

private lemma edgeSetWeight_unitEdgeWeight (M : Finset (Sym2 V)) :
    SimpleGraph.edgeSetWeight (unitEdgeWeight V) M = (M.card : ℝ) := by
  simp [SimpleGraph.edgeSetWeight_def]

private lemma isMaxWeightRestricted_unitEdgeWeight_iff [DecidableEq V] {G : SimpleGraph V}
    {t : ℕ} {M : Finset (Sym2 V)} :
    IsMaxWeightRestrictedTMatching G t (unitEdgeWeight V) M ↔
      G.IsRestrictedTMatching t M ∧
        ∀ K : Finset (Sym2 V), G.IsRestrictedTMatching t K → K.card ≤ M.card := by
  refine and_congr_right fun _ ↦ forall₂_congr fun K _ ↦ ?_
  rw [edgeSetWeight_unitEdgeWeight, edgeSetWeight_unitEdgeWeight]
  exact_mod_cast Iff.rfl

private lemma isMaxWeightPartiteFree_unitEdgeWeight_iff [DecidableEq V] {G : SimpleGraph V}
    {p q t : ℕ} {M : Finset (Sym2 V)} :
    IsMaxWeightPartiteFreeTMatching G p q t (unitEdgeWeight V) M ↔
      G.IsPartiteFreeTMatching p q t M ∧
        ∀ K : Finset (Sym2 V), G.IsPartiteFreeTMatching p q t K → K.card ≤ M.card := by
  refine and_congr_right fun _ ↦ forall₂_congr fun K _ ↦ ?_
  rw [edgeSetWeight_unitEdgeWeight, edgeSetWeight_unitEdgeWeight]
  exact_mod_cast Iff.rfl

/-- Concrete `O(\sqrt{n} m)` unweighted reduction for bounded restricted `t`-matchings (`3 ≤ t`)
on `cliquesAuxGraph`: there exists a linear-size initial `(l, b)`-matching `M'_init`
(`|M'_init| ≤ 2|V|`), the tightened-capacity Gabow work is at most `6 √|V| |E|`, and every
minimum-cardinality `(l, tightenedUpper ... M'_init)`-matching yields a covering co-`t`-matching
`Mbar` whose complement `G.edgeFinset \ Mbar` is a maximum-cardinality restricted `t`-matching of
`G`. -/
theorem cliques_unweighted_speedup {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t) :
    let Fprob := problematicRestrictedFinset G t (unitEdgeWeight V)
    let G' := cliquesAuxGraph G t Fprob
    let l := cliquesLower G t Fprob
    let b := cliquesUpper G t Fprob
    ∃ M'_init : Finset E(G'), G'.IsIntervalMatching l b M'_init ∧
      M'_init.card ≤ 2 * Fintype.card V ∧
      gabowUnweightedWork G' (tightenedUpper G' M'_init) ≤
        6 * Real.sqrt (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ∧
      (∃ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' ∧
        ∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) ∧
      ∀ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' →
        (∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) →
        ∃ Mbar : Finset (Sym2 V), G.IsCoveringCoTMatching t Mbar ∧
          G.IsRestrictedTMatching t (G.edgeFinset \ Mbar) ∧
          ∀ K : Finset (Sym2 V), G.IsRestrictedTMatching t K →
            K.card ≤ (G.edgeFinset \ Mbar).card := by
  set w := unitEdgeWeight V
  set Fprob := problematicRestrictedFinset G t w
  set G' := cliquesAuxGraph G t Fprob
  set l := cliquesLower G t Fprob
  set b := cliquesUpper G t Fprob
  have hdisj := problematicRestrictedFinset_pairwiseDisjoint G t w
  obtain ⟨M'_init, hM'_init, hM'_card⟩ := cliques_exists_linear_card_intervalMatching hdisj
  have hE_le := cliquesAuxGraph_card_edges_le G hdisj
  obtain ⟨hex_min, hto_min, _⟩ := tightenedUpper_minCard_and_work hM'_init
  refine ⟨M'_init, hM'_init, hM'_card,
    gabowWork_le_six_sqrt_of_linear_bounds hM'_card hE_le, hex_min, fun N' hN' hmin' ↦ ?_⟩
  have hN'_min := hto_min N' hN' hmin'
  have hw_ind := isRestrictedVertexInduced_unitEdgeWeight G t
  have hN'_minWt : IsMinWeightIntervalMatching G' l b
      (cliquesCanonicalWeight G t w Fprob) N' := by
    rw [cliquesCanonicalWeight_def]
    exact (cliques_unweighted_isMinWeightIntervalMatching_iff (fun _ _ ↦ rfl)
      (fun H _ ↦ H.isPotential_extractPotential (hw_ind.1 H))
      (fun H _ ↦ H.isPotential_extractPotential (hw_ind.2 H)) N').mpr hN'_min
  obtain ⟨Mbar, hMcov, _, hMmax⟩ := cliques_minWeight_matching_to_maxWeight_restricted ht hb
    (isNonnegWeight_unitEdgeWeight G) hw_ind hN'_minWt
  obtain ⟨hMres, hMopt⟩ := isMaxWeightRestricted_unitEdgeWeight_iff.mp hMmax
  exact ⟨Mbar, hMcov.1, hMres, hMopt⟩

/-- Concrete `O(\sqrt{n} m)` unweighted reduction for bounded `K^p_q`-free `t`-matchings (`3 ≤ p`,
`3 ≤ q`, `t = (p - 1) * q`) on `partiteAuxGraph`: there exists a linear-size initial
`(l, b)`-matching `M'_init` (`|M'_init| ≤ 2|V|`), the tightened-capacity Gabow work is at most
`6 √|V| |E|`, and every minimum-cardinality `(l, tightenedUpper ... M'_init)`-matching yields a
`K^p_q`-covering co-`((p - 1) * q)`-matching `Mbar` whose complement `G.edgeFinset \ Mbar` is a
maximum-cardinality `K^p_q`-free `((p - 1) * q)`-matching of `G`. -/
theorem partite_unweighted_speedup {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hb : IsBoundedGraph G ((p - 1) * q)) :
    let Hprob := problematicPartiteFinset G p q (unitEdgeWeight V)
    let G' := partiteAuxGraph G p q Hprob
    let l := partiteLower G p q Hprob
    let b := partiteUpper G p q Hprob
    ∃ M'_init : Finset E(G'), G'.IsIntervalMatching l b M'_init ∧
      M'_init.card ≤ 2 * Fintype.card V ∧
      gabowUnweightedWork G' (tightenedUpper G' M'_init) ≤
        6 * Real.sqrt (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ∧
      (∃ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' ∧
        ∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) ∧
      ∀ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' →
        (∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) →
        ∃ Mbar : Finset (Sym2 V), G.IsPartiteCoveringCoTMatching p q ((p - 1) * q) Mbar ∧
          G.IsPartiteFreeTMatching p q ((p - 1) * q) (G.edgeFinset \ Mbar) ∧
          ∀ K : Finset (Sym2 V), G.IsPartiteFreeTMatching p q ((p - 1) * q) K →
            K.card ≤ (G.edgeFinset \ Mbar).card := by
  set w := unitEdgeWeight V
  set Hprob := problematicPartiteFinset G p q w
  set G' := partiteAuxGraph G p q Hprob
  set l := partiteLower G p q Hprob
  set b := partiteUpper G p q Hprob
  have hdisj := problematicPartiteFinset_pairwiseDisjoint G p q w
  obtain ⟨M'_init, hM'_init, hM'_card⟩ := partite_exists_linear_card_intervalMatching hb hdisj
  have hE_le := partiteAuxGraph_card_edges_le (by omega : 2 ≤ q) hdisj
  obtain ⟨hex_min, hto_min, _⟩ := tightenedUpper_minCard_and_work hM'_init
  refine ⟨M'_init, hM'_init, hM'_card,
    gabowWork_le_six_sqrt_of_linear_bounds hM'_card hE_le, hex_min, fun N' hN' hmin' ↦ ?_⟩
  have hN'_min := hto_min N' hN' hmin'
  have hw_ind := isPartiteVertexInduced_unitEdgeWeight G p q
  have hN'_minWt : IsMinWeightIntervalMatching G' l b
      (partiteCanonicalWeight G p q w Hprob) N' := by
    rw [partiteCanonicalWeight_def]
    exact (partite_isMinWeightIntervalMatching_iff_minCard (fun _ _ ↦ rfl)
      (fun H _ ↦ H.isPotential_extractPotential (hw_ind H))).mpr hN'_min
  obtain ⟨Mbar, hMcov, _, hMmax, _⟩ :=
    partite_minWeight_matching_to_maxWeight_partiteFree hp hq hb
      (isNonnegWeight_unitEdgeWeight G) hw_ind hN'_minWt
  obtain ⟨hMfree, hMopt⟩ := isMaxWeightPartiteFree_unitEdgeWeight_iff.mp hMmax
  exact ⟨Mbar, hMcov.1, hMfree, hMopt⟩

end ConcreteUnweightedSpeedups

end Papers.arxiv_2405_00429
