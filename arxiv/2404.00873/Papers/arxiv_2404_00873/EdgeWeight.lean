module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhao, Xiao-Dong Zhang, "Localized
   version of hypergraph Erdős-Gallai Theorem", arXiv:2404.00873,
   https://arxiv.org/abs/2404.00873v1, DOI: https://doi.org/10.1016/j.disc.2024.114293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00873.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized Berge-Path Edge Weights, Weight Function `f_r`, and Good Sets

This module formalizes the maximum Berge path length, the localized edge path weight
$p_{\mathcal{H}}(e)$, terminal-edge maximality on longest Berge paths, the piecewise weight
function $f_r$ and its strict monotonicity, and the family $\mathcal{S}_r(\mathcal{H})$ of good
vertex subsets from Sections 2–3 of Kai Zhao and Xiao-Dong Zhang, *Localized version of
hypergraph Erdős-Gallai Theorem* (`arXiv:2404.00873`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.maxBergePathLength`, `Papers.arxiv_2404_00873.edgeBergePathWeight`,
  `Papers.arxiv_2404_00873.uniformEdgeBergePathWeight`: longest Berge path length and the
  localized edge weight $p_{\mathcal{H}}(e)$, with subhypergraph monotonicity and connected
  component invariance.
- `Papers.arxiv_2404_00873.subset_vertices_of_mem_incEdges_start_longest`,
  `Papers.arxiv_2404_00873.edgeBergePathWeight_eq_max_of_mem_incEdges_start`,
  `Papers.arxiv_2404_00873.edgeBergePathWeight_eq_max_of_mem_incEdges_end`: every hyperedge
  incident to a terminal vertex of a longest Berge path is contained in its defining vertex set and
  attains $p_{\mathcal{H}}(e) = k$.
- `Papers.arxiv_2404_00873.edgeWeightFn`, `Papers.arxiv_2404_00873.edgeWeightFn_strictMonoOn`:
  the piecewise weight function $f_r$ and its strict monotonicity on $\{k \in \mathbb{N} \mid
  1 \le k\}$ for $r \ge 3$.
- `Papers.arxiv_2404_00873.IsGoodSet`, `Papers.arxiv_2404_00873.goodSets`: good vertex subsets
  and the family $\mathcal{S}_r(\mathcal{H})$.

## Source correspondence

- `main.tex`, Section 2 (L156–171): `edgeBergePathWeight`,
  `uniformEdgeBergePathWeight`, `edgeWeightFn`, `edgeWeightFn_strictMonoOn`.
- `main.tex`, Section 3, Definition (L254–264): `IsGoodSet`,
  `goodSets`, and terminal-edge properties on longest Berge paths.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_00873

open Finset Hypergraph
open scoped Finset

/-! ### Longest Berge path length and localized edge path weight `p_H(e)` -/

section EdgePathWeight

variable {V : Type*}

/-- The maximum length of a Berge path in `H` (`0` if `H` has no vertices or unbounded paths). -/
noncomputable def maxBergePathLength (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ w.length = k}

lemma maxBergePathLength_def (H : Hypergraph V) :
    maxBergePathLength H =
      sSup {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ w.length = k} := by rfl

/-- In a hypergraph with finite vertex set, every Berge path has length at most `H.size`. -/
theorem Walk.IsPath.length_le_size {H : Hypergraph V} {u v : V} {w : H.Walk u v}
    (hw : w.IsPath) (hV : V(H).Finite) : w.length ≤ H.size := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hsub : w.edges.toFinset ⊆ hE.toFinset := fun e he ↦
    hE.mem_toFinset.mpr (w.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp he))
  calc w.length = w.edges.length := w.length_edges.symm
    _ = w.edges.toFinset.card := (List.toFinset_card_of_nodup hw.2).symm
    _ ≤ hE.toFinset.card := Finset.card_le_card hsub
    _ = H.size := by rw [size_def, Set.ncard_eq_toFinset_card E(H) hE]

theorem bddAbove_bergePathLengths {H : Hypergraph V} (hV : V(H).Finite) :
    BddAbove {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ w.length = k} := by
  refine ⟨H.order, ?_⟩
  rintro _ ⟨_, _, _, hp, rfl⟩
  exact (Nat.le_succ _).trans (hp.length_add_one_le_order hV)

theorem Walk.IsPath.length_le_maxBergePathLength {H : Hypergraph V} {u v : V} {w : H.Walk u v}
    (hw : w.IsPath) (hV : V(H).Finite) : w.length ≤ maxBergePathLength H :=
  le_csSup (bddAbove_bergePathLengths hV) ⟨u, v, w, hw, rfl⟩

/-- Every finite nonempty hypergraph attains `maxBergePathLength H` on a Berge path. -/
theorem exists_isPath_length_eq_maxBergePathLength {H : Hypergraph V} (hV : V(H).Finite)
    (hne : V(H).Nonempty) :
    ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ w.length = maxBergePathLength H := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hS : {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ w.length = k}.Nonempty :=
    ⟨0, u₀, u₀, Walk.nil hu₀, Walk.isPath_nil hu₀, rfl⟩
  exact Nat.sSup_mem hS (bddAbove_bergePathLengths hV)

theorem one_le_maxBergePathLength_of_edgeSet_nonempty {H : Hypergraph V} (hV : V(H).Finite)
    (hE : E(H).Nonempty) (h2 : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    1 ≤ maxBergePathLength H := by
  obtain ⟨e, he⟩ := hE
  have hefin : e.Finite := H.finite_of_mem_edgeSet hV he
  obtain ⟨u, hu, v, hv, hne⟩ :=
    (Set.one_lt_ncard hefin).mp (Nat.lt_of_lt_of_le Nat.one_lt_two (h2 e he))
  have hw : (Walk.single e he hu hv hne).IsPath := Walk.isPath_single e he hu hv hne
  simpa using Walk.IsPath.length_le_maxBergePathLength hw hV

/-- The localized Berge-path weight `p_H(e)` of a hyperedge `e`: the maximum length of a Berge path
in `H` whose defining edge list contains `e`. -/
noncomputable def edgeBergePathWeight (H : Hypergraph V) (e : Set V) : ℕ :=
  sSup {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ e ∈ w.edges ∧ w.length = k}

lemma edgeBergePathWeight_def (H : Hypergraph V) (e : Set V) :
    edgeBergePathWeight H e =
      sSup {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ e ∈ w.edges ∧ w.length = k} := by
  rfl

theorem bddAbove_edgeBergePathLengths {H : Hypergraph V} (hV : V(H).Finite) (e : Set V) :
    BddAbove {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ e ∈ w.edges ∧ w.length = k} := by
  refine ⟨H.order, ?_⟩
  rintro _ ⟨_, _, _, hp, _, rfl⟩
  exact (Nat.le_succ _).trans (hp.length_add_one_le_order hV)

theorem Walk.IsPath.length_le_edgeBergePathWeight {H : Hypergraph V} {u v : V} {w : H.Walk u v}
    (hw : w.IsPath) (hV : V(H).Finite) {e : Set V} (he : e ∈ w.edges) :
    w.length ≤ edgeBergePathWeight H e :=
  le_csSup (bddAbove_edgeBergePathLengths hV e) ⟨u, v, w, hw, he, rfl⟩

theorem edgeBergePathWeight_le_maxBergePathLength {H : Hypergraph V} (hV : V(H).Finite)
    (e : Set V) : edgeBergePathWeight H e ≤ maxBergePathLength H := by
  rw [edgeBergePathWeight_def]
  rcases Set.eq_empty_or_nonempty
      {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ e ∈ w.edges ∧ w.length = k}
      with h0 | hne
  · simp [h0]
  · refine csSup_le hne ?_
    rintro _ ⟨_, _, _, hp, _, rfl⟩
    exact Walk.IsPath.length_le_maxBergePathLength hp hV

theorem edgeBergePathWeight_eq_maxBergePathLength_of_mem_longest {H : Hypergraph V}
    (hV : V(H).Finite) {u v : V} {w : H.Walk u v} (hw : w.IsPath)
    (hlen : w.length = maxBergePathLength H) {e : Set V} (he : e ∈ w.edges) :
    edgeBergePathWeight H e = maxBergePathLength H :=
  le_antisymm (edgeBergePathWeight_le_maxBergePathLength hV e)
    (hlen ▸ Walk.IsPath.length_le_edgeBergePathWeight hw hV he)

theorem exists_isPath_length_eq_edgeBergePathWeight {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) (h2 : 2 ≤ e.ncard) :
    ∃ (u v : V) (w : H.Walk u v),
      w.IsPath ∧ e ∈ w.edges ∧ w.length = edgeBergePathWeight H e := by
  have hefin : e.Finite := H.finite_of_mem_edgeSet hV he
  obtain ⟨u, hu, v, hv, hne⟩ :=
    (Set.one_lt_ncard hefin).mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
  have hS :
      {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ e ∈ w.edges ∧ w.length = k}.Nonempty :=
    ⟨1, u, v, Walk.single e he hu hv hne, Walk.isPath_single e he hu hv hne, by simp, by simp⟩
  exact Nat.sSup_mem hS (bddAbove_edgeBergePathLengths hV e)

theorem one_le_edgeBergePathWeight {H : Hypergraph V} (hV : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (h2 : 2 ≤ e.ncard) :
    1 ≤ edgeBergePathWeight H e := by
  have hefin : e.Finite := H.finite_of_mem_edgeSet hV he
  obtain ⟨u, hu, v, hv, hne⟩ :=
    (Set.one_lt_ncard hefin).mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
  simpa using Walk.IsPath.length_le_edgeBergePathWeight
    (Walk.isPath_single e he hu hv hne) hV (by simp)

/-- If `w : H.Walk u v` is a longest Berge path and `e ∈ H.incEdges u` satisfies `e ∉ w.edges`,
then every vertex of `e` belongs to `w.vertices`. -/
theorem subset_vertices_of_mem_incEdges_start_longest {H : Hypergraph V} (hV : V(H).Finite)
    {u v : V} {w : H.Walk u v} (hw : w.IsPath) (hlen : w.length = maxBergePathLength H)
    {e : Set V} (he : e ∈ H.incEdges u) (henot : e ∉ w.edges) :
    e ⊆ {x : V | x ∈ w.vertices} := by
  intro x hxe
  by_contra hxnot
  have hxu : x ≠ u := fun h ↦ hxnot (h ▸ w.start_mem_vertices)
  let w' : H.Walk x v := Walk.cons e he.1 hxe he.2 hxu w
  have hw' : w'.IsPath := by
    rw [Walk.isPath_iff, Walk.vertices_cons, Walk.edges_cons]
    exact ⟨List.nodup_cons.mpr ⟨hxnot, hw.1⟩, List.nodup_cons.mpr ⟨henot, hw.2⟩⟩
  have hle := Walk.IsPath.length_le_maxBergePathLength hw' hV
  simp only [w', Walk.length_cons, hlen] at hle
  omega

/-- Every hyperedge `e ∈ H.incEdges u` (with `2 ≤ e.ncard`) incident to the starting terminal
vertex `u` of a longest Berge path `w : H.Walk u v` satisfies `p_H(e) = maxBergePathLength H`. -/
theorem edgeBergePathWeight_eq_max_of_mem_incEdges_start {H : Hypergraph V} (hV : V(H).Finite)
    {u v : V} {w : H.Walk u v} (hw : w.IsPath) (hlen : w.length = maxBergePathLength H)
    {e : Set V} (he : e ∈ H.incEdges u) (h2 : 2 ≤ e.ncard) :
    edgeBergePathWeight H e = maxBergePathLength H := by
  classical
  by_cases hew : e ∈ w.edges
  · exact edgeBergePathWeight_eq_maxBergePathLength_of_mem_longest hV hw hlen hew
  · have hsub := subset_vertices_of_mem_incEdges_start_longest hV hw hlen he hew
    have hefin : e.Finite := H.finite_of_mem_edgeSet hV he.1
    obtain ⟨a, ha, b, hb, hab⟩ :=
      (Set.one_lt_ncard hefin).mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
    obtain ⟨y, hy, hyu⟩ : ∃ y ∈ e, y ≠ u :=
      if hau : a = u then ⟨b, hb, fun hbu ↦ hab (hau.trans hbu.symm)⟩ else ⟨a, ha, hau⟩
    have hy_mem : y ∈ w.vertices := hsub hy
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hy_mem
    have hj_len : j ≤ w.length := by rw [w.length_vertices] at hj_lt; omega
    have hget_j : w.getVert j = y := by
      rw [← walk_vertices_getElem_eq_getVert w j hj_lt, hj_eq]
    have hj_pos : 1 ≤ j := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hpos
      · exfalso; exact hyu (by simpa [Walk.getVert_zero] using hget_j.symm)
      · exact hpos
    -- Reroute: `(w.take (j - 1)).reverse` (from `v_{j-1}` to `u`), step `u -e-> y = v_j`,
    -- then `walkDrop w j` (from `v_j` to `v`).
    let p₁ := (w.take (j - 1) (by omega)).reverse
    let p₂ : H.Walk u v :=
      Walk.cons e he.1 he.2 (hget_j ▸ hy) (hget_j ▸ hyu.symm) (walkDrop w j hj_len)
    let q : H.Walk (w.getVert (j - 1)) v := p₁.append p₂
    have hq_path : q.IsPath := by
      refine Walk.IsPath.append (hw.take (j - 1) (by omega)).reverse ?_ ?_ ?_
      · rw [Walk.isPath_iff, Walk.vertices_cons, Walk.edges_cons, vertices_walkDrop, edges_walkDrop]
        refine ⟨List.nodup_cons.mpr ⟨?_, hw.1.drop⟩, List.nodup_cons.mpr ⟨?_, hw.2.drop⟩⟩
        · intro hu_drop
          obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hu_drop
          rw [List.getElem_drop] at hm_eq
          have hm0 : j + m < w.vertices.length := by
            rw [List.length_drop] at hm_lt; omega
          have h0 : 0 < w.vertices.length := by rw [w.length_vertices]; omega
          have heq0 : w.vertices[j + m]'hm0 = w.vertices[0]'h0 := by
            rw [hm_eq, walk_vertices_getElem_eq_getVert w 0 h0, Walk.getVert_zero]
          have := (List.Nodup.getElem_inj_iff hw.1).mp heq0
          omega
        · exact fun h ↦ hew (List.mem_of_mem_drop h)
      · intro z hz₁ hz₂
        simp only [p₁, Walk.vertices_reverse, Walk.vertices_take, List.mem_reverse,
          p₂, Walk.vertices_cons, List.tail_cons, vertices_walkDrop] at hz₁ hz₂
        obtain ⟨m₁, hm₁_lt, rfl⟩ := List.mem_iff_getElem.mp hz₁
        obtain ⟨m₂, hm₂_lt, hm₂_eq⟩ := List.mem_iff_getElem.mp hz₂
        rw [List.getElem_take] at hm₂_eq
        rw [List.getElem_drop] at hm₂_eq
        have hlen_v : w.vertices.length = w.length + 1 := w.length_vertices
        have h1 : m₁ < j := by rw [List.length_take] at hm₁_lt; omega
        have h2' : j + m₂ < w.vertices.length := by rw [List.length_drop] at hm₂_lt; omega
        have hinj := (List.Nodup.getElem_inj_iff hw.1).mp hm₂_eq.symm
        omega
      · intro f hf₁ hf₂
        simp only [p₁, Walk.edges_reverse, Walk.edges_take, List.mem_reverse,
          p₂, Walk.edges_cons, List.mem_cons, edges_walkDrop] at hf₁ hf₂
        rcases hf₂ with rfl | hf₂
        · exact hew (List.mem_of_mem_take hf₁)
        · obtain ⟨m₁, hm₁_lt, rfl⟩ := List.mem_iff_getElem.mp hf₁
          obtain ⟨m₂, hm₂_lt, hm₂_eq⟩ := List.mem_iff_getElem.mp hf₂
          rw [List.getElem_take] at hm₂_eq
          rw [List.getElem_drop] at hm₂_eq
          have h1 : m₁ < j - 1 := by rw [List.length_take] at hm₁_lt; omega
          have hinj := (List.Nodup.getElem_inj_iff hw.2).mp hm₂_eq.symm
          omega
    have hq_len : q.length = maxBergePathLength H := by
      simp only [q, p₁, p₂, Walk.length_append, Walk.length_reverse, Walk.length_take,
        Walk.length_cons, length_walkDrop]
      omega
    have he_q : e ∈ q.edges := by
      simp [q, p₂, Walk.edges_append]
    exact edgeBergePathWeight_eq_maxBergePathLength_of_mem_longest hV hq_path hq_len he_q

/-- Every hyperedge `e ∈ H.incEdges v` (with `2 ≤ e.ncard`) incident to the ending terminal vertex
`v` of a longest Berge path `w : H.Walk u v` satisfies `p_H(e) = maxBergePathLength H`. -/
theorem edgeBergePathWeight_eq_max_of_mem_incEdges_end {H : Hypergraph V} (hV : V(H).Finite)
    {u v : V} {w : H.Walk u v} (hw : w.IsPath) (hlen : w.length = maxBergePathLength H)
    {e : Set V} (he : e ∈ H.incEdges v) (h2 : 2 ≤ e.ncard) :
    edgeBergePathWeight H e = maxBergePathLength H :=
  edgeBergePathWeight_eq_max_of_mem_incEdges_start hV hw.reverse
    (by rw [w.length_reverse, hlen]) he h2

/-- Monotonicity of `edgeBergePathWeight` along subhypergraph inclusions `H₁ ⊆ H₂`. -/
theorem edgeBergePathWeight_mono_of_isSubhypergraph {H₁ H₂ : Hypergraph V}
    (hsub : H₁.IsSubhypergraph H₂) (hV₂ : V(H₂).Finite) (e : Set V) :
    edgeBergePathWeight H₁ e ≤ edgeBergePathWeight H₂ e := by
  rw [edgeBergePathWeight_def]
  rcases Set.eq_empty_or_nonempty
      {k : ℕ | ∃ (u v : V) (w : H₁.Walk u v), w.IsPath ∧ e ∈ w.edges ∧ w.length = k}
      with h0 | hne
  · simp [h0]
  · refine csSup_le hne fun _ ⟨_, _, w, hw, he, hk⟩ ↦ ?_
    rw [← hk, ← w.length_ofSubhypergraph hsub]
    exact Walk.IsPath.length_le_edgeBergePathWeight (hw.ofSubhypergraph hsub) hV₂
      (by rwa [w.edges_ofSubhypergraph hsub])

private def walkRestrictToInduce {H : Hypergraph V} {C : Set V} (hCV : C ⊆ V(H))
    (hclosed : ∀ {e : Set V}, e ∈ E(H) → (e ∩ C).Nonempty → e ⊆ C) :
    ∀ {u v : V}, H.Walk u v → u ∈ C → (H.induce C).Walk u v
  | _, _, Walk.nil _, huC => Walk.nil ⟨hCV huC, huC⟩
  | _, _, Walk.cons e he hu hv hne p, huC =>
    have heC : e ⊆ C := hclosed he ⟨_, hu, huC⟩
    Walk.cons e (mem_induce_edgeSet_iff.mpr ⟨he, heC⟩) hu hv hne
      (walkRestrictToInduce hCV hclosed p (heC hv))

private lemma walkRestrictToInduce_spec {H : Hypergraph V} {C : Set V} (hCV : C ⊆ V(H))
    (hclosed : ∀ {e : Set V}, e ∈ E(H) → (e ∩ C).Nonempty → e ⊆ C) :
    ∀ {u v : V} (w : H.Walk u v) (huC : u ∈ C),
      (walkRestrictToInduce hCV hclosed w huC).vertices = w.vertices ∧
      (walkRestrictToInduce hCV hclosed w huC).edges = w.edges ∧
      (walkRestrictToInduce hCV hclosed w huC).length = w.length
  | _, _, Walk.nil _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, Walk.cons e he hu hv _ p, huC => by
    obtain ⟨hv', he', hl'⟩ :=
      walkRestrictToInduce_spec hCV hclosed p (hclosed he ⟨_, hu, huC⟩ hv)
    exact ⟨by simp [walkRestrictToInduce, hv'], by simp [walkRestrictToInduce, he'],
      by simp [walkRestrictToInduce, hl']⟩

private lemma vertReachable_start_of_mem_vertices {H : Hypergraph V} :
    ∀ {u v y : V} (w : H.Walk u v), y ∈ w.vertices → H.VertReachable u y
  | _, _, _, Walk.nil hu, hy => by
    simp only [Walk.vertices_nil, List.mem_singleton] at hy
    rcases hy with rfl
    exact VertReachable.refl hu
  | _, _, _, Walk.cons _ he hu hv _ p, hy => by
    simp only [Walk.vertices_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact VertReachable.refl (H.mem_vertexSet_of_mem_edgeSet he hu)
    · exact (VertReachable.of_mem_edgeSet he hu hv).trans
        (vertReachable_start_of_mem_vertices p hy)

/-- For any connected component `C ∈ H.components` and any nonempty hyperedge
`e ∈ E(H.induce C)`, `p_{H[C]}(e) = p_H(e)`. -/
theorem edgeBergePathWeight_induce_component {H : Hypergraph V} (hV : V(H).Finite)
    {C : Set V} (hC : C ∈ H.components) {e : Set V} (he : e ∈ E(H.induce C))
    (hne : e.Nonempty) :
    edgeBergePathWeight (H.induce C) e = edgeBergePathWeight H e := by
  refine le_antisymm
    (edgeBergePathWeight_mono_of_isSubhypergraph (H.isSubhypergraph_induce C) hV e) ?_
  have hCV : C ⊆ V(H) := H.subset_vertexSet_of_mem_components hC
  have hclosed : ∀ {f : Set V}, f ∈ E(H) → (f ∩ C).Nonempty → f ⊆ C := by
    rintro f hf ⟨x, hxf, hxC⟩
    rw [← H.componentOf_eq_of_mem_components hC hxC]
    exact H.subset_componentOf_of_mem_edgeSet hf hxf
  rw [edgeBergePathWeight_def]
  rcases Set.eq_empty_or_nonempty
      {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ e ∈ w.edges ∧ w.length = k}
      with h0 | hS
  · simp [h0]
  · refine csSup_le hS fun _ ⟨u, _, w, hw, hew, hk⟩ ↦ ?_
    obtain ⟨x₀, hx₀e⟩ := hne
    have hx₀C : x₀ ∈ C := (mem_induce_edgeSet_iff.mp he).2 hx₀e
    obtain ⟨y, hyw, _, _, _, hye, _⟩ := w.exists_mem_vertices_of_mem_edges hew
    have hyC : y ∈ C := hclosed (mem_induce_edgeSet_iff.mp he).1 ⟨x₀, hx₀e, hx₀C⟩ hye
    have huC : u ∈ C := by
      rw [← H.componentOf_eq_of_mem_components hC hyC, H.mem_componentOf_iff]
      exact (vertReachable_start_of_mem_vertices w hyw).symm
    let w' := walkRestrictToInduce hCV hclosed w huC
    obtain ⟨hv', he', hl'⟩ := walkRestrictToInduce_spec hCV hclosed w huC
    have hw' : w'.IsPath := by rw [Walk.isPath_iff, hv', he']; exact hw
    have hVC : V(H.induce C).Finite := hV.subset (H.isSubhypergraph_induce C).1
    rw [← hk, ← hl']
    exact Walk.IsPath.length_le_edgeBergePathWeight hw' hVC (he' ▸ hew)

/-- Localized Berge-path weight `p_H(e)` on `TauCeti.UniformHypergraph r V`. -/
noncomputable def uniformEdgeBergePathWeight {r : ℕ} (H : TauCeti.UniformHypergraph r V)
    (e : Finset V) : ℕ :=
  edgeBergePathWeight H.toHypergraph (e : Set V)

@[simp, grind =]
theorem uniformEdgeBergePathWeight_apply {r : ℕ} (H : TauCeti.UniformHypergraph r V)
    (e : Finset V) :
    uniformEdgeBergePathWeight H e = edgeBergePathWeight H.toHypergraph (e : Set V) := by rfl

end EdgePathWeight

/-! ### Piecewise weight function `f_r` and monotonicity -/

section WeightFunction

/-- The piecewise weight function `f_r(k)` from Section 2 (`1 / r` at `k = 1`, `k / (r + 1)` for
`1 < k ≤ r - 1`, and `k.choose (r - 1) / r` for `k ≥ r`). -/
noncomputable def edgeWeightFn (r k : ℕ) : ℝ :=
  if k = 1 then 1 / (r : ℝ)
  else if 1 < k ∧ k ≤ r - 1 then (k : ℝ) / ((r : ℝ) + 1)
  else ((k.choose (r - 1) : ℕ) : ℝ) / (r : ℝ)

lemma edgeWeightFn_def (r k : ℕ) :
    edgeWeightFn r k =
      if k = 1 then 1 / (r : ℝ)
      else if 1 < k ∧ k ≤ r - 1 then (k : ℝ) / ((r : ℝ) + 1)
      else ((k.choose (r - 1) : ℕ) : ℝ) / (r : ℝ) := by rfl

@[simp]
theorem edgeWeightFn_one (r : ℕ) : edgeWeightFn r 1 = 1 / (r : ℝ) := by
  simp [edgeWeightFn_def]

theorem edgeWeightFn_of_lt {r k : ℕ} (hk1 : 1 < k) (hkr : k < r) :
    edgeWeightFn r k = (k : ℝ) / ((r : ℝ) + 1) := by
  have hk_ne : k ≠ 1 := by omega
  have hle : k ≤ r - 1 := by omega
  simp [edgeWeightFn_def, hk_ne, hk1, hle]

theorem edgeWeightFn_of_ge {r k : ℕ} (hr : 2 ≤ r) (hkr : r ≤ k) :
    edgeWeightFn r k = ((k.choose (r - 1) : ℕ) : ℝ) / (r : ℝ) := by
  have hk_ne : k ≠ 1 := by omega
  have hnot : ¬ (1 < k ∧ k ≤ r - 1) := by omega
  simp [edgeWeightFn_def, hk_ne, hnot]

@[simp]
theorem edgeWeightFn_self {r : ℕ} (hr : 2 ≤ r) : edgeWeightFn r r = 1 := by
  rw [edgeWeightFn_of_ge hr le_rfl]
  have hch : r.choose (r - 1) = r := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp
  rw [hch, div_self (by positivity)]

theorem edgeWeightFn_pos {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    0 < edgeWeightFn r k := by
  rcases eq_or_lt_of_le hk with rfl | hk1
  · rw [edgeWeightFn_one]; positivity
  · rcases lt_or_ge k r with hkr | hkr
    · rw [edgeWeightFn_of_lt hk1 hkr]; positivity
    · rw [edgeWeightFn_of_ge (by omega) hkr]
      have hpos : 0 < k.choose (r - 1) := Nat.choose_pos (by omega)
      positivity

private lemma edgeWeightFn_lt_succ {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    edgeWeightFn r k < edgeWeightFn r (k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk1
  · rw [edgeWeightFn_one, edgeWeightFn_of_lt (by omega) (by omega)]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    push_cast
    linarith
  · rcases lt_or_ge (k + 1) r with hkr1 | hkr1
    · rw [edgeWeightFn_of_lt hk1 (by omega), edgeWeightFn_of_lt (by omega) hkr1]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      exact_mod_cast Nat.lt_succ_self k
    · rcases lt_or_ge k r with hkr | hkr
      · have hkeq : k + 1 = r := by omega
        rw [hkeq, edgeWeightFn_self (by omega), edgeWeightFn_of_lt hk1 hkr]
        rw [div_lt_one (by positivity)]
        have : (k : ℝ) < (r : ℝ) := by exact_mod_cast hkr
        linarith
      · rw [edgeWeightFn_of_ge (by omega) hkr, edgeWeightFn_of_ge (by omega) (by omega)]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        have hlt : k.choose (r - 1) < (k + 1).choose (r - 1) := by
          obtain ⟨m, hm⟩ : ∃ m, r - 1 = m + 1 := ⟨r - 2, by omega⟩
          rw [hm, Nat.choose_succ_succ k m]
          have hpos : 0 < k.choose m := Nat.choose_pos (by omega)
          exact Nat.lt_add_of_pos_left hpos
        exact_mod_cast hlt

/-- For `r ≥ 3`, `edgeWeightFn r` is strictly increasing on `{k : ℕ | 1 ≤ k}`. -/
theorem edgeWeightFn_strictMonoOn {r : ℕ} (hr : 3 ≤ r) :
    StrictMonoOn (edgeWeightFn r) (Set.Ici 1) := by
  intro a ha b hb hab
  clear hb
  induction b, hab using Nat.le_induction with
  | base => exact edgeWeightFn_lt_succ hr ha
  | succ m _ ih =>
    exact ih.trans (edgeWeightFn_lt_succ hr (by simp only [Set.mem_Ici] at ha ⊢; omega))

theorem edgeWeightFn_mono {r k₁ k₂ : ℕ} (hr : 3 ≤ r) (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    edgeWeightFn r k₁ ≤ edgeWeightFn r k₂ :=
  (edgeWeightFn_strictMonoOn hr).monotoneOn hk₁ (hk₁.trans hle) hle

end WeightFunction

/-! ### Good vertex subsets `S_r(H)` -/

section GoodSets

variable {V : Type*}

/-- A nonempty vertex subset `S ⊆ V(H)` is *good* (`S ∈ S_r(H)`) if every hyperedge in `N(S)` has
`p_H(e) = maxBergePathLength H` and `|N(S)| ≤ f_r(maxBergePathLength H) * |S|`. -/
def IsGoodSet (r : ℕ) (H : Hypergraph V) (S : Set V) : Prop :=
  S ⊆ V(H) ∧ S.Nonempty ∧
    (∀ e ∈ incEdgesSet H S, edgeBergePathWeight H e = maxBergePathLength H) ∧
    ((incEdgesSet H S).ncard : ℝ) ≤ edgeWeightFn r (maxBergePathLength H) * (S.ncard : ℝ)

lemma isGoodSet_def (r : ℕ) (H : Hypergraph V) (S : Set V) :
    IsGoodSet r H S ↔
      S ⊆ V(H) ∧ S.Nonempty ∧
        (∀ e ∈ incEdgesSet H S, edgeBergePathWeight H e = maxBergePathLength H) ∧
        ((incEdgesSet H S).ncard : ℝ) ≤
          edgeWeightFn r (maxBergePathLength H) * (S.ncard : ℝ) := by rfl

@[simp, grind =]
theorem isGoodSet_iff {r : ℕ} {H : Hypergraph V} {S : Set V} :
    IsGoodSet r H S ↔
      S ⊆ V(H) ∧ S.Nonempty ∧
        (∀ e ∈ incEdgesSet H S, edgeBergePathWeight H e = maxBergePathLength H) ∧
        ((incEdgesSet H S).ncard : ℝ) ≤
          edgeWeightFn r (maxBergePathLength H) * (S.ncard : ℝ) := by rfl

/-- The family `S_r(H)` of all good subsets of `V(H)`. -/
def goodSets (r : ℕ) (H : Hypergraph V) : Set (Set V) :=
  {S : Set V | IsGoodSet r H S}

lemma goodSets_def (r : ℕ) (H : Hypergraph V) :
    goodSets r H = {S : Set V | IsGoodSet r H S} := by rfl

@[simp, grind =]
theorem mem_goodSets_iff {r : ℕ} {H : Hypergraph V} {S : Set V} :
    S ∈ goodSets r H ↔ IsGoodSet r H S := by rfl

end GoodSets

end Papers.arxiv_2404_00873
