module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Guragain, Ravi Srivastava, "$k$-edge
   geodetic graphs", arXiv:2408.05519, https://arxiv.org/abs/2408.05519. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Foundations of $k$-Edge Geodetic Graphs (`arXiv:2408.05519`)

Foundational definitions and basic properties for $k$-geodesics, $k$-edge geodetic graphs,
$[n]$-edge geodetic graphs, $k$-geodesic edge covers, the $k$-geodesic generator number
$\mathrm{gen}_k(G)$, and the edge geodetic dimension and maximum generator number $\mathrm{gen}(G)$,
together with finite-graph degree and edge bounds, isomorphism invariance, and witnesses on `Fin 3`.

## Main declarations

* `IsKGeodesic`, `isKGeodesic_def`, `isKGeodesic_iff`, `IsKGeodesic.isGeodesic`,
  `IsKGeodesic.isPath`, `IsKGeodesic.length_eq`, `IsKGeodesic.dist_eq`, `IsKGeodesic.reverse`,
  `isKGeodesic_reverse_iff`, `IsKGeodesic.map_iso`, `isKGeodesic_one_iff_adj`,
  `exists_isKGeodesic_one_iff_adj`, `IsKGeodesic.exists_subwalk_isKGeodesic_of_mem_edges`,
  `exists_subwalk_isKGeodesic_of_mem_support`.
* `IsEdgeGeodetic`, `isEdgeGeodetic_def`, `isEdgeGeodetic_iff`, `isEdgeGeodetic_one`,
  `isEdgeGeodetic_of_edgeSet_eq_empty`, `IsEdgeGeodetic.mono`, `iso_isEdgeGeodetic_iff`,
  `not_isEdgeGeodetic_of_card_le`, `IsEdgeGeodetic.exists_isKGeodesic_of_not_isIsolated`.
* `IsExactEdgeGeodetic`, `isExactEdgeGeodetic_def`, `isExactEdgeGeodetic_iff`,
  `IsExactEdgeGeodetic.isEdgeGeodetic`, `IsExactEdgeGeodetic.not_isEdgeGeodetic_succ`,
  `IsExactEdgeGeodetic.edgeSet_nonempty`, `IsExactEdgeGeodetic.one_le`,
  `IsExactEdgeGeodetic.unique`, `exists_isExactEdgeGeodetic_of_edgeSet_nonempty`,
  `iso_isExactEdgeGeodetic_iff`.
* `IsKGeodesicSubgraph`, `isKGeodesicSubgraph_def`, `isKGeodesicSubgraph_iff`,
  `IsKGeodesicSubgraph.ncard_edgeSet`, `IsKGeodesicSubgraph.ncard_incident_edgeSet_le_two`,
  `IsKGeodesicSubgraph.map_iso`, `IsKGeodesicEdgeCover`, `isKGeodesicEdgeCover_def`,
  `isKGeodesicEdgeCover_iff`, `geodesicGenENum`, `geodesicGenENum_def`, `geodesicGenNum`,
  `geodesicGenNum_def`, `edgeGeodesicDim`, `edgeGeodesicDim_def`, `maxGeodesicGenNum`,
  `maxGeodesicGenNum_def`, `IsExactEdgeGeodetic.edgeGeodesicDim_eq`,
  `IsExactEdgeGeodetic.maxGeodesicGenNum_eq`, `geodesicGenENum_eq_top_of_not_isEdgeGeodetic`,
  `IsEdgeGeodetic.exists_finset_isKGeodesicEdgeCover`, `IsEdgeGeodetic.geodesicGenENum_ne_top`,
  `geodesicGenNum_le_of_isKGeodesicEdgeCover`, `le_geodesicGenNum_of_forall_cover`,
  `ceil_div_le_geodesicGenNum`, `degree_le_two_mul_geodesicGenNum`,
  `degree_le_two_mul_maxGeodesicGenNum`, `maxDegree_le_two_mul_maxGeodesicGenNum`,
  `geodesicGenNum_one_eq_card_edgeFinset`, `iso_geodesicGenENum_eq`, `iso_geodesicGenNum_eq`,
  `iso_edgeGeodesicDim_eq`, `iso_maxGeodesicGenNum_eq`.
* `isExactEdgeGeodetic_pathGraph_three`, `geodesicGenNum_pathGraph_three`,
  `isExactEdgeGeodetic_cycleGraph_three`, `geodesicGenNum_cycleGraph_three`.

## Source correspondence

* `main.tex` (`arXiv:2408.05519`):
  * Lines 88–90 ($k$-geodesic): `IsKGeodesic` and its API.
  * Lines 91–93 ($k$-edge geodetic graph): `IsEdgeGeodetic` and its API.
  * Lines 94–96 (Remark: downward monotonicity for $1 \le i \le k$): `IsEdgeGeodetic.mono`.
  * Lines 97–98 ($[n]$-edge geodetic, $i$-geodesic generator $gen_i(G)$, $gen(G)$):
    `IsExactEdgeGeodetic`, `IsKGeodesicSubgraph`, `IsKGeodesicEdgeCover`,
    `geodesicGenENum`, `geodesicGenNum`, `edgeGeodesicDim`, `maxGeodesicGenNum`.
  * Lines 153–155 (Corollary: $\Delta(G) \le 2|gen(G)|$): `degree_le_two_mul_geodesicGenNum`,
    `degree_le_two_mul_maxGeodesicGenNum`, `maxDegree_le_two_mul_maxGeodesicGenNum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_05519

open SimpleGraph

/-! ### 1. $k$-Geodesic Walks -/

section KGeodesic

variable {V : Type*} {G : SimpleGraph V}

/-- A walk `p : G.Walk u v` is a **$k$-geodesic** if it is a geodesic walk of length `k`. -/
def IsKGeodesic {u v : V} (p : G.Walk u v) (k : ℕ) : Prop :=
  p.IsGeodesic ∧ p.length = k

/-- Definitional expansion of `IsKGeodesic`. -/
theorem isKGeodesic_def {u v : V} (p : G.Walk u v) (k : ℕ) :
    IsKGeodesic p k = (p.IsGeodesic ∧ p.length = k) := by rw [IsKGeodesic]

/-- Logical characterization of `IsKGeodesic`. -/
@[simp, grind =]
theorem isKGeodesic_iff {u v : V} {p : G.Walk u v} {k : ℕ} :
    IsKGeodesic p k ↔ p.IsGeodesic ∧ p.length = k := Iff.rfl

/-- Every $k$-geodesic is a geodesic. -/
theorem IsKGeodesic.isGeodesic {u v : V} {p : G.Walk u v} {k : ℕ} (hp : IsKGeodesic p k) :
    p.IsGeodesic := hp.1

/-- Every $k$-geodesic is a simple path. -/
theorem IsKGeodesic.isPath {u v : V} {p : G.Walk u v} {k : ℕ} (hp : IsKGeodesic p k) :
    p.IsPath := hp.isGeodesic.isPath

/-- A $k$-geodesic has length `k`. -/
theorem IsKGeodesic.length_eq {u v : V} {p : G.Walk u v} {k : ℕ} (hp : IsKGeodesic p k) :
    p.length = k := hp.2

/-- The endpoints of a $k$-geodesic are at graph distance `k`. -/
theorem IsKGeodesic.dist_eq {u v : V} {p : G.Walk u v} {k : ℕ} (hp : IsKGeodesic p k) :
    G.dist u v = k :=
  hp.isGeodesic.symm.trans hp.length_eq

/-- The reversal of a $k$-geodesic is a $k$-geodesic. -/
theorem IsKGeodesic.reverse {u v : V} {p : G.Walk u v} {k : ℕ} (hp : IsKGeodesic p k) :
    IsKGeodesic p.reverse k :=
  ⟨hp.isGeodesic.reverse, by simpa using hp.length_eq⟩

/-- A walk is a $k$-geodesic if and only if its reversal is a $k$-geodesic. -/
theorem isKGeodesic_reverse_iff {u v : V} (p : G.Walk u v) (k : ℕ) :
    IsKGeodesic p.reverse k ↔ IsKGeodesic p k :=
  ⟨fun h ↦ p.reverse_reverse ▸ h.reverse, IsKGeodesic.reverse⟩

/-- Graph isomorphisms preserve $k$-geodesics. -/
theorem IsKGeodesic.map_iso {W : Type*} {H : SimpleGraph W} {u v : V} {p : G.Walk u v} {k : ℕ}
    (hp : IsKGeodesic p k) (e : G ≃g H) : IsKGeodesic (p.map e.toHom) k :=
  ⟨hp.isGeodesic.map_iso e, by simpa using hp.length_eq⟩

/-- A walk is a $1$-geodesic if and only if it is a single-edge walk `Walk.cons h Walk.nil`. -/
theorem isKGeodesic_one_iff_adj {u v : V} (p : G.Walk u v) :
    IsKGeodesic p 1 ↔ ∃ h : G.Adj u v, p = Walk.cons h Walk.nil := by
  refine ⟨fun hp ↦ ?_, fun ⟨h, hp⟩ ↦ hp ▸ ⟨Walk.isGeodesic_cons_nil h, rfl⟩⟩
  cases p with
  | nil => simp at hp
  | cons h q =>
    have hq : q.length = 0 := by
      have hlen := hp.length_eq
      simp only [Walk.length_cons] at hlen
      omega
    have hqnil : q.Nil := Walk.length_eq_zero_iff.mp hq
    cases hqnil
    exact ⟨h, rfl⟩

/-- Two vertices are joined by a $1$-geodesic if and only if they are adjacent. -/
theorem exists_isKGeodesic_one_iff_adj {u v : V} :
    (∃ p : G.Walk u v, IsKGeodesic p 1) ↔ G.Adj u v :=
  ⟨fun ⟨p, hp⟩ ↦ let ⟨h, _⟩ := (isKGeodesic_one_iff_adj p).mp hp; h,
    fun h ↦ ⟨Walk.cons h Walk.nil, (isKGeodesic_one_iff_adj _).mpr ⟨h, rfl⟩⟩⟩

/-- Any edge on a $k$-geodesic lies on an $i$-geodesic subwalk for every `1 ≤ i ≤ k`. -/
theorem IsKGeodesic.exists_subwalk_isKGeodesic_of_mem_edges {u v : V} {p : G.Walk u v}
    {k i : ℕ} (hp : IsKGeodesic p k) (hi : 1 ≤ i) (hik : i ≤ k) {e : Sym2 V}
    (he : e ∈ p.edges) :
    ∃ (x y : V) (q : G.Walk x y), IsKGeodesic q i ∧ e ∈ q.edges := by
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp he
  have hlen : p.length = k := hp.length_eq
  have hidx_k : idx < k := by simpa [hlen] using hidx_lt
  let a : ℕ := min idx (k - i)
  let q := (p.drop a).take i
  have hq_sub : q.IsSubwalk p := (Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _)
  have hq_geo : q.IsGeodesic := hp.isGeodesic.of_isSubwalk hq_sub
  have ha_le : a ≤ k - i := min_le_right _ _
  have ha_idx : a ≤ idx := min_le_left _ _
  have hq_len : q.length = i := by
    simp only [q, Walk.take_length, Walk.drop_length, hlen]
    exact min_eq_left (by omega)
  have hj_lt_i : idx - a < i := by
    by_cases hle : idx ≤ k - i
    · have ha_eq : a = idx := min_eq_left hle
      omega
    · have ha_eq : a = k - i := min_eq_right (le_of_not_ge hle)
      omega
  have hj_lt_edges : idx - a < q.edges.length := by
    rw [Walk.length_edges, hq_len]
    exact hj_lt_i
  have he_mem : e ∈ q.edges := by
    rw [← hidx_eq]
    have hget : q.edges[idx - a]'hj_lt_edges = p.edges[idx]'hidx_lt := by
      simp only [q, Walk.edges_take, Walk.edges_drop, List.getElem_take, List.getElem_drop]
      congr 1
      omega
    rw [← hget]
    exact List.getElem_mem hj_lt_edges
  exact ⟨_, _, q, ⟨hq_geo, hq_len⟩, he_mem⟩

/-- Any vertex on a geodesic `p` lies in the support of a `k`-geodesic subwalk whenever
`k ≤ p.length`. -/
theorem exists_subwalk_isKGeodesic_of_mem_support {u v x : V} {p : G.Walk u v}
    {k : ℕ} (hp : p.IsGeodesic) (hx : x ∈ p.support) (hk : k ≤ p.length) :
    ∃ (a b : V) (q : G.Walk a b), IsKGeodesic q k ∧ x ∈ q.support := by
  obtain ⟨idx, rfl, hidx⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  let a : ℕ := min idx (p.length - k)
  let q := (p.drop a).take k
  have hq_sub : q.IsSubwalk p := (Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _)
  have hq_geo : q.IsGeodesic := hp.of_isSubwalk hq_sub
  have ha_le : a ≤ p.length - k := min_le_right _ _
  have ha_idx : a ≤ idx := min_le_left _ _
  have hq_len : q.length = k := by
    simp only [q, Walk.take_length, Walk.drop_length]
    exact min_eq_left (by omega)
  have hj_le : idx - a ≤ k := by omega
  have hget : q.getVert (idx - a) = p.getVert idx := by
    simp only [q, Walk.take_getVert, min_eq_right hj_le, Walk.drop_getVert]
    congr 1
    omega
  refine ⟨_, _, q, ⟨hq_geo, hq_len⟩, ?_⟩
  rw [← hget]
  exact Walk.getVert_mem_support _ _

end KGeodesic

/-! ### 2. $k$-Edge Geodetic Graphs -/

section EdgeGeodetic

variable {V : Type*}

/-- A simple graph `G` is **$k$-edge geodetic** if every edge of `G` belongs to at least one
$k$-geodesic of `G`. -/
def IsEdgeGeodetic (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ e ∈ G.edgeSet, ∃ (u v : V) (p : G.Walk u v), IsKGeodesic p k ∧ e ∈ p.edges

/-- Definitional expansion of `IsEdgeGeodetic`. -/
theorem isEdgeGeodetic_def (G : SimpleGraph V) (k : ℕ) :
    IsEdgeGeodetic G k =
      ∀ e ∈ G.edgeSet, ∃ (u v : V) (p : G.Walk u v), IsKGeodesic p k ∧ e ∈ p.edges := by
  rw [IsEdgeGeodetic]

/-- Logical characterization of `IsEdgeGeodetic`. -/
@[simp, grind =]
theorem isEdgeGeodetic_iff (G : SimpleGraph V) (k : ℕ) :
    IsEdgeGeodetic G k ↔
      ∀ e ∈ G.edgeSet, ∃ (u v : V) (p : G.Walk u v), IsKGeodesic p k ∧ e ∈ p.edges := Iff.rfl

/-- Every simple graph is $1$-edge geodetic. -/
theorem isEdgeGeodetic_one (G : SimpleGraph V) : IsEdgeGeodetic G 1 := by
  intro e he
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  exact ⟨u, v, Walk.cons huv Walk.nil,
    (isKGeodesic_one_iff_adj _).mpr ⟨huv, rfl⟩, by simp⟩

/-- Any graph with empty edge set is $k$-edge geodetic for every `k`. -/
theorem isEdgeGeodetic_of_edgeSet_eq_empty {G : SimpleGraph V} (h : G.edgeSet = ∅) (k : ℕ) :
    IsEdgeGeodetic G k := by
  intro e he
  simp [h] at he

/-- Downward monotonicity of $k$-edge geodeticity: if `G` is $k$-edge geodetic and `1 ≤ i ≤ k`,
then `G` is $i$-edge geodetic. -/
theorem IsEdgeGeodetic.mono {G : SimpleGraph V} {i k : ℕ} (hG : IsEdgeGeodetic G k)
    (hi : 1 ≤ i) (hik : i ≤ k) : IsEdgeGeodetic G i := by
  intro e he
  obtain ⟨u, v, p, hp, hep⟩ := hG e he
  exact hp.exists_subwalk_isKGeodesic_of_mem_edges hi hik hep

private lemma isEdgeGeodetic_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (hG : IsEdgeGeodetic G k) : IsEdgeGeodetic H k := by
  intro e' he'
  have he0 : Sym2.map e.symm e' ∈ G.edgeSet := e.symm.map_mem_edgeSet_iff.mpr he'
  obtain ⟨u, v, p, hp, hep⟩ := hG _ he0
  refine ⟨e u, e v, p.map e.toHom, hp.map_iso e, ?_⟩
  rw [Walk.edges_map, List.mem_map]
  exact ⟨Sym2.map e.symm e', hep, by simp [Sym2.map_map]⟩

/-- Graph isomorphisms preserve and reflect $k$-edge geodeticity. -/
theorem iso_isEdgeGeodetic_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : IsEdgeGeodetic G k ↔ IsEdgeGeodetic H k :=
  ⟨isEdgeGeodetic_of_iso e, isEdgeGeodetic_of_iso e.symm⟩

/-- A finite graph with at least one edge cannot be $k$-edge geodetic when `Fintype.card V ≤ k`. -/
theorem not_isEdgeGeodetic_of_card_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hne : G.edgeSet.Nonempty) (hk : Fintype.card V ≤ k) : ¬ IsEdgeGeodetic G k := by
  intro hG
  obtain ⟨e, he⟩ := hne
  obtain ⟨u, v, p, hp, -⟩ := hG e he
  have hlt : p.length < Fintype.card V := hp.isPath.length_lt
  have hlen : p.length = k := hp.length_eq
  omega

/-- If `G` is $k$-edge geodetic and `u` is not isolated, then `u` lies on some $k$-geodesic
walk in `G`. -/
theorem IsEdgeGeodetic.exists_isKGeodesic_of_not_isIsolated {G : SimpleGraph V} {k : ℕ} {u : V}
    (hG : IsEdgeGeodetic G k) (hu : ¬ G.IsIsolated u) :
    ∃ (v w : V) (p : G.Walk v w), IsKGeodesic p k ∧ u ∈ p.support := by
  obtain ⟨e, he, hue⟩ := G.not_isIsolated_iff_exists_edgeSet_mem.mp hu
  obtain ⟨v, w, p, hp, hep⟩ := hG e he
  exact ⟨v, w, p, hp, p.mem_support_of_mem_edges hep hue⟩

end EdgeGeodetic

/-! ### 3. Exact $[n]$-Edge Geodetic Graphs -/

section ExactEdgeGeodetic

variable {V : Type*}

/-- A simple graph `G` is **$[n]$-edge geodetic** (`IsExactEdgeGeodetic G n`) if it is
$n$-edge geodetic and not $(n + 1)$-edge geodetic. -/
def IsExactEdgeGeodetic (G : SimpleGraph V) (n : ℕ) : Prop :=
  IsEdgeGeodetic G n ∧ ¬ IsEdgeGeodetic G (n + 1)

/-- Definitional expansion of `IsExactEdgeGeodetic`. -/
theorem isExactEdgeGeodetic_def (G : SimpleGraph V) (n : ℕ) :
    IsExactEdgeGeodetic G n = (IsEdgeGeodetic G n ∧ ¬ IsEdgeGeodetic G (n + 1)) := by
  rw [IsExactEdgeGeodetic]

/-- Logical characterization of `IsExactEdgeGeodetic`. -/
@[simp, grind =]
theorem isExactEdgeGeodetic_iff (G : SimpleGraph V) (n : ℕ) :
    IsExactEdgeGeodetic G n ↔ IsEdgeGeodetic G n ∧ ¬ IsEdgeGeodetic G (n + 1) := Iff.rfl

/-- An $[n]$-edge geodetic graph is $n$-edge geodetic. -/
theorem IsExactEdgeGeodetic.isEdgeGeodetic {G : SimpleGraph V} {n : ℕ}
    (hG : IsExactEdgeGeodetic G n) : IsEdgeGeodetic G n := hG.1

/-- An $[n]$-edge geodetic graph is not $(n + 1)$-edge geodetic. -/
theorem IsExactEdgeGeodetic.not_isEdgeGeodetic_succ {G : SimpleGraph V} {n : ℕ}
    (hG : IsExactEdgeGeodetic G n) : ¬ IsEdgeGeodetic G (n + 1) := hG.2

/-- Every $[n]$-edge geodetic graph has at least one edge. -/
theorem IsExactEdgeGeodetic.edgeSet_nonempty {G : SimpleGraph V} {n : ℕ}
    (hG : IsExactEdgeGeodetic G n) : G.edgeSet.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  exact hG.not_isEdgeGeodetic_succ (isEdgeGeodetic_of_edgeSet_eq_empty hne (n + 1))

/-- If `G` is $[n]$-edge geodetic, then `1 ≤ n`. -/
theorem IsExactEdgeGeodetic.one_le {G : SimpleGraph V} {n : ℕ}
    (hG : IsExactEdgeGeodetic G n) : 1 ≤ n := by
  obtain ⟨e, he⟩ := hG.edgeSet_nonempty
  obtain ⟨u, v, p, hp, hep⟩ := hG.isEdgeGeodetic e he
  have hpos : 0 < p.edges.length := List.length_pos_iff_ne_nil.mpr (List.ne_nil_of_mem hep)
  rw [Walk.length_edges, hp.length_eq] at hpos
  exact hpos

/-- The exact edge geodetic index `n` of a graph `G` is unique. -/
theorem IsExactEdgeGeodetic.unique {G : SimpleGraph V} {m n : ℕ}
    (hm : IsExactEdgeGeodetic G m) (hn : IsExactEdgeGeodetic G n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hlt
  · exact absurd (hn.isEdgeGeodetic.mono (Nat.succ_pos m) hlt) hm.not_isEdgeGeodetic_succ
  · rfl
  · exact absurd (hm.isEdgeGeodetic.mono (Nat.succ_pos n) hlt) hn.not_isEdgeGeodetic_succ

/-- Every finite simple graph with at least one edge is $[n]$-edge geodetic for some `n`. -/
theorem exists_isExactEdgeGeodetic_of_edgeSet_nonempty [Finite V] {G : SimpleGraph V}
    (hne : G.edgeSet.Nonempty) : ∃ n, IsExactEdgeGeodetic G n := by
  classical
  let _ := Fintype.ofFinite V
  let S : Set ℕ := {k : ℕ | IsEdgeGeodetic G k}
  have hneS : S.Nonempty := ⟨1, isEdgeGeodetic_one G⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card V, fun k hk ↦ ?_⟩
    by_contra! hlt
    exact not_isEdgeGeodetic_of_card_le hne hlt.le hk
  have hn_mem : sSup S ∈ S := Nat.sSup_mem hneS hbdd
  have hsucc_notMem : sSup S + 1 ∉ S := fun h ↦ by
    have hle := le_csSup hbdd h
    omega
  exact ⟨sSup S, hn_mem, hsucc_notMem⟩

/-- Graph isomorphisms preserve and reflect $[n]$-edge geodeticity. -/
theorem iso_isExactEdgeGeodetic_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} : IsExactEdgeGeodetic G n ↔ IsExactEdgeGeodetic H n := by
  rw [isExactEdgeGeodetic_iff, isExactEdgeGeodetic_iff,
    iso_isEdgeGeodetic_iff e (k := n), iso_isEdgeGeodetic_iff e (k := n + 1)]

end ExactEdgeGeodetic

/-! ### 4. $k$-Geodesic Subgraphs, Covers, and Generator Numbers -/

section GeodesicGenerator

variable {V : Type*}

/-- A subgraph `H : G.Subgraph` is a **$k$-geodesic subgraph** if it is the subgraph `p.toSubgraph`
of some $k$-geodesic walk `p` in `G`. -/
def IsKGeodesicSubgraph (G : SimpleGraph V) (k : ℕ) (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), IsKGeodesic p k ∧ p.toSubgraph = H

/-- Definitional expansion of `IsKGeodesicSubgraph`. -/
theorem isKGeodesicSubgraph_def (G : SimpleGraph V) (k : ℕ) (H : G.Subgraph) :
    IsKGeodesicSubgraph G k H =
      ∃ (u v : V) (p : G.Walk u v), IsKGeodesic p k ∧ p.toSubgraph = H := by
  rw [IsKGeodesicSubgraph]

/-- Logical characterization of `IsKGeodesicSubgraph`. -/
@[simp, grind =]
theorem isKGeodesicSubgraph_iff (G : SimpleGraph V) (k : ℕ) (H : G.Subgraph) :
    IsKGeodesicSubgraph G k H ↔
      ∃ (u v : V) (p : G.Walk u v), IsKGeodesic p k ∧ p.toSubgraph = H := Iff.rfl

/-- Every $k$-geodesic subgraph has `k` edges. -/
theorem IsKGeodesicSubgraph.ncard_edgeSet {G : SimpleGraph V} {k : ℕ} {H : G.Subgraph}
    (hH : IsKGeodesicSubgraph G k H) : H.edgeSet.ncard = k := by
  classical
  obtain ⟨u, v, p, hp, rfl⟩ := hH
  rw [Walk.edgeSet_toSubgraph, ← Walk.coe_edges_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.isPath.isTrail.edges_nodup, Walk.length_edges, hp.length_eq]

private lemma incidenceSet_eq_image_neighborSet {G : SimpleGraph V} (H : G.Subgraph) (v : V) :
    {e ∈ H.edgeSet | v ∈ e} = (fun x ↦ s(v, x)) '' H.neighborSet v := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [Set.mem_ofPred_eq, Subgraph.mem_edgeSet, Sym2.mem_iff, Set.mem_image,
    Subgraph.mem_neighborSet]
  constructor
  · rintro ⟨hab, rfl | rfl⟩
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, Sym2.eq_swap⟩
  · rintro ⟨x, hvx, heq⟩
    have hadj : H.Adj a b := (Subgraph.adj_congr_of_sym2 heq).mp hvx
    have hvmem : v ∈ s(a, b) := heq ▸ Sym2.mem_mk_left v x
    exact ⟨hadj, Sym2.mem_iff.mp hvmem⟩

private lemma ncard_neighborSet_toSubgraph_le_two {G : SimpleGraph V} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) (v : V) : (p.toSubgraph.neighborSet v).ncard ≤ 2 := by
  by_cases hv : v ∈ p.support
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [Walk.getVert_zero]
      by_cases hnil : p.Nil
      · cases hnil
        simp
      · rw [hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
        decide
    · rcases lt_or_eq_of_le hi with hlt | rfl
      · exact (hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hlt).le
      · rw [Walk.getVert_length]
        by_cases hnil : p.Nil
        · cases hnil
          simp
        · rw [hp.neighborSet_toSubgraph_endpoint hnil, Set.ncard_singleton]
          decide
  · have hsub : p.toSubgraph.neighborSet v = ∅ := by
      ext x
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (p.mem_verts_toSubgraph.mp hadj.fst_mem)
    simp [hsub]

/-- Every vertex is incident to at most `2` edges of any $k$-geodesic subgraph. -/
theorem IsKGeodesicSubgraph.ncard_incident_edgeSet_le_two {G : SimpleGraph V} {k : ℕ}
    {H : G.Subgraph} (hH : IsKGeodesicSubgraph G k H) (v : V) :
    {e ∈ H.edgeSet | v ∈ e}.ncard ≤ 2 := by
  obtain ⟨u, w, p, hp, rfl⟩ := hH
  rw [incidenceSet_eq_image_neighborSet]
  exact (Set.ncard_image_le (Walk.finite_neighborSet_toSubgraph p)).trans
    (ncard_neighborSet_toSubgraph_le_two hp.isPath v)

/-- Graph isomorphisms preserve $k$-geodesic subgraphs. -/
theorem IsKGeodesicSubgraph.map_iso {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {k : ℕ} {H : G.Subgraph} (hH : IsKGeodesicSubgraph G k H) (e : G ≃g G') :
    IsKGeodesicSubgraph G' k (H.map e.toHom) := by
  obtain ⟨u, v, p, hp, rfl⟩ := hH
  exact ⟨e u, e v, p.map e.toHom, hp.map_iso e, Walk.toSubgraph_map e.toHom p⟩

/-- A set `S : Set G.Subgraph` is a **$k$-geodesic edge cover** of `G` if every member of `S` is
a $k$-geodesic subgraph and every edge of `G` belongs to at least one member of `S`. -/
def IsKGeodesicEdgeCover (G : SimpleGraph V) (k : ℕ) (S : Set G.Subgraph) : Prop :=
  (∀ H ∈ S, IsKGeodesicSubgraph G k H) ∧ ∀ e ∈ G.edgeSet, ∃ H ∈ S, e ∈ H.edgeSet

/-- Definitional expansion of `IsKGeodesicEdgeCover`. -/
theorem isKGeodesicEdgeCover_def (G : SimpleGraph V) (k : ℕ) (S : Set G.Subgraph) :
    IsKGeodesicEdgeCover G k S =
      ((∀ H ∈ S, IsKGeodesicSubgraph G k H) ∧ ∀ e ∈ G.edgeSet, ∃ H ∈ S, e ∈ H.edgeSet) := by
  rw [IsKGeodesicEdgeCover]

/-- Logical characterization of `IsKGeodesicEdgeCover`. -/
@[simp, grind =]
theorem isKGeodesicEdgeCover_iff (G : SimpleGraph V) (k : ℕ) (S : Set G.Subgraph) :
    IsKGeodesicEdgeCover G k S ↔
      (∀ H ∈ S, IsKGeodesicSubgraph G k H) ∧ ∀ e ∈ G.edgeSet, ∃ H ∈ S, e ∈ H.edgeSet := Iff.rfl

/-- The extended-natural **$k$-geodesic generator number** of `G`, i.e., the infimum of `S.encard`
over all $k$-geodesic edge covers `S` of `G` (equal to `⊤` if none exists). -/
noncomputable def geodesicGenENum (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ S : Set G.Subgraph, IsKGeodesicEdgeCover G k S ∧ S.encard = n }

/-- Definitional expansion of `geodesicGenENum`. -/
theorem geodesicGenENum_def (G : SimpleGraph V) (k : ℕ) :
    geodesicGenENum G k =
      sInf { n : ℕ∞ | ∃ S : Set G.Subgraph, IsKGeodesicEdgeCover G k S ∧ S.encard = n } := by
  rw [geodesicGenENum]

/-- The natural-number **$k$-geodesic generator number** $|\mathrm{gen}_k(G)|$ of `G` (taking
default `0` when `geodesicGenENum G k = ⊤`). -/
noncomputable def geodesicGenNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (geodesicGenENum G k).toNat

/-- Definitional expansion of `geodesicGenNum`. -/
theorem geodesicGenNum_def (G : SimpleGraph V) (k : ℕ) :
    geodesicGenNum G k = (geodesicGenENum G k).toNat := by
  rw [geodesicGenNum]

/-- The **edge geodetic dimension** of `G`, defined as the supremum of all `k : ℕ` for which `G`
is $k$-edge geodetic. -/
noncomputable def edgeGeodesicDim (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | IsEdgeGeodetic G k }

/-- Definitional expansion of `edgeGeodesicDim`. -/
theorem edgeGeodesicDim_def (G : SimpleGraph V) :
    edgeGeodesicDim G = sSup { k : ℕ | IsEdgeGeodetic G k } := by
  rw [edgeGeodesicDim]

/-- The **maximum geodesic generator number** $|\mathrm{gen}(G)|$ of `G`, evaluated at
`edgeGeodesicDim G`. -/
noncomputable def maxGeodesicGenNum (G : SimpleGraph V) : ℕ :=
  geodesicGenNum G (edgeGeodesicDim G)

/-- Definitional expansion of `maxGeodesicGenNum`. -/
theorem maxGeodesicGenNum_def (G : SimpleGraph V) :
    maxGeodesicGenNum G = geodesicGenNum G (edgeGeodesicDim G) := by
  rw [maxGeodesicGenNum]

/-- If `G` is $[n]$-edge geodetic, then `edgeGeodesicDim G = n`. -/
theorem IsExactEdgeGeodetic.edgeGeodesicDim_eq {G : SimpleGraph V} {n : ℕ}
    (hG : IsExactEdgeGeodetic G n) : edgeGeodesicDim G = n := by
  have hbdd : BddAbove { k : ℕ | IsEdgeGeodetic G k } := by
    refine ⟨n, fun k hk ↦ ?_⟩
    by_contra! hlt
    exact hG.not_isEdgeGeodetic_succ (hk.mono (Nat.succ_pos n) hlt)
  exact le_antisymm (csSup_le ⟨n, hG.isEdgeGeodetic⟩ fun k hk ↦ by
    by_contra! hlt
    exact hG.not_isEdgeGeodetic_succ (hk.mono (Nat.succ_pos n) hlt))
    (le_csSup hbdd hG.isEdgeGeodetic)

/-- If `G` is $[n]$-edge geodetic, then `maxGeodesicGenNum G = geodesicGenNum G n`. -/
theorem IsExactEdgeGeodetic.maxGeodesicGenNum_eq {G : SimpleGraph V} {n : ℕ}
    (hG : IsExactEdgeGeodetic G n) : maxGeodesicGenNum G = geodesicGenNum G n := by
  rw [maxGeodesicGenNum_def, hG.edgeGeodesicDim_eq]

/-- If `G` is not $k$-edge geodetic, then `geodesicGenENum G k = ⊤`. -/
theorem geodesicGenENum_eq_top_of_not_isEdgeGeodetic {G : SimpleGraph V} {k : ℕ}
    (hG : ¬ IsEdgeGeodetic G k) : geodesicGenENum G k = ⊤ := by
  have hempty :
      { n : ℕ∞ | ∃ S : Set G.Subgraph, IsKGeodesicEdgeCover G k S ∧ S.encard = n } = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro S hS _
    apply hG
    intro e he
    obtain ⟨H, hHS, heH⟩ := hS.2 e he
    obtain ⟨u, v, p, hp, rfl⟩ := hS.1 H hHS
    exact ⟨u, v, p, hp, p.mem_edges_toSubgraph.mp heH⟩
  rw [geodesicGenENum_def, hempty, sInf_empty]

private lemma isKGeodesicEdgeCover_all {G : SimpleGraph V} {k : ℕ} (hG : IsEdgeGeodetic G k) :
    IsKGeodesicEdgeCover G k { H : G.Subgraph | IsKGeodesicSubgraph G k H } := by
  refine ⟨fun _ hH ↦ hH, fun e he ↦ ?_⟩
  obtain ⟨u, v, p, hp, hep⟩ := hG e he
  exact ⟨p.toSubgraph, ⟨u, v, p, hp, rfl⟩, p.mem_edges_toSubgraph.mpr hep⟩

/-- On a finite $k$-edge geodetic graph, there exists a finite $k$-geodesic edge cover achieving
cardinality `geodesicGenNum G k`. -/
theorem IsEdgeGeodetic.exists_finset_isKGeodesicEdgeCover [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsEdgeGeodetic G k) :
    ∃ S : Finset G.Subgraph,
      IsKGeodesicEdgeCover G k (S : Set G.Subgraph) ∧ S.card = geodesicGenNum G k := by
  classical
  let A : Set ℕ∞ :=
    { n : ℕ∞ | ∃ S : Set G.Subgraph, IsKGeodesicEdgeCover G k S ∧ S.encard = n }
  let S₀ : Set G.Subgraph := { H : G.Subgraph | IsKGeodesicSubgraph G k H }
  have hS₀ : IsKGeodesicEdgeCover G k S₀ := isKGeodesicEdgeCover_all hG
  have hne : A.Nonempty := ⟨S₀.encard, S₀, hS₀, rfl⟩
  have hmem : geodesicGenENum G k ∈ A := by
    rw [geodesicGenENum_def]
    exact csInf_mem hne
  obtain ⟨S_set, hScover, hSenc⟩ := hmem
  have hSfin : S_set.Finite := Set.toFinite S_set
  refine ⟨hSfin.toFinset, ?_, ?_⟩
  · simpa using hScover
  · have hcast : (hSfin.toFinset.card : ℕ∞) = geodesicGenENum G k := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      exact hSenc
    rw [geodesicGenNum_def, ← hcast, ENat.toNat_natCast]

/-- On a finite $k$-edge geodetic graph, `geodesicGenENum G k ≠ ⊤`. -/
theorem IsEdgeGeodetic.geodesicGenENum_ne_top [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsEdgeGeodetic G k) : geodesicGenENum G k ≠ ⊤ := by
  obtain ⟨S, hScover, -⟩ := hG.exists_finset_isKGeodesicEdgeCover
  have hle : geodesicGenENum G k ≤ (S.card : ℕ∞) :=
    sInf_le ⟨(S : Set G.Subgraph), hScover, Set.encard_coe_eq_coe_finsetCard S⟩
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top S.card) hle

/-- Every finite $k$-geodesic edge cover of `G` has cardinality at least `geodesicGenNum G k`. -/
theorem geodesicGenNum_le_of_isKGeodesicEdgeCover {G : SimpleGraph V} {k : ℕ}
    {S : Finset G.Subgraph} (hS : IsKGeodesicEdgeCover G k (S : Set G.Subgraph)) :
    geodesicGenNum G k ≤ S.card := by
  have hle : geodesicGenENum G k ≤ (S.card : ℕ∞) :=
    sInf_le ⟨(S : Set G.Subgraph), hS, Set.encard_coe_eq_coe_finsetCard S⟩
  rw [geodesicGenNum_def]
  exact ENat.toNat_le_of_le_natCast hle

/-- If every finite $k$-geodesic edge cover of a finite $k$-edge geodetic graph `G` has
cardinality at least `m`, then `m ≤ geodesicGenNum G k`. -/
theorem le_geodesicGenNum_of_forall_cover [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (hG : IsEdgeGeodetic G k)
    (hm : ∀ S : Finset G.Subgraph, IsKGeodesicEdgeCover G k (S : Set G.Subgraph) → m ≤ S.card) :
    m ≤ geodesicGenNum G k := by
  obtain ⟨S, hScover, hScard⟩ := hG.exists_finset_isKGeodesicEdgeCover
  exact hScard ▸ hm S hScover

/-- Lower bound on the $k$-geodesic generator number in terms of edge count:
`⌈|E(G)| / k⌉ ≤ geodesicGenNum G k`. -/
theorem ceil_div_le_geodesicGenNum [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hG : IsEdgeGeodetic G k) :
    (G.edgeFinset.card + k - 1) / k ≤ geodesicGenNum G k := by
  classical
  obtain ⟨S, hScover, hScard⟩ := hG.exists_finset_isKGeodesicEdgeCover
  rw [← hScard]
  have hsub : G.edgeFinset ⊆ S.biUnion (fun H ↦ H.edgeSet.toFinset) := by
    intro e he
    rw [mem_edgeFinset] at he
    obtain ⟨H, hHS, heH⟩ := hScover.2 e he
    exact Finset.mem_biUnion.mpr ⟨H, hHS, Set.mem_toFinset.mpr heH⟩
  have hcard : G.edgeFinset.card ≤ k * S.card := by
    calc
      G.edgeFinset.card ≤ (S.biUnion (fun H ↦ H.edgeSet.toFinset)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ H ∈ S, H.edgeSet.toFinset.card := Finset.card_biUnion_le
      _ = ∑ _H ∈ S, k := by
        refine Finset.sum_congr rfl fun H hHS ↦ ?_
        rw [← Set.ncard_eq_toFinset_card']
        exact (hScover.1 H hHS).ncard_edgeSet
      _ = k * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hlt : G.edgeFinset.card + k - 1 < k * (S.card + 1) := by
    have hk_pos : 0 < k := hk
    calc
      G.edgeFinset.card + k - 1 ≤ k * S.card + k - 1 := by omega
      _ < k * S.card + k := by omega
      _ = k * (S.card + 1) := by ring
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm]; exact hlt))

/-- Degree bound (`d(v) ≤ 2 * |gen_k(G)|`): on any finite $k$-edge geodetic graph `G`,
every vertex satisfies `G.degree v ≤ 2 * geodesicGenNum G k`. -/
theorem degree_le_two_mul_geodesicGenNum [Finite V] {G : SimpleGraph V} {k : ℕ} (v : V)
    [Fintype (G.neighborSet v)] (hG : IsEdgeGeodetic G k) :
    G.degree v ≤ 2 * geodesicGenNum G k := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨S, hScover, hScard⟩ := hG.exists_finset_isKGeodesicEdgeCover
  rw [← hScard, ← G.card_incidenceFinset_eq_degree]
  have hsub : G.incidenceFinset v ⊆ S.biUnion (fun H ↦ ({e ∈ H.edgeSet | v ∈ e}).toFinset) := by
    intro e he
    rw [mem_incidenceFinset] at he
    rcases he with ⟨heG, hev⟩
    obtain ⟨H, hHS, heH⟩ := hScover.2 e heG
    exact Finset.mem_biUnion.mpr ⟨H, hHS, Set.mem_toFinset.mpr ⟨heH, hev⟩⟩
  calc
    (G.incidenceFinset v).card ≤
        (S.biUnion (fun H ↦ ({e ∈ H.edgeSet | v ∈ e}).toFinset)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ H ∈ S, ({e ∈ H.edgeSet | v ∈ e}).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _H ∈ S, 2 := by
      refine Finset.sum_le_sum fun H hHS ↦ ?_
      rw [← Set.ncard_eq_toFinset_card']
      exact (hScover.1 H hHS).ncard_incident_edgeSet_le_two v
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Vertex-degree bound for the maximum geodesic generator number (`d(v) ≤ 2 * |gen(G)|`) on any
finite graph `G`. -/
theorem degree_le_two_mul_maxGeodesicGenNum [Finite V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    G.degree v ≤ 2 * maxGeodesicGenNum G := by
  by_cases hne : G.edgeSet.Nonempty
  · obtain ⟨k, hk⟩ := exists_isExactEdgeGeodetic_of_edgeSet_nonempty hne
    rw [hk.maxGeodesicGenNum_eq]
    exact degree_le_two_mul_geodesicGenNum v hk.isEdgeGeodetic
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hbot : G = ⊥ := edgeSet_eq_empty.mp hne
    subst hbot
    simp

/-- **Corollary (`\Delta(G) ≤ 2|gen(G)|`, `main.tex` lines 153–155)**: on any finite graph `G`,
`G.maxDegree ≤ 2 * maxGeodesicGenNum G`. -/
theorem maxDegree_le_two_mul_maxGeodesicGenNum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxDegree ≤ 2 * maxGeodesicGenNum G :=
  G.maxDegree_le_of_forall_degree_le _ fun v ↦ degree_le_two_mul_maxGeodesicGenNum G v

/-- On any finite graph `G`, the $1$-geodesic generator number equals the number of edges. -/
theorem geodesicGenNum_one_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : geodesicGenNum G 1 = G.edgeFinset.card := by
  classical
  refine le_antisymm ?_ ?_
  · let hout : ∀ x : Sym2 V, s(x.out.1, x.out.2) = x := fun x ↦ Quot.out_eq x
    let f : Sym2 V → G.Subgraph := fun e ↦
      if he : e ∈ G.edgeSet then
        G.subgraphOfAdj (by rw [← G.mem_edgeSet, hout e]; exact he)
      else ⊥
    let S : Finset G.Subgraph := G.edgeFinset.image f
    have hScover : IsKGeodesicEdgeCover G 1 (S : Set G.Subgraph) := by
      refine ⟨fun H hH ↦ ?_, fun e he ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_image] at hH
        obtain ⟨e, he_fin, rfl⟩ := hH
        have he_set : e ∈ G.edgeSet := mem_edgeFinset.mp he_fin
        have hadj : G.Adj e.out.1 e.out.2 := by rw [← G.mem_edgeSet, hout e]; exact he_set
        simp only [f, he_set, ↓reduceDIte]
        exact ⟨e.out.1, e.out.2, hadj.toWalk,
          (isKGeodesic_one_iff_adj _).mpr ⟨hadj, rfl⟩, hadj.toSubgraph_toWalk⟩
      · refine ⟨f e, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (mem_edgeFinset.mpr he)), ?_⟩
        simp only [f, he, ↓reduceDIte, edgeSet_subgraphOfAdj, Set.mem_singleton_iff]
        exact (hout e).symm
    exact (geodesicGenNum_le_of_isKGeodesicEdgeCover hScover).trans Finset.card_image_le
  · have h := ceil_div_le_geodesicGenNum (G := G) (k := 1) le_rfl (isEdgeGeodetic_one G)
    simpa using h

private lemma subgraphMap_symm_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (K : G.Subgraph) : (K.map e.toHom).map e.symm.toHom = K := by
  rw [← Subgraph.map_comp, e.symm_toHom_comp_toHom, Subgraph.map_id]

private lemma isKGeodesicEdgeCover_image_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {S : Set G.Subgraph} (hS : IsKGeodesicEdgeCover G k S) :
    IsKGeodesicEdgeCover H k (Subgraph.map e.toHom '' S) := by
  refine ⟨?_, ?_⟩
  · rintro K' ⟨K, hKS, rfl⟩
    exact (hS.1 K hKS).map_iso e
  · intro e' he'
    have he0 : Sym2.map e.symm e' ∈ G.edgeSet := e.symm.map_mem_edgeSet_iff.mpr he'
    obtain ⟨K, hKS, heK⟩ := hS.2 _ he0
    refine ⟨K.map e.toHom, Set.mem_image_of_mem _ hKS, ?_⟩
    rw [Subgraph.edgeSet_map, Set.mem_image]
    exact ⟨Sym2.map e.symm e', heK, by simp [Sym2.map_map]⟩

/-- Graph isomorphisms preserve the extended-natural $k$-geodesic generator number. -/
theorem iso_geodesicGenENum_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : geodesicGenENum G k = geodesicGenENum H k := by
  have heq :
      { n : ℕ∞ | ∃ S : Set G.Subgraph, IsKGeodesicEdgeCover G k S ∧ S.encard = n } =
        { n : ℕ∞ | ∃ T : Set H.Subgraph, IsKGeodesicEdgeCover H k T ∧ T.encard = n } := by
    have hinjG : Function.Injective (Subgraph.map e.toHom) :=
      Function.LeftInverse.injective (subgraphMap_symm_map e)
    have hinjH : Function.Injective (Subgraph.map e.symm.toHom) :=
      Function.LeftInverse.injective (subgraphMap_symm_map e.symm)
    ext n
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨Subgraph.map e.toHom '' S, isKGeodesicEdgeCover_image_map e hS,
        hinjG.encard_image S⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨Subgraph.map e.symm.toHom '' T, isKGeodesicEdgeCover_image_map e.symm hT,
        hinjH.encard_image T⟩
  simp only [geodesicGenENum_def, heq]

/-- Graph isomorphisms preserve the $k$-geodesic generator number. -/
theorem iso_geodesicGenNum_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : geodesicGenNum G k = geodesicGenNum H k := by
  rw [geodesicGenNum_def, geodesicGenNum_def, iso_geodesicGenENum_eq e]

/-- Graph isomorphisms preserve the edge geodetic dimension. -/
theorem iso_edgeGeodesicDim_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : edgeGeodesicDim G = edgeGeodesicDim H := by
  have heq : { k : ℕ | IsEdgeGeodetic G k } = { k : ℕ | IsEdgeGeodetic H k } := by
    ext k
    exact iso_isEdgeGeodetic_iff e
  rw [edgeGeodesicDim_def, edgeGeodesicDim_def, heq]

/-- Graph isomorphisms preserve the maximum geodesic generator number. -/
theorem iso_maxGeodesicGenNum_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : maxGeodesicGenNum G = maxGeodesicGenNum H := by
  rw [maxGeodesicGenNum_def, maxGeodesicGenNum_def, iso_edgeGeodesicDim_eq e,
    iso_geodesicGenNum_eq e]

end GeodesicGenerator

/-! ### 5. Small Benchmark Witnesses on `Fin 3` -/

section Witnesses

private def pathGraphThreeWalk : (pathGraph 3).Walk 0 2 :=
  Walk.cons (by decide : (pathGraph 3).Adj 0 1)
    (Walk.cons (by decide : (pathGraph 3).Adj 1 2) Walk.nil)

private lemma pathGraphThreeWalk_isKGeodesic : IsKGeodesic pathGraphThreeWalk 2 := by
  refine ⟨?_, rfl⟩
  rw [Walk.isGeodesic_iff]
  have hle : (pathGraph 3).dist 0 2 ≤ 2 := dist_le pathGraphThreeWalk
  have hpos : 0 < (pathGraph 3).dist 0 2 :=
    (connected_pathGraph_add_one 2 0 2).pos_dist_of_ne (by decide)
  have hne1 : (pathGraph 3).dist 0 2 ≠ 1 := fun h1 ↦
    (by decide : ¬ (pathGraph 3).Adj 0 2) (dist_eq_one_iff_adj.mp h1)
  have hlen : pathGraphThreeWalk.length = 2 := rfl
  omega

private lemma mem_edges_pathGraphThreeWalk {e : Sym2 (Fin 3)} (he : e ∈ (pathGraph 3).edgeSet) :
    e ∈ pathGraphThreeWalk.edges := by
  induction e using Sym2.ind with | _ u v =>
  have huv : (pathGraph 3).Adj u v := (pathGraph 3).mem_edgeSet.mp he
  fin_cases u <;> fin_cases v
  all_goals
    try (exfalso; revert huv; decide)
  · simp [pathGraphThreeWalk]
  · simp [pathGraphThreeWalk]
  · simp [pathGraphThreeWalk]
  · simp [pathGraphThreeWalk]

/-- The $3$-vertex path graph `pathGraph 3` is $[2]$-edge geodetic. -/
theorem isExactEdgeGeodetic_pathGraph_three : IsExactEdgeGeodetic (pathGraph 3) 2 := by
  refine ⟨fun e he ↦ ⟨0, 2, pathGraphThreeWalk, pathGraphThreeWalk_isKGeodesic,
    mem_edges_pathGraphThreeWalk he⟩, ?_⟩
  exact not_isEdgeGeodetic_of_card_le ⟨s(0, 1), by decide⟩ (by decide)

/-- The $2$-geodesic generator number of `pathGraph 3` is `1`. -/
theorem geodesicGenNum_pathGraph_three : geodesicGenNum (pathGraph 3) 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have hcov :
        IsKGeodesicEdgeCover (pathGraph 3) 2 ({pathGraphThreeWalk.toSubgraph} : Finset _) := by
      refine ⟨fun H hH ↦ ?_, fun e he ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_singleton] at hH
        subst hH
        exact ⟨0, 2, pathGraphThreeWalk, pathGraphThreeWalk_isKGeodesic, rfl⟩
      · exact ⟨pathGraphThreeWalk.toSubgraph, by simp,
          pathGraphThreeWalk.mem_edges_toSubgraph.mpr (mem_edges_pathGraphThreeWalk he)⟩
    simpa using geodesicGenNum_le_of_isKGeodesicEdgeCover hcov
  · obtain ⟨S, hScover, hScard⟩ :=
      isExactEdgeGeodetic_pathGraph_three.isEdgeGeodetic.exists_finset_isKGeodesicEdgeCover
    obtain ⟨H, hHS, -⟩ := hScover.2 s(0, 1) (by decide)
    rw [← hScard]
    exact Finset.card_pos.mpr ⟨H, hHS⟩

/-- The $3$-cycle `cycleGraph 3` is $[1]$-edge geodetic. -/
theorem isExactEdgeGeodetic_cycleGraph_three : IsExactEdgeGeodetic (cycleGraph 3) 1 := by
  refine ⟨isEdgeGeodetic_one (cycleGraph 3), fun h2 ↦ ?_⟩
  obtain ⟨u, v, p, hp, -⟩ := h2 s(0, 1) (by decide)
  have hdist : (cycleGraph 3).dist u v = 2 := hp.dist_eq
  rw [cycleGraph_three_eq_top] at hdist
  classical
  by_cases huv : u = v <;> simp [dist_top, huv] at hdist

/-- The $1$-geodesic generator number of `cycleGraph 3` is `3`. -/
theorem geodesicGenNum_cycleGraph_three : geodesicGenNum (cycleGraph 3) 1 = 3 := by
  rw [geodesicGenNum_one_eq_card_edgeFinset]
  classical
  have iso : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    ⟨Equiv.refl _, by simp [cycleGraph_three_eq_top]⟩
  rw [Iso.card_edgeFinset_eq iso, card_edgeFinset_top_eq_card_choose_two]
  decide

end Witnesses

end Papers.arxiv_2408_05519
