module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Melent'ev, "Search for shortest paths
   based on a projective description of unweighted graphs", arXiv:2410.18772,
   https://arxiv.org/abs/2410.18772, DOI: https://doi.org/10.1134/S1995080225610161. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2410_18772.Defs

import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Graph Projections, Inverse Projections, and Lemma 1 (Bellman–Dijkstra Optimality)

This module proves the structural properties of unweighted mixed-graph distances, eccentricities,
direct projections $P_k(u)$, inverse projections $\bar{P}_k(u)$, replicas, and refined projections
$P'(u)$ from Sections 2 and 3 of `arXiv:2410.18772`:

* Directed metric API (`edist`, `outEccentricity`, `inEccentricity`, `ediameter`, `inEdiameter`),
  exact reversal duality (`edist_reverse`, `inEccentricity_eq_outEccentricity_reverse`,
  `inEdiameter_eq_ediameter`), monotonicity under subgraph inclusion (`edist_anti`,
  `outEccentricity_anti`, `ediameter_anti`), and exact agreement with Mathlib's `SimpleGraph.edist`
  (`edist_ofSimpleGraph`).
* Characterization of projection levels `projLevelSet` as simple paths of length `k`
  (`mem_projLevelSet_iff`), path reversal along undirected edges
  (`reverse_mem_projLevelSet_of_undirected`), vertex-completeness via eccentricity
  (`isVertexComplete_iff_outEccentricity_le`, `isInvVertexComplete_iff_inEccentricity_le`),
  and edge-completeness / replica-cycle scope theorems and witnesses.
* **Lemma 1** (`lemma_1_lowest_level`, `lemma_1_nonminimal_pruning`, §3, `paper.md:135-137`) and
  exact shortest-path characterization of refined projections `P'(u)`
  (`mem_refinedProjLevelSet_iff_isShortestPath`, `mem_refinedProjUpTo_iff_isShortestPath`,
  §3, `paper.md:148`).
-/

public section

namespace Papers.arxiv_2410_18772

open TauCeti

section DirectedMetric

variable {V : Type*}

private theorem arrowWalk_length_cons {G : Digraph V} {u v w : V}
    (p : ArrowWalk G.AdjHom u v) (e : G.AdjHom v w) :
    (p.cons e).length = p.length + 1 := by
  rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
    ArrowWalk.length_arrows, List.length_singleton]

private theorem arrowWalk_length_vertices {G : Digraph V} {u v : V}
    (p : ArrowWalk G.AdjHom u v) : p.vertices.length = p.length + 1 := by
  rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
    ArrowWalk.length_arrows]

/-- Every directed walk from `u` to `v` upper-bounds `edist G u v`. -/
theorem edist_le_length {G : Digraph V} {u v : V} (p : ArrowWalk G.AdjHom u v) :
    edist G u v ≤ p.length := by
  rw [edist_eq_iInf]
  exact iInf_le (fun q : ArrowWalk G.AdjHom u v ↦ (q.length : ℕ∞)) p

/-- The distance from a vertex to itself is `0`. -/
@[simp]
theorem edist_self (G : Digraph V) (u : V) : edist G u u = 0 :=
  le_antisymm (edist_le_length (ArrowWalk.nil u)) bot_le

/-- Zero extended distance characterizes equality of vertices. -/
@[simp]
theorem edist_eq_zero_iff {G : Digraph V} {u v : V} : edist G u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    have h1 : (1 : ℕ∞) ≤ edist G u v := by
      rw [edist_eq_iInf]
      refine le_iInf fun p ↦ ?_
      have hpos : 0 < p.length := by
        cases p with
        | nil => exact False.elim (hne rfl)
        | cons _ _ => exact Nat.succ_pos _
      exact_mod_cast hpos
    rw [h] at h1
    exact absurd h1 (by decide)
  · rintro rfl
    exact edist_self G u

/-- If no walk connects `u` to `v`, the extended distance is `⊤`. -/
theorem edist_eq_top_of_isEmpty {G : Digraph V} {u v : V}
    (h : IsEmpty (ArrowWalk G.AdjHom u v)) : edist G u v = ⊤ := by
  rw [edist_eq_iInf]
  exact iInf_of_empty _

/-- Finite extended distance is equivalent to existence of a directed walk. -/
theorem edist_ne_top_iff_nonempty {G : Digraph V} {u v : V} :
    edist G u v ≠ ⊤ ↔ Nonempty (ArrowWalk G.AdjHom u v) := by
  constructor
  · intro h
    by_contra hne
    exact h (edist_eq_top_of_isEmpty (not_nonempty_iff.mp hne))
  · rintro ⟨p⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top p.length) (edist_le_length p)

/-- Whenever `v` is reachable from `u`, some walk achieves the exact distance `edist G u v`. -/
theorem exists_walk_length_eq_edist {G : Digraph V} {u v : V}
    (h : Nonempty (ArrowWalk G.AdjHom u v)) :
    ∃ p : ArrowWalk G.AdjHom u v, (p.length : ℕ∞) = edist G u v := by
  have hne : (Set.range fun p : ArrowWalk G.AdjHom u v ↦ p.length).Nonempty := by
    obtain ⟨p₀⟩ := h
    exact ⟨p₀.length, p₀, rfl⟩
  obtain ⟨p, hp⟩ := Nat.sInf_mem hne
  dsimp only at hp
  refine ⟨p, le_antisymm ?_ (edist_le_length p)⟩
  rw [edist_eq_iInf]
  refine le_iInf fun q ↦ ?_
  have hle : p.length ≤ q.length := by
    rw [hp]
    exact Nat.sInf_le ⟨q, rfl⟩
  exact_mod_cast hle

/-- Every directed walk contains a simple path (`ArrowWalk.IsPath`) of no greater length. -/
theorem exists_isPath_length_le {G : Digraph V} {u v : V} (p : ArrowWalk G.AdjHom u v) :
    ∃ q : ArrowWalk G.AdjHom u v, q.IsPath ∧ q.length ≤ p.length := by
  classical
  obtain ⟨q, hq, hsub⟩ := ArrowWalk.exists_isPath_arrows_subset p
  refine ⟨q, hq, ?_⟩
  have hcard : q.arrows.toFinset.card ≤ p.arrows.toFinset.card :=
    Finset.card_le_card fun a ha ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp ha))
  rw [List.toFinset_card_of_nodup hq.nodup_arrows] at hcard
  have hle : p.arrows.toFinset.card ≤ p.arrows.length := List.toFinset_card_le p.arrows
  simpa only [ArrowWalk.length_arrows] using hcard.trans hle

/-- Whenever `v` is reachable from `u`, some simple directed path achieves `edist G u v`. -/
theorem exists_isPath_length_eq_edist {G : Digraph V} {u v : V}
    (h : Nonempty (ArrowWalk G.AdjHom u v)) :
    ∃ p : ArrowWalk G.AdjHom u v, p.IsPath ∧ (p.length : ℕ∞) = edist G u v := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_edist h
  obtain ⟨q, hq, hle⟩ := exists_isPath_length_le p
  refine ⟨q, hq, le_antisymm ?_ (edist_le_length q)⟩
  calc
    (q.length : ℕ∞) ≤ (p.length : ℕ∞) := by exact_mod_cast hle
    _ = edist G u v := hp

/-- Every shortest walk is automatically a simple path (`ArrowWalk.IsPath`). -/
theorem isPath_of_length_eq_edist {G : Digraph V} {u v : V} {p : ArrowWalk G.AdjHom u v}
    (hp : (p.length : ℕ∞) = edist G u v) : p.IsPath := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  by_contra hnot
  rw [ArrowWalk.isPath_def] at hnot
  have hex : ∀ {w : V} (r : ArrowWalk G.AdjHom u w), ¬ r.vertices.Nodup →
      ∃ q : ArrowWalk G.AdjHom u w, q.length < r.length := by
    intro w r
    induction r with
    | nil => intro h; exact False.elim (h (List.nodup_singleton _))
    | @cons w z r e ih =>
      intro hdup
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append] at hdup
      by_cases hr : r.vertices.Nodup
      · have hz : z ∈ r.vertices := by
          by_contra hnz
          apply hdup
          refine ⟨hr, List.nodup_singleton z, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb
          subst hb
          exact hnz (hab ▸ ha)
        obtain ⟨r₁, r₂, hcomp⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ _ _ r _ hz
        have hcomp' : r = r₁.comp r₂ := hcomp
        have hlen : r₁.length + r₂.length = r.length := by
          rw [hcomp']
          exact (@Quiver.Path.length_comp V ⟨G.AdjHom⟩ _ _ r₁ _ r₂).symm
        have hcons_len : (r.cons e).length = r.length + 1 := arrowWalk_length_cons r e
        dsimp only [ArrowWalk.length] at hlen hcons_len ⊢
        exact ⟨r₁, by omega⟩
      · obtain ⟨q, hq⟩ := ih hr
        have h1 : (q.cons e).length = q.length + 1 := arrowWalk_length_cons q e
        have h2 : (r.cons e).length = r.length + 1 := arrowWalk_length_cons r e
        dsimp only [ArrowWalk.length] at hq h1 h2 ⊢
        exact ⟨ArrowWalk.cons q e, by omega⟩
  obtain ⟨q, hq⟩ := hex p hnot
  have hle : edist G u v ≤ q.length := edist_le_length q
  rw [← hp] at hle
  have hle' : p.length ≤ q.length := by exact_mod_cast hle
  omega

/-- Triangle inequality for directed unweighted distance. -/
theorem edist_triangle (G : Digraph V) (u v w : V) :
    edist G u w ≤ edist G u v + edist G v w := by
  by_cases huv : Nonempty (ArrowWalk G.AdjHom u v)
  · by_cases hvw : Nonempty (ArrowWalk G.AdjHom v w)
    · obtain ⟨p, hp⟩ := exists_walk_length_eq_edist huv
      obtain ⟨q, hq⟩ := exists_walk_length_eq_edist hvw
      rw [← hp, ← hq]
      have hlen : (p.comp q).length = p.length + q.length :=
        @Quiver.Path.length_comp V ⟨G.AdjHom⟩ _ _ p _ q
      calc
        edist G u w ≤ ((p.comp q).length : ℕ∞) := edist_le_length (p.comp q)
        _ = (p.length : ℕ∞) + (q.length : ℕ∞) := by rw [hlen, Nat.cast_add]
    · rw [edist_eq_top_of_isEmpty (not_nonempty_iff.mp hvw), add_top]
      exact le_top
  · rw [edist_eq_top_of_isEmpty (not_nonempty_iff.mp huv), top_add]
    exact le_top

/-- An edge or arc `(u, v)` bounds `edist G u v ≤ 1`. -/
theorem edist_le_one_of_adj {G : Digraph V} {u v : V} (h : G.Adj u v) :
    edist G u v ≤ 1 :=
  edist_le_length ((ArrowWalk.nil u).cons ⟨h⟩)

/-- An edge or arc between distinct vertices gives `edist G u v = 1`. -/
theorem edist_eq_one_of_adj_of_ne {G : Digraph V} {u v : V} (h : G.Adj u v) (hne : u ≠ v) :
    edist G u v = 1 := by
  apply le_antisymm (edist_le_one_of_adj h)
  have hne0 : edist G u v ≠ 0 := by
    intro h0
    exact hne (edist_eq_zero_iff.mp h0)
  cases hval : edist G u v with
  | top => exact le_top
  | coe n =>
    cases n with
    | zero => exact False.elim (hne0 hval)
    | succ k => exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)

/-- In a simple mixed graph, distance equals `1` iff the vertices are adjacent. -/
theorem edist_eq_one_iff_adj {G : Digraph V} (hG : IsSimpleMixedGraph G) {u v : V} :
    edist G u v = 1 ↔ G.Adj u v := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  constructor
  · intro h
    have hne : edist G u v ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top 1
    obtain ⟨p, hp⟩ := exists_walk_length_eq_edist (edist_ne_top_iff_nonempty.mp hne)
    rw [h] at hp
    have hlen : p.length = 1 := by exact_mod_cast hp
    cases p with
    | nil => simp at hlen
    | @cons x _ q e =>
      have hcons : (ArrowWalk.cons (Q := G.AdjHom) q e).length = q.length + 1 :=
        arrowWalk_length_cons q e
      have hq0 : q.length = 0 := by
        change (ArrowWalk.cons (Q := G.AdjHom) q e).length = 1 at hlen
        omega
      obtain rfl : u = x := @Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ _ _ q hq0
      exact e.down
  · intro h
    exact edist_eq_one_of_adj_of_ne h (hG.ne_of_adj h)

/-- One-step relaxation inequality along an arc `(x, y)`. -/
theorem edist_le_add_one_of_adj (G : Digraph V) (u : V) {x y : V} (h : G.Adj x y) :
    edist G u y ≤ edist G u x + 1 :=
  (edist_triangle G u x y).trans (add_le_add le_rfl (edist_le_one_of_adj h))

/-- Every vertex at finite distance `k + 1` from `u` has a predecessor at distance `k`. -/
theorem exists_pred_of_edist_eq_succ {G : Digraph V} {u v : V} {k : ℕ}
    (h : edist G u v = (k + 1 : ℕ)) :
    ∃ x : V, G.Adj x v ∧ edist G u x = k := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  have hne : edist G u v ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top _
  obtain ⟨p, hp⟩ := exists_walk_length_eq_edist (edist_ne_top_iff_nonempty.mp hne)
  rw [h] at hp
  have hlen : p.length = k + 1 := by exact_mod_cast hp
  cases p with
  | nil => simp at hlen
  | @cons x _ q e =>
    have hcons : (ArrowWalk.cons (Q := G.AdjHom) q e).length = q.length + 1 :=
      arrowWalk_length_cons q e
    have hqlen : q.length = k := by
      change (ArrowWalk.cons (Q := G.AdjHom) q e).length = k + 1 at hlen
      omega
    refine ⟨x, e.down, le_antisymm ?_ ?_⟩
    · calc
        edist G u x ≤ (q.length : ℕ∞) := edist_le_length q
        _ = (k : ℕ∞) := by rw [hqlen]
    · have htri : edist G u v ≤ edist G u x + 1 := edist_le_add_one_of_adj G u e.down
      rw [h] at htri
      cases hx : edist G u x with
      | top => exact le_top
      | coe m =>
        rw [hx] at htri
        have hm : k + 1 ≤ m + 1 := by exact_mod_cast htri
        exact_mod_cast (show k ≤ m by omega)

private def arrowWalkMap {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) :
    {u v : V} → ArrowWalk G₁.AdjHom u v → ArrowWalk G₂.AdjHom u v
  | _, _, .nil _ => ArrowWalk.nil _
  | _, _, .cons p e => (arrowWalkMap hle p).cons ⟨hle e.down⟩

private theorem arrowWalkMap_length {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) :
    ∀ {u v : V} (p : ArrowWalk G₁.AdjHom u v), (arrowWalkMap hle p).length = p.length
  | _, _, .nil _ => by simp [arrowWalkMap]
  | _, _, .cons p e => by
    rw [arrowWalkMap, arrowWalk_length_cons, arrowWalkMap_length hle p, arrowWalk_length_cons]

/-- Adding edges/arcs cannot increase directed distances. -/
theorem edist_anti {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) (u v : V) :
    edist G₂ u v ≤ edist G₁ u v := by
  rw [edist_eq_iInf (G := G₁)]
  refine le_iInf fun p ↦ ?_
  simpa only [arrowWalkMap_length hle p] using edist_le_length (arrowWalkMap hle p)

/-- In a finite graph, any reachable vertex has distance at most `|V| - 1`. -/
theorem edist_le_card_sub_one [Fintype V] {G : Digraph V} {u v : V}
    (h : Nonempty (ArrowWalk G.AdjHom u v)) :
    edist G u v ≤ (Fintype.card V - 1 : ℕ) := by
  obtain ⟨p, hp, hpeq⟩ := exists_isPath_length_eq_edist h
  rw [← hpeq]
  have hlen : p.vertices.length = p.length + 1 := arrowWalk_length_vertices p
  have hcard : p.vertices.length ≤ Fintype.card V :=
    List.Nodup.length_le_card ((ArrowWalk.isPath_def p).mp hp)
  exact_mod_cast (show p.length ≤ Fintype.card V - 1 by omega)

/-- Finite distance coercion when `edist G u v ≠ ⊤`. -/
theorem coe_dist_eq_edist {G : Digraph V} {u v : V} (h : edist G u v ≠ ⊤) :
    (dist G u v : ℕ∞) = edist G u v := by
  rw [dist_eq_toNat_edist, ENat.natCast_toNat h]

/-- Each pairwise distance is bounded by the source out-eccentricity. -/
theorem edist_le_outEccentricity (G : Digraph V) (u v : V) :
    edist G u v ≤ outEccentricity G u := by
  rw [outEccentricity_eq_iSup]
  exact le_iSup (fun w ↦ edist G u w) v

/-- Reverse a directed walk in `G` into a walk of the same length in `G.reverse`. -/
private def arrowWalkReverse {G : Digraph V} :
    {u v : V} → ArrowWalk G.AdjHom u v → ArrowWalk G.reverse.AdjHom v u
  | _, _, .nil _ => ArrowWalk.nil _
  | _, _, .cons p e =>
    ((ArrowWalk.nil _).cons (⟨Digraph.reverse_adj.mpr e.down⟩ : G.reverse.AdjHom _ _)).comp
      (arrowWalkReverse p)

private theorem arrowWalkReverse_length {G : Digraph V} :
    ∀ {u v : V} (p : ArrowWalk G.AdjHom u v), (arrowWalkReverse p).length = p.length
  | _, _, .nil _ => by simp [arrowWalkReverse]
  | _, _, .cons p e => by
    rw [arrowWalkReverse, ← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, List.length_append,
      ArrowWalk.length_arrows, ArrowWalk.length_arrows, arrowWalkReverse_length p,
      arrowWalk_length_cons, arrowWalk_length_cons]
    change 0 + 1 + p.length = p.length + 1
    omega

private theorem edist_reverse_le (G : Digraph V) (u v : V) :
    edist G.reverse u v ≤ edist G v u := by
  rw [edist_eq_iInf (G := G)]
  refine le_iInf fun p ↦ ?_
  simpa only [arrowWalkReverse_length] using edist_le_length (arrowWalkReverse p)

/-- Directed distance in the reversed graph equals the reversed directed distance. -/
@[simp]
theorem edist_reverse (G : Digraph V) (u v : V) : edist G.reverse u v = edist G v u :=
  le_antisymm (edist_reverse_le G u v)
    (by simpa only [Digraph.reverse_reverse] using edist_reverse_le G.reverse v u)

/-- Reversing a finite distance gives the reverse finite distance. -/
@[simp]
theorem dist_reverse (G : Digraph V) (u v : V) : dist G.reverse u v = dist G v u := by
  rw [dist_eq_toNat_edist, dist_eq_toNat_edist, edist_reverse]

/-- Out-reachability in `G.reverse` is equivalent to in-reachability in `G`. -/
theorem outReachableAll_reverse_iff {G : Digraph V} {u : V} :
    OutReachableAll G.reverse u ↔ InReachableAll G u := by
  rw [outReachableAll_iff, inReachableAll_iff]
  constructor
  · intro h v
    obtain ⟨p⟩ := h v
    have hq := arrowWalkReverse p
    rw [Digraph.reverse_reverse] at hq
    exact ⟨hq⟩
  · intro h v
    obtain ⟨p⟩ := h v
    exact ⟨arrowWalkReverse p⟩

/-- Inverse eccentricity $\bar{\varepsilon}(u)$ equals out-eccentricity of `u` in `G.reverse`
(§2, `paper.md:110`). -/
theorem inEccentricity_eq_outEccentricity_reverse (G : Digraph V) (u : V) :
    inEccentricity G u = outEccentricity G.reverse u := by
  rw [inEccentricity_eq_iSup, outEccentricity_eq_iSup]
  congr 1 with v
  exact (edist_reverse G u v).symm

/-- Inverse diameter $\bar{D}(G)$ equals diameter $D(G)$ (§2, footnote 3). -/
theorem inEdiameter_eq_ediameter (G : Digraph V) : inEdiameter G = ediameter G := by
  rw [inEdiameter_eq_iSup, ediameter_eq_iSup]
  simp_rw [inEccentricity_eq_iSup, outEccentricity_eq_iSup]
  exact iSup_comm

/-- Adding edges/arcs cannot increase out-eccentricity (§4, `paper.md:212`). -/
theorem outEccentricity_anti {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) (u : V) :
    outEccentricity G₂ u ≤ outEccentricity G₁ u := by
  rw [outEccentricity_eq_iSup, outEccentricity_eq_iSup]
  exact iSup_mono fun v ↦ edist_anti hle u v

/-- Adding edges/arcs cannot increase diameter (§4, `paper.md:212`). -/
theorem ediameter_anti {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) :
    ediameter G₂ ≤ ediameter G₁ := by
  rw [ediameter_eq_iSup, ediameter_eq_iSup]
  exact iSup_mono fun u ↦ outEccentricity_anti hle u

/-- On an embedded undirected `SimpleGraph S`, `edist (ofSimpleGraph S)` agrees identically with
Mathlib's `S.edist`. -/
theorem edist_ofSimpleGraph (S : SimpleGraph V) (u v : V) :
    edist (ofSimpleGraph S) u v = S.edist u v := by
  rw [edist_eq_iInf, SimpleGraph.edist_eq_sInf, ← iInf]
  apply le_antisymm
  · refine le_iInf fun p ↦ ?_
    let hq : ArrowWalk (ofSimpleGraph S).AdjHom u v := p.toArrowWalk
    have hlen : hq.length = p.length := SimpleGraph.Walk.length_toArrowWalk p
    exact (iInf_le (fun q : ArrowWalk (ofSimpleGraph S).AdjHom u v ↦ (q.length : ℕ∞)) hq).trans_eq
      (congrArg Nat.cast hlen)
  · refine le_iInf fun q ↦ ?_
    let hp : S.Walk u v := ArrowWalk.toWalk (G := S) q
    have hlen : hp.length = q.length := ArrowWalk.length_toWalk (G := S) q
    exact (iInf_le (fun p : S.Walk u v ↦ (p.length : ℕ∞)) hp).trans_eq (congrArg Nat.cast hlen)

/-- On an embedded undirected `SimpleGraph S`, `dist (ofSimpleGraph S)` agrees with `S.dist`. -/
theorem dist_ofSimpleGraph (S : SimpleGraph V) (u v : V) :
    dist (ofSimpleGraph S) u v = S.dist u v := by
  rw [dist_eq_toNat_edist, edist_ofSimpleGraph]
  by_cases hr : S.Reachable u v
  · rw [← hr.coe_dist_eq_edist, ENat.toNat_natCast]
  · rw [SimpleGraph.edist_eq_top_of_not_reachable hr, SimpleGraph.dist_eq_zero_of_not_reachable hr,
      ENat.toNat_top]

/-- Simple vertex lists (`IsSimplePath`) correspond bijectively to simple `ArrowWalk`s. -/
theorem isSimplePath_iff_exists_arrowWalk_isPath {G : Digraph V} {u v : V} {l : List V} :
    IsSimplePath G u v l ↔ ∃ p : ArrowWalk G.AdjHom u v, p.IsPath ∧ p.vertices = l := by
  constructor
  · intro hsp
    obtain ⟨hu, hv, hch, hnd⟩ := isSimplePath_iff.mp hsp
    let p := (Digraph.arrowWalkEquiv G u v).symm ⟨l, hch, hu, hv⟩
    have hverts : p.vertices = l := Digraph.vertices_arrowWalkEquiv_symm_apply ⟨l, hch, hu, hv⟩
    exact ⟨p, by rw [ArrowWalk.isPath_def, hverts]; exact hnd, hverts⟩
  · rintro ⟨p, hp, rfl⟩
    exact isSimplePath_iff.mpr
      ⟨@Quiver.Path.vertices_head? V ⟨G.AdjHom⟩ _ _ p, ArrowWalk.vertices_getLast? p,
        Digraph.isChain_vertices p, (ArrowWalk.isPath_def p).mp hp⟩

/-- Every simple path from `u` to `v` upper-bounds `edist G u v` by `l.length - 1`. -/
theorem edist_le_length_sub_one_of_isSimplePath {G : Digraph V} {u v : V} {l : List V}
    (hl : IsSimplePath G u v l) :
    edist G u v ≤ (l.length - 1 : ℕ) := by
  obtain ⟨p, _, rfl⟩ := isSimplePath_iff_exists_arrowWalk_isPath.mp hl
  have hlen : p.vertices.length = p.length + 1 := arrowWalk_length_vertices p
  simpa [hlen] using edist_le_length p

/-- Every reachable vertex pair admits a shortest simple path. -/
theorem exists_isShortestPath_of_nonempty {G : Digraph V} {u v : V}
    (h : Nonempty (ArrowWalk G.AdjHom u v)) :
    ∃ l : List V, IsShortestPath G u v l := by
  obtain ⟨p, hp, hpeq⟩ := exists_isPath_length_eq_edist h
  have hlen : p.vertices.length = p.length + 1 := arrowWalk_length_vertices p
  refine ⟨p.vertices, isShortestPath_iff.mpr
    ⟨isSimplePath_iff_exists_arrowWalk_isPath.mpr ⟨p, hp, rfl⟩, ?_⟩⟩
  simpa [hlen] using hpeq

/-- Reversing a list translates simple paths between `G.reverse` and `G`. -/
theorem isSimplePath_reverse_iff {G : Digraph V} {u v : V} {l : List V} :
    IsSimplePath G.reverse u v l ↔ IsSimplePath G v u l.reverse := by
  simp only [isSimplePath_iff, List.head?_reverse, List.getLast?_reverse, List.nodup_reverse]
  have hch : l.IsChain G.reverse.Adj ↔ l.reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]
    rfl
  rw [hch]
  tauto

/-- Shortest paths in `G.reverse` from `u` to `v` correspond via list reversal to shortest paths
in `G` from `v` to `u` (SDSP ↔ reversed SSSP duality, §2, `paper.md:110,124`). -/
theorem isShortestPath_reverse_iff {G : Digraph V} {u v : V} {l : List V} :
    IsShortestPath G.reverse u v l ↔ IsShortestPath G v u l.reverse := by
  simp only [isShortestPath_iff, isSimplePath_reverse_iff, List.length_reverse, edist_reverse]

end DirectedMetric

section ProjectionProperties

variable {V : Type*}

/-- Exact characterization of the `k`-th level of projection `P(u)`: a list `p` belongs to
`projLevelSet G u k` iff `p` is a simple path of edge-length `k` starting at `u`
(§2, `paper.md:60-71`). -/
theorem mem_projLevelSet_iff {G : Digraph V} {u : V} {k : ℕ} {p : List V} :
    p ∈ projLevelSet G u k ↔
      p.head? = some u ∧ p.length = k + 1 ∧ p.IsChain G.Adj ∧ p.Nodup := by
  induction k generalizing p with
  | zero =>
    constructor
    · intro hp
      rw [projLevelSet_zero, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨rfl, rfl, List.isChain_singleton u, List.nodup_singleton u⟩
    · rintro ⟨hu, hlen, -, -⟩
      cases p with
      | nil => simp at hlen
      | cons a tl =>
        cases tl with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hu
          subst hu
          simp
        | cons _ _ => simp at hlen
  | succ k ih =>
    constructor
    · intro hq
      obtain ⟨r, hr, x, y, hlast, hadj, hy, rfl⟩ := mem_projLevelSet_succ.mp hq
      obtain ⟨hu, hlen, hch, hnd⟩ := ih.mp hr
      have hrne : r ≠ [] := by intro h; simp [h] at hlen
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hrne]
        exact hu
      · simp [hlen]
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton y, ?_⟩
        intro a ha b hb
        rw [hlast, Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
        subst ha hb
        exact hadj
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton y, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        subst hb
        exact hy (hab ▸ ha)
    · rintro ⟨hu, hlen, hch, hnd⟩
      rcases List.eq_nil_or_concat' p with rfl | ⟨r, y, rfl⟩
      · simp at hlen
      have hrlen : r.length = k + 1 := by simp at hlen; omega
      have hrne : r ≠ [] := by intro h; simp [h] at hrlen
      have hru : r.head? = some u := by
        rwa [List.head?_append_of_ne_nil _ hrne] at hu
      rw [List.isChain_append] at hch
      rw [List.nodup_append] at hnd
      obtain ⟨x, hx⟩ : ∃ x, r.getLast? = some x := Option.isSome_iff_exists.mp
        (by rw [List.getLast?_eq_some_getLast hrne]; rfl)
      have hadj : G.Adj x y := hch.2.2 x (by simp [hx]) y (by simp)
      have hy : y ∉ r := fun hmem ↦ hnd.2.2 y hmem y (List.mem_singleton_self y) rfl
      exact mem_projLevelSet_succ.mpr
        ⟨r, ih.mpr ⟨hru, hrlen, hch.1, hnd.1⟩, x, y, hx, hadj, hy, rfl⟩

/-- Level `k` entries ending at `v` are precisely simple paths from `u` to `v` of length `k`. -/
theorem mem_projLevelSet_and_getLast?_iff {G : Digraph V} {u v : V} {k : ℕ} {p : List V} :
    (p ∈ projLevelSet G u k ∧ p.getLast? = some v) ↔
      IsSimplePath G u v p ∧ p.length = k + 1 := by
  rw [mem_projLevelSet_iff, isSimplePath_iff]
  tauto

/-- Paths in the `k`-level projection `P_k(u)` ending at `v` are precisely simple paths from `u`
to `v` of edge-length at most `k` (§2, `paper.md:71,108`). -/
theorem mem_projUpTo_and_getLast?_iff {G : Digraph V} {u v : V} {k : ℕ} {p : List V} :
    (p ∈ projUpTo G u k ∧ p.getLast? = some v) ↔
      IsSimplePath G u v p ∧ p.length - 1 ≤ k := by
  rw [mem_projUpTo_iff]
  constructor
  · rintro ⟨⟨i, hi, hp⟩, hlast⟩
    obtain ⟨hsp, hlen⟩ := mem_projLevelSet_and_getLast?_iff.mp ⟨hp, hlast⟩
    exact ⟨hsp, by omega⟩
  · rintro ⟨hsp, hlen⟩
    have hpos : 0 < p.length := List.length_pos_of_ne_nil hsp.ne_nil
    refine ⟨⟨p.length - 1, hlen, ?_⟩, hsp.getLast_eq⟩
    exact (mem_projLevelSet_and_getLast?_iff (k := p.length - 1)).mpr ⟨hsp, by omega⟩ |>.1

/-- Level number equals simple-path edge length (§2, `paper.md:71`). -/
theorem level_eq_length_sub_one {G : Digraph V} {u : V} {k : ℕ} {p : List V}
    (hp : p ∈ projLevelSet G u k) : p.length - 1 = k := by
  have hlen := (mem_projLevelSet_iff.mp hp).2.1
  omega

/-- Reversing a path in `P_k(u)` that uses only undirected edges yields a simple path of the same
level from its endpoint back to `u` (§2, `paper.md:71`). -/
theorem reverse_mem_projLevelSet_of_undirected {G : Digraph V} {u v : V} {k : ℕ} {p : List V}
    (hp : p ∈ projLevelSet G u k) (hlast : p.getLast? = some v)
    (hundir : p.IsChain (IsUndirectedEdge G)) :
    p.reverse ∈ projLevelSet G v k ∧ p.reverse.getLast? = some u := by
  obtain ⟨hu, hlen, -, hnd⟩ := mem_projLevelSet_iff.mp hp
  have hch_rev : p.reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]
    exact hundir.imp fun _ _ h ↦ h.adj_symm
  refine ⟨mem_projLevelSet_iff.mpr ⟨?_, ?_, hch_rev, List.nodup_reverse.mpr hnd⟩, ?_⟩
  · rwa [List.head?_reverse]
  · simp [hlen]
  · rwa [List.getLast?_reverse]

/-- Any occurrence of `v` at level `k` of `P(u)` upper-bounds `edist G u v ≤ k`. -/
theorem edist_le_of_occursAtLevel {G : Digraph V} {u v : V} {k : ℕ}
    (h : OccursAtLevel G u v k) : edist G u v ≤ k := by
  obtain ⟨p, hp, hlast⟩ := occursAtLevel_iff.mp h
  obtain ⟨hsp, hlen⟩ := mem_projLevelSet_and_getLast?_iff.mp ⟨hp, hlast⟩
  have hle := edist_le_length_sub_one_of_isSimplePath hsp
  simpa [hlen] using hle

/-- If `edist G u v = k`, then `v` occurs at level `k` of `P(u)`. -/
theorem occursAtLevel_of_edist_eq {G : Digraph V} {u v : V} {k : ℕ}
    (h : edist G u v = k) : OccursAtLevel G u v k := by
  have hne : edist G u v ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top k
  obtain ⟨l, hshort⟩ := exists_isShortestPath_of_nonempty (edist_ne_top_iff_nonempty.mp hne)
  obtain ⟨hsp, hlen⟩ := isShortestPath_iff.mp hshort
  rw [h] at hlen
  have hlen' : l.length - 1 = k := by exact_mod_cast hlen
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hsp.ne_nil
  have hmem := (mem_projLevelSet_and_getLast?_iff (k := k)).mpr ⟨hsp, by omega⟩ |>.1
  exact occursAtLevel_iff.mpr ⟨l, hmem, hsp.getLast_eq⟩

/-- **Vertex-completeness equals eccentricity bound** (§2, `paper.md:75,108`):
the `k`-level projection `P_k(u)` is vertex-complete iff `outEccentricity G u ≤ k`.
In particular, when `outEccentricity G u` is finite, the minimum level for vertex-completeness
is precisely `eccentricity G u`. -/
theorem isVertexComplete_iff_outEccentricity_le {G : Digraph V} {u : V} {k : ℕ} :
    IsVertexComplete G u k ↔ outEccentricity G u ≤ k := by
  rw [isVertexComplete_iff, outEccentricity_eq_iSup, iSup_le_iff]
  constructor
  · intro h v
    obtain ⟨p, hp, hlast⟩ := h v
    obtain ⟨hsp, hlen⟩ := mem_projUpTo_and_getLast?_iff.mp ⟨hp, hlast⟩
    exact (edist_le_length_sub_one_of_isSimplePath hsp).trans (by exact_mod_cast hlen)
  · intro h v
    have hle : edist G u v ≤ k := h v
    have hne : edist G u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    have hcoe : (dist G u v : ℕ∞) = edist G u v := coe_dist_eq_edist hne
    have hdle : dist G u v ≤ k := by
      rw [← hcoe] at hle
      exact_mod_cast hle
    obtain ⟨p, hp, hlast⟩ := occursAtLevel_iff.mp (occursAtLevel_of_edist_eq hcoe.symm)
    exact ⟨p, mem_projUpTo_iff.mpr ⟨dist G u v, hdle, hp⟩, hlast⟩

/-- **Inverse vertex-completeness equals inverse eccentricity bound** (§2, `paper.md:110`):
the `k`-level inverse projection $\bar{P}_k(u)$ is vertex-complete iff `inEccentricity G u ≤ k`. -/
theorem isInvVertexComplete_iff_inEccentricity_le {G : Digraph V} {u : V} {k : ℕ} :
    IsInvVertexComplete G u k ↔ inEccentricity G u ≤ k := by
  rw [isInvVertexComplete_iff, inEccentricity_eq_outEccentricity_reverse]
  exact isVertexComplete_iff_outEccentricity_le

/-- In an undirected graph, if `P_k(u)` is vertex-complete then every edge `{x, y}` is traversed
in at least one direction by some simple path in `P_{k+1}(u)` (§2, `paper.md:75`). -/
theorem undirected_edge_traversed_in_proj_succ {S : SimpleGraph V} {u : V} {k : ℕ}
    (hvc : IsVertexComplete (ofSimpleGraph S) u k) {x y : V} (hxy : S.Adj x y) :
    ∃ p ∈ projUpTo (ofSimpleGraph S) u (k + 1),
      (∃ i, ∃ (hi : i + 1 < p.length),
        (p[i] = x ∧ p[i + 1] = y) ∨ (p[i] = y ∧ p[i + 1] = x)) := by
  have hecc := isVertexComplete_iff_outEccentricity_le.mp hvc
  suffices hstep : ∀ a b : V, S.Adj a b →
      edist (ofSimpleGraph S) u a ≤ edist (ofSimpleGraph S) u b →
      edist (ofSimpleGraph S) u a ≤ k →
      ∃ p ∈ projUpTo (ofSimpleGraph S) u (k + 1),
        ∃ i, ∃ (hi : i + 1 < p.length), p[i] = a ∧ p[i + 1] = b by
    rcases le_total (edist (ofSimpleGraph S) u x) (edist (ofSimpleGraph S) u y) with hle | hle
    · obtain ⟨p, hp, i, hi, h1, h2⟩ :=
        hstep x y hxy hle ((edist_le_outEccentricity _ u x).trans hecc)
      exact ⟨p, hp, i, hi, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨p, hp, i, hi, h1, h2⟩ :=
        hstep y x hxy.symm hle ((edist_le_outEccentricity _ u y).trans hecc)
      exact ⟨p, hp, i, hi, Or.inr ⟨h1, h2⟩⟩
  intro a b hab hle hak
  have hane : edist (ofSimpleGraph S) u a ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hak
  obtain ⟨l, hshort⟩ := exists_isShortestPath_of_nonempty (edist_ne_top_iff_nonempty.mp hane)
  obtain ⟨hsp, hlen⟩ := isShortestPath_iff.mp hshort
  obtain ⟨hlhead, hllast, hlch, hlnd⟩ := isSimplePath_iff.mp hsp
  have hda : l.length - 1 ≤ k := by
    have : ((l.length - 1 : ℕ) : ℕ∞) ≤ k := hlen.trans_le hak
    exact_mod_cast this
  have hlne : l ≠ [] := hsp.ne_nil
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hlne
  have hlmem : l ∈ projLevelSet (ofSimpleGraph S) u (l.length - 1) :=
    (mem_projLevelSet_and_getLast?_iff (k := l.length - 1)).mpr ⟨hsp, by omega⟩ |>.1
  have hbnot : b ∉ l := by
    intro hbl
    obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hbl
    have hja : j < l.length - 1 := by
      have hjle : j ≤ l.length - 1 := by omega
      rcases lt_or_eq_of_le hjle with hlt | heq
      · exact hlt
      · subst heq
        have hlast : l[l.length - 1] = a := by
          have := hllast
          rw [List.getLast?_eq_some_getLast hlne, Option.some.injEq] at this
          simpa [List.getLast_eq_getElem] using this
        have : b = a := hjb.symm.trans hlast
        exact False.elim (S.loopless.irrefl a (this ▸ hab))
    have hpref : IsSimplePath (ofSimpleGraph S) u b (l.take (j + 1)) := by
      refine isSimplePath_iff.mpr ⟨?_, ?_, hlch.take (j + 1), hlnd.take⟩
      · cases l with
        | nil => exact False.elim (hlne rfl)
        | cons c tl => simpa using hlhead
      · rw [List.getLast?_take]
        have hlt' : j < l.length := by omega
        simp [hlt', hjb]
    have hbd : edist (ofSimpleGraph S) u b ≤ j := by
      have := edist_le_length_sub_one_of_isSimplePath hpref
      rw [List.length_take, min_eq_left (by omega)] at this
      simpa using this
    have hlt_enat : edist (ofSimpleGraph S) u b < edist (ofSimpleGraph S) u a := by
      rw [← hlen]
      exact hbd.trans_lt (by exact_mod_cast hja)
    exact not_lt_of_ge hle hlt_enat
  let q := l ++ [b]
  have hqmem : q ∈ projLevelSet (ofSimpleGraph S) u (l.length - 1 + 1) :=
    mem_projLevelSet_succ.mpr ⟨l, hlmem, a, b, hllast, hab, hbnot, rfl⟩
  refine ⟨q, mem_projUpTo_iff.mpr ⟨l.length - 1 + 1, by omega, hqmem⟩, l.length - 1, ?_, ?_, ?_⟩
  · simp [q]; omega
  · have hlast : l[l.length - 1] = a := by
      have := hllast
      rw [List.getLast?_eq_some_getLast hlne, Option.some.injEq] at this
      simpa [List.getLast_eq_getElem] using this
    have hlt : l.length - 1 < l.length := by omega
    simp [q, List.getElem_append_left hlt, hlast]
  · have hge : l.length ≤ l.length - 1 + 1 := by omega
    simp [q, List.getElem_append_right hge]

/-- **Directed edge-completeness note (§2, `paper.md:75`)**: in the directed 3-cycle
`0 → 1 → 2 → 0`, the closing arc `(2, 0)` never appears as consecutive vertices of any path in
`P_k(0)` for any `k`, because `0` is forbidden as the root of every simple path from `0`. -/
theorem directedCycle3_arc_not_in_proj :
    let G : Digraph (Fin 3) := ⟨fun i j ↦ (i.val + 1) % 3 = j.val⟩
    IsSimpleMixedGraph G ∧ IsStronglyConnected G ∧
      ∀ (k : ℕ) (p : List (Fin 3)), p ∈ projLevelSet G 0 k →
        ∀ (i : ℕ) (hi : i + 1 < p.length), ¬ (p[i] = 2 ∧ p[i + 1] = 0) := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · refine isSimpleMixedGraph_iff.mpr fun v hv ↦ ?_
    fin_cases v <;> simp [G] at hv
  · refine isStronglyConnected_iff.mpr fun u v ↦ ?_
    have h01 : G.Adj 0 1 := by decide
    have h12 : G.Adj 1 2 := by decide
    have h20 : G.Adj 2 0 := by decide
    fin_cases u <;> fin_cases v
    · exact ⟨ArrowWalk.nil 0⟩
    · exact ⟨(ArrowWalk.nil 0).cons ⟨h01⟩⟩
    · exact ⟨((ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h12⟩⟩
    · exact ⟨((ArrowWalk.nil 1).cons ⟨h12⟩).cons ⟨h20⟩⟩
    · exact ⟨ArrowWalk.nil 1⟩
    · exact ⟨(ArrowWalk.nil 1).cons ⟨h12⟩⟩
    · exact ⟨(ArrowWalk.nil 2).cons ⟨h20⟩⟩
    · exact ⟨((ArrowWalk.nil 2).cons ⟨h20⟩).cons ⟨h01⟩⟩
    · exact ⟨ArrowWalk.nil 2⟩
  · intro k p hp i hi ⟨_, hzero⟩
    obtain ⟨hu, -, -, hnd⟩ := mem_projLevelSet_iff.mp hp
    have h0 : p[0]'(by omega) = 0 := by
      cases p with
      | nil => simp at hi
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hu
        exact hu
    have hfin : (⟨0, by omega⟩ : Fin p.length) = ⟨i + 1, hi⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) (h0.trans hzero.symm)
    have hval : (0 : ℕ) = i + 1 := congrArg Fin.val hfin
    omega

/-- **Replica-cycle theorem (undirected, internally disjoint branches, §2, `paper.md:73`)**:
if two distinct simple paths `p₁` (level `k₁`) and `p₂` (level `k₂`) in the projection of an
undirected graph `S` end at the same vertex `v` and share no vertices other than `u` and `v`,
then concatenating `p₁` with the reverse of `p₂` produces a simple cycle of length `k₁ + k₂`. -/
theorem exists_cycle_of_internallyDisjoint_undirected_replicas {S : SimpleGraph V}
    {u v : V} {k₁ k₂ : ℕ} {p₁ p₂ : List V}
    (hp₁ : p₁ ∈ projLevelSet (ofSimpleGraph S) u k₁) (hv₁ : p₁.getLast? = some v)
    (hp₂ : p₂ ∈ projLevelSet (ofSimpleGraph S) u k₂) (hv₂ : p₂.getLast? = some v)
    (hne : p₁ ≠ p₂)
    (hdisj : ∀ w, w ∈ p₁ → w ∈ p₂ → w = u ∨ w = v) :
    ∃ c : S.Walk u u, c.IsCycle ∧ c.length = k₁ + k₂ := by
  obtain ⟨hsp₁, hlen₁⟩ := mem_projLevelSet_and_getLast?_iff.mp ⟨hp₁, hv₁⟩
  obtain ⟨hsp₂, hlen₂⟩ := mem_projLevelSet_and_getLast?_iff.mp ⟨hp₂, hv₂⟩
  obtain ⟨hu₁, hv₁'', _, hnd₁⟩ := isSimplePath_iff.mp hsp₁
  obtain ⟨hu₂, hv₂'', _, hnd₂⟩ := isSimplePath_iff.mp hsp₂
  obtain ⟨a₁, ha₁, hv₁'⟩ := isSimplePath_iff_exists_arrowWalk_isPath.mp hsp₁
  obtain ⟨a₂, ha₂, hv₂'⟩ := isSimplePath_iff_exists_arrowWalk_isPath.mp hsp₂
  let w₁ : S.Walk u v := ArrowWalk.toWalk (G := S) a₁
  let w₂ : S.Walk u v := ArrowWalk.toWalk (G := S) a₂
  have hw₁_path : w₁.IsPath := (ArrowWalk.isPath_toWalk_iff (G := S)).mpr ha₁
  have hw₂_path : w₂.IsPath := (ArrowWalk.isPath_toWalk_iff (G := S)).mpr ha₂
  have hw₁_supp : w₁.support = p₁ := (ArrowWalk.support_toWalk (G := S) a₁).trans hv₁'
  have hw₂_supp : w₂.support = p₂ := (ArrowWalk.support_toWalk (G := S) a₂).trans hv₂'
  have hw₁_len : w₁.length = k₁ := by
    have hsupp := w₁.length_support
    rw [hw₁_supp, hlen₁] at hsupp
    omega
  have hw₂_len : w₂.length = k₂ := by
    have hsupp := w₂.length_support
    rw [hw₂_supp, hlen₂] at hsupp
    omega
  have hw₂r_path : w₂.reverse.IsPath := hw₂_path.reverse
  have htail_disj : w₁.support.tail.Disjoint w₂.reverse.support.tail := by
    intro x hx₁ hx₂
    have hx₁' : x ∈ p₁ := hw₁_supp ▸ List.mem_of_mem_tail hx₁
    have hx₂' : x ∈ p₂ := by
      have := List.mem_of_mem_tail hx₂
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hw₂_supp] at this
      exact this
    rcases hdisj x hx₁' hx₂' with rfl | rfl
    · have hcons : w₁.support = x :: w₁.support.tail := by
        rw [hw₁_supp]
        exact List.eq_cons_of_mem_head? hu₁
      have hnd := hw₁_path.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hx₁
    · have hcons : w₂.reverse.support = x :: w₂.reverse.support.tail := by
        rw [SimpleGraph.Walk.support_reverse, hw₂_supp]
        exact List.eq_cons_of_mem_head? (by rwa [List.head?_reverse])
      have hnd := hw₂r_path.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hx₂
  have hgt : 1 < w₁.length ∨ 1 < w₂.reverse.length := by
    classical
    rw [SimpleGraph.Walk.length_reverse, hw₁_len, hw₂_len]
    by_contra hle
    push Not at hle
    rcases hle with ⟨hk₁, hk₂⟩
    have hlist_eq : ∀ {l : List V} {k : ℕ}, k ≤ 1 → l.head? = some u →
        l.getLast? = some v → l.length = k + 1 → l.Nodup →
        l = (if u = v then [u] else [u, v]) := by
      intro l k hk hhd hlst hln hnd
      cases l with
      | nil => simp at hln
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlst
          simp [hlst]
        | cons b tl' =>
          cases tl' with
          | nil =>
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlst
            subst hlst
            have hne_ab : a ≠ b := by
              rw [List.nodup_cons] at hnd
              exact fun h ↦ hnd.1 (by simp [h])
            simp [hne_ab]
          | cons _ _ => simp at hln; omega
    have hp1 := hlist_eq hk₁ hu₁ hv₁'' hlen₁ hnd₁
    have hp2 := hlist_eq hk₂ hu₂ hv₂'' hlen₂ hnd₂
    exact hne (hp1.trans hp2.symm)
  refine ⟨w₁.append w₂.reverse, hw₁_path.isCycle_append hw₂r_path htail_disj hgt, ?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hw₁_len, hw₂_len]

/-- **Scope note on replicas in mixed graphs (§2, `paper.md:73`)**: in the directed diamond DAG
`0 → 1 → 3, 0 → 2 → 3`, vertex `3` has a replica in `P_2(0)`, yet `G` has no directed cycle
(every closed directed walk has length `0`). -/
theorem diamondDAG_replica_without_directed_cycle :
    let G : Digraph (Fin 4) :=
      ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)⟩
    IsSimpleMixedGraph G ∧ HasReplica G 0 2 3 ∧
      ∀ (w : Fin 4) (c : ArrowWalk G.AdjHom w w), c.length = 0 := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · refine isSimpleMixedGraph_iff.mpr fun v hv ↦ ?_
    fin_cases v <;> simp [G] at hv
  · refine hasReplica_iff.mpr ⟨[0, 1, 3], ?_, [0, 2, 3], ?_, by decide, rfl, rfl⟩
    · exact mem_projUpTo_iff.mpr ⟨2, le_rfl, mem_projLevelSet_iff.mpr
        ⟨rfl, rfl, by simp [G], by decide⟩⟩
    · exact mem_projUpTo_iff.mpr ⟨2, le_rfl, mem_projLevelSet_iff.mpr
        ⟨rfl, rfl, by simp [G], by decide⟩⟩
  · intro w c
    have hlt : ∀ {a b : Fin 4}, G.Adj a b → a.val < b.val := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [G] at hab <;> decide
    have hmono : ∀ {a b : Fin 4} (p : ArrowWalk G.AdjHom a b),
        p.length = 0 ∨ a.val < b.val := by
      intro a b p
      induction p with
      | nil => exact Or.inl rfl
      | cons p e ih =>
        refine Or.inr ?_
        rcases ih with h0 | hlt'
        · obtain rfl := @Quiver.Path.eq_of_length_zero _ ⟨G.AdjHom⟩ _ _ p h0
          exact hlt e.down
        · exact hlt'.trans (hlt e.down)
    rcases hmono c with h0 | hlt'
    · exact h0
    · exact False.elim (Nat.lt_irrefl w.val hlt')

/-- **Scope note on replica level sums with shared prefixes (§2, `paper.md:73`)**: in the
5-vertex undirected graph obtained by attaching a pendant edge `0-1` to the 4-cycle `1-2-4-3-1`,
vertex `4` appears at level `3` in two branches (`[0, 1, 2, 4]` and `[0, 1, 3, 4]`, level sum
`3 + 3 = 6`), yet every simple cycle in the graph has length `4 ≠ 6`. -/
theorem sharedPrefix_replica_sum_ne_cycle_length :
    let S : SimpleGraph (Fin 5) :=
      SimpleGraph.fromRel fun i j : Fin 5 ↦
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4)
    ([0, 1, 2, 4] ∈ projLevelSet (ofSimpleGraph S) 0 3) ∧
      ([0, 1, 3, 4] ∈ projLevelSet (ofSimpleGraph S) 0 3) ∧
      ∀ (w : Fin 5) (c : S.Walk w w), c.IsCycle → c.length ≠ 6 := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · exact mem_projLevelSet_iff.mpr ⟨rfl, rfl, by simp [S, SimpleGraph.fromRel], by decide⟩
  · exact mem_projLevelSet_iff.mpr ⟨rfl, rfl, by simp [S, SimpleGraph.fromRel], by decide⟩
  · intro w c hc
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.tail.length = c.length := by
      have := c.length_support
      simp [List.length_tail, this]
    have hcard : c.support.tail.length ≤ Fintype.card (Fin 5) := hnd.length_le_card
    rw [hlen, Fintype.card_fin] at hcard
    omega

end ProjectionProperties

section Lemma1AndRefinedProjection

variable {V : Type*}

/-- **Bellman–Dijkstra optimality principle (prefix)** (§3, `paper.md:133`):
every prefix of a shortest path is a shortest path, and the `i`-th vertex lies at distance `i`. -/
theorem bellman_dijkstra_prefix {G : Digraph V} {u w : V} {l : List V}
    (hl : IsShortestPath G u w l) {i : ℕ} (hi : i < l.length) :
    edist G u l[i] = i ∧ IsShortestPath G u l[i] (l.take (i + 1)) := by
  obtain ⟨hsp, hlen⟩ := isShortestPath_iff.mp hl
  obtain ⟨hu, hw, hch, hnd⟩ := isSimplePath_iff.mp hsp
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpref_sp : IsSimplePath G u l[i] (l.take (i + 1)) := by
    refine isSimplePath_iff.mpr ⟨?_, ?_, hch.take (i + 1), hnd.take⟩
    · cases l with
      | nil => exact False.elim (hlne rfl)
      | cons a tl => simpa using hu
    · rw [List.getLast?_take]
      simp [hi]
  have hsuff_sp : IsSimplePath G l[i] w (l.drop i) := by
    refine isSimplePath_iff.mpr ⟨?_, ?_, hch.drop i, hnd.drop⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hi]
    · rw [List.getLast?_drop]
      have hnot : ¬ l.length ≤ i := by omega
      simp [hnot, hw]
  have hpref_le : edist G u l[i] ≤ i := by
    have := edist_le_length_sub_one_of_isSimplePath hpref_sp
    rw [List.length_take, min_eq_left (by omega)] at this
    simpa using this
  have hsuff_le : edist G l[i] w ≤ (l.length - 1 - i : ℕ) := by
    have := edist_le_length_sub_one_of_isSimplePath hsuff_sp
    rw [List.length_drop] at this
    have hsub : l.length - i - 1 = l.length - 1 - i := by omega
    rwa [hsub] at this
  have htri : edist G u w ≤ edist G u l[i] + edist G l[i] w := edist_triangle G u l[i] w
  have heq : edist G u l[i] = i := by
    apply le_antisymm hpref_le
    rw [← hlen] at htri
    cases hdi : edist G u l[i] with
    | top => exact le_top
    | coe d =>
      rw [hdi] at htri
      have hsum : ((l.length - 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) + (l.length - 1 - i : ℕ) :=
        htri.trans (add_le_add le_rfl hsuff_le)
      have hnat : l.length - 1 ≤ d + (l.length - 1 - i) := by
        rw [← Nat.cast_add] at hsum
        exact_mod_cast hsum
      exact_mod_cast (show i ≤ d by omega)
  refine ⟨heq, isShortestPath_iff.mpr ⟨hpref_sp, ?_⟩⟩
  rw [List.length_take, min_eq_left (by omega), heq]
  simp

/-- **Bellman–Dijkstra optimality principle (suffix)** (§3, `paper.md:133`):
every suffix of a shortest path is also a shortest path. -/
theorem bellman_dijkstra_suffix {G : Digraph V} {u w : V} {l : List V}
    (hl : IsShortestPath G u w l) {i : ℕ} (hi : i < l.length) :
    edist G l[i] w = (l.length - 1 - i : ℕ) ∧ IsShortestPath G l[i] w (l.drop i) := by
  obtain ⟨hsp, hlen⟩ := isShortestPath_iff.mp hl
  obtain ⟨_, hw, hch, hnd⟩ := isSimplePath_iff.mp hsp
  have hsuff_sp : IsSimplePath G l[i] w (l.drop i) := by
    refine isSimplePath_iff.mpr ⟨?_, ?_, hch.drop i, hnd.drop⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hi]
    · rw [List.getLast?_drop]
      have hnot : ¬ l.length ≤ i := by omega
      simp [hnot, hw]
  have hsuff_le : edist G l[i] w ≤ (l.length - 1 - i : ℕ) := by
    have := edist_le_length_sub_one_of_isSimplePath hsuff_sp
    rw [List.length_drop] at this
    have hsub : l.length - i - 1 = l.length - 1 - i := by omega
    rwa [hsub] at this
  have hpref_eq := (bellman_dijkstra_prefix hl hi).1
  have htri : edist G u w ≤ edist G u l[i] + edist G l[i] w := edist_triangle G u l[i] w
  have heq : edist G l[i] w = (l.length - 1 - i : ℕ) := by
    apply le_antisymm hsuff_le
    rw [← hlen, hpref_eq] at htri
    cases hdi : edist G l[i] w with
    | top => exact le_top
    | coe d =>
      rw [hdi] at htri
      have hnat : l.length - 1 ≤ i + d := by
        rw [← Nat.cast_add] at htri
        exact_mod_cast htri
      exact_mod_cast (show l.length - 1 - i ≤ d by omega)
  refine ⟨heq, isShortestPath_iff.mpr ⟨hsuff_sp, ?_⟩⟩
  rw [List.length_drop, heq]
  have hsub : l.length - i - 1 = l.length - 1 - i := by omega
  rw [hsub]

/-- **Lemma 1 (lowest projection level of vertices on shortest paths, §3, `paper.md:135-137`)**:
if a path `p` is a shortest path from `u` to `w` and passes through vertex `v` at level `i`,
then `i` is the lowest level at which `v` appears in `P(u)` (specifically `edist G u v = i` and
`i ≤ j` for every occurrence of `v` at level `j`). -/
theorem lemma_1_lowest_level {G : Digraph V} {u v w : V} {p : List V}
    (hp : IsShortestPath G u w p) {i : ℕ} (hi : i < p.length) (hv : p[i] = v) :
    edist G u v = i ∧ ∀ j : ℕ, OccursAtLevel G u v j → i ≤ j := by
  have hdi : edist G u v = i := by
    rw [← hv]
    exact (bellman_dijkstra_prefix hp hi).1
  refine ⟨hdi, fun j hj ↦ ?_⟩
  have hle : edist G u v ≤ j := edist_le_of_occursAtLevel hj
  rw [hdi] at hle
  exact_mod_cast hle

/-- **Lemma 1 (pruning non-minimal instances and all their extensions, §3, `paper.md:135-137`)**:
if vertex `v` occurs at level `j` of `P(u)` and a path `p` visits `v` at a strictly higher level
`i > j`, then `p` is not a shortest path from `u` to its endpoint `w`, nor is any extension of `p`.
-/
theorem lemma_1_nonminimal_pruning {G : Digraph V} {u v w : V} {j i : ℕ} {p : List V}
    (hj : OccursAtLevel G u v j) (hlt : j < i) (hi : i < p.length) (hv : p[i] = v) :
    ¬ IsShortestPath G u w p := by
  intro hp
  have hle := (lemma_1_lowest_level hp hi hv).2 j hj
  omega

/-- **Refined projection characterization (level `k`, §3, `paper.md:148`)**:
a path `p` belongs to `refinedProjLevelSet G u k` and ends at `v` iff `p` is a shortest path
from `u` to `v` of edge-length `k`. -/
theorem mem_refinedProjLevelSet_iff_isShortestPath {G : Digraph V} {u v : V} {k : ℕ} {p : List V} :
    (p ∈ refinedProjLevelSet G u k ∧ p.getLast? = some v) ↔
      IsShortestPath G u v p ∧ p.length = k + 1 := by
  constructor
  · rintro ⟨href, hlast⟩
    obtain ⟨hp, hmin⟩ := mem_refinedProjLevelSet_iff.mp href
    obtain ⟨hsp, hlen⟩ := mem_projLevelSet_and_getLast?_iff.mp ⟨hp, hlast⟩
    have hpne : p ≠ [] := by intro h; simp [h] at hlen
    have hlast_elem : p[k]'(by omega) = v := by
      have := hlast
      rw [List.getLast?_eq_some_getLast hpne, Option.some.injEq] at this
      simpa [List.getLast_eq_getElem, hlen] using this
    have hed : edist G u v = k := by
      rw [← hlast_elem]
      exact hmin k (by omega)
    refine ⟨isShortestPath_iff.mpr ⟨hsp, ?_⟩, hlen⟩
    rw [hed, hlen]
    simp
  · rintro ⟨hshort, hlen⟩
    have hmem : p ∈ projLevelSet G u k :=
      (mem_projLevelSet_and_getLast?_iff.mpr ⟨hshort.isSimplePath, hlen⟩).1
    refine ⟨mem_refinedProjLevelSet_iff.mpr
      ⟨hmem, fun i hi ↦ (bellman_dijkstra_prefix hshort hi).1⟩, hshort.isSimplePath.getLast_eq⟩

/-- **Refined projection completeness (§3, `paper.md:148`)**:
for any `k ≥ outEccentricity G u`, `P'_k(u)` determines precisely all shortest paths from `u` to
every vertex `v : V`. -/
theorem mem_refinedProjUpTo_iff_isShortestPath {G : Digraph V} {u v : V} {k : ℕ}
    (hk : outEccentricity G u ≤ k) {p : List V} :
    (p ∈ refinedProjUpTo G u k ∧ p.getLast? = some v) ↔ IsShortestPath G u v p := by
  rw [mem_refinedProjUpTo_iff]
  constructor
  · rintro ⟨⟨i, -, hp⟩, hlast⟩
    exact (mem_refinedProjLevelSet_iff_isShortestPath.mp ⟨hp, hlast⟩).1
  · intro hshort
    have hle : edist G u v ≤ k := (edist_le_outEccentricity G u v).trans hk
    have hlen : ((p.length - 1 : ℕ) : ℕ∞) ≤ k := hshort.edist_eq.trans_le hle
    have hlen_nat : p.length - 1 ≤ k := by exact_mod_cast hlen
    have hpos : 0 < p.length := List.length_pos_of_ne_nil hshort.isSimplePath.ne_nil
    have hmem :=
      (mem_refinedProjLevelSet_iff_isShortestPath (k := p.length - 1)).mpr ⟨hshort, by omega⟩ |>.1
    exact ⟨⟨p.length - 1, hlen_nat, hmem⟩, hshort.isSimplePath.getLast_eq⟩

/-- Every nonempty level of `P'(u)` has index at most `outEccentricity G u` (clarifying §3,
`paper.md:148`: pruning non-shortest instances cannot create levels above $\varepsilon(u)$). -/
theorem refinedProj_level_le_outEccentricity {G : Digraph V} {u : V} {k : ℕ} {p : List V}
    (hp : p ∈ refinedProjLevelSet G u k) :
    (k : ℕ∞) ≤ outEccentricity G u := by
  obtain ⟨hmem, hmin⟩ := mem_refinedProjLevelSet_iff.mp hp
  have hlen := (mem_projLevelSet_iff.mp hmem).2.1
  have hk : k < p.length := by omega
  calc
    (k : ℕ∞) = edist G u p[k] := (hmin k hk).symm
    _ ≤ outEccentricity G u := edist_le_outEccentricity G u p[k]

end Lemma1AndRefinedProjection

end Papers.arxiv_2410_18772
