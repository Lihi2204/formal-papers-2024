module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahim Bendahi, Adrien Fradin, "On
   Constrained and k Shortest Paths", arXiv:2408.00899, https://arxiv.org/abs/2408.00899.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.Finset.Card
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Constrained and $k$ Shortest Paths

This module introduces the weighted loopless directed graph carrier `WeightedDigraph` on top of
Mathlib's `Digraph` and TauCeti's `TauCeti.ArrowWalk`, together with the structural shortest-path
results from Section I and the source-splitting graph transformation of Section I.4 of
Abderrahim Bendahi and Adrien Fradin, *On Constrained and $k$ Shortest Paths* (`arXiv:2408.00899`).

## Main definitions

* `Papers.arxiv_2408_00899.WeightedDigraph`: a loopless `Digraph V` with non-negative edge weights
  `weight : V → V → NNReal` (`main.tex:325`).
* `Papers.arxiv_2408_00899.WeightedDigraph.outNeighbors`,
  `Papers.arxiv_2408_00899.WeightedDigraph.inNeighbors`,
  `Papers.arxiv_2408_00899.WeightedDigraph.edges`: out-neighbors $N^+(i)$, in-neighbors
  $N^-(i)$, and edge set $E$ (`main.tex:325-327`).
* `Papers.arxiv_2408_00899.WeightedDigraph.Walk`,
  `Papers.arxiv_2408_00899.WeightedDigraph.walkWeight`,
  `Papers.arxiv_2408_00899.WeightedDigraph.dist`,
  `Papers.arxiv_2408_00899.WeightedDigraph.cycleDist`: walks, walk weights, shortest-path
  distances, and non-empty shortest-cycle weights.
* `Papers.arxiv_2408_00899.WeightedDigraph.splitSource`: the source-splitting transformation
  $G \mapsto G'$ (`main.tex:608-660`, Figure 1).

## Main results

* `Papers.arxiv_2408_00899.WeightedDigraph.exists_isPath_le` and
  `Papers.arxiv_2408_00899.WeightedDigraph.isPath_of_min_weight_min_length`: shortest paths can
  always be taken simple, and minimum-hop shortest walks are simple (`main.tex:366`).
* `Papers.arxiv_2408_00899.WeightedDigraph.exists_isCycle_le` and
  `Papers.arxiv_2408_00899.WeightedDigraph.isCycle_of_min_weight_min_length`: non-empty shortest
  closed walks can be taken as simple cycles (`main.tex:366`).
* `Papers.arxiv_2408_00899.WeightedDigraph.prefix_is_shortest`: optimal substructure of
  unconstrained shortest paths (`main.tex:670`).
* `Papers.arxiv_2408_00899.WeightedDigraph.splitSource_dist_eq_cycleDist`: non-empty shortest
  cycles from $s$ to $s$ in $G$ correspond to shortest paths from $s$ to $s'$ in $G'$
  (`main.tex:660`).
-/

public section

namespace Papers.arxiv_2408_00899

open TauCeti

/-- A loopless directed graph equipped with non-negative real edge weights `ω : V → V → NNReal`
(`main.tex:325`). -/
@[ext]
structure WeightedDigraph (V : Type*) where
  /-- The underlying directed graph `G = (V, E)`. -/
  digraph : Digraph V
  /-- Absence of self-loops (`main.tex:325`). -/
  loopless : ∀ v : V, ¬ digraph.Adj v v
  /-- Non-negative edge weight function `ω`. -/
  weight : V → V → NNReal

namespace WeightedDigraph

variable {V : Type*} (G : WeightedDigraph V)

/-- A directed walk from `u` to `v` in `G`, represented as a TauCeti `ArrowWalk` on
`G.digraph.AdjHom`. -/
abbrev Walk (u v : V) : Type _ := ArrowWalk G.digraph.AdjHom u v

/-- Induction principle on `G.Walk` keeping `ArrowWalk` head notation intact. -/
theorem Walk.induction {s : V} {motive : ∀ t : V, G.Walk s t → Prop}
    (nil : motive s (ArrowWalk.nil s))
    (cons : ∀ {u v : V} (p : G.Walk s u) (e : G.digraph.AdjHom u v),
      motive u p → motive v (p.cons e))
    {t : V} (p : G.Walk s t) : motive t p := by
  induction p with
  | nil => exact nil
  | cons p e ih => exact cons p e ih

/-- Length of a `nil` walk. -/
@[simp]
theorem Walk.length_nil (u : V) :
    ArrowWalk.length (ArrowWalk.nil (Q := G.digraph.AdjHom) u) = 0 :=
  rfl

/-- Length of an extended walk. -/
@[simp]
theorem Walk.length_cons {u v w : V} (p : G.Walk u v) (e : G.digraph.AdjHom v w) :
    ArrowWalk.length (p.cons e) = ArrowWalk.length p + 1 :=
  rfl

/-- Length of a composed walk. -/
theorem Walk.length_comp {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    ArrowWalk.length (p.comp q) = ArrowWalk.length p + ArrowWalk.length q :=
  @Quiver.Path.length_comp V ⟨G.digraph.AdjHom⟩ u v p w q

/-- The set of out-neighbors `N^+(u)` of a vertex `u` (`main.tex:327`). -/
def outNeighbors [Fintype V] [DecidableRel G.digraph.Adj] (u : V) : Finset V :=
  Finset.univ.filter (fun v ↦ G.digraph.Adj u v)

/-- The set of in-neighbors `N^-(v)` of a vertex `v` (`main.tex:327`). -/
def inNeighbors [Fintype V] [DecidableRel G.digraph.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u ↦ G.digraph.Adj u v)

/-- The finite set of directed edges `E` of `G` (`main.tex:325`). -/
def edges [Fintype V] [DecidableRel G.digraph.Adj] : Finset (V × V) :=
  Finset.univ.filter (fun e ↦ G.digraph.Adj e.1 e.2)

@[simp]
theorem mem_outNeighbors [Fintype V] [DecidableRel G.digraph.Adj] {u v : V} :
    v ∈ G.outNeighbors u ↔ G.digraph.Adj u v := by
  simp [outNeighbors]

@[simp]
theorem mem_inNeighbors [Fintype V] [DecidableRel G.digraph.Adj] {u v : V} :
    u ∈ G.inNeighbors v ↔ G.digraph.Adj u v := by
  simp [inNeighbors]

@[simp]
theorem mem_edges [Fintype V] [DecidableRel G.digraph.Adj] {e : V × V} :
    e ∈ G.edges ↔ G.digraph.Adj e.1 e.2 := by
  simp [edges]

theorem not_mem_outNeighbors_self [Fintype V] [DecidableRel G.digraph.Adj] (v : V) :
    v ∉ G.outNeighbors v := by
  simp [G.loopless v]

theorem not_mem_inNeighbors_self [Fintype V] [DecidableRel G.digraph.Adj] (v : V) :
    v ∉ G.inNeighbors v := by
  simp [G.loopless v]

/-- The total non-negative weight of a walk `p`, defined as the sum of edge weights along `p`. -/
def walkWeight {u v : V} (p : G.Walk u v) : NNReal :=
  @Quiver.Path.addWeight V ⟨G.digraph.AdjHom⟩ NNReal _ (fun {x y} _ ↦ G.weight x y) u v p

@[simp]
theorem walkWeight_nil (u : V) :
    G.walkWeight (ArrowWalk.nil (Q := G.digraph.AdjHom) u) = 0 :=
  @Quiver.Path.addWeight_nil V ⟨G.digraph.AdjHom⟩ NNReal _ (fun {x y} _ ↦ G.weight x y) u

@[simp]
theorem walkWeight_cons {u v w : V} (p : G.Walk u v) (e : G.digraph.AdjHom v w) :
    G.walkWeight (p.cons e) = G.walkWeight p + G.weight v w :=
  @Quiver.Path.addWeight_cons V ⟨G.digraph.AdjHom⟩ NNReal _ (fun {x y} _ ↦ G.weight x y) _ _ _ p e

@[simp]
theorem walkWeight_comp {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    G.walkWeight (p.comp q) = G.walkWeight p + G.walkWeight q :=
  @Quiver.Path.addWeight_comp V ⟨G.digraph.AdjHom⟩ NNReal _ (fun {x y} _ ↦ G.weight x y) _ _ _ p q

/-- The walk weight equals the sum of `G.weight` over the arrow list of the walk. -/
theorem walkWeight_eq_sum_arrows {u v : V} (p : G.Walk u v) :
    G.walkWeight p = (p.arrows.map (fun a ↦ G.weight a.1 a.2.1)).sum := by
  induction p using Walk.induction with
  | nil => simp [ArrowWalk.arrows_nil]
  | cons p e ih =>
    rw [walkWeight_cons, ArrowWalk.arrows_cons, List.map_append, List.sum_append, ih]
    simp

/-- Shortest-path distance from `s` to `t` in `ENNReal` (`⊤` if `t` is unreachable from `s`). -/
noncomputable def dist (s t : V) : ENNReal :=
  ⨅ p : G.Walk s t, (G.walkWeight p : ENNReal)

/-- Shortest weight of a non-empty closed walk from `s` to `s` in `ENNReal` (`⊤` if none exists). -/
noncomputable def cycleDist (s : V) : ENNReal :=
  ⨅ p : {p : G.Walk s s // 0 < p.length}, (G.walkWeight p.1 : ENNReal)

@[simp]
theorem dist_self (s : V) : G.dist s s = 0 :=
  le_antisymm
    (iInf_le_of_le (ArrowWalk.nil (Q := G.digraph.AdjHom) s) (by simp))
    zero_le

/-- The shortest-path distance is at most the weight of any walk from `s` to `t`. -/
theorem dist_le_walkWeight {s t : V} (p : G.Walk s t) :
    G.dist s t ≤ (G.walkWeight p : ENNReal) :=
  iInf_le _ p

/-- A lower bound on all walk weights from `s` to `t` lower-bounds `G.dist s t`. -/
theorem le_dist_of_forall {s t : V} {c : ENNReal}
    (h : ∀ p : G.Walk s t, c ≤ (G.walkWeight p : ENNReal)) :
    c ≤ G.dist s t :=
  le_iInf h

/-- Triangle inequality along a single edge `(u, v)`. -/
theorem dist_le_dist_add_edge {s u v : V} (h : G.digraph.Adj u v) :
    G.dist s v ≤ G.dist s u + (G.weight u v : ENNReal) := by
  unfold dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  calc ⨅ q : G.Walk s v, (G.walkWeight q : ENNReal)
      ≤ (G.walkWeight (p.cons ⟨h⟩) : ENNReal) := iInf_le _ (p.cons ⟨h⟩)
    _ = (G.walkWeight p : ENNReal) + (G.weight u v : ENNReal) := by
        rw [walkWeight_cons, ENNReal.coe_add]

/-- General triangle inequality for shortest-path distances. -/
theorem dist_triangle (s u t : V) :
    G.dist s t ≤ G.dist s u + G.dist u t := by
  unfold dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  calc ⨅ r : G.Walk s t, (G.walkWeight r : ENNReal)
      ≤ (G.walkWeight (p.comp q) : ENNReal) := iInf_le _ (p.comp q)
    _ = (G.walkWeight p : ENNReal) + (G.walkWeight q : ENNReal) := by
        rw [walkWeight_comp, ENNReal.coe_add]

/-- The distance from `s` to `t` is finite iff `t` is reachable from `s`. -/
theorem dist_ne_top_iff {s t : V} :
    G.dist s t ≠ ⊤ ↔ Nonempty (G.Walk s t) := by
  constructor
  · intro h
    by_contra hne
    have : IsEmpty (G.Walk s t) := not_nonempty_iff.mp hne
    exact h (by simp [dist])
  · rintro ⟨p⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (G.dist_le_walkWeight p)

/-- The non-empty cycle distance is at most the weight of any non-empty closed walk at `s`. -/
theorem cycleDist_le_walkWeight {s : V} (p : G.Walk s s) (hp : 0 < p.length) :
    G.cycleDist s ≤ (G.walkWeight p : ENNReal) :=
  iInf_le (fun q : {q : G.Walk s s // 0 < q.length} ↦ (G.walkWeight q.1 : ENNReal)) ⟨p, hp⟩

/-- A lower bound on all non-empty closed walk weights at `s` lower-bounds `G.cycleDist s`. -/
theorem le_cycleDist_of_forall {s : V} {c : ENNReal}
    (h : ∀ p : G.Walk s s, 0 < p.length → c ≤ (G.walkWeight p : ENNReal)) :
    c ≤ G.cycleDist s :=
  le_iInf fun ⟨p, hp⟩ ↦ h p hp

/-- The non-empty cycle distance at `s` is finite iff there is a non-empty closed walk at `s`. -/
theorem cycleDist_ne_top_iff {s : V} :
    G.cycleDist s ≠ ⊤ ↔ ∃ p : G.Walk s s, 0 < p.length := by
  constructor
  · intro h
    by_contra hne
    have : IsEmpty {p : G.Walk s s // 0 < p.length} := ⟨fun ⟨p, hp⟩ ↦ hne ⟨p, hp⟩⟩
    exact h (by simp [cycleDist])
  · rintro ⟨p, hp⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (G.cycleDist_le_walkWeight p hp)

/-- Optimal substructure of unconstrained shortest paths (`main.tex:670`): any prefix of a
shortest walk is itself a shortest walk to its endpoint. -/
theorem prefix_is_shortest {s u t : V} (p₁ : G.Walk s u) (p₂ : G.Walk u t)
    (hopt : (G.walkWeight (p₁.comp p₂) : ENNReal) = G.dist s t) :
    (G.walkWeight p₁ : ENNReal) = G.dist s u := by
  apply le_antisymm _ (G.dist_le_walkWeight p₁)
  by_contra hlt
  push Not at hlt
  have hlt' : G.dist s u + (G.walkWeight p₂ : ENNReal) <
      (G.walkWeight p₁ : ENNReal) + (G.walkWeight p₂ : ENNReal) :=
    ENNReal.add_lt_add_right ENNReal.coe_ne_top hlt
  have hle : G.dist s t ≤ G.dist s u + (G.walkWeight p₂ : ENNReal) :=
    (G.dist_triangle s u t).trans (add_le_add le_rfl (G.dist_le_walkWeight p₂))
  rw [← ENNReal.coe_add, ← walkWeight_comp, hopt] at hlt'
  exact (hlt'.trans_le hle).false

/-! ### Simple paths, simple cycles, and finiteness (`main.tex:366`) -/

/-- Every walk can be shortened to a simple path of no greater weight and no greater length,
with strictly smaller length whenever the original walk is not simple (`main.tex:366`). -/
theorem exists_isPath_le {s t : V} (p : G.Walk s t) :
    ∃ q : G.Walk s t, q.IsPath ∧ G.walkWeight q ≤ G.walkWeight p ∧
      q.length ≤ p.length ∧ (¬ p.IsPath → q.length < p.length) := by
  classical
  induction p using Walk.induction with
  | nil =>
    exact ⟨ArrowWalk.nil s, ArrowWalk.isPath_nil s, le_rfl, le_rfl,
      fun h ↦ (h (ArrowWalk.isPath_nil s)).elim⟩
  | @cons v w p e ih =>
    by_cases hp : p.IsPath
    · by_cases hw : w ∈ p.vertices
      · obtain ⟨p₁, p₂, heq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.digraph.AdjHom⟩
          _ _ p w hw
        have hp₁ : ArrowWalk.IsPath p₁ := by
          rw [heq] at hp
          exact ArrowWalk.IsPath.of_comp_left hp
        have hlen : ArrowWalk.length p₁ ≤ p.length := by
          rw [heq, Walk.length_comp]
          exact Nat.le_add_right _ _
        have hwt : G.walkWeight p₁ ≤ G.walkWeight p := by
          rw [heq, walkWeight_comp]
          exact le_self_add
        refine ⟨p₁, hp₁, ?_, ?_, ?_⟩
        · rw [walkWeight_cons]
          exact hwt.trans le_self_add
        · rw [Walk.length_cons]
          omega
        · intro _
          rw [Walk.length_cons]
          omega
      · have hcons : (p.cons e).IsPath := by
          rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
            List.nodup_append]
          refine ⟨(ArrowWalk.isPath_def p).1 hp, List.nodup_singleton w, ?_⟩
          intro x hx y hy hxy
          rw [List.mem_singleton] at hy
          subst hy; subst hxy
          exact hw hx
        exact ⟨p.cons e, hcons, le_rfl, le_rfl, fun h ↦ (h hcons).elim⟩
    · obtain ⟨q, hq, hqw, _, hql⟩ := ih
      have hql' : q.length < p.length := hql hp
      by_cases hw : w ∈ q.vertices
      · obtain ⟨q₁, q₂, heq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.digraph.AdjHom⟩
          _ _ q w hw
        have hq₁ : ArrowWalk.IsPath q₁ := by
          rw [heq] at hq
          exact ArrowWalk.IsPath.of_comp_left hq
        have hlen1 : ArrowWalk.length q₁ ≤ q.length := by
          rw [heq, Walk.length_comp]
          exact Nat.le_add_right _ _
        have hwt1 : G.walkWeight q₁ ≤ G.walkWeight q := by
          rw [heq, walkWeight_comp]
          exact le_self_add
        refine ⟨q₁, hq₁, ?_, ?_, ?_⟩
        · rw [walkWeight_cons]
          exact (hwt1.trans hqw).trans le_self_add
        · rw [Walk.length_cons]
          omega
        · intro _
          rw [Walk.length_cons]
          omega
      · have hqcons : (q.cons e).IsPath := by
          rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
            List.nodup_append]
          refine ⟨(ArrowWalk.isPath_def q).1 hq, List.nodup_singleton w, ?_⟩
          intro x hx y hy hxy
          rw [List.mem_singleton] at hy
          subst hy; subst hxy
          exact hw hx
        refine ⟨q.cons e, hqcons, ?_, ?_, ?_⟩
        · rw [walkWeight_cons, walkWeight_cons]
          exact add_le_add hqw le_rfl
        · rw [Walk.length_cons, Walk.length_cons]
          omega
        · intro _
          rw [Walk.length_cons, Walk.length_cons]
          omega

/-- Any shortest walk from `s` to `t` with minimum edge count is a simple path (`main.tex:366`). -/
theorem isPath_of_min_weight_min_length {s t : V} (p : G.Walk s t)
    (hw : ∀ q : G.Walk s t, G.walkWeight p ≤ G.walkWeight q)
    (hl : ∀ q : G.Walk s t, G.walkWeight q = G.walkWeight p → p.length ≤ q.length) :
    p.IsPath := by
  by_contra hp
  obtain ⟨q, _, hqw, _, hql⟩ := G.exists_isPath_le p
  have heq : G.walkWeight q = G.walkWeight p := le_antisymm hqw (hw q)
  exact (hql hp).not_ge (hl q heq)

/-- A walk of length at least `1` starts with a first arrow out of its source vertex. -/
private theorem exists_first_arrow {s t : V} (p : G.Walk s t) (hp : 0 < p.length) :
    ∃ (w : V) (e : G.digraph.AdjHom s w) (q : G.Walk w t),
      p = ((ArrowWalk.nil s).cons e).comp q ∧ p.length = q.length + 1 ∧
      G.walkWeight p = G.weight s w + G.walkWeight q := by
  induction p using Walk.induction with
  | nil => simp at hp
  | @cons u v p' e' ih =>
    cases p' with
    | nil =>
      refine ⟨v, e', ArrowWalk.nil v, rfl, rfl, ?_⟩
      simp
    | @cons x _ p'' e'' =>
      have hpos : 0 < ArrowWalk.length (ArrowWalk.cons (Q := G.digraph.AdjHom) p'' e'') :=
        Nat.succ_pos _
      obtain ⟨w, e₀, q, heq, hlen, hwt⟩ := ih hpos
      refine ⟨w, e₀, q.cons e', ?_, ?_, ?_⟩
      · exact congrArg (fun r ↦ ArrowWalk.cons r e') heq
      · change ArrowWalk.length (ArrowWalk.cons p'' e'') + 1 = q.length + 1 + 1
        rw [hlen]
      · rw [walkWeight_cons, hwt, walkWeight_cons, add_assoc]

/-- Every non-empty closed walk at `s` can be shortened to a simple cycle at `s` of no greater
weight and no greater length, with strictly smaller length if it is not already a simple cycle
(`main.tex:366`). -/
theorem exists_isCycle_le {s : V} (p : G.Walk s s) (hp : 0 < p.length) :
    ∃ c : G.Walk s s, c.IsCycle ∧ G.walkWeight c ≤ G.walkWeight p ∧
      c.length ≤ p.length ∧ (¬ p.IsCycle → c.length < p.length) := by
  classical
  suffices ∀ n : ℕ, ∀ p : G.Walk s s, p.length = n → 0 < p.length →
      ∃ c : G.Walk s s, c.IsCycle ∧ G.walkWeight c ≤ G.walkWeight p ∧
        c.length ≤ p.length ∧ (¬ p.IsCycle → c.length < p.length) from
    this p.length p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hlen hpos
    by_cases hcyc : p.IsCycle
    · exact ⟨p, hcyc, le_rfl, le_rfl, fun h ↦ (h hcyc).elim⟩
    · cases p with
      | nil => simp at hpos
      | @cons u _ q e =>
        change G.Walk s u at q
        change G.digraph.AdjHom u s at e
        by_cases hq : q.IsPath
        · have hqcyc : (q.cons e).IsCycle := hq.isCycle_cons e
          exact (hcyc hqcyc).elim
        · by_cases hs : s ∈ q.vertices.tail
          · have hqpos : 0 < q.length := by
              cases q with
              | nil => simp at hs
              | cons _ _ => exact Nat.succ_pos _
            obtain ⟨w, e₀, r, hqeq, hqlen, hqwt⟩ := G.exists_first_arrow q hqpos
            have hsr : s ∈ r.vertices := by
              rw [hqeq, ArrowWalk.vertices_nil_cons_comp] at hs
              simpa using hs
            obtain ⟨r₁, r₂, hreq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V
              ⟨G.digraph.AdjHom⟩ _ _ r s hsr
            let c' : G.Walk s s := ((ArrowWalk.nil s).cons e₀).comp r₁
            have hc'len : c'.length = ArrowWalk.length r₁ + 1 := by
              change ArrowWalk.length (((ArrowWalk.nil s).cons e₀).comp r₁) = _
              rw [Walk.length_comp, Walk.length_cons, Walk.length_nil]
              omega
            have hc'pos : 0 < c'.length := by omega
            have hc'lt : c'.length < (q.cons e).length := by
              have hr1 : ArrowWalk.length r₁ ≤ r.length := by
                rw [hreq, Walk.length_comp]
                exact Nat.le_add_right _ _
              rw [Walk.length_cons]
              omega
            have hc'lt_n : c'.length < n := by
              have hpeq : ArrowWalk.length (q.cons e) = n := hlen
              omega
            have hc'wt : G.walkWeight c' ≤ G.walkWeight (q.cons e) := by
              have hr1w : G.walkWeight r₁ ≤ G.walkWeight r := by
                rw [hreq, walkWeight_comp]
                exact le_self_add
              calc G.walkWeight c'
                  = G.weight s w + G.walkWeight r₁ := by
                      change G.walkWeight (((ArrowWalk.nil s).cons e₀).comp r₁) = _
                      rw [walkWeight_comp, walkWeight_cons, walkWeight_nil, zero_add]
                _ ≤ G.weight s w + G.walkWeight r := add_le_add le_rfl hr1w
                _ = G.walkWeight q := hqwt.symm
                _ ≤ G.walkWeight (q.cons e) := by rw [walkWeight_cons]; exact le_self_add
            obtain ⟨c, hccyc, hcw, hcl, _⟩ := ih c'.length hc'lt_n c' rfl hc'pos
            exact ⟨c, hccyc, hcw.trans hc'wt, hcl.trans hc'lt.le, fun _ ↦ hcl.trans_lt hc'lt⟩
          · obtain ⟨q', hq'p, hq'w, _, hq'l⟩ := G.exists_isPath_le q
            have hlt : q'.length < q.length := hq'l hq
            have hccyc : (q'.cons e).IsCycle := hq'p.isCycle_cons e
            refine ⟨q'.cons e, hccyc, ?_, ?_, ?_⟩
            · rw [walkWeight_cons, walkWeight_cons]
              exact add_le_add hq'w le_rfl
            · rw [Walk.length_cons, Walk.length_cons]
              omega
            · intro _
              rw [Walk.length_cons, Walk.length_cons]
              omega

/-- Any non-empty closed walk at `s` of minimum weight and minimum edge count is a simple cycle
(`main.tex:366`). -/
theorem isCycle_of_min_weight_min_length {s : V} (p : G.Walk s s) (hp : 0 < p.length)
    (hw : ∀ q : G.Walk s s, 0 < q.length → G.walkWeight p ≤ G.walkWeight q)
    (hl : ∀ q : G.Walk s s, 0 < q.length → G.walkWeight q = G.walkWeight p → p.length ≤ q.length) :
    p.IsCycle := by
  by_contra hcyc
  obtain ⟨c, hccyc, hcw, _, hcl⟩ := G.exists_isCycle_le p hp
  have hcpos : 0 < c.length := ((ArrowWalk.isCycle_def c).1 hccyc).1
  have heq : G.walkWeight c = G.walkWeight p := le_antisymm hcw (hw c hcpos)
  exact (hcl hcyc).not_ge (hl c hcpos heq)

/-- The set of walks of bounded length between two vertices in a finite digraph is finite. -/
theorem finite_walk_length_le [Finite V] (s t : V) (k : ℕ) :
    Finite {p : G.Walk s t // p.length ≤ k} := by
  let f : {p : G.Walk s t // p.length ≤ k} → {l : List V // l.length ≤ k + 1} :=
    fun p ↦ ⟨p.1.vertices, by
      have hvl : p.1.vertices.length = p.1.length + 1 :=
        @Quiver.Path.vertices_length V ⟨G.digraph.AdjHom⟩ _ _ p.1
      omega⟩
  have hfinj : Function.Injective f := by
    intro p₁ p₂ h
    apply Subtype.ext
    exact ArrowWalk.vertices_injective (Q := G.digraph.AdjHom) (congrArg Subtype.val h)
  have : Finite {l : List V // l.length ≤ k + 1} := by
    let g : {l : List V // l.length ≤ k + 1} → Σ m : Fin (k + 2), Fin m → V :=
      fun l ↦ ⟨⟨l.1.length, Nat.lt_succ_of_le l.2⟩, fun i ↦ l.1[i.1]'i.2⟩
    have hginj : Function.Injective g := by
      intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ h
      have hlen : l₁.length = l₂.length := by
        simpa [g] using congrArg (fun x ↦ x.1.1) h
      apply Subtype.ext
      refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
      have hsigma :
          (⟨⟨l₁.length, Nat.lt_succ_of_le hl₁⟩, fun j : Fin l₁.length ↦ l₁[j.1]'j.2⟩ :
            Σ m : Fin (k + 2), Fin m → V) =
          ⟨⟨l₂.length, Nat.lt_succ_of_le hl₂⟩, fun j : Fin l₂.length ↦ l₂[j.1]'j.2⟩ := h
      have hfun : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ < k + 2) (hm₂ : m₂ < k + 2)
          (f₁ : Fin m₁ → V) (f₂ : Fin m₂ → V),
          (⟨⟨m₁, hm₁⟩, f₁⟩ : Σ m : Fin (k + 2), Fin m → V) = ⟨⟨m₂, hm₂⟩, f₂⟩ →
          ∀ (idx : ℕ) (h₁ : idx < m₁) (h₂ : idx < m₂), f₁ ⟨idx, h₁⟩ = f₂ ⟨idx, h₂⟩ := by
        intro m₁ m₂ hm₁ hm₂ f₁ f₂ heq idx h₁ h₂
        cases heq
        rfl
      exact hfun l₁.length l₂.length _ _ _ _ hsigma i hi₁ hi₂
    exact Finite.of_injective g hginj
  exact Finite.of_injective f hfinj

/-- Every simple path in a finite graph has length strictly less than `|V|`. -/
theorem isPath_length_lt_card [Fintype V] {s t : V} {p : G.Walk s t} (hp : p.IsPath) :
    p.length < Fintype.card V := by
  have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).1 hp
  have hlen : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  have hvl : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨G.digraph.AdjHom⟩ _ _ p
  omega

/-- Every simple cycle in a finite graph has length at most `|V|`. -/
theorem isCycle_length_le_card [Fintype V] {s : V} {c : G.Walk s s} (hc : c.IsCycle) :
    c.length ≤ Fintype.card V := by
  have hnodup : c.vertices.tail.Nodup := ((ArrowWalk.isCycle_def c).1 hc).2
  have hlen : c.vertices.tail.length ≤ Fintype.card V := hnodup.length_le_card
  have hvl : c.vertices.length = c.length + 1 :=
    @Quiver.Path.vertices_length V ⟨G.digraph.AdjHom⟩ _ _ c
  have htl : c.vertices.tail.length = c.vertices.length - 1 := List.length_tail
  omega

/-- In a finite non-negatively weighted digraph, every reachable vertex is attained by a simple
shortest path (`main.tex:366`). -/
theorem exists_isPath_dist_eq [Finite V] {s t : V} (h : Nonempty (G.Walk s t)) :
    ∃ p : G.Walk s t, p.IsPath ∧ (G.walkWeight p : ENNReal) = G.dist s t := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have : Finite {p : G.Walk s t // p.length ≤ Fintype.card V} :=
    G.finite_walk_length_le s t (Fintype.card V)
  let S : Set {p : G.Walk s t // p.length ≤ Fintype.card V} := {p | p.1.IsPath}
  have hSfin : S.Finite := Set.toFinite S
  obtain ⟨p₀⟩ := h
  obtain ⟨q₀, hq₀p, _, _, _⟩ := G.exists_isPath_le p₀
  have hq₀len : q₀.length ≤ Fintype.card V := (G.isPath_length_lt_card hq₀p).le
  have hSne : (hSfin.toFinset).Nonempty := ⟨⟨q₀, hq₀len⟩, hSfin.mem_toFinset.2 hq₀p⟩
  obtain ⟨p, hpS, hpmin⟩ :=
    Finset.exists_min_image hSfin.toFinset (fun x ↦ G.walkWeight x.1) hSne
  have hpp : p.1.IsPath := hSfin.mem_toFinset.1 hpS
  refine ⟨p.1, hpp, le_antisymm ?_ (G.dist_le_walkWeight p.1)⟩
  refine le_iInf fun r ↦ ?_
  obtain ⟨q, hqp, hqw, _, _⟩ := G.exists_isPath_le r
  have hqlen : q.length ≤ Fintype.card V := (G.isPath_length_lt_card hqp).le
  have hle : G.walkWeight p.1 ≤ G.walkWeight q :=
    hpmin ⟨q, hqlen⟩ (hSfin.mem_toFinset.2 hqp)
  exact_mod_cast hle.trans hqw

/-- In a finite non-negatively weighted digraph, if a non-empty closed walk at `s` exists, then
`cycleDist s` is attained by a simple cycle at `s` (`main.tex:366`). -/
theorem exists_isCycle_cycleDist_eq [Finite V] {s : V} (h : ∃ p : G.Walk s s, 0 < p.length) :
    ∃ c : G.Walk s s, c.IsCycle ∧ (G.walkWeight c : ENNReal) = G.cycleDist s := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have : Finite {p : G.Walk s s // p.length ≤ Fintype.card V} :=
    G.finite_walk_length_le s s (Fintype.card V)
  let S : Set {p : G.Walk s s // p.length ≤ Fintype.card V} := {p | p.1.IsCycle}
  have hSfin : S.Finite := Set.toFinite S
  obtain ⟨p₀, hp₀pos⟩ := h
  obtain ⟨c₀, hc₀cyc, _, _, _⟩ := G.exists_isCycle_le p₀ hp₀pos
  have hc₀len : c₀.length ≤ Fintype.card V := G.isCycle_length_le_card hc₀cyc
  have hSne : (hSfin.toFinset).Nonempty := ⟨⟨c₀, hc₀len⟩, hSfin.mem_toFinset.2 hc₀cyc⟩
  obtain ⟨c, hcS, hcmin⟩ :=
    Finset.exists_min_image hSfin.toFinset (fun x ↦ G.walkWeight x.1) hSne
  have hccyc : c.1.IsCycle := hSfin.mem_toFinset.1 hcS
  have hcpos : 0 < c.1.length := ((ArrowWalk.isCycle_def c.1).1 hccyc).1
  refine ⟨c.1, hccyc, le_antisymm ?_ (G.cycleDist_le_walkWeight c.1 hcpos)⟩
  refine le_iInf fun ⟨r, hrpos⟩ ↦ ?_
  obtain ⟨c', hc'cyc, hc'w, _, _⟩ := G.exists_isCycle_le r hrpos
  have hc'len : c'.length ≤ Fintype.card V := G.isCycle_length_le_card hc'cyc
  have hle : G.walkWeight c.1 ≤ G.walkWeight c' :=
    hcmin ⟨c', hc'len⟩ (hSfin.mem_toFinset.2 hc'cyc)
  exact_mod_cast hle.trans hc'w

/-! ### Source-splitting transformation (`main.tex:608-660`, Figure 1) -/

/-- The source-splitting graph `G'` (`main.tex:608-660`, Figure 1): `some v` represents `v ∈ V`
and `none` represents the fresh sink vertex `s' ∉ V`. Every incoming edge `(v, s)` of `s` is
redirected to `(some v, none)`, leaving `s` with no incoming edges and `s'` with no outgoing
edges. -/
def splitSource (s : V) : WeightedDigraph (Option V) where
  digraph :=
    { Adj := fun a b ↦
        match a, b with
        | some u, some v => v ≠ s ∧ G.digraph.Adj u v
        | some u, none => G.digraph.Adj u s
        | none, _ => False }
  loopless := by
    intro a
    cases a with
    | none => simp
    | some u => simp [G.loopless u]
  weight := fun a b ↦
    match a, b with
    | some u, some v => G.weight u v
    | some u, none => G.weight u s
    | none, _ => 0

/-- Adjacency characterization for `splitSource`. -/
theorem splitSource_adj_some_some (s u v : V) :
    (G.splitSource s).digraph.Adj (some u) (some v) ↔ v ≠ s ∧ G.digraph.Adj u v :=
  Iff.rfl

/-- Adjacency characterization for incoming edges redirected to `s' = none`. -/
theorem splitSource_adj_some_none (s u : V) :
    (G.splitSource s).digraph.Adj (some u) none ↔ G.digraph.Adj u s :=
  Iff.rfl

/-- The fresh vertex `s' = none` has no outgoing edges. -/
@[simp]
theorem splitSource_adj_none (s : V) (b : Option V) :
    ¬ (G.splitSource s).digraph.Adj none b := by
  simp [splitSource]

/-- In `G'`, the source vertex `some s` has no incoming edges: `N^-(s) = ∅` (`main.tex:608`). -/
theorem splitSource_inNeighbors_source_empty [Fintype V] (s : V)
    [DecidableRel (G.splitSource s).digraph.Adj] :
    (G.splitSource s).inNeighbors (some s) = ∅ := by
  ext a
  simp only [mem_inNeighbors, Finset.notMem_empty, iff_false]
  cases a with
  | none => exact splitSource_adj_none G s (some s)
  | some u => simp [splitSource]

/-- Collapse a walk in `G.splitSource s` back to a walk in `G` via `Option.getD · s`. -/
def unsplitWalk (s : V) {a : Option V} :
    ∀ {b : Option V}, (G.splitSource s).Walk a b → G.Walk (a.getD s) (b.getD s) := by
  let _ : Quiver (Option V) := ⟨(G.splitSource s).digraph.AdjHom⟩
  intro b p
  induction p with
  | nil => exact ArrowWalk.nil (a.getD s)
  | @cons x y p' e ih =>
    cases x with
    | none => exact (splitSource_adj_none G s y e.down).elim
    | some u =>
      cases y with
      | none => exact ih.cons ⟨e.down⟩
      | some v => exact ih.cons ⟨e.down.2⟩

/-- `unsplitWalk` preserves walk length. -/
theorem length_unsplitWalk (s : V) {a b : Option V} (p : (G.splitSource s).Walk a b) :
    (G.unsplitWalk s p).length = p.length := by
  induction p using Walk.induction with
  | nil => rfl
  | @cons x y p' e ih =>
    cases x with
    | none => exact (splitSource_adj_none G s y e.down).elim
    | some u =>
      cases y with
      | none =>
        change (G.unsplitWalk s p').length + 1 = p'.length + 1
        rw [ih]
      | some v =>
        change (G.unsplitWalk s p').length + 1 = p'.length + 1
        rw [ih]

/-- `unsplitWalk` preserves walk weight. -/
theorem walkWeight_unsplitWalk (s : V) {a b : Option V} (p : (G.splitSource s).Walk a b) :
    G.walkWeight (G.unsplitWalk s p) = (G.splitSource s).walkWeight p := by
  induction p using Walk.induction with
  | nil => simp [unsplitWalk]
  | @cons x y p' e ih =>
    cases x with
    | none => exact (splitSource_adj_none G s y e.down).elim
    | some u =>
      cases y with
      | none =>
        change G.walkWeight ((G.unsplitWalk s p').cons ⟨e.down⟩) = _
        rw [walkWeight_cons, walkWeight_cons, ih]
        rfl
      | some v =>
        change G.walkWeight ((G.unsplitWalk s p').cons ⟨e.down.2⟩) = _
        rw [walkWeight_cons, walkWeight_cons, ih]
        rfl

/-- `unsplitWalk` preserves the sequence of arrow endpoints modulo `Option.getD · s`. -/
theorem map_endpoints_unsplitWalk (s : V) {a b : Option V} (p : (G.splitSource s).Walk a b) :
    (G.unsplitWalk s p).arrows.map (fun e ↦ (e.1, e.2.1)) =
      p.arrows.map (fun e ↦ (e.1.getD s, e.2.1.getD s)) := by
  induction p using Walk.induction with
  | nil => simp [unsplitWalk, ArrowWalk.arrows_nil]
  | @cons x y p' e ih =>
    cases x with
    | none => exact (splitSource_adj_none G s y e.down).elim
    | some u =>
      cases y with
      | none =>
        change ((G.unsplitWalk s p').cons ⟨e.down⟩).arrows.map _ = _
        simp [ArrowWalk.arrows_cons, ih]
      | some v =>
        change ((G.unsplitWalk s p').cons ⟨e.down.2⟩).arrows.map _ = _
        simp [ArrowWalk.arrows_cons, ih]

/-- `unsplitWalk` maps any walk from `some s` to `none` to a non-empty closed walk at `s`. -/
theorem unsplitWalk_pos_length (s : V) (p : (G.splitSource s).Walk (some s) none) :
    0 < (G.unsplitWalk s p).length := by
  rw [length_unsplitWalk]
  cases p with
  | cons _ _ => exact Nat.succ_pos _

/-- Lift a walk in `G` whose non-initial vertices avoid `s` into `G.splitSource s`. -/
def liftWalkAvoiding (s : V) :
    ∀ {u : V} (p : G.Walk s u), s ∉ p.vertices.tail →
      (G.splitSource s).Walk (some s) (some u) := by
  let _ : Quiver V := ⟨G.digraph.AdjHom⟩
  intro u p
  induction p with
  | nil => intro _; exact ArrowWalk.nil (some s)
  | @cons v w p' e ih =>
    intro h
    have hne : ArrowWalk.vertices (Q := G.digraph.AdjHom) p' ≠ [] :=
      @Quiver.Path.vertices_ne_nil V ⟨G.digraph.AdjHom⟩ _ _ p'
    have hvw : w ≠ s ∧ s ∉ (ArrowWalk.vertices (Q := G.digraph.AdjHom) p').tail := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hne,
        List.mem_append, List.mem_singleton] at h
      exact ⟨fun hws ↦ h (Or.inr hws.symm), fun hmem ↦ h (Or.inl hmem)⟩
    exact (ih hvw.2).cons ⟨⟨hvw.1, e.down⟩⟩

/-- `liftWalkAvoiding` preserves walk weight. -/
theorem walkWeight_liftWalkAvoiding (s : V) {u : V} (p : G.Walk s u) (h : s ∉ p.vertices.tail) :
    (G.splitSource s).walkWeight (G.liftWalkAvoiding s p h) = G.walkWeight p := by
  induction p using Walk.induction with
  | nil => simp [liftWalkAvoiding]
  | @cons v w p' e ih =>
    have hne : p'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨G.digraph.AdjHom⟩ _ _ p'
    have h' : s ∉ p'.vertices.tail := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hne,
        List.mem_append] at h
      exact fun hmem ↦ h (Or.inl hmem)
    change (G.splitSource s).walkWeight ((G.liftWalkAvoiding s p' h').cons _) = _
    rw [walkWeight_cons, walkWeight_cons, ih h']
    rfl

/-- Lift a simple cycle at `s` in `G` to a walk from `some s` to `none` in `G.splitSource s`. -/
def liftCycle (s : V) {c : G.Walk s s} (hc : c.IsCycle) :
    (G.splitSource s).Walk (some s) none := by
  let _ : Quiver V := ⟨G.digraph.AdjHom⟩
  cases c with
  | nil => exact (Nat.lt_irrefl 0 ((ArrowWalk.isCycle_def _).1 hc).1).elim
  | @cons u _ q e =>
    have hs : s ∉ (ArrowWalk.vertices (Q := G.digraph.AdjHom) q).tail := by
      have hne : ArrowWalk.vertices (Q := G.digraph.AdjHom) q ≠ [] :=
        @Quiver.Path.vertices_ne_nil V ⟨G.digraph.AdjHom⟩ _ _ q
      have hnod := ((ArrowWalk.isCycle_def _).1 hc).2
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hne,
        List.nodup_append] at hnod
      exact fun hmem ↦ hnod.2.2 s hmem s (List.mem_singleton_self s) rfl
    exact (G.liftWalkAvoiding s q hs).cons ⟨e.down⟩

/-- `liftCycle` preserves walk weight. -/
theorem walkWeight_liftCycle (s : V) {c : G.Walk s s} (hc : c.IsCycle) :
    (G.splitSource s).walkWeight (G.liftCycle s hc) = G.walkWeight c := by
  cases c with
  | nil => exact (Nat.lt_irrefl 0 ((ArrowWalk.isCycle_def _).1 hc).1).elim
  | @cons u _ q e =>
    change (G.splitSource s).walkWeight ((G.liftWalkAvoiding s q _).cons _) = _
    rw [walkWeight_cons, walkWeight_liftWalkAvoiding, walkWeight_cons]
    rfl

/-- `liftWalkAvoiding` preserves arrow endpoints modulo `Option.getD · s`. -/
theorem map_endpoints_liftWalkAvoiding (s : V) {u : V} (p : G.Walk s u)
    (h : s ∉ p.vertices.tail) :
    (G.liftWalkAvoiding s p h).arrows.map (fun e ↦ (e.1.getD s, e.2.1.getD s)) =
      p.arrows.map (fun e ↦ (e.1, e.2.1)) := by
  induction p using Walk.induction with
  | nil => simp [liftWalkAvoiding, ArrowWalk.arrows_nil]
  | @cons v w p' e ih =>
    have hne : p'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨G.digraph.AdjHom⟩ _ _ p'
    have h' : s ∉ p'.vertices.tail := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hne,
        List.mem_append] at h
      exact fun hmem ↦ h (Or.inl hmem)
    change ((G.liftWalkAvoiding s p' h').cons _).arrows.map _ = _
    simp [ArrowWalk.arrows_cons, ih h']

/-- `liftCycle` preserves arrow endpoints modulo `Option.getD · s`. -/
theorem map_endpoints_liftCycle (s : V) {c : G.Walk s s} (hc : c.IsCycle) :
    (G.liftCycle s hc).arrows.map (fun e ↦ (e.1.getD s, e.2.1.getD s)) =
      c.arrows.map (fun e ↦ (e.1, e.2.1)) := by
  cases c with
  | nil => exact (Nat.lt_irrefl 0 ((ArrowWalk.isCycle_def _).1 hc).1).elim
  | @cons u _ q e =>
    change ((G.liftWalkAvoiding s q _).cons _).arrows.map _ = _
    simp [ArrowWalk.arrows_cons, map_endpoints_liftWalkAvoiding]

/-- Non-empty shortest cycles from `s` to `s` in `G` have the exact same minimum weight as
shortest paths from `some s` to `none` (`s'`) in `G.splitSource s` (`main.tex:660`). -/
theorem splitSource_dist_eq_cycleDist (s : V) :
    (G.splitSource s).dist (some s) none = G.cycleDist s := by
  apply le_antisymm
  · refine le_iInf fun ⟨p, hppos⟩ ↦ ?_
    obtain ⟨c, hccyc, hcw, _, _⟩ := G.exists_isCycle_le p hppos
    calc (G.splitSource s).dist (some s) none
        ≤ ((G.splitSource s).walkWeight (G.liftCycle s hccyc) : ENNReal) :=
          (G.splitSource s).dist_le_walkWeight _
      _ = (G.walkWeight c : ENNReal) := by rw [walkWeight_liftCycle]
      _ ≤ (G.walkWeight p : ENNReal) := by exact_mod_cast hcw
  · refine le_iInf fun p ↦ ?_
    have hpos : 0 < (G.unsplitWalk s p).length := G.unsplitWalk_pos_length s p
    calc G.cycleDist s
        ≤ (G.walkWeight (G.unsplitWalk s p) : ENNReal) :=
          G.cycleDist_le_walkWeight (s := s) (G.unsplitWalk s p) hpos
      _ = ((G.splitSource s).walkWeight p : ENNReal) := by rw [walkWeight_unsplitWalk]

end WeightedDigraph

end Papers.arxiv_2408_00899
