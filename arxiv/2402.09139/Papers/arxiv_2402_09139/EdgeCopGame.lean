module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isolde Adler, Eva Fluck, "Monotonicity of
   the cops and robber game for bounded depth treewidth", arXiv:2402.09139 (v1),
   https://arxiv.org/abs/2402.09139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.EdgeCopGame
public import Papers.arxiv_2402_09139.EdgeComponentGraph

import Mathlib.Combinatorics.Graph.Simple
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Edge-Robber Placement Cops-and-Robber Games and Bisimulations

This module formalizes Definition (`\label{def:Ekq-cops}`) of the non-monotone and monotone
$q$-placement $k$-cops-and-robber games $\mathrm{CR}^k_q(H)$ and $\mathrm{mon\text{-}CR}^k_q(H)$
from `arXiv:2402.09139v1`, together with their bisimulation equivalences against the vertex-robber
placement game on $G$ and between $G$ and $G^\circ$.

## Main declarations

* `Papers.«arxiv-2402.09139».IsCapturedBy`: edge-capture predicate for a cop set $X$.
* `Papers.«arxiv-2402.09139».EdgeCopWinFrom`, `Papers.«arxiv-2402.09139».IsEdgeCopWin`:
  positional winning positions and winning condition for $\mathrm{CR}^k_q(H)$.
* `Papers.«arxiv-2402.09139».MonEdgeCopWinFrom`, `Papers.«arxiv-2402.09139».IsMonEdgeCopWin`:
  positional winning positions and winning condition for $\mathrm{mon\text{-}CR}^k_q(H)$.
* `Papers.«arxiv-2402.09139».isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin`,
  `Papers.«arxiv-2402.09139».isMonEdgeCopWin_loopClosure_iff_isMonVertexPlacementCopWin`:
  equivalences between edge-robber games on $G^\circ$ and vertex-robber games on $G$.
* `Papers.«arxiv-2402.09139».isEdgeCopWin_ofSimpleGraph_iff_loopClosure`,
  `Papers.«arxiv-2402.09139».isMonEdgeCopWin_ofSimpleGraph_of_loopClosure`: game transfers between
  `Graph.ofSimpleGraph G` and `loopClosure G`.
-/

public section

namespace Papers.arxiv_2402_09139

open Set
open scoped Graph Sym2

/-! ### 1. $q$-Placement $k$-Cops-and-Robber Game -/

/-- An edge $e$ of $H$ is captured by cop set $X$ if all vertices incident to $e$ lie in $X$. -/
abbrev IsCapturedBy {V β : Type*} (H : Graph V β) (X : Set V) (e : β) : Prop :=
  SimpleGraph.PlacementCopRobber.IsCapturedBy H X e

theorem isCapturedBy_def {V β : Type*} (H : Graph V β) (X : Set V) (e : β) :
    IsCapturedBy H X e = ∀ v : V, H.Inc e v → v ∈ X :=
  SimpleGraph.PlacementCopRobber.isCapturedBy_def H X e

theorem isCapturedBy_iff {V β : Type*} {H : Graph V β} {X : Set V} {e : β} :
    IsCapturedBy H X e ↔ ∀ v : V, H.Inc e v → v ∈ X :=
  SimpleGraph.PlacementCopRobber.isCapturedBy_iff

theorem IsCapturedBy.mono {V β : Type*} {H : Graph V β} {X₁ X₂ : Set V} {e : β}
    (hsub : X₁ ⊆ X₂) (h : IsCapturedBy H X₁ e) : IsCapturedBy H X₂ e :=
  SimpleGraph.PlacementCopRobber.IsCapturedBy.mono hsub h

/-- Winning positions `(X, e, rem)` in the non-monotone edge-robber $k$-cops-and-robber game on
$H$. -/
abbrev EdgeCopWinFrom {V β : Type*} (H : Graph V β) (k : ℕ) : Set V → β → ℕ → Prop :=
  SimpleGraph.PlacementCopRobber.EdgeCopWinFrom H k

/-- Cop-player winning predicate for $\mathrm{CR}^k_q(H)$. -/
abbrev IsEdgeCopWin {V β : Type*} (H : Graph V β) (k q : ℕ) : Prop :=
  SimpleGraph.PlacementCopRobber.IsEdgeCopWin H k q

theorem isEdgeCopWin_def {V β : Type*} (H : Graph V β) (k q : ℕ) :
    IsEdgeCopWin H k q = ∀ e ∈ E(H), EdgeCopWinFrom H k ∅ e q :=
  SimpleGraph.PlacementCopRobber.isEdgeCopWin_def H k q

theorem isEdgeCopWin_iff {V β : Type*} {H : Graph V β} {k q : ℕ} :
    IsEdgeCopWin H k q ↔ ∀ e ∈ E(H), EdgeCopWinFrom H k ∅ e q :=
  SimpleGraph.PlacementCopRobber.isEdgeCopWin_iff

/-- Winning positions `(X, e, rem)` in the monotone edge-robber $k$-cops-and-robber game on $H$. -/
abbrev MonEdgeCopWinFrom {V β : Type*} (H : Graph V β) (k : ℕ) : Set V → β → ℕ → Prop :=
  SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom H k

/-- Cop-player winning predicate for $\mathrm{mon\text{-}CR}^k_q(H)$. -/
abbrev IsMonEdgeCopWin {V β : Type*} (H : Graph V β) (k q : ℕ) : Prop :=
  SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin H k q

theorem isMonEdgeCopWin_def {V β : Type*} (H : Graph V β) (k q : ℕ) :
    IsMonEdgeCopWin H k q = ∀ e ∈ E(H), MonEdgeCopWinFrom H k ∅ e q :=
  SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_def H k q

theorem isMonEdgeCopWin_iff {V β : Type*} {H : Graph V β} {k q : ℕ} :
    IsMonEdgeCopWin H k q ↔ ∀ e ∈ E(H), MonEdgeCopWinFrom H k ∅ e q :=
  SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_iff

/-- Every monotone winning position is a non-monotone winning position. -/
theorem MonEdgeCopWinFrom.edgeCopWinFrom {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V}
    {e : β} {rem : ℕ} (h : MonEdgeCopWinFrom H k X e rem) : EdgeCopWinFrom H k X e rem :=
  SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom.edgeCopWinFrom h

/-- Monotone cop-win implies non-monotone cop-win. -/
theorem IsMonEdgeCopWin.isEdgeCopWin {V β : Type*} {H : Graph V β} {k q : ℕ}
    (h : IsMonEdgeCopWin H k q) : IsEdgeCopWin H k q :=
  SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin.isEdgeCopWin h

theorem EdgeCopWinFrom.mono_cops {V β : Type*} {H : Graph V β} {k₁ k₂ : ℕ} {X : Set V} {e : β}
    {rem : ℕ} (hk : k₁ ≤ k₂) (h : EdgeCopWinFrom H k₁ X e rem) : EdgeCopWinFrom H k₂ X e rem :=
  SimpleGraph.PlacementCopRobber.EdgeCopWinFrom.mono_cops hk h

theorem EdgeCopWinFrom.mono_rem {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V} {e : β}
    {rem₁ rem₂ : ℕ} (hrem : rem₁ ≤ rem₂) (h : EdgeCopWinFrom H k X e rem₁) :
    EdgeCopWinFrom H k X e rem₂ := SimpleGraph.PlacementCopRobber.EdgeCopWinFrom.mono_rem hrem h

theorem IsEdgeCopWin.mono_cops {V β : Type*} {H : Graph V β} {k₁ k₂ q : ℕ}
    (h : IsEdgeCopWin H k₁ q) (hk : k₁ ≤ k₂) : IsEdgeCopWin H k₂ q :=
  SimpleGraph.PlacementCopRobber.IsEdgeCopWin.mono_cops h hk

theorem IsEdgeCopWin.mono_placements {V β : Type*} {H : Graph V β} {k q₁ q₂ : ℕ}
    (h : IsEdgeCopWin H k q₁) (hq : q₁ ≤ q₂) : IsEdgeCopWin H k q₂ :=
  SimpleGraph.PlacementCopRobber.IsEdgeCopWin.mono_placements h hq

theorem MonEdgeCopWinFrom.mono_cops {V β : Type*} {H : Graph V β} {k₁ k₂ : ℕ} {X : Set V}
    {e : β} {rem : ℕ} (hk : k₁ ≤ k₂) (h : MonEdgeCopWinFrom H k₁ X e rem) :
    MonEdgeCopWinFrom H k₂ X e rem :=
  SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom.mono_cops hk h

theorem MonEdgeCopWinFrom.mono_rem {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V} {e : β}
    {rem₁ rem₂ : ℕ} (hrem : rem₁ ≤ rem₂) (h : MonEdgeCopWinFrom H k X e rem₁) :
    MonEdgeCopWinFrom H k X e rem₂ :=
  SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom.mono_rem hrem h

theorem IsMonEdgeCopWin.mono_cops {V β : Type*} {H : Graph V β} {k₁ k₂ q : ℕ}
    (h : IsMonEdgeCopWin H k₁ q) (hk : k₁ ≤ k₂) : IsMonEdgeCopWin H k₂ q :=
  SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin.mono_cops h hk

theorem IsMonEdgeCopWin.mono_placements {V β : Type*} {H : Graph V β} {k q₁ q₂ : ℕ}
    (h : IsMonEdgeCopWin H k q₁) (hq : q₁ ≤ q₂) : IsMonEdgeCopWin H k q₂ :=
  SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin.mono_placements h hq

theorem isMonEdgeCopWin_of_edgeSet_eq_empty {V β : Type*} {H : Graph V β} (hE : E(H) = ∅)
    (k q : ℕ) : IsMonEdgeCopWin H k q :=
  SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_of_edgeSet_eq_empty hE k q

theorem isEdgeCopWin_of_edgeSet_eq_empty {V β : Type*} {H : Graph V β} (hE : E(H) = ∅)
    (k q : ℕ) : IsEdgeCopWin H k q :=
  SimpleGraph.PlacementCopRobber.isEdgeCopWin_of_edgeSet_eq_empty hE k q

/-- If $e$ is already captured by a valid cop set $X$, the cop player wins immediately. -/
theorem MonEdgeCopWinFrom.of_captured {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V} {e : β}
    (rem : ℕ) (hX : X.Finite ∧ X.ncard ≤ k) (hcap : IsCapturedBy H X e) :
    MonEdgeCopWinFrom H k X e rem :=
  SimpleGraph.PlacementCopRobber.MonEdgeCopWinFrom.of_captured rem hX hcap

theorem EdgeCopWinFrom.of_captured {V β : Type*} {H : Graph V β} {k : ℕ} {X : Set V} {e : β}
    (rem : ℕ) (hX : X.Finite ∧ X.ncard ≤ k) (hcap : IsCapturedBy H X e) :
    EdgeCopWinFrom H k X e rem :=
  SimpleGraph.PlacementCopRobber.EdgeCopWinFrom.of_captured rem hX hcap

/-! ### 2. Equivalences between Vertex-Robber, `loopClosure G`, and `Graph.ofSimpleGraph G` -/

private theorem loopClosure_walk_to_simple {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : (loopClosure G).Walk u v) :
    ∃ q : G.Walk u v, ∀ w ∈ q.support, w ∈ p.support := by
  induction p with
  | nil => exact ⟨.nil, fun w hw ↦ by simpa using hw⟩
  | @cons a b c f hlink _ ih =>
    obtain ⟨q, hq⟩ := ih
    rcases (loopClosure_isLink_iff.mp hlink).2 with rfl | hadj
    · refine ⟨q, fun w hw ↦ ?_⟩
      rw [Graph.Walk.support_cons]
      exact List.mem_cons_of_mem a (hq w hw)
    · refine ⟨.cons hadj q, fun w hw ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rw [Graph.Walk.support_cons, List.mem_cons]
      exact hw.imp id (hq w)

/-- Membership in the edge component of a self-loop `s(r, r)` in `loopClosure G` when `r ∉ X`. -/
theorem mem_edgeComponent_loopClosure_selfLoop_iff {V : Type*} {G : SimpleGraph V}
    {X : Set V} {r : V} (hr : r ∉ X) {e' : Sym2 V} :
    e' ∈ edgeComponent (loopClosure G) X s(r, r) ↔
      e' ∈ E(loopClosure G) ∧ ∃ r' : V, (loopClosure G).Inc e' r' ∧ r' ∉ X ∧
        ∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X :=
  SimpleGraph.PlacementCopRobber.mem_edgeComponent_loopClosure_selfLoop_iff hr

/-- If `e` is incident to `r ∉ X` in `loopClosure G`, then `γ^X_e = γ^X_{s(r, r)}`. -/
theorem edgeComponent_eq_selfLoop_of_inc_notMem {V : Type*} {G : SimpleGraph V}
    {X : Set V} {e : Sym2 V} {r : V} (hinc : (loopClosure G).Inc e r) (hr : r ∉ X) :
    edgeComponent (loopClosure G) X e = edgeComponent (loopClosure G) X s(r, r) :=
  SimpleGraph.PlacementCopRobber.edgeComponent_eq_selfLoop_of_inc_notMem hinc hr

/-- A self-loop `s(r, r)` in `loopClosure G` is captured by `X` if and only if `r ∈ X`. -/
theorem isCapturedBy_loopClosure_selfLoop_iff {V : Type*} {G : SimpleGraph V}
    {X : Set V} {r : V} :
    IsCapturedBy (loopClosure G) X s(r, r) ↔ r ∈ X :=
  SimpleGraph.PlacementCopRobber.isCapturedBy_loopClosure_selfLoop_iff

/-- For `v ∈ X`, the edge component of `s(v, v)` in `loopClosure G` is `{s(v, v)}`. -/
theorem edgeComponent_loopClosure_selfLoop_of_mem {V : Type*} (G : SimpleGraph V)
    {X : Set V} {v : V} (hv : v ∈ X) :
    edgeComponent (loopClosure G) X s(v, v) = {s(v, v)} :=
  SimpleGraph.PlacementCopRobber.edgeComponent_loopClosure_selfLoop_of_mem G hv

/-- Equivalence between $\mathrm{CR}^k_q(G^\circ)$ and the vertex-robber placement game on $G$. -/
theorem isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin {V : Type*} (G : SimpleGraph V)
    (k q : ℕ) :
    IsEdgeCopWin (loopClosure G) k q ↔ G.IsVertexPlacementCopWin k q :=
  SimpleGraph.PlacementCopRobber.isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin G k q

/-- Equivalence between $\mathrm{mon\text{-}CR}^k_q(G^\circ)$ and the monotone vertex-robber
placement game on $G$. -/
theorem isMonEdgeCopWin_loopClosure_iff_isMonVertexPlacementCopWin {V : Type*} (G : SimpleGraph V)
    (k q : ℕ) :
    IsMonEdgeCopWin (loopClosure G) k q ↔ G.IsMonVertexPlacementCopWin k q :=
  SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_loopClosure_iff_isMonVertexPlacementCopWin G k q

private theorem ofSimpleGraph_inc_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {v : V} :
    (Graph.ofSimpleGraph G).Inc e v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Graph.Inc, Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    constructor
    · rintro ⟨w, heq, hxy⟩
      have hv : v ∈ s(x, y) := heq ▸ Sym2.mem_mk_left v w
      exact ⟨hxy, Sym2.mem_iff.mp hv⟩
    · rintro ⟨hxy, rfl | rfl⟩
      · exact ⟨y, rfl, hxy⟩
      · exact ⟨x, Sym2.eq_swap, hxy⟩

private theorem isCapturedBy_ofSimpleGraph_iff_loopClosure {V : Type*} {G : SimpleGraph V}
    {X : Set V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsCapturedBy (Graph.ofSimpleGraph G) X e ↔ IsCapturedBy (loopClosure G) X e := by
  simp only [isCapturedBy_iff, ofSimpleGraph_inc_iff, loopClosure_inc_iff, he, or_true, true_and]

private theorem edgeComponent_ofSimpleGraph_eq_inter {V : Type*} {G : SimpleGraph V}
    {X : Set V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeComponent (Graph.ofSimpleGraph G) X e =
      edgeComponent (loopClosure G) X e ∩ G.edgeSet := by
  ext e'
  simp only [mem_inter_iff, mem_edgeComponent_iff_exists_walk]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨u, v, hu, hv, huX, hvX, p, hp⟩)
    · exact ⟨Or.inl ⟨mem_edgeSet_loopClosure_iff.mpr (Or.inr he), rfl⟩, he⟩
    · have he' : e' ∈ G.edgeSet := (ofSimpleGraph_inc_iff.mp hv).1
      refine ⟨Or.inr ⟨u, v, hu.mono (ofSimpleGraph_le_loopClosure G),
        hv.mono (ofSimpleGraph_le_loopClosure G), huX, hvX,
        p.mapLe (ofSimpleGraph_le_loopClosure G), ?_⟩, he'⟩
      simpa using hp
  · rintro ⟨⟨_, rfl⟩ | ⟨u, v, hu, hv, huX, hvX, p, hp⟩, he'⟩
    · exact Or.inl ⟨he, rfl⟩
    · obtain ⟨q, hq⟩ := loopClosure_walk_to_simple p
      have hu' : (Graph.ofSimpleGraph G).Inc e u :=
        ofSimpleGraph_inc_iff.mpr ⟨he, (loopClosure_inc_iff.mp hu).2⟩
      have hv' : (Graph.ofSimpleGraph G).Inc e' v :=
        ofSimpleGraph_inc_iff.mpr ⟨he', (loopClosure_inc_iff.mp hv).2⟩
      exact Or.inr ⟨u, v, hu', hv', huX, hvX, q.toGraph,
        fun w hw ↦ hp w (hq w (by simpa using hw))⟩

private theorem edgeCopWinFrom_ofSimpleGraph_of_loopClosure {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {X : Set V} {e : Sym2 V} {rem : ℕ}
    (h : EdgeCopWinFrom (loopClosure G) k X e rem) :
    e ∈ G.edgeSet → EdgeCopWinFrom (Graph.ofSimpleGraph G) k X e rem := by
  induction h with
  | @drop X X' e rem hsub hX' _ ih =>
    intro he
    refine .drop hsub hX' fun e' he' hnc ↦ ?_
    change e' ∈ edgeComponent (Graph.ofSimpleGraph G) X' e at he'
    rw [edgeComponent_ofSimpleGraph_eq_inter he] at he'
    change ¬ IsCapturedBy (Graph.ofSimpleGraph G) X' e' at hnc
    rw [isCapturedBy_ofSimpleGraph_iff_loopClosure he'.2] at hnc
    exact ih e' he'.1 hnc he'.2
  | @place X v e rem hfin hcard _ ih =>
    intro he
    refine .place v hfin hcard fun e' he' hnc ↦ ?_
    change e' ∈ edgeComponent (Graph.ofSimpleGraph G) X e at he'
    rw [edgeComponent_ofSimpleGraph_eq_inter he] at he'
    change ¬ IsCapturedBy (Graph.ofSimpleGraph G) (insert v X) e' at hnc
    rw [isCapturedBy_ofSimpleGraph_iff_loopClosure he'.2] at hnc
    exact ih e' he'.1 hnc he'.2

private theorem monEdgeCopWinFrom_ofSimpleGraph_of_loopClosure {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {X : Set V} {e : Sym2 V} {rem : ℕ}
    (h : MonEdgeCopWinFrom (loopClosure G) k X e rem) :
    e ∈ G.edgeSet → MonEdgeCopWinFrom (Graph.ofSimpleGraph G) k X e rem := by
  induction h with
  | @drop X X' e rem hsub hX' hmono _ ih =>
    intro he
    have hmono' : edgeComponent (Graph.ofSimpleGraph G) X' e ⊆
        edgeComponent (Graph.ofSimpleGraph G) X e := by
      rw [edgeComponent_ofSimpleGraph_eq_inter he, edgeComponent_ofSimpleGraph_eq_inter he]
      exact inter_subset_inter_left G.edgeSet hmono
    refine .drop hsub hX' hmono' fun e' he' hnc ↦ ?_
    change e' ∈ edgeComponent (Graph.ofSimpleGraph G) X' e at he'
    rw [edgeComponent_ofSimpleGraph_eq_inter he] at he'
    change ¬ IsCapturedBy (Graph.ofSimpleGraph G) X' e' at hnc
    rw [isCapturedBy_ofSimpleGraph_iff_loopClosure he'.2] at hnc
    exact ih e' he'.1 hnc he'.2
  | @place X v e rem hfin hcard _ ih =>
    intro he
    refine .place v hfin hcard fun e' he' hnc ↦ ?_
    change e' ∈ edgeComponent (Graph.ofSimpleGraph G) X e at he'
    rw [edgeComponent_ofSimpleGraph_eq_inter he] at he'
    change ¬ IsCapturedBy (Graph.ofSimpleGraph G) (insert v X) e' at hnc
    rw [isCapturedBy_ofSimpleGraph_iff_loopClosure he'.2] at hnc
    exact ih e' he'.1 hnc he'.2

private theorem walk_eq_of_neighbors_mem {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∉ S) (hiso : ∀ z, G.Adj v z → z ∈ S) :
    v = u := by
  cases hrev : p.reverse with
  | nil =>
    have hl : p.length = 0 := by
      have h0 := congrArg SimpleGraph.Walk.length hrev
      simpa using h0
    exact (SimpleGraph.Walk.eq_of_length_eq_zero hl).symm
  | @cons _ z _ hadj qrest =>
    exfalso
    have hz : z ∈ p.reverse.support := by
      rw [hrev, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem v qrest.start_mem_support
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact hp z hz (hiso z hadj)

private theorem inc_ofSimpleGraph_of_mem_selfLoop_of_neighbors_mem {V : Type*} {G : SimpleGraph V}
    {S : Set V} {e : Sym2 V} {r : V} (he : e ∈ G.edgeSet)
    (hrr : s(r, r) ∈ edgeComponent (loopClosure G) S e)
    (hiso : ∀ z, G.Adj r z → z ∈ S) :
    (Graph.ofSimpleGraph G).Inc e r := by
  rw [mem_edgeComponent_iff_exists_walk] at hrr
  rcases hrr with ⟨_, hdiag⟩ | ⟨u₀, v₀, hu₀, hv₀, _, _, q₀, hq₀⟩
  · exfalso
    exact G.not_isDiag_of_mem_edgeSet he (hdiag ▸ Sym2.mk_isDiag_iff.mpr rfl)
  · have hv₀r : v₀ = r := by simpa using (loopClosure_inc_iff.mp hv₀).2
    subst hv₀r
    obtain ⟨q_s, hq_s⟩ := loopClosure_walk_to_simple q₀
    have hu₀r : u₀ = v₀ :=
      (walk_eq_of_neighbors_mem q_s (fun w hw ↦ hq₀ w (hq_s w hw)) hiso).symm
    subst hu₀r
    exact ofSimpleGraph_inc_iff.mpr ⟨he, (loopClosure_inc_iff.mp hu₀).2⟩

private theorem step_edge_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} {e : Sym2 V}
    {r r' : V} (he : e ∈ G.edgeSet) (hrS : r ∉ S)
    (hrr : s(r, r) ∈ edgeComponent (loopClosure G) S e)
    (p : G.Walk r r') (hp : ∀ w ∈ p.support, w ∉ S) (hr'S : r' ∉ S) :
    ∃ f ∈ edgeComponent (Graph.ofSimpleGraph G) S e,
      f ∈ G.edgeSet ∧ (Graph.ofSimpleGraph G).Inc f r' := by
  classical
  by_cases hex : ∃ u, G.Adj r' u ∧ u ∉ S
  · obtain ⟨u, hadj, _⟩ := hex
    have hf_edge : s(r', u) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
    have hf_inc_lc : (loopClosure G).Inc s(r', u) r' :=
      loopClosure_inc_iff.mpr ⟨Or.inr hf_edge, Sym2.mem_mk_left r' u⟩
    have hf_in : s(r', u) ∈ edgeComponent (loopClosure G) S e := by
      rw [← edgeComponent_eq_of_mem hrr, mem_edgeComponent_loopClosure_selfLoop_iff hrS]
      exact ⟨mem_edgeSet_loopClosure_iff.mpr (Or.inr hf_edge), r', hf_inc_lc, hr'S, p, hp⟩
    refine ⟨s(r', u), ?_, hf_edge, ofSimpleGraph_inc_iff.mpr ⟨hf_edge, Sym2.mem_mk_left r' u⟩⟩
    rw [edgeComponent_ofSimpleGraph_eq_inter he]
    exact ⟨hf_in, hf_edge⟩
  · push Not at hex
    have hr'eq : r' = r := walk_eq_of_neighbors_mem p hp hex
    subst hr'eq
    exact ⟨e, mem_edgeComponent_self he, he,
      inc_ofSimpleGraph_of_mem_selfLoop_of_neighbors_mem he hrr hex⟩

private theorem vertexCopWinFrom_of_edgeCopWinFrom_ofSimpleGraph {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {X : Set V} {e : Sym2 V} {rem : ℕ}
    (h : EdgeCopWinFrom (Graph.ofSimpleGraph G) k X e rem) :
    e ∈ G.edgeSet → ∀ r : V, r ∉ X →
      s(r, r) ∈ edgeComponent (loopClosure G) X e →
      G.VertexCopWinFrom k X r rem := by
  induction h with
  | @drop X X' e rem hsub hX' _ ih =>
    intro he r hrX hrr
    have he_lc : e ∈ E(loopClosure G) := mem_edgeSet_loopClosure_iff.mpr (Or.inr he)
    have hrr' : s(r, r) ∈ edgeComponent (loopClosure G) X' e :=
      edgeComponent_mono_of_subset hsub he_lc hrr
    have hrX' : r ∉ X' := fun hx ↦ hrX (hsub hx)
    refine .drop hsub hX' fun r' hr'X' ⟨p, hp⟩ ↦ ?_
    obtain ⟨f, hf_mem, hf_edge, hf_inc⟩ := step_edge_of_walk he hrX' hrr' p hp hr'X'
    have hnc : ¬ IsCapturedBy (Graph.ofSimpleGraph G) X' f := by
      rw [isCapturedBy_iff]; intro hcap; exact hr'X' (hcap r' hf_inc)
    have hrr'_f : s(r', r') ∈ edgeComponent (loopClosure G) X' f := by
      rw [edgeComponent_eq_selfLoop_of_inc_notMem
        (hf_inc.mono (ofSimpleGraph_le_loopClosure G)) hr'X']
      exact mem_edgeComponent_self (by simp)
    exact ih f hf_mem hnc hf_edge r' hr'X' hrr'_f
  | @place X v e rem hfin hcard _ ih =>
    intro he r hrX hrr
    refine .place v hfin hcard fun r' hr'ins ⟨p, hp⟩ ↦ ?_
    have hr'X : r' ∉ X := fun hx ↦ hr'ins (mem_insert_of_mem v hx)
    obtain ⟨f, hf_mem, hf_edge, hf_inc⟩ := step_edge_of_walk he hrX hrr p hp hr'X
    have hnc : ¬ IsCapturedBy (Graph.ofSimpleGraph G) (insert v X) f := by
      rw [isCapturedBy_iff]; intro hcap; exact hr'ins (hcap r' hf_inc)
    have hrr'_f : s(r', r') ∈ edgeComponent (loopClosure G) (insert v X) f := by
      rw [edgeComponent_eq_selfLoop_of_inc_notMem
        (hf_inc.mono (ofSimpleGraph_le_loopClosure G)) hr'ins]
      exact mem_edgeComponent_self (by simp)
    exact ih f hf_mem hnc hf_edge r' hr'ins hrr'_f

/-- Equivalence between $\mathrm{CR}^k_q(G)$ and $\mathrm{CR}^k_q(G^\circ)$ for $k, q \ge 1$. -/
theorem isEdgeCopWin_ofSimpleGraph_iff_loopClosure {V : Type*} (G : SimpleGraph V) {k q : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) :
    IsEdgeCopWin (Graph.ofSimpleGraph G) k q ↔ IsEdgeCopWin (loopClosure G) k q := by
  constructor
  · intro h
    rw [isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin,
      SimpleGraph.isVertexPlacementCopWin_iff]
    intro r
    classical
    by_cases hex : ∃ u, G.Adj r u
    · obtain ⟨u, hadj⟩ := hex
      have he : s(r, u) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
      have hinc : (loopClosure G).Inc s(r, u) r :=
        loopClosure_inc_iff.mpr ⟨Or.inr he, Sym2.mem_mk_left r u⟩
      have hrr : s(r, r) ∈ edgeComponent (loopClosure G) ∅ s(r, u) := by
        rw [edgeComponent_eq_selfLoop_of_inc_notMem hinc (notMem_empty r)]
        exact mem_edgeComponent_self (by simp)
      exact vertexCopWinFrom_of_edgeCopWinFrom_ofSimpleGraph
        ((isEdgeCopWin_iff.mp h) s(r, u) he) he r (notMem_empty r) hrr
    · push Not at hex
      obtain ⟨q', rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      refine .place r (finite_empty.insert r) (by simpa using hk) fun r' hr' ⟨p, _⟩ ↦ ?_
      cases p with
      | nil => exact (hr' (mem_insert r ∅)).elim
      | @cons _ z _ hadj _ => exact (hex z hadj).elim
  · intro h
    rw [isEdgeCopWin_iff]
    intro e he
    exact edgeCopWinFrom_ofSimpleGraph_of_loopClosure
      ((isEdgeCopWin_iff.mp h) e (mem_edgeSet_loopClosure_iff.mpr (Or.inr he))) he

/-- Every monotone winning strategy in $\mathrm{mon\text{-}CR}^k_q(G^\circ)$ projects to one in
$\mathrm{mon\text{-}CR}^k_q(G)$. -/
theorem isMonEdgeCopWin_ofSimpleGraph_of_loopClosure {V : Type*} (G : SimpleGraph V) (k q : ℕ)
    (h : IsMonEdgeCopWin (loopClosure G) k q) :
    IsMonEdgeCopWin (Graph.ofSimpleGraph G) k q := by
  rw [isMonEdgeCopWin_iff]
  intro e he
  exact monEdgeCopWinFrom_ofSimpleGraph_of_loopClosure
    ((isMonEdgeCopWin_iff.mp h) e (mem_edgeSet_loopClosure_iff.mpr (Or.inr he))) he

end Papers.arxiv_2402_09139
