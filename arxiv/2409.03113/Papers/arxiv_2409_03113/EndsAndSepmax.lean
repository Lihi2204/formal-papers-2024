/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03113.SeparationAttachFamilies
public import Papers.arxiv_2409_03113.SeparationFixed

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.Primrec.Code
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.RecursiveIn

/-!
# The Relationship between $\mathbf{Sep}(G)$, $\mathbf{Sepmax}(G)$, and $\mathbf{Ends}(G)$

Formalizes Subsection 3.3
(`\subsection{The relationship between $\sep{G}$, $\sepmax{G}$ and $\Ends{G}$}`,
`main.tex`, L558–612) of
*Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`) on
`SubNatSimpleGraph` and `Graph` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `metricSphereVerts`, `metricSphereEdges`, `sphereComponentEdges`: distance layers $V_r$,
  sphere-boundary edges $E_r$, and component-incident subsets $E_r(C)$ around $w_0 \in V(G)$.
* `lemma_3_15_part1`, `lemma_3_15_part2`, `lemma_3_15_part3`, `lemma_3_15_part3_ends_eq_one`:
  inclusion-minimal subsets of $E_r$ in $\mathbf{Sepmax}(G)$ and $\mathbf{Sep}(G)$.
* `natRayGraph`, `Lemma315Part3Literal`, `not_lemma_3_15_part3_literal`: Case-1 counterexample on
  the one-ended ray graph showing that Lemma 3.15(3) requires $2 \le \mathbf{Ends}(G)$.
* `prop_3_17_uniform_ends_computable_sep_not`, `prop_3_18_uniform_sep_computable_ends_not`:
  incomparability of $\mathbf{Ends}(G_e)$ and $\mathbf{Sep}(G_e)$ on uniformly highly computable
  sequences of trees (Propositions 3.17 and 3.18).

## Source correspondence and notes

* `main.tex` (Subsection 3.3, L558–612):
  - Lemma 3.15 (`\label{minimal-for-inclusion-sets}`, L573–587): Case-1 note logged in
    `README.md` (`## Formalization Notes`) — part (3) omits $2 \le \mathbf{Ends}(G)$ (false for
    $\mathbf{Ends}(G) = 1$, witnessed by `natRayGraph` at $w_0 = 0, r = 1$), and part (1) writes
    $G \smallsetminus E$ in place of $G \smallsetminus E_r$ in the characterization of minimal
    elements. Both are sharply repaired here and suffice for Theorem 3.14.
  - Theorem 3.14 (`\label{ends+sep=sepmax}`, L564–570 & L590–595): proved uniformly in `c`.
  - Proposition 3.16 (L600–605): `prop_3_17_uniform_ends_computable_sep_not`.
  - Proposition 3.17 (L607–612): `prop_3_18_uniform_sep_computable_ends_not`.
-/

public section

open Encodable Denumerable Set Function
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Distance Layers $V_r$, Sphere-Boundary Edges $E_r$, and Component Cuts -/

section MetricSpheres

/-- Set $V_r$ of vertices in `G` at combinatorial distance `r` from `w₀`. -/
def metricSphereVerts (G : SubNatSimpleGraph) (w₀ r : ℕ) : Set ℕ :=
  {v : ℕ | ∃ (hw₀ : w₀ ∈ DelV G ∅) (hv : v ∈ DelV G ∅),
    (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨v, hv⟩ = r}

theorem mem_metricSphereVerts_iff {G : SubNatSimpleGraph} {w₀ r v : ℕ} :
    v ∈ metricSphereVerts G w₀ r ↔
      ∃ (hw₀ : w₀ ∈ DelV G ∅) (hv : v ∈ DelV G ∅),
        (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨v, hv⟩ = r := Iff.rfl

theorem metricSphereVerts_subset_verts (G : SubNatSimpleGraph) (w₀ r : ℕ) :
    metricSphereVerts G w₀ r ⊆ G.verts :=
  fun _ ⟨_, hv, _⟩ ↦ (@mem_delVerts G ∅ _).mp hv

theorem finite_metricSphereVerts {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (w₀ r : ℕ) :
    (metricSphereVerts G w₀ r).Finite := by
  by_cases hw₀ : w₀ ∈ DelV G ∅
  · let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
    refine (((delSG G ∅).finite_metricSphere ⟨w₀, hw₀⟩ r).image Subtype.val).subset ?_
    rintro v ⟨_, hv, hd⟩
    exact ⟨⟨v, hv⟩, hd, rfl⟩
  · exact Set.finite_empty.subset fun _ ⟨h, _, _⟩ ↦ hw₀ h

/-- Set $E_r$ of edges in `G` joining some vertex in $V_r$ to some vertex in $V_{r-1}$
(`∅` when `r = 0`). -/
def metricSphereEdges (G : SubNatSimpleGraph) (w₀ : ℕ) : ℕ → Set (Sym2 ℕ)
  | 0 => ∅
  | m + 1 => {e : Sym2 ℕ | ∃ u ∈ metricSphereVerts G w₀ (m + 1),
      ∃ v ∈ metricSphereVerts G w₀ m, G.graph.Adj u v ∧ e = s(u, v)}

@[simp] theorem metricSphereEdges_zero (G : SubNatSimpleGraph) (w₀ : ℕ) :
    metricSphereEdges G w₀ 0 = ∅ := metricSphereEdges.eq_1 G w₀

theorem mem_metricSphereEdges_succ_iff {G : SubNatSimpleGraph} {w₀ m : ℕ} {e : Sym2 ℕ} :
    e ∈ metricSphereEdges G w₀ (m + 1) ↔
      ∃ u ∈ metricSphereVerts G w₀ (m + 1),
        ∃ v ∈ metricSphereVerts G w₀ m, G.graph.Adj u v ∧ e = s(u, v) := by
  rw [metricSphereEdges]; rfl

theorem metricSphereEdges_subset_edgeSet (G : SubNatSimpleGraph) (w₀ r : ℕ) :
    metricSphereEdges G w₀ r ⊆ E(G.toGraph) := by
  cases r with
  | zero => rw [metricSphereEdges_zero]; exact Set.empty_subset _
  | succ m =>
    rintro e he
    obtain ⟨u, _, v, _, hadj, rfl⟩ := mem_metricSphereEdges_succ_iff.mp he
    rw [G.edgeSet_toGraph, SimpleGraph.mem_edgeSet]
    exact hadj

theorem finite_metricSphereEdges {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (w₀ r : ℕ) :
    (metricSphereEdges G w₀ r).Finite := by
  cases r with
  | zero => rw [metricSphereEdges_zero]; exact Set.finite_empty
  | succ m =>
    refine ((finite_metricSphereVerts hloc w₀ (m + 1)).biUnion fun u _ ↦
      ((finite_adjSet hloc u).1.image fun v ↦ s(u, v))).subset ?_
    rintro e he
    obtain ⟨u, hu, v, _, hadj, rfl⟩ := mem_metricSphereEdges_succ_iff.mp he
    exact Set.mem_biUnion hu ⟨v, hadj, rfl⟩

/-- Subset $E_r(C)$ of `metricSphereEdges G w₀ r` consisting of edges incident to at least one
vertex of a connected component `C` of `G \ E_r`. -/
def sphereComponentEdges (G : SubNatSimpleGraph) (w₀ r : ℕ)
    (C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ r)).ConnectedComponent) : Set (Sym2 ℕ) :=
  {e ∈ metricSphereEdges G w₀ r | ∃ v ∈ V(C.1), G.toGraph.Inc e v}

theorem mem_sphereComponentEdges_iff {G : SubNatSimpleGraph} {w₀ r : ℕ}
    {C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ r)).ConnectedComponent} {e : Sym2 ℕ} :
    e ∈ sphereComponentEdges G w₀ r C ↔
      e ∈ metricSphereEdges G w₀ r ∧ ∃ v ∈ V(C.1), G.toGraph.Inc e v := Iff.rfl

theorem sphereComponentEdges_subset {G : SubNatSimpleGraph} {w₀ r : ℕ}
    (C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ r)).ConnectedComponent) :
    sphereComponentEdges G w₀ r C ⊆ metricSphereEdges G w₀ r :=
  fun _ h ↦ h.1

end MetricSpheres

/-! ### 2. Component Decomposition of $G \smallsetminus E_r$ and Lemma 3.15 -/

section Lemma315Proof

private abbrev InfCompSet (G : SubNatSimpleGraph) (F : Set (Sym2 ℕ)) : Type :=
  {C : (G.toGraph.deleteEdges F).ConnectedComponent // E(C.1).Infinite}

/-- Open metric ball of radius `r` around `w₀` in `G`. -/
def openBallVerts (G : SubNatSimpleGraph) (w₀ r : ℕ) : Set ℕ :=
  {v : ℕ | ∃ (hw₀ : w₀ ∈ DelV G ∅) (hv : v ∈ DelV G ∅),
    (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨v, hv⟩ < r}

theorem mem_openBallVerts_iff {G : SubNatSimpleGraph} {w₀ r v : ℕ} :
    v ∈ openBallVerts G w₀ r ↔
      ∃ (hw₀ : w₀ ∈ DelV G ∅) (hv : v ∈ DelV G ∅),
        (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨v, hv⟩ < r := Iff.rfl

private lemma mem_openBallVerts_succ_iff {G : SubNatSimpleGraph} {w₀ m v : ℕ} :
    v ∈ openBallVerts G w₀ (m + 1) ↔
      ∃ (hw₀ : w₀ ∈ DelV G ∅) (hv : v ∈ DelV G ∅),
        (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨v, hv⟩ ≤ m := by
  simp only [openBallVerts, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hw₀, hv, hlt⟩ ↦ ⟨hw₀, hv, ?_⟩, fun ⟨hw₀, hv, hle⟩ ↦ ⟨hw₀, hv, ?_⟩⟩
  · exact Order.le_of_lt_add_one (by simpa [Nat.cast_add] using hlt)
  · exact (ENat.lt_add_one_iff (ENat.natCast_ne_top m)).mpr hle

/-- The open metric ball `openBallVerts G w₀ r` is finite in any locally finite graph. -/
theorem finite_openBallVerts {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (w₀ r : ℕ) :
    (openBallVerts G w₀ r).Finite := by
  cases r with
  | zero =>
    refine Set.finite_empty.subset fun _ ⟨_, _, hd⟩ ↦ ?_
    simp at hd
  | succ m =>
    by_cases hw₀ : w₀ ∈ DelV G ∅
    · let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
      refine (((delSG G ∅).finite_metricBall ⟨w₀, hw₀⟩ m).image Subtype.val).subset ?_
      rintro v hv
      obtain ⟨_, hv', hd⟩ := mem_openBallVerts_succ_iff.mp hv
      exact ⟨⟨v, hv'⟩, hd, rfl⟩
    · exact Set.finite_empty.subset fun _ ⟨h, _, _⟩ ↦ hw₀ h

private lemma notMem_openBallVerts_of_mem_sphere {G : SubNatSimpleGraph} {w₀ r v : ℕ}
    (hv : v ∈ metricSphereVerts G w₀ r) : v ∉ openBallVerts G w₀ r := by
  rintro ⟨_, _, hlt⟩
  obtain ⟨_, _, heq⟩ := hv
  exact ne_of_lt hlt heq

private lemma mem_openBallVerts_of_mem_sphere_pred {G : SubNatSimpleGraph} {w₀ m v : ℕ}
    (hv : v ∈ metricSphereVerts G w₀ m) : v ∈ openBallVerts G w₀ (m + 1) := by
  obtain ⟨hw₀, hv', heq⟩ := hv
  exact mem_openBallVerts_succ_iff.mpr ⟨hw₀, hv', heq.le⟩

private lemma adj_boundary_mem_metricSphereEdges {G : SubNatSimpleGraph} {w₀ m x y : ℕ}
    (hadj : G.graph.Adj x y) (hx : x ∈ openBallVerts G w₀ (m + 1))
    (hy : y ∉ openBallVerts G w₀ (m + 1)) :
    s(x, y) ∈ metricSphereEdges G w₀ (m + 1) := by
  obtain ⟨hw₀, hx', hdx⟩ := mem_openBallVerts_succ_iff.mp hx
  have hy' : y ∈ DelV G ∅ := (@mem_delVerts G ∅ y).mpr (G.mem_of_adj hadj).2
  have hadj' : (delSG G ∅).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ := delSG_adj.mpr ⟨hadj, Set.notMem_empty _⟩
  have hstep : (delSG G ∅).edist ⟨x, hx'⟩ ⟨y, hy'⟩ ≤ 1 :=
    ((delSG G ∅).edist_le hadj'.toWalk).trans (by simp)
  have hdy_le : (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨y, hy'⟩ ≤ ((m + 1 : ℕ) : ℕ∞) := by
    calc (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨y, hy'⟩
        ≤ (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨x, hx'⟩ + (delSG G ∅).edist ⟨x, hx'⟩ ⟨y, hy'⟩ :=
          (delSG G ∅).edist_triangle
      _ ≤ (m : ℕ∞) + 1 := add_le_add hdx hstep
      _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hdy_ge : ((m + 1 : ℕ) : ℕ∞) ≤ (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨y, hy'⟩ := by
    by_contra hlt
    exact hy ⟨hw₀, hy', not_le.mp hlt⟩
  have hdy_eq : (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨y, hy'⟩ = ((m + 1 : ℕ) : ℕ∞) :=
    le_antisymm hdy_le hdy_ge
  have hdx_ge : (m : ℕ∞) ≤ (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨x, hx'⟩ := by
    by_contra hlt
    have hlt' : (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨x, hx'⟩ + 1 < ((m + 1 : ℕ) : ℕ∞) := by
      have h1 : (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨x, hx'⟩ + 1 ≤ (m : ℕ∞) :=
        Order.add_one_le_of_lt (not_le.mp hlt)
      exact h1.trans_lt (by exact_mod_cast Nat.lt_succ_self m)
    have hbad : (delSG G ∅).edist ⟨w₀, hw₀⟩ ⟨y, hy'⟩ < ((m + 1 : ℕ) : ℕ∞) :=
      (((delSG G ∅).edist_triangle (v := ⟨x, hx'⟩)).trans
        (add_le_add le_rfl hstep)).trans_lt hlt'
    rw [hdy_eq] at hbad
    exact lt_irrefl _ hbad
  exact mem_metricSphereEdges_succ_iff.mpr
    ⟨y, ⟨hw₀, hy', hdy_eq⟩, x, ⟨hw₀, hx', le_antisymm hdx hdx_ge⟩, hadj.symm, Sym2.eq_swap⟩

private lemma openBall_reachable_deleteSphereEdges {G : SubNatSimpleGraph} {w₀ m v : ℕ}
    (hv : v ∈ openBallVerts G w₀ (m + 1)) :
    (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).Reachable w₀ v := by
  obtain ⟨hw₀, hv', hd⟩ := mem_openBallVerts_succ_iff.mp hv
  obtain ⟨p, hp⟩ := (delSG G ∅).exists_walk_of_edist_ne_top
    (lt_of_le_of_lt hd (ENat.natCast_lt_top m)).ne
  have hplen : p.length ≤ m := by exact_mod_cast hp.symm ▸ hd
  suffices hwalk : ∀ {a b : DelV G ∅} (q : (delSG G ∅).Walk a b),
      (∀ z ∈ q.support, (delSG G ∅).edist ⟨w₀, hw₀⟩ z ≤ m) →
      (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).Reachable a.1 b.1 by
    refine hwalk p fun z hz ↦ ?_
    have h1 : (delSG G ∅).edist ⟨w₀, hw₀⟩ z ≤ (p.takeUntil z hz).length :=
      (delSG G ∅).edist_le _
    exact h1.trans (by exact_mod_cast (p.length_takeUntil_le_length hz).trans hplen)
  intro a b q; induction q with
  | @nil u =>
    have huH : u.1 ∈ V(G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))) :=
      (@mem_delVerts G (metricSphereEdges G w₀ (m + 1)) u.1).mpr ((@mem_delVerts G ∅ u.1).mp u.2)
    exact fun _ ↦ Graph.Reachable.refl huH
  | @cons a x b hadj q' ih =>
    intro hsupp
    have ha_ball : a.1 ∈ openBallVerts G w₀ (m + 1) :=
      mem_openBallVerts_succ_iff.mpr ⟨hw₀, a.2, hsupp a (by simp)⟩
    have hx_ball : x.1 ∈ openBallVerts G w₀ (m + 1) :=
      mem_openBallVerts_succ_iff.mpr ⟨hw₀, x.2, hsupp x (by simp)⟩
    have hnot : s(a.1, x.1) ∉ metricSphereEdges G w₀ (m + 1) := by
      intro hmem
      obtain ⟨u, hu, _, _, _, heq⟩ := mem_metricSphereEdges_succ_iff.mp hmem
      rcases Sym2.eq_iff.mp heq with ⟨hau, _⟩ | ⟨_, hxu⟩
      · rw [← hau] at hu; exact notMem_openBallVerts_of_mem_sphere hu ha_ball
      · rw [← hxu] at hu; exact notMem_openBallVerts_of_mem_sphere hu hx_ball
    exact ((Graph.deleteEdges_isLink ..).mpr ⟨G.toGraph_isLink.mpr
      ⟨(@mem_delVerts G ∅ a.1).mp a.2, (@mem_delVerts G ∅ x.1).mp x.2,
       (delSG_adj.mp hadj).1, rfl⟩,
      hnot⟩).reachable.trans (ih fun z hz ↦ hsupp z (by simp [hz]))

/-- The connected component of `w₀` in `G \ E_{m+1}` has vertex set `openBallVerts G w₀ (m + 1)`. -/
theorem vertexSet_rootComponent_eq_openBall {G : SubNatSimpleGraph} {w₀ m : ℕ}
    (hw₀ : w₀ ∈ V(G.toGraph)) :
    V(((G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).connectedComponentOf w₀
      ((@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀))).1) =
        openBallVerts G w₀ (m + 1) := by
  let H := G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))
  have hw₀H : w₀ ∈ V(H) := (@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)
  ext v
  rw [H.mem_vertexSet_connectedComponentOf_iff hw₀H]
  refine ⟨fun hr ↦ ?_, openBall_reachable_deleteSphereEdges⟩
  suffices hwalk : ∀ {a b : ℕ}, H.Walk a b →
      a ∈ openBallVerts G w₀ (m + 1) → b ∈ openBallVerts G w₀ (m + 1) by
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    exact hwalk p (mem_openBallVerts_succ_iff.mpr
      ⟨(@mem_delVerts G ∅ w₀).mpr (G.vertexSet_toGraph ▸ hw₀),
       (@mem_delVerts G ∅ w₀).mpr (G.vertexSet_toGraph ▸ hw₀), by simp⟩)
  intro a b p; induction p with
  | nil => exact id
  | @cons a x b e hlink _ ih =>
    intro ha
    apply ih
    rw [Graph.deleteEdges_isLink, G.toGraph_isLink] at hlink
    obtain ⟨⟨_, _, hadj, rfl⟩, hnot⟩ := hlink
    by_contra hx
    exact hnot (adj_boundary_mem_metricSphereEdges hadj ha hx)

/-- Every connected component of `G \ E_{m+1}` other than the root component of `w₀` has
nonempty boundary `sphereComponentEdges G w₀ (m + 1) C`. -/
theorem sphereComponentEdges_nonempty {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) {w₀ m : ℕ} (hw₀ : w₀ ∈ V(G.toGraph))
    {C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).ConnectedComponent}
    (hneC : C ≠ (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).connectedComponentOf w₀
      ((@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀))) :
    (sphereComponentEdges G w₀ (m + 1) C).Nonempty := by
  let H := G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))
  obtain ⟨z, hzC⟩ := C.2.nonempty
  have hzG : z ∈ V(G.toGraph) := Graph.deleteEdges_le.vertexSet_mono (C.2.le.vertexSet_mono hzC)
  have hz_notBall : z ∉ openBallVerts G w₀ (m + 1) := by
    rw [← vertexSet_rootComponent_eq_openBall hw₀]
    intro hz0
    exact hneC (Graph.ConnectedComponent.eq_of_mem_of_mem hzC hz0)
  have hw₀' : w₀ ∈ DelV G ∅ := (@mem_delVerts G ∅ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)
  have hz' : z ∈ DelV G ∅ := (@mem_delVerts G ∅ z).mpr (G.vertexSet_toGraph ▸ hzG)
  have hreachG : (delSG G ∅).Reachable ⟨w₀, hw₀'⟩ ⟨z, hz'⟩ :=
    delSG_reachable_iff.mpr (by
      simpa [Graph.deleteEdges_empty] using hconn.reachable hw₀ hzG)
  obtain ⟨p, hp⟩ := (delSG G ∅).exists_walk_of_edist_ne_top
    (SimpleGraph.edist_ne_top_iff_reachable.mpr hreachG)
  have hge : m + 1 ≤ p.length := by
    by_contra hlt
    exact hz_notBall (mem_openBallVerts_succ_iff.mpr
      ⟨hw₀', hz', ((delSG G ∅).edist_le p).trans (by exact_mod_cast Nat.le_of_not_gt hlt)⟩)
  obtain ⟨x, q₁, q₂, hq1, hq2⟩ := exists_split_walk p (k := m) (by omega)
  cases q₂ with
  | nil => simp at hq2; omega
  | @cons _ y _ hadj q₃ =>
    have hstep : (delSG G ∅).edist x y ≤ 1 := ((delSG G ∅).edist_le hadj.toWalk).trans (by simp)
    have hdx_le : (delSG G ∅).edist ⟨w₀, hw₀'⟩ x ≤ m :=
      ((delSG G ∅).edist_le q₁).trans (by exact_mod_cast hq1.le)
    have hdy_le : (delSG G ∅).edist ⟨w₀, hw₀'⟩ y ≤ ((m + 1 : ℕ) : ℕ∞) :=
      ((delSG G ∅).edist_le (q₁.append hadj.toWalk)).trans
        (by simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
              SimpleGraph.Walk.length_nil, hq1]; norm_cast)
    have hq3_ge : ∀ u ∈ q₃.support, ((m + 1 : ℕ) : ℕ∞) ≤ (delSG G ∅).edist ⟨w₀, hw₀'⟩ u := by
      intro u hu
      by_contra hlt
      have hu_le : (delSG G ∅).edist ⟨w₀, hw₀'⟩ u ≤ m :=
        Order.le_of_lt_add_one (not_le.mp hlt)
      have huz_le : (delSG G ∅).edist u ⟨z, hz'⟩ ≤ (q₃.dropUntil u hu).length :=
        (delSG G ∅).edist_le _
      have hdrop : (q₃.dropUntil u hu).length ≤ q₃.length := q₃.length_dropUntil_le_length hu
      have htot : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨z, hz'⟩ ≤
          (m : ℕ∞) + (q₃.length : ℕ∞) :=
        ((delSG G ∅).edist_triangle (v := u)).trans
          (add_le_add hu_le (huz_le.trans (by exact_mod_cast hdrop)))
      rw [← hp] at htot
      have htot' : p.length ≤ m + q₃.length := by exact_mod_cast htot
      simp only [SimpleGraph.Walk.length_cons] at hq2
      omega
    have hdy_eq : (delSG G ∅).edist ⟨w₀, hw₀'⟩ y = ((m + 1 : ℕ) : ℕ∞) :=
      le_antisymm hdy_le (hq3_ge y (by simp))
    have hdx_eq : (delSG G ∅).edist ⟨w₀, hw₀'⟩ x = m := by
      refine le_antisymm hdx_le (le_of_not_gt fun hlt ↦ ?_)
      have hlt' : (delSG G ∅).edist ⟨w₀, hw₀'⟩ x + 1 < ((m + 1 : ℕ) : ℕ∞) := by
        have h1 : (delSG G ∅).edist ⟨w₀, hw₀'⟩ x + 1 ≤ (m : ℕ∞) := Order.add_one_le_of_lt hlt
        exact h1.trans_lt (by exact_mod_cast Nat.lt_succ_self m)
      have hbad := (((delSG G ∅).edist_triangle (v := x)).trans
        (add_le_add le_rfl hstep)).trans_lt hlt'
      rw [hdy_eq] at hbad
      exact lt_irrefl _ hbad
    have hreach_yz : H.Reachable y.1 z := by
      suffices hs : ∀ {a b : DelV G ∅} (r : (delSG G ∅).Walk a b),
          (∀ u ∈ r.support, ((m + 1 : ℕ) : ℕ∞) ≤ (delSG G ∅).edist ⟨w₀, hw₀'⟩ u) →
          H.Reachable a.1 b.1 from hs q₃ hq3_ge
      intro a b r; induction r with
      | @nil u =>
        have huH : u.1 ∈ V(H) :=
          (@mem_delVerts G (metricSphereEdges G w₀ (m + 1)) u.1).mpr
            ((@mem_delVerts G ∅ u.1).mp u.2)
        exact fun _ ↦ Graph.Reachable.refl huH
      | @cons a w b hadj' r' ih =>
        intro hsupp
        have ha_ge := hsupp a (by simp)
        have hw_ge := hsupp w (by simp)
        have hnot : s(a.1, w.1) ∉ metricSphereEdges G w₀ (m + 1) := by
          intro hmem
          obtain ⟨_, _, v, hv, _, heq⟩ := mem_metricSphereEdges_succ_iff.mp hmem
          obtain ⟨_, _, hvw⟩ := hv
          rcases Sym2.eq_iff.mp heq with ⟨_, hwv⟩ | ⟨hav, _⟩
          · subst hwv
            rw [hvw] at hw_ge
            exact absurd (by exact_mod_cast hw_ge : m + 1 ≤ m) (by omega)
          · subst hav
            rw [hvw] at ha_ge
            exact absurd (by exact_mod_cast ha_ge : m + 1 ≤ m) (by omega)
        exact ((Graph.deleteEdges_isLink ..).mpr ⟨G.toGraph_isLink.mpr
          ⟨(@mem_delVerts G ∅ a.1).mp a.2, (@mem_delVerts G ∅ w.1).mp w.2,
           (delSG_adj.mp hadj').1, rfl⟩,
          hnot⟩).reachable.trans (ih fun u hu ↦ hsupp u (by simp [hu]))
    have hyC : y.1 ∈ V(C.1) := C.2.isClosedSubgraph.mem_vertexSet_of_reachable hzC hreach_yz.symm
    have he_mem : s(y.1, x.1) ∈ metricSphereEdges G w₀ (m + 1) :=
      mem_metricSphereEdges_succ_iff.mpr
        ⟨y.1, ⟨hw₀', y.2, hdy_eq⟩, x.1, ⟨hw₀', x.2, hdx_eq⟩, (delSG_adj.mp hadj).1.symm, rfl⟩
    refine ⟨s(y.1, x.1), he_mem, y.1, hyC, ?_⟩
    exact (G.toGraph_isLink.mpr ⟨(@mem_delVerts G ∅ y.1).mp y.2, (@mem_delVerts G ∅ x.1).mp x.2,
      (delSG_adj.mp hadj).1.symm, rfl⟩).inc_left

/-- Distinct non-root connected components of `G \ E_{m+1}` have pairwise disjoint
`sphereComponentEdges`. -/
theorem sphereComponentEdges_pairwise_disjoint {G : SubNatSimpleGraph} {w₀ m : ℕ}
    (hw₀ : w₀ ∈ V(G.toGraph)) :
    Set.Pairwise
      {C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).ConnectedComponent |
        C ≠ (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).connectedComponentOf w₀
          ((@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀))}
      (onFun Disjoint (sphereComponentEdges G w₀ (m + 1))) := by
  intro C₁ hC₁ C₂ hC₂ hne
  refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
  obtain ⟨heE, v₁, hv₁C, hinc₁⟩ := mem_sphereComponentEdges_iff.mp he₁
  obtain ⟨_, v₂, hv₂C, hinc₂⟩ := mem_sphereComponentEdges_iff.mp he₂
  obtain ⟨u, hu, w, hw, hadj, rfl⟩ := mem_metricSphereEdges_succ_iff.mp heE
  have hlink : G.toGraph.IsLink s(u, w) u w := G.toGraph_isLink.mpr
    ⟨G.vertexSet_toGraph ▸ metricSphereVerts_subset_verts G w₀ (m + 1) hu,
     G.vertexSet_toGraph ▸ metricSphereVerts_subset_verts G w₀ m hw, hadj, rfl⟩
  have hw0 : w ∈ V(((G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).connectedComponentOf w₀
      ((@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀))).1) := by
    rw [vertexSet_rootComponent_eq_openBall hw₀]
    exact mem_openBallVerts_of_mem_sphere_pred hw
  have hv₁_eq : v₁ = u := by
    rcases hinc₁.eq_or_eq_of_isLink hlink with rfl | rfl
    · rfl
    · exact False.elim (hC₁ (Graph.ConnectedComponent.eq_of_mem_of_mem hv₁C hw0))
  have hv₂_eq : v₂ = u := by
    rcases hinc₂.eq_or_eq_of_isLink hlink with rfl | rfl
    · rfl
    · exact False.elim (hC₂ (Graph.ConnectedComponent.eq_of_mem_of_mem hv₂C hw0))
  subst hv₁_eq hv₂_eq
  exact Graph.ConnectedComponent.eq_of_mem_of_mem hv₁C hv₂C

private lemma deleteEdges_le_of_subset {G : SubNatSimpleGraph} {F₁ F₂ : Set (Sym2 ℕ)}
    (h : F₁ ⊆ F₂) : G.toGraph.deleteEdges F₂ ≤ G.toGraph.deleteEdges F₁ :=
  ⟨fun _ hx ↦ (@mem_delVerts G F₁ _).mpr ((@mem_delVerts G F₂ _).mp hx),
   fun _ _ _ hl ↦ (Graph.deleteEdges_isLink ..).mpr
     ⟨((Graph.deleteEdges_isLink ..).mp hl).1,
       fun h1 ↦ ((Graph.deleteEdges_isLink ..).mp hl).2 (h h1)⟩⟩

private lemma connected_isClosedSubgraph_isConnectedComponentOf {H K : Graph ℕ (Sym2 ℕ)}
    (hconn : H.Connected) (hclosed : H ≤c K) : H.IsConnectedComponentOf K :=
  Graph.isConnectedComponentOf_iff.mpr ⟨hclosed, hconn.nonempty, fun _ hL hLne hLH ↦
    hconn.ext_of_isClosedSubgraph (hL.anti_right hLH hclosed.le) hLne⟩

private lemma reachable_mono_subgraph {H₁ H₂ : Graph ℕ (Sym2 ℕ)} (h : H₁ ≤ H₂) {u v : ℕ}
    (hr : H₁.Reachable u v) : H₂.Reachable u v := by
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  clear hr
  induction p with
  | nil => exact Graph.Reachable.refl (h.vertexSet_mono ‹_›)
  | @cons a z b e hl _ ih => exact (h.isLink_mono hl).reachable.trans (ih hl.right_mem)

private lemma sphereComponent_ne_rootComponent_of_inf {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) {w₀ m : ℕ}
    (hw₀ : w₀ ∈ V(G.toGraph)) (C : InfCompSet G (metricSphereEdges G w₀ (m + 1))) :
    C.1 ≠ (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).connectedComponentOf w₀
      ((@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)) := by
  intro heq
  have hfinV : V(C.1.1).Finite := by
    rw [heq, vertexSet_rootComponent_eq_openBall hw₀]
    exact finite_openBallVerts hloc w₀ (m + 1)
  have hlocC : ∀ v ∈ V(C.1.1), (C.1.1.incidenceSet v).Finite := fun v hv ↦
    (hloc v ((C.1.2.le.trans Graph.deleteEdges_le).vertexSet_mono hv)).subset fun _ he ↦
      (G.toGraph.mem_incidenceSet v _).mpr
        (((C.1.1.mem_incidenceSet v _).mp he).mono (C.1.2.le.trans Graph.deleteEdges_le))
  exact hfinV.not_infinite
    ((C.1.2.connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite hlocC).mp C.2)

private lemma sphereComponent_isClosedSubgraph_deleteEdges_of_subset {G : SubNatSimpleGraph}
    {w₀ r : ℕ} {E : Set (Sym2 ℕ)} (hE : E ⊆ metricSphereEdges G w₀ r)
    {C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ r)).ConnectedComponent}
    (hsub : sphereComponentEdges G w₀ r C ⊆ E) :
    C.1 ≤c G.toGraph.deleteEdges E := by
  have hle : C.1 ≤ G.toGraph.deleteEdges E := C.2.le.trans (deleteEdges_le_of_subset hE)
  refine Graph.IsClosedSubgraph.mk' hle fun e x hinc hx ↦ ?_
  obtain ⟨hincG, heE⟩ := (Graph.deleteEdges_inc ..).mp hinc
  have he_not_Er : e ∉ metricSphereEdges G w₀ r := fun her ↦
    heE (hsub (mem_sphereComponentEdges_iff.mpr ⟨her, x, hx, hincG⟩))
  exact C.2.isClosedSubgraph.closed ((Graph.deleteEdges_inc ..).mpr ⟨hincG, he_not_Er⟩) hx

private lemma sphereComponent_subset_rootComponent_of_not_subset {G : SubNatSimpleGraph}
    {w₀ m : ℕ} (hw₀ : w₀ ∈ V(G.toGraph)) {E : Set (Sym2 ℕ)} (hE : E ⊆ metricSphereEdges G w₀ (m +
      1))
    {C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).ConnectedComponent}
    (hneC : C ≠ (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).connectedComponentOf w₀
      ((@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)))
    (hnot : ¬ sphereComponentEdges G w₀ (m + 1) C ⊆ E) :
    V(C.1) ⊆ V(((G.toGraph.deleteEdges E).connectedComponentOf w₀
      ((@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀))).1) := by
  let H := G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))
  let H' := G.toGraph.deleteEdges E
  have hw₀H : w₀ ∈ V(H) := (@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)
  have hw₀H' : w₀ ∈ V(H') := (@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)
  obtain ⟨e, heC, heE⟩ := Set.not_subset.mp hnot
  obtain ⟨heEr, x, hxC, hinc⟩ := mem_sphereComponentEdges_iff.mp heC
  obtain ⟨u, hu, w, hw, hadj, rfl⟩ := mem_metricSphereEdges_succ_iff.mp heEr
  have hlink : G.toGraph.IsLink s(u, w) u w := G.toGraph_isLink.mpr
    ⟨G.vertexSet_toGraph ▸ metricSphereVerts_subset_verts G w₀ (m + 1) hu,
     G.vertexSet_toGraph ▸ metricSphereVerts_subset_verts G w₀ m hw, hadj, rfl⟩
  have hw0 : w ∈ V((H.connectedComponentOf w₀ hw₀H).1) := by
    rw [vertexSet_rootComponent_eq_openBall hw₀]
    exact mem_openBallVerts_of_mem_sphere_pred hw
  have hx_eq : x = u := by
    rcases hinc.eq_or_eq_of_isLink hlink with rfl | rfl
    · rfl
    · exact False.elim (hneC (Graph.ConnectedComponent.eq_of_mem_of_mem hxC hw0))
  subst hx_eq
  have hlink' : H'.IsLink s(x, w) x w := (Graph.deleteEdges_isLink ..).mpr ⟨hlink, heE⟩
  have hreach_w0_w : H'.Reachable w₀ w :=
    reachable_mono_subgraph
      ((H.connectedComponentOf w₀ hw₀H).2.le.trans (deleteEdges_le_of_subset hE))
      ((H.connectedComponentOf w₀ hw₀H).2.connected.reachable
        (H.mem_vertexSet_connectedComponentOf_self hw₀H) hw0)
  intro y hyC
  have hreach_x_y : H'.Reachable x y :=
    reachable_mono_subgraph (C.2.le.trans (deleteEdges_le_of_subset hE))
      (C.2.connected.reachable hxC hyC)
  exact (H'.mem_vertexSet_connectedComponentOf_iff hw₀H').mpr
    ((hreach_w0_w.trans hlink'.symm.reachable).trans hreach_x_y)

private theorem comp_subset_metricSphereEdges_eq {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {w₀ m : ℕ} (hw₀ : w₀ ∈ V(G.toGraph))
    {E : Set (Sym2 ℕ)} (hE : E ⊆ metricSphereEdges G w₀ (m + 1)) :
    G.comp E = min (G.comp (metricSphereEdges G w₀ (m + 1)))
      (Nat.card {C : InfCompSet G (metricSphereEdges G w₀ (m + 1)) //
        sphereComponentEdges G w₀ (m + 1) C.1 ⊆ E} + 1) := by
  classical
  let Er := metricSphereEdges G w₀ (m + 1)
  have hEr_fin : Er.Finite := finite_metricSphereEdges hloc w₀ (m + 1)
  have hE_fin : E.Finite := hEr_fin.subset hE
  let H := G.toGraph.deleteEdges Er
  let H' := G.toGraph.deleteEdges E
  let I := InfCompSet G Er
  let S := {C : I // sphereComponentEdges G w₀ (m + 1) C.1 ⊆ E}
  have _ : Finite H.ConnectedComponent := hconn.finite_connectedComponent_deleteEdges hEr_fin
  have _ : Finite H'.ConnectedComponent := hconn.finite_connectedComponent_deleteEdges hE_fin
  have hcomp_Er : G.comp Er = Nat.card I := by
    rw [SubNatSimpleGraph.comp_def, Graph.compCountNat_def, Graph.infCompCount_def,
      ENat.card_eq_coe_natCard, ENat.toNat_natCast]
  have hcomp_E : G.comp E = Nat.card (InfCompSet G E) := by
    rw [SubNatSimpleGraph.comp_def, Graph.compCountNat_def, Graph.infCompCount_def,
      ENat.card_eq_coe_natCard, ENat.toNat_natCast]
  have hle_Er : G.comp E ≤ G.comp Er := by
    have hm := G.toGraph.infCompCount_mono hE hEr_fin
    rw [SubNatSimpleGraph.comp_def, SubNatSimpleGraph.comp_def]
    rw [← hconn.cast_compCountNat_eq hE_fin, ← hconn.cast_compCountNat_eq hEr_fin] at hm
    exact_mod_cast hm
  by_cases hall : ∀ C : I, sphereComponentEdges G w₀ (m + 1) C.1 ⊆ E
  · have hS_eq : Nat.card S = Nat.card I := by
      let f : S ≃ I := ⟨Subtype.val, fun C ↦ ⟨C, hall C⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      exact Nat.card_congr f
    have hinj : Function.Injective (fun C : I ↦
        (⟨⟨C.1.1, connected_isClosedSubgraph_isConnectedComponentOf C.1.2.connected
          (sphereComponent_isClosedSubgraph_deleteEdges_of_subset hE (hall C))⟩,
          C.2⟩ : InfCompSet G E)) := by
      intro C₁ C₂ heq
      obtain ⟨x, hx⟩ := C₁.1.2.nonempty
      have hx' : x ∈ V(C₂.1.1) := by
        have h1 := congrArg (fun D : InfCompSet G E ↦ x ∈ V(D.1.1)) heq
        exact h1.mp hx
      exact Subtype.ext (Graph.ConnectedComponent.eq_of_mem_of_mem hx hx')
    have hge_Er : Nat.card I ≤ Nat.card (InfCompSet G E) := by
      let _ := Fintype.ofFinite I; let _ := Fintype.ofFinite (InfCompSet G E)
      simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective _ hinj
    rw [hcomp_E, hcomp_Er] at hle_Er ⊢
    change Nat.card (InfCompSet G E) = min (Nat.card I) (Nat.card S + 1)
    omega
  · push Not at hall
    obtain ⟨C₀', hC₀'_not⟩ := hall
    have hw₀H : w₀ ∈ V(H) := (@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)
    have hw₀H' : w₀ ∈ V(H') := (@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)
    let D₀ : H'.ConnectedComponent := H'.connectedComponentOf w₀ hw₀H'
    have hC₀'_sub : V(C₀'.1.1) ⊆ V(D₀.1) :=
      sphereComponent_subset_rootComponent_of_not_subset hw₀ hE
        (sphereComponent_ne_rootComponent_of_inf hloc hw₀ C₀') hC₀'_not
    have hD₀_inf : E(D₀.1).Infinite := by
      have hlocC₀ : ∀ v ∈ V(C₀'.1.1), (C₀'.1.1.incidenceSet v).Finite := fun v hv ↦
        (hloc v ((C₀'.1.2.le.trans Graph.deleteEdges_le).vertexSet_mono hv)).subset fun _ he ↦
          (G.toGraph.mem_incidenceSet v _).mpr
            (((C₀'.1.1.mem_incidenceSet v _).mp he).mono (C₀'.1.2.le.trans Graph.deleteEdges_le))
      have hlocD₀ : ∀ v ∈ V(D₀.1), (D₀.1.incidenceSet v).Finite := fun v hv ↦
        (hloc v ((D₀.2.le.trans Graph.deleteEdges_le).vertexSet_mono hv)).subset fun _ he ↦
          (G.toGraph.mem_incidenceSet v _).mpr
            (((D₀.1.mem_incidenceSet v _).mp he).mono (D₀.2.le.trans Graph.deleteEdges_le))
      have hVinf : V(C₀'.1.1).Infinite :=
        (C₀'.1.2.connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite hlocC₀).mp C₀'.2
      exact (D₀.2.connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite hlocD₀).mpr
        (hVinf.mono hC₀'_sub)
    let toFun : Option S → InfCompSet G E
      | none => ⟨D₀, hD₀_inf⟩
      | some C => ⟨⟨C.1.1.1, connected_isClosedSubgraph_isConnectedComponentOf
          C.1.1.2.connected (sphereComponent_isClosedSubgraph_deleteEdges_of_subset hE C.2)⟩,
          C.1.2⟩
    have hinj : Function.Injective toFun := by
      intro a b hab
      rcases a with _ | ⟨C₁, hsub₁⟩ <;> rcases b with _ | ⟨C₂, hsub₂⟩
      · rfl
      · exfalso
        have hw₀_in : w₀ ∈ V(C₂.1.1) := by
          have h1 := congrArg (fun D : InfCompSet G E ↦ w₀ ∈ V(D.1.1)) hab
          exact h1.mp (H'.mem_vertexSet_connectedComponentOf_self hw₀H')
        have hw₀_root : w₀ ∈ V((H.connectedComponentOf w₀ hw₀H).1) :=
          H.mem_vertexSet_connectedComponentOf_self hw₀H
        exact sphereComponent_ne_rootComponent_of_inf hloc hw₀ C₂
          (Graph.ConnectedComponent.eq_of_mem_of_mem hw₀_in hw₀_root)
      · exfalso
        have hw₀_in : w₀ ∈ V(C₁.1.1) := by
          have h1 := congrArg (fun D : InfCompSet G E ↦ w₀ ∈ V(D.1.1)) hab
          exact h1.mpr (H'.mem_vertexSet_connectedComponentOf_self hw₀H')
        have hw₀_root : w₀ ∈ V((H.connectedComponentOf w₀ hw₀H).1) :=
          H.mem_vertexSet_connectedComponentOf_self hw₀H
        exact sphereComponent_ne_rootComponent_of_inf hloc hw₀ C₁
          (Graph.ConnectedComponent.eq_of_mem_of_mem hw₀_in hw₀_root)
      · obtain ⟨x, hx⟩ := C₁.1.2.nonempty
        have hx' : x ∈ V(C₂.1.1) := by
          have h1 := congrArg (fun D : InfCompSet G E ↦ x ∈ V(D.1.1)) hab
          exact h1.mp hx
        exact congrArg some (Subtype.ext (Subtype.ext
          (Graph.ConnectedComponent.eq_of_mem_of_mem hx hx')))
    have hsurj : Function.Surjective toFun := by
      intro ⟨D, hDinf⟩
      have hlocD : ∀ v ∈ V(D.1), (D.1.incidenceSet v).Finite := fun v hv ↦
        (hloc v ((D.2.le.trans Graph.deleteEdges_le).vertexSet_mono hv)).subset fun _ he ↦
          (G.toGraph.mem_incidenceSet v _).mpr
            (((D.1.mem_incidenceSet v _).mp he).mono (D.2.le.trans Graph.deleteEdges_le))
      have hDVinf : V(D.1).Infinite :=
        (D.2.connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite hlocD).mp hDinf
      let FComps := {C : H.ConnectedComponent | E(C.1).Finite}
      have hFVerts_fin : (⋃ C ∈ FComps, V(C.1)).Finite := by
        refine (Set.toFinite FComps).biUnion fun C hC ↦ ?_
        have hlocC : ∀ v ∈ V(C.1), (C.1.incidenceSet v).Finite := fun v hv ↦
          (hloc v ((C.2.le.trans Graph.deleteEdges_le).vertexSet_mono hv)).subset fun _ he ↦
            (G.toGraph.mem_incidenceSet v _).mpr
              (((C.1.mem_incidenceSet v _).mp he).mono (C.2.le.trans Graph.deleteEdges_le))
        by_contra hVinf
        have hEinf : E(C.1).Infinite :=
          (C.2.connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite hlocC).mpr hVinf
        exact hEinf hC
      obtain ⟨y, hyD, hy_notF⟩ := (hDVinf.sdiff hFVerts_fin).nonempty
      have hyV : y ∈ V(G.toGraph) := (D.2.le.trans Graph.deleteEdges_le).vertexSet_mono hyD
      have hyH : y ∈ V(H) := (@mem_delVerts G _ y).mpr (G.vertexSet_toGraph ▸ hyV)
      let C := H.connectedComponentOf y hyH
      have hCinf : E(C.1).Infinite := fun hCfin ↦
        hy_notF (Set.mem_biUnion (s :=
          FComps) hCfin (H.mem_vertexSet_connectedComponentOf_self hyH))
      by_cases hsub : sphereComponentEdges G w₀ (m + 1) C ⊆ E
      · refine ⟨some ⟨⟨C, hCinf⟩, hsub⟩, Subtype.ext ?_⟩
        change (⟨C.1, _⟩ : H'.ConnectedComponent) = D
        exact Graph.ConnectedComponent.eq_of_mem_of_mem
          (H.mem_vertexSet_connectedComponentOf_self hyH) hyD
      · refine ⟨none, Subtype.ext ?_⟩
        change D₀ = D
        have hyD₀ : y ∈ V(D₀.1) := sphereComponent_subset_rootComponent_of_not_subset hw₀ hE
          (sphereComponent_ne_rootComponent_of_inf hloc hw₀ ⟨C, hCinf⟩) hsub
          (H.mem_vertexSet_connectedComponentOf_self hyH)
        exact Graph.ConnectedComponent.eq_of_mem_of_mem hyD₀ hyD
    have hcard_opt : Nat.card (InfCompSet G E) = Nat.card S + 1 := by
      rw [← Nat.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩)]
      let _ := Fintype.ofFinite S
      simp [Nat.card_eq_fintype_card]
    have hS_lt : Nat.card S < Nat.card I := by
      let _ := Fintype.ofFinite I; let _ := Fintype.ofFinite S
      simp only [Nat.card_eq_fintype_card]
      rw [← Finset.card_univ, ← Finset.card_univ,
        ← Finset.card_image_of_injective Finset.univ Subtype.val_injective]
      refine Finset.card_lt_card ⟨Finset.image_subset_iff.mpr fun _ _ ↦ Finset.mem_univ _, ?_⟩
      intro hsub
      have hmem : C₀' ∈ Finset.univ.image (Subtype.val : S → I) := hsub (Finset.mem_univ C₀')
      obtain ⟨⟨C, hsubC⟩, _, heq⟩ := Finset.mem_image.mp hmem
      exact hC₀'_not (heq ▸ hsubC)
    rw [hcomp_E, hcomp_Er, hcard_opt]
    change Nat.card S + 1 = min (Nat.card I) (Nat.card S + 1)
    omega

private lemma comp_empty_eq_one_of_connected {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hEinf : E(G.toGraph).Infinite) :
    G.comp ∅ = 1 := by
  have h1 := hconn.one_le_infCompCount hEinf Set.finite_empty
  have h2 : G.toGraph.infCompCount ∅ ≤ 1 := by
    simpa using infCompCount_le_card_add_one hconn Set.finite_empty
  rw [SubNatSimpleGraph.comp_def, Graph.compCountNat_def, le_antisymm h2 h1]
  rfl

/-- **Lemma 3.15(1)** (`\label{minimal-for-inclusion-sets}`, `main.tex` L576): if
$E_r \in \mathbf{Sepmax}(G)$, then $E \subseteq E_r$ is minimal for inclusion within
$\mathbf{Sepmax}(G)$ if and only if either $\mathbf{Ends}(G) = 1$ and $E = \emptyset$, or
$2 \le \mathbf{Ends}(G)$ and there is an infinite connected component $C$ of $G \smallsetminus E_r$
such that $E$ consists of all edges in $E_r$ incident to a vertex in some infinite connected
component of $G \smallsetminus E_r$ different from $C$. -/
theorem lemma_3_15_part1 {G : SubNatSimpleGraph} (hinf : V(G.toGraph).Infinite)
    (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (hends : G.ends < ⊤) {w₀ r : ℕ} (hw₀ : w₀ ∈ V(G.toGraph))
    (hr : metricSphereEdges G w₀ r ∈ G.sepmax)
    {E : Set (Sym2 ℕ)} (hE : E ⊆ metricSphereEdges G w₀ r) :
    Minimal (· ∈ G.sepmax) E ↔
      (G.ends = 1 ∧ E = ∅) ∨
      (2 ≤ G.ends ∧
        ∃ C : {C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ r)).ConnectedComponent //
          E(C.1).Infinite},
          E = {e ∈ metricSphereEdges G w₀ r |
            ∃ D : {D : (G.toGraph.deleteEdges (metricSphereEdges G w₀ r)).ConnectedComponent //
              E(D.1).Infinite},
              D ≠ C ∧ ∃ v ∈ V(D.1.1), G.toGraph.Inc e v}) := by
  classical
  have hEinf : E(G.toGraph).Infinite := hconn.infinite_edgeSet_of_infinite_vertexSet hinf
  have h1_le : 1 ≤ G.ends := G.ends_def ▸ hconn.one_le_edgeEndCount hEinf
  let k : ℕ := G.ends.toNat
  have hk : (k : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
  have hk1 : 1 ≤ k := by rw [← hk] at h1_le; exact_mod_cast h1_le
  have hr_props := Graph.mem_sepmaxSet_iff.mp (G.sepmax_def ▸ hr)
  have hEr_comp : G.comp (metricSphereEdges G w₀ r) = k := by
    rw [SubNatSimpleGraph.comp_def, Graph.compCountNat_def, hr_props.2.2, ← G.ends_def, ← hk,
      ENat.toNat_natCast]
  rcases Nat.eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
  · have h1 : G.ends = 1 := by rw [← hk, ← hk_eq1]; rfl
    have hemp_mem : (∅ : Set (Sym2 ℕ)) ∈ G.sepmax :=
      (Connected.sepmax_eq_of_ends_eq_one hconn h1).2
    simp only [h1, true_and, Nat.not_ofNat_le_one, false_and, or_false]
    refine ⟨fun hmin ↦ Set.eq_empty_of_subset (hmin.le_of_le hemp_mem (Set.empty_subset _)) rfl, ?_⟩
    rintro rfl
    exact ⟨hemp_mem, fun _ _ _ ↦ Set.empty_subset _⟩
  · have hk2 : 2 ≤ k := hk_gt1
    have h2 : 2 ≤ G.ends := by rw [← hk]; exact_mod_cast hk2
    have hne1 : G.ends ≠ 1 := by rw [← hk]; exact_mod_cast (by omega : k ≠ 1)
    simp only [hne1, false_and, h2, true_and, false_or]
    cases r with
    | zero =>
      rw [metricSphereEdges_zero, comp_empty_eq_one_of_connected hconn hEinf] at hEr_comp
      omega
    | succ m =>
      let Er := metricSphereEdges G w₀ (m + 1)
      let I := InfCompSet G Er
      have hEr_fin : Er.Finite := finite_metricSphereEdges hloc w₀ (m + 1)
      have _ : Finite (G.toGraph.deleteEdges Er).ConnectedComponent :=
        hconn.finite_connectedComponent_deleteEdges hEr_fin
      let _ := Fintype.ofFinite I
      have hcardI : Fintype.card I = k := by
        rw [← Nat.card_eq_fintype_card, ← hEr_comp, SubNatSimpleGraph.comp_def,
          Graph.compCountNat_def, Graph.infCompCount_def, ENat.card_eq_coe_natCard,
          ENat.toNat_natCast]
      have hnon : ∀ C : I, (sphereComponentEdges G w₀ (m + 1) C.1).Nonempty := fun C ↦
        sphereComponentEdges_nonempty hconn hw₀
          (sphereComponent_ne_rootComponent_of_inf hloc hw₀ C)
      have hdisj : Pairwise (onFun Disjoint fun C : I ↦ sphereComponentEdges G w₀ (m + 1) C.1) :=
        fun C₁ C₂ hne ↦ sphereComponentEdges_pairwise_disjoint hw₀
          (sphereComponent_ne_rootComponent_of_inf hloc hw₀ C₁)
          (sphereComponent_ne_rootComponent_of_inf hloc hw₀ C₂)
          (fun h ↦ hne (Subtype.ext h))
      let S (F : Set (Sym2 ℕ)) : Finset I :=
        Finset.univ.filter fun C : I ↦ sphereComponentEdges G w₀ (m + 1) C.1 ⊆ F
      have hcardS_eq : ∀ F, Nat.card {C : I // sphereComponentEdges G w₀ (m + 1) C.1 ⊆ F} =
          (S F).card := fun F ↦ by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_subtype _
      have hmem_sepmax_iff : ∀ {F : Set (Sym2 ℕ)}, F ⊆ Er →
          (F ∈ G.sepmax ↔ k - 1 ≤ (S F).card) := fun {F} hF ↦ by
        rw [SubNatSimpleGraph.sepmax_def, Graph.mem_sepmaxSet_iff, ← hconn.cast_compCountNat_eq
          (hEr_fin.subset hF), ← G.comp_def F, ← G.ends_def, ← hk, Nat.cast_inj,
          comp_subset_metricSphereEdges_eq hconn hloc hw₀ hF, hEr_comp, hcardS_eq F]
        refine ⟨fun ⟨_, _, hmin⟩ ↦ by omega, fun hge ↦
          ⟨hF.trans (metricSphereEdges_subset_edgeSet G w₀ (m + 1)), hEr_fin.subset hF, by omega⟩⟩
      constructor
      · intro hmin
        have hge := (hmem_sepmax_iff hE).mp hmin.prop
        have hlt_k : (S E).card < k := by
          by_contra hge_k
          have hall : ∀ C : I, C ∈ S E := by
            have hle_univ := Finset.card_le_univ (S E)
            have hfull : S E = Finset.univ := Finset.eq_univ_of_card (S E) (by omega)
            intro C; rw [hfull]; exact Finset.mem_univ C
          obtain ⟨C₀⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
          let E' := E \ sphereComponentEdges G w₀ (m + 1) C₀.1
          have hE'_sub : E' ⊆ Er := Set.sdiff_subset.trans hE
          have hSE' : ∀ D : I, D ≠ C₀ → D ∈ S E' := fun D hne ↦ by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ D, fun e heD ↦ ⟨(Finset.mem_filter.mp (hall D)).2 heD, ?_⟩⟩
            exact Set.disjoint_left.mp (hdisj hne) heD
          have hcardE' : k - 1 ≤ (S E').card := by
            have hsub_erase : Finset.univ.erase C₀ ⊆ S E' := fun D hD ↦
              hSE' D (Finset.ne_of_mem_erase hD)
            have hce := Finset.card_le_card hsub_erase
            rw [Finset.card_erase_of_mem (Finset.mem_univ C₀), Finset.card_univ, hcardI] at hce
            exact hce
          have hE'_mem : E' ∈ G.sepmax := (hmem_sepmax_iff hE'_sub).mpr hcardE'
          have hsub_back : E ⊆ E' := hmin.le_of_le hE'_mem Set.sdiff_subset
          obtain ⟨e₀, he₀⟩ := hnon C₀
          exact (hsub_back ((Finset.mem_filter.mp (hall C₀)).2 he₀)).2 he₀
        have hcard_eq : (S E).card = k - 1 := by omega
        have hcompl_card : (Finset.univ \ S E).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardI]
          omega
        obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp hcompl_card
        have hSE_eq : ∀ D : I, D ∈ S E ↔ D ≠ C₀ := fun D ↦ by
          have hm : D ∈ Finset.univ \ S E ↔ D = C₀ := by rw [hC₀, Finset.mem_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hm
          tauto
        let E' : Set (Sym2 ℕ) := {e ∈ Er | ∃ D : I, D ≠ C₀ ∧ ∃ v ∈ V(D.1.1), G.toGraph.Inc e v}
        have hE'_sub_E : E' ⊆ E := by
          rintro e ⟨heEr, D, hneD, v, hvD, hinc⟩
          exact (Finset.mem_filter.mp ((hSE_eq D).mpr hneD)).2
            (mem_sphereComponentEdges_iff.mpr ⟨heEr, v, hvD, hinc⟩)
        have hSE'_ge : k - 1 ≤ (S E').card := by
          have hsub : Finset.univ.erase C₀ ⊆ S E' := by
            intro D hD
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ D, fun e heD ↦ ?_⟩
            obtain ⟨heEr, v, hvD, hinc⟩ := mem_sphereComponentEdges_iff.mp heD
            exact ⟨heEr, D, Finset.ne_of_mem_erase hD, v, hvD, hinc⟩
          have hce := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ C₀), Finset.card_univ, hcardI] at hce
          exact hce
        have hE'_mem : E' ∈ G.sepmax :=
          (hmem_sepmax_iff fun _ (h : _ ∈ E') ↦ (show _ ∈ {e ∈ Er | _} from h).1).mpr hSE'_ge
        refine ⟨C₀, Set.Subset.antisymm (hmin.le_of_le hE'_mem hE'_sub_E) hE'_sub_E⟩
      · rintro ⟨C₀, hE_eq⟩
        have hSE_iff : ∀ D : I, D ∈ S E ↔ D ≠ C₀ := by
          intro D
          rw [Finset.mem_filter]
          refine ⟨fun ⟨_, hsub⟩ heq ↦ ?_, fun hne ↦ ⟨Finset.mem_univ D, fun e heD ↦ ?_⟩⟩
          · subst heq
            obtain ⟨e₀, he₀⟩ := hnon D
            have he₀' : e₀ ∈ {e ∈ Er | ∃ D' : I, D' ≠ D ∧ ∃ v ∈ V(D'.1.1), G.toGraph.Inc e v} :=
              hE_eq ▸ hsub he₀
            obtain ⟨_, D', hne', v, hvD', hinc'⟩ := he₀'
            exact Set.disjoint_left.mp (hdisj hne')
              (mem_sphereComponentEdges_iff.mpr ⟨he₀.1, v, hvD', hinc'⟩) he₀
          · rw [hE_eq]
            obtain ⟨heEr, v, hvD, hinc⟩ := mem_sphereComponentEdges_iff.mp heD
            exact ⟨heEr, D, hne, v, hvD, hinc⟩
        have hSE_eq : S E = Finset.univ.erase C₀ := by
          ext D; simp [hSE_iff D]
        have hcardE : (S E).card = k - 1 := by
          rw [hSE_eq, Finset.card_erase_of_mem (Finset.mem_univ C₀), Finset.card_univ, hcardI]
        refine ⟨(hmem_sepmax_iff hE).mpr (by omega), fun F hF hFE ↦ ?_⟩
        have hcardF := (hmem_sepmax_iff (hFE.trans hE)).mp hF
        have hsub_S : S F ⊆ S E := fun D hD ↦ by
          rw [Finset.mem_filter] at hD ⊢
          exact ⟨Finset.mem_univ D, hD.2.trans hFE⟩
        have hS_eq : S F = S E := Finset.eq_of_subset_of_card_le hsub_S (by omega)
        rw [hE_eq]
        rintro e ⟨heEr, D, hneD, v, hvD, hinc⟩
        have hD_in : D ∈ S F := hS_eq ▸ (hSE_iff D).mpr hneD
        exact (Finset.mem_filter.mp hD_in).2
          (mem_sphereComponentEdges_iff.mpr ⟨heEr, v, hvD, hinc⟩)

/-- **Lemma 3.15(2)** (`\label{minimal-for-inclusion-sets}`, `main.tex` L578): if
$E_r \in \mathbf{Sep}(G)$, then $E \subseteq E_r$ is minimal for inclusion within $\mathbf{Sep}(G)$
if and only if there is an infinite connected component $C$ of $G \smallsetminus E_r$ such that
$E = E_r(C)$ equals the set of all edges in $E_r$ incident to some vertex of $C$. -/
theorem lemma_3_15_part2 {G : SubNatSimpleGraph} (hinf : V(G.toGraph).Infinite)
    (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {w₀ r : ℕ} (hw₀ : w₀ ∈ V(G.toGraph))
    (hr : metricSphereEdges G w₀ r ∈ G.sep)
    {E : Set (Sym2 ℕ)} (hE : E ⊆ metricSphereEdges G w₀ r) :
    Minimal (· ∈ G.sep) E ↔
      ∃ C : {C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ r)).ConnectedComponent //
        E(C.1).Infinite},
        E = sphereComponentEdges G w₀ r C.1 := by
  classical
  have hEinf : E(G.toGraph).Infinite := hconn.infinite_edgeSet_of_infinite_vertexSet hinf
  cases r with
  | zero =>
    exfalso
    rw [metricSphereEdges_zero, SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff,
      ← hconn.cast_compCountNat_eq Set.finite_empty, ← G.comp_def ∅,
      comp_empty_eq_one_of_connected hconn hEinf] at hr
    exact absurd hr.2.2 (by decide)
  | succ m =>
    let Er := metricSphereEdges G w₀ (m + 1)
    let I := InfCompSet G Er
    have hEr_fin : Er.Finite := finite_metricSphereEdges hloc w₀ (m + 1)
    have _ : Finite (G.toGraph.deleteEdges Er).ConnectedComponent :=
      hconn.finite_connectedComponent_deleteEdges hEr_fin
    have hEr_props := Graph.mem_sepSet_iff.mp (G.sep_def ▸ hr)
    have hEr_ge2 : 2 ≤ G.comp Er := by
      have hcast := hconn.cast_compCountNat_eq hEr_fin
      rw [← G.comp_def Er] at hcast
      have hle := hEr_props.2.2
      rw [← hcast] at hle
      exact_mod_cast hle
    have hnon : ∀ C : I, (sphereComponentEdges G w₀ (m + 1) C.1).Nonempty := fun C ↦
      sphereComponentEdges_nonempty hconn hw₀
        (sphereComponent_ne_rootComponent_of_inf hloc hw₀ C)
    have hdisj : Pairwise (onFun Disjoint fun C : I ↦ sphereComponentEdges G w₀ (m + 1) C.1) :=
      fun C₁ C₂ hne ↦ sphereComponentEdges_pairwise_disjoint hw₀
        (sphereComponent_ne_rootComponent_of_inf hloc hw₀ C₁)
        (sphereComponent_ne_rootComponent_of_inf hloc hw₀ C₂)
        (fun h ↦ hne (Subtype.ext h))
    have hmem_sep_iff : ∀ {F : Set (Sym2 ℕ)}, F ⊆ Er →
        (F ∈ G.sep ↔ ∃ C : I, sphereComponentEdges G w₀ (m + 1) C.1 ⊆ F) := fun {F} hF ↦ by
      rw [SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff, ← hconn.cast_compCountNat_eq
        (hEr_fin.subset hF), ← G.comp_def F,
        comp_subset_metricSphereEdges_eq hconn hloc hw₀ hF]
      refine ⟨fun ⟨_, _, hge⟩ ↦ ?_, fun ⟨C, hsub⟩ ↦ ?_⟩
      · have hge' : 2 ≤ min (G.comp Er) (Nat.card {C : I //
            sphereComponentEdges G w₀ (m + 1) C.1 ⊆ F} + 1) := by exact_mod_cast hge
        have hpos : 0 < Nat.card {C : I // sphereComponentEdges G w₀ (m + 1) C.1 ⊆ F} := by omega
        obtain ⟨⟨C, hsub⟩⟩ := Nat.card_pos_iff.mp hpos
        exact ⟨C, hsub⟩
      · have hpos : 0 < Nat.card {C : I // sphereComponentEdges G w₀ (m + 1) C.1 ⊆ F} :=
          Nat.card_pos_iff.mpr ⟨⟨⟨C, hsub⟩⟩, Subtype.finite⟩
        refine ⟨hF.trans (metricSphereEdges_subset_edgeSet G w₀ (m + 1)), hEr_fin.subset hF, ?_⟩
        exact_mod_cast (by omega : 2 ≤ min (G.comp Er) (Nat.card {C : I //
          sphereComponentEdges G w₀ (m + 1) C.1 ⊆ F} + 1))
    constructor
    · intro hmin
      obtain ⟨C, hCE⟩ := (hmem_sep_iff hE).mp hmin.prop
      have hC_sep : sphereComponentEdges G w₀ (m + 1) C.1 ∈ G.sep :=
        (hmem_sep_iff (sphereComponentEdges_subset C.1)).mpr ⟨C, fun _ h ↦ h⟩
      exact ⟨C, Set.Subset.antisymm (hmin.le_of_le hC_sep hCE) hCE⟩
    · rintro ⟨C, rfl⟩
      refine ⟨(hmem_sep_iff hE).mpr ⟨C, fun _ h ↦ h⟩, fun F hF hFE ↦ ?_⟩
      obtain ⟨C', hC'F⟩ := (hmem_sep_iff (hFE.trans hE)).mp hF
      have heq : C' = C := by
        by_contra hne
        obtain ⟨e₀, he₀⟩ := hnon C'
        exact Set.disjoint_left.mp (hdisj hne) he₀ (hFE (hC'F he₀))
      subst heq
      exact hC'F

/-- **Lemma 3.15(3) (sharp repair for `2 ≤ G.ends`)** (`\label{minimal-for-inclusion-sets}`,
`main.tex` L579): when `2 ≤ G.ends`, $E_r \in \mathbf{Sepmax}(G)$ if and only if there exist
`k = G.ends.toNat` pairwise disjoint subsets of $E_r$ that are minimal for inclusion within
$\mathbf{Sep}(G)$. -/
theorem lemma_3_15_part3 {G : SubNatSimpleGraph} (hinf : V(G.toGraph).Infinite)
    (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (hends : G.ends < ⊤) (h2 : 2 ≤ G.ends) {w₀ : ℕ} (hw₀ : w₀ ∈ V(G.toGraph)) (r : ℕ) :
    metricSphereEdges G w₀ r ∈ G.sepmax ↔
      ∃ S : Fin G.ends.toNat → Set (Sym2 ℕ),
        Pairwise (onFun Disjoint S) ∧
        ∀ i, S i ⊆ metricSphereEdges G w₀ r ∧ Minimal (· ∈ G.sep) (S i) := by
  classical
  let k : ℕ := G.ends.toNat
  have hk : (k : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
  have hk2 : 2 ≤ k := by rw [← hk] at h2; exact_mod_cast h2
  let Er := metricSphereEdges G w₀ r
  let I := InfCompSet G Er
  have hEr_fin : Er.Finite := finite_metricSphereEdges hloc w₀ r
  have _ : Finite (G.toGraph.deleteEdges Er).ConnectedComponent :=
    hconn.finite_connectedComponent_deleteEdges hEr_fin
  let _ := Fintype.ofFinite I
  constructor
  · intro hrmax
    have hr_props := Graph.mem_sepmaxSet_iff.mp (G.sepmax_def ▸ hrmax)
    have hr_sep : Er ∈ G.sep :=
      sepmax_subset_sep_of_one_lt_ends (lt_of_lt_of_le (by decide) h2) hrmax
    have hcardI : Fintype.card I = k := by
      rw [← Nat.card_eq_fintype_card (α := I), ← ENat.toNat_natCast (Nat.card I),
        ← ENat.card_eq_coe_natCard, ← Graph.infCompCount_def, hr_props.2.2, ← G.ends_def]
    let e : Fin k ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
    refine ⟨fun i ↦ sphereComponentEdges G w₀ r (e i).1, ?_, fun i ↦ ?_⟩
    · cases r with
      | zero =>
        exfalso
        have hEinf := hconn.infinite_edgeSet_of_infinite_vertexSet hinf
        have h1 := comp_empty_eq_one_of_connected hconn hEinf
        rw [SubNatSimpleGraph.comp_def, Graph.compCountNat_def,
          ← show Er = ∅ from metricSphereEdges_zero G w₀,
          hr_props.2.2, ← G.ends_def, ← hk, ENat.toNat_natCast] at h1
        omega
      | succ m =>
        intro i j hij
        exact sphereComponentEdges_pairwise_disjoint hw₀
          (sphereComponent_ne_rootComponent_of_inf hloc hw₀ (e i))
          (sphereComponent_ne_rootComponent_of_inf hloc hw₀ (e j))
          (fun h ↦ hij (e.injective (Subtype.ext h)))
    · refine ⟨sphereComponentEdges_subset (e i).1, ?_⟩
      exact (lemma_3_15_part2 hinf hconn hloc hw₀ hr_sep
        (sphereComponentEdges_subset (e i).1)).mpr ⟨e i, rfl⟩
  · rintro ⟨S, hdisj, hS⟩
    have hi0 : 0 < k := by omega
    have hS0_sep : S ⟨0, hi0⟩ ∈ G.sep := (hS ⟨0, hi0⟩).2.prop
    have hS0_props := Graph.mem_sepSet_iff.mp (G.sep_def ▸ hS0_sep)
    have hr_sep : Er ∈ G.sep := by
      rw [SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff]
      exact ⟨metricSphereEdges_subset_edgeSet G w₀ r, hEr_fin,
        hS0_props.2.2.trans (G.toGraph.infCompCount_mono (hS ⟨0, hi0⟩).1 hEr_fin)⟩
    have hexC : ∀ i : Fin k, ∃ C : I, S i = sphereComponentEdges G w₀ r C.1 := fun i ↦
      (lemma_3_15_part2 hinf hconn hloc hw₀ hr_sep (hS i).1).mp (hS i).2
    choose f hf using hexC
    have hnon : ∀ C : I, (sphereComponentEdges G w₀ r C.1).Nonempty := by
      cases r with
      | zero =>
        exfalso
        have hEinf := hconn.infinite_edgeSet_of_infinite_vertexSet hinf
        rw [SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff,
          ← hconn.cast_compCountNat_eq hEr_fin, ← G.comp_def Er] at hr_sep
        have hle : 2 ≤ G.comp Er := by exact_mod_cast hr_sep.2.2
        have h1 : G.comp Er = 1 := by
          dsimp [Er]; rw [metricSphereEdges_zero]; exact comp_empty_eq_one_of_connected hconn hEinf
        omega
      | succ m =>
        exact fun C ↦ sphereComponentEdges_nonempty hconn hw₀
          (sphereComponent_ne_rootComponent_of_inf hloc hw₀ C)
    have hfinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      obtain ⟨e₀, he₀⟩ := hnon (f i)
      exact Set.disjoint_left.mp (hdisj hne) (hf i ▸ he₀) (hf j ▸ hij ▸ he₀)
    have hcard_le : k ≤ Fintype.card I := by
      simpa using Fintype.card_le_of_injective f hfinj
    have hle_k : (k : ℕ∞) ≤ G.toGraph.infCompCount Er := by
      rw [Graph.infCompCount_def, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card (α := I)]
      exact_mod_cast hcard_le
    have hge_k : G.toGraph.infCompCount Er ≤ (k : ℕ∞) := by
      rw [hk, G.ends_def]
      exact G.toGraph.infCompCount_le_edgeEndCount hEr_fin
    rw [SubNatSimpleGraph.sepmax_def, Graph.mem_sepmaxSet_iff]
    exact ⟨metricSphereEdges_subset_edgeSet G w₀ r, hEr_fin,
      (le_antisymm hge_k hle_k).trans (hk.trans G.ends_def)⟩

/-- Boundary case `G.ends = 1` omitted from Lemma 3.15(3) (`main.tex` L579): when `G.ends = 1`,
every sphere edge set $E_r$ belongs to `G.sepmax`, while `G.sep = ∅`. -/
theorem lemma_3_15_part3_ends_eq_one {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (h1 : G.ends = 1) (w₀ r : ℕ) :
    metricSphereEdges G w₀ r ∈ G.sepmax ∧ G.sep = ∅ := by
  refine ⟨?_, sep_eq_empty_of_ends_eq_one h1⟩
  have hset := (Connected.sepmax_eq_of_ends_eq_one hconn h1).1
  rw [hset]
  exact ⟨metricSphereEdges_subset_edgeSet G w₀ r, finite_metricSphereEdges hloc w₀ r⟩

end Lemma315Proof

/-! ### 3. Case-1 Counterexample to Unqualified Lemma 3.15(3) (`natRayGraph`) -/

section Lemma315Counterexample

/-- The one-ended infinite ray graph on `ℕ` with edges `{n, n + 1}` for all `n : ℕ`. -/
def natRayGraph : SubNatSimpleGraph where
  verts := Set.univ
  graph := {
    Adj u v := u + 1 = v ∨ v + 1 = u
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun _ h ↦ by omega⟩
  }
  mem_of_adj _ := ⟨Set.mem_univ _, Set.mem_univ _⟩

@[simp] theorem natRayGraph_verts : natRayGraph.verts = Set.univ := by rw [natRayGraph]

@[simp] theorem natRayGraph_adj {u v : ℕ} :
    natRayGraph.graph.Adj u v ↔ u + 1 = v ∨ v + 1 = u := by rw [natRayGraph]

theorem infinite_natRayGraph : V(natRayGraph.toGraph).Infinite := by
  rw [SubNatSimpleGraph.vertexSet_toGraph, natRayGraph_verts]
  exact Set.infinite_univ

theorem locFin_natRayGraph :
    ∀ v ∈ V(natRayGraph.toGraph), (natRayGraph.toGraph.incidenceSet v).Finite := by
  intro v _
  refine (Set.Finite.insert s(v, v + 1) (Set.finite_singleton s(v - 1, v))).subset ?_
  rintro e ⟨w, hw⟩
  obtain ⟨_, _, hadj, rfl⟩ := natRayGraph.toGraph_isLink.mp hw
  rcases natRayGraph_adj.mp hadj with rfl | rfl
  · exact Set.mem_insert _ _
  · simp

theorem connected_natRayGraph : natRayGraph.toGraph.Connected := by
  refine subNat_connected_of_iso
    (totalInducedIso natRayGraph_verts (SimpleGraph.Iso.refl (G := natRayGraph.graph))) ?_
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ n : ℕ, natRayGraph.graph.Reachable 0 n from (h0 u).symm.trans (h0 v)
  intro n; induction n with
  | zero => exact SimpleGraph.Reachable.refl 0
  | succ k ih => exact ih.trans (SimpleGraph.Adj.reachable (by simp))

theorem ends_natRayGraph_eq_one : natRayGraph.ends = 1 := by
  have hEinf : E(natRayGraph.toGraph).Infinite :=
    connected_natRayGraph.infinite_edgeSet_of_infinite_vertexSet infinite_natRayGraph
  have h1 : 1 ≤ natRayGraph.ends :=
    natRayGraph.ends_def ▸ connected_natRayGraph.one_le_edgeEndCount hEinf
  refine le_antisymm ?_ h1
  rw [natRayGraph.ends_def, Graph.edgeEndCount_le_iff]
  intro F _ hFfin
  let N : ℕ := (hFfin.toFinset.sup fun e ↦ (sym2NatEquiv e).1 + (sym2NatEquiv e).2) + 1
  have hnotF : ∀ n : ℕ, s(N + n, N + n + 1) ∉ F := by
    intro n hmem
    have hsup : (sym2NatEquiv s(N + n, N + n + 1)).1 +
        (sym2NatEquiv s(N + n, N + n + 1)).2 ≤ N - 1 := by
      have hle := Finset.le_sup (f := fun e ↦ (sym2NatEquiv e).1 + (sym2NatEquiv e).2)
        (hFfin.mem_toFinset.mpr hmem)
      dsimp [N]
      omega
    have hsm : sym2NatEquiv s(N + n, N + n + 1) = (N + n, 1) := by
      rw [sym2NatEquiv_mk, min_eq_left (by omega), max_eq_right (by omega), Prod.mk.injEq]
      exact ⟨rfl, by omega⟩
    rw [hsm] at hsup
    dsimp only at hsup
    omega
  let H := natRayGraph.toGraph.deleteEdges F
  have hreachN : ∀ n : ℕ, H.Reachable N (N + n) := fun n ↦ by
    induction n with
    | zero => exact Graph.Reachable.refl (by simp [H])
    | succ k ih =>
      refine ih.trans ((Graph.deleteEdges_isLink ..).mpr ⟨natRayGraph.toGraph_isLink.mpr
        ⟨by simp, by simp, natRayGraph_adj.mpr (.inl (by omega)), rfl⟩, hnotF k⟩).reachable
  have hfin : (V(H) \ V((H.connectedComponentOf N (by simp [H])).1)).Finite := by
    refine (Finset.range N).finite_toSet.subset fun v hv ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hrv : H.Reachable N v := by
      simpa [Nat.add_sub_of_le (not_lt.mp hge)] using hreachN (v - N)
    exact hv.2 ((H.mem_vertexSet_connectedComponentOf_iff (by simp [H])).mpr hrv)
  exact infCompCount_le_one_of_cofinite_component locFin_natRayGraph (by simp) hfin

/-- Literal statement of Lemma 3.15(3) from `main.tex` L579 without the `2 ≤ G.ends` guard. -/
def Lemma315Part3Literal : Prop :=
  ∀ (G : SubNatSimpleGraph),
    V(G.toGraph).Infinite →
    G.toGraph.Connected →
    (∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) →
    G.ends < ⊤ →
    ∀ w₀ ∈ V(G.toGraph), ∀ r : ℕ,
      metricSphereEdges G w₀ r ∈ G.sepmax ↔
        ∃ S : Fin G.ends.toNat → Set (Sym2 ℕ),
          Pairwise (onFun Disjoint S) ∧
          ∀ i, S i ⊆ metricSphereEdges G w₀ r ∧ Minimal (· ∈ G.sep) (S i)

/-- **Case-1 counterexample**: `Lemma315Part3Literal` fails on `natRayGraph` at `w₀ = 0, r = 1`,
where `natRayGraph.ends = 1`, `metricSphereEdges natRayGraph 0 1 ∈ natRayGraph.sepmax`, and
`natRayGraph.sep = ∅`. -/
theorem not_lemma_3_15_part3_literal : ¬ Lemma315Part3Literal := by
  intro hlit
  have h0V : (0 : ℕ) ∈ V(natRayGraph.toGraph) := by simp
  have hends_lt : natRayGraph.ends < ⊤ := by rw [ends_natRayGraph_eq_one]; exact ENat.one_lt_top
  have hiff := hlit natRayGraph infinite_natRayGraph connected_natRayGraph locFin_natRayGraph
    hends_lt 0 h0V 1
  have hmem_smax : metricSphereEdges natRayGraph 0 1 ∈ natRayGraph.sepmax :=
    (lemma_3_15_part3_ends_eq_one connected_natRayGraph locFin_natRayGraph
      ends_natRayGraph_eq_one 0 1).1
  obtain ⟨S, _, hS⟩ := hiff.mp hmem_smax
  have hk : natRayGraph.ends.toNat = 1 := by rw [ends_natRayGraph_eq_one]; rfl
  have hsep_mem : S (hk ▸ (0 : Fin 1)) ∈ natRayGraph.sep := (hS (hk ▸ (0 : Fin 1))).2.prop
  rw [sep_eq_empty_of_ends_eq_one ends_natRayGraph_eq_one] at hsep_mem
  exact hsep_mem

end Lemma315Counterexample

/-! ### 4. Propositions 3.17 and 3.18: Incomparability of $\mathbf{Ends}$ and $\mathbf{Sep}$ -/

section UniformTreeIncomparability

/-- **Proposition 3.17** (`main.tex` L600–605): there is a uniformly highly computable sequence
of trees `(G_e)_{e ∈ ℕ}` such that `e ↦ (G_e).ends` is computable (`= 2` for all `e`), while
`{(e, E) | E ∈ (G_e).sep}` is not computable. -/
theorem prop_3_17_uniform_ends_computable_sep_not :
    ∃ G : ℕ → SubNatSimpleGraph,
      IsUniformlyHighlyComputable G ∧
      (∀ e : ℕ, (G e).toGraph.IsTree) ∧
      Computable (fun e : ℕ ↦ (G e).ends.toNat) ∧
      ¬ ComputablePred (fun p : ℕ × Sym2NatFinset ↦ (p.2 : Set (Sym2 ℕ)) ∈ (G p.1).sep) := by
  refine ⟨tailTree, isUniformlyHighlyComputable_tailTree, isTree_toGraph_tailTree, ?_, ?_⟩
  · exact (Computable.const 2).of_eq fun e ↦ by rw [ends_tailTree_eq_two e]; rfl
  · intro hcomp
    have hdiag : ComputablePred (· ∈ Nat.Partrec.diagonalHaltingSet) := by
      have hnot := hcomp.not.computable_of_manyOneReducible
        ⟨fun e ↦ (e, ({tailTreeEdge} : Sym2NatFinset)),
          Computable.id.pair (Computable.const ({tailTreeEdge} : Sym2NatFinset)),
          fun _ ↦ Iff.rfl⟩
      refine hnot.of_eq fun e ↦ ?_
      change ¬ (({tailTreeEdge} : Sym2NatFinset) : Set (Sym2 ℕ)) ∈ (tailTree e).sep ↔
        e ∈ Nat.Partrec.diagonalHaltingSet
      rw [Finset.coe_singleton, tailTreeEdge_mem_sep_iff e, not_not]
    exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred hdiag

/-- **Proposition 3.18** (`main.tex` L607–612): there is a uniformly highly computable sequence
of trees `(G_e)_{e ∈ ℕ}` such that `{(e, E) | E ∈ (G_e).sep}` is uniformly computable, while
`e ↦ (G_e).ends` is not computable. -/
theorem prop_3_18_uniform_sep_computable_ends_not :
    ∃ G : ℕ → SubNatSimpleGraph,
      IsUniformlyHighlyComputable G ∧
      (∀ e : ℕ, (G e).toGraph.IsTree) ∧
      ComputablePred (fun p : ℕ × Sym2NatFinset ↦ (p.2 : Set (Sym2 ℕ)) ∈ (G p.1).sep) ∧
      ¬ Computable (fun e : ℕ ↦ (G e).ends.toNat) := by
  refine ⟨haltAttachTree, isUniformlyHighlyComputable_haltAttachTree, isTree_haltAttachTree,
    computablePred_haltAttachTree_sep, ?_⟩
  intro hcomp
  have hdiag : ComputablePred (· ∈ Nat.Partrec.diagonalHaltingSet) := by
    have hpred : ComputablePred (fun e : ℕ ↦ (haltAttachTree e).ends.toNat = 3) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 3)).computablePred.computable_of_manyOneReducible
        ⟨_, hcomp, fun _ ↦ Iff.rfl⟩
    refine hpred.of_eq fun e ↦ ?_
    rw [← ends_haltAttachTree_eq_three_iff e]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
    by_cases he : e ∈ Nat.Partrec.diagonalHaltingSet
    · exact (ends_haltAttachTree_eq_three_iff e).mpr he
    · have h2 := ends_haltAttachTree_eq_two_of_notMem he
      rw [h2] at h
      cases h
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred hdiag

end UniformTreeIncomparability

end Papers.arxiv_2409_03113
