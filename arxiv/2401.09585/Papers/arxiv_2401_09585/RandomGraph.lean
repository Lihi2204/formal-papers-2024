module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Perm
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2401_09585.Defs
import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Random 6-Regular Graph, BFS Tree, and Short-Cycle Removal (Section 3.1)

This module formalizes the graph construction and Observations 3.1–3.3 of Section 3.1 of Yu Chen
and Zihan Tan, *Lower Bounds on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`): the
3-permutation 6-regular multigraph `G'`, its underlying simple graph, the BFS spanning tree `τ`,
iterative short-cycle removal yielding the high-girth graph `G`, and the expectation/Markov bounds
on short cycles and self-loop/parallel multiedges.

## Main definitions

* `Papers.arxiv_2401_09585.permMultiGraph`: the 6-regular multigraph `G'` formed by three
  permutations `σ : Fin 3 → Equiv.Perm (Fin n)` via `Cslib.RotationMap.ofPerms`.
* `Papers.arxiv_2401_09585.permSimpleGraph`: the underlying simple graph of `permMultiGraph σ`.
* `Papers.arxiv_2401_09585.permConductance`: the multigraph conductance `Φ(G')`.
* `Papers.arxiv_2401_09585.bfsTree`: a BFS spanning tree `τ` rooted at `r` preserving
  shortest-path distances from `r`.
* `Papers.arxiv_2401_09585.highGirthGraph`: the graph `G` obtained by iteratively removing one
  non-`τ` edge from each cycle of length `≤ L`.
* `Papers.arxiv_2401_09585.shortCycleCount` and `Papers.arxiv_2401_09585.badMultiEdgeSet`:
  counts of short simple cycles and self-loop / parallel multiedges in `G'`.

## Main results

* `Papers.arxiv_2401_09585.permSimpleGraph_edgeFinset_card_le` (Observation 3.1): `|E(G)| ≤ 3n`.
* `Papers.arxiv_2401_09585.highGirthGraph_girth_gt` and
  `Papers.arxiv_2401_09585.highGirthGraph_girth_ge` (Observation 3.2): `girth(G) > L`.
* `Papers.arxiv_2401_09585.prob_shortCycle_or_badMulti_ge_le` (Observation 3.3): the probability
  that `shortCycleCount + badMultiEdgeCount ≥ n^(3/10)` is at most `n^(-1/5)` for `n ≥ 2^100`.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph Equiv
open scoped Nat

/-! ### The 3-permutation random multigraph `G'` and Observation 3.1 -/

/-- The 6-regular multigraph `G' = (V, E_{σ₁} ∪ E_{σ₂} ∪ E_{σ₃})` on `Fin n` represented as a
`Cslib.RotationMap` (`main.tex` line 345). -/
@[expose] def permMultiGraph {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) :
    Cslib.RotationMap (Fin n) (Fin 3 × Bool) :=
  Cslib.RotationMap.ofPerms σ

/-- Forward port neighbor in `permMultiGraph σ`. -/
theorem permMultiGraph_neighbor_false {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n))
    (u : Fin n) (k : Fin 3) :
    (permMultiGraph σ).neighbor u (k, false) = σ k u := by
  simp [permMultiGraph, Cslib.RotationMap.neighbor_ofPerms_false]

/-- Backward port neighbor in `permMultiGraph σ`. -/
theorem permMultiGraph_neighbor_true {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n))
    (u : Fin n) (k : Fin 3) :
    (permMultiGraph σ).neighbor u (k, true) = (σ k).symm u := by
  simp [permMultiGraph, Cslib.RotationMap.neighbor_ofPerms_true]

/-- The underlying simple graph of `permMultiGraph σ`. -/
def permSimpleGraph {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) : SimpleGraph (Fin n) :=
  (permMultiGraph σ).toSimpleGraph

/-- The conductance `Φ(G')` of the 6-regular multigraph `G'`: since every vertex has degree 6,
`Φ(G') = edgeExpansion(G') / 6` (`main.tex` lines 309–314). -/
noncomputable def permConductance {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) : ℝ :=
  (permMultiGraph σ).edgeExpansion / 6

theorem permSimpleGraph_adj_iff {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) (u v : Fin n) :
    (permSimpleGraph σ).Adj u v ↔ u ≠ v ∧ ∃ k : Fin 3, σ k u = v ∨ σ k v = u := by
  rw [permSimpleGraph, Cslib.RotationMap.toSimpleGraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨k, b⟩, hb⟩
    cases b with
    | false =>
      rw [permMultiGraph, Cslib.RotationMap.neighbor_ofPerms_false] at hb
      exact ⟨k, Or.inl hb⟩
    | true =>
      rw [permMultiGraph, Cslib.RotationMap.neighbor_ofPerms_true] at hb
      exact ⟨k, Or.inr ((σ k).symm_apply_eq.mp hb).symm⟩
  · rintro ⟨k, h | h⟩
    · exact ⟨(k, false), by simpa [permMultiGraph] using h⟩
    · exact ⟨(k, true), by simpa [permMultiGraph, Equiv.symm_apply_eq] using h.symm⟩

theorem permSimpleGraph_adj_of_neighbor {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n))
    {u : Fin n} {i : Fin 3 × Bool} (hne : u ≠ (permMultiGraph σ).neighbor u i) :
    (permSimpleGraph σ).Adj u ((permMultiGraph σ).neighbor u i) := by
  rw [permSimpleGraph, Cslib.RotationMap.toSimpleGraph_adj]
  exact ⟨hne, i, rfl⟩

instance instDecidableRelPermSimpleGraph {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) :
    DecidableRel (permSimpleGraph σ).Adj :=
  fun u v ↦ decidable_of_iff' _ (permSimpleGraph_adj_iff σ u v)

theorem permConductance_mul_six_le_interedges {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n))
    {S : Finset (Fin n)} (hS : 2 * S.card ≤ n) :
    6 * permConductance σ * (S.card : ℝ) ≤
      (#((permMultiGraph σ).interedges S Sᶜ) : ℝ) := by
  have h := (permMultiGraph σ).edgeExpansion_mul_card_le (S := S) (by simpa using hS)
  dsimp only [permConductance]
  linarith

theorem le_permConductance_of_exit {n : ℕ} (hn : 2 ≤ n) (σ : Fin 3 → Equiv.Perm (Fin n))
    {c : ℝ}
    (h : ∀ S : Finset (Fin n), 2 * S.card ≤ n →
      c * (S.card : ℝ) ≤ ∑ k : Fin 3, (#{v ∈ S | σ k v ∉ S} : ℝ)) :
    c / 3 ≤ permConductance σ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hExp : 2 * c ≤ (permMultiGraph σ).edgeExpansion :=
    Cslib.RotationMap.le_edgeExpansion_ofPerms (σ := σ) fun S hS ↦ by
      simpa using h S (by simpa using hS)
  dsimp only [permConductance]
  linarith

/-- Every vertex in `permSimpleGraph σ` has degree at most `6`. -/
theorem permSimpleGraph_degree_le_six {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) (v : Fin n) :
    (permSimpleGraph σ).degree v ≤ 6 := by
  classical
  have hsub : (permSimpleGraph σ).neighborFinset v ⊆
      (Finset.univ : Finset (Fin 3 × Bool)).image (fun i ↦ (permMultiGraph σ).neighbor v i) := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset, permSimpleGraph, Cslib.RotationMap.toSimpleGraph_adj] at hu
    obtain ⟨_, i, hi⟩ := hu
    exact mem_image.mpr ⟨i, mem_univ i, hi⟩
  calc (permSimpleGraph σ).degree v
      = ((permSimpleGraph σ).neighborFinset v).card := rfl
    _ ≤ ((Finset.univ : Finset (Fin 3 × Bool)).image
          (fun i ↦ (permMultiGraph σ).neighbor v i)).card := card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 3 × Bool)).card := card_image_le
    _ = 6 := by decide

/-- **Observation 3.1 (`main.tex` line 360)**: `permSimpleGraph σ` has at most `3n` edges. -/
theorem permSimpleGraph_edgeFinset_card_le {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) :
    (permSimpleGraph σ).edgeFinset.card ≤ 3 * n := by
  classical
  have hhand := (permSimpleGraph σ).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, (permSimpleGraph σ).degree v ≤ ∑ _v : Fin n, 6 :=
    sum_le_sum fun v _ ↦ permSimpleGraph_degree_le_six σ v
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Any subgraph `G ≤ permSimpleGraph σ` has at most `3n` edges (Observation 3.1). -/
theorem subgraph_permSimpleGraph_edgeFinset_card_le {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n))
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G ≤ permSimpleGraph σ) :
    G.edgeFinset.card ≤ 3 * n := by
  classical
  calc G.edgeFinset.card ≤ (permSimpleGraph σ).edgeFinset.card :=
        card_le_card (SimpleGraph.edgeFinset_mono hG)
    _ ≤ 3 * n := permSimpleGraph_edgeFinset_card_le σ

/-! ### BFS spanning tree `τ` and iterative short-cycle removal `G` -/

section BfsAndShortCycles

/-- Triangle inequality for unweighted graph distance `SimpleGraph.dist`. -/
theorem simpleGraph_dist_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  simpa [Walk.length_append, hp, hq] using G.dist_le (p.append q)

/-- For any vertex `v ≠ r` in a connected graph `H`, there is a neighbor `p` of `v` with
`H.dist r p + 1 = H.dist r v`. -/
private theorem exists_bfs_parent {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    (r v : V) (hne : v ≠ r) :
    ∃ p : V, H.Adj p v ∧ H.dist r p + 1 = H.dist r v := by
  obtain ⟨w, hw⟩ := (hconn r v).exists_walk_length_eq_dist
  cases hrev : w.reverse with
  | nil =>
    have h0 : w.length = 0 := by
      have := congrArg Walk.length hrev
      simpa using this
    exact absurd (Walk.eq_of_length_eq_zero h0).symm hne
  | @cons _ p _ hadj q =>
    refine ⟨p, hadj.symm, ?_⟩
    have hlen : q.length + 1 = w.length := by
      have := congrArg Walk.length hrev
      simpa [Walk.length_reverse] using this.symm
    have hq_le : H.dist r p ≤ q.length := by
      simpa [Walk.length_reverse] using H.dist_le q.reverse
    have htri : H.dist r v ≤ H.dist r p + 1 := by
      have hstep : H.dist p v ≤ 1 := by simpa using H.dist_le hadj.symm.toWalk
      exact (simpleGraph_dist_triangle (hconn r p) (hconn p v)).trans
        (Nat.add_le_add_left hstep _)
    omega

/-- Parent map of a BFS tree rooted at `r`. -/
private noncomputable def bfsParent {V : Type*} (H : SimpleGraph V) (hconn : H.Connected)
    (r v : V) : V := by
  classical
  exact if h : v = r then r else (exists_bfs_parent hconn r v h).choose

private theorem bfsParent_adj {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    {r v : V} (hne : v ≠ r) : H.Adj (bfsParent H hconn r v) v := by
  classical
  simp only [bfsParent, hne, ↓reduceDIte]
  exact (exists_bfs_parent hconn r v hne).choose_spec.1

private theorem bfsParent_dist {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    {r v : V} (hne : v ≠ r) : H.dist r (bfsParent H hconn r v) + 1 = H.dist r v := by
  classical
  simp only [bfsParent, hne, ↓reduceDIte]
  exact (exists_bfs_parent hconn r v hne).choose_spec.2

/-- A breadth-first-search spanning tree `τ` of a connected graph `H` rooted at `r`
(`main.tex` line 349). -/
noncomputable def bfsTree {V : Type*} (H : SimpleGraph V) (hconn : H.Connected) (r : V) :
    SimpleGraph V where
  Adj u v := (u ≠ r ∧ bfsParent H hconn r u = v) ∨ (v ≠ r ∧ bfsParent H hconn r v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
    · have hadj := bfsParent_adj hconn hne
      rw [heq] at hadj
      exact H.loopless.irrefl v hadj⟩

theorem bfsTree_le {V : Type*} (H : SimpleGraph V) (hconn : H.Connected) (r : V) :
    bfsTree H hconn r ≤ H := by
  intro u v h
  rcases h with ⟨hne, rfl⟩ | ⟨hne, rfl⟩
  · exact (bfsParent_adj hconn hne).symm
  · exact bfsParent_adj hconn hne

private theorem bfsTree_exists_walk_dist {V : Type*} (H : SimpleGraph V) (hconn : H.Connected)
    (r : V) : ∀ d : ℕ, ∀ v : V, H.dist r v = d →
      ∃ p : (bfsTree H hconn r).Walk r v, p.length = d := by
  intro d
  induction d with
  | zero =>
    intro v hv
    have heq : r = v := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hv).resolve_right
      (not_not.mpr (hconn r v))
    subst heq
    exact ⟨Walk.nil, rfl⟩
  | succ d ih =>
    intro v hv
    have hne : v ≠ r := by
      intro h; subst h; simp at hv
    have hp_dist : H.dist r (bfsParent H hconn r v) = d := by
      have := bfsParent_dist hconn hne; omega
    obtain ⟨p, hp⟩ := ih (bfsParent H hconn r v) hp_dist
    have hadj : (bfsTree H hconn r).Adj (bfsParent H hconn r v) v := Or.inr ⟨hne, rfl⟩
    exact ⟨p.append hadj.toWalk, by simp [Walk.length_append, hp]⟩

theorem bfsTree_connected {V : Type*} (H : SimpleGraph V) (hconn : H.Connected) (r : V) :
    (bfsTree H hconn r).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨r, fun v ↦ ?_⟩
  obtain ⟨p, _⟩ := bfsTree_exists_walk_dist H hconn r (H.dist r v) v rfl
  exact ⟨p⟩

theorem bfsTree_dist_eq {V : Type*} (H : SimpleGraph V) (hconn : H.Connected) (r v : V) :
    (bfsTree H hconn r).dist r v = H.dist r v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := bfsTree_exists_walk_dist H hconn r (H.dist r v) v rfl
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := ((bfsTree_connected H hconn r) r v).exists_walk_length_eq_dist
    rw [← hp]
    simpa using H.dist_le (p.mapLe (bfsTree_le H hconn r))

private theorem mem_support_of_mem_rotate' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ v x : V} (c : G.Walk v₀ v₀) (hv : v ∈ c.support) (hx : x ∈ (c.rotate v hv).support) :
    x ∈ c.support := by
  have h1 : c.rotate v hv = (c.dropUntil v hv).append (c.takeUntil v hv) := rfl
  rw [h1, Walk.support_append, List.mem_append] at hx
  rcases hx with hdrop | htake
  · exact Walk.support_dropUntil_subset_support c hv hdrop
  · exact Walk.support_takeUntil_subset_support c hv (List.mem_of_mem_tail htake)

theorem bfsTree_isAcyclic {V : Type*} (H : SimpleGraph V) (hconn : H.Connected) (r : V) :
    (bfsTree H hconn r).IsAcyclic := by
  classical
  intro v₀ c hc
  have hne_s : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨v, hv_mem, hv_max⟩ :=
    Finset.exists_max_image c.support.toFinset (fun u ↦ H.dist r u) hne_s
  have hv_sup : v ∈ c.support := List.mem_toFinset.mp hv_mem
  let c' := c.rotate v hv_sup
  have hc' : c'.IsCycle := hc.rotate hv_sup
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  cases hc1 : c' with
  | nil => simp [hc1] at hlen3
  | @cons _ u₁ _ hadj1 q =>
    cases hrev : q.reverse with
    | nil =>
      have hq0 : q.length = 0 := by
        have := congrArg Walk.length hrev; simpa using this
      have : c'.length = 1 := by simp [hc1, hq0]
      omega
    | @cons _ u₂ _ hadj2 q' =>
      have hu1_mem : u₁ ∈ c.support := by
        have h1 : u₁ ∈ c'.support := by rw [hc1]; simp [Walk.support_cons]
        exact mem_support_of_mem_rotate' c hv_sup h1
      have hu2_mem : u₂ ∈ c.support := by
        have h2 : u₂ ∈ q.support := by
          have : u₂ ∈ q.reverse.support := by rw [hrev]; simp [Walk.support_cons]
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have h2' : u₂ ∈ c'.support := by rw [hc1]; exact List.mem_cons_of_mem _ h2
        exact mem_support_of_mem_rotate' c hv_sup h2'
      have hu1_le : H.dist r u₁ ≤ H.dist r v := hv_max u₁ (List.mem_toFinset.mpr hu1_mem)
      have hu2_le : H.dist r u₂ ≤ H.dist r v := hv_max u₂ (List.mem_toFinset.mpr hu2_mem)
      have hparent1 : v ≠ r ∧ bfsParent H hconn r v = u₁ := by
        rcases hadj1 with h | ⟨hu1_ne, hpar⟩
        · exact h
        · have := bfsParent_dist hconn hu1_ne; rw [hpar] at this; omega
      have hparent2 : v ≠ r ∧ bfsParent H hconn r v = u₂ := by
        rcases hadj2 with h | ⟨hu2_ne, hpar⟩
        · exact h
        · have := bfsParent_dist hconn hu2_ne; rw [hpar] at this; omega
      have hu12 : u₁ = u₂ := hparent1.2.symm.trans hparent2.2
      have hq_edges : q.edges = q'.reverse.edges ++ [s(u₂, v)] := by
        have hrev2 : q = q.reverse.reverse := q.reverse_reverse.symm
        rw [hrev2, hrev, Walk.reverse_cons, Walk.edges_append]
        simp [Sym2.eq_swap]
      have hnd := hc'.edges_nodup
      rw [hc1, Walk.edges_cons, hq_edges, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_append_right _ (by simp [hu12, Sym2.eq_swap]))

theorem bfsTree_isTree {V : Type*} (H : SimpleGraph V) (hconn : H.Connected) (r : V) :
    (bfsTree H hconn r).IsTree :=
  ⟨bfsTree_connected H hconn r, bfsTree_isAcyclic H hconn r⟩

/-- Helper: `i`-th edge of a walk `p` equals `s(p.getVert i, p.getVert (i + 1))`. -/
private theorem walk_edges_getElem {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (i : ℕ) (hi : i < p.edges.length) :
    p.edges[i] = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hadj q ih =>
    cases i with
    | zero => simp [Walk.getVert]
    | succ j =>
      simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih j (by simpa using hi)

/-- Set of injective directed `ℓ`-cycles in a graph `H` on `Fin n`. -/
private noncomputable def directedCycleFinset {n : ℕ} (H : SimpleGraph (Fin n)) (ℓ : ℕ) :
    Finset (Fin ℓ → Fin n) := by
  classical
  exact Finset.univ.filter fun v : Fin ℓ → Fin n ↦ Function.Injective v ∧
    ∀ i : Fin ℓ, H.Adj (v i) (v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)

/-- Number of injective directed `ℓ`-cycles (`3 ≤ ℓ ≤ L`) in a graph `H` on `Fin n`. -/
noncomputable def shortCycleCount {n : ℕ} (H : SimpleGraph (Fin n)) (L : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.Icc 3 L, (directedCycleFinset H ℓ).card

private theorem shortCycleCount_lt_of_delete_cycle_edge {n : ℕ} {G : SimpleGraph (Fin n)}
    {L : ℕ} {v₀ : Fin n} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hlen : c.length ≤ L)
    {e : Sym2 (Fin n)} (he : e ∈ c.edges) :
    shortCycleCount (G.deleteEdges {e}) L < shortCycleCount G L := by
  classical
  have hle_graph : G.deleteEdges {e} ≤ G := SimpleGraph.deleteEdges_le _
  have hmono : ∀ ℓ ∈ Finset.Icc 3 L,
      (directedCycleFinset (G.deleteEdges {e}) ℓ).card ≤ (directedCycleFinset G ℓ).card := by
    intro ℓ _
    refine card_le_card fun v hv ↦ ?_
    simp only [directedCycleFinset, mem_filter, mem_univ, true_and] at hv ⊢
    exact ⟨hv.1, fun i ↦ hle_graph (hv.2 i)⟩
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hmem_Icc : c.length ∈ Finset.Icc 3 L := mem_Icc.mpr ⟨h3, hlen⟩
  let v : Fin c.length → Fin n := fun i ↦ c.getVert i.1
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hsup_len : c.support.length = c.length + 1 := c.length_support
    have hdrop_nd : c.support.dropLast.Nodup := by
      have hstart : c.support.head c.support_ne_nil = v₀ := Walk.head_support c
      have hend : c.support.getLast c.support_ne_nil = v₀ := Walk.getLast_support c
      cases hs : c.support with
      | nil => exact absurd hs c.support_ne_nil
      | cons x xs =>
        simp only [hs, List.head_cons] at hstart
        subst hstart
        simp only [hs, List.tail_cons] at hnd
        have hxs_ne : xs ≠ [] := by
          intro hxs
          rw [hs, hxs] at hsup_len
          simp only [List.length_cons, List.length_nil] at hsup_len
          omega
        have hgl : xs.getLast hxs_ne = x := by
          have := List.getLast_cons (a := x) hxs_ne
          rw [← this]
          simpa [hs] using hend
        have hxs_split : xs = xs.dropLast ++ [x] := by
          rw [← hgl]
          exact (List.dropLast_append_getLast hxs_ne).symm
        rw [List.dropLast_cons_of_ne_nil hxs_ne]
        rw [hxs_split] at hnd
        have hnd_perm : (x :: xs.dropLast).Perm (xs.dropLast ++ [x]) := by
          simpa using (List.perm_append_comm (l₁ := [x]) (l₂ := xs.dropLast))
        exact hnd_perm.nodup_iff.mpr hnd
    have hget : ∀ k : Fin c.length,
        c.support.dropLast[k.1]'(by simp [List.length_dropLast, hsup_len]) = v k := by
      intro k
      rw [List.getElem_dropLast]
      exact (c.getVert_eq_support_getElem (le_of_lt k.2)).symm
    have hidx : c.support.dropLast[i.1]'(by simp [List.length_dropLast, hsup_len]) =
        c.support.dropLast[j.1]'(by simp [List.length_dropLast, hsup_len]) := by
      rw [hget i, hget j]; exact hij
    have hinj := List.nodup_iff_injective_getElem.mp hdrop_nd
    have hfin : (⟨i.1, by simp [List.length_dropLast, hsup_len]⟩ : Fin c.support.dropLast.length) =
        ⟨j.1, by simp [List.length_dropLast, hsup_len]⟩ := hinj hidx
    exact Fin.ext (Fin.mk.inj hfin)
  have hv_adj : ∀ i : Fin c.length,
      G.Adj (v i) (v ⟨(i.1 + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := by
    intro i
    by_cases hlast : i.1 + 1 < c.length
    · have hmod : (i.1 + 1) % c.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
      dsimp only [v]
      rw [hmod]
      exact c.adj_getVert_succ i.2
    · have hi_eq : i.1 + 1 = c.length := by omega
      have hmod : (i.1 + 1) % c.length = 0 := by rw [hi_eq, Nat.mod_self]
      have h0e : c.getVert 0 = c.getVert (i.1 + 1) :=
        c.getVert_zero.trans (hi_eq ▸ c.getVert_length).symm
      dsimp only [v]
      rw [hmod, h0e]
      exact c.adj_getVert_succ i.2
  have hv_not_del : ¬ ∀ i : Fin c.length,
      (G.deleteEdges {e}).Adj (v i)
        (v ⟨(i.1 + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := by
    intro hall
    obtain ⟨i, hi, he_eq⟩ := List.getElem_of_mem he
    have hi' : i < c.length := by simpa [Walk.length_edges] using hi
    have hedges_i : c.edges[i]'hi = s(c.getVert i, c.getVert (i + 1)) :=
      walk_edges_getElem c i hi
    have hstep := hall ⟨i, hi'⟩
    rw [SimpleGraph.deleteEdges_adj] at hstep
    apply hstep.2
    rw [Set.mem_singleton_iff]
    by_cases hlast : i + 1 < c.length
    · have hmod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt hlast
      dsimp only [v] at hstep ⊢
      rw [hmod, ← hedges_i, he_eq]
    · have hi_eq : i + 1 = c.length := by omega
      have hmod : (i + 1) % c.length = 0 := by rw [hi_eq, Nat.mod_self]
      have h0e : c.getVert 0 = c.getVert (i + 1) :=
        c.getVert_zero.trans (hi_eq ▸ c.getVert_length).symm
      dsimp only [v] at hstep ⊢
      rw [hmod, h0e, ← hedges_i, he_eq]
  have hstrict :
      (directedCycleFinset (G.deleteEdges {e}) c.length).card <
        (directedCycleFinset G c.length).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro w hw
      simp only [directedCycleFinset, mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, fun i ↦ hle_graph (hw.2 i)⟩
    · intro hEq
      have hmem1 : v ∈ directedCycleFinset G c.length := by
        simp only [directedCycleFinset, mem_filter, mem_univ, true_and]
        exact ⟨hv_inj, hv_adj⟩
      rw [← hEq] at hmem1
      simp only [directedCycleFinset, mem_filter, mem_univ, true_and] at hmem1
      exact hv_not_del hmem1.2
  exact Finset.sum_lt_sum hmono ⟨c.length, hmem_Icc, hstrict⟩

/-- Edge count of a `SimpleGraph (Fin n)` via `Set.ncard` (independent of `DecidableRel`). -/
private noncomputable def graphEdgeCard {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  G.edgeSet.ncard

/-- Count of edges in `H` absent from `G` via `Set.ncard`. -/
private noncomputable def graphSdiffCard {n : ℕ} (H G : SimpleGraph (Fin n)) : ℕ :=
  (H.edgeSet \ G.edgeSet).ncard

private theorem graphEdgeCard_delete_lt {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ G.edgeSet) : graphEdgeCard (G.deleteEdges {e}) < graphEdgeCard G := by
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩) (Set.toFinite _)
  · exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _)
  · intro hEq
    have h1 : e ∈ (G.deleteEdges {e}).edgeSet := hEq ▸ he
    rw [SimpleGraph.edgeSet_deleteEdges] at h1
    exact h1.2 rfl

private theorem graphSdiffCard_delete_le {n : ℕ} (G G' : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    graphSdiffCard G G' ≤ graphSdiffCard (G.deleteEdges {e}) G' + 1 := by
  have hsub : G.edgeSet \ G'.edgeSet ⊆
      insert e ((G.deleteEdges {e}).edgeSet \ G'.edgeSet) := by
    intro x hx
    by_cases hxe : x = e
    · subst hxe; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem e ⟨?_, hx.2⟩
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨hx.1, hxe⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)

/-- Recursive short-cycle removal preserving an acyclic spanning subgraph `τ ≤ G`. -/
private noncomputable def removeShortCyclesAux {n : ℕ} (τ : SimpleGraph (Fin n))
    (hτ : τ.IsAcyclic) (L : ℕ) :
    ∀ k : ℕ, ∀ (G : SimpleGraph (Fin n)),
      τ ≤ G → graphEdgeCard G ≤ k →
      { G' : SimpleGraph (Fin n) //
        τ ≤ G' ∧ G' ≤ G ∧
        (∀ v (c : G'.Walk v v), c.IsCycle → L < c.length) ∧
        graphSdiffCard G G' + shortCycleCount G' L ≤ shortCycleCount G L }
  | 0, G, hτG, hk => by
    have h0 : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hk)
    refine ⟨G, hτG, le_rfl, ?_, by simp [graphSdiffCard]⟩
    intro v c hc
    have h3 := hc.three_le_length
    cases c with
    | nil => simp at h3
    | @cons _ w _ hadj _ =>
      have hmem : s(v, w) ∈ G.edgeSet := hadj
      rw [h0] at hmem
      exact False.elim hmem
  | k + 1, G, hτG, hk => by
    classical
    by_cases hcyc : ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length ≤ L
    · have hex_edge : ∃ e : Sym2 (Fin n), e ∈ G.edgeSet ∧ e ∉ τ.edgeSet ∧
          shortCycleCount (G.deleteEdges {e}) L < shortCycleCount G L := by
        obtain ⟨v, c, hc, hlen⟩ := hcyc
        have hex : ∃ e ∈ c.edges, e ∉ τ.edgeSet := by
          by_contra hall
          push Not at hall
          have hsub_walk : ∀ {a b : Fin n} (p : G.Walk a b),
              (∀ e ∈ p.edges, e ∈ τ.edgeSet) →
              ∃ q : τ.Walk a b, q.edges = p.edges ∧ q.support = p.support := by
            intro a b p hp
            induction p with
            | nil => exact ⟨Walk.nil, rfl, rfl⟩
            | @cons x y z hadj' q ih =>
              have h1 : τ.Adj x y := hp s(x, y) (by simp)
              obtain ⟨q', heq_e, heq_s⟩ := ih fun e he ↦ hp e (by simp [he])
              exact ⟨Walk.cons h1 q', by simp [heq_e], by simp [heq_s]⟩
          obtain ⟨q, hqe, hqs⟩ := hsub_walk c hall
          have hq_cyc : q.IsCycle := by
            refine ⟨⟨⟨by rw [hqe]; exact hc.edges_nodup⟩, ?_⟩, ?_⟩
            · intro hnil
              have h0 : c.length = 0 := by
                have := congrArg List.length hqe
                simp [hnil] at this
                exact this.symm
              have := hc.three_le_length; omega
            · rw [hqs]; exact hc.support_nodup
          exact hτ q hq_cyc
        obtain ⟨e, he_c, he_not_τ⟩ := hex
        exact ⟨e, c.edges_subset_edgeSet he_c, he_not_τ,
          shortCycleCount_lt_of_delete_cycle_edge hc hlen he_c⟩
      let e := hex_edge.choose
      have heG : e ∈ G.edgeSet := hex_edge.choose_spec.1
      have heτ : e ∉ τ.edgeSet := hex_edge.choose_spec.2.1
      have hlt_sc : shortCycleCount (G.deleteEdges {e}) L < shortCycleCount G L :=
        hex_edge.choose_spec.2.2
      have hτG1 : τ ≤ G.deleteEdges {e} := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hτG hab, fun hEq ↦ heτ ?_⟩
        rw [Set.mem_singleton_iff] at hEq
        rw [← hEq]
        exact hab
      have hG1_card : graphEdgeCard (G.deleteEdges {e}) < graphEdgeCard G :=
        graphEdgeCard_delete_lt heG
      have hres := removeShortCyclesAux τ hτ L k (G.deleteEdges {e}) hτG1 (by omega)
      refine ⟨hres.1, hres.2.1, hres.2.2.1.trans (SimpleGraph.deleteEdges_le _), hres.2.2.2.1, ?_⟩
      have hcard_diff := graphSdiffCard_delete_le G hres.1 e
      have hrec := hres.2.2.2.2
      omega
    · push Not at hcyc
      exact ⟨G, hτG, le_rfl, hcyc, by simp [graphSdiffCard]⟩

/-- The high-girth graph `G` obtained from a connected graph `H` on `Fin n` by fixing a BFS tree
`τ = bfsTree H hconn r` and iteratively deleting one edge outside `τ` from each cycle of length
at most `L` (`main.tex` lines 349–351). -/
noncomputable def highGirthGraph {n : ℕ} (H : SimpleGraph (Fin n)) (hconn : H.Connected)
    (r : Fin n) (L : ℕ) : SimpleGraph (Fin n) :=
  (removeShortCyclesAux (bfsTree H hconn r) (bfsTree_isAcyclic H hconn r) L
    (graphEdgeCard H) H (bfsTree_le H hconn r) le_rfl).1

theorem bfsTree_le_highGirthGraph {n : ℕ} (H : SimpleGraph (Fin n)) (hconn : H.Connected)
    (r : Fin n) (L : ℕ) : bfsTree H hconn r ≤ highGirthGraph H hconn r L :=
  (removeShortCyclesAux (bfsTree H hconn r) (bfsTree_isAcyclic H hconn r) L
    (graphEdgeCard H) H (bfsTree_le H hconn r) le_rfl).2.1

theorem highGirthGraph_le {n : ℕ} (H : SimpleGraph (Fin n)) (hconn : H.Connected)
    (r : Fin n) (L : ℕ) : highGirthGraph H hconn r L ≤ H :=
  (removeShortCyclesAux (bfsTree H hconn r) (bfsTree_isAcyclic H hconn r) L
    (graphEdgeCard H) H (bfsTree_le H hconn r) le_rfl).2.2.1

theorem highGirthGraph_connected {n : ℕ} (H : SimpleGraph (Fin n)) (hconn : H.Connected)
    (r : Fin n) (L : ℕ) : (highGirthGraph H hconn r L).Connected := by
  have : Nonempty (Fin n) := ⟨r⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨p⟩ := bfsTree_connected H hconn r u v
  exact ⟨p.mapLe (bfsTree_le_highGirthGraph H hconn r L)⟩

/-- **Observation 3.2 (`obs: girth`, `main.tex` line 365)**: every cycle in
`highGirthGraph H hconn r L` has length strictly greater than `L`. -/
theorem highGirthGraph_girth_gt {n : ℕ} (H : SimpleGraph (Fin n)) (hconn : H.Connected)
    (r : Fin n) (L : ℕ) {v : Fin n} {c : (highGirthGraph H hconn r L).Walk v v}
    (hc : c.IsCycle) : L < c.length :=
  (removeShortCyclesAux (bfsTree H hconn r) (bfsTree_isAcyclic H hconn r) L
    (graphEdgeCard H) H (bfsTree_le H hconn r) le_rfl).2.2.2.1 v c hc

theorem highGirthGraph_girth_ge {n : ℕ} (H : SimpleGraph (Fin n)) (hconn : H.Connected)
    (r : Fin n) (L : ℕ) (hcyc : ¬ (highGirthGraph H hconn r L).IsAcyclic) :
    L + 1 ≤ (highGirthGraph H hconn r L).girth := by
  obtain ⟨v, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hcyc
  have hgt := highGirthGraph_girth_gt H hconn r L hc
  omega

/-- The number of edges deleted from `H` to form `highGirthGraph H hconn r L` is at most
`shortCycleCount H L`. -/
theorem card_sdiff_highGirthGraph_le {n : ℕ} (H : SimpleGraph (Fin n)) (hconn : H.Connected)
    (r : Fin n) (L : ℕ) [DecidableRel H.Adj] [DecidableRel (highGirthGraph H hconn r L).Adj] :
    (H.edgeFinset \ (highGirthGraph H hconn r L).edgeFinset).card ≤ shortCycleCount H L := by
  have h := (removeShortCyclesAux (bfsTree H hconn r) (bfsTree_isAcyclic H hconn r) L
    (graphEdgeCard H) H (bfsTree_le H hconn r) le_rfl).2.2.2.2
  change graphSdiffCard H (highGirthGraph H hconn r L) +
    shortCycleCount (highGirthGraph H hconn r L) L ≤ shortCycleCount H L at h
  have hconv : (H.edgeFinset \ (highGirthGraph H hconn r L).edgeFinset).card =
      graphSdiffCard H (highGirthGraph H hconn r L) := by
    dsimp only [graphSdiffCard]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp
  omega

/-- Because `highGirthGraph H hconn r L` contains the BFS tree `bfsTree H hconn r`, its diameter
is at most `2 · H.diam` (`main.tex` line 397). -/
theorem highGirthGraph_diam_le {n : ℕ} (H : SimpleGraph (Fin n)) (hconn : H.Connected)
    (r : Fin n) (L : ℕ) : (highGirthGraph H hconn r L).diam ≤ 2 * H.diam := by
  have hGconn := highGirthGraph_connected H hconn r L
  have hdist : ∀ u v : Fin n, (highGirthGraph H hconn r L).dist u v ≤ 2 * H.diam := by
    intro u v
    have htri := simpleGraph_dist_triangle (hGconn u r) (hGconn r v)
    have hle_dist : ∀ x : Fin n, (highGirthGraph H hconn r L).dist r x ≤ H.dist r x := fun x ↦ by
      rw [← bfsTree_dist_eq H hconn r x]
      obtain ⟨p, hp⟩ := (bfsTree_connected H hconn r r x).exists_walk_length_eq_dist
      rw [← hp]
      simpa using (highGirthGraph H hconn r L).dist_le
        (p.mapLe (bfsTree_le_highGirthGraph H hconn r L))
    have h1 := hle_dist u
    have h2 := hle_dist v
    have hcomm : (highGirthGraph H hconn r L).dist u r = (highGirthGraph H hconn r L).dist r u :=
      SimpleGraph.dist_comm
    rw [hcomm] at htri
    have hed : H.ediam ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENat.natCast_ne_top n) ?_
      rw [SimpleGraph.ediam_le_iff]
      intro a b
      obtain ⟨p⟩ := hconn a b
      calc H.edist a b ≤ (p.bypass.length : ℕ∞) := SimpleGraph.edist_le p.bypass
        _ ≤ (n : ℕ∞) := by
          have := p.bypass_isPath.length_lt
          rw [Fintype.card_fin] at this
          exact_mod_cast le_of_lt this
    have hd1 : H.dist r u ≤ H.diam := SimpleGraph.dist_le_diam hed
    have hd2 : H.dist r v ≤ H.diam := SimpleGraph.dist_le_diam hed
    omega
  rw [SimpleGraph.diam]
  have hedG : (highGirthGraph H hconn r L).ediam ≤ (2 * H.diam : ℕ∞) := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    obtain ⟨p, hp⟩ := (hGconn u v).exists_walk_length_eq_dist
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp.le.trans (hdist u v))
  exact ENat.toNat_le_of_le_natCast hedG

end BfsAndShortCycles

/-! ### Self-loop / parallel multiedges and Observation 3.3 -/

section Observation33

/-- The set of directed multiedges `(v, k)` of `permMultiGraph σ` that are either self-loops
(`σ k v = v`) or collide with another `(v', k') ≠ (v, k)` on the same unordered vertex pair. -/
def badMultiEdgeSet {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) : Finset (Fin n × Fin 3) :=
  Finset.univ.filter fun p ↦
    σ p.2 p.1 = p.1 ∨ ∃ q : Fin n × Fin 3, q ≠ p ∧ s(q.1, σ q.2 q.1) = s(p.1, σ p.2 p.1)

/-- Number of bad (self-loop or parallel) multiedges in `permMultiGraph σ`. -/
def badMultiEdgeCount {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) : ℕ :=
  (badMultiEdgeSet σ).card

theorem adj_of_not_mem_badMultiEdgeSet {n : ℕ} {σ : Fin 3 → Equiv.Perm (Fin n)}
    {p : Fin n × Fin 3} (hp : p ∉ badMultiEdgeSet σ) :
    (permSimpleGraph σ).Adj p.1 (σ p.2 p.1) := by
  simp only [badMultiEdgeSet, mem_filter, mem_univ, true_and, not_or] at hp
  rw [permSimpleGraph_adj_iff]
  exact ⟨Ne.symm hp.1, p.2, Or.inl rfl⟩

theorem badMultiEdgeCount_eq_card {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) :
    badMultiEdgeCount σ = (badMultiEdgeSet σ).card := by rfl

theorem eq_of_sym2_eq_of_not_mem_badMultiEdgeSet {n : ℕ} {σ : Fin 3 → Equiv.Perm (Fin n)}
    {p q : Fin n × Fin 3} (hp : p ∉ badMultiEdgeSet σ)
    (hEq : s(q.1, σ q.2 q.1) = s(p.1, σ p.2 p.1)) : q = p := by
  by_contra hne
  apply hp
  exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨q, hne, hEq⟩⟩

/-- Expected number of bad (self-loop or parallel) multiedges is at most `18` for all `n ≥ 2`. -/
theorem sum_badMultiEdgeCount_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ σ : Fin 3 → Equiv.Perm (Fin n), (badMultiEdgeCount σ : ℝ)) ≤
      18 * ((n ! : ℝ) ^ 3) := by
  classical
  have hcard_triple : ∀ (c : Fin 3) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P],
      #{σ : Fin 3 → Equiv.Perm (Fin n) | P (σ c)} =
        #{π : Equiv.Perm (Fin n) | P π} * (n !) ^ 2 := by
    intro c P _
    let e : (Fin 3 → Equiv.Perm (Fin n)) ≃
        Equiv.Perm (Fin n) × (({j : Fin 3 // j ≠ c} → Equiv.Perm (Fin n))) :=
      Equiv.piSplitAt c (fun _ ↦ Equiv.Perm (Fin n))
    have hcard_rest : Fintype.card ({j : Fin 3 // j ≠ c} → Equiv.Perm (Fin n)) = (n !) ^ 2 := by
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
      have h2 : Fintype.card {j : Fin 3 // j ≠ c} = 2 := by
        fin_cases c <;> decide
      rw [h2]
    have hbij : #{σ : Fin 3 → Equiv.Perm (Fin n) | P (σ c)} =
        #((Finset.univ.filter P) ×ˢ
          (Finset.univ : Finset ({j : Fin 3 // j ≠ c} → Equiv.Perm (Fin n)))) := by
      refine Finset.card_bij (fun σ _ ↦ e σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [mem_filter, mem_univ, true_and] at hσ
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hσ⟩, mem_univ _⟩
      · intro σ₁ _ σ₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
        have heq : (e (e.symm p)).1 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
        simpa [e] using (heq.symm ▸ hp.1 : P (e (e.symm p)).1)
    rw [hbij, card_product, card_univ, hcard_rest]
  have hcard_pair : ∀ (c₁ c₂ : Fin 3), c₁ ≠ c₂ →
      ∀ (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop)
        [DecidablePred fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ P p.1 p.2],
      #{σ : Fin 3 → Equiv.Perm (Fin n) | P (σ c₁) (σ c₂)} =
        #{p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) | P p.1 p.2} * n ! := by
    intro c₁ c₂ hne P _
    have hex_c3 : ∃ c₃ : Fin 3, c₃ ≠ c₁ ∧ c₃ ≠ c₂ ∧
        ∀ j : Fin 3, j = c₁ ∨ j = c₂ ∨ j = c₃ := by
      fin_cases c₁ <;> fin_cases c₂ <;> first | contradiction | decide
    obtain ⟨c₃, h31, h32, hall⟩ := hex_c3
    let e : (Fin 3 → Equiv.Perm (Fin n)) ≃
        (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) × Equiv.Perm (Fin n) :=
      { toFun := fun σ ↦ ((σ c₁, σ c₂), σ c₃)
        invFun := fun p j ↦ if j = c₁ then p.1.1 else if j = c₂ then p.1.2 else p.2
        left_inv := fun σ ↦ by
          funext j
          rcases hall j with rfl | rfl | rfl
          · simp
          · simp [hne.symm]
          · simp [h31, h32]
        right_inv := fun ⟨⟨a, b⟩, d⟩ ↦ by
          simp [hne.symm, h31, h32] }
    have hbij : #{σ : Fin 3 → Equiv.Perm (Fin n) | P (σ c₁) (σ c₂)} =
        #((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ P p.1 p.2) ×ˢ
          (Finset.univ : Finset (Equiv.Perm (Fin n)))) := by
      refine Finset.card_bij (fun σ _ ↦ e σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [mem_filter, mem_univ, true_and] at hσ
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hσ⟩, mem_univ _⟩
      · intro σ₁ _ σ₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
        simpa [e, hne.symm] using hp.1
    rw [hbij, card_product, card_univ, Fintype.card_perm, Fintype.card_fin]
  have hswap : (∑ σ : Fin 3 → Equiv.Perm (Fin n), (badMultiEdgeCount σ : ℕ)) =
      ∑ p : Fin n × Fin 3, #{σ : Fin 3 → Equiv.Perm (Fin n) | p ∈ badMultiEdgeSet σ} := by
    have h1 : ∀ σ : Fin 3 → Equiv.Perm (Fin n),
        badMultiEdgeCount σ = ∑ p : Fin n × Fin 3, if p ∈ badMultiEdgeSet σ then 1 else 0 :=
      fun σ ↦ by simp [badMultiEdgeCount]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun p _ ↦ by simp
  have hper_p : ∀ p : Fin n × Fin 3,
      #{σ : Fin 3 → Equiv.Perm (Fin n) | p ∈ badMultiEdgeSet σ} ≤
        (1 + 1 + 4) * (n - 1)! * (n !) ^ 2 := by
    intro ⟨v, k⟩
    let E_loop := Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦ σ k v = v
    let E_2cyc := Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
      σ k v ≠ v ∧ σ k (σ k v) = v
    let E_same (k' : Fin 3) :=
      Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦ σ k' v = σ k v
    let E_rev (k' : Fin 3) :=
      Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦ σ k' (σ k v) = v
    have hsub : (Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
        (v, k) ∈ badMultiEdgeSet σ) ⊆
        E_loop ∪ E_2cyc ∪
          ((Finset.univ.erase k).biUnion E_same) ∪ ((Finset.univ.erase k).biUnion E_rev) := by
      intro σ hσ
      simp only [mem_filter, mem_univ, true_and, badMultiEdgeSet] at hσ
      rcases hσ with hloop | ⟨⟨v', k'⟩, hne, hsym⟩
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_univ _, hloop⟩)))
      · by_cases hloop : σ k v = v
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨mem_univ _, hloop⟩)))
        · rcases Sym2.eq_iff.mp hsym with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · have hk' : k' ≠ k := fun h ↦ hne (Prod.ext rfl h)
            exact mem_union_left _ (mem_union_right _
              (mem_biUnion.mpr ⟨k', mem_erase.mpr ⟨hk', mem_univ _⟩,
                mem_filter.mpr ⟨mem_univ _, h2⟩⟩))
          · by_cases hk' : k' = k
            · subst hk'
              exact mem_union_left _ (mem_union_left _ (mem_union_right _
                (mem_filter.mpr ⟨mem_univ _, hloop, h2⟩)))
            · exact mem_union_right _
                (mem_biUnion.mpr ⟨k', mem_erase.mpr ⟨hk', mem_univ _⟩,
                  mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
    have h1 : E_loop.card = (n - 1)! * (n !) ^ 2 := by
      have hc := hcard_triple k (fun π ↦ π v = v)
      have hfix := Equiv.Perm.card_filter_forall_eq_self ({v} : Finset (Fin n))
      have heq : #{π : Equiv.Perm (Fin n) | π v = v} = (n - 1)! := by
        simpa [Fintype.card_fin] using hfix
      dsimp only [E_loop]
      rw [hc, heq]
    have h2 : E_2cyc.card ≤ (n - 1)! * (n !) ^ 2 := by
      have hc := hcard_triple k (fun π ↦ π v ≠ v ∧ π (π v) = v)
      have hbound : #{π : Equiv.Perm (Fin n) | π v ≠ v ∧ π (π v) = v} ≤ (n - 1)! := by
        have hsub2 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π v ≠ v ∧ π (π v) = v) ⊆
            (Finset.univ.erase v).biUnion fun w ↦
              Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π v = w ∧ π w = v := by
          intro π hπ
          simp only [mem_filter, mem_univ, true_and] at hπ
          exact mem_biUnion.mpr ⟨π v, mem_erase.mpr ⟨hπ.1, mem_univ _⟩,
            mem_filter.mpr ⟨mem_univ _, rfl, hπ.2⟩⟩
        calc #{π : Equiv.Perm (Fin n) | π v ≠ v ∧ π (π v) = v}
            ≤ ∑ w ∈ Finset.univ.erase v,
                #{π : Equiv.Perm (Fin n) | π v = w ∧ π w = v} :=
              (card_le_card hsub2).trans card_biUnion_le
          _ = ∑ _w ∈ Finset.univ.erase v, (n - 2)! := by
              refine sum_congr rfl fun w hw ↦ ?_
              have hwne : w ≠ v := (mem_erase.mp hw).1
              let f : Fin n → Fin n := fun x ↦ if x = v then w else v
              have hf : Set.InjOn f ({v, w} : Finset (Fin n)) := by
                intro a ha b hb hab
                simp only [mem_coe, mem_insert, mem_singleton] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
                  simp [f, hwne, hwne.symm] at hab ⊢
              have hfix := Equiv.Perm.card_filter_forall_eq_of_injOn ({v, w} : Finset (Fin n)) f hf
              have hcard2 : ({v, w} : Finset (Fin n)).card = 2 := card_pair hwne.symm
              rw [Fintype.card_fin, hcard2] at hfix
              rw [← hfix]
              congr 1; ext π
              simp [f, hwne]
          _ = (n - 1) * (n - 2)! := by
              rw [sum_const, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin,
                smul_eq_mul]
          _ = (n - 1)! := by
              cases hn1 : n - 1 with
              | zero => omega
              | succ m =>
                have : n - 2 = m := by omega
                rw [this, Nat.factorial_succ]
      dsimp only [E_2cyc]
      rw [hc]
      exact Nat.mul_le_mul_right _ hbound
    have h3 : ∀ k' ∈ Finset.univ.erase k, (E_same k').card = (n - 1)! * (n !) ^ 2 := by
      intro k' hk'
      have hne : k ≠ k' := (mem_erase.mp hk').1.symm
      have hc := hcard_pair k k' hne (fun π₁ π₂ ↦ π₂ v = π₁ v)
      have hcnt : #{p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) | p.2 v = p.1 v} =
          (n - 1)! * n ! := by
        have hfib : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
            p.2 v = p.1 v) =
            (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion fun π₁ ↦
              (Finset.univ.filter fun π₂ : Equiv.Perm (Fin n) ↦ π₂ v = π₁ v).image
                (fun π₂ ↦ (π₁, π₂)) := by
          ext ⟨π₁, π₂⟩; simp
        rw [hfib, card_biUnion]
        · calc ∑ π₁ : Equiv.Perm (Fin n),
                ((Finset.univ.filter fun π₂ : Equiv.Perm (Fin n) ↦ π₂ v = π₁ v).image
                  (fun π₂ ↦ (π₁, π₂))).card
              = ∑ π₁ : Equiv.Perm (Fin n), (n - 1)! := by
                refine sum_congr rfl fun π₁ _ ↦ ?_
                rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
                have hfix := Equiv.Perm.card_filter_forall_eq_of_injOn ({v} : Finset (Fin n))
                  (fun _ ↦ π₁ v) (by simp [Set.InjOn])
                simpa [Fintype.card_fin] using hfix
            _ = n ! * (n - 1)! := by
                rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
            _ = (n - 1)! * n ! := Nat.mul_comm _ _
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hxa hxb
          obtain ⟨_, _, rfl⟩ := mem_image.mp hxa
          obtain ⟨_, _, heq⟩ := mem_image.mp hxb
          exact hab (Prod.mk.inj heq).1.symm
      have heq_same : (E_same k').card =
          #{p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) | p.2 v = p.1 v} * n ! := by
        rw [← hc]
        congr 1; ext σ; simp [E_same]
      rw [heq_same, hcnt]
      ring
    have h4 : ∀ k' ∈ Finset.univ.erase k, (E_rev k').card = (n - 1)! * (n !) ^ 2 := by
      intro k' hk'
      have hne : k ≠ k' := (mem_erase.mp hk').1.symm
      have hc := hcard_pair k k' hne (fun π₁ π₂ ↦ π₂ (π₁ v) = v)
      have hcnt : #{p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) | p.2 (p.1 v) = v} =
          (n - 1)! * n ! := by
        have hfib : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
            p.2 (p.1 v) = v) =
            (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion fun π₁ ↦
              (Finset.univ.filter fun π₂ : Equiv.Perm (Fin n) ↦ π₂ (π₁ v) = v).image
                (fun π₂ ↦ (π₁, π₂)) := by
          ext ⟨π₁, π₂⟩; simp
        rw [hfib, card_biUnion]
        · calc ∑ π₁ : Equiv.Perm (Fin n),
                ((Finset.univ.filter fun π₂ : Equiv.Perm (Fin n) ↦ π₂ (π₁ v) = v).image
                  (fun π₂ ↦ (π₁, π₂))).card
              = ∑ π₁ : Equiv.Perm (Fin n), (n - 1)! := by
                refine sum_congr rfl fun π₁ _ ↦ ?_
                rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
                have hfix := Equiv.Perm.card_filter_forall_eq_of_injOn ({π₁ v} : Finset (Fin n))
                  (fun _ ↦ v) (by simp [Set.InjOn])
                simpa [Fintype.card_fin] using hfix
            _ = n ! * (n - 1)! := by
                rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
            _ = (n - 1)! * n ! := Nat.mul_comm _ _
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hxa hxb
          obtain ⟨_, _, rfl⟩ := mem_image.mp hxa
          obtain ⟨_, _, heq⟩ := mem_image.mp hxb
          exact hab (Prod.mk.inj heq).1.symm
      have heq_rev : (E_rev k').card =
          #{p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) | p.2 (p.1 v) = v} * n ! := by
        rw [← hc]
        congr 1; ext σ; simp [E_rev]
      rw [heq_rev, hcnt]
      ring
    have hcard_er : (Finset.univ.erase k).card = 2 := by
      rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
    calc #{σ : Fin 3 → Equiv.Perm (Fin n) | (v, k) ∈ badMultiEdgeSet σ}
        ≤ (E_loop ∪ E_2cyc ∪ ((Finset.univ.erase k).biUnion E_same) ∪
            ((Finset.univ.erase k).biUnion E_rev)).card := card_le_card hsub
      _ ≤ E_loop.card + E_2cyc.card +
            ((Finset.univ.erase k).biUnion E_same).card +
            ((Finset.univ.erase k).biUnion E_rev).card := by
          have := card_union_le (E_loop ∪ E_2cyc ∪ ((Finset.univ.erase k).biUnion E_same))
            ((Finset.univ.erase k).biUnion E_rev)
          have := card_union_le (E_loop ∪ E_2cyc) ((Finset.univ.erase k).biUnion E_same)
          have := card_union_le E_loop E_2cyc
          omega
      _ ≤ E_loop.card + E_2cyc.card +
            (∑ k' ∈ Finset.univ.erase k, (E_same k').card) +
            (∑ k' ∈ Finset.univ.erase k, (E_rev k').card) := by
          have := card_biUnion_le (s := Finset.univ.erase k) (t := E_same)
          have := card_biUnion_le (s := Finset.univ.erase k) (t := E_rev)
          omega
      _ ≤ (n - 1)! * (n !) ^ 2 + (n - 1)! * (n !) ^ 2 +
            2 * ((n - 1)! * (n !) ^ 2) + 2 * ((n - 1)! * (n !) ^ 2) := by
          rw [sum_congr rfl h3, sum_congr rfl h4, sum_const, hcard_er, smul_eq_mul]
          omega
      _ = (1 + 1 + 4) * (n - 1)! * (n !) ^ 2 := by ring
  have hnat : (∑ σ : Fin 3 → Equiv.Perm (Fin n), badMultiEdgeCount σ) ≤ 18 * (n !) ^ 3 := by
    rw [hswap]
    calc ∑ p : Fin n × Fin 3, #{σ : Fin 3 → Equiv.Perm (Fin n) | p ∈ badMultiEdgeSet σ}
        ≤ ∑ _p : Fin n × Fin 3, (1 + 1 + 4) * (n - 1)! * (n !) ^ 2 :=
          sum_le_sum fun p _ ↦ hper_p p
      _ = (3 * n) * (6 * (n - 1)! * (n !) ^ 2) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            smul_eq_mul]; ring
      _ = 18 * (n * (n - 1)!) * (n !) ^ 2 := by ring
      _ = 18 * (n !) ^ 3 := by
          have hfac : n * (n - 1)! = n ! := by
            cases n with
            | zero => omega
            | succ m => simp [Nat.factorial_succ]
          rw [hfac]; ring
  exact_mod_cast hnat

/-- Core cycle-realization count (`main.tex` line 374): for any injective `v : Fin ℓ → Fin n`
(`3 ≤ ℓ < n`), the number of triples `σ : Fin 3 → Perm (Fin n)` realizing all `ℓ` edges of the
cycle `(v 0, …, v (ℓ-1))` satisfies `count * (n - ℓ)^ℓ ≤ 6^ℓ * (n!)^3`. -/
theorem card_permTriple_cycle_le {n ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓn : ℓ < n)
    (v : Fin ℓ → Fin n) (hv : Function.Injective v) :
    #{σ : Fin 3 → Equiv.Perm (Fin n) |
        ∀ i : Fin ℓ, (permSimpleGraph σ).Adj (v i)
          (v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)} *
      (n - ℓ) ^ ℓ ≤ 6 ^ ℓ * (n !) ^ 3 := by
  classical
  let next : Fin ℓ → Fin ℓ := fun i ↦ ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  let src (cfg : Fin ℓ → Fin 3 × Bool) (i : Fin ℓ) : Fin n :=
    if (cfg i).2 then v (next i) else v i
  let tgt (cfg : Fin ℓ → Fin 3 × Bool) (i : Fin ℓ) : Fin n :=
    if (cfg i).2 then v i else v (next i)
  have hnext_inj : Function.Injective next := by
    intro i j hnext
    have hmod : (i.1 + 1) % ℓ = (j.1 + 1) % ℓ := congrArg Fin.val hnext
    have hi := i.2
    have hj := j.2
    by_cases h1 : i.1 + 1 < ℓ <;> by_cases h2 : j.1 + 1 < ℓ
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; exact Fin.ext (by omega)
    · have hj1 : j.1 + 1 = ℓ := by omega
      rw [Nat.mod_eq_of_lt h1, hj1, Nat.mod_self] at hmod; omega
    · have hi1 : i.1 + 1 = ℓ := by omega
      rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
    · exact Fin.ext (by omega)
  have hnext_not_invol : ∀ i j : Fin ℓ, i = next j → next i = j → False := by
    intro i j h1 h2
    have h1v : i.1 = (j.1 + 1) % ℓ := congrArg Fin.val h1
    have h2v : (i.1 + 1) % ℓ = j.1 := congrArg Fin.val h2
    have hmod : (j.1 + 2) % ℓ = j.1 := by
      rw [h1v] at h2v
      have hadd : ((j.1 + 1) % ℓ + 1) % ℓ = (j.1 + 2) % ℓ := by
        rw [Nat.mod_add_mod]
      exact hadd.symm.trans h2v
    have hjlt := j.2
    by_cases hwrap : j.1 + 2 < ℓ
    · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
    · have : (j.1 + 2) % ℓ = j.1 + 2 - ℓ := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hmod; omega
  have hsub : (Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
      ∀ i : Fin ℓ, (permSimpleGraph σ).Adj (v i) (v (next i))) ⊆
      (Finset.univ : Finset (Fin ℓ → Fin 3 × Bool)).biUnion fun cfg ↦
        Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
          ∀ i : Fin ℓ, σ (cfg i).1 (src cfg i) = tgt cfg i := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    have hch : ∀ i : Fin ℓ, ∃ p : Fin 3 × Bool,
        σ p.1 (if p.2 then v (next i) else v i) = (if p.2 then v i else v (next i)) := by
      intro i
      obtain ⟨_, k, hk | hk⟩ := (permSimpleGraph_adj_iff σ _ _).mp (hσ i)
      · exact ⟨(k, false), by simpa using hk⟩
      · exact ⟨(k, true), by simpa using hk⟩
    choose cfg hcfg using hch
    exact mem_biUnion.mpr ⟨cfg, mem_univ _, mem_filter.mpr ⟨mem_univ _, hcfg⟩⟩
  have hper_cfg : ∀ cfg : Fin ℓ → Fin 3 × Bool,
      #{σ : Fin 3 → Equiv.Perm (Fin n) |
          ∀ i : Fin ℓ, σ (cfg i).1 (src cfg i) = tgt cfg i} * (n - ℓ) ^ ℓ ≤ (n !) ^ 3 := by
    intro cfg
    let I (c : Fin 3) : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ (cfg i).1 = c
    have hsum_I : ∑ c : Fin 3, (I c).card = ℓ := by
      have hpart : (Finset.univ : Finset (Fin ℓ)) = Finset.univ.biUnion I := by
        ext i; simp [I]
      have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint I :=
        fun a _ b _ hab ↦ disjoint_left.mpr fun i ha hb ↦
          hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
      have hc := congrArg Finset.card hpart
      rw [card_univ, Fintype.card_fin, card_biUnion hdisj] at hc
      exact hc.symm
    have hprod_card :
        #{σ : Fin 3 → Equiv.Perm (Fin n) |
            ∀ i : Fin ℓ, σ (cfg i).1 (src cfg i) = tgt cfg i} =
        ∏ c : Fin 3, #{π : Equiv.Perm (Fin n) | ∀ i ∈ I c, π (src cfg i) = tgt cfg i} := by
      have heq : (Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
          ∀ i : Fin ℓ, σ (cfg i).1 (src cfg i) = tgt cfg i) =
          Fintype.piFinset fun c : Fin 3 ↦
            Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
              ∀ i ∈ I c, π (src cfg i) = tgt cfg i := by
        ext σ
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, I]
        constructor
        · intro h c i hi; rw [← hi]; exact h i
        · intro h i; exact h (cfg i).1 i rfl
      rw [heq, Fintype.card_piFinset]
    have hper_c : ∀ c : Fin 3,
        #{π : Equiv.Perm (Fin n) | ∀ i ∈ I c, π (src cfg i) = tgt cfg i} *
          (n - ℓ) ^ (I c).card ≤ n ! := by
      intro c
      by_cases hvalid : Set.InjOn (src cfg) (I c : Set (Fin ℓ)) ∧
          Set.InjOn (tgt cfg) (I c : Set (Fin ℓ))
      · rcases hvalid with ⟨hinj_s, hinj_t⟩
        let U : Finset (Fin n) := (I c).image (src cfg)
        have hU_card : U.card = (I c).card := Finset.card_image_of_injOn hinj_s
        let f : Fin n → Fin n := fun u ↦
          if h : ∃ i ∈ I c, src cfg i = u then tgt cfg h.choose else u
        have hf_eq : ∀ i ∈ I c, f (src cfg i) = tgt cfg i := by
          intro i hi
          have hex : ∃ j ∈ I c, src cfg j = src cfg i := ⟨i, hi, rfl⟩
          simp only [f, hex, ↓reduceDIte]
          have hch := hex.choose_spec
          have : hex.choose = i := hinj_s hch.1 hi hch.2
          rw [this]
        have hf_inj : Set.InjOn f U := by
          intro u₁ hu₁ u₂ hu₂ hab
          obtain ⟨i₁, hi₁, rfl⟩ := mem_image.mp (mem_coe.mp hu₁)
          obtain ⟨i₂, hi₂, rfl⟩ := mem_image.mp (mem_coe.mp hu₂)
          rw [hf_eq i₁ hi₁, hf_eq i₂ hi₂] at hab
          exact congrArg (src cfg) (hinj_t hi₁ hi₂ hab)
        have hcnt : #{π : Equiv.Perm (Fin n) | ∀ i ∈ I c, π (src cfg i) = tgt cfg i} =
            (n - (I c).card)! := by
          have hfix := Equiv.Perm.card_filter_forall_eq_of_injOn U f hf_inj
          rw [Fintype.card_fin, hU_card] at hfix
          rw [← hfix]
          congr 1; ext π
          simp only [mem_filter, mem_univ, true_and, U, mem_image]
          constructor
          · rintro h u ⟨i, hi, rfl⟩; rw [hf_eq i hi]; exact h i hi
          · intro h i hi; rw [← hf_eq i hi]; exact h (src cfg i) ⟨i, hi, rfl⟩
        rw [hcnt]
        have hm_le : (I c).card ≤ ℓ := by
          have := card_le_univ (I c); simpa using this
        have hdesc : (n - ℓ) ^ (I c).card ≤ n.descFactorial (I c).card := by
          have haux : ∀ m : ℕ, m ≤ ℓ → (n - ℓ) ^ m ≤ n.descFactorial m := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ih =>
              intro hm1
              rw [pow_succ, Nat.descFactorial_succ, mul_comm (n - m)]
              have hstep : n - ℓ ≤ n - m := by omega
              exact Nat.mul_le_mul (ih (by omega)) hstep
          exact haux (I c).card hm_le
        calc (n - (I c).card)! * (n - ℓ) ^ (I c).card
            ≤ (n - (I c).card)! * n.descFactorial (I c).card := Nat.mul_le_mul_left _ hdesc
          _ = n ! := Nat.factorial_mul_descFactorial (by omega)
      · have hempty : #{π : Equiv.Perm (Fin n) | ∀ i ∈ I c, π (src cfg i) = tgt cfg i} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro π _ hπ
          apply hvalid
          refine ⟨fun i hi j hj hsrc ↦ ?_, fun i hi j hj htgt ↦ ?_⟩
          · have htgt : tgt cfg i = tgt cfg j := (hπ i hi).symm.trans (hsrc ▸ hπ j hj)
            by_contra hne
            dsimp only [src, tgt] at hsrc htgt
            cases hbi : (cfg i).2 <;> cases hbj : (cfg j).2 <;>
              simp only [hbi, hbj, ↓reduceIte, Bool.false_eq_true] at hsrc htgt
            · exact hne (hv hsrc)
            · exact hnext_not_invol i j (hv hsrc) (hv htgt)
            · exact hnext_not_invol j i (hv hsrc).symm (hv htgt).symm
            · exact hne (hnext_inj (hv hsrc))
          · have hsrc : src cfg i = src cfg j :=
              π.injective ((hπ i hi).trans (htgt.trans (hπ j hj).symm))
            by_contra hne
            dsimp only [src, tgt] at hsrc htgt
            cases hbi : (cfg i).2 <;> cases hbj : (cfg j).2 <;>
              simp only [hbi, hbj, ↓reduceIte, Bool.false_eq_true] at hsrc htgt
            · exact hne (hv hsrc)
            · exact hnext_not_invol i j (hv hsrc) (hv htgt)
            · exact hnext_not_invol j i (hv hsrc).symm (hv htgt).symm
            · exact hne (hv htgt)
        rw [hempty, zero_mul]; exact Nat.zero_le _
    have hpow_split : (n - ℓ) ^ ℓ = ∏ c : Fin 3, (n - ℓ) ^ (I c).card := by
      rw [Finset.prod_pow_eq_pow_sum, hsum_I]
    rw [hprod_card, hpow_split, ← Finset.prod_mul_distrib]
    calc ∏ c : Fin 3, #{π : Equiv.Perm (Fin n) | ∀ i ∈ I c, π (src cfg i) = tgt cfg i} *
            (n - ℓ) ^ (I c).card
        ≤ ∏ _c : Fin 3, n ! := Finset.prod_le_prod fun c _ ↦ hper_c c
      _ = (n !) ^ 3 := by simp
  calc #{σ : Fin 3 → Equiv.Perm (Fin n) |
          ∀ i : Fin ℓ, (permSimpleGraph σ).Adj (v i) (v (next i))} * (n - ℓ) ^ ℓ
      ≤ (∑ cfg : Fin ℓ → Fin 3 × Bool,
          #{σ : Fin 3 → Equiv.Perm (Fin n) |
            ∀ i : Fin ℓ, σ (cfg i).1 (src cfg i) = tgt cfg i}) * (n - ℓ) ^ ℓ :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ cfg : Fin ℓ → Fin 3 × Bool,
          #{σ : Fin 3 → Equiv.Perm (Fin n) |
            ∀ i : Fin ℓ, σ (cfg i).1 (src cfg i) = tgt cfg i} * (n - ℓ) ^ ℓ := Finset.sum_mul ..
    _ ≤ ∑ _cfg : Fin ℓ → Fin 3 × Bool, (n !) ^ 3 := sum_le_sum fun cfg _ ↦ hper_cfg cfg
    _ = 6 ^ ℓ * (n !) ^ 3 := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, Fintype.card_fin, smul_eq_mul]

/-- Expected number of short simple cycles (`3 ≤ ℓ ≤ L`, `4 * L ≤ n`) is at most `8^(L + 1)`. -/
theorem sum_shortCycleCount_le {n L : ℕ} (hLn : 4 * L ≤ n) :
    (∑ σ : Fin 3 → Equiv.Perm (Fin n), (shortCycleCount (permSimpleGraph σ) L : ℝ)) ≤
      (8 : ℝ) ^ (L + 1) * ((n ! : ℝ) ^ 3) := by
  classical
  have hswap : (∑ σ : Fin 3 → Equiv.Perm (Fin n), (shortCycleCount (permSimpleGraph σ) L : ℝ)) =
      ∑ ℓ ∈ Finset.Icc 3 L, ∑ v ∈ (Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective,
        (#{σ : Fin 3 → Equiv.Perm (Fin n) |
          ∀ i : Fin ℓ, (permSimpleGraph σ).Adj (v i)
            (v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)} : ℝ) := by
    simp only [shortCycleCount, Nat.cast_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    have hinner : ∀ σ : Fin 3 → Equiv.Perm (Fin n),
        ((directedCycleFinset (permSimpleGraph σ) ℓ).card : ℝ) =
        ∑ v ∈ (Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective,
          if ∀ i : Fin ℓ, (permSimpleGraph σ).Adj (v i)
              (v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)
          then (1 : ℝ) else 0 := by
      intro σ
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      congr 1; ext v; simp [directedCycleFinset]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun v _ ↦ by
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  have hper_l : ∀ ℓ ∈ Finset.Icc 3 L,
      (∑ v ∈ (Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective,
        (#{σ : Fin 3 → Equiv.Perm (Fin n) |
          ∀ i : Fin ℓ, (permSimpleGraph σ).Adj (v i)
            (v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)} : ℝ)) ≤
      (8 : ℝ) ^ ℓ * ((n ! : ℝ) ^ 3) := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ := (mem_Icc.mp hℓ).1
    have hℓL : ℓ ≤ L := (mem_Icc.mp hℓ).2
    have h4ℓ : 4 * ℓ ≤ n := by omega
    have hℓn : ℓ < n := by omega
    have hpos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) ^ ℓ := by
      have : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - ℓ)
      positivity
    have hterm : ∀ v ∈ (Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective,
        (#{σ : Fin 3 → Equiv.Perm (Fin n) |
          ∀ i : Fin ℓ, (permSimpleGraph σ).Adj (v i)
            (v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)} : ℝ) ≤
        ((6 : ℝ) / ((n - ℓ : ℕ) : ℝ)) ^ ℓ * ((n ! : ℝ) ^ 3) := by
      intro v hv
      have hnat : (#{σ : Fin 3 → Equiv.Perm (Fin n) |
            ∀ i : Fin ℓ, (permSimpleGraph σ).Adj (v i)
              (v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)} : ℝ) *
            ((n - ℓ : ℕ) : ℝ) ^ ℓ ≤ (6 : ℝ) ^ ℓ * ((n ! : ℝ) ^ 3) := by
        exact_mod_cast card_permTriple_cycle_le hℓ3 hℓn v (mem_filter.mp hv).2
      rw [div_pow, mul_comm ((6 : ℝ) ^ ℓ / _), ← mul_div_assoc, le_div_iff₀ hpos]
      linarith
    have hcard_inj : ((Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective).card ≤
        n ^ ℓ :=
      (card_le_univ _).trans_eq (by simp)
    have hratio : (6 : ℝ) * (n : ℝ) / ((n - ℓ : ℕ) : ℝ) ≤ 8 := by
      have hsub_cast : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
      rw [hsub_cast, div_le_iff₀ (by
        have : (ℓ : ℝ) < (n : ℝ) := by exact_mod_cast hℓn
        linarith)]
      have : 4 * (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4ℓ
      linarith
    calc ∑ v ∈ (Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective, _
        ≤ ∑ _v ∈ (Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective,
            ((6 : ℝ) / ((n - ℓ : ℕ) : ℝ)) ^ ℓ * ((n ! : ℝ) ^ 3) := sum_le_sum hterm
      _ = (((Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective).card : ℝ) *
            (((6 : ℝ) / ((n - ℓ : ℕ) : ℝ)) ^ ℓ * ((n ! : ℝ) ^ 3)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ ℓ * (((6 : ℝ) / ((n - ℓ : ℕ) : ℝ)) ^ ℓ * ((n ! : ℝ) ^ 3)) := by
          gcongr; exact_mod_cast hcard_inj
      _ = ((6 : ℝ) * (n : ℝ) / ((n - ℓ : ℕ) : ℝ)) ^ ℓ * ((n ! : ℝ) ^ 3) := by
          rw [← mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ (8 : ℝ) ^ ℓ * ((n ! : ℝ) ^ 3) := by gcongr
  calc ∑ ℓ ∈ Finset.Icc 3 L, _
      ≤ ∑ ℓ ∈ Finset.Icc 3 L, (8 : ℝ) ^ ℓ * ((n ! : ℝ) ^ 3) := sum_le_sum hper_l
    _ = (∑ ℓ ∈ Finset.Icc 3 L, (8 : ℝ) ^ ℓ) * ((n ! : ℝ) ^ 3) := (Finset.sum_mul ..).symm
    _ ≤ (8 : ℝ) ^ (L + 1) * ((n ! : ℝ) ^ 3) := by
        gcongr
        have hsub_range : Finset.Icc 3 L ⊆ Finset.range (L + 1) := by
          intro x hx; rw [mem_range]; have := (mem_Icc.mp hx).2; omega
        calc ∑ ℓ ∈ Finset.Icc 3 L, (8 : ℝ) ^ ℓ
            ≤ ∑ ℓ ∈ Finset.range (L + 1), (8 : ℝ) ^ ℓ :=
              sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
          _ ≤ (8 : ℝ) ^ (L + 1) := by
              have hgeom : (∑ ℓ ∈ Finset.range (L + 1), (8 : ℝ) ^ ℓ) * (8 - 1) =
                  (8 : ℝ) ^ (L + 1) - 1 := by
                simpa using (geom_sum_mul (8 : ℝ) (L + 1))
              linarith [show (0 : ℝ) ≤ ∑ ℓ ∈ Finset.range (L + 1), (8 : ℝ) ^ ℓ by positivity]

/-- **Observation 3.3 (`main.tex` line 369)**: for `n ≥ 2^100` and `L = ⌊log₂ n / 100⌋`, the
probability that `shortCycleCount (permSimpleGraph σ) L + badMultiEdgeCount σ ≥ n^(3/10)` is
at most `n^(-1/5)`. -/
theorem prob_shortCycle_or_badMulti_ge_le {n : ℕ} (hn : 2 ^ 100 ≤ n) :
    let L := Nat.floor (Real.logb 2 (n : ℝ) / 100)
    (#{σ : Fin 3 → Equiv.Perm (Fin n) |
        (n : ℝ) ^ (3 / 10 : ℝ) ≤
          (shortCycleCount (permSimpleGraph σ) L + badMultiEdgeCount σ : ℝ)} : ℝ) /
      ((n ! : ℝ) ^ 3) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
  classical
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn; exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := le_trans (by norm_num) hn; exact_mod_cast this
  have hlog_ge : (100 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : Real.logb 2 ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    simpa [Real.logb_pow] using h2
  have hlog_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
    have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos h2n
    simpa [Real.logb_pow] using h
  have h4L : 4 * L ≤ n := by
    have hL_le : (L : ℝ) ≤ Real.logb 2 (n : ℝ) / 100 := Nat.floor_le (by linarith)
    have : (4 * L : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have h8L : (8 : ℝ) ^ (L + 1) ≤ 8 * (n : ℝ) ^ (3 / 100 : ℝ) := by
    rw [pow_succ, mul_comm ((8 : ℝ) ^ L) 8]
    gcongr
    have h8eq : (8 : ℝ) ^ L = (2 : ℝ) ^ (3 * (L : ℝ)) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
      push_cast; ring_nf
    rw [h8eq]
    have h3L : 3 * (L : ℝ) ≤ (3 / 100 : ℝ) * Real.logb 2 (n : ℝ) := by
      have := Nat.floor_le (a := Real.logb 2 (n : ℝ) / 100) (by linarith)
      linarith
    calc (2 : ℝ) ^ (3 * (L : ℝ))
        ≤ (2 : ℝ) ^ ((3 / 100 : ℝ) * Real.logb 2 (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h3L
      _ = ((2 : ℝ) ^ (Real.logb 2 (n : ℝ))) ^ (3 / 100 : ℝ) := by
          rw [mul_comm, Real.rpow_mul (by norm_num)]
      _ = (n : ℝ) ^ (3 / 100 : ℝ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  have hn_007 : (26 : ℝ) ≤ (n : ℝ) ^ (7 / 100 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (100 : ℝ)) ^ (7 / 100 : ℝ) ≤ (n : ℝ) ^ (7 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [show (2 : ℝ) ^ (100 : ℝ) = (2 : ℝ) ^ (100 : ℕ) by norm_cast]
      exact_mod_cast hn
    have h2 : ((2 : ℝ) ^ (100 : ℝ)) ^ (7 / 100 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by
      rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * (7 / 100 : ℝ) = (7 : ℕ) by norm_num,
        Real.rpow_natCast]
    linarith [show (26 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) by norm_num]
  have h1_le_n03 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 100 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hexp_bound : (8 : ℝ) ^ (L + 1) + 18 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have hsplit : (n : ℝ) ^ (1 / 10 : ℝ) = (n : ℝ) ^ (7 / 100 : ℝ) * (n : ℝ) ^ (3 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith
  have hsum_tot :
      (∑ σ : Fin 3 → Equiv.Perm (Fin n),
        (shortCycleCount (permSimpleGraph σ) L + badMultiEdgeCount σ : ℝ)) ≤
      (n : ℝ) ^ (1 / 10 : ℝ) * ((n ! : ℝ) ^ 3) := by
    have h1 := sum_shortCycleCount_le (n := n) (L := L) h4L
    have h2 := sum_badMultiEdgeCount_le (n := n) (le_trans (by norm_num) hn)
    have hadd : (∑ σ : Fin 3 → Equiv.Perm (Fin n),
        (shortCycleCount (permSimpleGraph σ) L + badMultiEdgeCount σ : ℝ)) =
        (∑ σ : Fin 3 → Equiv.Perm (Fin n), (shortCycleCount (permSimpleGraph σ) L : ℝ)) +
        (∑ σ : Fin 3 → Equiv.Perm (Fin n), (badMultiEdgeCount σ : ℝ)) := by
      rw [← Finset.sum_add_distrib]
    rw [hadd]
    have hfac_nn : (0 : ℝ) ≤ (n ! : ℝ) ^ 3 := by positivity
    nlinarith
  let B := Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
    (n : ℝ) ^ (3 / 10 : ℝ) ≤ (shortCycleCount (permSimpleGraph σ) L + badMultiEdgeCount σ : ℝ)
  have hmarkov : (B.card : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) ≤
      (n : ℝ) ^ (1 / 10 : ℝ) * ((n ! : ℝ) ^ 3) := by
    calc (B.card : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ)
        = ∑ _σ ∈ B, (n : ℝ) ^ (3 / 10 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ B, (shortCycleCount (permSimpleGraph σ) L + badMultiEdgeCount σ : ℝ) :=
          sum_le_sum fun σ hσ ↦ (mem_filter.mp hσ).2
      _ ≤ ∑ σ : Fin 3 → Equiv.Perm (Fin n),
            (shortCycleCount (permSimpleGraph σ) L + badMultiEdgeCount σ : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ ↦ by positivity
      _ ≤ (n : ℝ) ^ (1 / 10 : ℝ) * ((n ! : ℝ) ^ 3) := hsum_tot
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) ^ 3 := by positivity
  have hn310_pos : (0 : ℝ) < (n : ℝ) ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  rw [div_le_iff₀ hfac_pos]
  have hmul : (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (3 / 10 : ℝ) = (n : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hle : (B.card : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) ≤
      ((n : ℝ) ^ (-(1 / 5 : ℝ)) * ((n ! : ℝ) ^ 3)) * (n : ℝ) ^ (3 / 10 : ℝ) := by
    calc (B.card : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ)
        ≤ (n : ℝ) ^ (1 / 10 : ℝ) * ((n ! : ℝ) ^ 3) := hmarkov
      _ = ((n : ℝ) ^ (-(1 / 5 : ℝ)) * ((n ! : ℝ) ^ 3)) * (n : ℝ) ^ (3 / 10 : ℝ) := by
          rw [← hmul]; ring
  exact le_of_mul_le_mul_right hle hn310_pos

end Observation33

end Papers.arxiv_2401_09585
