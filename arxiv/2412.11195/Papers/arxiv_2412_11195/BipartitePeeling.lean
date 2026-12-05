module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Frédéric
   Magniez, Ioan Todinca, "Deterministic Even-Cycle Detection in Broadcast CONGEST",
   arXiv:2412.11195, https://arxiv.org/abs/2412.11195. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Sym2

/-!
# Cycle Utilities, 4-Cycle Density, Burr's Lemma, and Bipartite Peeling

This file provides the foundational graph-theoretic components of Fraigniaud, Luce, Magniez, and
Todinca, *Deterministic Even-Cycle Detection in Broadcast CONGEST* (`arXiv:2412.11195`):

* Cycle and simple-path list constructors (`cycleGraph_isContained_of_list`, `IsSimplePathList`).
* Exact-length simple-path reachability `reachableByPath` (`R_ℓ(v)`).
* Lemma 1 (`lem:densitu-for-4cycles`, `main.tex:139-153`): 4-cycle density threshold `2n`.
* Lemma 4 (`lem:de-Burr`, `main.tex:391-393`): Burr's lemma on bipartite subgraphs with at least
  half the edges.
* Fact 4 (`fact:size_edges`, `main.tex:408-422`): dense bipartite subgraph `H = (X, Y, E_H)` with
  `X ⊆ R_ℓ(v)` and `∑ w ∈ R_ℓ(v), deg(w) ≤ 6 · |E_H|`.
* The iterated bipartite `k`-core peeling process (`main.tex:485-535`) together with Facts 6–9
  (`fact:deg_F`, `fact:deg_ker`, `fact:OUT_size`, `fact:size_IN`).

## Main definitions

* `Papers.arxiv_2412_11195.IsSimplePathList`: nonempty nodup consecutively adjacent vertex list.
* `Papers.arxiv_2412_11195.reachableByPath`: vertices reachable by a length-`ℓ` simple path.
* `Papers.arxiv_2412_11195.IsBipEdgeSet`: edge subset of a bipartite graph on `(X, Y)`.
* `Papers.arxiv_2412_11195.PeelState`, `peelStep`, `peelBipartite`, `peelCoreEdges`:
  iterated bipartite peeling process and surviving core edges.

## Main results

* `Papers.arxiv_2412_11195.cycleGraph_isContained_of_list`: constructs `cycleGraph L.length ⊑ G`.
* `Papers.arxiv_2412_11195.exists_cycle4_of_sum_neighbor_degree_gt`: Lemma 1.
* `Papers.arxiv_2412_11195.exists_bipartite_subgraph_card_edgeFinset_ge`: Lemma 4 (Burr).
* `Papers.arxiv_2412_11195.exists_dense_bipartite_subgraph`: Fact 4 (`fact:size_edges`).
* `Papers.arxiv_2412_11195.peelBipartite_deg_in_ge`: Fact 6 (`fact:deg_F`).
* `Papers.arxiv_2412_11195.peelBipartite_core_deg_ge`: Fact 7 (`fact:deg_ker`).
* `Papers.arxiv_2412_11195.peelBipartite_out_card_lt`: Fact 8 (`fact:OUT_size`).
* `Papers.arxiv_2412_11195.peelBipartite_in_card_le`: Fact 9 (`fact:size_IN`).
-/

public section

namespace Papers.arxiv_2412_11195

open SimpleGraph

/-! ### Cycle and simple-path list utilities -/

/-- If `L : List V` has length at least `3`, no duplicate entries, consecutive adjacent vertices,
and its last vertex is adjacent to its first vertex in `G`, then `G` contains a copy of
`cycleGraph L.length`. -/
theorem cycleGraph_isContained_of_list {V : Type*} {G : SimpleGraph V} {L : List V}
    (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi))
    (hwrap : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega))) :
    cycleGraph L.length ⊑ G := by
  refine ⟨⟨⟨fun i : Fin L.length => L[i.val], ?_⟩, ?_⟩⟩
  · intro a b hab
    rw [cycleGraph_adj'] at hab
    have hstep : ∀ x y : Fin L.length, (y - x).val = 1 → G.Adj L[x.val] L[y.val] := by
      intro x y hdiff
      have hmod : (y.val + (L.length - x.val)) % L.length = 1 := by
        simpa [Fin.val_sub, Nat.add_comm] using hdiff
      by_cases hx : x.val + 1 < L.length
      · have hy : y.val = x.val + 1 := by
          have hxlt := x.isLt
          have hylt := y.isLt
          by_cases hle : x.val ≤ y.val
          · have h1 : y.val + (L.length - x.val) = L.length + (y.val - x.val) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
            omega
          · have h1 : y.val + (L.length - x.val) < L.length := by omega
            rw [Nat.mod_eq_of_lt h1] at hmod
            omega
        simpa [hy] using hadj x.val hx
      · have hxlast : x.val = L.length - 1 := by omega
        have hy0 : y.val = 0 := by
          have hylt := y.isLt
          have h1 : y.val + (L.length - x.val) = y.val + 1 := by omega
          rw [h1] at hmod
          by_cases hyl : y.val + 1 < L.length
          · rw [Nat.mod_eq_of_lt hyl] at hmod
            omega
          · have : y.val + 1 = L.length := by omega
            rw [this, Nat.mod_self] at hmod
            omega
        simpa [hxlast, hy0] using hwrap
    rcases hab with h1 | h2
    · exact (hstep b a h1).symm
    · exact hstep a b h2
  · intro i j hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)

/-- A `List V` represents a simple path in `G` when it is nonempty, nodup, and consecutively
adjacent. -/
structure IsSimplePathList {V : Type*} (G : SimpleGraph V) (L : List V) : Prop where
  /-- The list is nonempty. -/
  ne_nil : L ≠ []
  /-- All vertices in the list are distinct. -/
  nodup : L.Nodup
  /-- Consecutive entries are adjacent in `G`. -/
  adj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)

/-- Convert a simple path list `L` into a `G.Walk` from its head to its last vertex with
`p.IsPath`, `p.support = L`, and `p.length + 1 = L.length`. -/
theorem exists_walk_of_isSimplePathList {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : IsSimplePathList G L) :
    ∃ (p : G.Walk (L.head hL.ne_nil) (L.getLast hL.ne_nil)),
      p.IsPath ∧ p.support = L ∧ p.length + 1 = L.length := by
  rcases hL with ⟨hne, hnodup, hadj⟩
  induction L with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl⟩
    | cons b t' =>
      have hne' : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hnodup' : (b :: t').Nodup := (List.nodup_cons.mp hnodup).2
      have ha_notmem : a ∉ b :: t' := (List.nodup_cons.mp hnodup).1
      have hadj_ab : G.Adj a b := hadj 0 (by simp)
      have hadj' : ∀ (i : ℕ) (hi : i + 1 < (b :: t').length),
          G.Adj ((b :: t')[i]'(by omega)) ((b :: t')[i + 1]'hi) := by
        intro i hi
        exact hadj (i + 1) (by simpa using Nat.succ_lt_succ hi)
      obtain ⟨p, hp, hsupp, hlen⟩ := ih hne' hnodup' hadj'
      refine ⟨Walk.cons (u := a) (v := b) hadj_ab p, ?_, ?_, ?_⟩
      · exact Walk.IsPath.cons hp (by rwa [hsupp])
      · exact congrArg (a :: ·) hsupp
      · change p.length + 1 + 1 = (b :: t').length + 1
        omega

/-- Convert a `G.Walk u v` that is a path into an `IsSimplePathList`. -/
theorem isSimplePathList_support {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : IsSimplePathList G p.support := by
  refine ⟨Walk.support_ne_nil p, hp.support_nodup, ?_⟩
  intro i hi
  have hi' : i < p.length := by rw [Walk.length_support] at hi; omega
  have h1 : p.support[i]'(by omega) = p.getVert i :=
    (Walk.getVert_eq_support_getElem p (by omega)).symm
  have h2 : p.support[i + 1]'hi = p.getVert (i + 1) :=
    (Walk.getVert_eq_support_getElem p (by omega)).symm
  rw [h1, h2]
  exact Walk.adj_getVert_succ p hi'

/-! ### Reachable vertices by exact-length simple paths (`R_ℓ(v)`) -/

/-- The set `R_ℓ(v)` of vertices reachable from `v` by a simple path of length exactly `ℓ`
(`main.tex:105`). -/
noncomputable def reachableByPath {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun u => ∃ p : G.Walk v u, p.IsPath ∧ p.length = ℓ

/-- Membership characterization of `reachableByPath`. -/
theorem mem_reachableByPath {V : Type*} [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} {v u : V} :
    u ∈ reachableByPath G ℓ v ↔ ∃ p : G.Walk v u, p.IsPath ∧ p.length = ℓ := by
  classical
  simp [reachableByPath]

/-- Symmetry of reachability by an exact-length simple path. -/
theorem mem_reachableByPath_comm {V : Type*} [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} {v u : V} :
    u ∈ reachableByPath G ℓ v ↔ v ∈ reachableByPath G ℓ u := by
  simp only [mem_reachableByPath]
  constructor
  · rintro ⟨p, hp, hlen⟩
    exact ⟨p.reverse, hp.reverse, by simpa using hlen⟩
  · rintro ⟨p, hp, hlen⟩
    exact ⟨p.reverse, hp.reverse, by simpa using hlen⟩

/-- For `ℓ = 1`, `reachableByPath G 1 v` coincides with `G.neighborFinset v`. -/
theorem reachableByPath_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : reachableByPath G 1 v = G.neighborFinset v := by
  ext u
  rw [mem_reachableByPath, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨p, _, hlen⟩
    cases p with
    | nil => simp at hlen
    | cons h q =>
      cases q with
      | nil => exact h
      | cons _ _ => simp at hlen
  · intro huv
    refine ⟨Walk.cons huv Walk.nil, ?_, rfl⟩
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.nil, by simp [huv.ne]⟩

/-! ### Lemma 1: Local density for 4-cycles (`lem:densitu-for-4cycles`) -/

/-- Lemma 1 (`lem:densitu-for-4cycles`, `main.tex:139-153`): if there exists a vertex `v` in an
`n`-node graph `G` with `∑ u ∈ N(v), deg(u) > 2n`, then `G` contains a `4`-cycle. -/
theorem exists_cycle4_of_sum_neighbor_degree_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hsum : 2 * Fintype.card V < ∑ u ∈ G.neighborFinset v, G.degree u) :
    cycleGraph 4 ⊑ G := by
  set U : Finset V := G.neighborFinset v
  classical
  let rest : Finset V := Finset.univ.erase v
  by_cases hex : ∃ y ∈ rest, 1 < (G.neighborFinset y ∩ U).card
  · obtain ⟨y, hyrest, hycard⟩ := hex
    have hyv : y ≠ v := (Finset.mem_erase.mp hyrest).1
    obtain ⟨u, hu, u', hu', huu'⟩ := Finset.one_lt_card.mp hycard
    rcases Finset.mem_inter.mp hu with ⟨hyu, hvu⟩
    rcases Finset.mem_inter.mp hu' with ⟨hyu', hvu'⟩
    rw [SimpleGraph.mem_neighborFinset] at hyu hvu hyu' hvu'
    have hnodup : ([v, u, y, u'] : List V).Nodup := by
      simp [hvu.ne, hyv.symm, hvu'.ne, hyu.ne', huu', hyu'.ne]
    have h4 : cycleGraph ([v, u, y, u'] : List V).length ⊑ G :=
      cycleGraph_isContained_of_list (by simp) hnodup (by
        intro i hi
        match i with
        | 0 => exact hvu
        | 1 => exact hyu.symm
        | 2 => exact hyu'
        | i + 3 => simp at hi; omega) hvu'.symm
    simpa using h4
  · exfalso
    push Not at hex
    have hdeg_split : ∀ u ∈ U,
        G.degree u = 1 + ((G.neighborFinset u).erase v).card := by
      intro u hu
      have hvu : v ∈ G.neighborFinset u :=
        (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_erase_add_one hvu]
      omega
    have hdouble : ∑ u ∈ U, ((G.neighborFinset u).erase v).card =
        ∑ y ∈ rest, (G.neighborFinset y ∩ U).card := by
      have hlhs : ∑ u ∈ U, ((G.neighborFinset u).erase v).card =
          ∑ u ∈ U, ∑ y ∈ rest, if G.Adj u y then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext y
        simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_filter, rest,
          Finset.mem_univ, and_true]
      have hrhs : ∑ y ∈ rest, (G.neighborFinset y ∩ U).card =
          ∑ y ∈ rest, ∑ u ∈ U, if G.Adj u y then 1 else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
          G.adj_comm, and_comm]
      rw [hlhs, hrhs, Finset.sum_comm]
    have hle1 : ∑ u ∈ U, G.degree u = U.card + ∑ y ∈ rest, (G.neighborFinset y ∩ U).card := by
      rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one, hdouble]
    have hle2 : ∑ y ∈ rest, (G.neighborFinset y ∩ U).card ≤ rest.card := by
      calc ∑ y ∈ rest, (G.neighborFinset y ∩ U).card
          ≤ ∑ _y ∈ rest, 1 := Finset.sum_le_sum hex
        _ = rest.card := by simp
    have hUcard : U.card ≤ Fintype.card V := Finset.card_le_univ U
    have hrcard : rest.card ≤ Fintype.card V := Finset.card_le_univ rest
    omega

/-! ### Lemma 4: Burr's bipartite subgraph lemma (`lem:de-Burr`) -/

private def cutGraph {V : Type*} (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private instance instDecidableRelCutGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) : DecidableRel (cutGraph G c).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem cutGraph_le {V : Type*} (G : SimpleGraph V) (c : V → Bool) :
    cutGraph G c ≤ G := fun _ _ h => h.1

private theorem cutGraph_isBipartiteWith {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : V → Bool) :
    (cutGraph G c).IsBipartiteWith
      ((Finset.univ.filter fun v => c v = false : Finset V) : Set V)
      ((Finset.univ.filter fun v => c v = true : Finset V) : Set V) where
  disjoint := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    rw [hv1] at hv2
    exact Bool.false_ne_true hv2
  mem_of_adj := by
    intro u v huv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hu : c u <;> cases hv : c v
    · exact absurd (hu.trans hv.symm) huv.2
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd (hu.trans hv.symm) huv.2

private theorem cutGraph_flip_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V)
    (hmax : (cutGraph G (Function.update c v (!c v))).edgeFinset.card ≤
      (cutGraph G c).edgeFinset.card) :
    G.degree v ≤ 2 * (cutGraph G c).degree v := by
  let c' := Function.update c v (!c v)
  let E := (cutGraph G c).edgeFinset
  let E' := (cutGraph G c').edgeFinset
  let inc : Finset (Sym2 V) := G.edgeFinset.filter (v ∈ ·)
  let nonInc : Finset (Sym2 V) := G.edgeFinset.filter (v ∉ ·)
  have hEsub : E ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono (cutGraph_le G c)
  have hE'sub : E' ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono (cutGraph_le G c')
  have hnonInc_eq : E' ∩ nonInc = E ∩ nonInc := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_inter, E', E, nonInc, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Finset.mem_filter, Sym2.mem_iff, not_or]
      constructor <;> rintro ⟨⟨hab, hc⟩, _, hva, hvb⟩
      · refine ⟨⟨hab, ?_⟩, hab, hva, hvb⟩
        simpa [c', Function.update, Ne.symm hva, Ne.symm hvb] using hc
      · refine ⟨⟨hab, ?_⟩, hab, hva, hvb⟩
        simpa [c', Function.update, Ne.symm hva, Ne.symm hvb] using hc
  have hinc_disj : Disjoint (E ∩ inc) (E' ∩ inc) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_inter, E, E', inc, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Finset.mem_filter, Sym2.mem_iff] at he1 he2
      rcases he1 with ⟨⟨hab, hcab⟩, _, hve⟩
      rcases he2 with ⟨⟨_, hc'ab⟩, _, _⟩
      rcases hve with hva | hvb
      · subst hva
        have hne : b ≠ v := hab.ne'
        have h1 : c' v = !c v := Function.update_self v (!c v) c
        have h2 : c' b = c b := Function.update_of_ne hne (!c v) c
        rw [h1, h2] at hc'ab
        cases hv : c v <;> cases hb : c b <;> simp_all
      · subst hvb
        have hne : a ≠ v := hab.ne
        have h1 : c' v = !c v := Function.update_self v (!c v) c
        have h2 : c' a = c a := Function.update_of_ne hne (!c v) c
        rw [h1, h2] at hc'ab
        cases ha : c a <;> cases hv : c v <;> simp_all
  have hinc_union : (E ∩ inc) ∪ (E' ∩ inc) = inc := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, Finset.mem_inter, E, E', inc, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Finset.mem_filter, Sym2.mem_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · rintro ⟨hab, hva | hvb⟩
        · subst hva
          have hne : b ≠ v := hab.ne'
          by_cases hcab : c v = c b
          · right
            refine ⟨⟨hab, ?_⟩, hab, Or.inl rfl⟩
            rw [show c' v = !c v from Function.update_self v (!c v) c,
              show c' b = c b from Function.update_of_ne hne (!c v) c, ← hcab]
            cases c v <;> simp
          · left
            exact ⟨⟨hab, hcab⟩, hab, Or.inl rfl⟩
        · subst hvb
          have hne : a ≠ v := hab.ne
          by_cases hcab : c a = c v
          · right
            refine ⟨⟨hab, ?_⟩, hab, Or.inr rfl⟩
            rw [show c' v = !c v from Function.update_self v (!c v) c,
              show c' a = c a from Function.update_of_ne hne (!c v) c, hcab]
            cases c v <;> simp
          · left
            exact ⟨⟨hab, hcab⟩, hab, Or.inr rfl⟩
  have hsplitE : E.card = (E ∩ inc).card + (E ∩ nonInc).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_union, Finset.mem_inter, inc, nonInc, Finset.mem_filter]
      constructor
      · intro he
        by_cases hv : v ∈ e
        · exact Or.inl ⟨he, hEsub he, hv⟩
        · exact Or.inr ⟨he, hEsub he, hv⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
  have hsplitE' : E'.card = (E' ∩ inc).card + (E' ∩ nonInc).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_union, Finset.mem_inter, inc, nonInc, Finset.mem_filter]
      constructor
      · intro he
        by_cases hv : v ∈ e
        · exact Or.inl ⟨he, hE'sub he, hv⟩
        · exact Or.inr ⟨he, hE'sub he, hv⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
  have hinc_card : inc.card = G.degree v := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 1
    ext e
    simp only [inc, Finset.mem_filter, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset]
    rfl
  have hEinc_card : (E ∩ inc).card = (cutGraph G c).degree v := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 1
    ext e
    simp only [Finset.mem_inter, E, inc, Finset.mem_filter, SimpleGraph.mem_incidenceFinset,
      SimpleGraph.mem_edgeFinset]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, SimpleGraph.edgeSet_mono (cutGraph_le G c) h1, h2⟩⟩
  have hsum_inc : (E ∩ inc).card + (E' ∩ inc).card = inc.card := by
    rw [← Finset.card_union_of_disjoint hinc_disj, hinc_union]
  have hle_inc : (E' ∩ inc).card ≤ (E ∩ inc).card := by
    rw [hsplitE, hsplitE', hnonInc_eq] at hmax
    omega
  omega

/-- Lemma 4 (S. Burr 1982, `lem:de-Burr`, `main.tex:391-393`): every finite simple graph `G`
contains a bipartite subgraph `H ≤ G` with at least half as many edges
(`G.edgeFinset.card ≤ 2 * H.edgeFinset.card`). -/
theorem exists_bipartite_subgraph_card_edgeFinset_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (X Y : Finset V),
      H ≤ G ∧ Disjoint X Y ∧ H.IsBipartiteWith (X : Set V) (Y : Set V) ∧
      G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  classical
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨c, _, hcmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V → Bool))
      (fun f => (cutGraph G f).edgeFinset.card) hne
  refine ⟨cutGraph G c, inferInstance,
    Finset.univ.filter fun v => c v = false,
    Finset.univ.filter fun v => c v = true,
    cutGraph_le G c, ?_, cutGraph_isBipartiteWith G c, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    rw [hv1] at hv2
    exact Bool.false_ne_true hv2
  · have hdeg : ∀ v : V, G.degree v ≤ 2 * (cutGraph G c).degree v := fun v =>
      cutGraph_flip_degree_le G c v (hcmax (Function.update c v (!c v)) (Finset.mem_univ _))
    have hsum : ∑ v : V, G.degree v ≤ ∑ v : V, 2 * (cutGraph G c).degree v :=
      Finset.sum_le_sum fun v _ => hdeg v
    rw [← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges,
      SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
    omega

/-! ### Section 4.1: Dense bipartite subgraph `H` (`fact:size_edges`) -/

private def internalGraph {V : Type*} (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ R ∧ v ∈ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private def externalGraph {V : Type*} (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ R ∧ v ∉ R) ∨ (v ∈ R ∧ u ∉ R))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- Fact 4 (`fact:size_edges`, `main.tex:408-422`): given a set `R ⊆ V`, there exists a bipartite
subgraph `H ≤ G` with bipartition `(X, Y)` satisfying `X ⊆ R` and
`∑ w ∈ R, G.degree w ≤ 6 * H.edgeFinset.card`. -/
theorem exists_dense_bipartite_subgraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (X Y : Finset V),
      H ≤ G ∧ Disjoint X Y ∧ X ⊆ R ∧ H.IsBipartiteWith (X : Set V) (Y : Set V) ∧
      ∑ w ∈ R, G.degree w ≤ 6 * H.edgeFinset.card := by
  classical
  let Gint := internalGraph G R
  let Gext := externalGraph G R
  obtain ⟨H', hH'dec, X', Y', hH'le, hdisj', hbip', hburr⟩ :=
    exists_bipartite_subgraph_card_edgeFinset_ge Gint
  have hsum_eq : ∑ w ∈ R, G.degree w = 2 * Gint.edgeFinset.card + Gext.edgeFinset.card := by
    have hdeg_split : ∀ w ∈ R, G.degree w = Gint.degree w + Gext.degree w := by
      intro w hw
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext u
        rw [Finset.mem_union, G.mem_neighborFinset, Gint.mem_neighborFinset,
          Gext.mem_neighborFinset]
        dsimp only [Gint, Gext, internalGraph, externalGraph]
        by_cases hu : u ∈ R <;> simp [hw, hu]
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [Gint.mem_neighborFinset] at hu1
        rw [Gext.mem_neighborFinset] at hu2
        dsimp only [Gint, Gext, internalGraph, externalGraph] at hu1 hu2
        rcases hu2.2 with ⟨_, hnu⟩ | ⟨_, hnw⟩
        · exact hnu hu1.2.2
        · exact hnw hu1.2.1
    rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib]
    have hint_zero : ∀ w ∉ R, Gint.degree w = 0 := by
      intro w hw
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hw ((Gint.mem_neighborFinset w u).mp hu).2.1
    have hint_sum : ∑ w ∈ R, Gint.degree w = 2 * Gint.edgeFinset.card := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact Finset.sum_subset (Finset.subset_univ R) fun w _ hw => hint_zero w hw
    have hext_sum : ∑ w ∈ R, Gext.degree w = Gext.edgeFinset.card := by
      have hbip_ext : Gext.IsBipartiteWith (R : Set V) ((Finset.univ \ R : Finset V) : Set V) := {
        disjoint := by
          rw [Set.disjoint_left]
          intro u hu1 hu2
          exact (Finset.mem_sdiff.mp hu2).2 hu1
        mem_of_adj := by
          intro a b hab
          rcases hab.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact Or.inl ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩
          · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩, hb⟩
      }
      have hdeg_bij : ∑ w ∈ R, Gext.degree w =
          ∑ w ∈ Finset.univ \ R, Gext.degree w := by
        have hL : ∑ w ∈ R, Gext.degree w =
            ∑ w ∈ R, ∑ u ∈ Finset.univ \ R, if Gext.Adj w u then 1 else 0 := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
          congr 1
          ext u
          rw [Gext.mem_neighborFinset, Finset.mem_filter, Finset.mem_sdiff]
          refine ⟨fun h => ⟨⟨Finset.mem_univ u, ?_⟩, h⟩, fun h => h.2⟩
          rcases hbip_ext.mem_of_adj h with ⟨_, hu⟩ | ⟨hw', _⟩
          · exact (Finset.mem_sdiff.mp hu).2
          · exact absurd hw (Finset.mem_sdiff.mp hw').2
        have hR : ∑ u ∈ Finset.univ \ R, Gext.degree u =
            ∑ u ∈ Finset.univ \ R, ∑ w ∈ R, if Gext.Adj w u then 1 else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu' : u ∉ R := (Finset.mem_sdiff.mp hu).2
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
          congr 1
          ext w
          rw [Gext.mem_neighborFinset, Finset.mem_filter, Gext.adj_comm]
          refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
          rcases hbip_ext.mem_of_adj h with ⟨hw, _⟩ | ⟨_, huR⟩
          · exact hw
          · exact absurd huR hu'
        rw [hL, hR, Finset.sum_comm]
      have htotal : ∑ w ∈ R, Gext.degree w + ∑ w ∈ Finset.univ \ R, Gext.degree w =
          2 * Gext.edgeFinset.card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ R),
          SimpleGraph.sum_degrees_eq_twice_card_edges]
      omega
    rw [hint_sum, hext_sum]
  by_cases hcmp : Gext.edgeFinset.card ≤ H'.edgeFinset.card
  · refine ⟨H', hH'dec, X' ∩ R, Y' ∩ R,
      fun _ _ h => (hH'le h).1,
      hdisj'.mono Finset.inter_subset_left Finset.inter_subset_left,
      Finset.inter_subset_right, ?_, ?_⟩
    · refine ⟨Finset.disjoint_coe.mpr
        (hdisj'.mono Finset.inter_subset_left Finset.inter_subset_left), ?_⟩
      intro a b hab
      have hR : a ∈ R ∧ b ∈ R := (hH'le hab).2
      rcases hbip'.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨Finset.mem_inter.mpr ⟨ha, hR.1⟩, Finset.mem_inter.mpr ⟨hb, hR.2⟩⟩
      · exact Or.inr ⟨Finset.mem_inter.mpr ⟨ha, hR.1⟩, Finset.mem_inter.mpr ⟨hb, hR.2⟩⟩
    · omega
  · refine ⟨Gext, inferInstance, R, Finset.univ \ R,
      fun _ _ h => h.1, Finset.disjoint_sdiff, Finset.Subset.refl _, ?_, ?_⟩
    · refine ⟨Finset.disjoint_coe.mpr Finset.disjoint_sdiff, ?_⟩
      intro a b hab
      rcases hab.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inl ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩
      · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩, hb⟩
    · omega

/-! ### Section 4.2–4.3: Bipartite peeling process and Facts 6–9 -/

/-- Edges of `E` incident to vertex `w`. -/
def incEdges {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (w : V) : Finset (Sym2 V) :=
  E.filter fun e => w ∈ e

/-- Membership in `incEdges E w`. -/
theorem mem_incEdges {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {w : V} {e : Sym2 V} :
    e ∈ incEdges E w ↔ e ∈ E ∧ w ∈ e :=
  Finset.mem_filter

/-- Incident edges of the empty edge set. -/
@[simp] theorem incEdges_empty {V : Type*} [DecidableEq V] (w : V) :
    incEdges (∅ : Finset (Sym2 V)) w = ∅ :=
  Finset.filter_empty _

/-- `incEdges E w` is a subset of `E`. -/
theorem incEdges_subset {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (w : V) :
    incEdges E w ⊆ E :=
  Finset.filter_subset _ _

/-- Edges of `E` having one endpoint in `SX` and the other in `SY`. -/
def inducedBipEdges {V : Type*} [DecidableEq V] (E : Finset (Sym2 V))
    (SX SY : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∃ x ∈ SX, ∃ y ∈ SY, e = s(x, y)

/-- Predicate stating that `Ein` is a set of edges in a bipartite graph with disjoint parts
`X` and `Y`. -/
structure IsBipEdgeSet {V : Type*} (X Y : Finset V) (Ein : Finset (Sym2 V)) : Prop where
  /-- The two vertex parts are disjoint. -/
  disjoint : Disjoint X Y
  /-- Every edge in `Ein` connects a vertex in `X` to a vertex in `Y`. -/
  mem_edges : ∀ e ∈ Ein, ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)

/-- Uniqueness of endpoints of an edge in a bipartite graph with disjoint parts `X` and `Y`. -/
theorem mem_sym2_endpoints_of_bip {V : Type*} {X Y : Finset V}
    (hXY : Disjoint X Y) {x x' y y' : V} (hx : x ∈ X)
    (hy' : y' ∈ Y) (heq : s(x, y) = s(x', y')) : x = x' ∧ y = y' := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd hx (Finset.disjoint_right.mp hXY hy')

/-- State of the bipartite peeling process (`main.tex:498-515`): surviving vertices `SX ⊆ X`,
`SY ⊆ Y`, and accumulated outgoing edges `Facc`. -/
@[ext]
structure PeelState (V : Type*) where
  /-- Surviving vertices in the left part `X`. -/
  SX : Finset V
  /-- Surviving vertices in the right part `Y`. -/
  SY : Finset V
  /-- Accumulated outgoing edges `F_out`. -/
  Facc : Finset (Sym2 V)

/-- One iteration of the bipartite peeling process (`main.tex:503-512`): first remove vertices in
`SX` of remaining degree `< k`, then remove vertices in `SY` of remaining degree `< k` and record
their removed incident edges into `Facc`. -/
def peelStep {V : Type*} [DecidableEq V] (k : ℕ) (E0 : Finset (Sym2 V))
    (st : PeelState V) : PeelState V :=
  let rem0 := inducedBipEdges E0 st.SX st.SY
  let SX' := st.SX.filter fun x => k ≤ (incEdges rem0 x).card
  let rem1 := inducedBipEdges E0 SX' st.SY
  let SY' := st.SY.filter fun y => k ≤ (incEdges rem1 y).card
  let remY := rem1.filter fun e => ∃ y ∈ st.SY \ SY', y ∈ e
  ⟨SX', SY', st.Facc ∪ remY⟩

/-- Initial peeling edge set `E(H_i^(u))` (Eq. (5)): edges in `Ein` incident to a vertex `y ∈ Y`
with at least `thresh` incident edges in `Ein`. -/
def peelInitEdges {V : Type*} [DecidableEq V] (Y : Finset V) (thresh : ℕ)
    (Ein : Finset (Sym2 V)) : Finset (Sym2 V) :=
  Ein.filter fun e => ∃ y ∈ Y, y ∈ e ∧ thresh ≤ (incEdges Ein y).card

/-- Initial `PeelState` before iterating `peelStep`. -/
def peelInitState {V : Type*} [DecidableEq V] (X Y : Finset V) (thresh : ℕ)
    (Ein : Finset (Sym2 V)) : PeelState V :=
  let E0 := peelInitEdges Y thresh Ein
  ⟨X.filter fun x => ∃ e ∈ E0, x ∈ e,
   Y.filter fun y => ∃ e ∈ E0, y ∈ e,
   Ein \ E0⟩

/-- Run `peelStep` to convergence (`X.card + Y.card + 1` iterations suffice). -/
def peelBipartite {V : Type*} [DecidableEq V] (k : ℕ) (X Y : Finset V) (thresh : ℕ)
    (Ein : Finset (Sym2 V)) : PeelState V :=
  (peelStep k (peelInitEdges Y thresh Ein))^[X.card + Y.card + 1]
    (peelInitState X Y thresh Ein)

/-- Final core edge set remaining after `peelBipartite`. -/
def peelCoreEdges {V : Type*} [DecidableEq V] (k : ℕ) (X Y : Finset V) (thresh : ℕ)
    (Ein : Finset (Sym2 V)) : Finset (Sym2 V) :=
  let st := peelBipartite k X Y thresh Ein
  inducedBipEdges (peelInitEdges Y thresh Ein) st.SX st.SY

private theorem peelStep_subset {V : Type*} [DecidableEq V] (k : ℕ)
    (E0 : Finset (Sym2 V)) (st : PeelState V) :
    (peelStep k E0 st).SX ⊆ st.SX ∧ (peelStep k E0 st).SY ⊆ st.SY :=
  ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩

private theorem peelStep_iter_fixed {V : Type*} [DecidableEq V] (k : ℕ)
    (E0 : Finset (Sym2 V)) (st0 : PeelState V) (N : ℕ)
    (hN : st0.SX.card + st0.SY.card ≤ N) :
    let st := (peelStep k E0)^[N] st0
    (peelStep k E0 st).SX = st.SX ∧ (peelStep k E0 st).SY = st.SY := by
  induction N generalizing st0 with
  | zero =>
    have hX0 : st0.SX = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega))
    have hY0 : st0.SY = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega))
    simp [peelStep, hX0, hY0]
  | succ N ih =>
    rw [Function.iterate_succ]
    simp only [Function.comp_apply]
    set st1 := peelStep k E0 st0
    have hsub : st1.SX ⊆ st0.SX ∧ st1.SY ⊆ st0.SY := peelStep_subset k E0 st0
    by_cases heq : st1.SX = st0.SX ∧ st1.SY = st0.SY
    · have hstep_id : ∀ m,
          ((peelStep k E0)^[m] st1).SX = st0.SX ∧ ((peelStep k E0)^[m] st1).SY = st0.SY := by
        intro m
        induction m with
        | zero => exact heq
        | succ m ihm =>
          rw [Function.iterate_succ']
          simp only [Function.comp_apply]
          have h1 : (st0.SX.filter fun x =>
              k ≤ (incEdges (inducedBipEdges E0 st0.SX st0.SY) x).card) = st0.SX := by
            simpa [st1, peelStep] using heq.1
          have h2 : (st0.SY.filter fun y =>
              k ≤ (incEdges (inducedBipEdges E0 st0.SX st0.SY) y).card) = st0.SY := by
            have := heq.2
            simp only [st1, peelStep] at this
            rwa [h1] at this
          constructor
          · change (((peelStep k E0)^[m] st1).SX.filter fun x =>
              k ≤ (incEdges (inducedBipEdges E0 ((peelStep k E0)^[m] st1).SX
                ((peelStep k E0)^[m] st1).SY) x).card) = st0.SX
            rw [ihm.1, ihm.2, h1]
          · change (((peelStep k E0)^[m] st1).SY.filter fun y =>
              k ≤ (incEdges (inducedBipEdges E0
                (((peelStep k E0)^[m] st1).SX.filter fun x =>
                  k ≤ (incEdges (inducedBipEdges E0 ((peelStep k E0)^[m] st1).SX
                    ((peelStep k E0)^[m] st1).SY) x).card)
                ((peelStep k E0)^[m] st1).SY) y).card) = st0.SY
            rw [ihm.1, ihm.2, h1, h2]
      have hN1 := hstep_id N
      have hN2 := hstep_id (N + 1)
      rw [Function.iterate_succ'] at hN2
      exact ⟨hN2.1.trans hN1.1.symm, hN2.2.trans hN1.2.symm⟩
    · have hlt : st1.SX.card + st1.SY.card < st0.SX.card + st0.SY.card := by
        have hleX := Finset.card_le_card hsub.1
        have hleY := Finset.card_le_card hsub.2
        by_contra hnot
        have hEqX : st0.SX.card ≤ st1.SX.card := by omega
        have hEqY : st0.SY.card ≤ st1.SY.card := by omega
        exact heq ⟨Finset.eq_of_subset_of_card_le hsub.1 hEqX,
          Finset.eq_of_subset_of_card_le hsub.2 hEqY⟩
      exact ih st1 (by omega)

/-- Invariants preserved across every iteration of `peelStep`. -/
structure PeelInv {V : Type*} [DecidableEq V] (k : ℕ) (X Y : Finset V) (thresh : ℕ)
    (Ein : Finset (Sym2 V)) (st : PeelState V) : Prop where
  /-- Surviving `X`-vertices remain inside the initial `X`-vertices. -/
  subX : st.SX ⊆ (peelInitState X Y thresh Ein).SX
  /-- Surviving `Y`-vertices remain inside the initial `Y`-vertices. -/
  subY : st.SY ⊆ (peelInitState X Y thresh Ein).SY
  /-- Outgoing edges are a subset of `Ein`. -/
  facc_sub : st.Facc ⊆ Ein
  /-- Outgoing edges are disjoint from remaining edges. -/
  facc_disj : Disjoint st.Facc (inducedBipEdges (peelInitEdges Y thresh Ein) st.SX st.SY)
  /-- Surviving `Y`-vertices have no edges yet in `Facc`. -/
  y_alive_empty : ∀ y ∈ st.SY, incEdges st.Facc y = ∅
  /-- Removed `Y`-vertices have fewer than `thresh` edges in `Facc`. -/
  y_dead_lt : ∀ y ∈ Y, y ∉ st.SY → (incEdges st.Facc y).card < thresh
  /-- Surviving `X`-vertices have lost no incident edges. -/
  x_alive_no_loss : ∀ x ∈ st.SX,
    incEdges Ein x ⊆ st.Facc ∪ inducedBipEdges (peelInitEdges Y thresh Ein) st.SX st.SY
  /-- Every `x ∈ X` loses at most `k - 1` incident edges outside `Facc ∪ rem`. -/
  x_lost_le : ∀ x ∈ X,
    (incEdges Ein x \ (st.Facc ∪ inducedBipEdges (peelInitEdges Y thresh Ein) st.SX st.SY)).card ≤
      k - 1

private theorem peelInv_init {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hthresh : 0 < thresh) {Ein : Finset (Sym2 V)}
    (hbip : IsBipEdgeSet X Y Ein) :
    PeelInv k X Y thresh Ein (peelInitState X Y thresh Ein) := by
  set E0 := peelInitEdges Y thresh Ein
  set st0 := peelInitState X Y thresh Ein
  have hE0sub : E0 ⊆ Ein := Finset.filter_subset _ _
  have hrem0 : inducedBipEdges E0 st0.SX st0.SY = E0 := by
    ext e
    simp only [inducedBipEdges, Finset.mem_filter]
    constructor
    · exact fun h => h.1
    · intro he
      refine ⟨he, ?_⟩
      obtain ⟨x, hxX, y, hyY, rfl⟩ := hbip.2 e (hE0sub he)
      refine ⟨x, Finset.mem_filter.mpr ⟨hxX, s(x, y), he, Sym2.mem_mk_left x y⟩,
        y, Finset.mem_filter.mpr ⟨hyY, s(x, y), he, Sym2.mem_mk_right x y⟩, rfl⟩
  refine ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrem0]
    exact Finset.sdiff_disjoint
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyY, e0, he0, hye0⟩
    rcases Finset.mem_filter.mp he0 with ⟨_, y', hy'Y, hy'e0, hthresh'⟩
    obtain ⟨x0, hx0X, y0, hy0Y, he0eq⟩ := hbip.2 e0 (hE0sub he0)
    subst he0eq
    have hy_eq : y = y0 := by
      rcases Sym2.mem_iff.mp hye0 with rfl | rfl
      · exact absurd hx0X (Finset.disjoint_right.mp hbip.1 hyY)
      · rfl
    have hy'_eq : y' = y0 := by
      rcases Sym2.mem_iff.mp hy'e0 with rfl | rfl
      · exact absurd hx0X (Finset.disjoint_right.mp hbip.1 hy'Y)
      · rfl
    have hthresh_y : thresh ≤ (incEdges Ein y).card := by rwa [hy_eq, ← hy'_eq]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heF, hye⟩
    rcases Finset.mem_sdiff.mp heF with ⟨heEin, heNotE0⟩
    exact heNotE0 (Finset.mem_filter.mpr ⟨heEin, y, hyY, hye, hthresh_y⟩)
  · intro y hyY hyNotSY
    have hlt : (incEdges Ein y).card < thresh := by
      by_contra hge
      push Not at hge
      have hpos : 0 < (incEdges Ein y).card := lt_of_lt_of_le hthresh hge
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_filter.mp he with ⟨heEin, hye⟩
      have heE0 : e ∈ E0 := Finset.mem_filter.mpr ⟨heEin, y, hyY, hye, hge⟩
      exact hyNotSY (Finset.mem_filter.mpr ⟨hyY, e, heE0, hye⟩)
    calc (incEdges st0.Facc y).card
        ≤ (incEdges Ein y).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      _ < thresh := hlt
  · intro x _ e he
    rw [hrem0]
    have heEin : e ∈ Ein := (Finset.mem_filter.mp he).1
    change e ∈ (Ein \ E0) ∪ E0
    rw [Finset.sdiff_union_of_subset hE0sub]
    exact heEin
  · intro x _
    rw [hrem0]
    have hunion : st0.Facc ∪ E0 = Ein := Finset.sdiff_union_of_subset hE0sub
    rw [hunion]
    have hsub : incEdges Ein x ⊆ Ein := Finset.filter_subset _ _
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
    exact Nat.zero_le _

private theorem peelInv_step {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hk_thresh : k ≤ thresh) {Ein : Finset (Sym2 V)}
    (hbip : IsBipEdgeSet X Y Ein) {st : PeelState V}
    (hinv : PeelInv k X Y thresh Ein st) :
    PeelInv k X Y thresh Ein (peelStep k (peelInitEdges Y thresh Ein) st) := by
  set E0 := peelInitEdges Y thresh Ein
  have hE0sub : E0 ⊆ Ein := Finset.filter_subset _ _
  have hSX_X : st.SX ⊆ X := hinv.subX.trans (Finset.filter_subset _ _)
  have hSY_Y : st.SY ⊆ Y := hinv.subY.trans (Finset.filter_subset _ _)
  set rem0 := inducedBipEdges E0 st.SX st.SY
  set SX' := st.SX.filter fun x => k ≤ (incEdges rem0 x).card
  set rem1 := inducedBipEdges E0 SX' st.SY
  set SY' := st.SY.filter fun y => k ≤ (incEdges rem1 y).card
  set remY := rem1.filter fun e => ∃ y ∈ st.SY \ SY', y ∈ e
  set rem2 := inducedBipEdges E0 SX' SY'
  have hSX'_sub : SX' ⊆ st.SX := Finset.filter_subset _ _
  have hSY'_sub : SY' ⊆ st.SY := Finset.filter_subset _ _
  have hrem1_sub_rem0 : rem1 ⊆ rem0 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he0, x, hx, y, hy, rfl⟩
    exact Finset.mem_filter.mpr ⟨he0, x, hSX'_sub hx, y, hy, rfl⟩
  have hrem2_sub_rem1 : rem2 ⊆ rem1 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he0, x, hx, y, hy, rfl⟩
    exact Finset.mem_filter.mpr ⟨he0, x, hx, y, hSY'_sub hy, rfl⟩
  have hremY_sub_rem1 : remY ⊆ rem1 := Finset.filter_subset _ _
  have hrem1_part : rem1 = rem2 ∪ remY := by
    ext e
    simp only [Finset.mem_union]
    constructor
    · intro he1
      rcases Finset.mem_filter.mp he1 with ⟨he0, x, hx, y, hy, rfl⟩
      by_cases hy' : y ∈ SY'
      · exact Or.inl (Finset.mem_filter.mpr ⟨he0, x, hx, y, hy', rfl⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨he1, y, Finset.mem_sdiff.mpr ⟨hy, hy'⟩,
          Sym2.mem_mk_right x y⟩)
    · rintro (h2 | hY)
      · exact hrem2_sub_rem1 h2
      · exact hremY_sub_rem1 hY
  have hremY_disj_rem2 : Disjoint remY rem2 := by
    rw [Finset.disjoint_left]
    intro e heY he2
    rcases Finset.mem_filter.mp heY with ⟨_, y1, hy1, hy1e⟩
    rcases Finset.mem_filter.mp he2 with ⟨_, x, hx, y2, hy2, rfl⟩
    rcases Finset.mem_sdiff.mp hy1 with ⟨hy1SY, hy1notSY'⟩
    rcases Sym2.mem_iff.mp hy1e with rfl | rfl
    · exact Finset.disjoint_left.mp hbip.1 (hSX_X (hSX'_sub hx)) (hSY_Y hy1SY)
    · exact hy1notSY' hy2
  refine ⟨hSX'_sub.trans hinv.subX, hSY'_sub.trans hinv.subY, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset hinv.facc_sub
      (hremY_sub_rem1.trans ((Finset.filter_subset _ _).trans hE0sub))
  · exact Finset.disjoint_union_left.mpr
      ⟨hinv.facc_disj.mono_right (hrem2_sub_rem1.trans hrem1_sub_rem0), hremY_disj_rem2⟩
  · intro y hy'
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heU, hye⟩
    rcases Finset.mem_union.mp heU with heF | heY
    · have : e ∈ incEdges st.Facc y := Finset.mem_filter.mpr ⟨heF, hye⟩
      rw [hinv.y_alive_empty y (hSY'_sub hy')] at this
      exact Finset.notMem_empty _ this
    · rcases Finset.mem_filter.mp heY with ⟨he1, y1, hy1diff, hy1e⟩
      rcases Finset.mem_filter.mp he1 with ⟨_, x, hx, y2, hy2, rfl⟩
      rcases Finset.mem_sdiff.mp hy1diff with ⟨hy1SY, hy1notSY'⟩
      have hy_eq : y = y2 := by
        rcases Sym2.mem_iff.mp hye with rfl | rfl
        · exact absurd (hSX_X (hSX'_sub hx))
            (Finset.disjoint_right.mp hbip.1 (hSY_Y (hSY'_sub hy')))
        · rfl
      have hy1_eq : y1 = y2 := by
        rcases Sym2.mem_iff.mp hy1e with rfl | rfl
        · exact absurd (hSX_X (hSX'_sub hx)) (Finset.disjoint_right.mp hbip.1 (hSY_Y hy1SY))
        · rfl
      rw [← hy_eq] at hy1_eq
      exact hy1notSY' (hy1_eq ▸ hy')
  · intro y hyY hyNotSY'
    by_cases hySY : y ∈ st.SY
    · have hdeg_lt : (incEdges rem1 y).card < k := by
        by_contra hge
        push Not at hge
        exact hyNotSY' (Finset.mem_filter.mpr ⟨hySY, hge⟩)
      have hsub : incEdges (st.Facc ∪ remY) y ⊆ incEdges rem1 y := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heU, hye⟩
        rcases Finset.mem_union.mp heU with heF | heY
        · have : e ∈ incEdges st.Facc y := Finset.mem_filter.mpr ⟨heF, hye⟩
          rw [hinv.y_alive_empty y hySY] at this
          exact absurd this (Finset.notMem_empty _)
        · exact Finset.mem_filter.mpr ⟨hremY_sub_rem1 heY, hye⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (lt_of_lt_of_le hdeg_lt hk_thresh)
    · have heq : incEdges (st.Facc ∪ remY) y = incEdges st.Facc y := by
        ext e
        simp only [incEdges, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hF | hY, hye⟩
          · exact ⟨hF, hye⟩
          · rcases Finset.mem_filter.mp hY with ⟨he1, _, _, _⟩
            rcases Finset.mem_filter.mp he1 with ⟨_, x, hx, y2, hy2, rfl⟩
            rcases Sym2.mem_iff.mp hye with rfl | rfl
            · exact absurd (hSX_X (hSX'_sub hx)) (Finset.disjoint_right.mp hbip.1 hyY)
            · exact absurd hy2 hySY
        · rintro ⟨hF, hye⟩
          exact ⟨Or.inl hF, hye⟩
      change (incEdges (st.Facc ∪ remY) y).card < thresh
      rw [heq]
      exact hinv.y_dead_lt y hyY hySY
  · intro x hx' e he
    have heOld := hinv.x_alive_no_loss x (hSX'_sub hx') he
    rcases Finset.mem_union.mp heOld with heF | heR0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ heF)
    · rcases Finset.mem_filter.mp heR0 with ⟨he0, x1, _, y1, hy1, rfl⟩
      have hxe : x ∈ s(x1, y1) := (Finset.mem_filter.mp he).2
      have hx_eq : x = x1 := by
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · rfl
        · exact absurd (hSX_X (hSX'_sub hx')) (Finset.disjoint_right.mp hbip.1 (hSY_Y hy1))
      have he1 : s(x1, y1) ∈ rem1 := Finset.mem_filter.mpr ⟨he0, x1, hx_eq ▸ hx', y1, hy1, rfl⟩
      rw [hrem1_part] at he1
      rcases Finset.mem_union.mp he1 with h2 | hY
      · exact Finset.mem_union_right _ h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hY)
  · intro x hxX
    change (incEdges Ein x \ ((st.Facc ∪ remY) ∪ rem2)).card ≤ k - 1
    by_cases hx' : x ∈ SX'
    · have hsub : incEdges Ein x ⊆ (st.Facc ∪ remY) ∪ rem2 := by
        intro e he
        have heOld := hinv.x_alive_no_loss x (hSX'_sub hx') he
        rcases Finset.mem_union.mp heOld with heF | heR0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ heF)
        · rcases Finset.mem_filter.mp heR0 with ⟨he0, x1, _, y1, hy1, rfl⟩
          have hxe : x ∈ s(x1, y1) := (Finset.mem_filter.mp he).2
          have hx_eq : x = x1 := by
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · rfl
            · exact absurd hxX (Finset.disjoint_right.mp hbip.1 (hSY_Y hy1))
          have he1 : s(x1, y1) ∈ rem1 :=
            Finset.mem_filter.mpr ⟨he0, x1, hx_eq ▸ hx', y1, hy1, rfl⟩
          rw [hrem1_part] at he1
          rcases Finset.mem_union.mp he1 with h2 | hY
          · exact Finset.mem_union_right _ h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hY)
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
      exact Nat.zero_le _
    · by_cases hxSX : x ∈ st.SX
      · have hdeg_lt : (incEdges rem0 x).card < k := by
          by_contra hge
          push Not at hge
          exact hx' (Finset.mem_filter.mpr ⟨hxSX, hge⟩)
        have hsub : incEdges Ein x \ ((st.Facc ∪ remY) ∪ rem2) ⊆ incEdges rem0 x := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨heInc, heNotU⟩
          have heOld := hinv.x_alive_no_loss x hxSX heInc
          rcases Finset.mem_union.mp heOld with heF | heR0
          · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ heF)) heNotU
          · exact Finset.mem_filter.mpr ⟨heR0, (Finset.mem_filter.mp heInc).2⟩
        have hle := Finset.card_le_card hsub
        omega
      · have hsub : incEdges Ein x \ ((st.Facc ∪ remY) ∪ rem2) ⊆
            incEdges Ein x \ (st.Facc ∪ rem0) := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨heInc, heNotU⟩
          refine Finset.mem_sdiff.mpr ⟨heInc, fun heOld => ?_⟩
          rcases Finset.mem_union.mp heOld with heF | heR0
          · exact heNotU (Finset.mem_union_left _ (Finset.mem_union_left _ heF))
          · rcases Finset.mem_filter.mp heR0 with ⟨_, x1, hx1, y1, hy1, rfl⟩
            have hxe : x ∈ s(x1, y1) := (Finset.mem_filter.mp heInc).2
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · exact hxSX hx1
            · exact Finset.disjoint_left.mp hbip.1 hxX (hSY_Y hy1)
        exact (Finset.card_le_card hsub).trans (hinv.x_lost_le x hxX)

/-- The peeling invariant holds at the converged state `peelBipartite k X Y thresh Ein`. -/
theorem peelInv_final {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hthresh : 0 < thresh) (hk_thresh : k ≤ thresh)
    {Ein : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y Ein) :
    PeelInv k X Y thresh Ein (peelBipartite k X Y thresh Ein) := by
  unfold peelBipartite
  generalize X.card + Y.card + 1 = m
  induction m with
  | zero => exact peelInv_init hthresh hbip
  | succ m ih =>
    rw [Function.iterate_succ']
    exact peelInv_step hk_thresh hbip ih

/-- Fact 6 (`fact:deg_F`, `main.tex:572-578`): every vertex `y ∈ (peelBipartite ...).SY` has
at least `thresh` incident edges in `Ein`. -/
theorem peelBipartite_deg_in_ge {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hthresh : 0 < thresh) (hk_thresh : k ≤ thresh)
    {Ein : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y Ein)
    {y : V} (hy : y ∈ (peelBipartite k X Y thresh Ein).SY) :
    thresh ≤ (incEdges Ein y).card := by
  have hinv := peelInv_final (k := k) hthresh hk_thresh hbip
  have hy0 := hinv.subY hy
  rcases Finset.mem_filter.mp hy0 with ⟨hyY, e, heE0, hye⟩
  rcases Finset.mem_filter.mp heE0 with ⟨heEin, y', hy'Y, hy'e, hge⟩
  obtain ⟨x0, hx0X, y0, hy0Y, rfl⟩ := hbip.2 e heEin
  have hy_eq : y = y0 := by
    rcases Sym2.mem_iff.mp hye with rfl | rfl
    · exact absurd hx0X (Finset.disjoint_right.mp hbip.1 hyY)
    · rfl
  have hy'_eq : y' = y0 := by
    rcases Sym2.mem_iff.mp hy'e with rfl | rfl
    · exact absurd hx0X (Finset.disjoint_right.mp hbip.1 hy'Y)
    · rfl
  rwa [hy_eq, ← hy'_eq]

/-- Fact 7 (`fact:deg_ker`, `main.tex:580-586`): every surviving vertex in the core (`SX` or `SY`)
has degree at least `k` in `peelCoreEdges`. -/
theorem peelBipartite_core_deg_ge {V : Type*} [DecidableEq V] (k : ℕ) (X Y : Finset V)
    (thresh : ℕ) (Ein : Finset (Sym2 V)) :
    (∀ x ∈ (peelBipartite k X Y thresh Ein).SX,
      k ≤ (incEdges (peelCoreEdges k X Y thresh Ein) x).card) ∧
    (∀ y ∈ (peelBipartite k X Y thresh Ein).SY,
      k ≤ (incEdges (peelCoreEdges k X Y thresh Ein) y).card) := by
  set E0 := peelInitEdges Y thresh Ein
  set st0 := peelInitState X Y thresh Ein
  have hle : st0.SX.card + st0.SY.card ≤ X.card + Y.card + 1 := by
    have h1 : st0.SX.card ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : st0.SY.card ≤ Y.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hfix := peelStep_iter_fixed k E0 st0 (X.card + Y.card + 1) hle
  set st := peelBipartite k X Y thresh Ein
  have hfixX : (st.SX.filter fun x => k ≤ (incEdges (inducedBipEdges E0 st.SX st.SY) x).card) =
      st.SX := hfix.1
  have hfixY : (st.SY.filter fun y => k ≤ (incEdges (inducedBipEdges E0 st.SX st.SY) y).card) =
      st.SY := by
    have h2 : (st.SY.filter fun y =>
        k ≤ (incEdges (inducedBipEdges E0
          (st.SX.filter fun x => k ≤ (incEdges (inducedBipEdges E0 st.SX st.SY) x).card)
          st.SY) y).card) = st.SY := hfix.2
    rwa [hfixX] at h2
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · change k ≤ (incEdges (inducedBipEdges E0 st.SX st.SY) x).card
    rw [← hfixX] at hx
    exact (Finset.mem_filter.mp hx).2
  · change k ≤ (incEdges (inducedBipEdges E0 st.SX st.SY) y).card
    rw [← hfixY] at hy
    exact (Finset.mem_filter.mp hy).2

/-- Fact 8 (`fact:OUT_size`, `main.tex:588-594`): for every `y ∈ Y`, the number of outgoing edges
incident to `y` is strictly smaller than `thresh`. -/
theorem peelBipartite_out_card_lt {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hthresh : 0 < thresh) (hk_thresh : k ≤ thresh)
    {Ein : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y Ein)
    {y : V} (hy : y ∈ Y) :
    (incEdges (peelBipartite k X Y thresh Ein).Facc y).card < thresh := by
  have hinv := peelInv_final (k := k) hthresh hk_thresh hbip
  by_cases hyS : y ∈ (peelBipartite k X Y thresh Ein).SY
  · rw [hinv.y_alive_empty y hyS, Finset.card_empty]
    exact hthresh
  · exact hinv.y_dead_lt y hy hyS

/-- Fact 9 (`fact:size_IN`, `main.tex:596-609`, strong set-difference form): for every `x ∈ X`,
`|(incEdges Ein x) \ F_out| ≤ deg_Core(x) + (k - 1)`. -/
theorem peelBipartite_in_sdiff_out_card_le {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hthresh : 0 < thresh) (hk_thresh : k ≤ thresh)
    {Ein : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y Ein)
    {x : V} (hx : x ∈ X) :
    (incEdges Ein x \ (peelBipartite k X Y thresh Ein).Facc).card ≤
      (incEdges (peelCoreEdges k X Y thresh Ein) x).card + (k - 1) := by
  have hinv := peelInv_final (k := k) hthresh hk_thresh hbip
  set Fout := (peelBipartite k X Y thresh Ein).Facc
  set CoreE := peelCoreEdges k X Y thresh Ein
  have hsub : incEdges Ein x \ Fout ⊆
      (incEdges Ein x \ (Fout ∪ CoreE)) ∪ incEdges CoreE x := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heInc, heNotF⟩
    by_cases heC : e ∈ CoreE
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨heC, (Finset.mem_filter.mp heInc).2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heInc, by
        intro hU
        rcases Finset.mem_union.mp hU with hF | hC
        · exact heNotF hF
        · exact heC hC⟩)
  calc (incEdges Ein x \ Fout).card
      ≤ ((incEdges Ein x \ (Fout ∪ CoreE)) ∪ incEdges CoreE x).card := Finset.card_le_card hsub
    _ ≤ (incEdges Ein x \ (Fout ∪ CoreE)).card + (incEdges CoreE x).card :=
        Finset.card_union_le _ _
    _ ≤ (k - 1) + (incEdges CoreE x).card := Nat.add_le_add_right (hinv.x_lost_le x hx) _
    _ = (incEdges CoreE x).card + (k - 1) := Nat.add_comm _ _

/-- Fact 9 (`fact:size_IN`, `main.tex:596-609`): for every `x ∈ X`,
`|incEdges Ein x| ≤ |incEdges F_out x| + deg_Core(x) + (k - 1)`. -/
theorem peelBipartite_in_card_le {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hthresh : 0 < thresh) (hk_thresh : k ≤ thresh)
    {Ein : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y Ein)
    {x : V} (hx : x ∈ X) :
    (incEdges Ein x).card ≤
      (incEdges (peelBipartite k X Y thresh Ein).Facc x).card +
      (incEdges (peelCoreEdges k X Y thresh Ein) x).card + (k - 1) := by
  have hinv := peelInv_final (k := k) hthresh hk_thresh hbip
  set Fout := (peelBipartite k X Y thresh Ein).Facc
  have hsub : incEdges Fout x ⊆ incEdges Ein x :=
    Finset.filter_subset_filter _ hinv.facc_sub
  have hdiff_eq : incEdges Ein x \ Fout = incEdges Ein x \ incEdges Fout x := by
    ext e
    simp only [Finset.mem_sdiff, incEdges, Finset.mem_filter]
    constructor
    · rintro ⟨⟨he1, he2⟩, hnot⟩
      exact ⟨⟨he1, he2⟩, fun h => hnot h.1⟩
    · rintro ⟨⟨he1, he2⟩, hnot⟩
      exact ⟨⟨he1, he2⟩, fun h => hnot ⟨h, he2⟩⟩
  have hcard_sub := Finset.card_le_card hsub
  have hcard_sdiff := Finset.card_sdiff_of_subset hsub
  have hbound := peelBipartite_in_sdiff_out_card_le hthresh hk_thresh hbip hx
  rw [hdiff_eq, hcard_sdiff] at hbound
  omega

/-- Surviving `X`-vertices of `peelBipartite` lie in `X`. -/
theorem peelBipartite_SX_subset {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hthresh : 0 < thresh) (hk_thresh : k ≤ thresh)
    {Ein : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y Ein) :
    (peelBipartite k X Y thresh Ein).SX ⊆ X :=
  (peelInv_final (k := k) hthresh hk_thresh hbip).subX.trans (Finset.filter_subset _ _)

/-- Surviving `Y`-vertices of `peelBipartite` lie in `Y`. -/
theorem peelBipartite_SY_subset {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hthresh : 0 < thresh) (hk_thresh : k ≤ thresh)
    {Ein : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y Ein) :
    (peelBipartite k X Y thresh Ein).SY ⊆ Y :=
  (peelInv_final (k := k) hthresh hk_thresh hbip).subY.trans (Finset.filter_subset _ _)

/-- Outgoing edges of `peelBipartite` are a subset of `Ein`. -/
theorem peelBipartite_Facc_subset {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} (hthresh : 0 < thresh) (hk_thresh : k ≤ thresh)
    {Ein : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y Ein) :
    (peelBipartite k X Y thresh Ein).Facc ⊆ Ein :=
  (peelInv_final (k := k) hthresh hk_thresh hbip).facc_sub

/-- Core edges of `peelBipartite` are a subset of `Ein`. -/
theorem peelCoreEdges_subset_in {V : Type*} [DecidableEq V] (k : ℕ) (X Y : Finset V)
    (thresh : ℕ) (Ein : Finset (Sym2 V)) :
    peelCoreEdges k X Y thresh Ein ⊆ Ein :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

/-- Every edge in `peelCoreEdges` connects a surviving vertex in `SX` to a surviving vertex in
`SY`. -/
theorem peelCoreEdges_mem_bip {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} {Ein : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ peelCoreEdges k X Y thresh Ein) :
    ∃ x ∈ (peelBipartite k X Y thresh Ein).SX,
      ∃ y ∈ (peelBipartite k X Y thresh Ein).SY, e = s(x, y) :=
  (Finset.mem_filter.mp he).2

/-- Every edge in `Ein` whose `Y`-endpoint has fewer than `thresh` incident edges in `Ein`
is retained in `(peelBipartite k X Y thresh Ein).Facc` (Eq. (4), `eq:OUT_recur`). -/
theorem peelBipartite_mem_Facc_of_lt {V : Type*} [DecidableEq V] {k : ℕ} {X Y : Finset V}
    {thresh : ℕ} {Ein : Finset (Sym2 V)} (hbip : IsBipEdgeSet X Y Ein)
    {x y : V} (hx : x ∈ X) (he : s(x, y) ∈ Ein) (hlt : (incEdges Ein y).card < thresh) :
    s(x, y) ∈ (peelBipartite k X Y thresh Ein).Facc := by
  have hnotE0 : s(x, y) ∉ peelInitEdges Y thresh Ein := by
    intro hmem
    rcases Finset.mem_filter.mp hmem with ⟨_, y', hy'Y, hy'e, hge⟩
    have hy'_eq : y' = y := by
      rcases Sym2.mem_iff.mp hy'e with rfl | rfl
      · exact absurd hx (Finset.disjoint_right.mp hbip.disjoint hy'Y)
      · rfl
    subst hy'_eq
    omega
  have hmemInit : s(x, y) ∈ (peelInitState X Y thresh Ein).Facc :=
    Finset.mem_sdiff.mpr ⟨he, hnotE0⟩
  have hmono : ∀ m, (peelInitState X Y thresh Ein).Facc ⊆
      ((peelStep k (peelInitEdges Y thresh Ein))^[m] (peelInitState X Y thresh Ein)).Facc := by
    intro m
    induction m with
    | zero => exact Finset.Subset.refl _
    | succ m ihm =>
      rw [Function.iterate_succ']
      exact ihm.trans Finset.subset_union_left
  exact hmono _ hmemInit

end Papers.arxiv_2412_11195
