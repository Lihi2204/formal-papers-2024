

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Aragão, João Pedro Marciano, Walner
   Mendonça, "Degree conditions for Ramsey goodness of paths", arXiv:2403.13742,
   https://arxiv.org/abs/2403.13742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Longest-Path Boundary Isolation, Hamiltonian Component Decomposition, and Minimum-Degree Paths

This module formalizes Sections 4 and 5.1 of Aragão–Marciano–Mendonça,
*Degree conditions for Ramsey goodness of paths* (`arXiv:2403.13742`), providing:

1. **Lemma 4.2**: Pósa's longest-path closure lemma, together with
   unconditional endpoint isolation, unconditional induced Hamiltonian path extraction, full
   boundary isolation under the endpoint degree-sum condition, a compiling $K_2$ disproof of the
   unguarded Hamiltonian-cycle claim, and the sharp repaired theorem requiring at least $3$
   vertices on the longest path.
2. **Lemma 4.1**: The $P_d$-free connected-component decomposition,
   including a compiling $(K_2, d = 3)$ disproof of the unguarded Hamiltonian-cycle claim, the
   sharp repaired theorem for $4 \le d$, and the all-$d$ ($1 \le d$) component and Hamiltonian-path
   decomposition needed downstream.
3. **Proposition 5.1**: Every finite graph on $n$ vertices
   with minimum degree at least $\lfloor n / (k + 1) \rfloor$ contains a path on
   $\lceil n / k \rceil$ vertices ($0 < k$), together with non-vacuity and sharpness witnesses.

## Main declarations

* `SimpleGraph.neighborSet_subset_support_of_longest_isPath`: unconditional endpoint isolation for a
  longest path in `G`.
* `SimpleGraph.exists_isHamiltonian_walk_induce_support`: unconditional Hamiltonian path on the
  subgraph induced by a path's support.
* `SimpleGraph.longest_isPath_completeGraph_two_not_isHamiltonian`,
  `SimpleGraph.not_longest_isPath_induce_isHamiltonian`: $K_2$ counterexample and disproof of the
  unguarded cycle claim in Lemma 4.2.
* `SimpleGraph.longest_isPath_induce_isHamiltonian`: sharp repaired Lemma 4.2 for longest paths
  with `3 ≤ #(P.support.toFinset)`.
* `SimpleGraph.forall_not_adj_of_longest_isPath_of_le_degree_add_degree`: full boundary isolation
  under `#(P.support.toFinset) ≤ G.degree u + G.degree v` for all path lengths.
* `SimpleGraph.completeGraph_two_pathGraph_three_free_minDegree`,
  `SimpleGraph.not_exists_finpartition_isHamiltonian_without_four_le`: $(K_2, d = 3)$ counterexample
  and disproof of the unguarded cycle claim in Lemma 4.1.
* `SimpleGraph.exists_finpartition_connectedComponent_isHamiltonian_walk`: all-$d$ (`1 ≤ d`)
  connected-component and Hamiltonian-path decomposition.
* `SimpleGraph.exists_finpartition_connectedComponent_isHamiltonian`: sharp repaired Lemma 4.1
  connected-component and Hamiltonian-cycle decomposition for `4 ≤ d`.
* `SimpleGraph.not_adj_of_mem_parts_of_ne`: distinct parts of a component partition have no
  crossing edges.
* `SimpleGraph.pathGraph_card_isContained_of_isHamiltonian_walk`: a Hamiltonian walk on an induced
  subset gives `pathGraph #A ⊑ G`.
* `SimpleGraph.pathGraph_ceil_isContained_of_minDegree`: Proposition 5.1 (`pathGraph ⌈n / k⌉₊ ⊑ G`
  from `n / (k + 1) ≤ G.minDegree` when `0 < k`).

## Source correspondence

* Lemma 4.2:
  `SimpleGraph.neighborSet_subset_support_of_longest_isPath`,
  `SimpleGraph.forall_not_adj_of_longest_isPath_of_le_degree_add_degree`,
  `SimpleGraph.longest_isPath_induce_isHamiltonian`,
  `SimpleGraph.not_longest_isPath_induce_isHamiltonian`.
* Lemma 4.1:
  `SimpleGraph.exists_finpartition_connectedComponent_isHamiltonian`,
  `SimpleGraph.exists_finpartition_connectedComponent_isHamiltonian_walk`,
  `SimpleGraph.not_exists_finpartition_isHamiltonian_without_four_le`.
* Proposition 5.1:
  `SimpleGraph.pathGraph_ceil_isContained_of_minDegree`.

## Formalization Notes

* **Erratum (Lemma 4.2 / `\label{prop:ham-cycle}`)**: The paper claims that if $P$ is a longest
  path with endpoints $u, v$ and $d(u) + d(v) \ge |V(P)|$, then $G[V(P)]$ has a Hamiltonian cycle,
  without requiring $|V(P)| \ge 3$. For $G = K_2$ and the 1-edge path $P$,
  $d(u) + d(v) = 2 = |V(P)|$, yet $K_2$ has no Hamiltonian cycle
  (`not_longest_isPath_induce_isHamiltonian`). Requiring `3 ≤ #(P.support.toFinset)` repairs the
  cycle claim (`longest_isPath_induce_isHamiltonian`).
* **Erratum (Lemma 4.1 / `\label{lem:decomposition}`)**: The paper states Lemma 4.1 for all
  $d \in \mathbb{N}$ without requiring $d \ge 4$. At $d = 3$ and $G = K_2$, $K_2$ is $P_3$-free with
  $\delta(K_2) = 1 = \lfloor 3 / 2 \rfloor$, forcing the unique part $A_1 = V(K_2)$ of size $2$,
  which has no Hamiltonian cycle (`not_exists_finpartition_isHamiltonian_without_four_le`).
  Requiring `4 ≤ d` repairs the Hamiltonian-cycle decomposition
  (`exists_finpartition_connectedComponent_isHamiltonian`), while for all `1 ≤ d` every component
  still admits a Hamiltonian path (`exists_finpartition_connectedComponent_isHamiltonian_walk`),
  which suffices for the application in Proposition 5.1 (where
  $d = 2 \lfloor n / (k + 1) \rfloor + 1$ takes values $1$ and $3$).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

private lemma pathGraph_isContained_of_le {m n : ℕ} (h : m ≤ n) : pathGraph m ⊑ pathGraph n :=
  ⟨⟨⟨Fin.castLE h, fun hab ↦ by simpa [pathGraph_adj] using hab⟩, Fin.castLE_injective h⟩⟩

private lemma walk_isPath_induce_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {s : Set V} {P : G.Walk u v} (hP : P.IsPath) (hs : ∀ x ∈ P.support, x ∈ s) :
    (P.induce s hs).IsPath := by
  rw [Walk.isPath_def]
  refine List.Nodup.of_map (Embedding.induce (G := G) s).toHom ?_
  rw [← Walk.support_map, Walk.map_induce]
  exact hP.support_nodup

private lemma isHamiltonian_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H)
    (hG : G.IsHamiltonian) : H.IsHamiltonian := by
  intro hcard
  have hcard' : Fintype.card α ≠ 1 := by rwa [e.card_eq]
  obtain ⟨a, p, hp⟩ := hG hcard'
  exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩

/-! ### Longest-path isolation and Hamiltonian cycle closure -/

/-- For any path `P` of maximum length in `G`, the neighbors of both endpoints of `P` lie in
`P.support`. -/
theorem neighborSet_subset_support_of_longest_isPath {V : Type*} {G : SimpleGraph V}
    {u v : V} {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ ⦃a b : V⦄ (Q : G.Walk a b), Q.IsPath → Q.length ≤ P.length) :
    G.neighborSet u ⊆ {x | x ∈ P.support} ∧ G.neighborSet v ⊆ {x | x ∈ P.support} := by
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · by_contra hmem
    have hle := hmax (Walk.cons hw.symm P) ((Walk.cons_isPath_iff hw.symm P).mpr ⟨hP, hmem⟩)
    rw [Walk.length_cons] at hle
    omega
  · by_contra hmem
    have hle := hmax (Walk.cons hw.symm P.reverse)
      ((Walk.cons_isPath_iff hw.symm P.reverse).mpr ⟨hP.reverse, by simpa using hmem⟩)
    rw [Walk.length_cons, Walk.length_reverse] at hle
    omega

/-- Any path `P` in `G` induces a Hamiltonian path on `G.induce (P.support.toFinset : Set V)`. -/
theorem exists_isHamiltonian_walk_induce_support {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (P : G.Walk u v) (hP : P.IsPath) :
    ∃ (u' v' : ↥(P.support.toFinset : Set V))
      (P' : (G.induce (P.support.toFinset : Set V)).Walk u' v'), P'.IsHamiltonian := by
  let S : Set V := (P.support.toFinset : Set V)
  have hs : ∀ x ∈ P.support, x ∈ S := fun x hx ↦ List.mem_toFinset.mpr hx
  let u' : S := ⟨u, hs u P.start_mem_support⟩
  let v' : S := ⟨v, hs v P.end_mem_support⟩
  let P' : (G.induce S).Walk u' v' := P.induce S hs
  refine ⟨u', v', P', (walk_isPath_induce_of_isPath hP hs).isHamiltonian_of_mem fun x ↦ ?_⟩
  have hx : x.1 ∈ P.support := List.mem_toFinset.mp x.2
  have hx' : x.1 ∈ (P'.map (Embedding.induce (G := G) S).toHom).support := by
    rwa [Walk.map_induce]
  rw [Walk.support_map, List.mem_map] at hx'
  obtain ⟨y, hy, hyx⟩ := hx'
  rwa [← Subtype.ext hyx]

private lemma isHamiltonian_induce_support_aux {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    {P : G.Walk u v} (hP : P.IsPath)
    (hnu : G.neighborSet u ⊆ {x | x ∈ P.support})
    (hnv : G.neighborSet v ⊆ {x | x ∈ P.support})
    (hcard : 3 ≤ #(P.support.toFinset))
    (hdeg : #(P.support.toFinset) ≤ G.degree u + G.degree v) :
    (G.induce (P.support.toFinset : Set V)).IsHamiltonian := by
  classical
  let S : Set V := (P.support.toFinset : Set V)
  have hs : ∀ x ∈ P.support, x ∈ S := fun x hx ↦ List.mem_toFinset.mpr hx
  let u' : S := ⟨u, hs u P.start_mem_support⟩
  let v' : S := ⟨v, hs v P.end_mem_support⟩
  let P' : (G.induce S).Walk u' v' := P.induce S hs
  have hP' : P'.IsPath := walk_isPath_induce_of_isPath hP hs
  have hmap : P'.map (Embedding.induce (G := G) S).toHom = P := Walk.map_induce _ _
  have hlenP' : P'.length = P.length :=
    (Walk.length_map (Embedding.induce (G := G) S).toHom P').symm.trans (congrArg Walk.length hmap)
  have hcardS : Fintype.card S = #(P.support.toFinset) := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
  have hcard_len : #(P.support.toFinset) = P.length + 1 := by
    rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support]
  let m := P.length
  have hm2 : 2 ≤ m := by omega
  let A : Finset (Fin m) := univ.filter fun i ↦ G.Adj u (P.getVert (i.val + 1))
  let B : Finset (Fin m) := univ.filter fun i ↦ G.Adj v (P.getVert i.val)
  have hcardA : G.degree u = #A := by
    rw [← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun i _ ↦ P.getVert (i.val + 1))
      (fun i hi ↦ ?_) (fun i _ j _ hij ↦ ?_) (fun w hw ↦ ?_)
    · dsimp only [A] at hi
      rw [mem_neighborFinset]
      exact (Finset.mem_filter.mp hi).2
    · have hi' : i.val + 1 ≤ P.length := i.isLt
      have hj' : j.val + 1 ≤ P.length := j.isLt
      have heq := hP.getVert_injOn hi' hj' hij
      exact Fin.ext (by omega)
    · rw [mem_neighborFinset] at hw
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hnu hw)
      have hk0 : k ≠ 0 := by rintro rfl; exact G.irrefl (Walk.getVert_zero P ▸ hw)
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      refine ⟨⟨k - 1, by omega⟩, ?_, by simp [Nat.sub_add_cancel hk1]⟩
      dsimp only [A]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Nat.sub_add_cancel hk1] using hw⟩
  have hcardB : G.degree v = #B := by
    rw [← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun i _ ↦ P.getVert i.val)
      (fun i hi ↦ ?_) (fun i _ j _ hij ↦ Fin.ext (hP.getVert_injOn i.isLt.le j.isLt.le hij))
      (fun w hw ↦ ?_)
    · dsimp only [B] at hi
      rw [mem_neighborFinset]
      exact (Finset.mem_filter.mp hi).2
    · rw [mem_neighborFinset] at hw
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hnv hw)
      have hklt : k < m := by
        rcases hk.eq_or_lt with rfl | hlt
        · rw [Walk.getVert_length] at hw
          exact (G.irrefl hw).elim
        · exact hlt
      refine ⟨⟨k, hklt⟩, ?_, rfl⟩
      dsimp only [B]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  have hinter : 0 < #(A ∩ B) := by
    have hunion : #(A ∪ B) ≤ m := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin m)
    have hsum := card_union_add_card_inter A B
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hinter
  rw [Finset.mem_inter] at hi
  have hiA : G.Adj u (P.getVert (i.val + 1)) := by
    dsimp only [A] at hi
    exact (Finset.mem_filter.mp hi.1).2
  have hiB : G.Adj v (P.getVert i.val) := by
    dsimp only [B] at hi
    exact (Finset.mem_filter.mp hi.2).2
  have hget : ∀ k, (P'.getVert k).1 = P.getVert k := fun k ↦
    (Walk.getVert_map (Embedding.induce (G := G) S).toHom P' k).symm.trans
      (congrArg (fun w ↦ Walk.getVert w k) hmap)
  have h1 : (G.induce S).Adj (P'.getVert (i.val + 1)) u' := by
    rw [comap_adj, Embedding.coe_subtype, hget]
    exact hiA.symm
  have h2 : (G.induce S).Adj (P'.getVert i.val) v' := by
    rw [comap_adj, Embedding.coe_subtype, hget]
    exact hiB.symm
  let Q₀ : (G.induce S).Walk u' (P'.getVert (i.val + 1)) :=
    ((P'.take i.val).concat h2).append (P'.drop (i.val + 1)).reverse
  have hQ₀ : Q₀.IsPath := by
    rw [Walk.isPath_def]
    have htail : v' :: (P'.drop (i.val + 1)).reverse.support.tail =
        (P'.drop (i.val + 1)).reverse.support :=
      Walk.cons_tail_support ((P'.drop (i.val + 1)).reverse)
    have hmin : (i.val + 1) ⊓ P'.length = i.val + 1 :=
      Nat.min_eq_left (by rw [hlenP']; exact i.isLt)
    have hsupp₁ :
        Q₀.support = (P'.take i.val).support ++ (P'.drop (i.val + 1)).reverse.support := by
      simp only [Q₀, Walk.support_append, Walk.support_concat, List.append_assoc,
        List.cons_append, List.nil_append, htail]
    have hsupp : Q₀.support =
        P'.support.take (i.val + 1) ++ (P'.support.drop (i.val + 1)).reverse := by
      rw [hsupp₁, Walk.support_take, Walk.support_reverse,
        Walk.drop_support_eq_support_drop_min, hmin]
    rw [hsupp]
    have hnd := hP'.support_nodup
    rw [← List.take_append_drop (i.val + 1) P'.support, List.nodup_append'] at hnd
    rw [List.nodup_append', List.nodup_reverse]
    exact ⟨hnd.1, hnd.2.1, fun x hx hr ↦ hnd.2.2 hx (List.mem_reverse.mp hr)⟩
  let c : (G.induce S).Walk u' u' := Q₀.concat h1
  have hc_cyc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_dropLast_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [Walk.dropLast_concat, Walk.isPath_copy]
      exact hQ₀
    · simp only [c, Q₀, Walk.length_concat, Walk.length_append, Walk.length_reverse,
        Walk.take_length, Walk.drop_length, hlenP']
      have hmin : i.val ⊓ m = i.val := Nat.min_eq_left i.isLt.le
      omega
  have hc_len : c.length = Fintype.card S := by
    simp only [c, Q₀, Walk.length_concat, Walk.length_append, Walk.length_reverse,
      Walk.take_length, Walk.drop_length, hlenP', hcardS, hcard_len]
    have hmin : i.val ⊓ m = i.val := Nat.min_eq_left i.isLt.le
    omega
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc_cyc, hc_len⟩).isHamiltonian

/-- **Full boundary isolation for longest paths**: if `P` is a path of maximum length in `G` with
endpoints `u` and `v` satisfying `#(P.support.toFinset) ≤ G.degree u + G.degree v`, then there are
no edges in `G` between `P.support` and its complement. -/
theorem forall_not_adj_of_longest_isPath_of_le_degree_add_degree {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ ⦃a b : V⦄ (Q : G.Walk a b), Q.IsPath → Q.length ≤ P.length)
    (hdeg : #(P.support.toFinset) ≤ G.degree u + G.degree v) :
    ∀ x ∈ P.support, ∀ y : V, G.Adj x y → y ∈ P.support := by
  obtain ⟨hnu, hnv⟩ := neighborSet_subset_support_of_longest_isPath hP hmax
  by_cases hcard : 3 ≤ #(P.support.toFinset)
  · have hHam : (G.induce (P.support.toFinset : Set V)).IsHamiltonian :=
      isHamiltonian_induce_support_aux hP hnu hnv hcard hdeg
    have hcard_ne : Fintype.card ↥(P.support.toFinset : Set V) ≠ 1 := by
      rw [← Set.toFinset_card, Finset.toFinset_coe]
      omega
    obtain ⟨a, c, hc⟩ := hHam hcard_ne
    intro x hx y hxy
    by_contra hy
    let x' : ↥(P.support.toFinset : Set V) := ⟨x, List.mem_toFinset.mpr hx⟩
    let c' := (c.rotate x' (hc.mem_support x')).tail.reverse
    have hc' : c'.IsHamiltonian := (hc.rotate (hc.mem_support x')).isHamiltonian_tail.reverse
    have hc'len : c'.length = P.length := by
      have hlen1 := hc'.length_eq
      rw [← Set.toFinset_card, Finset.toFinset_coe,
        List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support] at hlen1
      omega
    let Q := c'.map (Embedding.induce (G := G) (P.support.toFinset : Set V)).toHom
    have hQpath : Q.IsPath := by
      rw [Walk.isPath_def, Walk.support_map]
      exact hc'.isPath.support_nodup.map Subtype.coe_injective
    have hyQ : y ∉ Q.support := by
      rw [Walk.support_map, List.mem_map]
      rintro ⟨z, -, hzy⟩
      exact hy (List.mem_toFinset.mp (hzy ▸ z.2))
    have hle := hmax (Walk.cons hxy.symm Q) ((Walk.cons_isPath_iff hxy.symm Q).mpr ⟨hQpath, hyQ⟩)
    change Q.length + 1 ≤ P.length at hle
    dsimp only [Q] at hle
    rw [Walk.length_map, hc'len] at hle
    omega
  · have hlen : P.length ≤ 1 := by
      rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support] at hcard
      omega
    intro x hx y hxy
    rcases P with _ | ⟨hadj, P'⟩
    · simp only [Walk.support_nil, List.mem_singleton] at hx
      rcases hx with rfl
      exact hnu hxy
    · rcases P' with _ | ⟨_, _⟩
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact hnu hxy
        · rcases hmem with rfl | hnil
          · exact hnv hxy
          · cases hnil
      · simp only [Walk.length_cons] at hlen
        omega

/-- If `P` is a path of maximum length in `G` with at least `3` vertices whose endpoints `u` and
`v` satisfy `#(P.support.toFinset) ≤ G.degree u + G.degree v`, then
`G.induce (P.support.toFinset : Set V)` is Hamiltonian and there are no edges between `P.support`
and its complement. -/
theorem longest_isPath_induce_isHamiltonian {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ ⦃a b : V⦄ (Q : G.Walk a b), Q.IsPath → Q.length ≤ P.length)
    (hcard : 3 ≤ #(P.support.toFinset))
    (hdeg : #(P.support.toFinset) ≤ G.degree u + G.degree v) :
    (G.induce (P.support.toFinset : Set V)).IsHamiltonian ∧
      ∀ x ∈ P.support, ∀ y : V, G.Adj x y → y ∈ P.support := by
  obtain ⟨hnu, hnv⟩ := neighborSet_subset_support_of_longest_isPath hP hmax
  exact ⟨isHamiltonian_induce_support_aux hP hnu hnv hcard hdeg,
    forall_not_adj_of_longest_isPath_of_le_degree_add_degree hP hmax hdeg⟩

/-- In `completeGraph (Fin 2)`, the 1-edge path `0 - 1` is a longest path satisfying
`#(P.support.toFinset) ≤ degree 0 + degree 1`, yet the induced subgraph on its support is not
Hamiltonian. -/
theorem longest_isPath_completeGraph_two_not_isHamiltonian :
    let G := completeGraph (Fin 2)
    let P : G.Walk 0 1 := Walk.cons (by decide : G.Adj 0 1) Walk.nil
    P.IsPath ∧
      (∀ ⦃a b : Fin 2⦄ (Q : G.Walk a b), Q.IsPath → Q.length ≤ P.length) ∧
      #(P.support.toFinset) ≤ G.degree 0 + G.degree 1 ∧
      ¬ (G.induce (P.support.toFinset : Set (Fin 2))).IsHamiltonian := by
  dsimp only
  set G := completeGraph (Fin 2)
  set P : G.Walk 0 1 := Walk.cons (by decide : G.Adj 0 1) Walk.nil
  refine ⟨by rw [Walk.isPath_def]; decide, fun a b Q hQ ↦ ?_, by decide, ?_⟩
  · have hlt : Q.length < Fintype.card (Fin 2) := hQ.length_lt
    simp only [Fintype.card_fin] at hlt
    change Q.length ≤ 1
    omega
  · apply not_isHamiltonian_of_card_eq_two
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    decide

/-- Without the lower bound `3 ≤ #(P.support.toFinset)`, a longest path with endpoint degree sum
at least `|V(P)|` need not induce a Hamiltonian graph. -/
theorem not_longest_isPath_induce_isHamiltonian :
    ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {u v : V} (P : G.Walk u v), P.IsPath →
        (∀ ⦃a b : V⦄ (Q : G.Walk a b), Q.IsPath → Q.length ≤ P.length) →
        #(P.support.toFinset) ≤ G.degree u + G.degree v →
        (G.induce (P.support.toFinset : Set V)).IsHamiltonian) := by
  intro h
  obtain ⟨hP, hmax, hdeg, hnot⟩ := longest_isPath_completeGraph_two_not_isHamiltonian
  exact hnot (h _ hP hmax hdeg)

/-! ### Connected-component decomposition of `P_d`-free graphs -/

private theorem card_connectedComponent_supp_and_isHamiltonian_walk
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hfree : (pathGraph d).Free G) (hdeg : d / 2 ≤ G.minDegree)
    (C : G.ConnectedComponent) (A : Finset V) (hA : (A : Set V) = C.supp) :
    d / 2 + 1 ≤ #A ∧ #A ≤ d - 1 ∧
      (∃ u v : ↥(A : Set V), ∃ p : (G.induce (A : Set V)).Walk u v, p.IsHamiltonian) ∧
      (4 ≤ d → (G.induce (A : Set V)).IsHamiltonian) := by
  let H := G.induce (A : Set V)
  let e : H ≃g C.toSimpleGraph :=
    { toEquiv := Set.equivOfEq hA
      map_rel_iff' := by intro x y; rfl }
  have hHconn : H.Connected := e.connected_iff.mpr C.connected_toSimpleGraph
  have : Nonempty ↥(A : Set V) := hHconn.nonempty
  obtain ⟨u, v, P, hP, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  obtain ⟨hnu, hnv⟩ := neighborSet_subset_support_of_longest_isPath hP hmax
  have hlen_ub : P.length + 1 < d := by
    by_contra hle
    push Not at hle
    let P_G : G.Walk u.1 v.1 := P.map (Embedding.induce (G := G) (A : Set V)).toHom
    have hP_G : P_G.IsPath := by
      rw [Walk.isPath_def]
      change (P.map (Embedding.induce (G := G) (A : Set V)).toHom).support.Nodup
      rw [Walk.support_map]
      exact hP.support_nodup.map Subtype.coe_injective
    have hlenPG : P_G.length = P.length :=
      Walk.length_map (Embedding.induce (G := G) (A : Set V)).toHom P
    have hcont : pathGraph (P.length + 1) ⊑ G := hlenPG ▸ hP_G.isContained_pathGraph
    exact hfree ((pathGraph_isContained_of_le hle).trans hcont)
  have hdeg_eq : ∀ x : ↥(A : Set V), H.degree x = G.degree x.1 := fun x ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ by rw [mem_neighborFinset] at hy ⊢; exact hy)
      (fun y₁ _ y₂ _ heq ↦ Subtype.ext heq) (fun w hw ↦ ?_)
    rw [mem_neighborFinset] at hw
    have hxC : x.1 ∈ C.supp := hA ▸ x.2
    have hwA : w ∈ (A : Set V) := hA.symm ▸ C.mem_supp_of_adj_mem_supp hxC hw
    exact ⟨⟨w, hwA⟩, by rw [mem_neighborFinset]; exact hw, rfl⟩
  have hcard_P : #(P.support.toFinset) = P.length + 1 := by
    rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support]
  have hdeg_lb : d / 2 ≤ H.degree u ∧ d / 2 ≤ H.degree v := by
    rw [hdeg_eq u, hdeg_eq v]
    exact ⟨hdeg.trans (G.minDegree_le_degree u.1), hdeg.trans (G.minDegree_le_degree v.1)⟩
  have hP_lb : d / 2 + 1 ≤ #(P.support.toFinset) := by
    have hsub : H.neighborFinset u ⊆ P.support.toFinset := by
      intro w hw
      rw [mem_neighborFinset] at hw
      exact List.mem_toFinset.mpr (hnu hw)
    have hunot : u ∉ H.neighborFinset u := by
      rw [mem_neighborFinset]
      exact H.irrefl
    have hssub : insert u (H.neighborFinset u) ⊆ P.support.toFinset :=
      Finset.insert_subset (List.mem_toFinset.mpr P.start_mem_support) hsub
    have hcard_le := Finset.card_le_card hssub
    rw [Finset.card_insert_of_notMem hunot, card_neighborFinset_eq_degree] at hcard_le
    omega
  have hP_ub : #(P.support.toFinset) ≤ d - 1 := by omega
  have hdeg_sum : #(P.support.toFinset) ≤ H.degree u + H.degree v := by omega
  have hiso := forall_not_adj_of_longest_isPath_of_le_degree_add_degree hP hmax hdeg_sum
  have hwalk_mem : ∀ {a b : ↥(A : Set V)} (W : H.Walk a b), a ∈ P.support → b ∈ P.support := by
    intro a b W
    induction W with
    | nil => exact id
    | @cons x y _ hxy W' ih => exact fun hx ↦ ih (hiso x hx y hxy)
  have hfull : ∀ y : ↥(A : Set V), y ∈ P.support := fun y ↦ by
    obtain ⟨W⟩ := hHconn.preconnected u y
    exact hwalk_mem W P.start_mem_support
  have hP_univ : (P.support.toFinset : Set ↥(A : Set V)) = Set.univ := by
    ext y
    simp [hfull y]
  have hA_card : #A = #(P.support.toFinset) := by
    have heq : P.support.toFinset = Finset.univ := by
      ext y
      simp [hfull y]
    rw [heq, Finset.card_univ, ← Set.toFinset_card, Finset.toFinset_coe]
  refine ⟨hA_card ▸ hP_lb, hA_card ▸ hP_ub, ⟨u, v, P, hP.isHamiltonian_of_mem hfull⟩,
    fun hd4 ↦ ?_⟩
  have hPcard3 : 3 ≤ #(P.support.toFinset) := by omega
  have hHSupp : (H.induce (P.support.toFinset : Set ↥(A : Set V))).IsHamiltonian :=
    (longest_isPath_induce_isHamiltonian hP hmax hPcard3 hdeg_sum).1
  let eSupp : H.induce (P.support.toFinset : Set ↥(A : Set V)) ≃g H :=
    { toEquiv := (Set.equivOfEq hP_univ).trans (Equiv.Set.univ ↥(A : Set V))
      map_rel_iff' := by intro x y; rfl }
  exact isHamiltonian_congr eSupp hHSupp

/-- **All-`d` component and Hamiltonian-path decomposition**: if `1 ≤ d`, `G` is `P_d`-free, and
`d / 2 ≤ G.minDegree`, then `V` admits a partition into connected components of `G`, each of size
in `[d / 2 + 1, d - 1]`, and each induced subgraph admits a Hamiltonian path. -/
theorem exists_finpartition_connectedComponent_isHamiltonian_walk
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hfree : (pathGraph d).Free G) (hdeg : d / 2 ≤ G.minDegree) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      ∀ A ∈ P.parts,
        d / 2 + 1 ≤ #A ∧ #A ≤ d - 1 ∧
        (∃ C : G.ConnectedComponent, (A : Set V) = C.supp) ∧
        (∃ u v : ↥(A : Set V), ∃ p : (G.induce (A : Set V)).Walk u v, p.IsHamiltonian) := by
  classical
  let P : Finpartition (Finset.univ : Finset V) := Finpartition.ofSetoid G.reachableSetoid
  refine ⟨P, fun A hA ↦ ?_⟩
  obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hA
  have hpart : A = P.part x := (P.part_eq_of_mem hA hxA).symm
  let C : G.ConnectedComponent := G.connectedComponentMk x
  have hAC : (A : Set V) = C.supp := by
    ext y
    rw [hpart, Finset.mem_coe, Finpartition.mem_part_ofSetoid_iff_rel]
    change G.Reachable x y ↔ y ∈ C.supp
    rw [ConnectedComponent.mem_supp_iff, G.reachable_comm, ← ConnectedComponent.eq]
  obtain ⟨hlb, hub, hwalk, _⟩ :=
    card_connectedComponent_supp_and_isHamiltonian_walk hd hfree hdeg C A hAC
  exact ⟨hlb, hub, ⟨C, hAC⟩, hwalk⟩

/-- **Sharp component and Hamiltonian-cycle decomposition**: if `4 ≤ d`, `G` is `P_d`-free, and
`d / 2 ≤ G.minDegree`, then `V` admits a partition into connected components of `G`, each of size
in `[d / 2 + 1, d - 1]`, and each induced subgraph is Hamiltonian. -/
theorem exists_finpartition_connectedComponent_isHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 4 ≤ d) (hfree : (pathGraph d).Free G) (hdeg : d / 2 ≤ G.minDegree) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      ∀ A ∈ P.parts,
        d / 2 + 1 ≤ #A ∧ #A ≤ d - 1 ∧
        (∃ C : G.ConnectedComponent, (A : Set V) = C.supp) ∧
        (G.induce (A : Set V)).IsHamiltonian := by
  classical
  let P : Finpartition (Finset.univ : Finset V) := Finpartition.ofSetoid G.reachableSetoid
  refine ⟨P, fun A hA ↦ ?_⟩
  obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hA
  have hpart : A = P.part x := (P.part_eq_of_mem hA hxA).symm
  let C : G.ConnectedComponent := G.connectedComponentMk x
  have hAC : (A : Set V) = C.supp := by
    ext y
    rw [hpart, Finset.mem_coe, Finpartition.mem_part_ofSetoid_iff_rel]
    change G.Reachable x y ↔ y ∈ C.supp
    rw [ConnectedComponent.mem_supp_iff, G.reachable_comm, ← ConnectedComponent.eq]
  obtain ⟨hlb, hub, _, hHam⟩ :=
    card_connectedComponent_supp_and_isHamiltonian_walk (by omega) hfree hdeg C A hAC
  exact ⟨hlb, hub, ⟨C, hAC⟩, hHam hd⟩

/-- If `A` and `B` are distinct parts of a partition whose parts are connected components of `G`,
then no edge of `G` joins `A` to `B`. -/
theorem not_adj_of_mem_parts_of_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} {P : Finpartition s}
    (hcomp : ∀ A ∈ P.parts, ∃ C : G.ConnectedComponent, (A : Set V) = C.supp)
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hne : A ≠ B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) : ¬ G.Adj u v := by
  intro huv
  obtain ⟨C, hC⟩ := hcomp A hA
  have huC : u ∈ C.supp := hC ▸ hu
  have hvA : v ∈ (A : Set V) := hC.symm ▸ C.mem_supp_of_adj_mem_supp huC huv
  exact Finset.disjoint_left.mp (P.disjoint hA hB hne) (Finset.mem_coe.mp hvA) hv

/-- If the subgraph of `G` induced by a finite set `A` has a Hamiltonian walk, then `G` contains
`pathGraph #A`. -/
theorem pathGraph_card_isContained_of_isHamiltonian_walk {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {u v : ↥(A : Set V)}
    {p : (G.induce (A : Set V)).Walk u v} (hp : p.IsHamiltonian) :
    pathGraph #A ⊑ G := by
  have hpos : 0 < #A := Finset.card_pos.mpr ⟨u.1, u.2⟩
  have hlen : p.length + 1 = #A := by
    have hpeq := hp.length_eq
    rw [← Set.toFinset_card, Finset.toFinset_coe] at hpeq
    omega
  have hcont : pathGraph #A ⊑ G.induce (A : Set V) := by
    rw [← hlen]
    exact hp.isPath.isContained_pathGraph
  exact hcont.trans ⟨(Embedding.induce (G := G) (A : Set V)).toCopy⟩

/-- **$(K_2, d = 3)$ counterexample to unguarded component Hamiltonian-cycle decomposition**:
`completeGraph (Fin 2)` is `P_3`-free and has minimum degree `1 = 3 / 2`, yet every partition of
`Finset.univ : Finset (Fin 2)` into parts of size in `[3 / 2 + 1, 3 - 1]` contains a part whose
induced subgraph is not Hamiltonian. -/
theorem completeGraph_two_pathGraph_three_free_minDegree :
    let G := completeGraph (Fin 2)
    (pathGraph 3).Free G ∧
      3 / 2 ≤ G.minDegree ∧
      ∀ P : Finpartition (Finset.univ : Finset (Fin 2)),
        (∀ A ∈ P.parts, 3 / 2 + 1 ≤ #A ∧ #A ≤ 3 - 1) →
        ∃ A ∈ P.parts, ¬ (G.induce (A : Set (Fin 2))).IsHamiltonian := by
  dsimp only
  set G := completeGraph (Fin 2)
  refine ⟨fun h ↦ ?_, ?_, fun P hP ↦ ?_⟩
  · have hcard := Fintype.card_le_of_embedding h.some.toEmbedding
    simp only [Fintype.card_fin] at hcard
    omega
  · have hdeg : G.minDegree = 1 := by
      have hreg : G.IsRegularOfDegree 1 := by
        intro v
        fin_cases v <;> decide
      exact hreg.minDegree_eq
    rw [hdeg]
  · obtain ⟨A, hA⟩ := P.parts_nonempty (by decide : (Finset.univ : Finset (Fin 2)) ≠ ∅)
    refine ⟨A, hA, ?_⟩
    have hcardA := hP A hA
    apply not_isHamiltonian_of_card_eq_two
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    omega

/-- Without `4 ≤ d`, a `P_d`-free graph with `d / 2 ≤ G.minDegree` need not admit a partition into
parts of size in `[d / 2 + 1, d - 1]` whose induced subgraphs are Hamiltonian. -/
theorem not_exists_finpartition_isHamiltonian_without_four_le :
    ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {d : ℕ}, 1 ≤ d → (pathGraph d).Free G → d / 2 ≤ G.minDegree →
        ∃ P : Finpartition (Finset.univ : Finset V),
          ∀ A ∈ P.parts,
            d / 2 + 1 ≤ #A ∧ #A ≤ d - 1 ∧
            (G.induce (A : Set V)).IsHamiltonian) := by
  intro h
  obtain ⟨hfree, hdeg, hfail⟩ := completeGraph_two_pathGraph_three_free_minDegree
  obtain ⟨P, hP⟩ := h (by omega : 1 ≤ 3) hfree hdeg
  obtain ⟨A, hA, hnot⟩ := hfail P fun A hA ↦ ⟨(hP A hA).1, (hP A hA).2.1⟩
  exact hnot (hP A hA).2.2

/-! ### Linear-sized path from minimum degree -/

/-- If a finite graph `G` on `n` vertices has minimum degree at least `n / (k + 1)` with `0 < k`,
then `G` contains `pathGraph ⌈(n : ℚ) / k⌉₊`. -/
theorem pathGraph_ceil_isContained_of_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (hdeg : Fintype.card V / (k + 1) ≤ G.minDegree) :
    pathGraph ⌈(Fintype.card V : ℚ) / k⌉₊ ⊑ G := by
  classical
  set n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hceil0 : ⌈(n : ℚ) / k⌉₊ = 0 := by simp [hn0]
    rw [hceil0]
    exact IsContained.of_isEmpty
  · have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
    by_contra hno
    let c := ⌈(n : ℚ) / k⌉₊
    let d := 2 * (n / (k + 1)) + 1
    have hc_pos : 1 ≤ c := by
      rw [Nat.one_le_ceil_iff]
      positivity
    have hc_le_d : c ≤ d := by
      change ⌈(n : ℚ) / k⌉₊ ≤ 2 * (n / (k + 1)) + 1
      rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
      norm_cast
      have hqk : n / (k + 1) ≤ (n / (k + 1)) * k := Nat.le_mul_of_pos_right _ hk
      have hdiv : (k + 1) * (n / (k + 1)) + n % (k + 1) = n := Nat.div_add_mod n (k + 1)
      have hmod : n % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt n (by omega))
      calc
        n = (k + 1) * (n / (k + 1)) + n % (k + 1) := hdiv.symm
        _ ≤ (k + 1) * (n / (k + 1)) + k := by omega
        _ = (n / (k + 1)) * k + n / (k + 1) + k := by ring
        _ ≤ (n / (k + 1)) * k + (n / (k + 1)) * k + k := by omega
        _ = (2 * (n / (k + 1)) + 1) * k := by ring
    have hfree_d : (pathGraph d).Free G := fun hcont ↦
      hno ((pathGraph_isContained_of_le hc_le_d).trans hcont)
    have hdeg_d : d / 2 ≤ G.minDegree := by
      have hd2 : d / 2 = n / (k + 1) := by omega
      rwa [hd2]
    obtain ⟨P, hP⟩ := exists_finpartition_connectedComponent_isHamiltonian_walk
      (by omega : 1 ≤ d) hfree_d hdeg_d
    have hpart_bounds : ∀ A ∈ P.parts, n / (k + 1) + 1 ≤ #A ∧ #A ≤ c - 1 := fun A hA ↦ by
      obtain ⟨hlb, _, _, ⟨u, v, p, hp⟩⟩ := hP A hA
      have hlb' : n / (k + 1) + 1 ≤ #A := by
        have hd2 : d / 2 = n / (k + 1) := by omega
        rwa [← hd2]
      refine ⟨hlb', ?_⟩
      by_contra hub
      push Not at hub
      have hcA : c ≤ #A := by omega
      exact hno ((pathGraph_isContained_of_le hcA).trans
        (pathGraph_card_isContained_of_isHamiltonian_walk hp))
    let m := #P.parts
    have hm_lt : m < k + 1 := by
      have hsum_lb : m * (n / (k + 1) + 1) ≤ n := by
        calc
          m * (n / (k + 1) + 1) = ∑ _ ∈ P.parts, (n / (k + 1) + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ A ∈ P.parts, #A := Finset.sum_le_sum fun A hA ↦ (hpart_bounds A hA).1
          _ = n := by simpa [n] using P.sum_card_parts
      have hn_lt : n < (k + 1) * (n / (k + 1) + 1) := by
        have hdiv := Nat.div_add_mod n (k + 1)
        have hmod := Nat.mod_lt n (by omega : 0 < k + 1)
        nlinarith
      nlinarith
    have hsum_ub : n ≤ m * (c - 1) := by
      calc
        n = ∑ A ∈ P.parts, #A := by simpa [n] using P.sum_card_parts.symm
        _ ≤ ∑ _ ∈ P.parts, (c - 1) := Finset.sum_le_sum fun A hA ↦ (hpart_bounds A hA).2
        _ = m * (c - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hk_ceil : k * (c - 1) < n := by
      have hlt : c - 1 < c := Nat.sub_lt hc_pos Nat.one_pos
      rw [Nat.lt_ceil, lt_div_iff₀ (by positivity)] at hlt
      exact_mod_cast (by
        have hcast : ((k * (c - 1) : ℕ) : ℚ) = (c - 1 : ℕ) * k := by push_cast; ring
        linarith : ((k * (c - 1) : ℕ) : ℚ) < (n : ℚ))
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp hm_lt
    nlinarith

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for longest-path Hamiltonian closure: on the `5`-vertex graph consisting
of a diamond on `{0, 1, 2, 3}` (missing edge `0 ~ 3`) and an isolated vertex `4`, the path
`0 - 1 - 2 - 3` has length `3`, non-adjacent endpoints, proper support `{0, 1, 2, 3} ≠ univ`,
and satisfies all hypotheses of `longest_isPath_induce_isHamiltonian`. -/
theorem diamondIsolated_longest_isPath_witness :
    let G : SimpleGraph (Fin 5) :=
      { Adj := fun a b ↦ a ≠ b ∧ a.val < 4 ∧ b.val < 4 ∧
          ¬ (a.val = 0 ∧ b.val = 3) ∧ ¬ (a.val = 3 ∧ b.val = 0)
        symm := ⟨fun _ _ ⟨hne, ha, hb, h03, h30⟩ ↦ ⟨hne.symm, hb, ha,
          fun ⟨hb0, ha3⟩ ↦ h30 ⟨ha3, hb0⟩, fun ⟨hb3, ha0⟩ ↦ h03 ⟨ha0, hb3⟩⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    let P : G.Walk 0 3 :=
      Walk.cons (by decide : G.Adj 0 1)
        (Walk.cons (by decide : G.Adj 1 2)
          (Walk.cons (by decide : G.Adj 2 3) Walk.nil))
    P.IsPath ∧
      (∀ ⦃a b : Fin 5⦄ (Q : G.Walk a b), Q.IsPath → Q.length ≤ P.length) ∧
      3 ≤ #(P.support.toFinset) ∧
      #(P.support.toFinset) ≤ G.degree 0 + G.degree 3 ∧
      ¬ G.Adj 0 3 ∧
      (G.induce (P.support.toFinset : Set (Fin 5))).IsHamiltonian := by
  dsimp only
  set G : SimpleGraph (Fin 5) :=
    { Adj := fun a b ↦ a ≠ b ∧ a.val < 4 ∧ b.val < 4 ∧
        ¬ (a.val = 0 ∧ b.val = 3) ∧ ¬ (a.val = 3 ∧ b.val = 0)
      symm := ⟨fun _ _ ⟨hne, ha, hb, h03, h30⟩ ↦ ⟨hne.symm, hb, ha,
        fun ⟨hb0, ha3⟩ ↦ h30 ⟨ha3, hb0⟩, fun ⟨hb3, ha0⟩ ↦ h03 ⟨ha0, hb3⟩⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  set P : G.Walk 0 3 :=
    Walk.cons (by decide : G.Adj 0 1)
      (Walk.cons (by decide : G.Adj 1 2)
        (Walk.cons (by decide : G.Adj 2 3) Walk.nil))
  have hP : P.IsPath := by
    rw [Walk.isPath_def]
    decide
  have hmax : ∀ ⦃a b : Fin 5⦄ (Q : G.Walk a b), Q.IsPath → Q.length ≤ P.length := by
    intro a b Q hQ
    rcases Nat.eq_zero_or_pos Q.length with h0 | hpos
    · simp [h0]
    · have hno4 : (4 : Fin 5) ∉ Q.support := by
        intro hmem
        have hnotnil : ¬ Q.Nil := Walk.not_nil_iff_lt_length.mpr hpos
        have hsupp4 := G.mem_support_of_mem_walk_support Q hnotnil hmem
        rw [mem_support] at hsupp4
        obtain ⟨y, hy⟩ := hsupp4
        exact absurd hy.2.1 (by decide)
      have hsub : Q.support.toFinset ⊆ ({0, 1, 2, 3} : Finset (Fin 5)) := by
        intro x hx
        rw [List.mem_toFinset] at hx
        fin_cases x
        · exact by decide
        · exact by decide
        · exact by decide
        · exact by decide
        · exact (hno4 hx).elim
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hQ.support_nodup, Walk.length_support] at hcard
      have h4 : (#({0, 1, 2, 3} : Finset (Fin 5))) = 4 := by decide
      change Q.length ≤ 3
      omega
  have hcard3 : 3 ≤ #(P.support.toFinset) := by decide
  have hdeg0 : 2 ≤ G.degree 0 := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : ({1, 2} : Finset (Fin 5)) ⊆ G.neighborFinset 0 := by
      intro x hx
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact by decide
    have hle := Finset.card_le_card hsub
    have h2 : (#({1, 2} : Finset (Fin 5))) = 2 := by decide
    omega
  have hdeg3 : 2 ≤ G.degree 3 := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : ({1, 2} : Finset (Fin 5)) ⊆ G.neighborFinset 3 := by
      intro x hx
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact by decide
    have hle := Finset.card_le_card hsub
    have h2 : (#({1, 2} : Finset (Fin 5))) = 2 := by decide
    omega
  have hP4 : #(P.support.toFinset) = 4 := by decide
  have hdeg : #(P.support.toFinset) ≤ G.degree 0 + G.degree 3 := by omega
  have hnot03 : ¬ G.Adj 0 3 := fun h ↦ h.2.2.2.1 ⟨rfl, rfl⟩
  exact ⟨hP, hmax, hcard3, hdeg, hnot03,
    (longest_isPath_induce_isHamiltonian hP hmax hcard3 hdeg).1⟩

/-- Non-vacuity witness for the all-`d` Hamiltonian-path decomposition: `completeGraph (Fin 2)`
satisfies all hypotheses of `exists_finpartition_connectedComponent_isHamiltonian_walk` at
`d = 3`. -/
theorem completeGraph_two_witness_decomposition_walk :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 2)),
      ∀ A ∈ P.parts,
        3 / 2 + 1 ≤ #A ∧ #A ≤ 3 - 1 ∧
        (∃ C : (completeGraph (Fin 2)).ConnectedComponent, (A : Set (Fin 2)) = C.supp) ∧
        (∃ u v : ↥(A : Set (Fin 2)),
          ∃ p : ((completeGraph (Fin 2)).induce (A : Set (Fin 2))).Walk u v, p.IsHamiltonian) :=
  exists_finpartition_connectedComponent_isHamiltonian_walk (by omega)
    completeGraph_two_pathGraph_three_free_minDegree.1
    completeGraph_two_pathGraph_three_free_minDegree.2.1

private lemma two_le_minDegree_disjointComplete {m : ℕ} (hm : 3 ≤ m)
    {G : SimpleGraph (Fin 3 ⊕ Fin m)} [DecidableRel G.Adj]
    (hG : G = completeGraph (Fin 3) ⊕g completeGraph (Fin m)) : 2 ≤ G.minDegree := by
  subst hG
  refine le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  rcases x with a | b
  · refine le_trans ?_ (Finset.card_le_card (t := _) (s := (Finset.univ.erase a).image Sum.inl)
        fun y hy ↦ ?_)
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    · rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      rw [mem_neighborFinset, sum_adj_inl, top_adj]
      exact (Finset.mem_erase.mp hc).1.symm
  · refine le_trans ?_ (Finset.card_le_card (t := _) (s := (Finset.univ.erase b).image Sum.inr)
        fun y hy ↦ ?_)
    · rw [Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
      omega
    · rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      rw [mem_neighborFinset, sum_adj_inr, top_adj]
      exact (Finset.mem_erase.mp hc).1.symm

/-- Non-vacuity multi-component witness for the repaired `4 ≤ d` decomposition: on the disjoint
union `completeGraph (Fin 3) ⊕g completeGraph (Fin 4)` with `d = 5`, the graph is `P_5`-free, has
minimum degree `2 = 5 / 2`, and admits a Hamiltonian connected-component partition into two parts
of sizes `3` and `4`. -/
theorem sum_completeGraph_witness_decomposition :
    let G := completeGraph (Fin 3) ⊕g completeGraph (Fin 4)
    ∃ P : Finpartition (Finset.univ : Finset (Fin 3 ⊕ Fin 4)),
      P.parts.card = 2 ∧
      ∀ A ∈ P.parts,
        5 / 2 + 1 ≤ #A ∧ #A ≤ 5 - 1 ∧
        (∃ C : G.ConnectedComponent, (A : Set (Fin 3 ⊕ Fin 4)) = C.supp) ∧
        (G.induce (A : Set (Fin 3 ⊕ Fin 4))).IsHamiltonian := by
  dsimp only
  set G := completeGraph (Fin 3) ⊕g completeGraph (Fin 4)
  have hfree : (pathGraph 5).Free G := by
    rintro ⟨f⟩
    have hinj : Function.Injective f := fun a b h ↦ f.injective h
    have himg : #(Finset.univ.image f) = 5 :=
      (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_fin 5)
    have hleft : ∀ {u v : Fin 3 ⊕ Fin 4}, G.Reachable u v → u.isLeft = v.isLeft := by
      rintro u v ⟨w⟩
      induction w with
      | nil => rfl
      | @cons a b c hab _ ih =>
        rcases a with a | a <;> rcases b with b | b <;> simp_all [G]
    cases h0 : f 0 with
    | inl a0 =>
      have hsub : Finset.univ.image f ⊆ Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 4) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
        obtain ⟨w⟩ := preconnected_pathGraph 5 0 i
        have hl := hleft ⟨w.map f.toHom⟩
        change (f 0).isLeft = (f i).isLeft at hl
        rw [h0] at hl
        cases hi : f i with
        | inl a => exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
        | inr b => simp [hi] at hl
      have hle := Finset.card_le_card hsub
      have hle3 : #(Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 4)) ≤ 3 :=
        Finset.card_image_le.trans_eq (Fintype.card_fin 3)
      omega
    | inr b0 =>
      have hsub : Finset.univ.image f ⊆ Finset.univ.image (Sum.inr : Fin 4 → Fin 3 ⊕ Fin 4) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
        obtain ⟨w⟩ := preconnected_pathGraph 5 0 i
        have hl := hleft ⟨w.map f.toHom⟩
        change (f 0).isLeft = (f i).isLeft at hl
        rw [h0] at hl
        cases hi : f i with
        | inl a => simp [hi] at hl
        | inr b => exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      have hle := Finset.card_le_card hsub
      have hle4 : #(Finset.univ.image (Sum.inr : Fin 4 → Fin 3 ⊕ Fin 4)) ≤ 4 :=
        Finset.card_image_le.trans_eq (Fintype.card_fin 4)
      omega
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  have hdeg : 5 / 2 ≤ G.minDegree := two_le_minDegree_disjointComplete (by omega) rfl
  obtain ⟨P, hP⟩ :=
    exists_finpartition_connectedComponent_isHamiltonian (by omega : 4 ≤ 5) hfree hdeg
  refine ⟨P, ?_, hP⟩
  have hsum : ∑ A ∈ P.parts, #A = 7 := by
    simpa [Fintype.card_sum] using P.sum_card_parts
  have h3le : ∀ A ∈ P.parts, 3 ≤ #A := fun A hA ↦ (hP A hA).1
  have hle4 : ∀ A ∈ P.parts, #A ≤ 4 := fun A hA ↦ (hP A hA).2.1
  have hsl : #P.parts * 3 ≤ 7 := by
    calc
      #P.parts * 3 = ∑ _ ∈ P.parts, 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ P.parts, #A := Finset.sum_le_sum h3le
      _ = 7 := hsum
  have hsu : 7 ≤ #P.parts * 4 := by
    calc
      7 = ∑ A ∈ P.parts, #A := hsum.symm
      _ ≤ ∑ _ ∈ P.parts, 4 := Finset.sum_le_sum hle4
      _ = #P.parts * 4 := by rw [Finset.sum_const, smul_eq_mul]
  omega

/-- Non-vacuity and sharpness witness for minimum-degree linear path containment:
1. On two disjoint triangles (`Fin 3 ⊕ Fin 3`, `n = 6`, `k = 2`), `minDegree ≥ 6 / 3`, and
   `pathGraph ⌈6 / 2⌉₊ = pathGraph 3 ⊑ G`.
2. On three disjoint edges (`Fin 3 × Fin 2`, `n = 6`, `k = 2`), `minDegree = 1 = 6 / 3 - 1`, and
   `¬ pathGraph 3 ⊑ H`, showing the `n / (k + 1)` minimum-degree threshold is sharp. -/
theorem minDegree_linear_path_witness_and_sharpness :
    let G : SimpleGraph (Fin 3 ⊕ Fin 3) :=
      { Adj := fun a b ↦ (a.isLeft ∧ b.isLeft ∧ a ≠ b) ∨ (a.isRight ∧ b.isRight ∧ a ≠ b)
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3.symm⟩)
          (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3.symm⟩)⟩
        loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h3⟩ ↦ h3 rfl) (fun ⟨_, _, h3⟩ ↦ h3 rfl)⟩ }
    let H : SimpleGraph (Fin 3 × Fin 2) :=
      { Adj := fun u v ↦ u.1 = v.1 ∧ u.2 ≠ v.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩ }
    (Fintype.card (Fin 3 ⊕ Fin 3) / (2 + 1) ≤ G.minDegree ∧
      pathGraph ⌈(Fintype.card (Fin 3 ⊕ Fin 3) : ℚ) / 2⌉₊ ⊑ G) ∧
    (H.minDegree = Fintype.card (Fin 3 × Fin 2) / (2 + 1) - 1 ∧
      ¬ pathGraph ⌈(Fintype.card (Fin 3 × Fin 2) : ℚ) / 2⌉₊ ⊑ H) := by
  dsimp only
  set G : SimpleGraph (Fin 3 ⊕ Fin 3) :=
    { Adj := fun a b ↦ (a.isLeft ∧ b.isLeft ∧ a ≠ b) ∨ (a.isRight ∧ b.isRight ∧ a ≠ b)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3.symm⟩)
        (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3.symm⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h3⟩ ↦ h3 rfl) (fun ⟨_, _, h3⟩ ↦ h3 rfl)⟩ }
  set H : SimpleGraph (Fin 3 × Fin 2) :=
    { Adj := fun u v ↦ u.1 = v.1 ∧ u.2 ≠ v.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩ }
  have hGdeg : Fintype.card (Fin 3 ⊕ Fin 3) / (2 + 1) ≤ G.minDegree := by
    rw [Fintype.card_sum, Fintype.card_fin]
    refine G.le_minDegree_of_forall_le_degree _ fun x ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    rcases x with a | b
    · have hsub : ({Sum.inl ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩,
          Sum.inl ⟨(a.val + 2) % 3, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 3 ⊕ Fin 3)) ⊆
          G.neighborFinset (Sum.inl a) := by
        intro y hy
        rw [mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact Or.inl ⟨rfl, rfl, by simp [Fin.ext_iff]; omega⟩
      have hne : (Sum.inl ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3 ⊕ Fin 3) ≠
          Sum.inl ⟨(a.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
        simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]
        omega
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard2
      exact hcard2
    · have hsub : ({Sum.inr ⟨(b.val + 1) % 3, Nat.mod_lt _ (by omega)⟩,
          Sum.inr ⟨(b.val + 2) % 3, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 3 ⊕ Fin 3)) ⊆
          G.neighborFinset (Sum.inr b) := by
        intro y hy
        rw [mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact Or.inr ⟨rfl, rfl, by simp [Fin.ext_iff]; omega⟩
      have hne : (Sum.inr ⟨(b.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3 ⊕ Fin 3) ≠
          Sum.inr ⟨(b.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
        simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]
        omega
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard2
      exact hcard2
  have hHdeg : H.minDegree = Fintype.card (Fin 3 × Fin 2) / (2 + 1) - 1 := by
    have hreg : H.IsRegularOfDegree 1 := by
      intro ⟨i, j⟩
      rw [← card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (i, j) = {(i, ⟨1 - j.val, by omega⟩)} := by
        ext ⟨i', j'⟩
        rw [mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hj⟩
          refine Prod.ext hi.symm ?_
          fin_cases j <;> fin_cases j' <;> simp_all
        · intro h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
      rw [hset, Finset.card_singleton]
    rw [hreg.minDegree_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hHno : ¬ pathGraph ⌈(Fintype.card (Fin 3 × Fin 2) : ℚ) / 2⌉₊ ⊑ H := by
    have hceil : ⌈(Fintype.card (Fin 3 × Fin 2) : ℚ) / 2⌉₊ = 3 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      norm_num
    rw [hceil]
    rintro ⟨f⟩
    have hinj := f.injective
    have hadj01 : H.Adj (f 0) (f 1) := f.toHom.map_adj (by decide : (pathGraph 3).Adj 0 1)
    have hadj12 : H.Adj (f 1) (f 2) := f.toHom.map_adj (by decide : (pathGraph 3).Adj 1 2)
    have hf01 : (f 0).1 = (f 1).1 := hadj01.1
    have hf12 : (f 1).1 = (f 2).1 := hadj12.1
    have hne01 : (f 0).2 ≠ (f 1).2 := hadj01.2
    have hne12 : (f 1).2 ≠ (f 2).2 := hadj12.2
    have hne02 : (f 0).2 ≠ (f 2).2 := fun h ↦ by
      have h02 : f 0 = f 2 := Prod.ext (hf01.trans hf12) h
      have h02' := hinj h02
      exact absurd h02' (by decide)
    have hv01 : (f 0).2.val ≠ (f 1).2.val := Fin.val_ne_of_ne hne01
    have hv12 : (f 1).2.val ≠ (f 2).2.val := Fin.val_ne_of_ne hne12
    have hv02 : (f 0).2.val ≠ (f 2).2.val := Fin.val_ne_of_ne hne02
    have hlt0 : (f 0).2.val < 2 := (f 0).2.isLt
    have hlt1 : (f 1).2.val < 2 := (f 1).2.isLt
    have hlt2 : (f 2).2.val < 2 := (f 2).2.isLt
    omega
  exact ⟨⟨hGdeg, pathGraph_ceil_isContained_of_minDegree (k := 2) Nat.zero_lt_two hGdeg⟩,
    hHdeg, hHno⟩

end SimpleGraph
