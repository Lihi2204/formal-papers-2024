module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.EisensteinTreePoly
public import Papers.arxiv_2408_10338.LogSpaceList

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Tactic.Linarith

/-!
# LogSpace Euler-Tour Tree Navigation on Encoded Graphs

This module implements deterministic logarithmic-space tree navigation primitives on
`Cslib.Complexity.Graph` via the standard cyclic-neighbor Euler tour:

* `graphNextCyclicNeighbor`, `eulerStep`: next neighbor of `cur` after `prev` in cyclic
  vertex-index order and one directed-edge step of the Euler tour.
* `eulerStep_subtree_spec`: exact structural theorem on finite trees (`G.induced.IsTree`) showing
  that starting from an adjacent pair `(u, v)`, `eulerStep` traverses the subtree `hT.sector u v`
  in `2 * subtreeCard hT u v - 1` steps, returning to `(v, u)` and visiting every downward tree
  edge in exact cyclic preorder.
* `treeEdgeTourContains`, `treeEdgeTourLen`, `treeParentIdx`, `treeIsChildIdx`,
  `treeIsInSubtreeIdx`, `treeSubtreeCardIdx`, `treeIsLastChildIdx`, and `treeNextChildIdx`,
  together with their exact specifications on trees and `ComputableInSpace` certificates in
  `O(log |G|)` work space.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

/-! ### Part 1: Canonical Bijection Between First-Occurrence Indices and Induced Vertices -/

/-- Canonical first-occurrence index in `G.vertices` of a declared vertex `v`. -/
@[expose]
def firstVertOf (G : Graph) (v : {x // x ∈ G.vertices}) : ℕ :=
  G.vertices.idxOf v.1

theorem firstVertOf_lt (G : Graph) (v : {x // x ∈ G.vertices}) :
    firstVertOf G v < G.vertices.length :=
  List.idxOf_lt_length_of_mem v.2

theorem getElem_firstVertOf (G : Graph) (v : {x // x ∈ G.vertices}) :
    G.vertices[firstVertOf G v]'(firstVertOf_lt G v) = v.1 :=
  List.getElem_idxOf (firstVertOf_lt G v)

private theorem idxOf_getElem_le {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length), l.idxOf l[i] ≤ i
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: t, 0, _ => by simp
  | a :: t, i + 1, hi => by
    have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ, List.idxOf_cons]
    by_cases h : (a == t[i]'hi') = true
    · simp [h]
    · simp only [Bool.not_eq_true] at h
      simp only [h]
      exact Nat.succ_le_succ (idxOf_getElem_le t hi')

theorem graphIsFirstVert_firstVertOf (G : Graph) (v : {x // x ∈ G.vertices}) :
    graphIsFirstVert G (firstVertOf G v) = true := by
  rw [graphIsFirstVert_eq_true_iff]
  refine ⟨firstVertOf_lt G v, fun j hj => ?_⟩
  have hlt : j < G.vertices.length := lt_trans hj (firstVertOf_lt G v)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    getElem_firstVertOf]
  intro heq
  have hle : G.vertices.idxOf v.1 ≤ j := by
    rw [← heq]
    exact idxOf_getElem_le G.vertices hlt
  dsimp only [firstVertOf] at hj
  omega

/-- Declared vertex of `G` corresponding to a first-occurrence index `i`. -/
@[expose]
def vertOfFirstIdx (G : Graph) {i : ℕ} (hi : graphIsFirstVert G i = true) :
    {x // x ∈ G.vertices} :=
  ⟨G.vertices[i]'((graphIsFirstVert_eq_true_iff G i).mp hi).1, List.getElem_mem _⟩

theorem vertOfFirstIdx_firstVertOf (G : Graph) (v : {x // x ∈ G.vertices}) :
    vertOfFirstIdx G (graphIsFirstVert_firstVertOf G v) = v := by
  ext
  exact getElem_firstVertOf G v

theorem firstVertOf_vertOfFirstIdx (G : Graph) {i : ℕ} (hi : graphIsFirstVert G i = true) :
    firstVertOf G (vertOfFirstIdx G hi) = i := by
  obtain ⟨hlt, hmin⟩ := (graphIsFirstVert_eq_true_iff G i).mp hi
  have hle : G.vertices.idxOf G.vertices[i] ≤ i := idxOf_getElem_le G.vertices hlt
  rcases lt_or_eq_of_le hle with hlt' | heq
  · exfalso
    have hidx_lt : G.vertices.idxOf G.vertices[i] < G.vertices.length :=
      lt_trans hlt' hlt
    have hne := hmin (G.vertices.idxOf G.vertices[i]) hlt'
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
      List.getElem_idxOf hidx_lt] at hne
    exact hne rfl
  · exact heq

theorem firstVertOf_injective (G : Graph) : Function.Injective (firstVertOf G) := by
  intro u v huv
  have h1 := getElem_firstVertOf G u
  have h2 := getElem_firstVertOf G v
  ext
  rw [← h1, ← h2]
  congr 1

theorem graphAdjIdx_iff_induced (G : Graph) {i j : ℕ}
    (hi : graphIsFirstVert G i = true) (hj : graphIsFirstVert G j = true) :
    graphAdjIdx G i j = true ↔ G.induced.Adj (vertOfFirstIdx G hi) (vertOfFirstIdx G hj) := by
  have hi' := ((graphIsFirstVert_eq_true_iff G i).mp hi).1
  have hj' := ((graphIsFirstVert_eq_true_iff G j).mp hj).1
  rw [graphAdjIdx_eq_true_iff G hi' hj', Graph.induced_adj]
  rfl

theorem graphAdjIdx_firstVertOf (G : Graph) (u v : {x // x ∈ G.vertices}) :
    graphAdjIdx G (firstVertOf G u) (firstVertOf G v) = true ↔ G.induced.Adj u v := by
  rw [graphAdjIdx_iff_induced G (graphIsFirstVert_firstVertOf G u)
    (graphIsFirstVert_firstVertOf G v), vertOfFirstIdx_firstVertOf, vertOfFirstIdx_firstVertOf]

/-! ### Part 2: Cyclic Neighbor Ordering and Euler Tour -/

/-- Next first-occurrence neighbor of `cur` after `prev` in cyclic index order modulo
`G.vertices.length` (returning `prev % n` if none exists, or `0` if `G.vertices` is empty). -/
@[expose]
def graphNextCyclicNeighbor (G : Graph) (prev cur : ℕ) : ℕ :=
  let n := G.vertices.length
  if n = 0 then 0
  else
    match (List.range n).find? (fun k =>
      let c := (prev + k + 1) % n
      graphIsFirstVert G c && graphAdjIdx G cur c) with
    | some k => (prev + k + 1) % n
    | none => prev % n

/-- One directed-edge step `(prev, cur) ↦ (cur, nextCyclicNeighbor G prev cur)` of the
Euler tour. -/
@[expose]
def eulerStep (G : Graph) (e : ℕ × ℕ) : ℕ × ℕ :=
  (e.2, graphNextCyclicNeighbor G e.1 e.2)

/-- Formula for `graphNextCyclicNeighbor G prev cur`. -/
theorem graphNextCyclicNeighbor_eq (G : Graph) (prev cur : ℕ) :
    graphNextCyclicNeighbor G prev cur =
      (let n := G.vertices.length
       if n = 0 then 0
       else
         match (List.range n).find? (fun k =>
           let c := (prev + k + 1) % n
           graphIsFirstVert G c && graphAdjIdx G cur c) with
         | some k => (prev + k + 1) % n
         | none => prev % n) := by
  rfl

/-- Formula for `eulerStep G e`. -/
theorem eulerStep_eq (G : Graph) (e : ℕ × ℕ) :
    eulerStep G e = (e.2, graphNextCyclicNeighbor G e.1 e.2) := by
  rfl

/-- List of all first-occurrence neighbors of `cur` in cyclic order starting strictly after
`prev`. -/
@[expose]
def cyclicNeighborsList (G : Graph) (prev cur : ℕ) : List ℕ :=
  let n := G.vertices.length
  if n = 0 then []
  else ((List.range n).map fun k => (prev + k + 1) % n).filter fun c =>
    graphIsFirstVert G c && graphAdjIdx G cur c

private theorem cyclic_mod_inj {n prev a b : ℕ} (ha : a < n) (hb : b < n)
    (heq : (prev + a + 1) % n = (prev + b + 1) % n) : a = b := by
  have h1 : (prev + 1 + a) % n = (prev + 1 + b) % n := by
    rwa [show prev + 1 + a = prev + a + 1 by omega, show prev + 1 + b = prev + b + 1 by omega]
  set p := (prev + 1) % n
  have hp : p < n := Nat.mod_lt _ (by omega)
  have hsub1 : (p + a) % n = (p + b) % n := by
    simpa [p, Nat.add_mod] using h1
  rcases lt_or_ge (p + a) n with hA | hA <;>
  rcases lt_or_ge (p + b) n with hB | hB
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hsub1; omega
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_sub_mod hB, Nat.mod_eq_of_lt (by omega)] at hsub1; omega
  · rw [Nat.mod_eq_sub_mod hA, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hB] at hsub1; omega
  · rw [Nat.mod_eq_sub_mod hA, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod hB, Nat.mod_eq_of_lt (by omega)] at hsub1; omega

private theorem cyclic_mod_surj {n prev c : ℕ} (hc : c < n) :
    ∃ k < n, (prev + k + 1) % n = c := by
  set p := prev % n
  have hp : p < n := Nat.mod_lt _ (by omega)
  have hmod : ∀ k, (prev + k + 1) % n = (p + k + 1) % n := fun k =>
    ((Nat.mod_modEq prev n).symm.add_right k).add_right 1
  by_cases hlt : p < c
  · refine ⟨c - p - 1, by omega, ?_⟩
    rw [hmod, show p + (c - p - 1) + 1 = c by omega, Nat.mod_eq_of_lt hc]
  · refine ⟨n - 1 + c - p, by omega, ?_⟩
    rw [hmod, show p + (n - 1 + c - p) + 1 = c + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hc]

theorem cyclicNeighborsList_nodup (G : Graph) (prev cur : ℕ) :
    (cyclicNeighborsList G prev cur).Nodup := by
  unfold cyclicNeighborsList
  dsimp only
  split_ifs with hn
  · exact List.nodup_nil
  · refine List.Nodup.filter _ ?_
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    exact cyclic_mod_inj (List.mem_range.mp ha) (List.mem_range.mp hb) heq

theorem mem_cyclicNeighborsList_iff (G : Graph) (prev cur c : ℕ) :
    c ∈ cyclicNeighborsList G prev cur ↔
      graphIsFirstVert G c = true ∧ graphAdjIdx G cur c = true := by
  unfold cyclicNeighborsList
  dsimp only
  split_ifs with hn
  · simp only [List.not_mem_nil, false_iff, not_and]
    intro hc
    have := ((graphIsFirstVert_eq_true_iff G c).mp hc).1
    omega
  · simp only [List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hc : c < G.vertices.length := ((graphIsFirstVert_eq_true_iff G c).mp h1).1
      obtain ⟨k, hk, heq⟩ := cyclic_mod_surj (prev := prev) hc
      exact ⟨⟨k, hk, heq⟩, h1, h2⟩

/-- General cyclic successor property: if `xs` is the filtered cyclic list starting after `prev`,
then `graphNextCyclicNeighbor G prev cur` moves each element of `xs` to its cyclic successor. -/
theorem graphNextCyclicNeighbor_eq_head {G : Graph} {prev cur x : ℕ} {xs : List ℕ}
    (hlist : cyclicNeighborsList G prev cur = x :: xs) :
    graphNextCyclicNeighbor G prev cur = x := by
  unfold cyclicNeighborsList at hlist
  have hn : G.vertices.length ≠ 0 := by
    intro h0; simp [h0] at hlist
  simp only [hn, ↓reduceIte] at hlist
  unfold graphNextCyclicNeighbor
  simp only [hn, ↓reduceIte]
  have hfind_eq :
      (((List.range G.vertices.length).map fun k => (prev + k + 1) % G.vertices.length).find?
        fun c => graphIsFirstVert G c && graphAdjIdx G cur c) = some x := by
    rw [← List.head?_filter, hlist, List.head?_cons]
  rw [List.find?_map] at hfind_eq
  cases h : (List.range G.vertices.length).find? (fun k =>
      graphIsFirstVert G ((prev + k + 1) % G.vertices.length) &&
      graphAdjIdx G cur ((prev + k + 1) % G.vertices.length)) with
  | none =>
    simp [h] at hfind_eq
  | some k =>
    simp only [Function.comp_def, h, Option.map_some, Option.some.injEq] at hfind_eq
    simpa [h] using hfind_eq

private theorem cyclicNeighborsList_rotate (G : Graph) {prev : ℕ}
    (k : ℕ) (hk : k < G.vertices.length) :
    let n := G.vertices.length
    let rot := ((List.range n).map fun j => (prev + j + 1) % n)
    ((List.range n).map fun j => ((prev + k + 1) % n + j + 1) % n) =
      rot.drop (k + 1) ++ rot.take (k + 1) := by
  intro n rot
  refine List.ext_getElem (by simp [rot]; omega) fun i hi1 hi2 => ?_
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range]
  have hmod_add : ((prev + k + 1) % n + i + 1) % n = (prev + k + 1 + i + 1) % n := by
    rw [Nat.add_mod, Nat.add_mod ((prev + k + 1) % n), Nat.mod_mod,
        ← Nat.add_mod (prev + k + 1), ← Nat.add_mod]
  rw [hmod_add]
  by_cases hlt : i < n - (k + 1)
  · have hlen_drop : (rot.drop (k + 1)).length = n - (k + 1) := by simp [rot]
    rw [List.getElem_append_left (by omega), List.getElem_drop]
    simp only [rot, List.getElem_map, List.getElem_range]
    congr 1; omega
  · have hlen_drop : (rot.drop (k + 1)).length = n - (k + 1) := by simp [rot]
    rw [List.getElem_append_right (by omega), List.getElem_take]
    simp only [rot, List.getElem_map, List.getElem_range, hlen_drop]
    have hwrap : prev + k + 1 + i + 1 = (prev + (i - (n - (k + 1))) + 1) + n := by omega
    rw [hwrap, Nat.add_mod_right]

theorem cyclicNeighborsList_step {G : Graph} {prev cur x : ℕ} {xs : List ℕ}
    (hprev : prev < G.vertices.length)
    (hlist : cyclicNeighborsList G prev cur = x :: xs) :
    cyclicNeighborsList G x cur = xs ++ [x] := by
  have hn : G.vertices.length ≠ 0 := by omega
  have hx_mem : x ∈ cyclicNeighborsList G prev cur := by rw [hlist]; simp
  have hx_first : graphIsFirstVert G x = true :=
    (mem_cyclicNeighborsList_iff G prev cur x).mp hx_mem |>.1
  have hx_lt : x < G.vertices.length := ((graphIsFirstVert_eq_true_iff G x).mp hx_first).1
  obtain ⟨k, hk, hkx⟩ := cyclic_mod_surj (prev := prev) hx_lt
  let n := G.vertices.length
  let P : ℕ → Bool := fun c => graphIsFirstVert G c && graphAdjIdx G cur c
  let rot := (List.range n).map fun j => (prev + j + 1) % n
  have hrot_eq : ((List.range n).map fun j => (x + j + 1) % n) =
      rot.drop (k + 1) ++ rot.take (k + 1) := by
    rw [← hkx]
    exact cyclicNeighborsList_rotate G k hk
  have htake_filt : (rot.take (k + 1)).filter P = [x] := by
    have hsplit : rot = rot.take (k + 1) ++ rot.drop (k + 1) := (List.take_append_drop _ _).symm
    have hfilt : rot.filter P = x :: xs := by
      simpa [cyclicNeighborsList, hn, rot, P] using hlist
    have hx_in_take : x ∈ rot.take (k + 1) := by
      rw [List.mem_iff_getElem]
      refine ⟨k, by simp [rot]; omega, ?_⟩
      simp only [List.getElem_take, rot, List.getElem_map, List.getElem_range]
      exact hkx
    have hPx : P x = true := by
      have := (mem_cyclicNeighborsList_iff G prev cur x).mp hx_mem
      simp [P, this.1, this.2]
    have hx_in_ft : x ∈ (rot.take (k + 1)).filter P :=
      List.mem_filter.mpr ⟨hx_in_take, hPx⟩
    have hpref : (rot.take (k + 1)).filter P ++ (rot.drop (k + 1)).filter P = x :: xs := by
      rw [← List.filter_append, ← hsplit, hfilt]
    have hnodup : ((rot.take (k + 1)).filter P).Nodup := by
      have : (x :: xs).Nodup := hlist ▸ cyclicNeighborsList_nodup G prev cur
      rw [← hpref] at this
      exact (List.nodup_append.mp this).1
    cases hft : (rot.take (k + 1)).filter P with
    | nil => simp [hft] at hx_in_ft
    | cons y ys =>
      rw [hft, List.cons_append] at hpref
      injection hpref with hy hys
      rcases hy with rfl
      -- `ys` must be empty because `x` is at the very last position `k` of `rot.take (k + 1)`
      have htake_split : rot.take (k + 1) = rot.take k ++ [y] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [rot]; omega)]
        simp only [Option.toList_some, rot, List.getElem_map, List.getElem_range]
        rw [hkx]
      rw [htake_split, List.filter_append, List.filter_cons, hPx, List.filter_nil] at hft hnodup
      simp only [↓reduceIte] at hft hnodup
      cases hpre : (rot.take k).filter P with
      | nil =>
        simp only [hpre, List.nil_append, List.cons.injEq, true_and] at hft
        exact congrArg (List.cons y) hft.symm
      | cons z zs =>
        rw [hpre, List.cons_append] at hft hnodup
        injection hft with hzx hrest
        rcases hzx with rfl
        have : z ∈ zs ++ [z] := by simp
        exact absurd this (List.nodup_cons.mp hnodup).1
  have hdrop_filt : (rot.drop (k + 1)).filter P = xs := by
    have hsplit : rot = rot.take (k + 1) ++ rot.drop (k + 1) := (List.take_append_drop _ _).symm
    have hfilt : rot.filter P = x :: xs := by
      simpa [cyclicNeighborsList, hn, rot, P] using hlist
    rw [hsplit, List.filter_append, htake_filt, List.singleton_append] at hfilt
    exact (List.cons.inj hfilt).2
  unfold cyclicNeighborsList
  simp only [hn, ↓reduceIte]
  change (((List.range n).map fun j => (x + j + 1) % n).filter P) = xs ++ [x]
  rw [hrot_eq, List.filter_append, hdrop_filt, htake_filt]

theorem cyclicNeighborsList_last_of_adj {G : Graph} {prev cur : ℕ}
    (hprev : graphIsFirstVert G prev = true) (hadj : graphAdjIdx G cur prev = true) :
    ∃ cs : List ℕ, cyclicNeighborsList G prev cur = cs ++ [prev] ∧
      (∀ c, c ∈ cs ↔ graphIsFirstVert G c = true ∧ graphAdjIdx G cur c = true ∧ c ≠ prev) := by
  have hp_lt : prev < G.vertices.length := ((graphIsFirstVert_eq_true_iff G prev).mp hprev).1
  have hn : G.vertices.length ≠ 0 := by omega
  let n := G.vertices.length
  let P : ℕ → Bool := fun c => graphIsFirstVert G c && graphAdjIdx G cur c
  have hPprev : P prev = true := by simp [P, hprev, hadj]
  have hrange : List.range n = List.range (n - 1) ++ [n - 1] := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, List.range_succ]
  have hlast : (prev + (n - 1) + 1) % n = prev := by
    rw [show prev + (n - 1) + 1 = prev + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt]
  have hmap : ((List.range n).map fun k => (prev + k + 1) % n) =
      ((List.range (n - 1)).map fun k => (prev + k + 1) % n) ++ [prev] := by
    rw [hrange, List.map_append, List.map_singleton, hlast]
  let cs := (((List.range (n - 1)).map fun k => (prev + k + 1) % n)).filter P
  have heq : cyclicNeighborsList G prev cur = cs ++ [prev] := by
    unfold cyclicNeighborsList
    simp only [hn, ↓reduceIte]
    change (((List.range n).map fun k => (prev + k + 1) % n).filter P) = cs ++ [prev]
    rw [hmap, List.filter_append, List.filter_cons, hPprev, List.filter_nil]
    simp only [↓reduceIte]
    rfl
  refine ⟨cs, heq, fun c => ?_⟩
  have hnodup := cyclicNeighborsList_nodup G prev cur
  rw [heq] at hnodup
  have hnotmem : prev ∉ cs := by
    intro hm
    have := (List.nodup_append.mp hnodup).2.2 prev hm prev (by simp)
    exact this rfl
  constructor
  · intro hc
    have hmem : c ∈ cyclicNeighborsList G prev cur := by rw [heq]; simp [hc]
    have ⟨h1, h2⟩ := (mem_cyclicNeighborsList_iff G prev cur c).mp hmem
    exact ⟨h1, h2, fun h => hnotmem (h ▸ hc)⟩
  · rintro ⟨h1, h2, hne⟩
    have hmem : c ∈ cyclicNeighborsList G prev cur :=
      (mem_cyclicNeighborsList_iff G prev cur c).mpr ⟨h1, h2⟩
    rw [heq, List.mem_append, List.mem_singleton] at hmem
    exact hmem.resolve_right hne

/-! ### Part 3: The Euler Tour Subtree Theorem on Finite Trees -/

private theorem sector_eq_of_isChild {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {o u v : V} (hch : hT.IsChild o u v) :
    hT.sector u v = hT.sector o v := by
  ext x
  simp only [SimpleGraph.IsTree.mem_sector_iff]
  have hd_uv : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hch.adj
  have hd_ov : T.dist o v = T.dist o u + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hch).2
  constructor
  · intro hanc
    by_contra hnot
    have hd_ux := (hT.isAncestor_iff_dist_add_dist_eq).mp hanc
    have hpath_ux_step : hT.uniquePath u x =
        SimpleGraph.Walk.cons hch.adj (hT.uniquePath v x) := by
      symm
      apply hT.uniquePath_eq_of_isPath
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
      refine ⟨fun hu_mem => ?_, (hT.uniquePath_isPath v x).support_nodup⟩
      have hu_anc : hT.IsAncestor v u x := (hT.isAncestor_def _ _ _).mpr hu_mem
      have hd1 := (hT.isAncestor_iff_dist_add_dist_eq).mp hu_anc
      have hd_vu : T.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hch.adj.symm
      omega
    have hdisj : ∀ z ∈ (hT.uniquePath v x).support, z ∉ (hT.uniquePath o u).support := by
      intro z hzv hzo
      have hz_in_uv : hT.IsAncestor u v z := by
        have hz_ux : z ∈ (hT.uniquePath u x).support := by
          rw [hpath_ux_step, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hzv
        have hd_uz := (hT.isAncestor_iff_dist_add_dist_eq).mp ((hT.isAncestor_def _ _ _).mpr hz_ux)
        have hd_vz := (hT.isAncestor_iff_dist_add_dist_eq).mp ((hT.isAncestor_def _ _ _).mpr hzv)
        have htri : T.dist u z ≤ 1 + T.dist v z := by
          have := hT.connected.dist_triangle (u := u) (v := v) (w := z)
          rwa [hd_uv] at this
        have huz_eq : T.dist u z = 1 + T.dist v z := by omega
        exact (hT.isAncestor_iff_dist_add_dist_eq).mpr (by rw [hd_uv]; exact huz_eq.symm)
      have hz_ou := (hT.isAncestor_iff_dist_add_dist_eq).mp ((hT.isAncestor_def _ _ _).mpr hzo)
      have hv_uz := (hT.isAncestor_iff_dist_add_dist_eq).mp hz_in_uv
      have htri := hT.connected.dist_triangle (u := o) (v := z) (w := v)
      rw [SimpleGraph.dist_comm (u := z) (v := u)] at hz_ou
      rw [SimpleGraph.dist_comm (u := z) (v := v)] at htri
      omega
    have hpath_ox : (hT.uniquePath o u).append (hT.uniquePath u x) = hT.uniquePath o x := by
      apply hT.uniquePath_eq_of_isPath
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, hpath_ux_step,
        SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append]
      exact ⟨(hT.uniquePath_isPath o u).support_nodup,
        (hT.uniquePath_isPath v x).support_nodup, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩
    have hv_on_ox : v ∈ (hT.uniquePath o x).support := by
      rw [← hpath_ox, SimpleGraph.Walk.support_append, hpath_ux_step,
        SimpleGraph.Walk.support_cons, List.tail_cons]
      exact List.mem_append_right _ (SimpleGraph.Walk.start_mem_support _)
    exact hnot ((hT.isAncestor_def _ _ _).mpr hv_on_ox)
  · intro hanc
    have hd_vx := (hT.isAncestor_iff_dist_add_dist_eq).mp hanc
    have hd_ux := (hT.isAncestor_iff_dist_add_dist_eq).mp (hT.isAncestor_trans hch.isAncestor hanc)
    exact (hT.isAncestor_iff_dist_add_dist_eq).mpr (by rw [hd_uv]; omega)

/-- Recursive cyclic-preorder list of vertices in the subtree `hT.sector u v` (entered from `u`). -/
private theorem eulerStep_subtree_spec {G : Graph} (hT : G.induced.IsTree) :
    ∀ (m : ℕ) (u v : {x // x ∈ G.vertices}),
      subtreeCard hT u v = m → G.induced.Adj u v →
      let i := firstVertOf G u
      let j := firstVertOf G v
      (eulerStep G)^[2 * m - 1] (i, j) = (j, i) ∧
      (∀ t < 2 * m - 1,
        let e := (eulerStep G)^[t] (i, j)
        ∃ (hp : graphIsFirstVert G e.1 = true) (hc : graphIsFirstVert G e.2 = true),
          vertOfFirstIdx G hc ∈ hT.sector u v ∧
          (0 < t → vertOfFirstIdx G hp ∈ hT.sector u v) ∧
          G.induced.Adj (vertOfFirstIdx G hp) (vertOfFirstIdx G hc)) ∧
      (∀ w ∈ hT.sector u v,
        ∃ t < 2 * m - 1, ((eulerStep G)^[t] (i, j)).2 = firstVertOf G w) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v hm huv
    set i := firstVertOf G u
    set j := firstVertOf G v
    have hi : graphIsFirstVert G i = true := graphIsFirstVert_firstVertOf G u
    have hj : graphIsFirstVert G j = true := graphIsFirstVert_firstVertOf G v
    have hadj_ji : graphAdjIdx G j i = true := (graphAdjIdx_firstVertOf G v u).mpr huv.symm
    obtain ⟨cs, hcs_eq, hcs_mem⟩ := cyclicNeighborsList_last_of_adj hi hadj_ji
    have hcs_nodup : cs.Nodup := by
      have := cyclicNeighborsList_nodup G i j
      rw [hcs_eq] at this
      exact (List.nodup_append.mp this).1
    have hch_iff : ∀ c, c ∈ cs ↔
        ∃ (hc : graphIsFirstVert G c = true), hT.IsChild u v (vertOfFirstIdx G hc) := by
      intro c
      rw [hcs_mem]
      constructor
      · rintro ⟨hc, hadj, hne⟩
        refine ⟨hc, ?_⟩
        have hadj' : G.induced.Adj v (vertOfFirstIdx G hc) := by
          simpa [vertOfFirstIdx_firstVertOf] using (graphAdjIdx_iff_induced G hj hc).mp hadj
        have hne' : vertOfFirstIdx G hc ≠ u := fun h =>
          hne (by rw [← firstVertOf_vertOfFirstIdx G hc, h])
        have hpar : hT.IsChild u u v := ⟨huv, hT.isAncestor_root u v⟩
        rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hadj' with hch | hup
        · exact hch
        · exact absurd (hup.unique_parent hpar) hne'
      · rintro ⟨hc, hch⟩
        have hadj' : graphAdjIdx G j c = true := by
          rw [graphAdjIdx_iff_induced G hj hc, vertOfFirstIdx_firstVertOf]
          exact hch.adj
        have hne' : c ≠ i := fun heq => by
          have : vertOfFirstIdx G hc = u := by
            apply firstVertOf_injective G
            rw [firstVertOf_vertOfFirstIdx G hc]; exact heq
          exact hT.notMem_sector_of_isChild hch (this ▸ hT.isAncestor_root u v)
        exact ⟨hc, hadj', hne'⟩
    -- Sum of subtree cards of `cs` equals `m - 1`
    have hsum_cs : (cs.map fun c =>
        if hc : graphIsFirstVert G c = true then subtreeCard hT u (vertOfFirstIdx G hc) else 0).sum
        + 1 = m := by
      classical
      have hsub := subtreeCard_eq_one_add_sum_children hT u v
      rw [hm] at hsub
      suffices hmap :
          (cs.map fun c =>
            if hc : graphIsFirstVert G c =
              true then subtreeCard hT u (vertOfFirstIdx G hc) else 0).sum
            = ∑ w ∈ childrenFinsetOf hT u v, subtreeCard hT u w by
        omega
      rw [← List.sum_toFinset _ hcs_nodup]
      refine Finset.sum_bij (fun c hc =>
          vertOfFirstIdx G ((hch_iff c).mp (List.mem_toFinset.mp hc)).1)
        (fun c hc => (mem_childrenFinsetOf_iff hT u v _).mpr
          ((hch_iff c).mp (List.mem_toFinset.mp hc)).2)
        (fun c₁ hc₁ c₂ hc₂ heq => by
          have h1 := ((hch_iff c₁).mp (List.mem_toFinset.mp hc₁)).1
          have h2 := ((hch_iff c₂).mp (List.mem_toFinset.mp hc₂)).1
          have := congrArg (firstVertOf G) heq
          rwa [firstVertOf_vertOfFirstIdx G h1, firstVertOf_vertOfFirstIdx G h2] at this)
        (fun w hw => by
          have hcw := (mem_childrenFinsetOf_iff hT u v w).mp hw
          refine ⟨firstVertOf G w, List.mem_toFinset.mpr ((hch_iff _).mpr
            ⟨graphIsFirstVert_firstVertOf G w, by simpa [vertOfFirstIdx_firstVertOf] using hcw⟩),
            ?_⟩
          exact vertOfFirstIdx_firstVertOf G w)
        (fun c hc => by
          have h1 := ((hch_iff c).mp (List.mem_toFinset.mp hc)).1
          simp [h1])
    -- Define the tour duration contributed by a list of children `xs`
    let childWeight (c : ℕ) : ℕ :=
      if hc : graphIsFirstVert G c = true then subtreeCard hT u (vertOfFirstIdx G hc) else 0
    -- Prove by induction on suffixes `xs` of `cs`: starting at `(prev, j)` where
    -- `cyclicNeighborsList G prev j = xs ++ [i] ++ pref`, running `2 * (xs.map childWeight).sum`
    -- steps reaches `(lastPrev, j)` with `cyclicNeighborsList G lastPrev j = i :: ...`,
    -- visiting every vertex in `⋃ c ∈ xs, sector u c`!
    have hwalk : ∀ (xs pref : List ℕ) (prev : ℕ),
        prev < G.vertices.length →
        ∀ (hp : graphIsFirstVert G prev = true),
        G.induced.Adj (vertOfFirstIdx G hp) v →
        (prev = i ∨ vertOfFirstIdx G hp ∈ hT.sector u v) →
        (∀ c ∈ xs, c ∈ cs) →
        cyclicNeighborsList G prev j = xs ++ i :: pref →
        let W := (xs.map childWeight).sum
        ∃ (endPrev : ℕ) (he : graphIsFirstVert G endPrev = true),
          (eulerStep G)^[2 * W] (prev, j) = (endPrev, j) ∧
          graphNextCyclicNeighbor G endPrev j = i ∧
          (endPrev = i ∨ vertOfFirstIdx G he ∈ hT.sector u v) ∧
          (∀ t < 2 * W,
            let e := (eulerStep G)^[t] (prev, j)
            ∃ (hp' : graphIsFirstVert G e.1 = true) (hc' : graphIsFirstVert G e.2 = true),
              vertOfFirstIdx G hc' ∈ hT.sector u v ∧
              (0 < t → vertOfFirstIdx G hp' ∈ hT.sector u v) ∧
              G.induced.Adj (vertOfFirstIdx G hp') (vertOfFirstIdx G hc')) ∧
          (∀ c ∈ xs, ∀ (hc : graphIsFirstVert G c = true),
            ∀ w ∈ hT.sector u (vertOfFirstIdx G hc),
              ∃ t < 2 * W, ((eulerStep G)^[t] (prev, j)).2 = firstVertOf G w) := by
      intro xs
      induction xs with
      | nil =>
        intro pref prev hplt hp hadjp hmemp _ hcyc
        refine ⟨prev, hp, rfl, graphNextCyclicNeighbor_eq_head hcyc, hmemp,
          fun t ht => by simp at ht, fun c hc => by simp at hc⟩
      | cons c rest ihxs =>
        intro pref prev hplt hp hadjp hmemp hsub hcyc
        have hc_cs : c ∈ cs := hsub c (by simp)
        obtain ⟨hc, hch⟩ := (hch_iff c).mp hc_cs
        set w := vertOfFirstIdx G hc
        have hcw_eq : firstVertOf G w = c := firstVertOf_vertOfFirstIdx G hc
        have hsc_lt : subtreeCard hT u w < m := hm ▸ subtreeCard_lt_of_isChild hT u hch
        have hsec_eq : hT.sector v w = hT.sector u w := sector_eq_of_isChild hT hch
        have hsc_eq : subtreeCard hT v w = subtreeCard hT u w := by
          rw [subtreeCard_eq_ncard, subtreeCard_eq_ncard, hsec_eq]
        have hcw_val : childWeight c = subtreeCard hT u w := by simp [childWeight, hc, w]
        -- Apply strong IH to the edge `(v, w)`!
        obtain ⟨hret_c, hstep_c, hvis_c⟩ := ih (subtreeCard hT u w) hsc_lt v w hsc_eq hch.adj
        -- Step 0: `(prev, j) ↦ (j, c)` in 1 step!
        have hfirst : eulerStep G (prev, j) = (j, c) := by
          unfold eulerStep
          rw [graphNextCyclicNeighbor_eq_head hcyc]
        -- After `1 + (2 * childWeight c - 1) = 2 * childWeight c` steps, we are at `(c, j)`!
        have hsc_pos : 0 < subtreeCard hT u w := subtreeCard_pos hT u w
        have h2c : (eulerStep G)^[2 * childWeight c] (prev, j) = (c, j) := by
          rw [show 2 * childWeight c = (2 * subtreeCard hT u w - 1) + 1 by omega,
            Function.iterate_succ_apply, hfirst]
          simpa [j, hcw_eq] using hret_c
        -- Cyclic list after `c` is `rest ++ i :: (pref ++ [c])`
        have hcyc_next : cyclicNeighborsList G c j = rest ++ i :: (pref ++ [c]) := by
          have h := cyclicNeighborsList_step hplt hcyc
          simpa [List.append_assoc] using h
        have hc_lt : c < G.vertices.length := ((graphIsFirstVert_eq_true_iff G c).mp hc).1
        have hw_in_sec : w ∈ hT.sector u v := hch.isAncestor
        obtain ⟨endPrev, heEnd, hrest_eq, hrest_next, hrest_mem, hrest_steps, hrest_vis⟩ :=
          ihxs (pref ++ [c]) c hc_lt hc hch.adj.symm (Or.inr hw_in_sec)
            (fun d hd => hsub d (by simp [hd])) hcyc_next
        set W1 := childWeight c
        set W2 := (rest.map childWeight).sum
        have hW_eq : ((c :: rest).map childWeight).sum = W1 + W2 := rfl
        refine ⟨endPrev, heEnd, ?_, hrest_next, hrest_mem, ?_, ?_⟩
        · rw [hW_eq, Nat.mul_add, Nat.add_comm (2 * W1) (2 * W2), Function.iterate_add_apply, h2c]
          exact hrest_eq
        · intro t ht
          rw [hW_eq, Nat.mul_add] at ht
          rcases Nat.eq_zero_or_pos t with rfl | htpos
          · simp only [Function.iterate_zero_apply]
            refine ⟨hp, hj, ?_, fun h0 => by omega, ?_⟩
            · rw [vertOfFirstIdx_firstVertOf]; exact hT.isAncestor_refl u v
            · rw [vertOfFirstIdx_firstVertOf]; exact hadjp
          · by_cases hlt1 : t < 2 * W1
            · rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply, hfirst]
              rw [hcw_eq] at hstep_c
              obtain ⟨hp1, hc1, hsec1, hsec_p1, hadj1⟩ := hstep_c (t - 1) (by omega)
              rw [hsec_eq] at hsec1
              refine ⟨hp1, hc1, hT.isAncestor_trans hch.isAncestor hsec1, fun _ => ?_, hadj1⟩
              rcases Nat.eq_zero_or_pos (t - 1) with h0 | hpos1
              · have h1eq : ((eulerStep G)^[t - 1] (j, c)).1 = j := by rw [h0]; rfl
                have hv_eq : vertOfFirstIdx G hp1 = v := by
                  apply firstVertOf_injective G
                  rw [firstVertOf_vertOfFirstIdx G hp1, h1eq]
                rw [hv_eq]; exact hT.isAncestor_refl u v
              · have hmem_u : vertOfFirstIdx G hp1 ∈ hT.sector u w := hsec_eq ▸ hsec_p1 hpos1
                exact hT.isAncestor_trans hch.isAncestor hmem_u
            · rw [show t = (t - 2 * W1) + 2 * W1 by omega, Function.iterate_add_apply, h2c]
              obtain ⟨hp2, hc2, hsec2, hsec_p2, hadj2⟩ := hrest_steps (t - 2 * W1) (by omega)
              refine ⟨hp2, hc2, hsec2, fun _ => ?_, hadj2⟩
              rcases Nat.eq_zero_or_pos (t - 2 * W1) with h0 | hpos2
              · have h1eq : ((eulerStep G)^[t - 2 * W1] (c, j)).1 = c := by rw [h0]; rfl
                have hw_eq : vertOfFirstIdx G hp2 = w := by
                  apply firstVertOf_injective G
                  rw [firstVertOf_vertOfFirstIdx G hp2, h1eq, hcw_eq]
                rw [hw_eq]; exact hw_in_sec
              · exact hsec_p2 hpos2
        · intro d hd hd_first x hx
          rw [hW_eq, Nat.mul_add]
          rcases List.mem_cons.mp hd with rfl | hrest
          · have hx' : x ∈ hT.sector v w := by
              rw [hsec_eq]; convert hx using 2
            obtain ⟨t, ht, hvt⟩ := hvis_c x hx'
            refine ⟨t + 1, by omega, ?_⟩
            rw [Function.iterate_succ_apply, hfirst]
            simpa [j, hcw_eq] using hvt
          · obtain ⟨t, ht, hvt⟩ := hrest_vis d hrest hd_first x hx
            refine ⟨t + 2 * W1, by omega, ?_⟩
            rw [Function.iterate_add_apply, h2c]
            exact hvt
    -- Instantiate `hwalk` with `xs := cs`, `pref := []`, `prev := i`!
    have hcyc0 : cyclicNeighborsList G i j = cs ++ i :: [] := hcs_eq
    have hi_lt : i < G.vertices.length := firstVertOf_lt G u
    obtain ⟨endPrev, heEnd, hwalk_eq, hwalk_next, hwalk_mem, hwalk_steps, hwalk_vis⟩ :=
      hwalk cs [] i hi_lt hi (by rw [vertOfFirstIdx_firstVertOf]; exact huv) (Or.inl rfl)
        (fun _ h => h) hcyc0
    have hW_val : (cs.map childWeight).sum = m - 1 := by
      change (cs.map childWeight).sum + 1 = m at hsum_cs
      omega
    have hm_pos : 0 < m := hm ▸ subtreeCard_pos hT u v
    have h2m : 2 * m - 1 = 2 * (cs.map childWeight).sum + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [h2m, Function.iterate_succ_apply', hwalk_eq]
      unfold eulerStep
      rw [hwalk_next]
    · intro t ht
      rw [h2m] at ht
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
      · exact hwalk_steps t hlt
      · rw [hwalk_eq]
        refine ⟨heEnd, hj, by rw [vertOfFirstIdx_firstVertOf]; exact hT.isAncestor_refl u v,
          fun hpos => ?_, ?_⟩
        · rcases hwalk_mem with hEq | hSec
          · exfalso
            cases hcs_nil : cs with
            | nil => simp [hcs_nil] at hpos
            | cons c₀ rest₀ =>
              have hposW : 0 < (cs.map childWeight).sum := by
                rw [hcs_nil, List.map_cons, List.sum_cons]
                obtain ⟨hc₀, _⟩ := (hch_iff c₀).mp (by simp [hcs_nil])
                have := subtreeCard_pos hT u (vertOfFirstIdx G hc₀)
                simp only [childWeight, hc₀, ↓reduceDIte]; omega
              have ht_prev := hwalk_steps (2 * (cs.map childWeight).sum - 1) (by omega)
              obtain ⟨hp', hc', hsec', _, _⟩ := ht_prev
              have hstep_last : (eulerStep G)^[2 * (cs.map childWeight).sum] (i, j) =
                  eulerStep G ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)) := by
                conv_lhs => rw [show 2 * (cs.map childWeight).sum =
                  (2 * (cs.map childWeight).sum - 1) + 1 by omega]
                rw [Function.iterate_succ_apply']
              rw [hwalk_eq] at hstep_last
              have heq_p : endPrev =
                  ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)).2 :=
                congrArg Prod.fst hstep_last
              have heq_v : vertOfFirstIdx G heEnd = vertOfFirstIdx G hc' := by
                apply firstVertOf_injective G
                rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx]
                exact heq_p
              have hsec_end : vertOfFirstIdx G heEnd ∈ hT.sector u v := heq_v ▸ hsec'
              have hi_eq : vertOfFirstIdx G heEnd = u := by
                apply firstVertOf_injective G
                rw [firstVertOf_vertOfFirstIdx]; exact hEq
              rw [hi_eq] at hsec_end
              exact hT.notMem_sector_of_isChild (⟨huv, hT.isAncestor_root u v⟩ : hT.IsChild u u v)
                hsec_end
          · exact hSec
        · -- Adjacency `(endPrev, j)`
          have hadj_end : graphAdjIdx G j endPrev = true := by
            rcases hwalk_mem with rfl | hSecEnd
            · exact hadj_ji
            · have hlast : endPrev ∈ cyclicNeighborsList G endPrev j := by
                have hpos : 0 < 2 * (cs.map childWeight).sum := by
                  cases hcs_nil : cs with
                  | nil =>
                    rw [hcs_nil] at hwalk_eq
                    simp only [List.map_nil, List.sum_nil, Nat.mul_zero,
                      Function.iterate_zero_apply, Prod.mk.injEq] at hwalk_eq
                    exfalso
                    have hi_eq : vertOfFirstIdx G heEnd = u := by
                      apply firstVertOf_injective G
                      rw [firstVertOf_vertOfFirstIdx]; exact hwalk_eq.1.symm
                    exact hT.notMem_sector_of_isChild
                      (⟨huv, hT.isAncestor_root u v⟩ : hT.IsChild u u v) (hi_eq ▸ hSecEnd)
                  | cons c₀ _ =>
                    rw [List.map_cons, List.sum_cons]
                    obtain ⟨hc₀, _⟩ := (hch_iff c₀).mp (by simp [hcs_nil])
                    have := subtreeCard_pos hT u (vertOfFirstIdx G hc₀)
                    simp only [childWeight, hc₀, ↓reduceDIte]; omega
                have hlast_eq : (eulerStep G)^[2 * (cs.map childWeight).sum] (i, j) =
                    eulerStep G ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)) := by
                  conv_lhs => rw [show 2 * (cs.map childWeight).sum =
                    (2 * (cs.map childWeight).sum - 1) + 1 by omega]
                  rw [Function.iterate_succ_apply']
                rw [hwalk_eq] at hlast_eq
                have hprev_e := hwalk_steps (2 * (cs.map childWeight).sum - 1) (by omega)
                obtain ⟨hp', hc', _, _, hadj'⟩ := hprev_e
                have h2eq : ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)).2 = endPrev :=
                  (congrArg Prod.fst hlast_eq).symm
                have hnext_j : graphNextCyclicNeighbor G
                    ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)).1 endPrev = j := by
                  have := congrArg Prod.snd hlast_eq
                  simpa [eulerStep, h2eq] using this.symm
                have hne_nil : cyclicNeighborsList G
                    ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)).1 endPrev ≠ [] := by
                  intro hem
                  have hmem_p : ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)).1 ∈
                      cyclicNeighborsList G
                        ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)).1 endPrev := by
                    rw [mem_cyclicNeighborsList_iff]
                    refine ⟨hp', ?_⟩
                    have := (graphAdjIdx_iff_induced G hc' hp').mpr hadj'.symm
                    rwa [h2eq] at this
                  simp [hem] at hmem_p
                cases hcl : cyclicNeighborsList G
                    ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)).1 endPrev with
                | nil => exact absurd hcl hne_nil
                | cons y ys =>
                  have hyj : y = j := (graphNextCyclicNeighbor_eq_head hcl).symm.trans hnext_j
                  subst hyj
                  have hj_mem : j ∈ cyclicNeighborsList G
                      ((eulerStep G)^[2 * (cs.map childWeight).sum - 1] (i, j)).1 endPrev := by
                    rw [hcl]; simp
                  have hadj_ej := ((mem_cyclicNeighborsList_iff _ _ _ _).mp hj_mem).2
                  have hadj_ind := (graphAdjIdx_iff_induced G heEnd hj).mp hadj_ej
                  exact (mem_cyclicNeighborsList_iff _ _ _ _).mpr
                    ⟨heEnd, (graphAdjIdx_iff_induced G hj heEnd).mpr hadj_ind.symm⟩
              exact ((mem_cyclicNeighborsList_iff _ _ _ _).mp hlast).2
          simpa [vertOfFirstIdx_firstVertOf] using
            ((graphAdjIdx_iff_induced G hj heEnd).mp hadj_end).symm
    · intro w hw
      by_cases hwv : w = v
      · subst hwv
        refine ⟨0, by omega, ?_⟩
        simp [j]
      · -- `w` lies in `hT.sector u c` for some child `c ∈ cs`!
        let p := (hT.sigmaChildrenSectorEquiv u v).symm ⟨w, hw, hwv⟩
        have hc_mem : firstVertOf G p.1.1 ∈ cs := by
          rw [hch_iff]
          refine ⟨graphIsFirstVert_firstVertOf G p.1.1, ?_⟩
          rw [vertOfFirstIdx_firstVertOf]
          exact (hT.mem_children_iff).mp p.1.2
        have hw_in : w ∈ hT.sector u (vertOfFirstIdx G (graphIsFirstVert_firstVertOf G p.1.1)) := by
          rw [vertOfFirstIdx_firstVertOf]
          have hval : p.2.1 = w := hT.sigmaChildrenSectorEquiv_symm_snd_val u v ⟨w, hw, hwv⟩
          exact hval ▸ p.2.2
        obtain ⟨t, ht, hvt⟩ := hwalk_vis (firstVertOf G p.1.1) hc_mem
          (graphIsFirstVert_firstVertOf G p.1.1) w hw_in
        exact ⟨t, by omega, hvt⟩

/-! ### Part 4: Capped LogSpace Tree Primitives and Their Exact Tree Specifications -/

/-- Fuel-bounded Euler-tour reachability helper for `treeEdgeTourContains`. -/
@[expose]
def treeEdgeTourContains.go (G : Graph) (i j target : ℕ) : ℕ → ℕ × ℕ → Bool
  | fuel, e =>
    if e = (j, i) then false
    else if e.2 = target then true
    else match fuel with
      | 0 => false
      | fuel' + 1 => treeEdgeTourContains.go G i j target fuel' (eulerStep G e)

/-- Runs `eulerStep G` from `(i, j)` for up to `2 * G.vertices.length` steps until returning to
`(j, i)`, returning `true` iff `target` is visited as `.2` strictly before hitting `(j, i)`. -/
@[expose]
def treeEdgeTourContains (G : Graph) (i j target : ℕ) : Bool :=
  treeEdgeTourContains.go G i j target (2 * G.vertices.length) (i, j)

/-- Fuel-bounded Euler-tour step counter helper for `treeEdgeTourLen`. -/
@[expose]
def treeEdgeTourLen.go (G : Graph) (i j : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ
  | fuel, acc, e =>
    if e = (j, i) then acc
    else match fuel with
      | 0 => acc
      | fuel' + 1 => treeEdgeTourLen.go G i j fuel' (acc + 1) (eulerStep G e)

/-- Returns the number of `eulerStep G` steps from `(i, j)` to reach `(j, i)` (capped at
`2 * G.vertices.length`). -/
@[expose]
def treeEdgeTourLen (G : Graph) (i j : ℕ) : ℕ :=
  treeEdgeTourLen.go G i j (2 * G.vertices.length) 0 (i, j)

/-- Parent first-occurrence index of `v` in tree `(G, r)` (returns `r` when `v = r` or no neighbor's
edge tour contains `r`). -/
@[expose]
def treeParentIdx (G : Graph) (r v : ℕ) : ℕ :=
  if v = r then r
  else
    ((List.range G.vertices.length).find? fun p =>
      graphIsFirstVert G p && graphAdjIdx G v p && treeEdgeTourContains G v p r).getD r

/-- Whether `c` is a child of `v` in tree `(G, r)`. -/
@[expose]
def treeIsChildIdx (G : Graph) (r v c : ℕ) : Bool :=
  graphIsFirstVert G c && graphAdjIdx G v c &&
    (decide (v = r) || decide (c ≠ treeParentIdx G r v))

/-- Whether `w` lies in the subtree of `v` in tree `(G, r)`. -/
@[expose]
def treeIsInSubtreeIdx (G : Graph) (r v w : ℕ) : Bool :=
  if v = r then graphIsFirstVert G w
  else treeEdgeTourContains G (treeParentIdx G r v) v w

/-- Number of vertices in the subtree of `v` in tree `(G, r)`. -/
@[expose]
def treeSubtreeCardIdx (G : Graph) (r v : ℕ) : ℕ :=
  if v = r then (List.range G.vertices.length).countP (graphIsFirstVert G)
  else (treeEdgeTourLen G (treeParentIdx G r v) v + 1) / 2

/-- Next child of `v` after `c` in cyclic order (starting from `treeParentIdx G r v`, or from `r`
when `v = r`), returning `none` if `c` is the last child of `v`. -/
@[expose]
def treeNextChildIdx (G : Graph) (r v c : ℕ) : Option ℕ :=
  let nxt := graphNextCyclicNeighbor G c v
  if v = r then
    let first := graphNextCyclicNeighbor G r r
    if nxt = first then none else some nxt
  else
    let par := treeParentIdx G r v
    if nxt = par then none else some nxt

/-- Expansion of `treeEdgeTourContains.go G i j target fuel e`. -/
theorem treeEdgeTourContains_go_eq (G : Graph) (i j target fuel : ℕ) (e : ℕ × ℕ) :
    treeEdgeTourContains.go G i j target fuel e =
      if e = (j, i) then false
      else if e.2 = target then true
      else match fuel with
        | 0 => false
        | fuel' + 1 => treeEdgeTourContains.go G i j target fuel' (eulerStep G e) := by
  cases fuel <;> rfl

/-- Zero-fuel base case of `treeEdgeTourLen.go`. -/
theorem treeEdgeTourLen_go_zero (G : Graph) (i j acc : ℕ) (e : ℕ × ℕ) :
    treeEdgeTourLen.go G i j 0 acc e = acc := by
  unfold treeEdgeTourLen.go; split_ifs <;> rfl

/-- Successor step of `treeEdgeTourLen.go`. -/
theorem treeEdgeTourLen_go_succ (G : Graph) (i j fuel acc : ℕ) (e : ℕ × ℕ) :
    treeEdgeTourLen.go G i j (fuel + 1) acc e =
      if e = (j, i) then acc else treeEdgeTourLen.go G i j fuel (acc + 1) (eulerStep G e) := by
  rfl

/-- Expansion of `treeEdgeTourLen.go G i j fuel acc e`. -/
theorem treeEdgeTourLen_go_eq (G : Graph) (i j fuel acc : ℕ) (e : ℕ × ℕ) :
    treeEdgeTourLen.go G i j fuel acc e =
      if e = (j, i) then acc
      else match fuel with
        | 0 => acc
        | fuel' + 1 => treeEdgeTourLen.go G i j fuel' (acc + 1) (eulerStep G e) := by
  cases fuel <;> rfl

/-- Expansion of `treeParentIdx G r v`. -/
theorem treeParentIdx_eq (G : Graph) (r v : ℕ) :
    treeParentIdx G r v =
      if v = r then r
      else ((List.range G.vertices.length).find? fun p =>
        graphIsFirstVert G p && graphAdjIdx G v p && treeEdgeTourContains G v p r).getD r := by
  rfl

/-- Expansion of `treeIsChildIdx G r v c`. -/
theorem treeIsChildIdx_eq (G : Graph) (r v c : ℕ) :
    treeIsChildIdx G r v c =
      (graphIsFirstVert G c && graphAdjIdx G v c &&
        (decide (v = r) || decide (c ≠ treeParentIdx G r v))) := by
  rfl

/-- Expansion of `treeIsInSubtreeIdx G r v w`. -/
theorem treeIsInSubtreeIdx_eq (G : Graph) (r v w : ℕ) :
    treeIsInSubtreeIdx G r v w =
      if v = r then graphIsFirstVert G w
      else treeEdgeTourContains G (treeParentIdx G r v) v w := by
  rfl

/-- Expansion of `treeSubtreeCardIdx G r v`. -/
theorem treeSubtreeCardIdx_eq (G : Graph) (r v : ℕ) :
    treeSubtreeCardIdx G r v =
      if v = r then (List.range G.vertices.length).countP (graphIsFirstVert G)
      else (treeEdgeTourLen G (treeParentIdx G r v) v + 1) / 2 := by
  rfl

/-- Expansion of `treeNextChildIdx G r v c`. -/
theorem treeNextChildIdx_eq (G : Graph) (r v c : ℕ) :
    treeNextChildIdx G r v c =
      (let nxt := graphNextCyclicNeighbor G c v
       if v = r then
         let first := graphNextCyclicNeighbor G r r
         if nxt = first then none else some nxt
       else
         let par := treeParentIdx G r v
         if nxt = par then none else some nxt) := by
  rfl

/-- First child of `v` in cyclic order (or `none` if `v` is a leaf). -/
@[expose]
def treeFirstChildIdx (G : Graph) (r v : ℕ) : Option ℕ :=
  if v = r then
    let nxt := graphNextCyclicNeighbor G r r
    if graphIsFirstVert G nxt && graphAdjIdx G r nxt then some nxt else none
  else
    let par := treeParentIdx G r v
    let nxt := graphNextCyclicNeighbor G par v
    if nxt = par then none else some nxt

private theorem treeEdgeTourContains_go_spec (G : Graph) (i j target : ℕ) :
    ∀ fuel s0 e,
      (∀ t < s0, (eulerStep G)^[t] e ≠ (j, i)) →
      (eulerStep G)^[s0] e = (j, i) →
      s0 ≤ fuel →
      (treeEdgeTourContains.go G i j target fuel e = true ↔
        ∃ t < s0, ((eulerStep G)^[t] e).2 = target) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s0 e _ h0 hle
    obtain rfl : s0 = 0 := by omega
    simp only [Function.iterate_zero_apply] at h0
    subst h0
    simp [treeEdgeTourContains.go]
  | succ fuel ih =>
    intro s0 e hne h0 hle
    unfold treeEdgeTourContains.go
    cases s0 with
    | zero =>
      simp only [Function.iterate_zero_apply] at h0
      subst h0
      simp
    | succ s0 =>
      have hne0 : e ≠ (j, i) := hne 0 (Nat.zero_lt_succ _)
      simp only [hne0, ↓reduceIte]
      by_cases he : e.2 = target
      · simp only [he, ↓reduceIte, true_iff]
        exact ⟨0, Nat.zero_lt_succ _, he⟩
      · simp only [he, ↓reduceIte]
        have hstep_ne : ∀ t < s0, (eulerStep G)^[t] (eulerStep G e) ≠ (j, i) := fun t ht => by
          rw [← Function.iterate_succ_apply]; exact hne (t + 1) (Nat.succ_lt_succ ht)
        have hstep_0 : (eulerStep G)^[s0] (eulerStep G e) = (j, i) := by
          rw [← Function.iterate_succ_apply]; exact h0
        rw [ih s0 (eulerStep G e) hstep_ne hstep_0 (by omega)]
        constructor
        · rintro ⟨t, ht, hte⟩
          exact ⟨t + 1, Nat.succ_lt_succ ht, by rwa [Function.iterate_succ_apply]⟩
        · rintro ⟨t, ht, hte⟩
          cases t with
          | zero => exact absurd hte he
          | succ t => exact ⟨t, Nat.lt_of_succ_lt_succ ht, by rwa [← Function.iterate_succ_apply]⟩

private theorem treeEdgeTourLen_go_spec (G : Graph) (i j : ℕ) :
    ∀ fuel s0 acc e,
      (∀ t < s0, (eulerStep G)^[t] e ≠ (j, i)) →
      (eulerStep G)^[s0] e = (j, i) →
      s0 ≤ fuel →
      treeEdgeTourLen.go G i j fuel acc e = acc + s0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro s0 acc e _ h0 hle
    obtain rfl : s0 = 0 := by omega
    simp only [Function.iterate_zero_apply] at h0
    subst h0
    simp [treeEdgeTourLen.go]
  | succ fuel ih =>
    intro s0 acc e hne h0 hle
    unfold treeEdgeTourLen.go
    cases s0 with
    | zero =>
      simp only [Function.iterate_zero_apply] at h0
      subst h0; simp
    | succ s0 =>
      have hne0 : e ≠ (j, i) := hne 0 (Nat.zero_lt_succ _)
      simp only [hne0, ↓reduceIte]
      have hrec := ih s0 (acc + 1) (eulerStep G e)
        (fun t ht => by rw [← Function.iterate_succ_apply]; exact hne (t + 1) (Nat.succ_lt_succ ht))
        (by rw [← Function.iterate_succ_apply]; exact h0) (by omega)
      omega

private theorem subtreeCard_le_vertices_length {G : Graph} (hT : G.induced.IsTree)
    (u v : {x // x ∈ G.vertices}) :
    subtreeCard hT u v ≤ G.vertices.length := by
  have h1 : subtreeCard hT u v ≤ Nat.card {x // x ∈ G.vertices} := by
    rw [subtreeCard_eq_ncard]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _) |>.trans_eq
      (Set.ncard_univ _)
  rw [Graph.natCard_vertexSubtype] at h1
  exact h1.trans G.vertices.toFinset_card_le

private theorem eulerStep_ne_rev_before_ret {G : Graph} (hT : G.induced.IsTree)
    {u v : {x // x ∈ G.vertices}} (huv : G.induced.Adj u v) :
    ∀ t < 2 * subtreeCard hT u v - 1,
      (eulerStep G)^[t] (firstVertOf G u, firstVertOf G v) ≠
        (firstVertOf G v, firstVertOf G u) := by
  obtain ⟨_, hsteps, _⟩ := eulerStep_subtree_spec hT (subtreeCard hT u v) u v rfl huv
  intro t ht heq
  obtain ⟨hp, hc, hsec_c, _, _⟩ := hsteps t ht
  have he2 : ((eulerStep G)^[t] (firstVertOf G u, firstVertOf G v)).2 = firstVertOf G u :=
    congrArg Prod.snd heq
  have hu_eq : vertOfFirstIdx G hc = u := by
    apply firstVertOf_injective G
    rw [firstVertOf_vertOfFirstIdx G hc]
    exact he2
  rw [hu_eq] at hsec_c
  exact hT.notMem_sector_of_isChild ⟨huv, hT.isAncestor_root u v⟩ hsec_c

/-- Exact subtree membership characterization via `treeEdgeTourContains`. -/
theorem treeEdgeTourContains_spec {G : Graph} (hT : G.induced.IsTree)
    {u v : {x // x ∈ G.vertices}} (huv : G.induced.Adj u v) (target : ℕ) :
    treeEdgeTourContains G (firstVertOf G u) (firstVertOf G v) target = true ↔
      ∃ w ∈ hT.sector u v, target = firstVertOf G w := by
  obtain ⟨hret, hsteps, hvis⟩ := eulerStep_subtree_spec hT (subtreeCard hT u v) u v rfl huv
  have hle : 2 * subtreeCard hT u v - 1 ≤ 2 * G.vertices.length := by
    have := subtreeCard_le_vertices_length hT u v; omega
  rw [treeEdgeTourContains,
    treeEdgeTourContains_go_spec G _ _ target (2 * G.vertices.length)
      (2 * subtreeCard hT u v - 1) (firstVertOf G u, firstVertOf G v)
      (eulerStep_ne_rev_before_ret hT huv) hret hle]
  constructor
  · rintro ⟨t, ht, hte⟩
    obtain ⟨_, hc, hsec, _, _⟩ := hsteps t ht
    refine ⟨vertOfFirstIdx G hc, hsec, ?_⟩
    rw [firstVertOf_vertOfFirstIdx G hc, hte]
  · rintro ⟨w, hw, rfl⟩
    exact hvis w hw

/-- Exact subtree cardinality via `treeEdgeTourLen`. -/
theorem treeEdgeTourLen_spec {G : Graph} (hT : G.induced.IsTree)
    {u v : {x // x ∈ G.vertices}} (huv : G.induced.Adj u v) :
    treeEdgeTourLen G (firstVertOf G u) (firstVertOf G v) = 2 * subtreeCard hT u v - 1 := by
  obtain ⟨hret, _, _⟩ := eulerStep_subtree_spec hT (subtreeCard hT u v) u v rfl huv
  have hle : 2 * subtreeCard hT u v - 1 ≤ 2 * G.vertices.length := by
    have := subtreeCard_le_vertices_length hT u v; omega
  rw [treeEdgeTourLen,
    treeEdgeTourLen_go_spec G _ _ (2 * G.vertices.length) (2 * subtreeCard hT u v - 1) 0
      (firstVertOf G u, firstVertOf G v) (eulerStep_ne_rev_before_ret hT huv) hret hle,
    Nat.zero_add]

/-- Exact parent characterization on finite trees: for `v ≠ r`, `treeParentIdx G r v` equals
`firstVertOf G (hT.treeParent r v)`. -/
theorem treeParentIdx_spec {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) (hne : v ≠ r) :
    treeParentIdx G (firstVertOf G r) (firstVertOf G v) =
      firstVertOf G (hT.treeParent r v) := by
  have hne_idx : firstVertOf G v ≠ firstVertOf G r := fun h => hne (firstVertOf_injective G h)
  unfold treeParentIdx
  simp only [hne_idx, ↓reduceIte]
  set p := hT.treeParent r v
  have hch : hT.IsChild r p v := hT.isChild_treeParent hne
  have hvp_adj : G.induced.Adj v p := hch.adj.symm
  have hr_in_sec : r ∈ hT.sector v p := by
    -- In `(T, v)`, `p` is the first step on the unique path from `v` to `r`!
    rw [SimpleGraph.IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]
    have hdist_r : G.induced.dist r v = G.induced.dist r p + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp hch).2
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hvp_adj,
      SimpleGraph.dist_comm (u := v) (v := r), SimpleGraph.dist_comm (u := p) (v := r)]
    omega
  have hp_pred : ∀ q < G.vertices.length,
      (graphIsFirstVert G q && graphAdjIdx G (firstVertOf G v) q &&
        treeEdgeTourContains G (firstVertOf G v) q (firstVertOf G r)) = true ↔
      q = firstVertOf G p := by
    intro q hq
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hqf, hadj⟩, hcont⟩
      set w := vertOfFirstIdx G hqf
      have hvw : G.induced.Adj v w := by
        simpa [vertOfFirstIdx_firstVertOf] using
          (graphAdjIdx_iff_induced G (graphIsFirstVert_firstVertOf G v) hqf).mp hadj
      have hcont' : treeEdgeTourContains G (firstVertOf G v) (firstVertOf G w)
          (firstVertOf G r) = true := by
        rwa [firstVertOf_vertOfFirstIdx G hqf]
      obtain ⟨r', hr'sec, hr'eq⟩ := (treeEdgeTourContains_spec hT hvw _).mp hcont'
      have hr' : r' = r := firstVertOf_injective G hr'eq.symm
      subst hr'
      -- Both `p` and `w` are neighbors of `v` with `r ∈ sector v p ∩ sector v w`, so `w = p`!
      have hw_eq_p : w = p := by
        by_contra hwp
        have hdisj := hT.disjoint_sector_of_isChild_ne
          (⟨hvw, hT.isAncestor_root v w⟩ : hT.IsChild v v w)
          (⟨hvp_adj, hT.isAncestor_root v p⟩ : hT.IsChild v v p) hwp
        exact Set.disjoint_left.mp hdisj hr'sec hr_in_sec
      rw [← firstVertOf_vertOfFirstIdx G hqf]
      exact congrArg (firstVertOf G) hw_eq_p
    · rintro rfl
      refine ⟨⟨graphIsFirstVert_firstVertOf G p, (graphAdjIdx_firstVertOf G v p).mpr hvp_adj⟩, ?_⟩
      exact (treeEdgeTourContains_spec hT hvp_adj _).mpr ⟨r, hr_in_sec, rfl⟩
  have hfind : ((List.range G.vertices.length).find? fun q =>
      graphIsFirstVert G q && graphAdjIdx G (firstVertOf G v) q &&
        treeEdgeTourContains G (firstVertOf G v) q (firstVertOf G r)) =
      some (firstVertOf G p) := by
    refine List.find?_eq_some_iff_getElem.mpr ⟨(hp_pred _ (firstVertOf_lt G p)).mpr rfl,
      firstVertOf G p, by simp [firstVertOf_lt G p], by simp, fun k hk => ?_⟩
    have hk_lt : k < G.vertices.length := lt_trans hk (firstVertOf_lt G p)
    simp only [List.getElem_range]
    cases hval : (graphIsFirstVert G k && graphAdjIdx G (firstVertOf G v) k &&
        treeEdgeTourContains G (firstVertOf G v) k (firstVertOf G r)) with
    | false => rfl
    | true =>
      have hkeq := (hp_pred k hk_lt).mp hval
      omega
  simp [hfind]

/-- Exact child relation characterization on finite trees. -/
theorem treeIsChildIdx_spec {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) (c : ℕ) :
    treeIsChildIdx G (firstVertOf G r) (firstVertOf G v) c = true ↔
      ∃ (hc : graphIsFirstVert G c = true), hT.IsChild r v (vertOfFirstIdx G hc) := by
  unfold treeIsChildIdx
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hc, hadj⟩, hvr | hne⟩
    · refine ⟨hc, ?_⟩
      have hv : v = r := firstVertOf_injective G hvr
      subst hv
      have hadj' : G.induced.Adj v (vertOfFirstIdx G hc) := by
        simpa [vertOfFirstIdx_firstVertOf] using
          (graphAdjIdx_iff_induced G (graphIsFirstVert_firstVertOf G v) hc).mp hadj
      exact ⟨hadj', hT.isAncestor_root v _⟩
    · refine ⟨hc, ?_⟩
      have hadj' : G.induced.Adj v (vertOfFirstIdx G hc) := by
        simpa [vertOfFirstIdx_firstVertOf] using
          (graphAdjIdx_iff_induced G (graphIsFirstVert_firstVertOf G v) hc).mp hadj
      by_cases hv : v = r
      · subst hv; exact ⟨hadj', hT.isAncestor_root v _⟩
      · rw [treeParentIdx_spec hT r v hv] at hne
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj' with hch | hpar
        · exact hch
        · have hpeq : vertOfFirstIdx G hc = hT.treeParent r v :=
            hpar.unique_parent (hT.isChild_treeParent hv)
          exfalso
          exact hne (by rw [← firstVertOf_vertOfFirstIdx G hc, hpeq])
  · rintro ⟨hc, hch⟩
    have hadj : graphAdjIdx G (firstVertOf G v) c = true := by
      rw [graphAdjIdx_iff_induced G (graphIsFirstVert_firstVertOf G v) hc,
        vertOfFirstIdx_firstVertOf]
      exact hch.adj
    refine ⟨⟨hc, hadj⟩, ?_⟩
    by_cases hv : v = r
    · exact Or.inl (congrArg (firstVertOf G) hv)
    · right
      rw [treeParentIdx_spec hT r v hv]
      intro heq
      have hweq : vertOfFirstIdx G hc = hT.treeParent r v := by
        apply firstVertOf_injective G
        rwa [firstVertOf_vertOfFirstIdx G hc]
      have hpar := hT.isChild_treeParent hv
      rw [← hweq] at hpar
      exact hT.notMem_sector_of_isChild hch hpar.isAncestor

/-- Exact subtree membership characterization on finite trees. -/
theorem treeIsInSubtreeIdx_spec {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) (w : ℕ) :
    treeIsInSubtreeIdx G (firstVertOf G r) (firstVertOf G v) w = true ↔
      ∃ (hw : graphIsFirstVert G w = true), vertOfFirstIdx G hw ∈ hT.sector r v := by
  unfold treeIsInSubtreeIdx
  by_cases hvr : v = r
  · subst hvr
    simp only [↓reduceIte]
    exact ⟨fun hw => ⟨hw, hT.isAncestor_root v _⟩, fun ⟨hw, _⟩ => hw⟩
  · have hne : firstVertOf G v ≠ firstVertOf G r := fun h => hvr (firstVertOf_injective G h)
    simp only [hne, ↓reduceIte, treeParentIdx_spec hT r v hvr]
    have hch := hT.isChild_treeParent hvr
    rw [treeEdgeTourContains_spec hT hch.adj, sector_eq_of_isChild hT hch]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨graphIsFirstVert_firstVertOf G u, by simpa [vertOfFirstIdx_firstVertOf] using hu⟩
    · rintro ⟨hw, hsec⟩
      exact ⟨vertOfFirstIdx G hw, hsec, (firstVertOf_vertOfFirstIdx G hw).symm⟩

/-- Exact subtree cardinality characterization on finite trees. -/
theorem treeSubtreeCardIdx_spec {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) :
    treeSubtreeCardIdx G (firstVertOf G r) (firstVertOf G v) = subtreeCard hT r v := by
  unfold treeSubtreeCardIdx
  by_cases hvr : v = r
  · subst hvr
    simp only [↓reduceIte]
    have hsc : subtreeCard hT v v = G.vertices.toFinset.card := by
      rw [subtreeCard_root, Graph.natCard_vertexSubtype]
    rw [hsc]
    -- Count of `i < G.vertices.length` with `graphIsFirstVert G i = true` equals `toFinset.card`!
    rw [List.countP_eq_length_filter]
    have hnodup : ((List.range G.vertices.length).filter (graphIsFirstVert G)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun i hi => G.vertices[i]'((graphIsFirstVert_eq_true_iff G i).mp
        (List.mem_filter.mp (List.mem_toFinset.mp hi)).2).1)
      (fun i hi => List.mem_toFinset.mpr (List.getElem_mem _))
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hi₁)).2
        have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hi₂)).2
        have hv : vertOfFirstIdx G h1 = vertOfFirstIdx G h2 := Subtype.ext heq
        have := congrArg (firstVertOf G) hv
        rwa [firstVertOf_vertOfFirstIdx G h1, firstVertOf_vertOfFirstIdx G h2] at this)
      (fun x hx => by
        have hx' : x ∈ G.vertices := List.mem_toFinset.mp hx
        refine ⟨firstVertOf G ⟨x, hx'⟩, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr (firstVertOf_lt G ⟨x, hx'⟩),
            graphIsFirstVert_firstVertOf G ⟨x, hx'⟩⟩), ?_⟩
        exact getElem_firstVertOf G ⟨x, hx'⟩)
  · have hne : firstVertOf G v ≠ firstVertOf G r := fun h => hvr (firstVertOf_injective G h)
    simp only [hne, ↓reduceIte, treeParentIdx_spec hT r v hvr]
    have hch := hT.isChild_treeParent hvr
    rw [treeEdgeTourLen_spec hT hch.adj]
    have hsc_eq : subtreeCard hT (hT.treeParent r v) v = subtreeCard hT r v := by
      rw [subtreeCard_eq_ncard, subtreeCard_eq_ncard, sector_eq_of_isChild hT hch]
    have hpos := subtreeCard_pos hT r v
    omega

end Papers.arxiv_2408_10338
