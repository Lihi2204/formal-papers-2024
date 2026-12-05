module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Tight Approximation Bounds
   on a Simple Algorithm for Minimum Average Search Time in Trees", arXiv:2402.05560,
   https://arxiv.org/abs/2402.05560. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05560.Defs
public import Cslib.Algorithms.Lean.TimeM

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import CslibFrontier.Foundations.Data.Nat.Clog
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.OrderDual
import Mathlib.Tactic.Linarith

/-!
# Sized Rooted Subtrees, Centroid Re-Rooting, and Bucket Sorting

This module defines the `SizedTree` representation and verifies Steps 1 and 2 of the $O(n \log n)$
balanced-cut algorithm from Section 2.1 of `arXiv:2402.05560` (`thm:runtime`, `main.tex:153-178`):
linear-time DFS rooting and subtree sizing (`rootSizedTreeM`), linear-time zipper re-rooting at a
centroid (`walkCentroidM`), and linear-time bucket sorting of the centroid's incident subtrees via
`Cslib.Algorithms.Lean.TimeM.mergeSort` on the $O(\sqrt{m})$ distinct subtree sizes
(`sortChildrenBucketM`).

## Main definitions

* `Papers.arxiv_2402_05560.IsTreeAdjList`: valid duplicate-free adjacency-list representation
  of a graph `G`.
* `Papers.arxiv_2402_05560.SizedTree`: rooted subtree representation caching exact subtree sizes.
* `Papers.arxiv_2402_05560.IsValidSizedTree`: structural invariant linking a `SizedTree` to a
  connected induced subtree `G[S]`.
* `Papers.arxiv_2402_05560.rootSizedTreeM`, `walkCentroidM`, `sortChildrenBucketM`: instrumented
  `TimeM ℕ` subroutines for rooting, centroid re-rooting, and bucket sorting.

## Main results

* `Papers.arxiv_2402_05560.rootSizedTreeM_spec`: validity and `≤ 3 * S.ncard - 1` tick bound.
* `Papers.arxiv_2402_05560.walkCentroidM_spec`: centroid validity and `≤ 3 * cur.size` tick bound.
* `Papers.arxiv_2402_05560.sortChildrenBucketM_spec`: decreasing-size sorting and `≤ 6 * m`
  tick bound via the triangular-number bound on distinct subtree sizes.
* `Papers.arxiv_2402_05560.isBalancedEdgeOn_of_centroid_max_child`: induced-subtree balance
  criterion from a centroid and largest incident component.
-/

public section

namespace Papers.arxiv_2402_05560

open SimpleGraph Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

section Definitions

variable {V : Type*}

/-- Valid adjacency-list representation `adj : V → List V` of a graph `G`: every list `adj u` is
duplicate-free and contains precisely the neighbors of `u` in `G`. -/
structure IsTreeAdjList (G : SimpleGraph V) (adj : V → List V) : Prop where
  /-- Each vertex's adjacency list has no duplicate entries. -/
  nodup : ∀ u, (adj u).Nodup
  /-- Membership in `adj u` matches adjacency in `G`. -/
  mem_iff : ∀ u v, v ∈ adj u ↔ G.Adj u v

/-- A rooted tree storing a vertex `root`, its list of child subtrees `children`, and its cached
vertex count `size`. -/
inductive SizedTree (V : Type*) where
  | mk (root : V) (children : List (SizedTree V)) (size : ℕ) : SizedTree V

/-- The root vertex of a `SizedTree`. -/
def SizedTree.root : SizedTree V → V
  | .mk r _ _ => r

/-- The list of child subtrees of a `SizedTree`. -/
def SizedTree.children : SizedTree V → List (SizedTree V)
  | .mk _ cs _ => cs

/-- The cached subtree vertex count of a `SizedTree`. -/
def SizedTree.size : SizedTree V → ℕ
  | .mk _ _ sz => sz

@[simp] theorem SizedTree.root_mk (r : V) (cs : List (SizedTree V)) (sz : ℕ) :
    (SizedTree.mk r cs sz).root = r := by
  simp [SizedTree.root]

@[simp] theorem SizedTree.children_mk (r : V) (cs : List (SizedTree V)) (sz : ℕ) :
    (SizedTree.mk r cs sz).children = cs := by
  simp [SizedTree.children]

@[simp] theorem SizedTree.size_mk (r : V) (cs : List (SizedTree V)) (sz : ℕ) :
    (SizedTree.mk r cs sz).size = sz := by
  simp [SizedTree.size]

/-- Helper to prepend an optional parent subtree onto a child list. -/
def allChildren (up : Option (SizedTree V)) (cs : List (SizedTree V)) :
    List (SizedTree V) :=
  match up with
  | none => cs
  | some p => p :: cs

/-- Helper loop over an adjacency list for `rootSizedTreeM`. -/
def rootChildrenM [DecidableEq V] (parent : Option V)
    (recCall : V → TimeM ℕ (SizedTree V)) :
    List V → TimeM ℕ (List (SizedTree V) × ℕ)
  | [] => return ([], 0)
  | v :: vs => do
      TimeM.tick 1
      let (cs, s) ← rootChildrenM parent recCall vs
      if parent = some v then
        return (cs, s)
      else
        let ch ← recCall v
        return (ch :: cs, ch.size + s)

/-- Rooting and bottom-up subtree-size DFS from an arbitrary root vertex (`main.tex:169`).
Each vertex visit and adjacency-list edge traversal is charged `1` tick. -/
def rootSizedTreeM [DecidableEq V] (adj : V → List V) :
    ℕ → Option V → V → TimeM ℕ (SizedTree V)
  | 0, _, u => do
      TimeM.tick 1
      return .mk u [] 1
  | fuel + 1, parent, u => do
      TimeM.tick 1
      let (cs, s) ← rootChildrenM parent (rootSizedTreeM adj fuel (some u)) (adj u)
      return .mk u cs (s + 1)

/-- Linear scan for the first child subtree `ch` with `2 * ch.size > m`, returning `some (ch, rest)`
where `rest` contains all other children in order, or `none` if all children have size `≤ m / 2`. -/
def findHeavyM (m : ℕ) :
    List (SizedTree V) → TimeM ℕ (Option (SizedTree V × List (SizedTree V)))
  | [] => do
      TimeM.tick 1
      return none
  | ch :: rest => do
      TimeM.tick 1
      if 2 * ch.size > m then
        return some (ch, rest)
      else
        let res ← findHeavyM m rest
        match res with
        | none => return none
        | some (h, r') => return some (h, ch :: r')

/-- Step 1 (`main.tex:156,169`): zipper walk from the current root down to a centroid `c` of the
`m`-vertex tree, flipping traversed edges so every child of the returned tree has size `≤ m / 2`. -/
def walkCentroidM (m : ℕ) :
    ℕ → Option (SizedTree V) → SizedTree V → TimeM ℕ (SizedTree V)
  | 0, up, cur => do
      TimeM.tick 1
      return .mk cur.root (allChildren up cur.children) m
  | fuel + 1, up, cur => do
      TimeM.tick 1
      let res ← findHeavyM m cur.children
      match res with
      | none => return .mk cur.root (allChildren up cur.children) m
      | some (h, rest) =>
          let newUp := SizedTree.mk cur.root (allChildren up rest) (m - h.size)
          walkCentroidM m fuel (some newUp) h

/-- Push each child subtree `ch` onto bucket stack `A[ch.size]`, recording newly nonempty sizes in
the duplicate-free list `B` (`main.tex:174-175`). -/
def pushBucketsM :
    List (SizedTree V) → Array (List (SizedTree V)) → List ℕ →
      TimeM ℕ (Array (List (SizedTree V)) × List ℕ)
  | [], A, B => return (A, B)
  | ch :: rest, A, B => do
      TimeM.tick 1
      let j := ch.size
      let old := A.getD j []
      let A' := A.setIfInBounds j (ch :: old)
      let B' := if old.isEmpty then j :: B else B
      pushBucketsM rest A' B'

/-- Pop all buckets indexed by `js` from `A` in order (`main.tex:176`), charging `1` tick per
bucket and `1` tick per extracted child. -/
def popBucketsM (A : Array (List (SizedTree V))) :
    List ℕ → TimeM ℕ (List (SizedTree V))
  | [] => return []
  | j :: js => do
      TimeM.tick 1
      let bucket := A.getD j []
      TimeM.tick bucket.length
      let rest ← popBucketsM A js
      return bucket ++ rest

/-- Step 2 (`main.tex:157,171-177`): sort the centroid's incident subtrees in decreasing order of
size in `O(m)` time via an array `A` of size `⌊m / 2⌋ + 1` and `TimeM.mergeSort` on the
`O(√m)` distinct nonempty sizes `B`. -/
def sortChildrenBucketM (m : ℕ) (cs : List (SizedTree V)) :
    TimeM ℕ (List (SizedTree V)) := do
  let bound := m / 2
  TimeM.tick (bound + 1)
  let A0 : Array (List (SizedTree V)) := Array.replicate (bound + 1) []
  let (A, B) ← pushBucketsM cs A0 []
  let ms := TimeM.mergeSort (B.map OrderDual.toDual)
  TimeM.tick ms.time
  let sortedKeys := ms.ret.map OrderDual.ofDual
  popBucketsM A sortedKeys

end Definitions

section TreeAndInvariantHelpers

variable {V : Type*}

/-- Every singleton induced subgraph is connected. -/
private lemma connected_induce_singleton_local (G : SimpleGraph V) (r : V) :
    (G.induce ({r} : Set V)).Connected :=
  have : Nonempty ({r} : Set V) := ⟨⟨r, rfl⟩⟩
  SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    rw [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb
    exact Reachable.refl _

/-- In a tree, distinct neighbors `y₁ ≠ y₂` of `r` satisfy `compSide G y₁ r ⊆ compSide G r y₂`. -/
private lemma compSide_subset_compSide_of_adj_ne {G : SimpleGraph V} (hG : G.IsTree)
    {r y₁ y₂ : V} (h1 : G.Adj r y₁) (h2 : G.Adj r y₂) (hne : y₁ ≠ y₂) :
    compSide G y₁ r ⊆ compSide G r y₂ := by
  have hy₁_in : y₁ ∈ compSide G r y₂ :=
    mem_compSide_of_adj mem_compSide_self h1 (by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact hne h
      · exact h1.ne h.symm)
  have hr_not : r ∉ compSide G y₁ r := not_mem_compSide_other hG h1.symm
  rcases subset_compSide_of_not_both_mem hG (connected_induce_compSide hG) h2
      (fun h ↦ hr_not h.1) with hsub | hsub
  · exact hsub
  · exfalso
    exact Set.disjoint_left.mp (disjoint_compSide hG h2) hy₁_in (hsub mem_compSide_self)

/-- In a tree, distinct neighbors `y₁ ≠ y₂` of `r` have disjoint `compSide` components away
from `r`. -/
private lemma disjoint_compSide_of_adj_ne {G : SimpleGraph V} (hG : G.IsTree)
    {r y₁ y₂ : V} (h1 : G.Adj r y₁) (h2 : G.Adj r y₂) (hne : y₁ ≠ y₂) :
    Disjoint (compSide G y₁ r) (compSide G y₂ r) :=
  (disjoint_compSide hG h2).mono_left (compSide_subset_compSide_of_adj_ne hG h1 h2 hne)

/-- If `x ∈ S` and `x ≠ r` in a connected induced subtree `G[S]`, then there is a neighbor `y ∈ S`
of `r` such that `x ∈ compSide G y r`. -/
private lemma exists_adj_mem_inter_compSide {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) {r x : V} (hr : r ∈ S) (hx : x ∈ S) (hxr : x ≠ r) :
    ∃ y ∈ S, G.Adj r y ∧ x ∈ compSide G y r := by
  classical
  obtain ⟨p, hp⟩ := hS.exists_isPath ⟨r, hr⟩ ⟨x, hx⟩
  cases p with
  | nil => exact False.elim (hxr rfl)
  | @cons _ y _ hstep tail =>
    have hry : G.Adj r y.1 := hstep
    refine ⟨y.1, y.2, hry, ?_⟩
    have hnot : s(r, y.1) ∉ (tail.map (Embedding.induce S).toHom).edges := by
      intro hmem
      have hmem' : s(⟨r, hr⟩, y) ∈ tail.edges := by
        rw [Walk.edges_map] at hmem
        rcases List.mem_map.mp hmem with ⟨e, he, hEq⟩
        induction e with
        | h a b =>
          simp only [Sym2.map_mk] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hEq' : s(a, b) = s(⟨r, hr⟩, y) :=
              Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (by simpa using h1),
                Subtype.ext (by simpa using h2)⟩)
            exact hEq' ▸ he
          · have hEq' : s(a, b) = s(⟨r, hr⟩, y) :=
              Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (by simpa using h1),
                Subtype.ext (by simpa using h2)⟩)
            exact hEq' ▸ he
      have hr_in : (⟨r, hr⟩ : S) ∈ tail.support :=
        Walk.fst_mem_support_of_mem_edges tail hmem'
      have hnodup := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1 hr_in
    rw [mem_compSide_iff, Sym2.eq_swap, reachable_deleteEdges_iff_exists_walk]
    exact ⟨tail.map (Embedding.induce S).toHom, hnot⟩

/-- Direct `S`-induced consequence of Claims 1 & 2: if `c` is a centroid of `G[S]` (every
component of `G[S] \ {c}` has size `≤ |S| / 2`) and `y₀ ∈ S` is a neighbor of `c` maximizing
`|(S ∩ compSide G y c)|`, then `s(c, y₀)` is an unweighted balanced edge of `G[S]`. -/
theorem isBalancedEdgeOn_of_centroid_max_child [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {S : Set V} (hconn : (G.induce S).Connected) {c y₀ : V}
    (hc : c ∈ S) (hy₀ : y₀ ∈ S) (hcy₀ : G.Adj c y₀)
    (hmax : ∀ y ∈ S, G.Adj c y → (S ∩ compSide G y c).ncard ≤ (S ∩ compSide G y₀ c).ncard)
    (hcent : 2 * (S ∩ compSide G y₀ c).ncard ≤ S.ncard) :
    IsBalancedEdgeOn G (fun _ ↦ (1 : ℝ)) S s(c, y₀) := by
  refine isBalancedEdgeOn_iff.mpr ⟨isEdgeIn_mk_iff.mpr ⟨hc, hy₀, hcy₀⟩, fun e he ↦ ?_⟩
  obtain ⟨a, b, rfl, ha, hb, hab⟩ := isEdgeIn_iff.mp he
  rw [edgeMaxWeight_mk, edgeMaxWeight_mk]
  simp only [setWeight_ones]
  have hsum_cy₀ : (S ∩ compSide G c y₀).ncard + (S ∩ compSide G y₀ c).ncard = S.ncard := by
    have h1 := setWeight_inter_compSide_add hG (fun _ : V ↦ (1 : ℝ)) S hcy₀
    simp only [setWeight_ones] at h1
    exact_mod_cast h1
  have hsum_ab : (S ∩ compSide G a b).ncard + (S ∩ compSide G b a).ncard = S.ncard := by
    have h1 := setWeight_inter_compSide_add hG (fun _ : V ↦ (1 : ℝ)) S hab
    simp only [setWeight_ones] at h1
    exact_mod_cast h1
  have hside_bound : ∀ (p q : V), p ∈ S → q ∈ S → G.Adj p q → c ∈ compSide G p q →
      (S ∩ compSide G q p).ncard ≤ (S ∩ compSide G y₀ c).ncard := by
    intro p q hp hq hpq hcp
    by_cases hpc : p = c
    · subst hpc
      exact hmax q hq hpq
    · obtain ⟨y, hyS, hcy, hpy⟩ := exists_adj_mem_inter_compSide hconn hc hp hpc
      have hqy : q ∈ compSide G y c :=
        mem_compSide_of_adj hpy hpq (by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact not_mem_compSide_other hG hpq (h2 ▸ hcp)
          · exact hpc h1)
      have hsub : compSide G q p ⊆ compSide G y c := by
        have hc_not : c ∉ compSide G q p :=
          fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hpq) hcp h
        rcases subset_compSide_of_not_both_mem hG (connected_induce_compSide hG) hcy
            (fun h ↦ hc_not h.1) with h1 | h1
        · exfalso
          exact Set.disjoint_left.mp (disjoint_compSide hG hcy) (h1 mem_compSide_self) hqy
        · exact h1
      have hle : (S ∩ compSide G q p).ncard ≤ (S ∩ compSide G y c).ncard :=
        Set.ncard_le_ncard (Set.inter_subset_inter_right S hsub) (Set.toFinite _)
      exact hle.trans (hmax y hyS hcy)
  have hmax_cy₀ : max ((S ∩ compSide G c y₀).ncard : ℝ) ((S ∩ compSide G y₀ c).ncard : ℝ) =
      ((S ∩ compSide G c y₀).ncard : ℝ) := by
    apply max_eq_left
    exact_mod_cast (by omega : (S ∩ compSide G y₀ c).ncard ≤ (S ∩ compSide G c y₀).ncard)
  rw [hmax_cy₀]
  rcases mem_compSide_or_swap hG hab c with hca | hcb
  · have hle := hside_bound a b ha hb hab hca
    have hge : (S ∩ compSide G c y₀).ncard ≤ (S ∩ compSide G a b).ncard := by omega
    exact le_trans (by exact_mod_cast hge) (le_max_left _ _)
  · have hle := hside_bound b a hb ha hab.symm hcb
    have hge : (S ∩ compSide G c y₀).ncard ≤ (S ∩ compSide G b a).ncard := by omega
    exact le_trans (by exact_mod_cast hge) (le_max_right _ _)

/-- Structural validity invariant for `SizedTree`: `t` represents the connected induced subtree
`G[S]` with exact cached subtree sizes at every node. -/
inductive IsValidSizedTree (G : SimpleGraph V) : Set V → SizedTree V → Prop where
  | mk {S : Set V} {r : V} {cs : List (SizedTree V)} {sz : ℕ}
      (hr : r ∈ S)
      (hconn : (G.induce S).Connected)
      (hnodup : (cs.map SizedTree.root).Nodup)
      (hneigh : ∀ y, y ∈ cs.map SizedTree.root ↔ y ∈ S ∧ G.Adj r y)
      (hchildren : ∀ c ∈ cs, IsValidSizedTree G (S ∩ compSide G c.root r) c)
      (hsize : sz = S.ncard) :
      IsValidSizedTree G S (.mk r cs sz)

theorem IsValidSizedTree.root_mem {G : SimpleGraph V} {S : Set V} {t : SizedTree V}
    (ht : IsValidSizedTree G S t) : t.root ∈ S := by
  cases ht with | mk hr _ _ _ _ _ => simpa using hr

theorem IsValidSizedTree.connected {G : SimpleGraph V} {S : Set V} {t : SizedTree V}
    (ht : IsValidSizedTree G S t) : (G.induce S).Connected := by
  cases ht with | mk _ hconn _ _ _ _ => exact hconn

theorem IsValidSizedTree.size_eq {G : SimpleGraph V} {S : Set V} {t : SizedTree V}
    (ht : IsValidSizedTree G S t) : t.size = S.ncard := by
  cases ht with | mk _ _ _ _ _ hsize => simpa using hsize

theorem IsValidSizedTree.size_pos [Finite V] {G : SimpleGraph V} {S : Set V}
    {t : SizedTree V} (ht : IsValidSizedTree G S t) : 1 ≤ t.size := by
  rw [ht.size_eq]
  exact Nat.succ_le_of_lt (Set.ncard_pos (Set.toFinite S) |>.mpr ⟨t.root, ht.root_mem⟩)

theorem IsValidSizedTree.children_nodup {G : SimpleGraph V} {S : Set V} {t : SizedTree V}
    (ht : IsValidSizedTree G S t) : (t.children.map SizedTree.root).Nodup := by
  cases ht with | mk _ _ hnodup _ _ _ => simpa using hnodup

theorem IsValidSizedTree.children_mem_iff {G : SimpleGraph V} {S : Set V} {t : SizedTree V}
    (ht : IsValidSizedTree G S t) (y : V) :
    y ∈ t.children.map SizedTree.root ↔ y ∈ S ∧ G.Adj t.root y := by
  cases ht with | mk _ _ _ hneigh _ _ => simpa using hneigh y

theorem IsValidSizedTree.children_valid {G : SimpleGraph V} {S : Set V} {t : SizedTree V}
    (ht : IsValidSizedTree G S t) {c : SizedTree V} (hc : c ∈ t.children) :
    IsValidSizedTree G (S ∩ compSide G c.root t.root) c := by
  cases ht with | mk _ _ _ _ hchildren _ => simpa using hchildren c (by simpa using hc)

/-- The vertex set induced by root `r` together with a list `sub` of child subtrees. -/
def subSet (G : SimpleGraph V) (S : Set V) (r : V) (sub : List (SizedTree V)) : Set V :=
  {r} ∪ ⋃ c ∈ sub, (S ∩ compSide G c.root r)

theorem subSet_nil (G : SimpleGraph V) (S : Set V) (r : V) :
    subSet G S r [] = {r} := by
  simp [subSet]

theorem subSet_cons (G : SimpleGraph V) (S : Set V) (r : V)
    (c : SizedTree V) (sub : List (SizedTree V)) :
    subSet G S r (c :: sub) = (S ∩ compSide G c.root r) ∪ subSet G S r sub := by
  ext x
  simp only [subSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, List.mem_cons]
  constructor
  · rintro (rfl | ⟨i, rfl | hi, hx⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hx
    · exact Or.inr (Or.inr ⟨i, hi, hx⟩)
  · rintro (hx | rfl | ⟨i, hi, hx⟩)
    · exact Or.inr ⟨c, Or.inl rfl, hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, Or.inr hi, hx⟩

theorem subSet_subset (G : SimpleGraph V) {S : Set V} {r : V} (hr : r ∈ S)
    (sub : List (SizedTree V)) : subSet G S r sub ⊆ S := by
  intro x hx
  simp only [subSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at hx
  rcases hx with rfl | ⟨c, _, hxS, _⟩
  · exact hr
  · exact hxS

theorem disjoint_compSide_subSet {G : SimpleGraph V} (hG : G.IsTree) {S : Set V} {r : V}
    {c : SizedTree V} {sub : List (SizedTree V)}
    (hc_adj : G.Adj r c.root) (hsub_adj : ∀ c' ∈ sub, G.Adj r c'.root)
    (hnot : c.root ∉ sub.map SizedTree.root) :
    Disjoint (S ∩ compSide G c.root r) (subSet G S r sub) := by
  rw [Set.disjoint_left]
  intro x hxc hxsub
  simp only [subSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at hxsub
  rcases hxsub with rfl | ⟨c', hc', _, hxc'⟩
  · exact not_mem_compSide_other hG hc_adj.symm hxc.2
  · have hne : c.root ≠ c'.root := fun h ↦ hnot (List.mem_map.mpr ⟨c', hc', h.symm⟩)
    exact Set.disjoint_left.mp
      (disjoint_compSide_of_adj_ne hG hc_adj (hsub_adj c' hc') hne) hxc.2 hxc'

theorem ncard_subSet [Finite V] {G : SimpleGraph V} (hG : G.IsTree) {S : Set V} {r : V}
    {sub : List (SizedTree V)}
    (hnodup : (sub.map SizedTree.root).Nodup)
    (hadj : ∀ c ∈ sub, G.Adj r c.root)
    (hvalid : ∀ c ∈ sub, IsValidSizedTree G (S ∩ compSide G c.root r) c) :
    (subSet G S r sub).ncard = 1 + (sub.map SizedTree.size).sum := by
  induction sub with
  | nil => simp [subSet_nil]
  | cons c rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hdisj := disjoint_compSide_subSet hG (S := S) (hadj c (by simp))
      (fun c' hc' ↦ hadj c' (by simp [hc'])) hnodup.1
    rw [subSet_cons, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ← (hvalid c (by simp)).size_eq,
      ih hnodup.2 (fun c' hc' ↦ hadj c' (by simp [hc']))
        (fun c' hc' ↦ hvalid c' (by simp [hc']))]
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma connected_subSet {G : SimpleGraph V} {S : Set V} {r : V}
    {sub : List (SizedTree V)}
    (hadj : ∀ c ∈ sub, G.Adj r c.root)
    (hvalid : ∀ c ∈ sub, IsValidSizedTree G (S ∩ compSide G c.root r) c) :
    (G.induce (subSet G S r sub)).Connected := by
  induction sub with
  | nil =>
    rw [subSet_nil]
    exact connected_induce_singleton_local G r
  | cons c rest ih =>
    rw [subSet_cons]
    have hc_val := hvalid c (by simp)
    have hrest := ih (fun c' hc' ↦ hadj c' (by simp [hc']))
      (fun c' hc' ↦ hvalid c' (by simp [hc']))
    exact connected_induce_union_of_adj hc_val.connected hrest (hadj c (by simp)).symm
      hc_val.root_mem (Or.inl rfl)

/-- Any duplicate-free sublist `sub` of valid child subtrees of `r` forms a valid `SizedTree` on
`subSet G S r sub`. -/
theorem isValidSizedTree_subSet [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {S : Set V} {r : V} (hr : r ∈ S) {sub : List (SizedTree V)}
    (hnodup : (sub.map SizedTree.root).Nodup)
    (hadj : ∀ c ∈ sub, G.Adj r c.root)
    (hvalid : ∀ c ∈ sub, IsValidSizedTree G (S ∩ compSide G c.root r) c) :
    IsValidSizedTree G (subSet G S r sub)
      (.mk r sub (1 + (sub.map SizedTree.size).sum)) := by
  refine IsValidSizedTree.mk (Or.inl rfl) (connected_subSet hadj hvalid) hnodup ?_ ?_
    (ncard_subSet hG hnodup hadj hvalid).symm
  · intro y
    constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
      refine ⟨Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, (hvalid c hc).root_mem⟩), hadj c hc⟩
    · rintro ⟨hySub, hry⟩
      simp only [subSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at hySub
      rcases hySub with rfl | ⟨c, hc, _, hyc⟩
      · exact False.elim (hry.ne rfl)
      · have heq : y = c.root := by
          by_contra hne
          exact Set.disjoint_left.mp
            (disjoint_compSide_of_adj_ne hG hry (hadj c hc) hne) mem_compSide_self hyc
        exact List.mem_map.mpr ⟨c, hc, heq.symm⟩
  · intro c hc
    have hEq : subSet G S r sub ∩ compSide G c.root r = S ∩ compSide G c.root r := by
      ext x
      constructor
      · rintro ⟨hx, hxc⟩; exact ⟨subSet_subset G hr sub hx, hxc⟩
      · rintro ⟨hxS, hxc⟩
        exact ⟨Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, ⟨hxS, hxc⟩⟩), hxc⟩
    rw [hEq]
    exact hvalid c hc

/-- For a valid `SizedTree` `t = .mk r cs sz` on `S`, `subSet G S r cs = S`. -/
theorem subSet_eq_of_isValid {G : SimpleGraph V} {S : Set V}
    {r : V} {cs : List (SizedTree V)} {sz : ℕ} (ht : IsValidSizedTree G S (.mk r cs sz)) :
    subSet G S r cs = S := by
  apply Set.Subset.antisymm (subSet_subset G ht.root_mem cs)
  intro x hx
  by_cases hxr : x = r
  · exact Or.inl hxr
  · obtain ⟨y, hyS, hry, hxy⟩ := exists_adj_mem_inter_compSide ht.connected ht.root_mem hx hxr
    have hy_mem : y ∈ cs.map SizedTree.root := by
      have := (ht.children_mem_iff y).mpr ⟨hyS, by simpa using hry⟩
      simpa using this
    rcases List.mem_map.mp hy_mem with ⟨c, hc, rfl⟩
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, ⟨hx, hxy⟩⟩)

theorem size_eq_one_add_sum_children [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {S : Set V} {r : V} {cs : List (SizedTree V)} {sz : ℕ}
    (ht : IsValidSizedTree G S (.mk r cs sz)) :
    sz = 1 + (cs.map SizedTree.size).sum := by
  have h1 : sz = S.ncard := by simpa using ht.size_eq
  rw [h1, ← subSet_eq_of_isValid ht]
  exact ncard_subSet hG (by simpa using ht.children_nodup)
    (fun c hc ↦ by
      have := (ht.children_mem_iff c.root).mp (by simpa using List.mem_map_of_mem hc)
      simpa using this.2)
    (fun c hc ↦ by simpa using ht.children_valid (by simpa using hc))

private lemma children_length_le_sum_size [Finite V] {G : SimpleGraph V} {S : Set V}
    {r : V} {cs : List (SizedTree V)}
    (hvalid : ∀ c ∈ cs, IsValidSizedTree G (S ∩ compSide G c.root r) c) :
    cs.length ≤ (cs.map SizedTree.size).sum := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hpos := (hvalid c (by simp)).size_pos
    have hrest := ih (fun c' hc' ↦ hvalid c' (by simp [hc']))
    omega

/-- Permuting the children of a valid `SizedTree` preserves `IsValidSizedTree`. -/
theorem IsValidSizedTree.perm_children {G : SimpleGraph V} {S : Set V}
    {r : V} {cs₁ cs₂ : List (SizedTree V)} {sz : ℕ}
    (ht : IsValidSizedTree G S (.mk r cs₁ sz)) (hp : List.Perm cs₁ cs₂) :
    IsValidSizedTree G S (.mk r cs₂ sz) := by
  cases ht with
  | mk hr hconn hnodup hneigh hchildren hsize =>
    refine IsValidSizedTree.mk hr hconn ?_ ?_ ?_ hsize
    · exact (hp.map SizedTree.root).nodup_iff.mp hnodup
    · intro y
      rw [← (hp.map SizedTree.root).mem_iff]
      exact hneigh y
    · intro c hc
      exact hchildren c (hp.symm.subset hc)

end TreeAndInvariantHelpers

section RootDFSVerification

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Specification of `rootSizedTreeM`: given `S = Set.univ` (when `parent = none`) or
`S = compSide G u p` (when `parent = some p`, `G.Adj p u`), the DFS produces a valid `SizedTree`
on `S` in at most `3 * S.ncard - 1` ticks. -/
theorem rootSizedTreeM_spec {G : SimpleGraph V} (hG : G.IsTree) {adj : V → List V}
    (hadj : IsTreeAdjList G adj) :
    ∀ (fuel : ℕ) (parent : Option V) (u : V) (S : Set V),
      (parent = none ∧ S = Set.univ ∨ ∃ p, parent = some p ∧ G.Adj p u ∧ S = compSide G u p) →
      S.ncard ≤ fuel + 1 →
      IsValidSizedTree G S ⟪rootSizedTreeM adj fuel parent u⟫ ∧
        (rootSizedTreeM adj fuel parent u).time ≤ 3 * S.ncard - 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro parent u S hS hcard
    have huS : u ∈ S := by
      rcases hS with ⟨_, rfl⟩ | ⟨p, _, _, rfl⟩
      · exact Set.mem_univ u
      · exact mem_compSide_self
    have hcard_pos : 1 ≤ S.ncard :=
      Nat.succ_le_of_lt (Set.ncard_pos (Set.toFinite S) |>.mpr ⟨u, huS⟩)
    have hcard_eq : S.ncard = 1 := by omega
    have hS_sing : S = {u} := by
      apply Set.eq_singleton_iff_unique_mem.mpr ⟨huS, fun x hx ↦ ?_⟩
      by_contra hne
      have h2 : 2 ≤ S.ncard := by
        have hsub : ({u, x} : Set V) ⊆ S := Set.pair_subset huS hx
        have hcard2 : ({u, x} : Set V).ncard = 2 := Set.ncard_pair (Ne.symm hne)
        rw [← hcard2]
        exact Set.ncard_le_ncard hsub (Set.toFinite S)
      omega
    have hconn : (G.induce S).Connected := hS_sing ▸ connected_induce_singleton_local G u
    simp only [rootSizedTreeM, time_bind, time_tick, time_pure, ret_bind, ret_pure, add_zero]
    refine ⟨IsValidSizedTree.mk huS hconn List.nodup_nil ?_ (by simp) hcard_eq.symm, by omega⟩
    intro y
    simp only [List.map_nil, List.not_mem_nil, false_iff, not_and]
    intro hyS huy
    rw [hS_sing, Set.mem_singleton_iff] at hyS
    exact huy.ne hyS.symm
  | succ fuel ih =>
    intro parent u S hS hcard
    have huS : u ∈ S := by
      rcases hS with ⟨_, rfl⟩ | ⟨p, _, _, rfl⟩
      · exact Set.mem_univ u
      · exact mem_compSide_self
    have hconnS : (G.induce S).Connected := by
      rcases hS with ⟨_, rfl⟩ | ⟨p, _, _, rfl⟩
      · have : Nonempty (Set.univ : Set V) := ⟨⟨u, trivial⟩⟩
        exact SimpleGraph.Connected.mk fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
          obtain ⟨w⟩ := hG.connected a b
          exact ⟨w.induce _ (fun _ _ ↦ trivial)⟩
      · exact connected_induce_compSide hG
    have hchild_side : ∀ v, G.Adj u v → parent ≠ some v →
        v ∈ S ∧ S ∩ compSide G v u = compSide G v u ∧ (compSide G v u).ncard ≤ fuel + 1 := by
      intro v huv hne
      have hvS : v ∈ S := by
        rcases hS with ⟨_, rfl⟩ | ⟨p, rfl, hpu, rfl⟩
        · exact Set.mem_univ v
        · exact mem_compSide_of_adj mem_compSide_self huv (by
            intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
            · exact hne (congrArg some h.symm)
            · exact hpu.ne h.symm)
      have hsub : compSide G v u ⊆ S := by
        rcases hS with ⟨_, rfl⟩ | ⟨p, rfl, hpu, rfl⟩
        · exact Set.subset_univ _
        · exact compSide_subset_compSide_of_adj_ne hG huv hpu.symm
            (fun h ↦ hne (congrArg some h.symm))
      have hEq : S ∩ compSide G v u = compSide G v u := Set.inter_eq_right.mpr hsub
      have hss : compSide G v u ⊂ S := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ ?_⟩
        exact not_mem_compSide_other hG huv.symm (h ▸ huS)
      have hlt : (compSide G v u).ncard < S.ncard := Set.ncard_lt_ncard hss (Set.toFinite S)
      exact ⟨hvS, hEq, by omega⟩
    let recCall := rootSizedTreeM adj fuel (some u)
    have hgo : ∀ (vs : List V), vs.Nodup → (∀ v ∈ vs, G.Adj u v) →
        let res := rootChildrenM parent recCall vs
        (⟪res⟫.1.map SizedTree.root).Nodup ∧
        (∀ y, y ∈ ⟪res⟫.1.map SizedTree.root ↔ y ∈ vs ∧ parent ≠ some y) ∧
        (∀ c ∈ ⟪res⟫.1, IsValidSizedTree G (S ∩ compSide G c.root u) c) ∧
        ⟪res⟫.2 = (⟪res⟫.1.map SizedTree.size).sum ∧
        res.time ≤ vs.length + 3 * (⟪res⟫.1.map SizedTree.size).sum - ⟪res⟫.1.length := by
      intro vs
      induction vs with
      | nil =>
        intro _ _
        simp [rootChildrenM]
      | cons v vs ihvs =>
        intro hnd hvs
        rw [List.nodup_cons] at hnd
        have huv : G.Adj u v := hvs v (by simp)
        obtain ⟨hnd', hmem', hval', hsum', htime'⟩ :=
          ihvs hnd.2 (fun w hw ↦ hvs w (by simp [hw]))
        simp only [rootChildrenM, ret_bind, time_bind, time_tick]
        split_ifs with hpv
        · simp only [ret_pure, time_pure, add_zero]
          have hlen_le : ⟪rootChildrenM parent recCall vs⟫.1.length ≤
              (⟪rootChildrenM parent recCall vs⟫.1.map SizedTree.size).sum :=
            children_length_le_sum_size hval'
          refine ⟨hnd', fun y ↦ ?_, hval', hsum', ?_⟩
          · rw [hmem' y]
            constructor
            · rintro ⟨hy, hne⟩; exact ⟨List.mem_cons_of_mem v hy, hne⟩
            · rintro ⟨hy, hne⟩
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact False.elim (hne hpv)
              · exact ⟨hy', hne⟩
          · simp only [List.length_cons]
            omega
        · simp only [ret_bind, ret_pure, time_bind, time_pure, add_zero]
          obtain ⟨_, hEq_v, hcard_v⟩ := hchild_side v huv hpv
          obtain ⟨hch_val, hch_time⟩ :=
            ih (some u) v (compSide G v u) (Or.inr ⟨u, rfl, huv, rfl⟩) hcard_v
          have hch_root : ⟪recCall v⟫.root = v := by
            dsimp only [recCall]
            cases fuel with
            | zero => simp [rootSizedTreeM]
            | succ f' => simp [rootSizedTreeM]
          have hch_val' : IsValidSizedTree G (S ∩ compSide G ⟪recCall v⟫.root u) ⟪recCall v⟫ := by
            rw [hch_root, hEq_v]
            exact hch_val
          have hch_size_eq : ⟪recCall v⟫.size = (compSide G v u).ncard := hch_val.size_eq
          have hch_pos : 1 ≤ ⟪recCall v⟫.size := hch_val.size_pos
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [List.map_cons, List.nodup_cons, hch_root]
            exact ⟨fun h ↦ hnd.1 ((hmem' v).mp h).1, hnd'⟩
          · intro y
            rw [List.map_cons, List.mem_cons, hch_root, hmem' y]
            constructor
            · rintro (rfl | ⟨hy, hne⟩)
              · exact ⟨List.mem_cons_self, hpv⟩
              · exact ⟨List.mem_cons_of_mem v hy, hne⟩
            · rintro ⟨hy, hne⟩
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact Or.inl rfl
              · exact Or.inr ⟨hy', hne⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hch_val'
            · exact hval' c hc'
          · rw [List.map_cons, List.sum_cons, hsum']
          · simp only [List.length_cons, List.map_cons, List.sum_cons]
            have hlen_le : ⟪rootChildrenM parent recCall vs⟫.1.length ≤
                (⟪rootChildrenM parent recCall vs⟫.1.map SizedTree.size).sum :=
              children_length_le_sum_size hval'
            have hch_time' : (recCall v).time ≤ 3 * (compSide G v u).ncard - 1 := hch_time
            omega
    obtain ⟨hnd, hmem, hval, hsum, htime⟩ :=
      hgo (adj u) (hadj.nodup u) (fun v hv ↦ (hadj.mem_iff u v).mp hv)
    set res := rootChildrenM parent recCall (adj u)
    have hneigh : ∀ y, y ∈ ⟪res⟫.1.map SizedTree.root ↔ y ∈ S ∧ G.Adj u y := by
      intro y
      rw [hmem y, hadj.mem_iff u y]
      constructor
      · rintro ⟨huy, hne⟩
        exact ⟨(hchild_side y huy hne).1, huy⟩
      · rintro ⟨hyS, huy⟩
        refine ⟨huy, fun hEq ↦ ?_⟩
        rcases hS with ⟨hnone, _⟩ | ⟨p, rfl, hpu, rfl⟩
        · rw [hnone] at hEq; cases hEq
        · cases hEq
          exact not_mem_compSide_other hG hpu.symm hyS
    have hvalid_sub := isValidSizedTree_subSet hG huS hnd
      (fun c hc ↦ ((hneigh c.root).mp (List.mem_map_of_mem hc)).2) hval
    have hsub_eq : subSet G S u ⟪res⟫.1 = S := by
      apply Set.Subset.antisymm (subSet_subset G huS _)
      intro x hx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · obtain ⟨y, hyS, huy, hxy⟩ := exists_adj_mem_inter_compSide hconnS huS hx hxu
        rcases List.mem_map.mp ((hneigh y).mpr ⟨hyS, huy⟩) with ⟨c, hc, rfl⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, ⟨hx, hxy⟩⟩)
    have hcard_sum : S.ncard = 1 + (⟪res⟫.1.map SizedTree.size).sum := by
      rw [← hsub_eq]
      exact ncard_subSet hG hnd
        (fun c hc ↦ ((hneigh c.root).mp (List.mem_map_of_mem hc)).2) hval
    have hadj_len : (adj u).length ≤ ⟪res⟫.1.length + 1 := by
      have hlen_map : (⟪res⟫.1.map SizedTree.root).length = ⟪res⟫.1.length := List.length_map _
      rw [← hlen_map]
      rcases parent with _ | p
      · have hsub_list : ∀ x ∈ adj u, x ∈ ⟪res⟫.1.map SizedTree.root := fun x hx ↦
          (hmem x).mpr ⟨hx, by simp⟩
        have hle := List.Subperm.length_le ((hadj.nodup u).subperm hsub_list)
        omega
      · have hsub_list : ∀ x ∈ (adj u).erase p, x ∈ ⟪res⟫.1.map SizedTree.root := by
          intro x hx
          have hmem_adj : x ∈ adj u := List.mem_of_mem_erase hx
          have hne : x ≠ p := fun h ↦ by
            subst h
            have h1 := List.nodup_iff_count_le_one.mp (hadj.nodup u) x
            have hc1 := List.count_erase_self (a := x) (l := adj u)
            have hpos : 0 < List.count x ((adj u).erase x) := List.count_pos_iff.mpr hx
            omega
          exact (hmem x).mpr ⟨hmem_adj, fun h ↦ hne (Option.some.inj h).symm⟩
        have hle := List.Subperm.length_le (((hadj.nodup u).erase p).subperm hsub_list)
        have herase : (adj u).length ≤ ((adj u).erase p).length + 1 := by
          by_cases hp : p ∈ adj u
          · rw [List.length_erase_of_mem hp]
            have : 1 ≤ (adj u).length := List.length_pos_of_mem hp
            omega
          · rw [List.erase_of_not_mem hp]
            omega
        omega
    simp only [rootSizedTreeM, ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero]
    refine ⟨?_, ?_⟩
    · rw [hsum, Nat.add_comm]
      exact hsub_eq ▸ hvalid_sub
    · have hlen_le : ⟪res⟫.1.length ≤ (⟪res⟫.1.map SizedTree.size).sum :=
        children_length_le_sum_size hval
      dsimp only [res, recCall] at htime hadj_len hcard_sum hlen_le
      omega

end RootDFSVerification

section CentroidWalkVerification

variable {V : Type*}

/-- Specification of `findHeavyM`: returns `none` iff every child has `2 * ch.size ≤ m`, or
`some (h, rest)` with `2 * h.size > m` and `List.Perm (h :: rest) cs`, in `≤ cs.length + 1`
ticks. -/
private lemma findHeavyM_spec (m : ℕ) (cs : List (SizedTree V)) :
    (match ⟪findHeavyM m cs⟫ with
      | none => ∀ ch ∈ cs, 2 * ch.size ≤ m
      | some (h, rest) => 2 * h.size > m ∧ List.Perm (h :: rest) cs) ∧
    (findHeavyM m cs).time ≤ cs.length + 1 := by
  induction cs with
  | nil =>
    simp [findHeavyM]
  | cons ch rest ih =>
    simp only [findHeavyM, ret_bind, time_bind, time_tick]
    split_ifs with hgt
    · simp only [ret_pure, time_pure, List.length_cons]
      exact ⟨⟨hgt, List.Perm.refl _⟩, by omega⟩
    · simp only [ret_bind, time_bind]
      obtain ⟨hih_ret, hih_time⟩ := ih
      cases hres : ⟪findHeavyM m rest⟫ with
      | none =>
        rw [hres] at hih_ret
        simp only [ret_pure, time_pure, add_zero, List.length_cons]
        refine ⟨fun c hc ↦ ?_, by omega⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · omega
        · exact hih_ret c hc'
      | some hr =>
        rcases hr with ⟨h, r'⟩
        rw [hres] at hih_ret
        simp only [ret_pure, time_pure, add_zero, List.length_cons]
        refine ⟨⟨hih_ret.1, ?_⟩, by omega⟩
        exact (List.Perm.swap ch h r').trans (List.Perm.cons ch hih_ret.2)

/-- Zipper re-rooting validity and `3 * cur.size` tick bound for `walkCentroidM`. -/
theorem walkCentroidM_spec [Finite V] {G : SimpleGraph V} (hG : G.IsTree) {S : Set V}
    (hconnS : (G.induce S).Connected) :
    ∀ (fuel : ℕ) (up : Option (SizedTree V)) (cur : SizedTree V) (S_cur : Set V),
      IsValidSizedTree G S_cur cur →
      (up = none ∧ S_cur = S ∨
        ∃ p, up = some p ∧ p.root ∈ S ∧ G.Adj p.root cur.root ∧
          S_cur = S ∩ compSide G cur.root p.root ∧
          IsValidSizedTree G (S ∩ compSide G p.root cur.root) p ∧
          2 * p.size ≤ S.ncard) →
      cur.size ≤ fuel + 1 →
      let out := walkCentroidM S.ncard fuel up cur
      IsValidSizedTree G S ⟪out⟫ ∧
        (∀ c ∈ ⟪out⟫.children, 2 * c.size ≤ S.ncard) ∧
        out.time ≤ 3 * cur.size := by
  let _ : Fintype V := Fintype.ofFinite V
  intro fuel
  induction fuel with
  | zero =>
    intro up cur S_cur hcur hup hcard
    have hcur_pos := hcur.size_pos
    have hcur_eq : cur.size = 1 := by omega
    cases cur with
    | mk u ucs usz =>
      have hsum := size_eq_one_add_sum_children hG hcur
      have husz1 : usz = 1 := by simpa using hcur_eq
      have husz_eq : usz = S_cur.ncard := by simpa using hcur.size_eq
      have hcs_nil : ucs = [] := by
        cases ucs with
        | nil => rfl
        | cons c rest =>
          have hpos := (hcur.children_valid (c := c) (by simp)).size_pos
          simp only [List.map_cons, List.sum_cons] at hsum
          omega
      subst hcs_nil
      simp only [walkCentroidM, SizedTree.root_mk, SizedTree.children_mk, SizedTree.size_mk,
        ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero]
      rcases hup with ⟨rfl, rfl⟩ | ⟨p, rfl, hpS, hpu, hScur, hp_val, hp_half⟩
      · rw [← husz_eq]
        refine ⟨by simpa [allChildren] using hcur, by simp [allChildren], by omega⟩
      · have huS : u ∈ S := (hScur ▸ hcur.root_mem).1
        have hpu' : G.Adj p.root u := by simpa using hpu
        have hScur' : S_cur = S ∩ compSide G u p.root := by simpa using hScur
        have hp_val' : IsValidSizedTree G (S ∩ compSide G p.root u) p := by simpa using hp_val
        have hvalid_full : IsValidSizedTree G S (.mk u [p] S.ncard) := by
          refine IsValidSizedTree.mk huS hconnS (by simp) ?_ ?_ rfl
          · intro y
            simp only [List.map_cons, List.map_nil, List.mem_singleton]
            constructor
            · rintro rfl; exact ⟨hpS, hpu'.symm⟩
            · rintro ⟨hyS, huy⟩
              by_contra hne
              have hy_in : y ∈ S_cur := by
                rw [hScur']
                exact ⟨hyS, mem_compSide_of_adj mem_compSide_self huy (by
                  intro hEq
                  rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
                  · exact hne h
                  · exact hpu'.ne h.symm)⟩
              have hmem := (hcur.children_mem_iff y).mpr ⟨hy_in, by simpa using huy⟩
              simp at hmem
          · intro c hc
            simp only [List.mem_singleton] at hc
            subst hc
            exact hp_val'
        refine ⟨by simpa [allChildren] using hvalid_full, ?_, by omega⟩
        intro c hc
        simp only [allChildren, List.mem_singleton] at hc
        subst hc
        exact hp_half
  | succ fuel ih =>
    intro up cur S_cur hcur hup hcard
    cases cur with
    | mk u ucs usz =>
      have husz_eq : usz = S_cur.ncard := by simpa using hcur.size_eq
      have hfull_valid : IsValidSizedTree G S (.mk u (allChildren up ucs) S.ncard) := by
        rcases hup with ⟨rfl, rfl⟩ | ⟨p, rfl, hpS, hpu, hScur, hp_val, _⟩
        · rw [← husz_eq]; simpa [allChildren] using hcur
        · have huS : u ∈ S := (hScur ▸ hcur.root_mem).1
          have hpu' : G.Adj p.root u := by simpa using hpu
          have hScur' : S_cur = S ∩ compSide G u p.root := by simpa using hScur
          have hp_val' : IsValidSizedTree G (S ∩ compSide G p.root u) p := by simpa using hp_val
          have hp_not_in : p.root ∉ ucs.map SizedTree.root := by
            intro hmem
            have hp_in := ((hcur.children_mem_iff p.root).mp (by simpa using hmem)).1
            rw [hScur'] at hp_in
            exact not_mem_compSide_other hG hpu'.symm hp_in.2
          refine IsValidSizedTree.mk huS hconnS
            (by simpa [allChildren] using List.nodup_cons.mpr ⟨hp_not_in,
              by simpa using hcur.children_nodup⟩)
            ?_ ?_ rfl
          · intro y
            simp only [allChildren, List.map_cons, List.mem_cons]
            constructor
            · rintro (rfl | hy)
              · exact ⟨hpS, hpu'.symm⟩
              · obtain ⟨hyScur, huy⟩ := (hcur.children_mem_iff y).mp (by simpa using hy)
                exact ⟨(hScur' ▸ hyScur).1, by simpa using huy⟩
            · rintro ⟨hyS, huy⟩
              by_cases hyp : y = p.root
              · exact Or.inl hyp
              · right
                have hy_mem := (hcur.children_mem_iff y).mpr ⟨by
                  rw [hScur']
                  exact ⟨hyS, mem_compSide_of_adj mem_compSide_self huy (by
                    intro hEq
                    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
                    · exact hyp h
                    · exact hpu'.ne h.symm)⟩, by simpa using huy⟩
                simpa using hy_mem
          · intro c hc
            simp only [allChildren, List.mem_cons] at hc
            rcases hc with rfl | hc'
            · exact hp_val'
            · have hc_val : IsValidSizedTree G (S_cur ∩ compSide G c.root u) c := by
                simpa using hcur.children_valid (by simpa using hc')
              have hc_adj : G.Adj u c.root := by
                have := ((hcur.children_mem_iff c.root).mp
                  (by simpa using List.mem_map_of_mem hc')).2
                simpa using this
              have hne : c.root ≠ p.root := fun h ↦ hp_not_in (h ▸ List.mem_map_of_mem hc')
              have hsub : compSide G c.root u ⊆ compSide G u p.root :=
                compSide_subset_compSide_of_adj_ne hG hc_adj hpu'.symm hne
              have hEq : S_cur ∩ compSide G c.root u = S ∩ compSide G c.root u := by
                rw [hScur', Set.inter_assoc, Set.inter_eq_right.mpr hsub]
              rwa [← hEq]
      obtain ⟨hfh_ret, hfh_time⟩ := findHeavyM_spec S.ncard ucs
      have husz_sum := size_eq_one_add_sum_children hG hcur
      have husz_pos : 1 ≤ usz := by simpa using hcur.size_pos
      have husz_card : usz ≤ fuel + 2 := by simpa using hcard
      simp only [walkCentroidM, SizedTree.root_mk, SizedTree.children_mk, SizedTree.size_mk,
        ret_bind, time_bind, time_tick]
      cases hres : ⟪findHeavyM S.ncard ucs⟫ with
      | none =>
        rw [hres] at hfh_ret
        simp only [ret_pure, time_pure, add_zero]
        refine ⟨hfull_valid, ?_, ?_⟩
        · intro c hc
          simp only [SizedTree.children_mk] at hc
          rcases hup with ⟨rfl, _⟩ | ⟨p, rfl, _, _, _, _, hp_half⟩
          · exact hfh_ret c hc
          · rcases List.mem_cons.mp hc with rfl | hc'
            · exact hp_half
            · exact hfh_ret c hc'
        · have hlen := children_length_le_sum_size (S := S_cur) (r := u)
            (fun c hc ↦ by simpa using hcur.children_valid (by simpa using hc))
          omega
      | some hr =>
        rcases hr with ⟨h, rest⟩
        rw [hres] at hfh_ret
        obtain ⟨hh_heavy, hperm⟩ := hfh_ret
        have hperm_all : List.Perm (h :: allChildren up rest) (allChildren up ucs) := by
          rcases up with _ | p
          · exact hperm
          · exact (List.Perm.swap p h rest).trans (List.Perm.cons p hperm)
        have hfull_perm := hfull_valid.perm_children hperm_all.symm
        have hh_val : IsValidSizedTree G (S ∩ compSide G h.root u) h := by
          simpa using hfull_perm.children_valid (by simp)
        have huh : G.Adj u h.root := by
          have := ((hfull_perm.children_mem_iff h.root).mp (by simp)).2
          simpa using this
        have huS : u ∈ S := by simpa using hfull_valid.root_mem
        have hnd_cons : h.root ∉ (allChildren up rest).map SizedTree.root ∧
            ((allChildren up rest).map SizedTree.root).Nodup := by
          have hnd0 : ((h :: allChildren up rest).map SizedTree.root).Nodup := by
            simpa using hfull_perm.children_nodup
          rw [List.map_cons, List.nodup_cons] at hnd0
          exact hnd0
        have hadj_rest : ∀ c ∈ allChildren up rest, G.Adj u c.root := fun c hc ↦ by
          have := ((hfull_perm.children_mem_iff c.root).mp
            (by simpa using List.mem_map_of_mem (List.mem_cons_of_mem h hc))).2
          simpa using this
        have hval_rest : ∀ c ∈ allChildren up rest,
            IsValidSizedTree G (S ∩ compSide G c.root u) c := fun c hc ↦ by
          simpa using hfull_perm.children_valid (by simp [hc])
        have hsub_rest_eq : subSet G S u (allChildren up rest) = S ∩ compSide G u h.root := by
          have hS_eq := subSet_eq_of_isValid hfull_perm
          rw [subSet_cons] at hS_eq
          have hdisj1 := disjoint_compSide_subSet hG (S := S) huh hadj_rest hnd_cons.1
          have hdisj2 : Disjoint (S ∩ compSide G h.root u) (S ∩ compSide G u h.root) :=
            (disjoint_compSide hG huh.symm).mono Set.inter_subset_right Set.inter_subset_right
          have hunion2 : (S ∩ compSide G h.root u) ∪ (S ∩ compSide G u h.root) = S := by
            rw [← Set.inter_union_distrib_left, union_compSide hG huh.symm, Set.inter_univ]
          ext x
          constructor
          · intro hx
            have hxS : x ∈ S := hS_eq ▸ Or.inr hx
            rw [← hunion2] at hxS
            rcases hxS with hx1 | hx2
            · exact False.elim (Set.disjoint_left.mp hdisj1 hx1 hx)
            · exact hx2
          · intro hx2
            have hxS : x ∈ S := hunion2 ▸ Or.inr hx2
            rw [← hS_eq] at hxS
            rcases hxS with hx1 | hx
            · exact False.elim (Set.disjoint_left.mp hdisj2 hx1 hx2)
            · exact hx
        have hsum_rest :
            1 + ((allChildren up rest).map SizedTree.size).sum = S.ncard - h.size := by
          have h1 := ncard_subSet hG hnd_cons.2 hadj_rest hval_rest
          rw [hsub_rest_eq] at h1
          have h2 : (S ∩ compSide G u h.root).ncard + (S ∩ compSide G h.root u).ncard =
              S.ncard := by
            have := setWeight_inter_compSide_add hG (fun _ : V ↦ (1 : ℝ)) S huh
            simp only [setWeight_ones] at this
            exact_mod_cast this
          have h3 := hh_val.size_eq
          omega
        have hnewUp_val : IsValidSizedTree G (S ∩ compSide G u h.root)
            (.mk u (allChildren up rest) (S.ncard - h.size)) := by
          rw [← hsub_rest_eq, ← hsum_rest]
          exact isValidSizedTree_subSet hG huS hnd_cons.2 hadj_rest hval_rest
        have hh_lt : h.size < usz := by
          have hsum_perm : (ucs.map SizedTree.size).sum =
              h.size + (rest.map SizedTree.size).sum := by
            rw [← (hperm.map SizedTree.size).sum_eq, List.map_cons, List.sum_cons]
          omega
        have hrest_len : rest.length ≤ usz - 1 - h.size := by
          have hsum_perm : (ucs.map SizedTree.size).sum =
              h.size + (rest.map SizedTree.size).sum := by
            rw [← (hperm.map SizedTree.size).sum_eq, List.map_cons, List.sum_cons]
          have hle := children_length_le_sum_size (S := S_cur) (r := u) (cs := rest)
            (fun c hc ↦ by
              simpa using hcur.children_valid (by simpa using hperm.subset (by simp [hc])))
          omega
        have hucs_len : ucs.length = rest.length + 1 := by
          rw [← hperm.length_eq, List.length_cons]
        obtain ⟨hout_val, hout_cent, hout_time⟩ := ih
          (some (.mk u (allChildren up rest) (S.ncard - h.size))) h (S ∩ compSide G h.root u)
          hh_val
          (Or.inr ⟨.mk u (allChildren up rest) (S.ncard - h.size), rfl, by simpa using huS,
            by simpa using huh, by simp, by simpa using hnewUp_val, by simp; omega⟩)
          (by omega)
        refine ⟨hout_val, hout_cent, ?_⟩
        dsimp only
        omega

end CentroidWalkVerification

section BucketSortVerification

variable {V : Type*}

/-- **Triangular-number bound** (`main.tex:171`): a duplicate-free list `B` of positive naturals
satisfies `B.length * (B.length + 1) ≤ 2 * B.sum`. -/
private lemma triangular_bound_of_nodup_pos (B : List ℕ) (hnd : B.Nodup) (hpos : ∀ j ∈ B, 1 ≤ j) :
    B.length * (B.length + 1) ≤ 2 * B.sum := by
  suffices hfin : ∀ (s : Finset ℕ), (∀ j ∈ s, 1 ≤ j) → s.card * (s.card + 1) ≤ 2 * s.sum id by
    have h1 := hfin B.toFinset (fun j hj ↦ hpos j (List.mem_toFinset.mp hj))
    rw [List.toFinset_card_of_nodup hnd, List.sum_toFinset _ hnd] at h1
    simpa using h1
  intro s
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro hpos_s
    by_cases hne : s.Nonempty
    · let x := s.max' hne
      have hx_mem : x ∈ s := Finset.max'_mem s hne
      have hsub : s ⊆ Finset.Icc 1 x := fun y hy ↦
        Finset.mem_Icc.mpr ⟨hpos_s y hy, Finset.le_max' s y hy⟩
      have hle_x : n ≤ x := by
        rw [← hcard]
        calc s.card ≤ (Finset.Icc 1 x).card := Finset.card_le_card hsub
          _ = x := by simp [Nat.card_Icc]
      let s' := s.erase x
      have hcard' : s'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hx_mem, hcard]
      have hn_pos : 1 ≤ n := by
        rw [← hcard]; exact Finset.card_pos.mpr hne
      have hih := ih (n - 1) (by omega) s' hcard'
        (fun y hy ↦ hpos_s y (Finset.mem_of_mem_erase hy))
      have hsum_eq : s.sum id = x + s'.sum id := by
        rw [← Finset.add_sum_erase s id hx_mem]
        rfl
      have hmul : (n - 1) * n + 2 * n = n * (n + 1) := by
        cases n with
        | zero => omega
        | succ k => simp only [Nat.add_sub_cancel]; ring
      have hsimp : n - 1 + 1 = n := by omega
      rw [hsimp] at hih
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hcard ⊢
      simp only [Finset.card_empty] at hcard
      subst hcard
      simp

/-- Helper: `Array.getD` on `Array.setIfInBounds` at an in-bounds index. -/
private lemma getD_setIfInBounds_eq {α : Type*} (A : Array α) {j k : ℕ} (x d : α)
    (hj : j < A.size) :
    (A.setIfInBounds j x).getD k d = if k = j then x else A.getD k d := by
  simp only [Array.getD, Array.size_setIfInBounds]
  by_cases hkj : k = j
  · subst hkj
    simp [hj, Array.getElem_setIfInBounds_self]
  · by_cases hk : k < A.size
    · simp [hk, hkj, Ne.symm hkj]
    · simp [hk, hkj]

/-- Bucket-array state invariant maintained during `pushBucketsM`. -/
private structure BucketInv (bound : ℕ) (processed : List (SizedTree V))
    (A : Array (List (SizedTree V))) (B : List ℕ) : Prop where
  hsize : A.size = bound + 1
  hB_nodup : B.Nodup
  hB_bounds : ∀ j ∈ B, 1 ≤ j ∧ j ≤ bound
  hB_iff : ∀ j, j ∈ B ↔ j < A.size ∧ A.getD j [] ≠ []
  hA_sizes : ∀ j, ∀ ch ∈ A.getD j [], ch.size = j
  hperm : List.Perm (B.flatMap (fun j ↦ A.getD j [])) processed

private lemma pushBucketsM_spec (bound : ℕ) (cs processed : List (SizedTree V))
    (A : Array (List (SizedTree V))) (B : List ℕ)
    (hcs : ∀ ch ∈ cs, 1 ≤ ch.size ∧ ch.size ≤ bound)
    (hinv : BucketInv bound processed A B) :
    let res := pushBucketsM cs A B
    BucketInv bound (cs.reverse ++ processed) ⟪res⟫.1 ⟪res⟫.2 ∧
      res.time = cs.length := by
  induction cs generalizing processed A B with
  | nil =>
    simpa [pushBucketsM] using hinv
  | cons ch rest ih =>
    simp only [pushBucketsM, ret_bind, time_bind, time_tick]
    have hch_b := hcs ch (by simp)
    set j := ch.size
    set old := A.getD j []
    set A' := A.setIfInBounds j (ch :: old)
    set B' := if old.isEmpty then j :: B else B
    have hj_lt : j < A.size := by rw [hinv.hsize]; omega
    have hinv' : BucketInv bound (ch :: processed) A' B' := by
      refine ⟨by simp [A', hinv.hsize], ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hemp : old.isEmpty
        · simp only [B', hemp, ↓reduceIte, List.nodup_cons]
          refine ⟨fun hjB ↦ ?_, hinv.hB_nodup⟩
          have hne := ((hinv.hB_iff j).mp hjB).2
          exact hne (List.isEmpty_iff.mp hemp)
        · simp only [B', hemp]
          exact hinv.hB_nodup
      · intro k hk
        by_cases hemp : old.isEmpty
        · simp only [B', hemp, ↓reduceIte, List.mem_cons] at hk
          rcases hk with rfl | hk'
          · exact hch_b
          · exact hinv.hB_bounds k hk'
        · simp only [B', hemp] at hk
          exact hinv.hB_bounds k hk
      · intro k
        have hget := getD_setIfInBounds_eq A (ch :: old) [] (k := k) hj_lt
        by_cases hkj : k = j
        · subst hkj
          simp only [A', Array.size_setIfInBounds, hget, ↓reduceIte, ne_eq, reduceCtorEq,
            not_false_eq_true, and_true, hj_lt, iff_true]
          by_cases hemp : old.isEmpty
          · simp [B', hemp]
          · simp only [B', hemp]
            exact (hinv.hB_iff j).mpr ⟨hj_lt, fun h ↦ hemp (List.isEmpty_iff.mpr h)⟩
        · simp only [A', Array.size_setIfInBounds, hget, hkj, ↓reduceIte]
          by_cases hemp : old.isEmpty
          · simp only [B', hemp, ↓reduceIte, List.mem_cons, hkj, false_or]
            exact hinv.hB_iff k
          · simp only [B', hemp]
            exact hinv.hB_iff k
      · intro k c hc
        have hget := getD_setIfInBounds_eq A (ch :: old) [] (k := k) hj_lt
        rw [hget] at hc
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, List.mem_cons] at hc
          rcases hc with rfl | hc'
          · rfl
          · exact hinv.hA_sizes j c hc'
        · simp only [hkj, ↓reduceIte] at hc
          exact hinv.hA_sizes k c hc
      · by_cases hemp : old.isEmpty
        · have hj_not : j ∉ B := fun hjB ↦
            ((hinv.hB_iff j).mp hjB).2 (List.isEmpty_iff.mp hemp)
          have hflat_B : B.flatMap (fun k ↦ A'.getD k []) = B.flatMap (fun k ↦ A.getD k []) := by
            apply List.flatMap_congr
            intro k hk
            have hkj : k ≠ j := fun h ↦ hj_not (h ▸ hk)
            simp [A', getD_setIfInBounds_eq A (ch :: old) [] hj_lt, hkj]
          have hget_j : A'.getD j [] = [ch] := by
            dsimp only [A']
            rw [getD_setIfInBounds_eq A (ch :: old) [] hj_lt]
            simp [List.isEmpty_iff.mp hemp]
          simp only [B', hemp, ↓reduceIte, List.flatMap_cons, hget_j, hflat_B,
            List.singleton_append]
          exact hinv.hperm.cons ch
        · have hj_in : j ∈ B :=
            (hinv.hB_iff j).mpr ⟨hj_lt, fun h ↦ hemp (List.isEmpty_iff.mpr h)⟩
          have hB_perm : List.Perm B (j :: B.erase j) := List.perm_cons_erase hj_in
          have hj_not_er : j ∉ B.erase j := hinv.hB_nodup.not_mem_erase
          have hflat_er : (B.erase j).flatMap (fun k ↦ A'.getD k []) =
              (B.erase j).flatMap (fun k ↦ A.getD k []) := by
            apply List.flatMap_congr
            intro k hk
            have hkj : k ≠ j := fun h ↦ hj_not_er (h ▸ hk)
            simp [A', getD_setIfInBounds_eq A (ch :: old) [] hj_lt, hkj]
          have hget_j : A'.getD j [] = ch :: old := by
            dsimp only [A']
            rw [getD_setIfInBounds_eq A (ch :: old) [] hj_lt]
            simp
          simp only [B', hemp]
          have hp1 : List.Perm (B.flatMap (fun k ↦ A'.getD k []))
              ((j :: B.erase j).flatMap (fun k ↦ A'.getD k [])) :=
            List.Perm.flatMap hB_perm (fun _ _ ↦ List.Perm.refl _)
          have heq1 : (j :: B.erase j).flatMap (fun k ↦ A'.getD k []) =
              ch :: ((j :: B.erase j).flatMap (fun k ↦ A.getD k [])) := by
            simp only [List.flatMap_cons, hget_j, hflat_er, List.cons_append, old]
          have hp2 : List.Perm (ch :: ((j :: B.erase j).flatMap (fun k ↦ A.getD k [])))
              (ch :: B.flatMap (fun k ↦ A.getD k [])) :=
            (List.Perm.flatMap hB_perm.symm (fun _ _ ↦ List.Perm.refl _)).cons ch
          rw [← heq1] at hp2
          exact (hp1.trans hp2).trans (hinv.hperm.cons ch)
    obtain ⟨hres_inv, hres_time⟩ :=
      ih (ch :: processed) A' B' (fun c hc ↦ hcs c (by simp [hc])) hinv'
    refine ⟨?_, by simp [hres_time]; omega⟩
    simpa [List.reverse_cons, List.append_assoc] using hres_inv

private lemma popBucketsM_spec (A : Array (List (SizedTree V))) (js : List ℕ) :
    ⟪popBucketsM A js⟫ = js.flatMap (fun j ↦ A.getD j []) ∧
      (popBucketsM A js).time = js.length + (js.flatMap (fun j ↦ A.getD j [])).length := by
  induction js with
  | nil => simp [popBucketsM]
  | cons j js ih =>
    simp only [popBucketsM, ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero,
      List.flatMap_cons, List.length_cons, List.length_append]
    rw [ih.1, ih.2]
    exact ⟨rfl, by omega⟩

/-- Flat-mapping decreasing keys over buckets with matching sizes yields a decreasingly sorted
list of `SizedTree`s. -/
private lemma pairwise_flatMap_ge {A : Array (List (SizedTree V))}
    (hA : ∀ j, ∀ ch ∈ A.getD j [], ch.size = j) :
    ∀ (js : List ℕ), js.Pairwise (· ≥ ·) →
      (js.flatMap (fun j ↦ A.getD j [])).Pairwise (fun a b ↦ b.size ≤ a.size) := by
  intro js hpw
  induction hpw with
  | nil => simp
  | @cons j js hj hpw' ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    · refine List.pairwise_iff_forall_sublist.mpr fun {a b} hsub ↦ ?_
      have ha : a.size = j := hA j a (hsub.subset (by simp))
      have hb : b.size = j := hA j b (hsub.subset (by simp))
      omega
    · intro a ha b hb
      rw [List.mem_flatMap] at hb
      rcases hb with ⟨k, hk, hbk⟩
      rw [hA j a ha, hA k b hbk]
      exact hj k hk

private lemma sum_le_flatMap_size (A : Array (List (SizedTree V)))
    (hsizes : ∀ j, ∀ ch ∈ A.getD j [], ch.size = j) :
    ∀ (js : List ℕ), (∀ j ∈ js, A.getD j [] ≠ []) →
      js.sum ≤ ((js.flatMap (fun j ↦ A.getD j [])).map SizedTree.size).sum := by
  intro js
  induction js with
  | nil => intro _; simp
  | cons j js ih =>
    intro hne_all
    simp only [List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    obtain ⟨ch, rest, hEq⟩ := List.exists_cons_of_ne_nil (hne_all j (by simp))
    have hch_sz : ch.size = j := hsizes j ch (by rw [hEq]; simp)
    have hhead : j ≤ ((A.getD j []).map SizedTree.size).sum := by
      rw [hEq, List.map_cons, List.sum_cons, hch_sz]; omega
    have htail := ih (fun k hk ↦ hne_all k (by simp [hk]))
    omega

private lemma length_le_sum_of_pos : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
    intro hpos
    simp only [List.length_cons, List.sum_cons]
    have h1 := hpos x (by simp)
    have h2 := ih (fun y hy ↦ hpos y (by simp [hy]))
    omega

private lemma length_le_sum_tree_size :
    ∀ (l : List (SizedTree V)), (∀ ch ∈ l, 1 ≤ ch.size) →
      l.length ≤ (l.map SizedTree.size).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons ch rest ih =>
    intro hpos
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := hpos ch (by simp)
    have h2 := ih (fun c hc ↦ hpos c (by simp [hc]))
    omega

/-- Complete specification of Step 2 (`sortChildrenBucketM`, `main.tex:171-177`):
sorts `cs` in decreasing order of `.size` (preserving elements as a `List.Perm`) in `≤ 6 * m` ticks
for any `m ≥ 2` when all children have size in `[1, m / 2]` and total size `≤ m - 1`. -/
theorem sortChildrenBucketM_spec {m : ℕ} (hm : 2 ≤ m) (cs : List (SizedTree V))
    (hcs : ∀ ch ∈ cs, 1 ≤ ch.size ∧ ch.size ≤ m / 2)
    (hsum : (cs.map SizedTree.size).sum ≤ m - 1) :
    let out := sortChildrenBucketM m cs
    List.Perm ⟪out⟫ cs ∧
      ⟪out⟫.Pairwise (fun a b ↦ b.size ≤ a.size) ∧
      out.time ≤ 6 * m := by
  have hinv0 : BucketInv (m / 2) ([] : List (SizedTree V))
      (Array.replicate (m / 2 + 1) []) [] := by
    refine ⟨by simp, List.nodup_nil, by simp, fun j ↦ ?_, fun j ch hc ↦ ?_, by simp⟩
    · simp only [List.not_mem_nil, false_iff, not_and, not_not]
      intro _
      simp [Array.getD]
    · simp only [Array.getD] at hc
      split_ifs at hc <;> simp at hc
  obtain ⟨hinv, hpush_time⟩ := pushBucketsM_spec (m / 2) cs []
    (Array.replicate (m / 2 + 1) []) [] hcs hinv0
  set A := ⟪pushBucketsM cs (Array.replicate (m / 2 + 1) []) []⟫.1
  set B := ⟪pushBucketsM cs (Array.replicate (m / 2 + 1) []) []⟫.2
  have hperm_cs : List.Perm (B.flatMap (fun j ↦ A.getD j [])) cs :=
    hinv.hperm.trans (by simp [List.reverse_perm])
  have hB_sum_le : B.sum ≤ (cs.map SizedTree.size).sum := by
    rw [← (hperm_cs.map SizedTree.size).sum_eq]
    exact sum_le_flatMap_size A hinv.hA_sizes B (fun j hj ↦ ((hinv.hB_iff j).mp hj).2)
  have htri := triangular_bound_of_nodup_pos B hinv.hB_nodup (fun j hj ↦ (hinv.hB_bounds j hj).1)
  have hB_sq : B.length * B.length ≤ 2 * m := by
    have : B.length * B.length ≤ B.length * (B.length + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have hms_corr := TimeM.mergeSort_correct (B.map OrderDual.toDual)
  have hms_time := TimeM.mergeSort_time (B.map OrderDual.toDual)
  dsimp only at hms_time
  rw [List.length_map] at hms_time
  have hclog_le : Nat.clog 2 B.length ≤ B.length := Nat.clog_le_self 2 B.length
  have hms_time_bound : (TimeM.mergeSort (B.map OrderDual.toDual)).time ≤ 2 * m := by
    calc (TimeM.mergeSort (B.map OrderDual.toDual)).time
        ≤ B.length * Nat.clog 2 B.length := hms_time
      _ ≤ B.length * B.length := Nat.mul_le_mul_left _ hclog_le
      _ ≤ 2 * m := hB_sq
  set sortedKeys := ⟪TimeM.mergeSort (B.map OrderDual.toDual)⟫.map OrderDual.ofDual
  have hkeys_perm : List.Perm sortedKeys B := by
    have h1 := hms_corr.2.map OrderDual.ofDual
    simpa [sortedKeys, Function.comp_def] using h1
  have hkeys_pw : sortedKeys.Pairwise (· ≥ ·) := by
    have h1 := hms_corr.1
    rw [List.pairwise_map]
    exact h1.imp (fun {a b} hab ↦ OrderDual.ofDual_le_ofDual.mpr hab)
  have hpop := popBucketsM_spec A sortedKeys
  have hout_perm : List.Perm (sortedKeys.flatMap (fun j ↦ A.getD j [])) cs :=
    (List.Perm.flatMap hkeys_perm (fun _ _ ↦ List.Perm.refl _)).trans hperm_cs
  have hcs_len : cs.length ≤ m - 1 := by
    have hlen := length_le_sum_tree_size cs (fun ch hch ↦ (hcs ch hch).1)
    omega
  have hB_len : B.length ≤ m := by
    have h1 := length_le_sum_of_pos B (fun j hj ↦ (hinv.hB_bounds j hj).1)
    omega
  have hout_ret : ⟪sortChildrenBucketM m cs⟫ = ⟪popBucketsM A sortedKeys⟫ := by
    simp only [sortChildrenBucketM, ret_bind, A, B, sortedKeys]
  have hout_time : (sortChildrenBucketM m cs).time =
      (m / 2 + 1) + (pushBucketsM cs (Array.replicate (m / 2 + 1) []) []).time +
      (TimeM.mergeSort (B.map OrderDual.toDual)).time + (popBucketsM A sortedKeys).time := by
    simp only [sortChildrenBucketM, time_bind, time_tick, A, B, sortedKeys]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hout_ret, hpop.1]
    exact hout_perm
  · rw [hout_ret, hpop.1]
    exact pairwise_flatMap_ge hinv.hA_sizes sortedKeys hkeys_pw
  · rw [hout_time, hpush_time, hpop.2, hkeys_perm.length_eq, hout_perm.length_eq]
    omega

end BucketSortVerification

end Papers.arxiv_2402_05560
