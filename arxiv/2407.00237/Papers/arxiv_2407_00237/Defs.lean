module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ZMod.Defs
public import PaperLib.Combinatorics.GraphMinor.CliqueSum
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Core Definitions for `arXiv:2407.00237`

Core mathematical definitions and foundational API for Chauhan, Datta, Gupta, and Sharma,
*The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs* (`arXiv:2407.00237`).

## Main definitions

* `Papers.arxiv_2407_00237.pathParity`, `HasParityPath`, `EvenPath`, `OddPath`,
  `isDipath_one_le_length`: parity of a simple directed path (`Digraph.IsDipath`) and the
  `EvenPath` decision predicate.
* `Papers.arxiv_2407_00237.underlyingGraph`, `addCliqueAndApex`, `TerminalsOnCommonFace`:
  underlying undirected simple graph and canonical topological common-face condition via
  `SimpleGraph.IsTopologicallyPlanar`.
* `Papers.arxiv_2407_00237.dirAmalg`: amalgamation (directed clique-sum) of two digraphs along
  shared terminal embeddings, matching `main.tex:469-479` and bridging to
  `SimpleGraph.cliqueSum`.
* `Papers.arxiv_2407_00237.ParityConfig`, `parityConfigOf`, `IsParityMimickingNetwork`,
  `IsRealizable`, `IsAlgebraicallyValid`, `IsBadPair`, `IsBadEntry`, `badKernel`,
  `closureLiteral`, `closureRepaired`: 3-terminal parity configurations, mimicking networks, bad
  pairs, bad kernels, and closures (`main.tex:715-754`, `1805-1840`).
* `Papers.arxiv_2407_00237.IsThreeDPTP`, `HasThreeDPTP`: the 3-disjoint paths with total parity
  problem (`main.tex:996-1001`).
* `Papers.arxiv_2407_00237.HasOLSFSwitch`, `ListSuperface`, `ListSuperface.IsSimpleIn`:
  odd list superface and switch definitions for Appendix A.1 (`main.tex:1247-1262`, `1345-1362`).
* `Papers.arxiv_2407_00237.SnapshotSpec`: potential snapshots for Phase II (`main.tex:1093-1124`).
* `Papers.arxiv_2407_00237.intStraightDrawingValid`: decidable integer certificate for
  straight-line planar drawings (`SimpleGraph.IsPlanarDrawing`) in `ℂ`.
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

/-! ### 1. Directed paths, parities, and underlying undirected graphs -/

section DipathParity

variable {V : Type*}

/-- Parity (modulo `2`) of the edge-length of a vertex-list path `p` (a path on `k + 1` vertices
has `k` edges, hence parity `(p.length - 1 : ℕ) : ZMod 2`). -/
@[expose] def pathParity (p : List V) : ZMod 2 :=
  ((p.length - 1 : ℕ) : ZMod 2)

/-- Length formula for `pathParity`. -/
theorem pathParity_eq_length (p : List V) : pathParity p = ((p.length - 1 : ℕ) : ZMod 2) := rfl

@[simp]
theorem pathParity_nil : pathParity ([] : List V) = 0 := rfl

@[simp]
theorem pathParity_singleton (a : V) : pathParity [a] = 0 := rfl

/-- `G` contains a simple directed path from `s` to `t` of parity `p : ZMod 2`. -/
@[expose] def HasParityPath (G : Digraph V) (s t : V) (p : ZMod 2) : Prop :=
  ∃ P : List V, G.IsDipath s t P ∧ pathParity P = p

/-- `EvenPath`: existence of a simple directed path of even length from `s` to `t`. -/
@[expose] def EvenPath (G : Digraph V) (s t : V) : Prop :=
  HasParityPath G s t 0

/-- `OddPath`: existence of a simple directed path of odd length from `s` to `t`. -/
@[expose] def OddPath (G : Digraph V) (s t : V) : Prop :=
  HasParityPath G s t 1

/-- The underlying undirected simple graph of a digraph `G` (`main.tex:257-259`): distinct vertices
`u ≠ v` are adjacent iff `(u, v)` or `(v, u)` is a directed arc of `G`. -/
@[expose] def underlyingGraph (G : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ G.Adj v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Reversing all arcs of a digraph `G`. -/
@[expose] def reverseDigraph (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

/-- Induced subdigraph obtained by deleting a vertex `v` from `G`. -/
@[expose] def deleteVertex (G : Digraph V) (v : V) : Digraph V where
  Adj x y := x ≠ v ∧ y ≠ v ∧ G.Adj x y

/-- Induced subdigraph obtained by restricting arcs to a vertex set `S`. -/
@[expose] def restrictDigraph (G : Digraph V) (S : Set V) : Digraph V where
  Adj x y := x ∈ S ∧ y ∈ S ∧ G.Adj x y

@[simp]
theorem underlyingGraph_adj {G : Digraph V} {u v : V} :
    (underlyingGraph G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) :=
  Iff.rfl

@[simp]
theorem reverseDigraph_adj {G : Digraph V} {u v : V} :
    (reverseDigraph G).Adj u v ↔ G.Adj v u :=
  Iff.rfl

@[simp]
theorem deleteVertex_adj {G : Digraph V} {v x y : V} :
    (deleteVertex G v).Adj x y ↔ x ≠ v ∧ y ≠ v ∧ G.Adj x y :=
  Iff.rfl

@[simp]
theorem restrictDigraph_adj {G : Digraph V} {S : Set V} {x y : V} :
    (restrictDigraph G S).Adj x y ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y :=
  Iff.rfl

/-- Every simple directed path is nonempty. -/
theorem isDipath_ne_nil {G : Digraph V} {s t : V} {P : List V} (hP : G.IsDipath s t P) :
    P ≠ [] := by
  intro h
  have := hP.2.1
  simp [h] at this

/-- Every simple directed path has length at least `1`. -/
theorem isDipath_one_le_length {G : Digraph V} {s t : V} {P : List V} (hP : G.IsDipath s t P) :
    1 ≤ P.length :=
  List.length_pos_of_ne_nil (isDipath_ne_nil hP)

/-- The start vertex belongs to the path. -/
theorem isDipath_start_mem {G : Digraph V} {s t : V} {P : List V} (hP : G.IsDipath s t P) :
    s ∈ P :=
  List.mem_of_head? hP.2.1

/-- The end vertex belongs to the path. -/
theorem isDipath_end_mem {G : Digraph V} {s t : V} {P : List V} (hP : G.IsDipath s t P) :
    t ∈ P :=
  List.mem_of_getLast? hP.2.2.1

/-- A trivial single-vertex dipath `[s]` from `s` to `s` has even parity `0`. -/
theorem isDipath_singleton (G : Digraph V) (s : V) : G.IsDipath s s [s] :=
  ⟨List.nodup_singleton s, rfl, rfl, List.isChain_singleton s⟩

/-- A single arc `G.Adj s t` with `s ≠ t` gives a simple dipath `[s, t]` of odd parity `1`. -/
theorem isDipath_pair {G : Digraph V} {s t : V} (hne : s ≠ t) (h : G.Adj s t) :
    G.IsDipath s t [s, t] :=
  ⟨by simp [hne], rfl, rfl, by simp [h]⟩

/-- Monotonicity of `IsDipath` under subdigraph inclusion. -/
theorem isDipath_mono {G H : Digraph V} (hle : ∀ ⦃u v⦄, G.Adj u v → H.Adj u v)
    {s t : V} {P : List V} (hP : G.IsDipath s t P) : H.IsDipath s t P :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.imp hle⟩

/-- Reversing a dipath gives a dipath in `reverseDigraph G` of the same parity. -/
theorem isDipath_reverse {G : Digraph V} {s t : V} {P : List V} (hP : G.IsDipath s t P) :
    (reverseDigraph G).IsDipath t s P.reverse := by
  refine ⟨List.nodup_reverse.mpr hP.1, ?_, ?_, ?_⟩
  · rw [List.head?_reverse, hP.2.2.1]
  · rw [List.getLast?_reverse, hP.2.1]
  · exact List.isChain_reverse.mpr hP.2.2.2

/-- Reversing a list preserves `pathParity`. -/
@[simp]
theorem pathParity_reverse (P : List V) : pathParity P.reverse = pathParity P := by
  simp [pathParity]

/-- Mapping a dipath along an injective homomorphism produces a dipath of the same parity. -/
theorem isDipath_map {W : Type*} {G : Digraph V} {H : Digraph W} (f : V → W)
    (hf : Function.Injective f) (hadj : ∀ ⦃u v⦄, G.Adj u v → H.Adj (f u) (f v))
    {s t : V} {P : List V} (hP : G.IsDipath s t P) : H.IsDipath (f s) (f t) (P.map f) := by
  refine ⟨hP.1.map hf, ?_, ?_, ?_⟩
  · rw [List.head?_map, hP.2.1]; rfl
  · rw [List.getLast?_map, hP.2.2.1]; rfl
  · exact (List.isChain_map_of_isChain f (fun _ _ h ↦ hadj h) hP.2.2.2)

/-- Mapping preserves `pathParity`. -/
@[simp]
theorem pathParity_map {W : Type*} (f : V → W) (P : List V) :
    pathParity (P.map f) = pathParity P := by
  simp [pathParity]

/-- Splitting a dipath `P` at an internal or endpoint vertex `u ∈ P` yields two dipaths
`P₁` (`s → u`) and `P₂` (`u → t`) whose concatenation reproduces `P` and whose parities sum to
`pathParity P`. -/
theorem isDipath_split_at {G : Digraph V} {s t u : V} {P : List V} (hP : G.IsDipath s t P)
    (hu : u ∈ P) :
    ∃ P₁ P₂ : List V,
      G.IsDipath s u P₁ ∧ G.IsDipath u t P₂ ∧
      P₁ ++ P₂.tail = P ∧
      (∀ x, x ∈ P₁ → x ∈ P₂ → x = u) ∧
      (∀ x, x ∈ P ↔ x ∈ P₁ ∨ x ∈ P₂) ∧
      pathParity P = pathParity P₁ + pathParity P₂ := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
  refine ⟨l₁ ++ [u], u :: l₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnd : (l₁ ++ [u]).Nodup := by
      have := hP.1
      rw [List.nodup_append] at this ⊢
      refine ⟨this.1, List.nodup_singleton u, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb
      rw [hb]
      exact this.2.2 a ha u List.mem_cons_self
    have hhead : (l₁ ++ [u]).head? = some s := by
      cases l₁ with
      | nil => simpa using hP.2.1
      | cons a rest => simpa using hP.2.1
    have hlast : (l₁ ++ [u]).getLast? = some u := by simp
    have hchain : (l₁ ++ [u]).IsChain G.Adj := by
      have hc := hP.2.2.2
      have : l₁ ++ u :: l₂ = (l₁ ++ [u]) ++ l₂ := by simp
      rw [this] at hc
      exact hc.left_of_append
    exact ⟨hnd, hhead, hlast, hchain⟩
  · have hnd : (u :: l₂).Nodup := (List.nodup_append.mp hP.1).2.1
    have hhead : (u :: l₂).head? = some u := rfl
    have hlast : (u :: l₂).getLast? = some t := by
      have := hP.2.2.1
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u l₂)] at this
      exact this
    have hchain : (u :: l₂).IsChain G.Adj := hP.2.2.2.right_of_append
    exact ⟨hnd, hhead, hlast, hchain⟩
  · simp
  · intro x hx1 hx2
    have hnd := List.nodup_append.mp hP.1
    simp only [List.mem_append, List.mem_singleton] at hx1
    rcases hx1 with hx1 | rfl
    · exact absurd rfl (hnd.2.2 x hx1 x hx2)
    · rfl
  · intro x
    simp only [List.mem_append, List.mem_cons]
    tauto
  · simp only [pathParity, List.length_append, List.length_cons, List.length_nil]
    have : l₁.length + (l₂.length + 1) - 1 = (l₁.length + 1 - 1) + (l₂.length + 1 - 1) := by omega
    rw [this, Nat.cast_add]

/-- Concatenating two internally disjoint dipaths `P₁` (`s → u`) and `P₂` (`u → t`) produces a
simple dipath `P₁ ++ P₂.tail` from `s` to `t` whose parity is the sum of their parities. -/
theorem isDipath_append_of_inter_eq {G : Digraph V} {s u t : V} {P₁ P₂ : List V}
    (hP₁ : G.IsDipath s u P₁) (hP₂ : G.IsDipath u t P₂)
    (hdisj : ∀ x, x ∈ P₁ → x ∈ P₂ → x = u) :
    G.IsDipath s t (P₁ ++ P₂.tail) ∧
      pathParity (P₁ ++ P₂.tail) = pathParity P₁ + pathParity P₂ := by
  cases hP₂_eq : P₂ with
  | nil => exact absurd hP₂_eq (isDipath_ne_nil hP₂)
  | cons a rest =>
    have hau : a = u := by
      have := hP₂.2.1
      rw [hP₂_eq] at this
      exact Option.some.inj this
    subst a
    have hP₂_nd := hP₂.1
    rw [hP₂_eq, List.nodup_cons] at hP₂_nd
    have hP₁_ne : P₁ ≠ [] := isDipath_ne_nil hP₁
    have hP₁_eq : P₁ = P₁.dropLast ++ [P₁.getLast hP₁_ne] :=
      (List.dropLast_append_getLast hP₁_ne).symm
    have hlast_u : P₁.getLast hP₁_ne = u := by
      have := hP₁.2.2.1
      rw [List.getLast?_eq_some_getLast hP₁_ne] at this
      exact Option.some.inj this
    rw [hlast_u] at hP₁_eq
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.tail_cons, List.nodup_append]
      refine ⟨hP₁.1, hP₂_nd.2, fun x hx1 y hy2 hxy ↦ ?_⟩
      subst hxy
      have hxu : x = u := hdisj x hx1 (by rw [hP₂_eq]; exact List.mem_cons_of_mem u hy2)
      exact hP₂_nd.1 (hxu ▸ hy2)
    · rw [List.head?_append_of_ne_nil _ hP₁_ne]
      exact hP₁.2.1
    · cases rest with
      | nil =>
        simp only [List.tail_cons, List.append_nil]
        have hut : u = t := by
          have := hP₂.2.2.1
          rw [hP₂_eq] at this
          exact Option.some.inj this
        rw [← hut]
        exact hP₁.2.2.1
      | cons b rest' =>
        simp only [List.tail_cons]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b rest')]
        have := hP₂.2.2.1
        rw [hP₂_eq] at this
        simpa using this
    · simp only [List.tail_cons]
      have hc1 := hP₁.2.2.2
      have hc2 := hP₂.2.2.2
      rw [hP₂_eq] at hc2
      rw [hP₁_eq] at hc1 ⊢
      cases rest with
      | nil => simpa using hc1
      | cons b rest' =>
        rw [List.isChain_cons_cons] at hc2
        rw [List.append_assoc, List.singleton_append]
        have hstep : (P₁.dropLast ++ [u]).IsChain G.Adj := hc1
        rw [List.isChain_append]
        refine ⟨hstep.left_of_append, List.isChain_cons_cons.mpr ⟨hc2.1, hc2.2⟩, fun x hx y hy ↦ ?_⟩
        have hx' : x ∈ P₁.dropLast.getLast? := hx
        have hy' : y = u := (Option.some.inj hy).symm
        subst y
        have h1 := List.isChain_append.mp hc1
        exact h1.2.2 x hx' u (by simp)
    · simp only [pathParity, List.length_append, List.tail_cons, List.length_cons]
      have hlen1 := isDipath_one_le_length hP₁
      have : P₁.length + rest.length - 1 = (P₁.length - 1) + (rest.length + 1 - 1) := by omega
      rw [this, Nat.cast_add]

/-- Every walk/list from `s` to `t` whose consecutive pairs are arcs of `G` can be shortened to a
simple dipath `Q` from `s` to `t` whose vertices are a subset of the original list. -/
theorem exists_isDipath_subset_of_isChain {G : Digraph V} {s t : V} :
    ∀ {W : List V}, W.head? = some s → W.getLast? = some t → W.IsChain G.Adj →
      ∃ Q : List V, G.IsDipath s t Q ∧ ∀ x ∈ Q, x ∈ W := by
  intro W
  induction hlen : W.length using Nat.strong_induction_on generalizing W s with
  | ind n ih =>
    intro hhead hlast hchain
    by_cases hnd : W.Nodup
    · exact ⟨W, ⟨hnd, hhead, hlast, hchain⟩, fun _ h ↦ h⟩
    · classical
      cases W with
      | nil => simp at hhead
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        by_cases ha : a ∈ rest
        · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
          have hW' : (a :: l₂).length < n := by
            rw [← hlen]; simp
          have hhead' : (a :: l₂).head? = some a := rfl
          have hlast' : (a :: l₂).getLast? = some t := by
            have hcons : a :: (l₁ ++ a :: l₂) = (a :: l₁) ++ (a :: l₂) := rfl
            rw [hcons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a l₂)] at hlast
            exact hlast
          have hchain' : (a :: l₂).IsChain G.Adj := by
            have hcons : a :: (l₁ ++ a :: l₂) = (a :: l₁) ++ (a :: l₂) := rfl
            rw [hcons] at hchain
            exact hchain.right_of_append
          obtain ⟨Q, hQ, hsub⟩ := ih (a :: l₂).length hW' rfl hhead' hlast' hchain'
          refine ⟨Q, hQ, fun x hx ↦ ?_⟩
          have := hsub x hx
          simp only [List.mem_cons, List.mem_append] at this ⊢
          rcases this with rfl | hx2
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hx2))
        · cases rest with
          | nil => exact absurd (List.nodup_singleton a) hnd
          | cons b rest' =>
            have hchain_b : (b :: rest').IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
            have hab : G.Adj a b := (List.isChain_cons_cons.mp hchain).1
            have hlast_b : (b :: rest').getLast? = some t := by
              simpa using hlast
            have hlen_b : (b :: rest').length < n := by rw [← hlen]; simp
            obtain ⟨Q, hQ, hsub⟩ := ih (b :: rest').length hlen_b rfl rfl hlast_b hchain_b
            have haQ : a ∉ Q := fun h ↦ ha (hsub a h)
            have hQ_eq : ∃ restQ, Q = b :: restQ := by
              cases Q with
              | nil => exact absurd rfl (isDipath_ne_nil hQ)
              | cons c restQ =>
                have hc : c = b := Option.some.inj hQ.2.1
                subst hc; exact ⟨restQ, rfl⟩
            obtain ⟨restQ, rfl⟩ := hQ_eq
            refine ⟨a :: b :: restQ, ⟨List.nodup_cons.mpr ⟨haQ, hQ.1⟩, rfl, ?_, ?_⟩, ?_⟩
            · simpa using hQ.2.2.1
            · exact List.isChain_cons_cons.mpr ⟨hab, hQ.2.2.2⟩
            · intro x hx
              simp only [List.mem_cons] at hx ⊢
              rcases hx with rfl | hx'
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons.mp (hsub x (List.mem_cons.mpr hx')))

/-- A simple dipath in `deleteVertex G v` is exactly a simple dipath in `G` that avoids `v`
(whenever `s ≠ v`). -/
theorem isDipath_deleteVertex_iff {G : Digraph V} {v s t : V} (hs : s ≠ v)
    {P : List V} :
    (deleteVertex G v).IsDipath s t P ↔ G.IsDipath s t P ∧ v ∉ P := by
  constructor
  · intro hP
    refine ⟨isDipath_mono (fun _ _ (h : (deleteVertex G v).Adj _ _) ↦ h.2.2) hP, ?_⟩
    intro hv
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
    cases l₁ with
    | nil =>
      have : v = s := Option.some.inj hP.2.1
      exact hs this.symm
    | cons a rest =>
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil a rest
      have hsplit : a :: rest = (a :: rest).dropLast ++ [(a :: rest).getLast hne] :=
        (List.dropLast_append_getLast hne).symm
      set last := (a :: rest).getLast hne
      have hstep : (a :: rest).dropLast ++ [last, v] ++ l₂ = a :: rest ++ v :: l₂ := by
        rw [List.append_assoc, show [last, v] ++ l₂ = [last] ++ (v :: l₂) from rfl,
          ← List.append_assoc, ← hsplit]
      have hchain' : ((a :: rest).dropLast ++ [last, v] ++ l₂).IsChain (deleteVertex G v).Adj := by
        simpa [hstep] using hP.2.2.2
      have hsub : ([last, v] : List V).IsChain (deleteVertex G v).Adj :=
        hchain'.left_of_append.right_of_append
      exact (List.isChain_cons_cons.mp hsub).1.2.1 rfl
  · rintro ⟨hP, hv⟩
    refine ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩
    rw [Digraph.isChain_iff_forall_mem_zip_tail]
    intro e he
    have hadj := Digraph.isChain_iff_forall_mem_zip_tail.mp hP.2.2.2 e he
    have hm1 : e.1 ∈ P := List.of_mem_zip he |>.1
    have hm2 : e.2 ∈ P := List.mem_of_mem_tail (List.of_mem_zip he |>.2)
    exact ⟨fun h ↦ hv (h ▸ hm1), fun h ↦ hv (h ▸ hm2), hadj⟩

end DipathParity

/-! ### 2. Topological common-face condition, integer straight-line drawings, and clique-sums -/

section PlanarityAndCliqueSum

variable {V : Type*}

/-- Extending an undirected graph `G` with the virtual triangle on `{v₁, v₂, v₃}` together with a
fresh apex vertex `none` adjacent to `{some v₁, some v₂, some v₃}`. A planar drawing of this
graph witnesses that `G` (together with the virtual clique on `{v₁, v₂, v₃}`) admits a planar
embedding with `v₁, v₂, v₃` on a common face (`main.tex:516-520`, `905-906`). -/
@[expose] def addCliqueAndApex (G : SimpleGraph V) (v₁ v₂ v₃ : V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | none, some u => u = v₁ ∨ u = v₂ ∨ u = v₃
    | some u, none => u = v₁ ∨ u = v₂ ∨ u = v₃
    | some u, some w =>
      u ≠ w ∧ (G.Adj u w ∨ ((u = v₁ ∨ u = v₂ ∨ u = v₃) ∧ (w = v₁ ∨ w = v₂ ∨ w = v₃)))
    | none, none => False
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.imp SimpleGraph.Adj.symm (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)⟩⟩
  loopless := ⟨by rintro (_ | a) h <;> [exact h; exact h.1 rfl]⟩

theorem addCliqueAndApex_adj_none_none (G : SimpleGraph V) (v₁ v₂ v₃ : V) :
    (addCliqueAndApex G v₁ v₂ v₃).Adj none none ↔ False := Iff.rfl

theorem addCliqueAndApex_adj_none_some (G : SimpleGraph V) (v₁ v₂ v₃ u : V) :
    (addCliqueAndApex G v₁ v₂ v₃).Adj none (some u) ↔ u = v₁ ∨ u = v₂ ∨ u = v₃ := Iff.rfl

theorem addCliqueAndApex_adj_some_none (G : SimpleGraph V) (v₁ v₂ v₃ u : V) :
    (addCliqueAndApex G v₁ v₂ v₃).Adj (some u) none ↔ u = v₁ ∨ u = v₂ ∨ u = v₃ := Iff.rfl

theorem addCliqueAndApex_adj_some_some (G : SimpleGraph V) (v₁ v₂ v₃ u w : V) :
    (addCliqueAndApex G v₁ v₂ v₃).Adj (some u) (some w) ↔
      u ≠ w ∧ (G.Adj u w ∨ ((u = v₁ ∨ u = v₂ ∨ u = v₃) ∧ (w = v₁ ∨ w = v₂ ∨ w = v₃))) := Iff.rfl

/-- Three vertices `v₁, v₂, v₃` of `G` lie on a common face of a planar embedding of `G` (along
with virtual clique edges on `{v₁, v₂, v₃}`), formalized via topological planarity of
`addCliqueAndApex G v₁ v₂ v₃`. -/
@[expose] def TerminalsOnCommonFace (G : SimpleGraph V) (v₁ v₂ v₃ : V) : Prop :=
  (addCliqueAndApex G v₁ v₂ v₃).IsTopologicallyPlanar

/-- If `v₁, v₂, v₃` lie on a common face of `G`, then `G` itself is topologically planar. -/
theorem TerminalsOnCommonFace.isTopologicallyPlanar {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    (h : TerminalsOnCommonFace G v₁ v₂ v₃) : G.IsTopologicallyPlanar := by
  let c : Copy G (addCliqueAndApex G v₁ v₂ v₃) :=
    ⟨{ toFun := some
       map_rel' := fun hadj ↦ ⟨hadj.ne, Or.inl hadj⟩ },
     Option.some_injective V⟩
  exact c.isTopologicallyPlanar h

/-- Monotonicity of `TerminalsOnCommonFace` under subgraphs. -/
theorem TerminalsOnCommonFace.mono {H G : SimpleGraph V} (hle : H ≤ G) {v₁ v₂ v₃ : V}
    (h : TerminalsOnCommonFace G v₁ v₂ v₃) : TerminalsOnCommonFace H v₁ v₂ v₃ := by
  refine SimpleGraph.IsTopologicallyPlanar.mono ?_ h
  rintro (a | a) (b | b) hab
  · exact hab
  · exact hab
  · exact hab
  · exact ⟨hab.1, hab.2.imp (fun h' ↦ hle h') id⟩

/-- Permuting the three terminals preserves `TerminalsOnCommonFace`. -/
theorem TerminalsOnCommonFace.perm {G : SimpleGraph V} {v₁ v₂ v₃ w₁ w₂ w₃ : V}
    (hset : ∀ x, (x = w₁ ∨ x = w₂ ∨ x = w₃) ↔ (x = v₁ ∨ x = v₂ ∨ x = v₃))
    (h : TerminalsOnCommonFace G v₁ v₂ v₃) : TerminalsOnCommonFace G w₁ w₂ w₃ := by
  have heq : addCliqueAndApex G w₁ w₂ w₃ = addCliqueAndApex G v₁ v₂ v₃ := by
    ext x y
    cases x <;> cases y <;> simp [addCliqueAndApex, hset]
  rwa [TerminalsOnCommonFace, heq]

/-- Transporting `TerminalsOnCommonFace` along a graph isomorphism. -/
theorem TerminalsOnCommonFace.of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v₁ v₂ v₃ : V} (h : TerminalsOnCommonFace G v₁ v₂ v₃) :
    TerminalsOnCommonFace H (e v₁) (e v₂) (e v₃) := by
  let eo : addCliqueAndApex G v₁ v₂ v₃ ≃g addCliqueAndApex H (e v₁) (e v₂) (e v₃) :=
    { toEquiv := Equiv.optionCongr e.toEquiv
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · simp [addCliqueAndApex]
        · simp [addCliqueAndApex, e.injective.eq_iff]
        · simp [addCliqueAndApex, e.injective.eq_iff]
        · simp [addCliqueAndApex, e.injective.eq_iff, e.map_rel_iff] }
  exact (eo.isTopologicallyPlanar_iff).mp h

/-- Adding a single degree-`2` vertex parallel to an existing edge `u - v` in `G` (represented on
`Option V`, where `none` is adjacent only to `some u` and `some v`). -/
@[expose] def addParallelSubdiv (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | none, some w => w = u ∨ w = v
    | some w, none => w = u ∨ w = v
    | some a, some b => G.Adj a b
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h <;> [exact h; exact h; exact h; exact SimpleGraph.Adj.symm h]⟩
  loopless := ⟨by rintro (_ | a) h <;> [exact h; exact G.loopless.irrefl a h]⟩

theorem addParallelSubdiv_adj_none_none (G : SimpleGraph V) (u v : V) :
    (addParallelSubdiv G u v).Adj none none ↔ False := Iff.rfl

theorem addParallelSubdiv_adj_none_some (G : SimpleGraph V) (u v w : V) :
    (addParallelSubdiv G u v).Adj none (some w) ↔ w = u ∨ w = v := Iff.rfl

theorem addParallelSubdiv_adj_some_none (G : SimpleGraph V) (u v w : V) :
    (addParallelSubdiv G u v).Adj (some w) none ↔ w = u ∨ w = v := Iff.rfl

theorem addParallelSubdiv_adj_some_some (G : SimpleGraph V) (u v a b : V) :
    (addParallelSubdiv G u v).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

/-- Adding a degree-`2` vertex parallel to an existing edge `G.Adj u v` preserves `IsWagnerPlanar`
(no `K₅` or `K_{3,3}` minor). -/
theorem isWagnerPlanar_addParallelSubdiv {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hG : G.IsWagnerPlanar) : (addParallelSubdiv G u v).IsWagnerPlanar := by
  have hno : ∀ {W : Type} (H : SimpleGraph W),
      (∀ w : W, ∃ N : Finset W, 3 ≤ N.card ∧ ∀ w' ∈ N, H.Adj w w') →
      IsMinor H (addParallelSubdiv G u v) → IsMinor H G := by
    intro W H hdeg hminor
    classical
    obtain ⟨B, hB⟩ := hminor
    let B' : W → Set V := fun w ↦ {x : V | some x ∈ B w}
    have hne : ∀ w : W, (B' w).Nonempty := by
      intro w
      obtain ⟨z, hz⟩ := hB.nonempty w
      cases z with
      | some x => exact ⟨x, hz⟩
      | none =>
        by_contra hempty
        have hB_eq : B w = {none} := by
          ext y
          cases y with
          | none => simpa using hz
          | some x =>
            simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false]
            intro hx
            exact hempty ⟨x, hx⟩
        have hhit : ∀ w' : W, H.Adj w w' → some u ∈ B w' ∨ some v ∈ B w' := by
          intro w' hw'
          obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hw'
          rw [hB_eq, Set.mem_singleton_iff] at ha
          subst ha
          cases b with
          | none => exact absurd hab (by simp [addParallelSubdiv])
          | some y =>
            rcases hab with rfl | rfl
            · exact Or.inl hb
            · exact Or.inr hb
        obtain ⟨N, h3, hN⟩ := hdeg w
        have hcard2 : (Finset.univ : Finset (Fin 2)).card < N.card := by simp; omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hne12, hfeq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard2
            (f := fun w' ↦ if some u ∈ B w' then (0 : Fin 2) else 1)
            (fun _ _ ↦ Finset.mem_univ _)
        have ha₁ := hN w₁ hw₁
        have ha₂ := hN w₂ hw₂
        by_cases hu1 : some u ∈ B w₁
        · simp only [hu1, ↓reduceIte] at hfeq
          have hu2 : some u ∈ B w₂ := by
            by_contra hnu2
            simp [hnu2] at hfeq
          exact Set.disjoint_left.mp (hB.disjoint hne12) hu1 hu2
        · simp only [hu1, ↓reduceIte] at hfeq
          have hv1 : some v ∈ B w₁ := (hhit w₁ ha₁).resolve_left hu1
          have hu2 : some u ∉ B w₂ := by
            intro hu2; simp [hu2] at hfeq
          have hv2 : some v ∈ B w₂ := (hhit w₂ ha₂).resolve_left hu2
          exact Set.disjoint_left.mp (hB.disjoint hne12) hv1 hv2
    have hconn : ∀ w : W, (G.induce (B' w)).Connected := by
      intro w
      have : Nonempty (B' w) := ⟨⟨(hne w).choose, (hne w).choose_spec⟩⟩
      refine SimpleGraph.Connected.mk ?_
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨p⟩ := (hB.connected w).preconnected ⟨some x, hx⟩ ⟨some y, hy⟩
      have hwalk : ∀ n : ℕ, ∀ {a b : B w} (q : ((addParallelSubdiv G u v).induce (B w)).Walk a b),
          q.length = n → ∀ {xa xb : V} (ha : a.1 = some xa) (hb : b.1 = some xb),
          (G.induce (B' w)).Reachable ⟨xa, by simp [B', ← ha]⟩
            ⟨xb, by simp [B', ← hb]⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro a b q hlen xa xb ha hb
          cases q with
          | nil =>
            have hEq : xa = xb := Option.some.inj (ha.symm.trans hb)
            subst hEq
            exact SimpleGraph.Reachable.refl _
          | @cons _ c _ hab rest =>
            cases hc_eq : c.1 with
            | some xc =>
              have hadj_ac : G.Adj xa xc := by
                have hab' : (addParallelSubdiv G u v).Adj a.1 c.1 := hab
                rwa [ha, hc_eq] at hab'
              have hxc : xc ∈ B' w := by simp [B', ← hc_eq]
              have hstep : (G.induce (B' w)).Adj ⟨xa, by simp [B', ← ha]⟩ ⟨xc, hxc⟩ := hadj_ac
              have hlt : rest.length < n := by rw [← hlen]; simp
              exact hstep.reachable.trans (ih rest.length hlt rest rfl hc_eq hb)
            | none =>
              cases rest with
              | nil => simp [hb] at hc_eq
              | @cons _ d _ hcd rest' =>
                cases hd_eq : d.1 with
                | none =>
                  have hcd' : (addParallelSubdiv G u v).Adj c.1 d.1 := hcd
                  rw [hc_eq, hd_eq] at hcd'
                  exact absurd hcd' (by simp [addParallelSubdiv])
                | some xd =>
                  have hxa : xa = u ∨ xa = v := by
                    have hab' : (addParallelSubdiv G u v).Adj a.1 c.1 := hab
                    rwa [ha, hc_eq] at hab'
                  have hxd : xd = u ∨ xd = v := by
                    have hcd' : (addParallelSubdiv G u v).Adj c.1 d.1 := hcd
                    rwa [hc_eq, hd_eq] at hcd'
                  have hxd_mem : xd ∈ B' w := by simp [B', ← hd_eq]
                  have h1 : (G.induce (B' w)).Reachable
                      ⟨xa, by simp [B', ← ha]⟩ ⟨xd, hxd_mem⟩ := by
                    rcases hxa with rfl | rfl <;> rcases hxd with rfl | rfl
                    · exact SimpleGraph.Reachable.refl _
                    · exact SimpleGraph.Adj.reachable huv
                    · exact SimpleGraph.Adj.reachable huv.symm
                    · exact SimpleGraph.Reachable.refl _
                  have hlt : rest'.length < n := by rw [← hlen]; simp
                  exact h1.trans (ih rest'.length hlt rest' rfl hd_eq hb)
      exact hwalk p.length p rfl rfl rfl
    have hadj : ∀ ⦃w₁ w₂ : W⦄, H.Adj w₁ w₂ → ∃ x ∈ B' w₁, ∃ y ∈ B' w₂, G.Adj x y := by
      intro w₁ w₂ hw
      obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hw
      cases a with
      | some xa =>
        cases b with
        | some xb => exact ⟨xa, ha, xb, hb, hab⟩
        | none =>
          have hxa : xa = u ∨ xa = v := hab
          obtain ⟨z, hz⟩ := hne w₂
          obtain ⟨p⟩ := (hB.connected w₂).preconnected ⟨none, hb⟩ ⟨some z, hz⟩
          cases p with
          | @cons _ c _ hstep _ =>
            cases hc_eq : c.1 with
            | none =>
              have hstep' : (addParallelSubdiv G u v).Adj none c.1 := hstep
              rw [hc_eq] at hstep'
              exact absurd hstep' (by simp [addParallelSubdiv])
            | some xc =>
              have hxc : xc = u ∨ xc = v := by
                have hstep' : (addParallelSubdiv G u v).Adj none c.1 := hstep
                rwa [hc_eq] at hstep'
              have hxc_mem : xc ∈ B' w₂ := by simp [B', ← hc_eq]
              rcases hxa with rfl | rfl <;> rcases hxc with rfl | rfl
              · exact absurd ha (Set.disjoint_right.mp (hB.disjoint hw.ne) hxc_mem)
              · exact ⟨xa, ha, xc, hxc_mem, huv⟩
              · exact ⟨xa, ha, xc, hxc_mem, huv.symm⟩
              · exact absurd ha (Set.disjoint_right.mp (hB.disjoint hw.ne) hxc_mem)
      | none =>
        cases b with
        | none => exact absurd hab (by simp [addParallelSubdiv])
        | some xb =>
          have hxb : xb = u ∨ xb = v := hab
          obtain ⟨z, hz⟩ := hne w₁
          obtain ⟨p⟩ := (hB.connected w₁).preconnected ⟨none, ha⟩ ⟨some z, hz⟩
          cases p with
          | @cons _ c _ hstep _ =>
            cases hc_eq : c.1 with
            | none =>
              have hstep' : (addParallelSubdiv G u v).Adj none c.1 := hstep
              rw [hc_eq] at hstep'
              exact absurd hstep' (by simp [addParallelSubdiv])
            | some xc =>
              have hxc : xc = u ∨ xc = v := by
                have hstep' : (addParallelSubdiv G u v).Adj none c.1 := hstep
                rwa [hc_eq] at hstep'
              have hxc_mem : xc ∈ B' w₁ := by simp [B', ← hc_eq]
              rcases hxc with rfl | rfl <;> rcases hxb with rfl | rfl
              · exact absurd hxc_mem (Set.disjoint_right.mp (hB.disjoint hw.ne) hb)
              · exact ⟨xc, hxc_mem, xb, hb, huv⟩
              · exact ⟨xc, hxc_mem, xb, hb, huv.symm⟩
              · exact absurd hxc_mem (Set.disjoint_right.mp (hB.disjoint hw.ne) hb)
    refine ⟨B', ⟨hne, hconn, ?_, hadj⟩⟩
    intro w₁ w₂ hne12
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp (hB.disjoint hne12) hx1 hx2
  rw [SimpleGraph.isWagnerPlanar_iff] at hG ⊢
  refine ⟨fun hK5 ↦ hG.1 (hno (completeGraph (Fin 5)) ?_ hK5),
    fun hK33 ↦ hG.2 (hno (completeBipartiteGraph (Fin 3) (Fin 3)) ?_ hK33)⟩
  · intro w
    refine ⟨Finset.univ.erase w, ?_, fun w' hw' ↦ (Finset.mem_erase.mp hw').1.symm⟩
    simp
  · rintro (w | w)
    · refine ⟨Finset.univ.image Sum.inr, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
      · intro w' hw'
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw'
        exact Or.inl ⟨rfl, rfl⟩
    · refine ⟨Finset.univ.image Sum.inl, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp
      · intro w' hw'
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw'
        exact Or.inr ⟨rfl, rfl⟩

/-- Adding a parallel degree-`2` vertex on an existing edge preserves `IsWagnerPlanar` (and hence
planarity on finite graphs). -/
theorem isWagnerPlanar_addParallelSubdiv_of_le {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hG : G.IsWagnerPlanar) : (addParallelSubdiv G u v).IsWagnerPlanar :=
  isWagnerPlanar_addParallelSubdiv huv hG

/-- Integer orientation determinant `(b - a) × (c - a)` for three integer grid points. -/
@[expose] def intOrient (ax ay bx by_ cx cy : ℤ) : ℤ :=
  (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)

/-- Decidable check that point `(cx, cy)` does not lie in the open segment from `(ax, ay)` to
`(bx, by_)`. -/
@[expose] def intNotOnOpenSeg (ax ay bx by_ cx cy : ℤ) : Bool :=
  decide (intOrient ax ay bx by_ cx cy ≠ 0 ∨
    (cx - ax) * (bx - ax) + (cy - ay) * (by_ - ay) ≤ 0 ∨
    (cx - bx) * (ax - bx) + (cy - by_) * (ay - by_) ≤ 0)

/-- Decidable check that the open segments `(a, b)` and `(c, d)` are disjoint, assuming no endpoint
lies on the opposite open segment. -/
@[expose] def intOpenSegsDisjoint (ax ay bx by_ cx cy dx dy : ℤ) : Bool :=
  let o1 := intOrient ax ay bx by_ cx cy
  let o2 := intOrient ax ay bx by_ dx dy
  let o3 := intOrient cx cy dx dy ax ay
  let o4 := intOrient cx cy dx dy bx by_
  if o1 == 0 && o2 == 0 then
    decide (max (min ax bx) (min cx dx) ≥ min (max ax bx) (max cx dx) ∧
            max (min ay by_) (min cy dy) ≥ min (max ay by_) (max cy dy))
  else
    decide (¬ (o1 * o2 < 0 ∧ o3 * o4 < 0))

/-- Decidable certificate that integer coordinates `(px, py)` give a valid straight-line planar
drawing of `G : SimpleGraph (Fin n)` in `ℂ`. -/
@[expose] def intStraightDrawingValid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (px py : Fin n → ℤ) : Bool :=
  (List.finRange n).all (fun i ↦ (List.finRange n).all (fun j ↦
    if i = j then true else decide (px i ≠ px j ∨ py i ≠ py j))) &&
  (List.finRange n).all (fun u ↦ (List.finRange n).all (fun v ↦
    if G.Adj u v then
      (List.finRange n).all (fun w ↦
        intNotOnOpenSeg (px u) (py u) (px v) (py v) (px w) (py w))
    else true)) &&
  (List.finRange n).all (fun u ↦ (List.finRange n).all (fun v ↦
    (List.finRange n).all (fun u' ↦ (List.finRange n).all (fun v' ↦
      if G.Adj u v ∧ G.Adj u' v' ∧ s(u, v) ≠ s(u', v') then
        intOpenSegsDisjoint (px u) (py u) (px v) (py v) (px u') (py u') (px v') (py v')
      else true))))

/-- Straight-line continuous path from `z` to `w` in `ℂ`. -/
noncomputable def complexSegment (z w : ℂ) : _root_.Path z w where
  toFun t := (1 - (t : ℝ)) • z + (t : ℝ) • w
  continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

@[simp]
theorem complexSegment_re (z w : ℂ) (t : unitInterval) :
    (complexSegment z w t).re = (1 - (t : ℝ)) * z.re + (t : ℝ) * w.re := by
  simp [complexSegment]

@[simp]
theorem complexSegment_im (z w : ℂ) (t : unitInterval) :
    (complexSegment z w t).im = (1 - (t : ℝ)) * z.im + (t : ℝ) * w.im := by
  simp [complexSegment]

private lemma mul_neg_of_conv_eq_zero {a b s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : a ≠ 0)
    (h : a * (1 - s) + b * s = 0) : a * b < 0 := by
  have h1 : (a * b) * s = -(a ^ 2 * (1 - s)) := by
    have hb : b * s = -(a * (1 - s)) := by linarith
    calc (a * b) * s = a * (b * s) := by ring
      _ = a * -(a * (1 - s)) := by rw [hb]
      _ = -(a ^ 2 * (1 - s)) := by ring
  have hpos : 0 < a ^ 2 * (1 - s) := mul_pos (sq_pos_of_ne_zero ha) (sub_pos.mpr hs1)
  have hneg : (a * b) * s < 0 := by linarith
  by_contra hge
  exact absurd hneg (not_lt.mpr (mul_nonneg (le_of_not_gt hge) hs0.le))

private lemma real_orient_eq (ax ay bx by_ cx cy : ℤ) :
    ((intOrient ax ay bx by_ cx cy : ℤ) : ℝ) =
      ((bx : ℝ) - ax) * ((cy : ℝ) - ay) - ((by_ : ℝ) - ay) * ((cx : ℝ) - ax) := by
  simp [intOrient]

private lemma point_not_on_open_segment_of_ne {ax ay bx by_ cx cy : ℤ}
    (hne : ax ≠ bx ∨ ay ≠ by_)
    (h : intNotOnOpenSeg ax ay bx by_ cx cy = true) :
    (⟨(cx : ℝ), (cy : ℝ)⟩ : ℂ) ∉
      complexSegment (⟨(ax : ℝ), (ay : ℝ)⟩ : ℂ) (⟨(bx : ℝ), (by_ : ℝ)⟩ : ℂ) ''
        Set.Ioo (0 : unitInterval) 1 := by
  simp only [intNotOnOpenSeg, decide_eq_true_eq] at h
  rintro ⟨t, ⟨ht0, ht1⟩, hEq⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0
  have ht1' : (t : ℝ) < 1 := ht1
  have hre := congrArg Complex.re hEq
  have him := congrArg Complex.im hEq
  simp only [complexSegment_re, complexSegment_im] at hre him
  have hdx : (cx : ℝ) - ax = (t : ℝ) * ((bx : ℝ) - ax) := by linarith
  have hdy : (cy : ℝ) - ay = (t : ℝ) * ((by_ : ℝ) - ay) := by linarith
  have hdx2 : (cx : ℝ) - bx = (1 - (t : ℝ)) * ((ax : ℝ) - bx) := by linarith
  have hdy2 : (cy : ℝ) - by_ = (1 - (t : ℝ)) * ((ay : ℝ) - by_) := by linarith
  have hpos : 0 < ((bx : ℝ) - ax) ^ 2 + ((by_ : ℝ) - ay) ^ 2 := by
    rcases hne with hx | hy
    · have : (bx : ℝ) - ax ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.symm)
      positivity
    · have : (by_ : ℝ) - ay ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy.symm)
      positivity
  rcases h with hor | hdot1 | hdot2
  · have hor' : ((intOrient ax ay bx by_ cx cy : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hor
    rw [real_orient_eq, hdx, hdy] at hor'
    exact hor' (by ring)
  · have hd : (((cx - ax) * (bx - ax) + (cy - ay) * (by_ - ay) : ℤ) : ℝ) ≤ 0 :=
      Int.cast_nonpos.mpr hdot1
    push_cast at hd
    rw [hdx, hdy] at hd
    nlinarith
  · have hd : (((cx - bx) * (ax - bx) + (cy - by_) * (ay - by_) : ℤ) : ℝ) ≤ 0 :=
      Int.cast_nonpos.mpr hdot2
    push_cast at hd
    rw [hdx2, hdy2] at hd
    nlinarith

/-- Soundness of the decidable straight-line planar drawing certificate
`intStraightDrawingValid`: produces a genuine `SimpleGraph.IsPlanarDrawing` in `ℂ`. -/
theorem isPlanarDrawing_of_intStraightDrawingValid {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {px py : Fin n → ℤ} (hv : intStraightDrawingValid G px py = true) :
    G.IsPlanarDrawing (fun i ↦ ⟨(px i : ℝ), (py i : ℝ)⟩)
      (fun u v _ ↦ complexSegment ⟨(px u : ℝ), (py u : ℝ)⟩ ⟨(px v : ℝ), (py v : ℝ)⟩) := by
  simp only [intStraightDrawingValid, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies] at hv
  obtain ⟨⟨hinj_b, hnoton_b⟩, hdisj_b⟩ := hv
  have hinj_int : ∀ i j : Fin n, i ≠ j → px i ≠ px j ∨ py i ≠ py j := by
    intro i j hne
    have h := hinj_b i j
    simp only [hne, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  have hinj : Function.Injective (fun i : Fin n ↦ (⟨(px i : ℝ), (py i : ℝ)⟩ : ℂ)) := by
    intro i j hij
    by_contra hne
    have hre : (px i : ℝ) = px j := congrArg Complex.re hij
    have him : (py i : ℝ) = py j := congrArg Complex.im hij
    rcases hinj_int i j hne with hx | hy
    · exact hx (Int.cast_injective hre)
    · exact hy (Int.cast_injective him)
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨hinj, ?_, ?_, ?_, ?_⟩
  · intro u v hadj t₁ t₂ hEq
    have hre := congrArg Complex.re hEq
    have him := congrArg Complex.im hEq
    simp only [complexSegment_re, complexSegment_im] at hre him
    apply Subtype.ext
    rcases hinj_int u v hadj.ne with hx | hy
    · have hx' : (px v : ℝ) - px u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.symm)
      have : ((t₁ : ℝ) - t₂) * ((px v : ℝ) - px u) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx')
    · have hy' : (py v : ℝ) - py u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy.symm)
      have : ((t₁ : ℝ) - t₂) * ((py v : ℝ) - py u) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hy')
  · intro u v _
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨unitInterval.symm t, ?_⟩
      apply Complex.ext <;> simp [unitInterval.coe_symm_eq] <;> ring
    · rintro ⟨t, rfl⟩
      refine ⟨unitInterval.symm t, ?_⟩
      apply Complex.ext <;> simp [unitInterval.coe_symm_eq] <;> ring
  · intro u v hadj w
    have h := hnoton_b u v
    simp only [hadj, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h
    exact point_not_on_open_segment_of_ne (hinj_int u v hadj.ne) (h w)
  · intro u v u' v' hadj hadj' hne
    rw [Set.disjoint_left]
    rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩ ⟨s, ⟨hs0, hs1⟩, hEq⟩
    have ht0' : (0 : ℝ) < t := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    have hs0' : (0 : ℝ) < s := hs0
    have hs1' : (s : ℝ) < 1 := hs1
    have hre := congrArg Complex.re hEq
    have him := congrArg Complex.im hEq
    simp only [complexSegment_re, complexSegment_im] at hre him
    have hd := hdisj_b u v u' v'
    simp only [hadj, hadj', eq_true hne, and_self, ↓reduceIte, intOpenSegsDisjoint] at hd
    set o1 := intOrient (px u) (py u) (px v) (py v) (px u') (py u')
    set o2 := intOrient (px u) (py u) (px v) (py v) (px v') (py v')
    set o3 := intOrient (px u') (py u') (px v') (py v') (px u) (py u)
    set o4 := intOrient (px u') (py u') (px v') (py v') (px v) (py v)
    have h12 : (o1 : ℝ) * (1 - (s : ℝ)) + (o2 : ℝ) * (s : ℝ) = 0 := by
      rw [real_orient_eq, real_orient_eq]
      have hid : (((px v : ℝ) - px u) * ((py u' : ℝ) - py u) -
          ((py v : ℝ) - py u) * ((px u' : ℝ) - px u)) * (1 - (s : ℝ)) +
          (((px v : ℝ) - px u) * ((py v' : ℝ) - py u) -
          ((py v : ℝ) - py u) * ((px v' : ℝ) - px u)) * (s : ℝ) =
          ((px v : ℝ) - px u) * (((1 - (s : ℝ)) * py u' + s * py v') - py u) -
          ((py v : ℝ) - py u) * (((1 - (s : ℝ)) * px u' + s * px v') - px u) := by ring
      rw [hid, hre, him]
      ring
    have h34 : (o3 : ℝ) * (1 - (t : ℝ)) + (o4 : ℝ) * (t : ℝ) = 0 := by
      rw [real_orient_eq, real_orient_eq]
      have hid : (((px v' : ℝ) - px u') * ((py u : ℝ) - py u') -
          ((py v' : ℝ) - py u') * ((px u : ℝ) - px u')) * (1 - (t : ℝ)) +
          (((px v' : ℝ) - px u') * ((py v : ℝ) - py u') -
          ((py v' : ℝ) - py u') * ((px v : ℝ) - px u')) * (t : ℝ) =
          ((px v' : ℝ) - px u') * (((1 - (t : ℝ)) * py u + t * py v) - py u') -
          ((py v' : ℝ) - py u') * (((1 - (t : ℝ)) * px u + t * px v) - px u') := by ring
      rw [hid, ← hre, ← him]
      ring
    by_cases hcol : o1 = 0 ∧ o2 = 0
    · simp only [hcol.1, hcol.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        decide_eq_true_eq] at hd
      have hmx : (max (min (px u) (px v)) (min (px u') (px v')) : ℝ) ≥
          (min (max (px u) (px v)) (max (px u') (px v')) : ℝ) := by exact_mod_cast hd.1
      have hmy : (max (min (py u) (py v)) (min (py u') (py v')) : ℝ) ≥
          (min (max (py u) (py v)) (max (py u') (py v')) : ℝ) := by exact_mod_cast hd.2
      rcases hinj_int u v hadj.ne with hx | hy
      · have hstrict1 : min (px u : ℝ) (px v) < (1 - (t : ℝ)) * px u + t * px v := by
          rcases lt_or_gt_of_ne (show (px u : ℝ) ≠ px v by exact_mod_cast hx) with h | h
          · rw [min_eq_left h.le]; nlinarith
          · rw [min_eq_right h.le]; nlinarith
        have hstrict2 : (1 - (t : ℝ)) * px u + t * px v < max (px u : ℝ) (px v) := by
          rcases lt_or_gt_of_ne (show (px u : ℝ) ≠ px v by exact_mod_cast hx) with h | h
          · rw [max_eq_right h.le]; nlinarith
          · rw [max_eq_left h.le]; nlinarith
        by_cases hx' : px u' = px v'
        · have hnot := hnoton_b u v
          simp only [hadj, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hnot
          have hu'_eq : (⟨(px u' : ℝ), (py u' : ℝ)⟩ : ℂ) =
              complexSegment ⟨(px u : ℝ), (py u : ℝ)⟩ ⟨(px v : ℝ), (py v : ℝ)⟩ t := by
            have hcol1 : ((o1 : ℤ) : ℝ) = 0 := by exact_mod_cast hcol.1
            rw [real_orient_eq] at hcol1
            have hx_eq : (px u' : ℝ) = (1 - (t : ℝ)) * px u + t * px v := by
              have hpx : (px v' : ℝ) = px u' := by exact_mod_cast hx'.symm
              rw [hpx] at hre
              linarith
            have hy_eq : (py u' : ℝ) = (1 - (t : ℝ)) * py u + t * py v := by
              have hne_x : (px v : ℝ) - px u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.symm)
              have h0 : ((px v : ℝ) - px u) *
                  ((py u' : ℝ) - ((1 - (t : ℝ)) * py u + t * py v)) = 0 := by
                rw [hx_eq] at hcol1
                linarith [show ((px v : ℝ) - px u) *
                    ((py u' : ℝ) - ((1 - (t : ℝ)) * py u + t * py v)) =
                    ((px v : ℝ) - px u) * ((py u' : ℝ) - py u) -
                    ((py v : ℝ) - py u) * ((1 - (t : ℝ)) * px u + t * px v - px u) by ring]
              exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne_x)
            apply Complex.ext <;> simp [complexSegment_re, complexSegment_im, hx_eq, hy_eq]
          exact point_not_on_open_segment_of_ne (hinj_int u v hadj.ne) (hnot u')
            ⟨t, ⟨ht0, ht1⟩, hu'_eq.symm⟩
        · have hstrict3 : min (px u' : ℝ) (px v') < (1 - (s : ℝ)) * px u' + s * px v' := by
            rcases lt_or_gt_of_ne (show (px u' : ℝ) ≠ px v' by exact_mod_cast hx') with h | h
            · rw [min_eq_left h.le]; nlinarith
            · rw [min_eq_right h.le]; nlinarith
          have hstrict4 : (1 - (s : ℝ)) * px u' + s * px v' < max (px u' : ℝ) (px v') := by
            rcases lt_or_gt_of_ne (show (px u' : ℝ) ≠ px v' by exact_mod_cast hx') with h | h
            · rw [max_eq_right h.le]; nlinarith
            · rw [max_eq_left h.le]; nlinarith
          have hlt1 : max (min (px u : ℝ) (px v)) (min (px u' : ℝ) (px v')) <
              (1 - (t : ℝ)) * px u + t * px v := max_lt hstrict1 (hre ▸ hstrict3)
          have hlt2 : (1 - (t : ℝ)) * px u + t * px v <
              min (max (px u : ℝ) (px v)) (max (px u' : ℝ) (px v')) :=
            lt_min hstrict2 (hre ▸ hstrict4)
          linarith
      · have hstrict1 : min (py u : ℝ) (py v) < (1 - (t : ℝ)) * py u + t * py v := by
          rcases lt_or_gt_of_ne (show (py u : ℝ) ≠ py v by exact_mod_cast hy) with h | h
          · rw [min_eq_left h.le]; nlinarith
          · rw [min_eq_right h.le]; nlinarith
        have hstrict2 : (1 - (t : ℝ)) * py u + t * py v < max (py u : ℝ) (py v) := by
          rcases lt_or_gt_of_ne (show (py u : ℝ) ≠ py v by exact_mod_cast hy) with h | h
          · rw [max_eq_right h.le]; nlinarith
          · rw [max_eq_left h.le]; nlinarith
        by_cases hy' : py u' = py v'
        · have hnot := hnoton_b u v
          simp only [hadj, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hnot
          have hu'_eq : (⟨(px u' : ℝ), (py u' : ℝ)⟩ : ℂ) =
              complexSegment ⟨(px u : ℝ), (py u : ℝ)⟩ ⟨(px v : ℝ), (py v : ℝ)⟩ t := by
            have hcol1 : ((o1 : ℤ) : ℝ) = 0 := by exact_mod_cast hcol.1
            rw [real_orient_eq] at hcol1
            have hy_eq : (py u' : ℝ) = (1 - (t : ℝ)) * py u + t * py v := by
              have hpy : (py v' : ℝ) = py u' := by exact_mod_cast hy'.symm
              rw [hpy] at him
              linarith
            have hx_eq : (px u' : ℝ) = (1 - (t : ℝ)) * px u + t * px v := by
              have hne_y : (py v : ℝ) - py u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy.symm)
              have h0 : ((py v : ℝ) - py u) *
                  ((px u' : ℝ) - ((1 - (t : ℝ)) * px u + t * px v)) = 0 := by
                rw [hy_eq] at hcol1
                linarith [show ((py v : ℝ) - py u) *
                    ((px u' : ℝ) - ((1 - (t : ℝ)) * px u + t * px v)) =
                    -(((px v : ℝ) - px u) * ((1 - (t : ℝ)) * py u + t * py v - py u) -
                    ((py v : ℝ) - py u) * ((px u' : ℝ) - px u)) by ring]
              exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne_y)
            apply Complex.ext <;> simp [complexSegment_re, complexSegment_im, hx_eq, hy_eq]
          exact point_not_on_open_segment_of_ne (hinj_int u v hadj.ne) (hnot u')
            ⟨t, ⟨ht0, ht1⟩, hu'_eq.symm⟩
        · have hstrict3 : min (py u' : ℝ) (py v') < (1 - (s : ℝ)) * py u' + s * py v' := by
            rcases lt_or_gt_of_ne (show (py u' : ℝ) ≠ py v' by exact_mod_cast hy') with h | h
            · rw [min_eq_left h.le]; nlinarith
            · rw [min_eq_right h.le]; nlinarith
          have hstrict4 : (1 - (s : ℝ)) * py u' + s * py v' < max (py u' : ℝ) (py v') := by
            rcases lt_or_gt_of_ne (show (py u' : ℝ) ≠ py v' by exact_mod_cast hy') with h | h
            · rw [max_eq_right h.le]; nlinarith
            · rw [max_eq_left h.le]; nlinarith
          have hlt1 : max (min (py u : ℝ) (py v)) (min (py u' : ℝ) (py v')) <
              (1 - (t : ℝ)) * py u + t * py v := max_lt hstrict1 (him ▸ hstrict3)
          have hlt2 : (1 - (t : ℝ)) * py u + t * py v <
              min (max (py u : ℝ) (py v)) (max (py u' : ℝ) (py v')) :=
            lt_min hstrict2 (him ▸ hstrict4)
          linarith
    · have hcond : (o1 == 0 && o2 == 0) = false := by
        cases h1 : (o1 == 0) <;> cases h2 : (o2 == 0) <;> simp_all
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hd
      have ho1_ne : (o1 : ℝ) ≠ 0 := by
        intro h0
        have : (o2 : ℝ) * s = 0 := by rw [h0] at h12; linarith
        have ho2 : (o2 : ℝ) = 0 := (mul_eq_zero.mp this).resolve_right hs0'.ne'
        exact hcol ⟨by exact_mod_cast h0, by exact_mod_cast ho2⟩
      have ho12 : o1 * o2 < 0 := by
        exact_mod_cast mul_neg_of_conv_eq_zero hs0' hs1' ho1_ne h12
      have ho3_ne : (o3 : ℝ) ≠ 0 := by
        intro h0
        have : (o4 : ℝ) * t = 0 := by rw [h0] at h34; linarith
        have ho4 : (o4 : ℝ) = 0 := (mul_eq_zero.mp this).resolve_right ht0'.ne'
        have hpar : ((px v : ℝ) - px u) * ((py v' : ℝ) - py u') =
            ((py v : ℝ) - py u) * ((px v' : ℝ) - px u') := by
          rw [real_orient_eq] at h0 ho4; linarith
        have ho12_eq : (o1 : ℝ) = o2 := by
          rw [real_orient_eq, real_orient_eq]; linarith
        have : 0 ≤ (o1 : ℝ) * o2 := by rw [← ho12_eq]; exact mul_self_nonneg _
        have : (o1 : ℝ) * o2 < 0 := by exact_mod_cast ho12
        linarith
      have ho34 : o3 * o4 < 0 := by
        exact_mod_cast mul_neg_of_conv_eq_zero ht0' ht1' ho3_ne h34
      exact hd ⟨ho12, ho34⟩

/-- A valid integer straight-line drawing certificate implies `G.IsTopologicallyPlanar`. -/
theorem isTopologicallyPlanar_of_intStraightDrawingValid {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {px py : Fin n → ℤ} (hv : intStraightDrawingValid G px py = true) :
    G.IsTopologicallyPlanar :=
  (isPlanarDrawing_of_intStraightDrawingValid hv).isTopologicallyPlanar

/-- Equivalence `Option (Fin n) ≃ Fin (n + 1)` placing `none` at `Fin.last n`. -/
@[expose] def optionFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | some i => i.castSucc
    | none => Fin.last n
  invFun i := if h : i.val < n then some ⟨i.val, h⟩ else none
  left_inv x := by
    cases x with
    | none => simp [Fin.last]
    | some i => simp [i.isLt]
  right_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · have hi : i.val = n := by omega
      simp [Fin.ext_iff, hi]

/-- Decidable graph on `Fin (n + 1)` isomorphic to `addCliqueAndApex G v₁ v₂ v₃`, placing the apex
at `Fin.last n`. -/
@[expose] def addCliqueAndApexFin {n : ℕ} (G : SimpleGraph (Fin n)) (v₁ v₂ v₃ : Fin n) :
    SimpleGraph (Fin (n + 1)) :=
  (addCliqueAndApex G v₁ v₂ v₃).comap (optionFinEquiv n).symm

theorem addCliqueAndApexFin_adj {n : ℕ} (G : SimpleGraph (Fin n)) (v₁ v₂ v₃ : Fin n)
    (x y : Fin (n + 1)) :
    (addCliqueAndApexFin G v₁ v₂ v₃).Adj x y ↔
      (addCliqueAndApex G v₁ v₂ v₃).Adj ((optionFinEquiv n).symm x)
        ((optionFinEquiv n).symm y) := Iff.rfl

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v₁ v₂ v₃ : Fin n) :
    DecidableRel (addCliqueAndApex G v₁ v₂ v₃).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [addCliqueAndApex] <;> infer_instance

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v₁ v₂ v₃ : Fin n) :
    DecidableRel (addCliqueAndApexFin G v₁ v₂ v₃).Adj := fun x y ↦
  inferInstanceAs
    (Decidable ((addCliqueAndApex G v₁ v₂ v₃).Adj ((optionFinEquiv n).symm x)
      ((optionFinEquiv n).symm y)))

/-- A valid integer straight-line drawing of `addCliqueAndApexFin G v₁ v₂ v₃` certifies
`TerminalsOnCommonFace G v₁ v₂ v₃`. -/
theorem terminalsOnCommonFace_of_intStraightDrawingValid {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {v₁ v₂ v₃ : Fin n} {px py : Fin (n + 1) → ℤ}
    (hv : intStraightDrawingValid (addCliqueAndApexFin G v₁ v₂ v₃) px py = true) :
    TerminalsOnCommonFace G v₁ v₂ v₃ := by
  have hp := isTopologicallyPlanar_of_intStraightDrawingValid hv
  let e : addCliqueAndApex G v₁ v₂ v₃ ≃g addCliqueAndApexFin G v₁ v₂ v₃ :=
    { toEquiv := optionFinEquiv n
      map_rel_iff' := by intro a b; simp [addCliqueAndApexFin] }
  exact e.isTopologicallyPlanar_iff.mpr hp

/-! ### 3. Directed amalgamation (directed clique-sum, `main.tex:469-479`) -/

/-- Directed amalgamation (`G₁ ⊕_U G₂`) of two digraphs along injective terminal maps
`f₁ : U → V₁` and `f₂ : U → V₂`, built on the canonical `PaperLib` quotient carrier
`Quotient (SimpleGraph.amalgSetoid f₁ f₂)`. -/
@[expose] def dirAmalg {U V₁ V₂ : Type*} (G₁ : Digraph V₁) (G₂ : Digraph V₂)
    (f₁ : U → V₁) (f₂ : U → V₂) : Digraph (Quotient (amalgSetoid f₁ f₂)) where
  Adj x y :=
    (∃ a b : V₁, G₁.Adj a b ∧ amalgInl f₁ f₂ a = x ∧ amalgInl f₁ f₂ b = y) ∨
    (∃ a b : V₂, G₂.Adj a b ∧ amalgInr f₁ f₂ a = x ∧ amalgInr f₁ f₂ b = y)

@[simp]
theorem dirAmalg_adj_iff {U V₁ V₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : U → V₁} {f₂ : U → V₂} {x y : Quotient (amalgSetoid f₁ f₂)} :
    (dirAmalg G₁ G₂ f₁ f₂).Adj x y ↔
      (∃ a b : V₁, G₁.Adj a b ∧ amalgInl f₁ f₂ a = x ∧ amalgInl f₁ f₂ b = y) ∨
      (∃ a b : V₂, G₂.Adj a b ∧ amalgInr f₁ f₂ a = x ∧ amalgInr f₁ f₂ b = y) :=
  Iff.rfl

/-- The underlying undirected graph of `dirAmalg G₁ G₂ f₁ f₂` is a subgraph of the canonical
`SimpleGraph.cliqueSum` once virtual clique edges on `U` are included in `G₁` and `G₂`. -/
theorem underlyingGraph_dirAmalg_le_cliqueSum {U V₁ V₂ : Type*}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (hH₁ : underlyingGraph G₁ ≤ H₁) (hH₂ : underlyingGraph G₂ ≤ H₂)
    (g₁ : Copy (completeGraph U) H₁) (g₂ : Copy (completeGraph U) H₂) :
    underlyingGraph (dirAmalg G₁ G₂ g₁ g₂) ≤ SimpleGraph.cliqueSum g₁ g₂ := by
  intro x y hxy
  rw [SimpleGraph.hSum_adj_iff]
  rcases hxy.2 with (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩) |
    (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
  · left
    have hne : a ≠ b := fun h ↦ hxy.1 (by rw [← ha, ← hb, h])
    exact ⟨a, b, hH₁ ⟨hne, Or.inl hab⟩, ha, hb⟩
  · right
    have hne : a ≠ b := fun h ↦ hxy.1 (by rw [← ha, ← hb, h])
    exact ⟨a, b, hH₂ ⟨hne, Or.inl hab⟩, ha, hb⟩
  · left
    have hne : b ≠ a := fun h ↦ hxy.1 (by rw [← ha, ← hb, h])
    exact ⟨b, a, hH₁ ⟨hne, Or.inr hab⟩, hb, ha⟩
  · right
    have hne : b ≠ a := fun h ↦ hxy.1 (by rw [← ha, ← hb, h])
    exact ⟨b, a, hH₂ ⟨hne, Or.inr hab⟩, hb, ha⟩

end PlanarityAndCliqueSum

/-! ### 4. Parity configurations, mimicking networks, bad pairs, and closures -/

section ParityConfigurations

/-- The unique third index in `Fin 3` distinct from distinct `i, j : Fin 3`. -/
@[expose] def thirdFin3 (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

/-- `thirdFin3 i j` is distinct from `i` and `j` whenever `i ≠ j`. -/
theorem thirdFin3_ne {i j : Fin 3} (hij : i ≠ j) :
    thirdFin3 i j ≠ i ∧ thirdFin3 i j ≠ j := by
  fin_cases i <;> fin_cases j <;> simp_all [thirdFin3]

/-- Symmetric swap of arguments in `thirdFin3`. -/
theorem thirdFin3_comm (i j : Fin 3) : thirdFin3 i j = thirdFin3 j i := by
  fin_cases i <;> fin_cases j <;> decide

theorem thirdFin3_eq_ite (i j : Fin 3) :
    thirdFin3 i j = if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2 := rfl

theorem thirdFin3_eq_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    thirdFin3 i j = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3]

/-- A 3-terminal parity configuration (`main.tex:715-733`), storing `dir i j ⊆ {0, 1}` for each
ordered pair `i ≠ j` and `via i k j ⊆ {0, 1}` for each ordered triple of distinct terminals
`(i, k, j)`. -/
@[ext]
structure ParityConfig where
  /-- Direct-path parities from terminal `i` to terminal `j` avoiding the third terminal. -/
  dir : Fin 3 → Fin 3 → Finset (ZMod 2)
  /-- Via-path parities from terminal `i` to terminal `j` through terminal `k` not in `dir i j`. -/
  via : Fin 3 → Fin 3 → Fin 3 → Finset (ZMod 2)
  /-- Diagonal `dir i i` entries are empty by convention. -/
  dir_diag : ∀ i, dir i i = ∅
  /-- Non-distinct triples have empty `via` entries by convention. -/
  via_non_distinct : ∀ i k j, (i = j ∨ i = k ∨ j = k) → via i k j = ∅

instance : DecidableEq ParityConfig := fun P Q ↦
  decidable_of_iff (P.dir = Q.dir ∧ P.via = Q.via)
    ⟨fun ⟨h1, h2⟩ ↦ ParityConfig.ext h1 h2, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Pointwise modulo-`2` sumset `A ⊞ B` (`main.tex:799-801`). -/
@[expose] def parityBoxplus (A B : Finset (ZMod 2)) : Finset (ZMod 2) :=
  (A ×ˢ B).image (fun p ↦ p.1 + p.2)

@[simp]
theorem mem_parityBoxplus {A B : Finset (ZMod 2)} {p : ZMod 2} :
    p ∈ parityBoxplus A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = p := by
  simp only [parityBoxplus, Finset.mem_image, Finset.mem_product, Prod.exists]
  aesop

/-- Existence of a direct path of parity `p` from `v i` to `v j` in `L - v k`. -/
@[expose] def HasDirPath {V : Type*} (L : Digraph V) (v : Fin 3 → V) (i j : Fin 3)
    (p : ZMod 2) : Prop :=
  i ≠ j ∧ HasParityPath (deleteVertex L (v (thirdFin3 i j))) (v i) (v j) p

/-- Existence of a simple path of parity `p` from `v i` to `v j` in `L` passing through `v k`. -/
@[expose] def HasViaPathRaw {V : Type*} (L : Digraph V) (v : Fin 3 → V) (i k j : Fin 3)
    (p : ZMod 2) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∃ P : List V, L.IsDipath (v i) (v j) P ∧ v k ∈ P ∧ pathParity P = p

/-- The parity configuration of a directed graph `L` with respect to terminals `v : Fin 3 → V`
(`def:parity_config`, `main.tex:715-733`). -/
noncomputable def parityConfigOf {V : Type*} (L : Digraph V) (v : Fin 3 → V) : ParityConfig := by
  classical
  exact
    { dir := fun i j ↦
        if i = j then ∅ else Finset.univ.filter (fun p ↦ HasDirPath L v i j p)
      via := fun i k j ↦
        if i = j ∨ i = k ∨ j = k then ∅
        else Finset.univ.filter (fun p ↦ HasViaPathRaw L v i k j p ∧ ¬ HasDirPath L v i j p)
      dir_diag := fun i ↦ by simp
      via_non_distinct := fun i k j h ↦ by simp [h] }

theorem mem_parityConfigOf_dir {V : Type*} (L : Digraph V) (v : Fin 3 → V)
    {i j : Fin 3} (hij : i ≠ j) {p : ZMod 2} :
    p ∈ (parityConfigOf L v).dir i j ↔ HasDirPath L v i j p := by
  classical
  simp [parityConfigOf, hij]

theorem mem_parityConfigOf_via {V : Type*} (L : Digraph V) (v : Fin 3 → V)
    {i k j : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p : ZMod 2} :
    p ∈ (parityConfigOf L v).via i k j ↔
      HasViaPathRaw L v i k j p ∧ ¬ HasDirPath L v i j p := by
  classical
  simp [parityConfigOf, hij, hik, hjk]

/-- `L'` is a parity mimicking network of `L` with respect to terminals `v` and `v'`
(`def:par_mim_net`, `main.tex:748-754`). -/
@[expose] def IsParityMimickingNetwork {V V' : Type*} (L : Digraph V) (v : Fin 3 → V)
    (L' : Digraph V') (v' : Fin 3 → V') : Prop :=
  parityConfigOf L' v' = parityConfigOf L v

/-- A parity configuration `P` is realizable (`main.tex:741-744`) if some directed graph with
three distinct terminals has parity configuration `P`. -/
@[expose] def IsRealizable (P : ParityConfig) : Prop :=
  ∃ (V : Type) (L : Digraph V) (v : Fin 3 → V), Function.Injective v ∧ parityConfigOf L v = P

/-- Sub-configuration relation `P' ⊆_c P` (`main.tex:1794-1799`). -/
@[expose] def Subconfig (P' P : ParityConfig) : Prop :=
  (∀ i j, P'.dir i j ⊆ P.dir i j) ∧ (∀ i k j, P'.via i k j ⊆ P.via i k j)

/-- A pair `(x, y)` in `P.dir i j × P.dir j k` (with `i, j, k` distinct) is a **bad pair** of `P`
(`main.tex:1805-1816`) if `x + y ∉ P.dir i k ∪ P.via i j k`. -/
@[expose] def IsBadPair (P : ParityConfig) (i j k : Fin 3) (x y : ZMod 2) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    x ∈ P.dir i j ∧ y ∈ P.dir j k ∧ x + y ∉ P.dir i k ∧ x + y ∉ P.via i j k

instance (P : ParityConfig) (i j k : Fin 3) (x y : ZMod 2) : Decidable (IsBadPair P i j k x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem isBadPair_iff (P : ParityConfig) (i j k : Fin 3) (x y : ZMod 2) :
    IsBadPair P i j k x y ↔
      i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        x ∈ P.dir i j ∧ y ∈ P.dir j k ∧ x + y ∉ P.dir i k ∧ x + y ∉ P.via i j k := Iff.rfl

/-- A direct entry `(i, j, x)` is a **bad entry** of `P` (`main.tex:1809-1812`) if it participates
in at least one bad pair of `P`. -/
@[expose] def IsBadEntry (P : ParityConfig) (i j : Fin 3) (x : ZMod 2) : Prop :=
  (∃ k y, IsBadPair P i j k x y) ∨ (∃ k y, IsBadPair P k i j y x)

instance (P : ParityConfig) (i j : Fin 3) (x : ZMod 2) : Decidable (IsBadEntry P i j x) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem isBadEntry_iff (P : ParityConfig) (i j : Fin 3) (x : ZMod 2) :
    IsBadEntry P i j x ↔ (∃ k y, IsBadPair P i j k x y) ∨ (∃ k y, IsBadPair P k i j y x) :=
  Iff.rfl

/-- Algebraic validity conditions satisfied by every realizable 3-terminal parity configuration:
`Via` is disjoint from `Dir`, `Via ⊆ Dir ⊞ Dir`, and every bad pair `(x, y)` forces
`x + y + 1 ∈ Dir i k`. -/
@[expose] def IsAlgebraicallyValid (P : ParityConfig) : Prop :=
  (∀ i k j, i ≠ j → i ≠ k → j ≠ k → Disjoint (P.via i k j) (P.dir i j)) ∧
  (∀ i k j, i ≠ j → i ≠ k → j ≠ k → P.via i k j ⊆ parityBoxplus (P.dir i k) (P.dir k j)) ∧
  (∀ i j k x y, IsBadPair P i j k x y → x + y + 1 ∈ P.dir i k)

instance (P : ParityConfig) : Decidable (IsAlgebraicallyValid P) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The **bad kernel** `P_bad` of a parity configuration `P` (`main.tex:1823-1829`). -/
@[expose] def badKernel (P : ParityConfig) : ParityConfig where
  dir i j := (P.dir i j).filter (fun x ↦ IsBadEntry P i j x)
  via _ _ _ := ∅
  dir_diag i := by simp [P.dir_diag i]
  via_non_distinct _ _ _ _ := rfl

theorem mem_badKernel_dir (P : ParityConfig) (i j : Fin 3) (x : ZMod 2) :
    x ∈ (badKernel P).dir i j ↔ x ∈ P.dir i j ∧ IsBadEntry P i j x := by
  simp [badKernel]

theorem badKernel_via (P : ParityConfig) (i k j : Fin 3) : (badKernel P).via i k j = ∅ := rfl

/-- The **literal** closure `P̃_bad` as written in `main.tex:1830-1840`, where Step 2 ranges only
over good pairs of `badKernel P` (before Step 1 additions). -/
@[expose] def closureLiteral (P : ParityConfig) : ParityConfig where
  dir i k :=
    (badKernel P).dir i k ∪
      Finset.univ.filter (fun p ↦ ∃ j x y, IsBadPair P i j k x y ∧ p = x + y + 1)
  via i j k :=
    if i = k ∨ i = j ∨ k = j then ∅
    else
      Finset.univ.filter (fun p ↦
        (∃ x ∈ (badKernel P).dir i j, ∃ y ∈ (badKernel P).dir j k,
          ¬ IsBadPair P i j k x y ∧ x + y = p) ∧
        p ∉ (badKernel P).dir i k ∧
        ¬ (∃ j' x' y', IsBadPair P i j' k x' y' ∧ p = x' + y' + 1))
  dir_diag i := by
    ext p
    simp only [Finset.mem_union, (badKernel P).dir_diag i, Finset.notMem_empty, false_or,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_false, not_exists]
    intro j x y hbp
    exact hbp.1.2.2.1 rfl
  via_non_distinct i j k h := by
    have h' : i = k ∨ i = j ∨ k = j := by tauto
    simp [h']

/-- The **repaired** closure `P̃_bad` where Step 2 ranges over all non-bad pairs in the Step-1
augmented `dir` table (`main.tex:1830-1840`, repaired so that `Lemma` at `main.tex:1872` holds
universally). -/
@[expose] def closureRepaired (P : ParityConfig) : ParityConfig :=
  let dir1 : Fin 3 → Fin 3 → Finset (ZMod 2) := fun i k ↦
    (badKernel P).dir i k ∪
      Finset.univ.filter (fun p ↦ ∃ j x y, IsBadPair P i j k x y ∧ p = x + y + 1)
  { dir := dir1
    via := fun i j k ↦
      if i = k ∨ i = j ∨ k = j then ∅
      else
        Finset.univ.filter (fun p ↦
          (∃ x ∈ dir1 i j, ∃ y ∈ dir1 j k, ¬ IsBadPair P i j k x y ∧ x + y = p) ∧
          p ∉ dir1 i k)
    dir_diag := fun i ↦ by
      ext p
      simp only [dir1, Finset.mem_union, (badKernel P).dir_diag i, Finset.notMem_empty, false_or,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_false, not_exists]
      intro j x y hbp
      exact hbp.1.2.2.1 rfl
    via_non_distinct := fun i j k h ↦ by
      have h' : i = k ∨ i = j ∨ k = j := by tauto
      simp [h'] }

theorem mem_closureRepaired_dir (P : ParityConfig) (i k : Fin 3) (p : ZMod 2) :
    p ∈ (closureRepaired P).dir i k ↔
      p ∈ (badKernel P).dir i k ∨ ∃ j x y, IsBadPair P i j k x y ∧ p = x + y + 1 := by
  simp [closureRepaired]

theorem mem_closureRepaired_via (P : ParityConfig) (i j k : Fin 3) (p : ZMod 2) :
    p ∈ (closureRepaired P).via i j k ↔
      ¬(i = k ∨ i = j ∨ k = j) ∧
        (∃ x ∈ (closureRepaired P).dir i j, ∃ y ∈ (closureRepaired P).dir j k,
          ¬ IsBadPair P i j k x y ∧ x + y = p) ∧
        p ∉ (closureRepaired P).dir i k := by
  simp only [closureRepaired]
  split_ifs with h <;> simp [h]

end ParityConfigurations

/-! ### 5. `3-DPTP`, list superfaces, switches, and projection networks -/

section DPTPAndProjections

variable {V : Type*}

/-- A triple `(P₁, P₂, P₃)` is a valid `3-DPTP` solution (`main.tex:996-1001`) for terminals
`(v₁, v₂, v₃, v₄)` and total parity `p : ZMod 2`: `P₁ : v₁ → v₂`, `P₂ : v₂ → v₃`, `P₃ : v₃ → v₄`
are simple directed paths, pairwise disjoint except at the shared endpoints `v₂` (between `P₁, P₂`)
and `v₃` (between `P₂, P₃`), with `pathParity P₁ + pathParity P₂ + pathParity P₃ = p`. -/
@[expose] def IsThreeDPTP (G : Digraph V) (v₁ v₂ v₃ v₄ : V) (p : ZMod 2)
    (P₁ P₂ P₃ : List V) : Prop :=
  G.IsDipath v₁ v₂ P₁ ∧ G.IsDipath v₂ v₃ P₂ ∧ G.IsDipath v₃ v₄ P₃ ∧
  (∀ x, x ∈ P₁ → x ∈ P₂ → x = v₂) ∧
  (∀ x, x ∈ P₂ → x ∈ P₃ → x = v₃) ∧
  (∀ x, x ∈ P₁ → x ∈ P₃ → False) ∧
  pathParity P₁ + pathParity P₂ + pathParity P₃ = p

/-- Decision predicate for `3-DPTP`: existence of a `3-DPTP` triple of total parity `p`. -/
@[expose] def HasThreeDPTP (G : Digraph V) (v₁ v₂ v₃ v₄ : V) (p : ZMod 2) : Prop :=
  ∃ P₁ P₂ P₃ : List V, IsThreeDPTP G v₁ v₂ v₃ v₄ p P₁ P₂ P₃

/-- A **list superface** boundary (`main.tex:1247-1254`): two internally disjoint simple directed
paths `Q₁, Q₂` from `b` to `e` in `G`. An **odd list superface** has
`pathParity Q₁ ≠ pathParity Q₂`. -/
@[ext]
structure ListSuperface (G : Digraph V) where
  /-- Start vertex `b` of the superface boundary. -/
  startVert : V
  /-- End vertex `e` of the superface boundary. -/
  endVert : V
  /-- First boundary path `Q_F` from `b` to `e`. -/
  path₁ : List V
  /-- Second boundary path `Q'_F` from `b` to `e`. -/
  path₂ : List V
  /-- `path₁` is a simple dipath from `b` to `e`. -/
  isDipath₁ : G.IsDipath startVert endVert path₁
  /-- `path₂` is a simple dipath from `b` to `e`. -/
  isDipath₂ : G.IsDipath startVert endVert path₂
  /-- `path₁` and `path₂` are internally disjoint (meet only at `b` and `e`). -/
  internallyDisjoint : ∀ x, x ∈ path₁ → x ∈ path₂ → x = startVert ∨ x = endVert

/-- An odd list superface has boundary paths of opposite parities (`main.tex:1028-1030`). -/
@[expose] def ListSuperface.IsOdd {G : Digraph V} (F : ListSuperface G) : Prop :=
  pathParity F.path₁ ≠ pathParity F.path₂

/-- Simplicity of a list superface with respect to a given interior region `R ⊆ V`
(`main.tex:1257-1262`): every directed path whose endpoints lie on the boundary and whose internal
vertices lie in `R` admits a return path along the boundary edges. -/
@[expose] def ListSuperface.IsSimpleIn {G : Digraph V} (F : ListSuperface G) (R : Set V) : Prop :=
  let bdry : Set V := {x | x ∈ F.path₁ ∨ x ∈ F.path₂}
  let bdryG : Digraph V :=
    ⟨fun u v ↦ (u, v) ∈ F.path₁.zip F.path₁.tail ∨ (u, v) ∈ F.path₂.zip F.path₂.tail⟩
  ∀ q₁ q₂ : V, q₁ ∈ bdry → q₂ ∈ bdry →
    (∃ Q : List V, G.IsDipath q₁ q₂ Q ∧ ∀ x ∈ Q, x ≠ q₁ → x ≠ q₂ → x ∈ R) →
    ∃ B : List V, bdryG.IsDipath q₂ q₁ B

/-- Existence of a parity switch structure of the form asserted in `lem:3dpp_olsf`
(`main.tex:1345-1362`) on slot `slot ∈ {0, 1, 2}` (corresponding to switching path `P₁`, `P₂`, or
`P₃` respectively), even without requiring simplicity of the odd list superface `F`. -/
@[expose] def HasOLSFSwitch (G : Digraph V) (v₁ v₂ v₃ v₄ : V) (slot : Fin 3) : Prop :=
  match slot with
  | 0 =>
    ∃ (F : ListSuperface G) (Qb Qe Q₂ Q₃ : List V), F.IsOdd ∧
      G.IsDipath v₁ F.startVert Qb ∧ G.IsDipath F.endVert v₂ Qe ∧
      G.IsDipath v₂ v₃ Q₂ ∧ G.IsDipath v₃ v₄ Q₃ ∧
      (∀ x ∈ Qb, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.startVert) ∧
      (∀ x ∈ Qe, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.endVert) ∧
      (∀ x ∈ Qb, x ∈ Qe → x = F.startVert ∧ F.startVert = F.endVert) ∧
      (∀ x, (x ∈ Qb ∨ x ∈ F.path₁ ∨ x ∈ F.path₂ ∨ x ∈ Qe) → x ∈ Q₂ → x = v₂) ∧
      (∀ x, (x ∈ Qb ∨ x ∈ F.path₁ ∨ x ∈ F.path₂ ∨ x ∈ Qe) → x ∈ Q₃ → False) ∧
      (∀ x ∈ Q₂, x ∈ Q₃ → x = v₃)
  | 1 =>
    ∃ (F : ListSuperface G) (Q₁ Qb Qe Q₃ : List V), F.IsOdd ∧
      G.IsDipath v₁ v₂ Q₁ ∧ G.IsDipath v₂ F.startVert Qb ∧
      G.IsDipath F.endVert v₃ Qe ∧ G.IsDipath v₃ v₄ Q₃ ∧
      (∀ x ∈ Qb, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.startVert) ∧
      (∀ x ∈ Qe, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.endVert) ∧
      (∀ x ∈ Qb, x ∈ Qe → x = F.startVert ∧ F.startVert = F.endVert) ∧
      (∀ x ∈ Q₁, (x ∈ Qb ∨ x ∈ F.path₁ ∨ x ∈ F.path₂ ∨ x ∈ Qe) → x = v₂) ∧
      (∀ x, (x ∈ Qb ∨ x ∈ F.path₁ ∨ x ∈ F.path₂ ∨ x ∈ Qe) → x ∈ Q₃ → x = v₃) ∧
      (∀ x ∈ Q₁, x ∈ Q₃ → False)
  | 2 =>
    ∃ (F : ListSuperface G) (Q₁ Q₂ Qb Qe : List V), F.IsOdd ∧
      G.IsDipath v₁ v₂ Q₁ ∧ G.IsDipath v₂ v₃ Q₂ ∧
      G.IsDipath v₃ F.startVert Qb ∧ G.IsDipath F.endVert v₄ Qe ∧
      (∀ x ∈ Qb, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.startVert) ∧
      (∀ x ∈ Qe, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.endVert) ∧
      (∀ x ∈ Qb, x ∈ Qe → x = F.startVert ∧ F.startVert = F.endVert) ∧
      (∀ x ∈ Q₁, x ∈ Q₂ → x = v₂) ∧
      (∀ x ∈ Q₁, (x ∈ Qb ∨ x ∈ F.path₁ ∨ x ∈ F.path₂ ∨ x ∈ Qe) → False) ∧
      (∀ x ∈ Q₂, (x ∈ Qb ∨ x ∈ F.path₁ ∨ x ∈ F.path₂ ∨ x ∈ Qe) → x = v₃)

/-- Potential snapshot types in a leaf piece `G_m` with separating 3-clique `{v₁, v₂, v₃}` and
target vertex `t` (`main.tex:1093-1104`). -/
inductive SnapshotSpec where
  /-- Type 1: a path from `v_i` to `t` avoiding the other two clique vertices, of parity `p`. -/
  | type1 (i : Fin 3) (p : ZMod 2)
  /-- Type 2: a path from `v_i` to `t` via `v_j` (`i ≠ j`), avoiding `v_k`, of total parity `p`. -/
  | type2 (i j : Fin 3) (hij : i ≠ j) (p : ZMod 2)
  /-- Type 3: a path `v_i → t` via `v_j` then `v_k` (`i, j, k` distinct), total parity `p`. -/
  | type3 (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p : ZMod 2)
  /-- Type 4: disjoint paths `v_i → v_j` and `v_k → t` (`i, j, k` distinct), total parity `p`. -/
  | type4 (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p : ZMod 2)
  deriving DecidableEq

end DPTPAndProjections

end Papers.arxiv_2407_00237
